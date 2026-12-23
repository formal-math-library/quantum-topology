/-
The traces and the dimensions of the category of a quantum group, for the ribbon structure of the
R-matrix: the trace of a class is the quantum trace of a representative, and the dimension of
the tilting module of a weight of the alcove is Weyl's quotient of products.
-/
import Canon.Lemmas.RootSystem.AlcoveWalls
import Canon.Lemmas.TensorCat.QuotientTraceRepresentative
import Canon.Lemmas.TensorCat.SphericalDimNeZero
import Canon.Lemmas.Tilting.Character.Alcove
import Canon.Lemmas.Tilting.LowRank.Modular
import Canon.Lemmas.Tilting.QuantumGroupUnit

/-!
# Traces and dimensions in the category of a quantum group

Let `C` be a Cartan datum of finite type with index `D`, `s` a unit of a field `k` of
characteristic zero and `q = s ^ D`.  On `Tilting.quantumGroupCategory C q` take any braiding,
any right duals and any automorphism `θ` of the identity functor such that the braiding and
`θ` are those of the R-matrix (`Tilting.quantumGroupCategory.IsRMatrixRibbon`).

* `Tilting.quantumGroupCategory.ribbonTrace_functor_map`: the trace with respect to `θ` of the
  class of an endomorphism `f` of a tilting module is the quantum trace `Tr (K_{2ρ} ∘ f)`.
* `Tilting.quantumGroupCategory.ribbonScalarDim_functor_obj`: hence the dimension of the class
  of a module is the trace of `K_{2ρ}` on it.
* `Tilting.quantumGroupCategory.trace_id_mul_qWeylProduct`: over `ℂ`, for an indecomposable
  tilting module whose highest weight `x` lies in the Weyl alcove, the trace of `K_{2ρ}` times
  Weyl's product at `ρ` is Weyl's product at `x + ρ`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe v u

namespace QuantumGroup.RestrictedUq

open CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)
  (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
  [P.IsMonoidal] [Fact C.IsFiniteType] [Fact (∀ M, P M → P Mᘁ)]

/-- **The loop of the R-matrix and of the ribbon element is the quantum trace.**  On a class
`P` of finite-dimensional modules of type 1 closed under tensor products and duals, let `t` be
an endomorphism of `X` that acts as the inverse of the ribbon element and `b : X ⊗ X* ⟶ X* ⊗ X`
a morphism that acts as the R-matrix followed by the exchange of the factors, along a reduced
word of the longest element.  Then for every endomorphism `f` of `X` the composite
`𝟙 ⟶ X ⊗ X* ⟶ X ⊗ X* ⟶ X* ⊗ X ⟶ 𝟙` of the coevaluation, `t ∘ f` on the left factor, `b` and
the evaluation is the multiplication by the trace of `K_{2ρ} ∘ f`. -/
theorem coevaluation_comp_twist_comp_braiding_comp_evaluation
    (hP : ∀ M, P M → IsTypeOne M.ρ) {w : List I} (hw : C.IsLongestWord w)
    {X : P.FullSubcategory} (f t : X ⟶ X) (ht : t.hom.1 = twist C s X.obj.ρ w)
    (b : X ⊗ (Xᘁ : P.FullSubcategory) ⟶ (Xᘁ : P.FullSubcategory) ⊗ X)
    (hb : b.hom.1 = braiding C s X.obj.ρ (Xᘁ : P.FullSubcategory).obj.ρ w) :
    η_ X (Xᘁ : P.FullSubcategory) ≫ (f ≫ t) ▷ (Xᘁ : P.FullSubcategory) ≫ b ≫
        ε_ X (Xᘁ : P.FullSubcategory) =
      Hopf.quantumTraceB X.obj.ρ (K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho)
        f.hom.1 • 𝟙 (𝟙_ P.FullSubcategory) := by
  let br := braidedCategoryOfIsLongestWord C s P hP hw
  have ht' : t = (TensorCat.pivotalTwist P.FullSubcategory
    pivotalIso pivotalIso_naturality).hom.app X := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    rw [ht]
    exact (pivotalTwist_hom_app_hom_val C s P w (fun _ => rfl) X).symm
  have hb' : b = (β_ X (Xᘁ : P.FullSubcategory)).hom := by
    apply ObjectProperty.hom_ext
    apply Hopf.FDRep.hom_ext
    exact hb
  rw [ht', hb', ← TensorCat.ribbonTrace_eq_of_exactPairing
    (TensorCat.pivotalTwist P.FullSubcategory
      pivotalIso pivotalIso_naturality) X (Xᘁ : P.FullSubcategory) f,
    ← rightTrace_eq_smul]
  unfold TensorCat.ribbonTrace PivotalCategoryB.rightTrace
  rw [TensorCat.pivotalTwist_hom_app_comp_drinfeldMorphism]
  unfold quantumTraceB
  rfl

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k]

/-- Transport of the trace to a quotient of the tilting modules.  Let `C` be a Cartan datum of
finite type, `P` a class of representations equal to the class of tilting modules at
`q = s ^ D` and `J` a tensor ideal of the full subcategory on `P`.  For any braiding, right
duals and automorphism `θ` of the identity functor of the quotient by `J` such that the
braidings and the components of `θ` are the classes of the braidings and of the twists of the
R-matrix along a reduced word `w` of the longest element, the trace with respect to `θ` of the
class of an endomorphism `f` is the multiplication by the trace of `K_{2ρ} ∘ f`. -/
theorem ribbonTrace_quotientFunctor_map_of_eq_isTilting [Fact C.IsFiniteType] (s : kˣ)
    (P : ObjectProperty (Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))))
    [P.IsMonoidal] (hP : P = isTilting C (s ^ C.index)) (J : TensorIdeal k P.FullSubcategory)
    [br : BraidedCategory J.Quotient] [rr : RightRigidCategory J.Quotient]
    (θ : 𝟭 J.Quotient ≅ 𝟭 J.Quotient) {w : List I} (hw : C.IsLongestWord w)
    (hθ : ∀ X Y : P.FullSubcategory,
      (∃ b : X ⊗ Y ⟶ Y ⊗ X, b.hom.1 = RestrictedUq.braiding C s X.obj.ρ Y.obj.ρ w ∧
        (β_ (J.quotientFunctor.obj X) (J.quotientFunctor.obj Y)).hom =
          J.quotientFunctor.map b) ∧
      ∃ t : X ⟶ X, t.hom.1 = RestrictedUq.twist C s X.obj.ρ w ∧
        θ.hom.app (J.quotientFunctor.obj X) = J.quotientFunctor.map t)
    {X : P.FullSubcategory} (f : X ⟶ X) :
    TensorCat.ribbonTrace θ (J.quotientFunctor.map f) =
      Hopf.quantumTraceB X.obj.ρ
          (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) C.twoRho) f.hom.1 •
        𝟙 (𝟙_ J.Quotient) := by
  subst hP
  have hD : Fact (∀ M, isTilting C (s ^ C.index) M → isTilting C (s ^ C.index) Mᘁ) :=
    ⟨fun _ h => isTilting_rightDual C (s ^ C.index) Fact.out h⟩
  obtain ⟨⟨b, hb, hβ⟩, -⟩ := hθ X (Xᘁ : _)
  obtain ⟨-, t, ht, hθX⟩ := hθ X X
  rw [J.ribbonTrace_quotientFunctor_map θ f t b hβ hθX,
    RestrictedUq.coevaluation_comp_twist_comp_braiding_comp_evaluation C s
      (isTilting C (s ^ C.index)) (fun _ h => h.1) hw f t ht b hb, Functor.map_smul,
    CategoryTheory.Functor.map_id]
  rfl

variable (s : kˣ) [br : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
  [rr : RightRigidCategory (quantumGroupCategory C (s ^ C.index))]
  {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}

/-- **The trace of the category of a quantum group is the quantum trace.**  For any braiding,
right duals and automorphism `θ` of the identity functor of the category of the quantum group
at `q = s ^ D` such that the braiding and `θ` are those of the R-matrix, the trace with respect
to `θ` of the class of an endomorphism `f` of a tilting module is the multiplication by the
quantum trace of `f`, the trace of `K_{2ρ} ∘ f`. -/
theorem quantumGroupCategory.ribbonTrace_functor_map
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    {X : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory} (f : X ⟶ X) :
    TensorCat.ribbonTrace θ ((quantumGroupCategory.functor C (s ^ C.index)).map f) =
      quantumGroupCategory.trace C (s ^ C.index) X f •
        𝟙 (𝟙_ (quantumGroupCategory C (s ^ C.index))) := by
  have : Fact C.IsFiniteType := ⟨hθ.isFiniteType⟩
  obtain ⟨w, hw⟩ := hθ.isFiniteType.exists_isLongestWord
  exact ribbonTrace_quotientFunctor_map_of_eq_isTilting C s
    (quantumGroupCategory.tilting C (s ^ C.index))
    (quantumGroupCategory.tilting_eq_isTilting_of_isFiniteType C (s ^ C.index) hθ.isFiniteType)
    (quantumGroupCategory.negligible C (s ^ C.index)) (br := br) (rr := rr) θ hw (hθ.forall_isLongestWord w hw) f

/-- **The dimensions of the category of a quantum group are the quantum dimensions.**  For the
ribbon structure of the R-matrix, with any right duals, the dimension of the class of a tilting
module `X` is the trace of `K_{2ρ}` on `X`. -/
theorem quantumGroupCategory.ribbonScalarDim_functor_obj
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    (X : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory) :
    TensorCat.ribbonScalarDim k θ ((quantumGroupCategory.functor C (s ^ C.index)).obj X) =
      quantumGroupCategory.trace C (s ^ C.index) X (𝟙 X) := by
  rw [TensorCat.ribbonScalarDim, TensorCat.ribbonDim, ← CategoryTheory.Functor.map_id,
    quantumGroupCategory.ribbonTrace_functor_map C s hθ,
    TensorCat.endScalar_smul_id k (quantumGroupCategory.id_unit_ne_zero C (s ^ C.index))]

end Tilting

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Weyl's formula for the quantum dimension of a tilting module of the alcove.**  Let `C` be
the Cartan datum of a simple Lie algebra and `ζ` a complex unit.  For an indecomposable tilting
module `T` whose highest weight `x` lies in the Weyl alcove at the order of `ζ ^ 2`, the trace
of `K_{2ρ}` on `T`, times Weyl's product at `ρ`, is Weyl's product at `x + ρ`. -/
theorem quantumGroupCategory.trace_id_mul_qWeylProduct (hC : C.IsSimple) (ζ : ℂˣ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf (ζ ^ 2)))
    {T : (quantumGroupCategory.tilting C ζ).FullSubcategory}
    (hT : IsIndecomposableTilting C ζ x T.obj) :
    quantumGroupCategory.trace C ζ T (𝟙 T) * C.qWeylProduct ζ C.rho =
      C.qWeylProduct ζ (x + C.rho) := by
  have htr : quantumGroupCategory.trace C ζ T (𝟙 T) = LinearMap.trace ℂ T.obj.V
      (T.obj.ρ (RestrictedUq.K (RootDatum.rootLattice C) ℂ ζ C.twoRho)) := by
    change LinearMap.trace ℂ T.obj.V (T.obj.ρ _ ∘ₗ LinearMap.id) = _
    rw [LinearMap.comp_id]
  rw [htr, RestrictedUq.trace_K_eq_finsum _ hT.1.1,
    character_of_isIndecomposableTilting_of_mem_alcove C hC ζ hx hT]
  exact C.finsum_coeff_weylCharacter_mul_qWeylProduct ζ hC.1 x

end Tilting
