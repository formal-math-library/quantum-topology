/-
Matrix models of the minimal extensions of super vector spaces: from fusion data with a
fermion label to a unitary modular category in which super vector spaces are embedded.
-/
import Canon.Lemmas.FSymbol.Dual
import Canon.Lemmas.FSymbol.Fusion
import Canon.Lemmas.FusionMat.Dagger
import Canon.Lemmas.FusionMat.Monoidal
import Canon.Lemmas.FusionMat.Realization
import Canon.Lemmas.ModularExtension.Sixteen.SVecRealization
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.ModularExtension.Basic

/-!
# Matrix models of minimal extensions of super vector spaces

`TensorCat.Sixteen.IsExtensionData N F G e R R' p` collects the equations on fusion rules `N`,
F-symbols `F` with inverse `G`, a unit label `e`, R-symbols `R` with inverse `R'` and a label
`p` under which the matrix model of `Canon.FusionMat.Basic` on these data is a unitary modular
category with a fermion `p` that is centralized only by `e` and `p`.

For such data `h`:

* `TensorCat.Sixteen.Model h` is the matrix model with its braided monoidal structure and its
  dagger; it is a unitary modular category (`Model.isUnitaryModular`);
* `TensorCat.Sixteen.Model.ι h` is a braided full embedding of the category of super vector
  spaces which carries the fermion to the simple object of the label `p`, and it is a minimal
  extension (`Model.isMinimalExtension`);
* `TensorCat.Sixteen.Model.extension h` is the resulting modular extension of super vector
  spaces, and `Model.isStandard h` says that its F-symbols and R-symbols are `F` and `R`.
-/

namespace TensorCat.Sixteen

open CategoryTheory MonoidalCategory FSymbol Limits

variable {S : Type} [Fintype S] [DecidableEq S] {N : S → S → S → Prop}
  [∀ s t u, Decidable (N s t u)] {F G : S → S → S → S → S → S → ℂ} {e : S}
  {R R' : S → S → S → ℂ} {p : S}

/-- The equations on fusion rules `N`, F-symbols `F` with inverse `G`, unit label `e`,
R-symbols `R` with inverse `R'` and a label `p` that make the matrix model a unitary modular
category containing super vector spaces with fermion `p` as a maximal symmetric subcategory:
coherence of `(N, F, G, e)`, the two hexagon systems, unitarity of the symbols, duals of the
labels, `p ⊗ p = e` with braiding `-1`, non-degeneracy of the double braiding, and no label
other than `e` and `p` centralizes `p`. -/
structure IsExtensionData (N : S → S → S → Prop) [∀ s t u, Decidable (N s t u)]
    (F G : S → S → S → S → S → S → ℂ) (e : S) (R R' : S → S → S → ℂ) (p : S) : Prop where
  coherent : FusionMat.Coherent N F G e
  symm : FusionMat.SymmFusion N
  inverse : IsInverseBraiding N R R'
  hexagon : HexagonForward F R
  hexagon_inv : HexagonForward F R'
  supported_R : ∀ s t u, ¬N s t u → R s t u = 0
  conj_F : ∀ s t u v x y, G s t u v y x = starRingEnd ℂ (F s t u v x y)
  conj_R : ∀ s t u, R' t s u = starRingEnd ℂ (R s t u)
  rigid : ∃ (dual : S → S) (c : S → ℂ), Function.Surjective dual ∧
    (∀ s, c s * F s (dual s) s s e e = 1) ∧ ∀ s, c s * G (dual s) s (dual s) (dual s) e e = 1
  fermion_ne : p ≠ e
  fusion_fermion : ∀ x, N p p x ↔ x = e
  braid_fermion : R p p e = -1
  nondegenerate : ∀ s, s ≠ e → ∃ t u, N s t u ∧ R s t u * R t s u ≠ 1
  centralizer : ∀ s, s ≠ e → s ≠ p → ∃ u, N s p u ∧ R s p u * R p s u ≠ 1

/-- The matrix model of fusion data satisfying `IsExtensionData`: the objects are the finite
families of labels. -/
def Model (_h : IsExtensionData N F G e R R' p) : Type 1 :=
  FusionMat.Obj ℂ S

namespace Model

variable (h : IsExtensionData N F G e R R' p)

/-- The matrix model is a category: the morphisms are the families of matrices. -/
noncomputable instance category : Category.{0} (Model h) :=
  FusionMat.category

/-- The morphisms of the matrix model are added entrywise. -/
noncomputable instance preadditive : Preadditive (Model h) :=
  FusionMat.preadditive

/-- The morphisms of the matrix model form complex vector spaces. -/
noncomputable instance linear : Linear ℂ (Model h) :=
  FusionMat.linear

/-- The tensor product of the matrix model, built from the fusion rules and the F-symbols. -/
noncomputable instance monoidalCategory : MonoidalCategory (Model h) :=
  FusionMat.monoidalCategory N F G e h.coherent

/-- The tensor product of the matrix model is additive in each variable. -/
instance monoidalPreadditive : MonoidalPreadditive (Model h) :=
  FusionMat.monoidalPreadditiveB _ _ _ _ h.coherent

/-- The tensor product of the matrix model is linear in each variable. -/
instance monoidalLinear : MonoidalLinear ℂ (Model h) :=
  FusionMat.monoidalLinear _ _ _ _ h.coherent

/-- The matrix model has finite direct sums. -/
instance hasFiniteBiproducts : HasFiniteBiproducts (Model h) :=
  FusionMat.hasFiniteBiproducts

/-- The braiding of the matrix model, built from the R-symbols. -/
noncomputable instance braidedCategory : BraidedCategory (Model h) :=
  FusionMat.braidedCategory h.coherent h.symm h.inverse h.hexagon h.hexagon_inv

/-- The dagger of the matrix model: the conjugate transpose of the matrices. -/
noncomputable instance daggerCategory : DaggerCategory (Model h) :=
  FusionMat.daggerCategory

/-- The realisation of the fusion rules in the matrix model by its simple objects and the basis
vectors of their fusion channels. -/
noncomputable def realization : Realization ℂ (Model h) N :=
  FusionMat.realization h.coherent

/-- The F-symbols of the matrix model are the F-symbols it was built from. -/
theorem realization_fSymbol : (realization h).fSymbol = F :=
  FusionMat.realization_fSymbol h.coherent

/-- The realisation of the fusion rules in the matrix model is unital. -/
theorem realization_isUnital : (realization h).IsUnital e (Iso.refl _) :=
  FusionMat.realization_isUnital h.coherent

/-- Every object of the matrix model is a finite direct sum of its simple objects. -/
theorem realization_generates : (realization h).Generates :=
  FusionMat.realization_generates h.coherent

/-- The braiding of the matrix model acts on the basis vectors of the fusion channels by the
R-symbols it was built from. -/
theorem realization_v_braiding (s t u : S) :
    (realization h).v s t u ≫ (β_ ((realization h).X s) ((realization h).X t)).hom =
      R s t u • (realization h).v t s u :=
  FusionMat.vec_braidHom (k := ℂ) h.symm R s t u

/-- The R-symbols of the matrix model are the R-symbols it was built from. -/
theorem realization_rSymbol : (realization h).rSymbol = R := by
  funext s t u
  rw [Realization.rSymbol, ← Category.assoc, realization_v_braiding, Linear.smul_comp,
    (realization h).coeff_smul]
  by_cases hN : N s t u
  · rw [(realization h).v_w t s u (h.symm s t u hN), (realization h).coeff_id, mul_one]
  · rw [h.supported_R s t u hN, zero_mul]

/-- The matrix model is rigid. -/
theorem nonempty_rigidCategory : Nonempty (RigidCategory (Model h)) := by
  obtain ⟨dual, c, hd, h1, h2⟩ := h.rigid
  have hinv : IsInverse N (realization h).fSymbol G :=
    (realization_fSymbol h).symm ▸ h.coherent.2.2.1
  have hN : ∀ s, N s (dual s) e ∧ N (dual s) s e := by
    intro s
    have h0 : F s (dual s) s s e e ≠ 0 := by
      intro h0
      have := h1 s
      rw [h0, mul_zero] at this
      exact zero_ne_one this
    have hs := h.coherent.1 _ _ _ _ _ _ h0
    exact ⟨hs.1, hs.2.2.1⟩
  refine (realization h).nonempty_rigidCategory (realization_isUnital h)
    (realization_generates h) dual hd c ?_ ?_
  · intro s
    rw [realization_fSymbol]
    exact h1 s
  · intro s
    rw [(realization h).fSymbol_isInverse.eq_of_isInverse hinv (hN s).2
      ((h.coherent.2.2.2.2.1 _ _).2 rfl) (hN s).1 ((h.coherent.2.2.2.2.2 _ _).2 rfl)]
    exact h2 s

/-- The matrix model is a fusion category. -/
instance isFusion : IsFusion ℂ (Model h) :=
  (realization h).isFusion (Iso.refl _) (realization_generates h) (nonempty_rigidCategory h)

/-- The matrix model has trivial Müger centre. -/
theorem hasTrivialMugerCenter : HasTrivialMugerCenter (Model h) := by
  refine (realization h).hasTrivialMugerCenter (e := e) (Iso.refl _) (realization_generates h)
    fun s hs => ?_
  obtain ⟨t, u, hN, hne⟩ := h.nondegenerate s hs
  exact ⟨(realization h).X t, (realization h).not_centralize hN
    (realization_v_braiding h s t u) (realization_v_braiding h t s u) hne⟩

/-- The matrix model is a unitary modular category. -/
instance isUnitaryModular : IsUnitaryModular (Model h) :=
  @IsUnitaryModular.mk (Model h) _ _ _ _ _ (isFusion h) _
    (@IsUnitaryBraidedFusion.mk (Model h) _ _ _ _ _ (isFusion h) _
      (FusionMat.isUnitaryFusion N h.coherent h.conj_F (isFusion h))
      (fun X Y => FusionMat.adjoint_braidHom h.symm h.conj_R X Y))
    (hasTrivialMugerCenter h)

/-- The realisation of the fusion rules of `ZMod 2` in the matrix model by the simple objects of
the unit label and of the fermion label. -/
noncomputable def fermionRealization : Realization ℂ (Model h) (groupFusion (ZMod 2)) :=
  svecRestrict (realization h) (realization_isUnital h) h.fermion_ne.symm h.fusion_fermion

/-- The embedding of the category of super vector spaces in the matrix model: the fermion goes
to the simple object of the fermion label. -/
noncomputable def ι : SVec.1 ⥤ Model h :=
  svecEmbedding (fermionRealization h)

/-- The embedding of super vector spaces in the matrix model is additive. -/
instance ι_additive : (ι h).Additive :=
  svecEmbedding_additive _

/-- The embedding of super vector spaces in the matrix model is linear. -/
instance ι_linear : (ι h).Linear ℂ :=
  svecEmbedding_linear _

/-- The embedding of super vector spaces in the matrix model is full. -/
instance ι_full : (ι h).Full :=
  svecEmbedding_full _

/-- The embedding of super vector spaces in the matrix model is faithful. -/
instance ι_faithful : (ι h).Faithful :=
  svecEmbedding_faithful _

/-- The embedding of super vector spaces in the matrix model is braided: the simple object of
the fermion label braids with itself by `-1`. -/
noncomputable instance ι_braided : (ι h).Braided :=
  svecEmbeddingBraided (fermionRealization h)
    (svecRestrict_isUnital (realization h) (realization_isUnital h) h.fermion_ne.symm
      h.fusion_fermion)
    ((svecRestrict_rSymbol (realization h) (realization_isUnital h) h.fermion_ne.symm
      h.fusion_fermion).trans ((congrFun (congrFun (congrFun (realization_rSymbol h) p) p) e).trans
        h.braid_fermion))

/-- The image of the fermion in the matrix model is the simple object of the fermion label. -/
noncomputable def ιObjFermion : (ι h).obj SVec.fermion ≅ (realization h).X p :=
  svecEmbeddingObjFermion (fermionRealization h)

/-- The embedding of super vector spaces in the matrix model is a minimal extension: an object
of the model that centralizes the fermion is a direct sum of copies of the objects of the unit
label and of the fermion label, so it is in the image. -/
theorem isMinimalExtension : IsMinimalExtension (ι h) where
  isFusion := isFusion h
  hasTrivialMugerCenter := hasTrivialMugerCenter h
  additive := ι_additive h
  linear := ι_linear h
  full := ι_full h
  faithful := ι_faithful h
  centralizer_map_mugerCenter := by
    ext Y
    constructor
    · intro hY
      have hp : Centralize Y ((realization h).X p) :=
        (hY _ ⟨SVec.fermion, by rw [SVec.mugerCenter_eq_top]; trivial,
          ⟨Iso.refl _⟩⟩).of_iso_right (ιObjFermion h)
      let d := (realization_generates h).decomp Y
      refine essImage_svecEmbedding _ (svecRestrictDecomp (realization h)
        (realization_isUnital h) h.fermion_ne.symm h.fusion_fermion d
        fun s hse hsp => ⟨fun i => ?_⟩)
      obtain ⟨u, hN, hne⟩ := h.centralizer s hse hsp
      exact (realization h).not_centralize hN (realization_v_braiding h s p u)
        (realization_v_braiding h p s u) hne
        (Centralize.of_retract ⟨d.ι s i, d.π s i, d.ι_π s i⟩ hp)
    · rintro ⟨Z, ⟨i⟩⟩ W ⟨X, -, ⟨j⟩⟩
      have hZ : mugerCenter SVec.1 Z := by
        rw [SVec.mugerCenter_eq_top]
        trivial
      exact ((Centralize.map (ι h) (hZ X trivial)).of_iso_left i).of_iso_right j

/-- The matrix model, as a modular extension of the category of super vector spaces. -/
noncomputable def extension : ModularExtension SVec.1 where
  carrier := Model h
  ι := ι h
  isMinimalExtension := isMinimalExtension h

/-- The modular extension built from fusion data has these data as its F-symbols and
R-symbols, with the given unit label and fermion label. -/
theorem isStandard : IsStandard N F R e p (extension h).ι :=
  ⟨realization h, Iso.refl _, realization_isUnital h, realization_generates h,
    realization_fSymbol h, realization_rSymbol h, ⟨(ιObjFermion h).symm⟩⟩

end Model

end TensorCat.Sixteen
