import Canon.Lemmas.SatakeTheory.ConvolutionNotions.Associator.MemberFamilies
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ProductUnique
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.MemberLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.StepLifts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.DeltaUnit
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphUniversal

/-!
# The associativity constraint of convolution is unique

For a connected reductive group two monoidal structures on the Satake category with convolution
pairings have isomorphic products, and the isomorphisms carry the associativity constraint of one to
that of the other: both are the one of the product of universal classes on the graphs of loops.

## Main results

* `LanglandsSatake.exists_comparison_classAlong_eq`,
  `LanglandsSatake.exists_comparison_of_isConvolutionPairing`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage Window

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient smooth_graphAmbient
  smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {ρ : MatrixRealisation k H} {P : HopfAlgebra.BorelTorus k H X}

variable (ρ P) in
/-- The members are full and faithful. -/
def fullyFaithfulMemberFunctor {a b : ℕ} (hab : a ≤ b) : (memberFunctor ρ P hab).FullyFaithful :=
  have h := bijective_satakeMember_map ρ P hab
  have : (memberFunctor ρ P hab).Faithful :=
    satakeMember_eq ρ P hab ▸ ⟨fun {A B} _ _ e => (h A B).1 e⟩
  have : (memberFunctor ρ P hab).Full := satakeMember_eq ρ P hab ▸ ⟨fun {A B} => (h A B).2⟩
  .ofFullyFaithful _

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- The maps of objects of the Satake category form finite dimensional spaces. -/
theorem finite_hom_satakeCategory (A B : ρ.SatakeCategory P) : Module.Finite k (A ⟶ B) := by
  let b := max (satakeLevel ρ P A) (satakeLevel ρ P B)
  have hA : satakeLevel ρ P A ≤ b - 0 := le_max_left _ _
  have hB : satakeLevel ρ P B ≤ b - 0 := le_max_right _ _
  have := finiteDimensional_hom_of_isSatakeModule hG P ρ b
    (windowModules_member (Nat.zero_le b) hA).1 (windowModules_member (Nat.zero_le b) hB).1
  let F := fun a b (hab : a ≤ b) => memberFunctor ρ P hab
  let L : (A ⟶ B) →ₗ[k] (StableSystem.obj A.obj b ⟶ StableSystem.obj B.obj b) :=
    { toFun := fun f => (liftMap F (Nat.zero_le b) hA hB f).hom
      map_add' := fun f g => by rw [liftMap_add]; rfl
      map_smul' := fun r f => by rw [liftMap_smul]; rfl }
  exact FiniteDimensional.of_injective L fun f g h =>
    liftMap_injective (L := F) (Nat.zero_le b) hA hB (fullyFaithfulMemberFunctor ρ P _)
      (ObjectProperty.hom_ext _ h)

section Comparison

variable {M M' : MonoidalCategory (ρ.SatakeCategory P)}
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (M.tensorObj A B).obj c)))
        (liftPair ρ P A B a b c) n}
  {ψ' : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (M'.tensorObj A B).obj c)))
        (liftPair ρ P A B a b c) n}
  (h : letI := M; IsConvolutionPairing ρ P ψ) (h' : letI := M'; IsConvolutionPairing ρ P ψ')

include hG h h'

/-- **The associativity of convolution is unique.**  Two monoidal structures with convolution
pairings have isomorphic products, naturally and compatibly with the associativity constraints, by
the isomorphisms that take the classes of one to those of the other. -/
theorem exists_comparison_classAlong_eq :
    ∃ i : ∀ (A B : ρ.SatakeCategory P) (_ _ _ : ℕ), M.tensorObj A B ≅ M'.tensorObj A B,
      (∀ A B, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
        ∀ (hT : _root_.LanglandsSatake.satakeLevel ρ P (M.tensorObj A B) ≤ c - a)
          (hT' : _root_.LanglandsSatake.satakeLevel ρ P (M'.tensorObj A B) ≤ c - a),
          SatakeTheory.classAlong hT hT' (i A B a b c).hom (ψ' A B a b c) = ψ A B a b c) ∧
      (∀ A A' B B', ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ (f : A ⟶ A') (g : B ⟶ B'),
        M.tensorHom f g ≫ (i A' B' a b c).hom = (i A B a b c).hom ≫ M'.tensorHom f g) ∧
      ∀ A B D, ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
        (M.associator A B D).hom ≫ (i A (M.tensorObj B D) a c d).hom ≫
            M'.whiskerLeft A (i B D a b c).hom =
          (i (M.tensorObj A B) D a b d).hom ≫ M'.whiskerRight (i A B b c d).hom D ≫
            (M'.associator A B D).hom := by
  obtain ⟨U⟩ := SatakePackage.SatakeTheory.nonempty_universal_graph hG ρ P
    SatakePackage.SatakeTheory.isPentagon_smoothAssociatorSystem
  obtain ⟨R, hR⟩ := exists_productLifts_memberFunctor U h
  obtain ⟨R', hR'⟩ := exists_productLifts_memberFunctor U h'
  have := fun a b c => tensor_additive_graphClassCategory U a b c
  have := fun a b c Y => tensor_obj_additive_graphClassCategory U a b c Y
  have := fun a b c => tensor_linear_graphClassCategory U a b c
  have := fun a b c Y => tensor_obj_linear_graphClassCategory U a b c Y
  have := fun A B => finite_hom_satakeCategory (ρ := ρ) (P := P) hG A B
  obtain ⟨i, hi, hn, ha⟩ :=
    R.exists_comparison R' (fun _ _ hab => fullyFaithfulMemberFunctor ρ P hab) (k := k)
  refine ⟨i, fun A B => ?_, hn, ha⟩
  obtain ⟨n₁, h₁⟩ := hR A B
  obtain ⟨n₂, h₂⟩ := hR' A B
  obtain ⟨n₃, h₃⟩ := hi A B
  obtain ⟨n₄, h₄⟩ := _root_.SatakeTheory.exists_comparison_tensorObj M M' h h' A B
  obtain ⟨n₅, h₅⟩ := R'.exists_isIso A B
  refine ⟨n₁ + n₂ + n₃ + n₄ + n₅ + satakeLevel ρ P A + satakeLevel ρ P B,
    fun a b c hn hn' hT hT' => ?_⟩
  obtain ⟨_, _, f, _, hf, -⟩ := h₄ a b c (by omega) (by omega)
  have hab : a ≤ b := by omega
  have hbc : b ≤ c := by omega
  have hA : satakeLevel ρ P A ≤ c - b := by omega
  have hB : satakeLevel ρ P B ≤ b - a := by omega
  have := h₅ hab hbc hA hB hT' (by omega) (by omega)
  -- the isomorphism is the map that respects the classes, as both have the same lift
  suffices e : f = (i A B a b c).hom by rw [← e]; exact hf
  refine liftMap_injective (hab.trans hbc) hT hT' (fullyFaithfulMemberFunctor ρ P _)
    ((cancel_mono (R'.hom A B hab hbc hA hB hT')).1 (Eq.trans ?_
      (h₃ a b c (by omega) (by omega) hab hbc hA hB hT hT').symm))
  refine liftFamily_injective U ((liftFamily_comp U _ _).trans ?_)
  have l₁ := liftMap_id (L := fun _ _ hab => memberFunctor ρ P hab) hbc hA
  have l₂ := liftMap_id (L := fun _ _ hab => memberFunctor ρ P hab) hab hB
  have hnat : IsNaturalFor (modulePullback (graphComp ρ a b c))
      (externalProduct (graphAmbient ρ b c) (graphAmbient ρ a b)) (graphLift ρ a c)
      (graphLift ρ b c) (graphLift ρ a b) (memberMap ρ P hT hT' f) (𝟙 _) (𝟙 _) (ψ A B a b c)
      (ψ' A B a b c) := (isNaturalFor_iff_of_eq_id rfl rfl).2 hf
  exact (isNaturalFor_iff_of_eq_id l₁ l₂).1
    (isNaturalAt_memberFunctor (h₁ hab hbc hA hB hT (by omega) (by omega))
      (h₂ hab hbc hA hB hT' (by omega) (by omega)) (congrArg (fun t => t.hom) l₁)
        (congrArg (fun t => t.hom) l₂) rfl hnat)

/-- Two monoidal structures with convolution pairings have isomorphic products, naturally and
compatibly with the associativity constraints. -/
theorem exists_comparison_of_isConvolutionPairing :
    ∃ i : ∀ (A B : ρ.SatakeCategory P) (_ _ _ : ℕ), M.tensorObj A B ≅ M'.tensorObj A B,
      (∀ A A' B B', ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c → ∀ (f : A ⟶ A') (g : B ⟶ B'),
        M.tensorHom f g ≫ (i A' B' a b c).hom = (i A B a b c).hom ≫ M'.tensorHom f g) ∧
      ∀ A B D, ∃ n, ∀ a b c d, a + n ≤ b → b + n ≤ c → c + n ≤ d →
        (M.associator A B D).hom ≫ (i A (M.tensorObj B D) a c d).hom ≫
            M'.whiskerLeft A (i B D a b c).hom =
          (i (M.tensorObj A B) D a b d).hom ≫ M'.whiskerRight (i A B b c d).hom D ≫
            (M'.associator A B D).hom :=
  let ⟨i, _, h⟩ := exists_comparison_classAlong_eq hG h h'
  ⟨i, h⟩

end Comparison

end SatakePackage.LanglandsSatake

end
