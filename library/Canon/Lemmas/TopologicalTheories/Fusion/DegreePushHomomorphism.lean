/-
The monoidal homomorphism of a twisted grading restricted along a homomorphism.
-/
import Canon.Lemmas.TopologicalTheories.Fusion.DegreePushMonoidal
import Canon.Lemmas.HigherFusion.FusionTwo.GradedTwoVect.Twist

/-!
# The axioms of the restriction of a twisted grading

The data of the pushforward of degrees satisfy both axioms of a monoidal homomorphism when the
cocycle of the source is the restriction of that of the target.

## Main definitions

* `FarTopology.Fusion.degreePushHomomorphism`: the monoidal homomorphism.
-/

universe u v v'

open CategoryTheory Bicategory HigherFusion GradedTwoVect
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans Classical

noncomputable section

namespace FarTopology.Fusion

variable {k : Type u} [Field k] {G : Type v} [Group G] {Γ : Type v'} [Group Γ] (φ : G →* Γ)
  {θ : (Fin 4 → G) → kˣ} {ω : (Fin 4 → Γ) → kˣ} (hθ : IsNormalizedCocycle θ)
  (hω : IsNormalizedCocycle ω)

instance isPlain_degChi_naturality {P Q : GradedTwoVect k G × GradedTwoVect k G} (p : P ⟶ Q) :
    IsPlain ((degChi (k := k) φ).hom.naturality p).hom :=
  isPlain_reindex_naturality (isReindexing_degreePush φ) p

/-- The associativity cell of the pushforward has all coefficients one. -/
theorem scalesBy_degOmega (A B C : GradedTwoVect k G) :
    ScalesBy (degOmega k φ A B C).hom fun _ => 1 :=
  @ScalesBy.of_isPlain _ _ _ _ _ _ _ _ (isPlain_monoIso _ _ _)

/-- The four degrees of a pushforward. -/
theorem quadDeg_degreePush (A B C D : GradedTwoVect k G)
    (x : ((A.ι × B.ι) × C.ι) × D.ι) :
    quadDeg ((degreePush φ).obj A) ((degreePush φ).obj B) ((degreePush φ).obj C)
        ((degreePush φ).obj D) x = fun i => φ (quadDeg A B C D x i) := by
  funext i
  fin_cases i <;> rfl

/-- A pushed forward functor moves the simple objects as before. -/
theorem moves_degreePush_map {X Y : GradedTwoVect k G} {f : X ⟶ Y} {ψ : X.ι → Y.ι}
    (h : Moves f ψ) : Moves ((degreePush φ).map f) ψ :=
  h

/-- The comparison of the pushforward fixes the simple objects. -/
theorem moves_degChi (P : GradedTwoVect k G × GradedTwoVect k G) :
    Moves ((degChi (k := k) φ).hom.app P) fun x => x :=
  fun _ => rfl

-- The two pastings of (HTA1) are weighed cell by cell.
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The axiom (HTA1) is the restriction of the cocycle. -/
theorem degreePushData_hta1 (h : ∀ g, θ g = ω fun i => φ (g i)) :
    (degreePushData φ hθ hω).HTA1 (monoidal θ hθ) (monoidal ω hω) := by
  intro A B C D
  unfold TensorComparison.hta1Left TensorComparison.hta1Right TensorComparison.ωFig
    TensorComparison.χNat TensorComparison.χApp Pseudofunctor.mapComp₃
    TensorAssociator.tensorIso33 TensorAssociator.tensorNat TensorComparison.hta1Source
    TensorComparison.hta1Target TensorComparison.χApp idNat
  dsimp only [degreePushData, monoidal, tensorComparisonNat]
  unfold bicategoricalComp
  apply ScalesBy.eq
  case hg =>
    repeat' first
      | exact Function.injective_id
      | apply injective_src_comp
  case hη =>
    repeat' first
      | with_reducible exact scalesBy_degOmega φ _ _ _
      | with_reducible exact scalesBy_pentagonator _ _ _ _ _
      | with_reducible apply scalesBy_degreePush_map₂
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_degChi φ _
      | exact moves_assocApp _ _ _ rfl
      | apply moves_degreePush_map
      | apply Moves.comp
      | apply moves_tensorHom
  case hθ =>
    repeat' first
      | with_reducible exact scalesBy_degOmega φ _ _ _
      | with_reducible exact scalesBy_pentagonator _ _ _ _ _
      | with_reducible apply scalesBy_degreePush_map₂
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.whiskerLeft
      | with_reducible apply ScalesBy.trans
      | with_reducible apply ScalesBy.symm
      | with_reducible apply ScalesBy.inv
      | with_reducible apply scalesBy_tensorHomIso
      | with_reducible apply scalesBy_whiskerLeftIso
      | exact ScalesBy.of_isPlain _
      | exact moves_id _
      | exact moves_degChi φ _
      | exact moves_assocApp _ _ _ rfl
      | apply moves_degreePush_map
      | apply Moves.comp
      | apply moves_tensorHom
  rintro ⟨⟨⟨a, b⟩, c⟩, d⟩
  simp only [inv_one, one_mul, mul_one]
  rw [h]
  exact congrArg (fun z => ((ω z : kˣ) : k)) (quadDeg_degreePush φ A B C D _)

instance isPlain_rUnitIso {H : Type*} [Group H] (A : GradedTwoVect k H) :
    IsPlain ((tensorUnit k H).rUnitIso A).hom :=
  isPlain_reindex_unit_inv (isReindexing_rightUnit k H) A

instance isPlain_rCounitIso {H : Type*} [Group H] (A : GradedTwoVect k H) :
    IsPlain ((tensorUnit k H).rCounitIso A).hom :=
  isPlain_reindex_counit (isReindexing_rightUnit k H) A

instance isPlain_middleApp {H : Type*} [Group H] (A B : GradedTwoVect k H) :
    IsPlain ((twoUnitors k H).middleApp A B).hom := by
  have : IsPlain ((twoUnitors k H).mu A B).hom := isPlain_monoIso _ _ _
  exact isPlain_symm ((twoUnitors k H).mu A B)

-- The two pastings of (HTA2) relabel cell by cell.
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency false in
/-- The axiom (HTA2) holds, all its cells relabelling summands. -/
theorem degreePushData_hta2 :
    (degreePushData φ hθ hω).HTA2 (monoidal θ hθ) (monoidal ω hω) := by
  intro A B
  unfold TensorComparison.hta2Left TensorComparison.hta2Right TensorComparison.ωFig
    TensorComparison.γFig TensorComparison.δFig
    TensorComparison.χNat TensorComparison.χApp Pseudofunctor.mapComp₃
    TensorAssociator.tensorIso13 TensorComparison.hta2Source
    TensorComparison.χApp TwoUnitors.μFig
  dsimp only [degreePushData, monoidal, tensorComparisonNat, degGamma, degDelta, degOmega]
  unfold bicategoricalComp
  apply ScalesBy.eq
  case hη =>
    repeat' first
      | with_reducible apply scalesBy_degreePush_map₂
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.trans
      | exact ScalesBy.of_isPlain _
  case hθ =>
    repeat' first
      | with_reducible apply scalesBy_degreePush_map₂
      | with_reducible apply ScalesBy.comp
      | with_reducible apply ScalesBy.whiskerRight
      | with_reducible apply ScalesBy.trans
      | exact ScalesBy.of_isPlain _
  case hg =>
    exact Function.injective_id
  intro x
  simp

/-- A homomorphism of groups gives a monoidal homomorphism from the 2-vector spaces twisted by
the restricted cocycle. -/
def degreePushHomomorphism (h : ∀ g, θ g = ω fun i => φ (g i)) :
    MonoidalHomomorphism (monoidal θ hθ) (monoidal ω hω) :=
  MonoidalHomomorphism.ofData (degreePushData φ hθ hω) (degreePushData_hta1 φ hθ hω h)
    (degreePushData_hta2 φ hθ hω)

/-- The restriction of a normalised cocycle along a homomorphism is normalised. -/
theorem isNormalizedCocycle_restrict (hω : IsNormalizedCocycle ω) :
    IsNormalizedCocycle fun g : Fin 4 → G => ω fun i => φ (g i) := by
  refine ⟨fun g => ?_, fun g hg => ?_⟩
  · have e : ∀ j : Fin (4 + 1), (fun i => φ (Fin.contractNth j (· * ·) g i)) =
        Fin.contractNth j (· * ·) fun i => φ (g i) := by
      intro j
      funext i
      unfold Fin.contractNth
      split_ifs <;> simp
    refine Eq.trans ?_ (hω.isMulCocycleOf fun i => φ (g i))
    simp only [groupCohomology.mulCoboundaryOf, MonoidHom.one_apply, MulAut.one_apply, e]
  · obtain ⟨i, hi⟩ := hg
    exact hω.apply_eq_one _ ⟨i, by rw [hi, map_one]⟩

end FarTopology.Fusion

end
