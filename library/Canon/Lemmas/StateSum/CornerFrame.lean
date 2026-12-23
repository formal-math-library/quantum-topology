/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Resolution
import Canon.Lemmas.StateSum.Rotation
import Canon.Lemmas.StateSum.Graded.Labels
import Canon.Lemmas.StateSum.CornerPairing

/-!
# The triangles of a label family resolve products

The states of a labelled triangle stay dual bases in any order of the corners, so with two sides
fixed and the third running over the labels of a covered degree its vectors resolve the product
of the objects of the two sides.

## Main definitions

* `StateSum.IsStateBases`: dual bases of the states with increasing corners.

## Main results

* `StateSum.IsStateBases.cornerState`: dual bases in any order of the corners.
* `StateSum.Graded.IsLabelFamily.dual`, `covers_dual`: the duals of the labels.
* `StateSum.Graded.IsLabelFamily.isResolution`: dual bases resolve an object of a covered degree.
* `StateSum.Graded.IsLabelFamily.isResolution_vec012`, …: the vectors of the triangles.
-/

open CategoryTheory MonoidalCategory TensorNetwork TensorCat

universe u u₁ v₁ w w'

namespace StateSum

variable {k : Type u} [Field k] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] {tr : ∀ X : C, (X ⟶ X) →ₗ[k] k}

variable {J : Type*} (S : J → C) {I₀ : Type*} [DecidableEq I₀]
  (B : ∀ a b c : J, I₀ → (S b ⟶ S a ⊗ S c)) (B' : ∀ a b c : J, I₀ → (S a ⊗ S c ⟶ S b))

/-- The states in `st a b c` give dual bases of the morphisms of every increasing triangle. -/
structure IsStateBases (tr : ∀ X : C, (X ⟶ X) →ₗ[k] k) (st : J → J → J → Finset I₀) : Prop where
  /-- They give dual pairs. -/
  isDualPair : ∀ a b c, IsDualPair (tracePairing tr (S b) (S a ⊗ S c))
    (fun i : st a b c => B a b c i) fun i : st a b c => B' a b c i
  /-- The pairing is the unit matrix. -/
  tr_comp : ∀ a b c, ∀ i ∈ st a b c, ∀ j ∈ st a b c,
    tr (S b) (B a b c i ≫ B' a b c j) = if i = j then 1 else 0

variable {S B B'} (S' : J → C) (D : ∀ j, TraceDual tr (S j) (S' j))
  {st : J → J → J → Finset I₀} (hst : IsStateBases S B B' tr st)
  (hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X), tr X (f ≫ g) = tr Y (g ≫ f))

include hcyc hst

/-- **The states of a triangle are dual bases in every order of its corners.** -/
theorem IsStateBases.cornerState [MonoidalPreadditive C] [MonoidalLinear k C] (a b c : J)
    (x y z : Fin 3) (h : x ≠ y) (h' : x ≠ z) (h'' : y ≠ z) :
    IsDualPair (tracePairing tr ((labelledEdges S S' D (pairsThree a b c)).obj x z)
        ((labelledEdges S S' D (pairsThree a b c)).obj y z ⊗
          (labelledEdges S S' D (pairsThree a b c)).obj x y))
      (fun i : st a b c => (StateSum.cornerState S S' D B B' a b c i x y z h h' h'').1)
      (fun i : st a b c => (StateSum.cornerState S S' D B B' a b c i x y z h h' h'').2) ∧
    ∀ i ∈ st a b c, ∀ j ∈ st a b c, tr ((labelledEdges S S' D (pairsThree a b c)).obj x z)
      ((StateSum.cornerState S S' D B B' a b c i x y z h h' h'').1 ≫
        (StateSum.cornerState S S' D B B' a b c j x y z h h' h'').2) = if i = j then 1 else 0 := by
  have key : ∀ p q r : Fin 3, p < q → q < r → p = 0 ∧ q = 1 ∧ r = 2 := by decide
  refine ⟨(labelledEdges S S' D (pairsThree a b c)).isDualPair_toOrder hcyc h h' h''
    (fun (i : st a b c) p q r hp hq => increasingState S S' D _ B B' p q r hp hq i) ?_, ?_⟩
  · intro p q r hp hq _
    obtain ⟨rfl, rfl, rfl⟩ := key p q r hp hq
    exact isDualPair_eqToHom (edgeObject_of_lt S S' _ hq) (edgeObject_of_lt S S' _ (hp.trans hq))
      (edgeObject_of_lt S S' _ hp) (hst.isDualPair a b c)
  · intro i hi j hj
    refine (labelledEdges S S' D (pairsThree a b c)).tr_toOrder_comp hcyc _ _ h h' h'' ?_
    intro p q r hp hq _
    obtain ⟨rfl, rfl, rfl⟩ := key p q r hp hq
    constructor <;> refine (tr_eqToHom_comp (tr := tr) (edgeObject_of_lt S S' _ hq)
      (edgeObject_of_lt S S' _ (hp.trans hq)) (edgeObject_of_lt S S' _ hp) _ _).trans ?_
    · exact hst.tr_comp a b c i hi j hj
    · exact (hst.tr_comp a b c j hj i hi).trans (by simp [eq_comm])

namespace Graded.IsLabelFamily

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C]
  {G : Type w'} [Group G] {γ : Grading G C} {deg : J → G}

omit hcyc hst

omit [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C] [PivotalCategoryB C] in
/-- Dual bases of the morphisms from the members into an object of a covered degree resolve it. -/
theorem isResolution [Fintype J] [DecidableEq G] {Z : J → C} {dZ : J → G}
    (hZ : IsLabelFamily k γ dZ Z) {g : G} (hg : Covers γ dZ Z g) {X : C}
    (hX : γ.component g X) (b : ∀ j, I₀ → (Z j ⟶ X)) (b' : ∀ j, I₀ → (X ⟶ Z j))
    (st' : J → Finset I₀)
    (h : ∀ j, IsDualPair (tracePairing tr (Z j) X) (fun i : st' j => b j i)
      (fun i : st' j => b' j i) ∧
      ∀ i ∈ st' j, ∀ i' ∈ st' j, tr (Z j) (b j i ≫ b' j i') = if i = i' then 1 else 0)
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.2 ∈ st' x.1) :
    StateSum.IsResolution s fun x => b x.1 x.2 := by
  have hdeg : ∀ j i, i ∈ st' j → dZ j = g := fun j i hi => by
    by_contra hne
    have h1 := (h j).2 i hi i hi
    rw [γ.eq_zero_of_ne hne (hZ.mem j) hX (b j i), Limits.zero_comp, map_zero, if_pos rfl] at h1
    exact zero_ne_one h1
  obtain ⟨n, a, ha⟩ := hg X hX
  refine isResolution_of_isDualPair tr (Finset.univ.filter fun j => dZ j = g)
    (fun j _ => hZ.exists_smul_id_eq j) (fun i _ j _ hij => hZ.eq_zero i j hij)
    ⟨n, fun m => ⟨⟨(a m).1.1, by simp [(a m).1.2]⟩, (a m).2⟩, ha⟩ b b' st' (fun j _ => (h j).1)
    (fun j _ => (h j).2) s fun x => ?_
  rw [hs]
  simpa using hdeg x.1 x.2

variable (hS : IsLabelFamily k γ deg S) (hinv : ∀ j, Covers γ deg S (deg j)⁻¹)

include hS hinv D

/-- The duals of the labels are the labels again, of the inverse degrees. -/
theorem exists_star_dual : ∃ σ : J ≃ J, ∀ j, deg (σ j) = (deg j)⁻¹ ∧
    Nonempty (S (σ j) ≅ S' j) := by
  obtain ⟨σ, hσ⟩ := hS.exists_star hinv
  refine ⟨σ, fun j => ⟨(hσ j).1, (hσ j).2.map fun e => ?_⟩⟩
  exact e ≪≫ rightDualIso inferInstance (D j).exactPairing

/-- The duals of a label family form one, of the inverse degrees. -/
theorem dual : IsLabelFamily k γ (fun j => (deg j)⁻¹) S' := by
  obtain ⟨σ, hσ⟩ := hS.exists_star_dual S' D hinv
  choose hσ₁ hσ₂ using hσ
  refine ⟨fun j => ?_, fun j => (hS.isSimpleObject (σ j)).of_iso (hσ₂ j).some, fun i j hij f => ?_⟩
  · show γ.component (deg j)⁻¹ (S' j)
    rw [← hσ₁ j]
    exact γ.of_iso (hσ₂ j).some (hS.mem (σ j))
  · rw [← cancel_epi (hσ₂ i).some.hom, ← cancel_mono (hσ₂ j).some.inv, Limits.comp_zero,
      Limits.zero_comp, Category.assoc]
    exact hS.eq_zero _ _ (fun h => hij (σ.injective h)) _

/-- The duals cover the covered degrees. -/
theorem covers_dual {g : G} (hg : Covers γ deg S g) :
    Covers γ (fun j => (deg j)⁻¹) S' g := by
  obtain ⟨σ, hσ⟩ := hS.exists_star_dual S' D hinv
  choose hσ₁ hσ₂ using hσ
  intro X hX
  obtain ⟨n, a, ha⟩ := hg X hX
  have e : ∀ j, S j ≅ S' (σ.symm j) := fun j =>
    eqToIso (congrArg S (σ.apply_symm_apply j).symm) ≪≫ (hσ₂ (σ.symm j)).some
  refine ⟨n, fun m => ⟨⟨σ.symm (a m).1.1, ?_⟩, (a m).2.1 ≫ (e _).hom, (e _).inv ≫ (a m).2.2⟩,
    by simpa using ha⟩
  show (deg (σ.symm (a m).1.1))⁻¹ = g
  rw [← hσ₁, σ.apply_symm_apply]
  exact (a m).1.2

variable [Fintype J] [DecidableEq G]

include hcyc hst hS

omit [RightRigidCategory C] [PivotalCategoryB C] hinv in
/-- The vectors `012` resolve the product of two labels. -/
theorem isResolution_vec012 (a c : J) (hg : Covers γ deg S (deg a * deg c))
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.2 ∈ st a x.1 c) :
    StateSum.IsResolution s fun x => vec012 S S' D B B' a x.1 c x.2 :=
  hS.isResolution hg (γ.tensor_mem (hS.mem a) (hS.mem c)) (fun j i => vec012 S S' D B B' a j c i)
    (fun j i => covec012 S S' D B B' a j c i) _
    (fun j => hst.cornerState S' D hcyc a j c 0 1 2 (by decide) (by decide) (by decide)) s hs

include hinv

/-- The vectors `021` resolve the product of the dual of a label and a label. -/
theorem isResolution_vec021 (a b : J) (hg : Covers γ deg S ((deg a)⁻¹ * deg b))
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.2 ∈ st a b x.1) :
    StateSum.IsResolution s fun x => vec021 S S' D B B' a b x.1 x.2 :=
  hS.isResolution hg (γ.tensor_mem ((hS.dual S' D hinv).mem a) (hS.mem b))
    (fun j i => vec021 S S' D B B' a b j i)
    (fun j i => covec021 S S' D B B' a b j i) _
    (fun j => hst.cornerState S' D hcyc a b j 0 2 1 (by decide) (by decide) (by decide)) s hs

/-- The vectors `102` resolve the product of a label and the dual of a label. -/
theorem isResolution_vec102 (b c : J) (hg : Covers γ deg S (deg b * (deg c)⁻¹))
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.2 ∈ st x.1 b c) :
    StateSum.IsResolution s fun x => vec102 S S' D B B' x.1 b c x.2 :=
  hS.isResolution hg (γ.tensor_mem (hS.mem b) ((hS.dual S' D hinv).mem c))
    (fun j i => vec102 S S' D B B' j b c i)
    (fun j i => covec102 S S' D B B' j b c i) _
    (fun j => hst.cornerState S' D hcyc j b c 1 0 2 (by decide) (by decide) (by decide)) s hs

/-- The vectors `201` resolve the product of a label and the dual of a label by duals. -/
theorem isResolution_vec201 (b c : J) (hg : Covers γ deg S (deg c * (deg b)⁻¹))
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.2 ∈ st x.1 b c) :
    StateSum.IsResolution s fun x => vec201 S S' D B B' x.1 b c x.2 :=
  (hS.dual S' D hinv).isResolution (hS.covers_dual S' D hinv hg)
    (γ.tensor_mem (hS.mem c) ((hS.dual S' D hinv).mem b))
    (fun j i => vec201 S S' D B B' j b c i)
    (fun j i => covec201 S S' D B B' j b c i) _
    (fun j => hst.cornerState S' D hcyc j b c 2 0 1 (by decide) (by decide) (by decide)) s hs

/-- The vectors `210` resolve the product of the duals of two labels by duals. -/
theorem isResolution_vec210 (a c : J) (hg : Covers γ deg S ((deg c)⁻¹ * (deg a)⁻¹))
    (s : Finset (J × I₀)) (hs : ∀ x, x ∈ s ↔ x.2 ∈ st a x.1 c) :
    StateSum.IsResolution s fun x => vec210 S S' D B B' a x.1 c x.2 :=
  (hS.dual S' D hinv).isResolution (hS.covers_dual S' D hinv hg)
    (γ.tensor_mem ((hS.dual S' D hinv).mem c) ((hS.dual S' D hinv).mem a))
    (fun j i => vec210 S S' D B B' a j c i)
    (fun j i => (cornerState S S' D B B' a j c i 2 1 0).2) _
    (fun j => hst.cornerState S' D hcyc a j c 2 1 0 (by decide) (by decide) (by decide)) s hs

end Graded.IsLabelFamily

end StateSum
