import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Prepare
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Stabilise.Squash

/-!
# Discs of the bent side

Discs of the first side whose rims lie over the outside of the bend can be taken outside the ball,
hence in the bent side and apart from any disc inside the ball.

## Main results

* `IsBentOver.boundDisjointDiscsIn_cons`: a disc inside the ball added to disjoint discs, on either
  side.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [IsManifold (𝓡 3) ∞ X] [T2Space X] {F : Type} [TopologicalSpace F]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] {C : F × ℝ → X} {U V : Set X}
  {π : EuclideanSpace ℝ (Fin 2) → F} {e : PlaneLine → X} {h : PlaneLine → ℝ} {B : ℝ}

namespace IsBentOver

omit [IsManifold (𝓡 3) ∞ X] [T2Space X] in
/-- The rims over the outside meet the copy only on the plane, out of the ball. -/
theorem rim_outside (H : IsBentOver C U V π e h B) (hC : IsSideCollar C U) {S : Set F}
    (hS : S ⊆ bentOutside π B) (z : PlaneLine) (hz : e z ∈ (fun p => C (p, 0)) '' S) :
    z.2 = 0 ∧ B < planeLineSq z := by
  obtain ⟨p, hp, he⟩ := hz
  obtain ⟨h2, hπ⟩ := H.eq_of_apply_eq hC he
  refine ⟨h2, lt_of_not_ge fun hle => hS hp ⟨z.1, show ‖z.1‖ ^ 2 ≤ B + 2 from ?_, hπ⟩⟩
  simp only [planeLineSq, h2] at hle
  linarith

/-- Adding a disc of the ball to disjoint discs with rims over the outside, for sets agreeing off
the ball of which the first is a half space in the copy. -/
private theorem boundDisjointDiscsIn_cons_aux (H : IsBentOver C U V π e h B)
    (hC : IsSideCollar C U) {P Q : Set X}
    (hside : (∀ z, e z ∈ P ↔ z.2 < 0) ∨ ∀ z : PlaneLine, e z ∈ P ↔ 0 < z.2)
    (hPQ : ∀ x ∈ P, (∀ z, planeLineSq z ≤ B → x ≠ e z) → x ∈ Q) {W₀ : Set PlaneLine}
    (hW₀ : ∀ z ∈ W₀, e z ∈ Q ∧ planeLineSq z < B) {g : ℕ} {S : Fin g → Set F}
    (hS : ∀ i, S i ⊆ bentOutside π B)
    (hd : BoundDisjointDiscsIn P fun i => (fun p => C (p, 0)) '' S i) {T : Set PlaneLine}
    (hTB : ∀ z ∈ T, planeLineSq z < B) (hT : BoundsPlaneDiscIn W₀ T) :
    BoundDisjointDiscsIn Q (Fin.cons (e '' T) fun i => (fun p => C (p, 0)) '' S i) := by
  obtain ⟨W, hW, hWd⟩ := hd.exists_avoiding (B := B) (V := Q) H.isLocalDiffeomorph H.injective hside
    hPQ fun i z hz => H.rim_outside hC (hS i) z hz
  refine ⟨Fin.cons (e '' {z | planeLineSq z ≤ B}) fun i => W i \ e '' {z | planeLineSq z ≤ B},
    fun i j hij => ?_, fun i => ?_⟩
  · cases i using Fin.cases <;> cases j using Fin.cases
    · exact absurd rfl hij
    · simpa using disjoint_sdiff_right
    · simpa using disjoint_sdiff_left
    · simp only [Fin.cons_succ]
      exact (hW fun e' => hij (congrArg Fin.succ e')).mono sdiff_subset sdiff_subset
  · cases i using Fin.cases with
    | zero =>
      simp only [Fin.cons_zero]
      exact ⟨image_mono fun z hz => (hTB z hz).le, hT.image H.isLocalDiffeomorph H.injective
        fun z hz => ⟨(hW₀ z hz).1, z, (hW₀ z hz).2.le, rfl⟩⟩
    | succ i =>
      simp only [Fin.cons_succ]
      obtain ⟨hsub, d, hd, himm, hinj, hrim, hin⟩ := hWd i
      refine ⟨fun x hx => ⟨hsub hx, fun ⟨z, hz, e'⟩ => ?_⟩, d, hd, himm, hinj, hrim,
        fun x hx => ⟨(hin hx).1.1, (hin hx).2, (hin hx).1.2⟩⟩
      exact not_le.2 (H.rim_outside hC (hS i) z (e'.symm ▸ hx)).2 hz

/-- A disc inside the ball under the bent level, with disjoint discs of the first side whose rims
are over the outside, gives disjoint discs of the bent side; and likewise above. -/
theorem boundDisjointDiscsIn_cons (H : IsBentOver C U V π e h B) (hC : IsSideCollar C U)
    {g : ℕ} {S : Fin g → Set F} (hS : ∀ i, S i ⊆ bentOutside π B) {T : Set PlaneLine}
    (hTB : ∀ z ∈ T, planeLineSq z < B) :
    (BoundDisjointDiscsIn U (fun i => (fun p => C (p, 0)) '' S i) →
      BoundsPlaneDiscIn {z | h z < 0 ∧ planeLineSq z < B} T →
      BoundDisjointDiscsIn V (Fin.cons (e '' T) fun i => (fun p => C (p, 0)) '' S i)) ∧
    (BoundDisjointDiscsIn (closure U)ᶜ (fun i => (fun p => C (p, 0)) '' S i) →
      BoundsPlaneDiscIn {z | 0 < h z ∧ planeLineSq z < B} T →
      BoundDisjointDiscsIn (closure V)ᶜ (Fin.cons (e '' T) fun i => (fun p => C (p, 0)) '' S i)) :=
  ⟨fun hd hT => H.boundDisjointDiscsIn_cons_aux hC (.inl H.mem_iff)
      (fun x hx hoff => (H.eqOff x hoff).2 hx) (fun z hz => ⟨(H.mem_bent z).2 hz.1, hz.2⟩) hS hd hTB
      hT,
    fun hd hT => H.boundDisjointDiscsIn_cons_aux hC
      (.inr fun z => by rw [mem_compl_iff, H.mem_closure_base_iff, not_le])
      (fun x (hx : x ∈ (closure U)ᶜ) hoff => fun h => hx ((H.mem_closure_iff_off hoff).1 h))
      (fun z hz => ⟨fun h => not_le.2 hz.1 ((H.mem_closure_iff z).1 h), hz.2⟩) hS hd hTB hT⟩

end IsBentOver

end Canon
