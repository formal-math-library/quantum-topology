/-
The manifold after a surgery on necks.
-/
import Canon.Lemmas.Manifold.CutCap
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Riemannian.Surgery.Existence.History

/-!
# The manifold after a surgery

A closed orientable three-manifold `M` is cut along the middle spheres of finitely many disjoint
shells; the rest is the union of an open part `K`, containing the outer halves, and an open part
`D`, containing the inner halves.  Each part is completed by caps to a closed orientable
three-manifold: the one of `K` is the manifold after the surgery, the one of `D` is discarded.

* `Riemannian.Surgery.IsNeck.isLocalDiffeomorphOn`: the parametrisation of a neck.
* `Riemannian.Surgery.IsCapped`: a part completed by caps.
* `Riemannian.Surgery.IsCapped.exists_old`: the identification of the retained part, as in
  `Riemannian.Surgery.History`.
* `Riemannian.Surgery.exists_cappedPart`: the part of a cut and capped manifold over an open part.
* `Riemannian.Surgery.exists_postManifold`: the two completions.  What they say about the topology
  of `M` is in `Proofs.PostTopology`, next to this file.
-/

open Set Metric Topology Function TopologicalSpace Bundle
open scoped Manifold ContDiff

noncomputable section

set_option maxSynthPendingDepth 3

universe u

namespace Riemannian.Surgery

open Coord (Space)

/-- The parametrisation of a neck of quality less than `2` is a local diffeomorphism. -/
theorem IsNeck.isLocalDiffeomorphOn {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Space n) M] [IsManifold (𝓡 n) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (Space n) (fun x : M => TangentSpace (𝓡 n) x)}
    {ε Q : ℝ} {φ : Space n → M} (h : IsNeck g ε Q φ) (hε : ε < 2) :
    IsLocalDiffeomorphOn (𝓡 n) (𝓡 n) ∞ φ (shell n ε⁻¹) := by
  rintro ⟨x, hx⟩
  have hinj := h.injective_mfderiv hε hx
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint ?_ ⟨hinj, ?_⟩
  · filter_upwards [(isOpen_shell n ε⁻¹).mem_nhds hx] with y hy
    exact h.contMDiffOn.contMDiffAt ((isOpen_shell n ε⁻¹).mem_nhds hy)
  · exact (LinearMap.injective_iff_surjective
      (f := ((show Space n →L[ℝ] Space n from mfderiv (𝓡 n) (𝓡 n) φ x) :
        Space n →ₗ[ℝ] Space n))).1 hinj

/-- Finitely many closed caps are closed. -/
theorem isClosed_iUnion_caps {A : Type*} [TopologicalSpace A] [T2Space A]
    [ChartedSpace (Space 3) A] {κ : Type*} [Finite κ] {R : ℝ} {i : κ → Space 3 → A} (hR : 1 < R)
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (Metric.ball 0 R)) :
    IsClosed (⋃ k, i k '' closedBall 0 1) :=
  (isCompact_iUnion fun k =>
    (isCompact_closedBall (0 : Space 3) 1).image_of_continuousOn fun x hx =>
      (hil k ⟨x, Metric.closedBall_subset_ball hR hx⟩).contMDiffAt.continuousAt
        |>.continuousWithinAt).isClosed

/-- The map `j` identifies `B` without the closed caps with the part `K` of `M`, and the outer
half of the `a`-th cap `ψ a` with that of the shell `φ a`. -/
structure IsCapped {M B : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [TopologicalSpace B] [ChartedSpace (Space 3) B] {ι : Type*} (R : ℝ) (φ : ι → Space 3 → M)
    (K : Set M) (j : B → M) (ψ : ι → Space 3 → B) : Prop where
  /-- The caps are parametrised by local diffeomorphisms. -/
  isLocalDiffeomorphOn_cap : ∀ a, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (ψ a) (Metric.ball 0 R)
  /-- The caps are embedded and disjoint. -/
  injOn_cap : InjOn (fun p : ι × Space 3 => ψ p.1 p.2) (univ ×ˢ Metric.ball 0 R)
  /-- Away from the closed caps the identification is a local diffeomorphism. -/
  isLocalDiffeomorphOn : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ a, ψ a '' closedBall 0 1)ᶜ
  /-- There it is injective. -/
  injOn : InjOn j (⋃ a, ψ a '' closedBall 0 1)ᶜ
  /-- Its image is the part. -/
  image_eq : j '' (⋃ a, ψ a '' closedBall 0 1)ᶜ = K
  /-- On the outer half of a cap it is the shell. -/
  apply_cap : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (ψ a x) = φ a x

namespace IsCapped

variable {M B : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M] [TopologicalSpace B]
  [ChartedSpace (Space 3) B] [T2Space B] {ι : Type*} [Finite ι] {R : ℝ} {φ : ι → Space 3 → M}
  {K : Set M} {j : B → M} {ψ : ι → Space 3 → B}

omit [T2Space B] [Finite ι] in
/-- The outer half of a cap is outside the closed caps. -/
theorem apply_notMem (h : IsCapped R φ K j ψ) (hR : 1 < R) {a : ι} {x : Space 3} (hx : 1 < ‖x‖)
    (hx' : ‖x‖ < R) : ψ a x ∉ ⋃ b, ψ b '' closedBall 0 1 := fun hmem => by
  obtain ⟨b, y, hy, hyx⟩ := mem_iUnion.1 hmem
  obtain ⟨-, rfl⟩ := Prod.mk.inj (h.injOn_cap (x₁ := (b, y)) (x₂ := (a, x))
    ⟨trivial, Metric.closedBall_subset_ball hR hy⟩ ⟨trivial, mem_ball_zero_iff.2 hx'⟩ hyx)
  exact (mem_closedBall_zero_iff.1 hy).not_gt hx

/-- The closed caps are closed. -/
theorem isClosed_caps (h : IsCapped R φ K j ψ) (hR : 1 < R) :
    IsClosed (⋃ a, ψ a '' closedBall 0 1) :=
  isClosed_iUnion_caps hR h.isLocalDiffeomorphOn_cap

/-- The identification, as an open partial homeomorphism which is smooth both ways. -/
theorem exists_old [Nonempty B] (h : IsCapped R φ K j ψ) (hR : 1 < R) :
    ∃ old : OpenPartialHomeomorph B M, old.source = (⋃ a, ψ a '' closedBall 0 1)ᶜ ∧
      old.target = K ∧ ⇑old = j ∧ ContMDiffOn (𝓡 3) (𝓡 3) ∞ old old.source ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ old.symm old.target ∧
      ∀ a x, 1 < ‖x‖ → ‖x‖ < R → ψ a x ∈ old.source ∧ old (ψ a x) = φ a x := by
  set s : Set B := (⋃ a, ψ a '' closedBall 0 1)ᶜ
  have hs : IsOpen s := (h.isClosed_caps hR).isOpen_compl
  have himg : IsOpen (j '' s) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← h.isLocalDiffeomorphOn.isLocalHomeomorphOn.map_nhds_eq hx]
    exact Filter.image_mem_map (hs.mem_nhds hx)
  have hcj : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j s := fun x hx =>
    (h.isLocalDiffeomorphOn ⟨x, hx⟩).contMDiffAt.contMDiffWithinAt
  have hcinv : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (invFunOn j s) (j '' s) := by
    rintro _ ⟨x, hx, rfl⟩
    exact (Manifold.isLocalDiffeomorphAt_invFunOn hs h.injOn hx
      (h.isLocalDiffeomorphOn ⟨x, hx⟩)).contMDiffAt.contMDiffWithinAt
  let old : OpenPartialHomeomorph B M :=
    { h.injOn.toPartialEquiv j s with
      open_source := hs
      open_target := himg
      continuousOn_toFun := hcj.continuousOn
      continuousOn_invFun := hcinv.continuousOn }
  exact ⟨old, rfl, h.image_eq, rfl, hcj, hcinv, fun a x hx hx' =>
    ⟨h.apply_notMem hR hx hx', h.apply_cap a x hx hx'⟩⟩

end IsCapped

/-- The shell of width `L` in terms of its outer radius. -/
private theorem shell_eq (L : ℝ) :
    shell 3 L = {x : Space 3 | (Real.exp L)⁻¹ < ‖x‖ ∧ ‖x‖ < Real.exp L} := by
  simp only [shell, Real.exp_neg]

theorem one_lt_rank_space : 1 < Module.rank ℝ (Space 3) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

section Part

variable {M A : Type u} [TopologicalSpace M] [ChartedSpace (Space 3) M]
  [TopologicalSpace A] [T2Space A] [CompactSpace A] [ChartedSpace (Space 3) A]
  {κ : Type*} [Finite κ] {R : ℝ} {j : A → M} {i : κ → Space 3 → A}

omit [CompactSpace A] in
/-- The part of the capped manifold over an open part `S` of the cut one, with its caps. -/
theorem exists_cappedPart (hR : 1 < R)
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (Metric.ball 0 R))
    (hi : InjOn (fun p : κ × Space 3 => i p.1 p.2) (univ ×ˢ Metric.ball 0 R))
    (hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ)
    {S S' : Set M} (hS : IsOpen S) (hS' : IsOpen S') (hd : Disjoint S S')
    (hcov : ∀ x, x ∉ ⋃ k, i k '' closedBall 0 1 → j x ∈ S ∨ j x ∈ S') (P : Set κ)
    (hin : ∀ k ∈ P, ∀ x, 1 < ‖x‖ → ‖x‖ < R → j (i k x) ∈ S)
    (hout : ∀ k ∉ P, ∀ x, 1 < ‖x‖ → ‖x‖ < R → j (i k x) ∈ S') :
    ∃ V : Opens A, IsClosed (V : Set A) ∧
      (∀ x, x ∉ ⋃ k, i k '' closedBall 0 1 → (x ∈ V ↔ j x ∈ S)) ∧
      ∀ k, ∀ x ∈ Metric.ball 0 R, i k x ∈ V ↔ k ∈ P := by
  set C : Set A := ⋃ k, i k '' closedBall 0 1
  have hC : IsClosed C := isClosed_iUnion_caps hR hil
  have hjc : ContinuousOn j Cᶜ := fun x hx =>
    (hjl ⟨x, hx⟩).contMDiffAt.continuousAt.continuousWithinAt
  have hball : ∀ k, IsOpen (i k '' Metric.ball 0 R) := fun k => by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    rw [← (hil k).isLocalHomeomorphOn.map_nhds_eq hx]
    exact Filter.image_mem_map (Metric.isOpen_ball.mem_nhds hx)
  have huniq : ∀ {k l : κ} {x y : Space 3}, ‖x‖ < R → ‖y‖ < R → i k x = i l y →
      k = l ∧ x = y := fun hx hy h => Prod.mk.inj (hi (x₁ := (_, _)) (x₂ := (_, _))
        ⟨trivial, mem_ball_zero_iff.2 hx⟩ ⟨trivial, mem_ball_zero_iff.2 hy⟩ h)
  have houter : ∀ {k : κ} {x : Space 3}, ‖x‖ < R → i k x ∉ C → 1 < ‖x‖ := fun {k x} hx h =>
    lt_of_not_ge fun h' => h (mem_iUnion.2 ⟨k, x, mem_closedBall_zero_iff.2 h', rfl⟩)
  let mk : Set M → Set κ → Set A := fun S P => (Cᶜ ∩ j ⁻¹' S) ∪ ⋃ k ∈ P, i k '' Metric.ball 0 R
  -- membership in a part
  have hmem : ∀ (S S' : Set M) (P : Set κ), Disjoint S S' →
      (∀ k ∈ P, ∀ x, 1 < ‖x‖ → ‖x‖ < R → j (i k x) ∈ S) →
      (∀ k ∉ P, ∀ x, 1 < ‖x‖ → ‖x‖ < R → j (i k x) ∈ S') →
      (∀ x ∉ C, x ∈ mk S P ↔ j x ∈ S) ∧ ∀ k, ∀ x ∈ Metric.ball 0 R, i k x ∈ mk S P ↔ k ∈ P := by
    intro S S' P hd hin hout
    refine ⟨fun x hx => ⟨?_, fun h => .inl ⟨hx, h⟩⟩,
      fun k x hx => ⟨?_, fun h => .inr (mem_biUnion h (mem_image_of_mem _ hx))⟩⟩
    · rintro (⟨-, h⟩ | h)
      · exact h
      · obtain ⟨k, hk, y, hy, rfl⟩ := mem_iUnion₂.1 h
        exact hin k hk y (houter (mem_ball_zero_iff.1 hy) hx) (mem_ball_zero_iff.1 hy)
    · rw [mem_ball_zero_iff] at hx
      rintro (⟨hxC, h⟩ | h)
      · by_contra hk
        exact disjoint_left.1 hd h (hout k hk x (houter hx hxC) hx)
      · obtain ⟨l, hl, y, hy, hyx⟩ := mem_iUnion₂.1 h
        exact (huniq (mem_ball_zero_iff.1 hy) hx hyx).1 ▸ hl
  have hopen : ∀ (S : Set M) (P : Set κ), IsOpen S → IsOpen (mk S P) := fun S P hS =>
    (hjc.isOpen_inter_preimage hC.isOpen_compl hS).union
      (isOpen_biUnion fun k _ => hball k)
  obtain ⟨h1, h2⟩ := hmem S S' P hd hin hout
  obtain ⟨h1', h2'⟩ := hmem S' S Pᶜ hd.symm hout fun k hk => hin k (of_not_not hk)
  refine ⟨⟨mk S P, hopen S P hS⟩, ?_, h1, h2⟩
  have hc : (mk S P)ᶜ = mk S' Pᶜ := by
    ext x
    rw [mem_compl_iff]
    by_cases hx : x ∈ C
    · obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx
      rw [h2 k y (Metric.closedBall_subset_ball hR hy),
        h2' k y (Metric.closedBall_subset_ball hR hy), mem_compl_iff]
    · rw [h1 x hx, h1' x hx]
      exact ⟨(hcov x hx).resolve_left, fun h h' => disjoint_left.1 hd h' h⟩
  exact isOpen_compl_iff.1 (hc ▸ hopen S' Pᶜ hS')

omit [T2Space A] [CompactSpace A] in
/-- The part of the capped manifold over `K` is capped by one of the caps of every shell. -/
private theorem exists_isCapped {ι : Type} [Finite ι] (hR : 1 < R)
    {i : ι × Bool → Space 3 → A}
    (hil : ∀ k, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (i k) (Metric.ball 0 R))
    (hi : InjOn (fun p : (ι × Bool) × Space 3 => i p.1 p.2) (univ ×ˢ Metric.ball 0 R))
    (hjl : IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ j (⋃ k, i k '' closedBall 0 1)ᶜ)
    (hj : InjOn j (⋃ k, i k '' closedBall 0 1)ᶜ)
    {K : Set M} (hK : K ⊆ j '' (⋃ k, i k '' closedBall 0 1)ᶜ) {V : Opens A}
    (hV : ∀ x, x ∉ ⋃ k, i k '' closedBall 0 1 → (x ∈ V ↔ j x ∈ K)) (b : Bool)
    (hVi : ∀ k, ∀ x ∈ Metric.ball 0 R, i k x ∈ V ↔ k ∈ {k : ι × Bool | k.2 = b})
    {φ : ι → Space 3 → M} (hφ : ∀ a x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, b) x) = φ a x) :
    ∃ ψ : ι → Space 3 → V, IsCapped R φ K (fun x : V => j x) ψ := by
  classical
  have hR0 : (0 : Space 3) ∈ Metric.ball (0 : Space 3) R := Metric.mem_ball_self (one_pos.trans hR)
  let ψ : ι → Space 3 → V := fun a x =>
    if hx : x ∈ Metric.ball (0 : Space 3) R then ⟨i (a, b) x, (hVi _ x hx).2 rfl⟩
    else ⟨i (a, b) 0, (hVi _ 0 hR0).2 rfl⟩
  have hψ : ∀ a, ∀ x ∈ Metric.ball (0 : Space 3) R, (ψ a x : A) = i (a, b) x := fun a x hx => by
    simp only [ψ, dif_pos hx]
  have hcaps : (⋃ a, ψ a '' closedBall 0 1)ᶜ =
      (Subtype.val ⁻¹' (⋃ k, i k '' closedBall 0 1)ᶜ : Set V) := by
    rw [preimage_compl]
    congr 1
    ext v
    simp only [mem_iUnion, mem_image, mem_preimage]
    constructor
    · rintro ⟨a, x, hx, rfl⟩
      exact ⟨(a, b), x, hx, (hψ a x (Metric.closedBall_subset_ball hR hx)).symm⟩
    · rintro ⟨⟨a, c⟩, x, hx, hxv⟩
      obtain rfl : c = b := (hVi (a, c) x (Metric.closedBall_subset_ball hR hx)).1 (hxv ▸ v.2)
      exact ⟨a, x, hx, Subtype.ext ((hψ a x (Metric.closedBall_subset_ball hR hx)).trans hxv)⟩
  have hval := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := (∞ : WithTop ℕ∞)) V
  refine ⟨ψ, fun a => ?_, ?_, ?_, ?_, ?_, fun a x hx hx' => ?_⟩
  · rintro ⟨x, hx⟩
    refine Manifold.isLocalDiffeomorphAt_of_comp_left Subtype.val_injective (hval _) ?_
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq (hil (a, b) ⟨x, hx⟩) ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy using (hψ a y hy).symm
  · rintro ⟨a, x⟩ ⟨-, hx⟩ ⟨a', x'⟩ ⟨-, hx'⟩ h
    have h' := congrArg Subtype.val h
    simp only [hψ a x hx, hψ a' x' hx'] at h'
    obtain ⟨hk, rfl⟩ := Prod.mk.inj (hi (x₁ := ((a, b), x)) (x₂ := ((a', b), x'))
      ⟨trivial, hx⟩ ⟨trivial, hx'⟩ h')
    rw [(Prod.mk.inj hk).1]
  · rw [hcaps]
    rintro ⟨v, hv⟩
    exact (hval v).comp (𝓡 3) M (hjl ⟨v.1, hv⟩)
  · rw [hcaps]
    exact fun v hv w hw h => Subtype.ext (hj hv hw h)
  · rw [hcaps]
    refine Subset.antisymm ?_ fun y hy => ?_
    · rintro _ ⟨v, hv, rfl⟩
      exact (hV v hv).1 v.2
    · obtain ⟨x, hx, rfl⟩ := hK hy
      exact ⟨⟨x, (hV x hx).2 hy⟩, hx, rfl⟩
  · rw [hψ a x (mem_ball_zero_iff.2 hx')]
    exact hφ a x hx hx'

end Part

/-- **The manifold after a surgery.**  A closed orientable three-manifold cut along the middle
spheres of finitely many disjoint shells, with a part `K` on the outer and a part `D` on the inner
sides, gives two closed orientable three-manifolds, the completions of `K` and of `D` by caps:
the one after the surgery and the discarded one. -/
theorem exists_postManifold (M : ClosedThree.{u}) {ι : Type} [Finite ι]
    {φ : ι → Space 3 → M.carrier} {L : ℝ} (hL : 0 < L)
    (hφ : ∀ a, IsLocalDiffeomorphOn (𝓡 3) (𝓡 3) ∞ (φ a) (shell 3 L))
    (hinj : InjOn (fun p : ι × Space 3 => φ p.1 p.2) (univ ×ˢ shell 3 L))
    {K D : Set M.carrier} (hK : IsOpen K) (hD : IsOpen D) (hKD : Disjoint K D)
    (hu : K ∪ D = (⋃ a, φ a '' sphere 0 1)ᶜ)
    (hout : ∀ a, ∀ x ∈ shell 3 L, 1 < ‖x‖ → φ a x ∈ K)
    (hin : ∀ a, ∀ x ∈ shell 3 L, ‖x‖ < 1 → φ a x ∈ D) :
    ∃ (B C : ClosedThree.{u}) (jB : B.carrier → M.carrier) (ψ : ι → Space 3 → B.carrier)
      (jC : C.carrier → M.carrier) (ψ' : ι → Space 3 → C.carrier),
      IsCapped (Real.exp L) φ K jB ψ ∧
      IsCapped (Real.exp L) (fun a x => φ a (EuclideanGeometry.inversion 0 1 x)) D jC ψ' := by
  set R := Real.exp L
  have hR : 1 < R := Real.one_lt_exp_iff.2 hL
  have hsh := shell_eq L
  rw [hsh] at hφ hinj hout hin
  have : Nontrivial (Space 3) := rank_pos_iff_nontrivial.1 (zero_lt_one.trans one_lt_rank_space)
  obtain ⟨A, _, _, _, j, i, hT2, hcpt, hil, hi, hjl, hj, hjS, hjt, hjf, hor⟩ :=
    Manifold.exists_cutCapped hR hφ hinj
  obtain ⟨oA⟩ := hor one_lt_rank_space M.orientable
  have hjS' : ∀ x, x ∉ ⋃ k, i k '' closedBall 0 1 → j x ∈ K ∨ j x ∈ D := fun x hx =>
    (mem_union _ _ _).1 (hu.symm ▸ hjS.subset (mem_image_of_mem j hx))
  have hinv : ∀ x : Space 3, 1 < ‖x‖ → ‖x‖ < R →
      (R⁻¹ < ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ ∧
        ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ < R) ∧
      ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ < 1 := fun x h1 h2 => by
    have hn : ‖EuclideanGeometry.inversion (0 : Space 3) 1 x‖ = ‖x‖⁻¹ := by
      simpa using EuclideanGeometry.dist_inversion_center (0 : Space 3) x 1
    rw [hn]
    exact ⟨⟨inv_strictAnti₀ (one_pos.trans h1) h2, (inv_lt_one_of_one_lt₀ h1).trans hR⟩,
      inv_lt_one_of_one_lt₀ h1⟩
  have hKin : ∀ (a : ι) x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, true) x) ∈ K := fun a x h1 h2 => by
    rw [hjt a x h1 h2]
    exact hout a x ⟨(inv_lt_one_of_one_lt₀ hR).trans h1, h2⟩ h1
  have hDin : ∀ (a : ι) x, 1 < ‖x‖ → ‖x‖ < R → j (i (a, false) x) ∈ D := fun a x h1 h2 => by
    rw [hjf a x h1 h2]
    exact hin a _ (hinv x h1 h2).1 (hinv x h1 h2).2
  obtain ⟨V, hVc, hV, hVi⟩ := exists_cappedPart hR hil hi hjl hK hD hKD hjS' {k | k.2 = true}
    (by rintro ⟨a, _⟩ rfl; exact hKin a)
    (by rintro ⟨a, _ | _⟩ hk; exacts [hDin a, absurd rfl hk])
  obtain ⟨W, hWc, hW, hWi⟩ := exists_cappedPart hR hil hi hjl hD hK hKD.symm
    (fun x hx => (hjS' x hx).symm) {k | k.2 = false}
    (by rintro ⟨a, _⟩ rfl; exact hDin a)
    (by rintro ⟨a, _ | _⟩ hk; exacts [absurd rfl hk, hKin a])
  have hsub : K ∪ D ⊆ j '' (⋃ k, i k '' closedBall 0 1)ᶜ := by rw [hjS, hu]
  obtain ⟨ψ, hψ⟩ := exists_isCapped hR hil hi hjl hj (subset_union_left.trans hsub) hV true hVi
    (φ := φ) hjt
  obtain ⟨ψ', hψ'⟩ := exists_isCapped hR hil hi hjl hj (subset_union_right.trans hsub) hW false hWi
    (φ := fun a x => φ a (EuclideanGeometry.inversion 0 1 x)) hjf
  have : CompactSpace V := isCompact_iff_compactSpace.1 hVc.isCompact
  have : CompactSpace W := isCompact_iff_compactSpace.1 hWc.isCompact
  exact ⟨{ carrier := V, orientable := ⟨oA.restrictOpens V⟩ },
    { carrier := W, orientable := ⟨oA.restrictOpens W⟩ }, _, ψ, _, ψ', hψ, hψ'⟩

end Riemannian.Surgery

end
