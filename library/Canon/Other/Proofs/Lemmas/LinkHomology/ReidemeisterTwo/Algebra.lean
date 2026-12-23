import Canon.Other.Proofs.Lemmas.LinkHomology.Splitting
import Mathlib.LinearAlgebra.Prod
import Mathlib.Order.SupIndep

/-!
# Splitting a square of complexes

A complex in four parts, `00`, `10`, `01` and `11`, in which the edge from `00` into part of `10`
and the edge from the rest of `10` to `11` are bijective splits into a copy of the part `01` and
two acyclic subcomplexes. This is the linear algebra of the second Reidemeister move.
-/

namespace Canon.LinkHomology

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- A complex cut into four parts by `pr : Bool × Bool → End M`, with a section `u` of the edge
from `10` to `11` and a retraction `r` of the edge from `00` to `10` that kills the image of `u`. -/
structure IsCancellableSquare (d u r : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : Prop where
  d_d : ∀ v, d (d v) = 0
  pr_pr : ∀ i j v, pr i (pr j v) = if i = j then pr j v else 0
  pr_sum : ∀ v, pr (false, false) v + pr (true, false) v + pr (false, true) v +
    pr (true, true) v = v
  pr_d_pr : ∀ i j, ¬ i ≤ j → ∀ v, pr j (d (pr i v)) = 0
  pr_u : ∀ v, pr (true, false) (u v) = u v
  u_pr : ∀ v, u (pr (true, true) v) = u v
  d_u₁₁ : ∀ v, pr (true, true) (d (u v)) = pr (true, true) v
  d_u₁₀ : ∀ v, pr (true, false) (d (u v)) = -u (d (pr (true, true) v))
  pr_r : ∀ v, pr (false, false) (r v) = r v
  r_pr : ∀ v, r (pr (true, false) v) = r v
  r_d : ∀ v, r (pr (true, false) (d (pr (false, false) v))) = pr (false, false) v
  r_u : ∀ v, r (u v) = 0
  mem_range_u : ∀ v, r v = 0 → pr (true, false) v ∈ LinearMap.range u

namespace IsCancellableSquare

variable {d u r : M →ₗ[R] M} {pr : Bool × Bool → M →ₗ[R] M}

theorem pr_self (h : IsCancellableSquare d u r pr) (i : Bool × Bool) (v : M) :
    pr i (pr i v) = pr i v := by rw [h.pr_pr, if_pos rfl]

theorem pr_ne (h : IsCancellableSquare d u r pr) {i j : Bool × Bool} (hij : i ≠ j) (v : M) :
    pr i (pr j v) = 0 := by rw [h.pr_pr, if_neg hij]

theorem pr_d_of_not_le (h : IsCancellableSquare d u r pr) {i j : Bool × Bool} (hij : ¬ i ≤ j)
    {v : M} (hv : pr i v = v) : pr j (d v) = 0 := by
  have := h.pr_d_pr i j hij v
  rwa [hv] at this

theorem pr_u_ne (h : IsCancellableSquare d u r pr) {i : Bool × Bool} (hi : i ≠ (true, false))
    (v : M) : pr i (u v) = 0 := by
  rw [← h.pr_u v, h.pr_ne hi]

theorem d_pr₁₁ (h : IsCancellableSquare d u r pr) (v : M) :
    pr (true, true) (d (pr (true, true) v)) = d (pr (true, true) v) := by
  conv_rhs => rw [← h.pr_sum (d (pr (true, true) v)),
    h.pr_d_pr _ (false, false) (by decide), h.pr_d_pr _ (true, false) (by decide),
    h.pr_d_pr _ (false, true) (by decide)]
  simp

theorem d_u (h : IsCancellableSquare d u r pr) (v : M) :
    d (u v) = pr (true, true) v - u (d (pr (true, true) v)) := by
  conv_lhs => rw [← h.pr_sum (d (u v)),
    h.pr_d_of_not_le (j := (false, false)) (by decide) (h.pr_u v),
    h.pr_d_of_not_le (j := (false, true)) (by decide) (h.pr_u v), h.d_u₁₀, h.d_u₁₁]
  abel

/-- The map `z ↦ z + α z` of the part `01` onto the surviving summand. -/
def survivor (d u : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : M →ₗ[R] M :=
  pr (false, true) - u ∘ₗ pr (true, true) ∘ₗ d ∘ₗ pr (false, true)

theorem survivor_apply (v : M) :
    survivor d u pr v = pr (false, true) v - u (pr (true, true) (d (pr (false, true) v))) := rfl

theorem pr₀₁_survivor (h : IsCancellableSquare d u r pr) (v : M) :
    pr (false, true) (survivor d u pr v) = pr (false, true) v := by
  simp [survivor_apply, h.pr_self, h.pr_u_ne]

theorem survivor_pr₀₁ (h : IsCancellableSquare d u r pr) (v : M) :
    survivor d u pr (pr (false, true) v) = survivor d u pr v := by
  simp [survivor_apply, h.pr_self]

/-- On the surviving summand the differential is that of the part `01`. -/
theorem d_survivor (h : IsCancellableSquare d u r pr) (v : M) :
    d (survivor d u pr v) =
      survivor d u pr (pr (false, true) (d (pr (false, true) v))) := by
  set z := pr (false, true) v
  set c := pr (true, true) (d z)
  have hz : pr (false, true) z = z := h.pr_self _ _
  have hdz : d z = pr (false, true) (d z) + c := by
    conv_lhs => rw [← h.pr_sum (d z), h.pr_d_of_not_le (j := (false, false)) (by decide) hz,
      h.pr_d_of_not_le (j := (true, false)) (by decide) hz]
    simp [c]
  have hc : pr (true, true) (d (pr (false, true) (d z))) = -d c := by
    have h0 := congrArg (pr (true, true)) (h.d_d z)
    rw [hdz, map_add, map_add, map_zero] at h0
    have hdc : pr (true, true) (d c) = d c := h.d_pr₁₁ _
    rw [hdc] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hcc : pr (true, true) c = c := h.pr_self _ _
  rw [survivor_apply v, map_sub, h.d_u, hcc, survivor_apply, h.pr_self, hc, map_neg, sub_neg_eq_add]
  nth_rw 1 [hdz]
  abel

/-- The first summand, `{z + α z}`. -/
def summand₁ (d u : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : Submodule R M :=
  LinearMap.range (survivor d u pr)

/-- The second summand, the part `00` and its differentials. -/
def summand₂ (d : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : Submodule R M :=
  LinearMap.range (pr (false, false)) ⊔ (LinearMap.range (pr (false, false))).map d

/-- The third summand, the part `11` and its image under `u`. -/
def summand₃ (u : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : Submodule R M :=
  LinearMap.range (pr (true, true)) ⊔ (LinearMap.range (pr (true, true))).map u

theorem mem_summand₂ {v : M} :
    v ∈ summand₂ d pr ↔ ∃ a b, pr (false, false) a + d (pr (false, false) b) = v := by
  constructor
  · intro hv
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    exact ⟨a, b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    exact add_mem (Submodule.mem_sup_left ⟨a, rfl⟩)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem ⟨b, rfl⟩))

theorem mem_summand₃ (h : IsCancellableSquare d u r pr) {v : M} :
    v ∈ summand₃ u pr ↔ ∃ a b, pr (true, true) a + u b = v := by
  constructor
  · intro hv
    obtain ⟨_, ⟨a, rfl⟩, _, ⟨_, ⟨b, rfl⟩, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
    exact ⟨a, pr (true, true) b, rfl⟩
  · rintro ⟨a, b, rfl⟩
    rw [← h.u_pr b]
    exact add_mem (Submodule.mem_sup_left ⟨a, rfl⟩)
      (Submodule.mem_sup_right (Submodule.mem_map_of_mem ⟨b, rfl⟩))

theorem map_d_summand₁ (h : IsCancellableSquare d u r pr) :
    (summand₁ d u pr).map d ≤ summand₁ d u pr := by
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  rw [h.d_survivor]
  exact ⟨_, rfl⟩

theorem map_d_summand₂ (h : IsCancellableSquare d u r pr) :
    (summand₂ d pr).map d ≤ summand₂ d pr := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, b, rfl⟩ := mem_summand₂.1 hv
  exact mem_summand₂.2 ⟨0, a, by simp [h.d_d]⟩

theorem map_d_summand₃ (h : IsCancellableSquare d u r pr) :
    (summand₃ u pr).map d ≤ summand₃ u pr := by
  rintro _ ⟨v, hv, rfl⟩
  obtain ⟨a, b, rfl⟩ := h.mem_summand₃.1 hv
  refine h.mem_summand₃.2 ⟨d (pr (true, true) a) + pr (true, true) b, -(d (pr (true, true) b)), ?_⟩
  rw [map_add, map_add, map_neg, h.d_pr₁₁, h.pr_self, h.d_u]
  abel

theorem acyclic_summand₂ (h : IsCancellableSquare d u r pr) :
    IsAcyclicSubcomplex d (summand₂ d pr) := by
  refine le_antisymm ?_ (fun x hx => ⟨h.map_d_summand₂ hx, ?_⟩)
  · rintro v ⟨hv, hdv⟩
    obtain ⟨a, b, rfl⟩ := mem_summand₂.1 hv
    have hda : d (pr (false, false) a) = 0 := by simpa [h.d_d] using hdv
    have ha : pr (false, false) a = 0 := by
      have := h.r_d a
      rw [hda, map_zero, map_zero] at this
      exact this.symm
    exact ⟨pr (false, false) b, Submodule.mem_sup_left ⟨b, rfl⟩, by rw [ha, zero_add]⟩
  · obtain ⟨y, -, rfl⟩ := hx
    exact h.d_d y

theorem acyclic_summand₃ (h : IsCancellableSquare d u r pr) :
    IsAcyclicSubcomplex d (summand₃ u pr) := by
  refine le_antisymm ?_ (fun x hx => ⟨h.map_d_summand₃ hx, ?_⟩)
  · rintro v ⟨hv, hdv⟩
    obtain ⟨a, b, rfl⟩ := h.mem_summand₃.1 hv
    refine ⟨u a, h.mem_summand₃.2 ⟨0, a, by simp⟩, ?_⟩
    -- the cycle and the boundary differ by an element of the image of `u`, which must be zero
    have hd : d (pr (true, true) a + u b - d (u a)) = 0 := by
      rw [map_sub, h.d_d, sub_zero]; exact hdv
    have hc : pr (true, true) a + u b - d (u a) = u (b + d (pr (true, true) a)) := by
      rw [h.d_u, map_add]; abel
    rw [hc] at hd
    have h0 := congrArg (pr (true, true)) hd
    rw [h.d_u₁₁, map_zero] at h0
    rw [← h.u_pr (b + d (pr (true, true) a)), h0, map_zero, sub_eq_zero] at hc
    exact hc.symm
  · obtain ⟨y, -, rfl⟩ := hx
    exact h.d_d y

theorem isInternal (h : IsCancellableSquare d u r pr) :
    DirectSum.IsInternal ![summand₁ d u pr, summand₂ d pr, summand₃ u pr] := by
  -- existence of the components
  have hex : ∀ v, ∃ x₁ ∈ summand₁ d u pr, ∃ x₂ ∈ summand₂ d pr, ∃ x₃ ∈ summand₃ u pr,
      x₁ + x₂ + x₃ = v := by
    intro v
    set y := r v
    have hy : pr (false, false) y = y := h.pr_r _
    set a := pr (false, false) v - pr (false, false) (d y)
    set w := v - a - d y
    have hw0 : pr (false, false) w = 0 := by
      simp [w, a, h.pr_self]
    have hrw : r w = 0 := by
      have h1 : r a = 0 := by
        rw [← h.r_pr a]
        simp [a, h.pr_ne]
      have h2 : r (d y) = y := by
        have := h.r_d y
        rwa [hy, h.r_pr] at this
      simp [w, h1, h2, y]
    obtain ⟨c, hc⟩ := h.mem_range_u w hrw
    refine ⟨survivor d u pr w, ⟨w, rfl⟩, a + d y, ?_, w - survivor d u pr w, ?_, ?_⟩
    · refine mem_summand₂.2 ⟨v - d y, r v, ?_⟩
      simp [a, hy, y]
    · refine h.mem_summand₃.2 ⟨w, c + pr (true, true) (d (pr (false, true) w)), ?_⟩
      have hsum := h.pr_sum w
      rw [hw0, zero_add, ← hc] at hsum
      rw [map_add, survivor_apply]
      nth_rw 3 [← hsum]
      abel
    · simp only [w, map_sub]
      abel
  -- the only decomposition of zero is trivial
  have huniq : ∀ x₁ ∈ summand₁ d u pr, ∀ x₂ ∈ summand₂ d pr, ∀ x₃ ∈ summand₃ u pr,
      x₁ + x₂ + x₃ = 0 → x₁ = 0 ∧ x₂ = 0 ∧ x₃ = 0 := by
    rintro _ ⟨z, rfl⟩ x₂ hx₂ x₃ hx₃ hsum
    obtain ⟨a, b, rfl⟩ := mem_summand₂.1 hx₂
    obtain ⟨e, c, rfl⟩ := h.mem_summand₃.1 hx₃
    have hb : pr (false, false) b = 0 := by
      have h1 := congrArg (fun v => r (pr (true, false) v)) hsum
      simpa [survivor_apply, h.pr_ne, h.pr_u, h.r_u, h.r_d] using h1
    have ha : pr (false, false) a = 0 := by
      have h1 := congrArg (pr (false, false)) hsum
      simpa [survivor_apply, h.pr_ne, h.pr_self, h.pr_u_ne, hb] using h1
    have hz : pr (false, true) z = 0 := by
      have h1 := congrArg (pr (false, true)) hsum
      simpa [h.pr₀₁_survivor, h.pr_ne, h.pr_u_ne, ha, hb] using h1
    have hs : survivor d u pr z = 0 := by simp [survivor_apply, hz]
    refine ⟨hs, by simp [ha, hb], ?_⟩
    simpa [hs, ha, hb] using hsum
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · intro i
    rw [Submodule.disjoint_def]
    intro x hx hxi
    fin_cases i
    · have hx' : x ∈ summand₂ d pr ⊔ summand₃ u pr := by
        refine (iSup₂_le fun j hj => ?_ : _ ≤ summand₂ d pr ⊔ summand₃ u pr) hxi
        fin_cases j <;> simp_all
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨h₁, -, -⟩ := huniq _ hx (-y) (neg_mem hy) (-z) (neg_mem hz) (by abel)
      exact h₁
    · have hx' : x ∈ summand₁ d u pr ⊔ summand₃ u pr := by
        refine (iSup₂_le fun j hj => ?_ : _ ≤ summand₁ d u pr ⊔ summand₃ u pr) hxi
        fin_cases j <;> simp_all
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨-, h₂, -⟩ := huniq (-y) (neg_mem hy) _ hx (-z) (neg_mem hz) (by abel)
      exact h₂
    · have hx' : x ∈ summand₁ d u pr ⊔ summand₂ d pr := by
        refine (iSup₂_le fun j hj => ?_ : _ ≤ summand₁ d u pr ⊔ summand₂ d pr) hxi
        fin_cases j <;> simp_all
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 hx'
      obtain ⟨-, -, h₃⟩ := huniq (-y) (neg_mem hy) (-z) (neg_mem hz) _ hx (by abel)
      exact h₃
  · refine Submodule.eq_top_iff'.2 fun v => ?_
    obtain ⟨x₁, h₁, x₂, h₂, x₃, h₃, rfl⟩ := hex v
    exact add_mem (add_mem (Submodule.mem_iSup_of_mem 0 h₁) (Submodule.mem_iSup_of_mem 1 h₂))
      (Submodule.mem_iSup_of_mem 2 h₃)

/-- The projection of the whole complex onto the part `01` that inverts `survivor`. -/
def retractSurvivor (d r : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : M →ₗ[R] M :=
  pr (false, true) ∘ₗ (LinearMap.id - d ∘ₗ r)

theorem retractSurvivor_apply (v : M) :
    retractSurvivor d r pr v = pr (false, true) (v - d (r v)) := rfl

theorem retractSurvivor_survivor (h : IsCancellableSquare d u r pr) (v : M) :
    retractSurvivor d r pr (survivor d u pr v) = pr (false, true) v := by
  have hr : r (survivor d u pr v) = 0 := by
    rw [survivor_apply, map_sub, h.r_u, sub_zero, ← h.r_pr, h.pr_ne (by decide), map_zero]
  rw [retractSurvivor_apply, hr, map_zero, sub_zero, h.pr₀₁_survivor]

/-- The retraction is a chain map to the part `01` with its differential. -/
theorem retractSurvivor_d (h : IsCancellableSquare d u r pr) (v : M) :
    pr (false, true) (d (retractSurvivor d r pr v)) = retractSurvivor d r pr (d v) := by
  -- the part `00` of `d (r v)` is minus what the edge out of `10` brings back
  have hw : r (pr (true, false) v - pr (true, false) (d (r v))) = 0 := by
    rw [map_sub, h.r_pr, ← h.pr_r v, h.r_d, h.pr_r, sub_self]
  obtain ⟨c, hc⟩ := h.mem_range_u _ hw
  rw [map_sub, h.pr_self, h.pr_self] at hc
  have hru : r (d (u c)) = 0 := by
    rw [← h.r_pr, h.d_u₁₀, map_neg, h.r_u, neg_zero]
  have h10 : r (d (pr (true, false) v)) = r (d (pr (true, false) (d (r v)))) := by
    rw [hc, map_sub, map_sub, sub_eq_zero] at hru
    exact hru
  have hdd : r (d (pr (true, false) (d (r v)))) = -pr (false, false) (d (r v)) := by
    have h0 := congrArg (fun x => r (pr (true, false) (d x))) (h.pr_sum (d (r v)))
    simp only [map_add, h.d_d, map_zero, h.r_d,
      h.pr_d_pr (false, true) (true, false) (by decide),
      h.pr_d_pr (true, true) (true, false) (by decide), add_zero] at h0
    rw [h.r_pr] at h0
    exact eq_neg_of_add_eq_zero_right h0
  have h00 : r (d v) = pr (false, false) v - pr (false, false) (d (r v)) := by
    rw [← h.r_pr (d v)]
    conv_lhs => rw [← h.pr_sum v]
    simp only [map_add, h.r_d, h.pr_d_pr (false, true) (true, false) (by decide),
      h.pr_d_pr (true, true) (true, false) (by decide), add_zero]
    rw [h.r_pr, h10, hdd, sub_eq_add_neg]
  rw [retractSurvivor_apply, retractSurvivor_apply, h00]
  set w := v - d (r v)
  have hsplit : pr (false, true) (d w) =
      pr (false, true) (d (pr (false, false) w)) + pr (false, true) (d (pr (false, true) w)) := by
    conv_lhs => rw [← h.pr_sum w]
    simp only [map_add, h.pr_d_pr (true, false) (false, true) (by decide),
      h.pr_d_pr (true, true) (false, true) (by decide), add_zero]
  rw [← map_sub (pr (false, false)), map_sub (pr (false, true)) (d v),
    show d v = d w by simp [w, h.d_d], hsplit]
  abel

/-- A cycle is homologous to the survivor of its retraction. -/
theorem exists_sub_survivor_eq (h : IsCancellableSquare d u r pr) {z : M} (hz : d z = 0) :
    ∃ y, z - survivor d u pr (retractSurvivor d r pr z) = d y := by
  have hclosed : ∀ k, ((![summand₁ d u pr, summand₂ d pr, summand₃ u pr]) k).map d ≤
      (![summand₁ d u pr, summand₂ d pr, summand₃ u pr]) k := fun k => by
    fin_cases k
    exacts [h.map_d_summand₁, h.map_d_summand₂, h.map_d_summand₃]
  obtain ⟨k, hk, -, y, rfl⟩ := exists_cycle_add_boundary h.isInternal hclosed 0
    (fun k hk => by
      fin_cases k
      · exact absurd rfl hk
      · exact h.acyclic_summand₂
      · exact h.acyclic_summand₃) hz
  obtain ⟨w, rfl⟩ := hk
  refine ⟨y - survivor d u pr (retractSurvivor d r pr y), ?_⟩
  rw [map_add, h.retractSurvivor_survivor, ← h.retractSurvivor_d, map_add, h.survivor_pr₀₁,
    h.survivor_pr₀₁, map_sub, h.d_survivor]
  rw [show pr (false, true) (retractSurvivor d r pr y) = retractSurvivor d r pr y from
    h.pr_self _ _, h.survivor_pr₀₁]
  abel

/-- The homotopy from the identity to the retraction onto the surviving summand. -/
def contraction (d u r : M →ₗ[R] M) (pr : Bool × Bool → M →ₗ[R] M) : M →ₗ[R] M :=
  r + u ∘ₗ pr (true, true) ∘ₗ (LinearMap.id - d ∘ₗ r)

/-- The retraction onto the surviving summand is homotopic to the identity. -/
theorem sub_survivor_retractSurvivor (h : IsCancellableSquare d u r pr) :
    LinearMap.id - survivor d u pr ∘ₗ retractSurvivor d r pr =
      d ∘ₗ contraction d u r pr + contraction d u r pr ∘ₗ d := by
  have hk : ∀ v, contraction d u r pr v = r v + u (pr (true, true) (v - d (r v))) := fun v => rfl
  -- `r` sees only the part `10`
  have hr : ∀ i v, i ≠ (true, false) → r (pr i v) = 0 := fun i v hi => by
    rw [← h.r_pr, h.pr_ne (Ne.symm hi), map_zero]
  have h00 : ∀ a, contraction d u r pr (pr (false, false) a) = 0 := fun a => by
    simp [hk, hr, h.pr_ne]
  have hd00 : ∀ a, contraction d u r pr (d (pr (false, false) a)) = pr (false, false) a :=
    fun a => by
    have hda : r (d (pr (false, false) a)) = pr (false, false) a := by rw [← h.r_pr, h.r_d]
    simp [hk, hda]
  have h11 : ∀ a, contraction d u r pr (pr (true, true) a) = u a := fun a => by
    simp [hk, hr, h.pr_self, h.u_pr]
  have hu : ∀ b, contraction d u r pr (u b) = 0 := fun b => by
    simp [hk, h.r_u, h.pr_u_ne]
  have hs : ∀ v, contraction d u r pr (survivor d u pr v) = 0 := fun v => by
    rw [survivor_apply, map_sub, hu, sub_zero]
    simp [hk, hr, h.pr_ne]
  have hret : ∀ v, retractSurvivor d r pr v = pr (false, true) (v - d (r v)) := fun v => rfl
  refine sub_eq_zero.1 (LinearMap.ker_eq_top.1 (top_le_iff.1 ?_))
  refine h.isInternal.submodule_iSup_eq_top.ge.trans (iSup_le fun i => ?_)
  fin_cases i <;> intro x hx <;>
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.id_apply]
  · obtain ⟨v, rfl⟩ := hx
    rw [h.retractSurvivor_survivor, h.survivor_pr₀₁, hs, h.d_survivor, hs]
    simp
  · obtain ⟨a, b, rfl⟩ := mem_summand₂.1 hx
    have hda : r (d (pr (false, false) b)) = pr (false, false) b := by rw [← h.r_pr, h.r_d]
    simp [map_add, h00, hd00, h.d_d, hret, hr, h.pr_ne, hda]
    abel
  · obtain ⟨a, b, rfl⟩ := h.mem_summand₃.1 hx
    have hd11 : contraction d u r pr (d (pr (true, true) a)) = u (d (pr (true, true) a)) := by
      rw [← h.d_pr₁₁ a, h11, h.d_pr₁₁]
    simp [map_add, h11, hu, hd11, h.d_u, map_sub, hret, hr, h.pr_ne, h.r_u, h.pr_u_ne]
    abel

end IsCancellableSquare

end Canon.LinkHomology
