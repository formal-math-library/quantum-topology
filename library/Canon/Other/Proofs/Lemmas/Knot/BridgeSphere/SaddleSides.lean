import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.LeafExists
import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.Zigzag
import Canon.Other.Proofs.Lemmas.Topology.SphereCrossing

/-!
# A saddle is no join and split at once

At a Morse saddle of the height on the sphere with distinct critical values either the two
sectors above lie in one part above it or the two below in one part below it.

## Main statements

* `Canon.BridgeSphere.IsJoin.not_isJoin_neg`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function Metric

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {g : E → ℝ} {σ : E}

/-- The two sectors above a join are not joined above it. -/
private lemma IsJoin.notMem_upper (hj : IsJoin g σ) {z : Sphere2} (hz : (z : E) = σ)
    {e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ)} {r : ℝ} (h1 : z ∈ e.source) (h2 : e z = 0)
    (h3 : 0 < r) (h4 : closedBall (0 : ℝ × ℝ) r ⊆ e.target)
    (hQ : ∀ p ∈ closedBall (0 : ℝ × ℝ) r, g (e.symm p : Sphere2) = g σ + (p.1 ^ 2 - p.2 ^ 2)) :
    e.symm (-r, 0) ∉ Sphere2.upper (fun x : Sphere2 => g x) (g σ) (e.symm (r, 0)) := by
  intro hA
  obtain ⟨-, y₁, y₂, hne, hy₁, hy₂⟩ := hj
  set V := {w : Sphere2 | g σ < g w}
  set upper := Sphere2.upper (fun x : Sphere2 => g x) (g σ)
  have hset : Subtype.val '' V = {x : E | ‖x‖ = 1 ∧ g σ < g x} := by
    ext x
    exact ⟨fun ⟨w, hw, e⟩ => e ▸ ⟨mem_sphere_zero_iff_norm.1 w.2, hw⟩,
      fun ⟨hn, hx⟩ => ⟨⟨x, mem_sphere_zero_iff_norm.2 hn⟩, hx, rfl⟩⟩
  have hconv : ∀ y, σ ∈ closure (connectedComponentIn {x : E | ‖x‖ = 1 ∧ g σ < g x} y) →
      ∃ w : Sphere2, (w : E) = y ∧ g σ < g w ∧ z ∈ closure (upper w) := by
    intro y hy
    obtain ⟨hn, hlt⟩ : y ∈ {x : E | ‖x‖ = 1 ∧ g σ < g x} := by
      by_contra h
      rw [connectedComponentIn_eq_empty h, closure_empty] at hy
      exact hy
    refine ⟨⟨y, mem_sphere_zero_iff_norm.2 hn⟩, rfl, hlt, closure_subtype.2 ?_⟩
    change (z : E) ∈ closure (Subtype.val '' connectedComponentIn V _)
    rw [image_val_connectedComponentIn (show _ ∈ V from hlt), hset, hz]
    exact hy
  obtain ⟨w₁, rfl, hl₁, hc₁⟩ := hconv y₁ hy₁
  obtain ⟨w₂, rfl, hl₂, hc₂⟩ := hconv y₂ hy₂
  refine hne ?_
  suffices h : w₂ ∈ upper w₁ by
    rw [← hset, ← image_val_connectedComponentIn (show w₁ ∈ V from hl₁)]
    exact mem_image_of_mem _ h
  have hr : (|r| : ℝ) ≤ r := (abs_of_pos h3).le
  have hcone : ∀ a : ℝ, |a| = 1 → IsPreconnected
      (e.symm '' {p ∈ closedBall (0 : ℝ × ℝ) r | |p.2| < a * p.1}) := fun a _ => by
    refine IsPreconnected.image ?_ _ (e.continuousOn_symm.mono fun p hp => h4 hp.1)
    have : {p ∈ closedBall (0 : ℝ × ℝ) r | |p.2| < a * p.1} =
        closedBall (0 : ℝ × ℝ) r ∩ ({p | 0 < a * p.1 + p.2} ∩ {p | 0 < a * p.1 - p.2}) := by
      ext p
      simp only [mem_inter_iff, mem_ofPred_eq, abs_lt]
      constructor <;> intro h <;>
        exact ⟨h.1, by linarith [h.2.1, h.2.2], by linarith [h.2.1, h.2.2]⟩
    rw [this]
    refine ((convex_closedBall _ _).inter ?_).isPreconnected
    exact (convex_halfSpace_gt ((a • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ).isLinear) 0).inter
      (convex_halfSpace_gt ((a • LinearMap.fst ℝ ℝ ℝ - LinearMap.snd ℝ ℝ ℝ).isLinear) 0)
  have hmem : ∀ a : ℝ, |a| = 1 →
      (a * r, (0 : ℝ)) ∈ {p ∈ closedBall (0 : ℝ × ℝ) r | |p.2| < a * p.1} := fun a ha => by
    refine ⟨mem_closedBall_zero_iff.2 (max_le (by simp [ha, abs_of_pos h3]) (by simp [h3.le])), ?_⟩
    rcases eq_or_eq_neg_of_abs_eq ha with rfl | rfl <;> simpa using h3
  have hsub : ∀ a : ℝ, |a| = 1 →
      e.symm '' {p ∈ closedBall (0 : ℝ × ℝ) r | |p.2| < a * p.1} ⊆ upper (e.symm (a * r, 0)) := by
    intro a ha
    refine (hcone a ha).subset_connectedComponentIn ⟨_, hmem a ha, rfl⟩ ?_
    rintro _ ⟨p, ⟨hp, hpa⟩, rfl⟩
    change g σ < g _
    rw [hQ p hp]
    have : p.2 ^ 2 < p.1 ^ 2 := by
      have h := sq_lt_sq₀ (abs_nonneg p.2) ((abs_nonneg p.2).trans hpa.le) |>.2 hpa
      rwa [sq_abs, mul_pow, ← sq_abs a, ha, one_pow, one_mul] at h
    linarith
  have hto : ∀ w : Sphere2, z ∈ closure (upper w) → upper w = upper (e.symm (r, 0)) := by
    intro w hw
    have hN : e.symm '' ball (0 : ℝ × ℝ) r ∈ 𝓝 z :=
      (e.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans h4)).mem_nhds
          ⟨0, mem_ball_self h3, by rw [← h2, e.left_inv h1]⟩
    obtain ⟨_, ⟨p, hp, rfl⟩, hpw⟩ := mem_closure_iff_nhds.1 hw _ hN
    have hlt : g σ < g (e.symm p : Sphere2) := connectedComponentIn_subset V _ hpw
    rw [hQ p (ball_subset_closedBall hp)] at hlt
    have habs : |p.2| < |p.1| := sq_lt_sq.1 (by linarith)
    have hkey : ∀ a : ℝ, |a| = 1 → |p.1| = a * p.1 → upper w = upper (e.symm (a * r, 0)) := by
      intro a ha hap
      exact (connectedComponentIn_eq hpw).trans
        (connectedComponentIn_eq (hsub a ha ⟨p, ⟨ball_subset_closedBall hp, hap ▸ habs⟩, rfl⟩)).symm
    rcases le_or_gt 0 p.1 with hp1 | hp1
    · simpa using hkey 1 abs_one (by simp [abs_of_nonneg hp1])
    · have h5 := hkey (-1) (by simp) (by simp [abs_of_neg hp1])
      rw [neg_one_mul] at h5
      exact h5.trans (connectedComponentIn_eq hA).symm
  rw [hto w₁ hc₁, ← hto w₂ hc₂]
  exact mem_connectedComponentIn hl₂

/-- A saddle of a Morse height with distinct critical values is not both a join and a split. -/
theorem IsJoin.not_isJoin_neg (hg : ContDiff ℝ ∞ g) (hm : IsSphereMorse g)
    (hinj : InjOn g (sphereCritical g)) (hj : IsJoin g σ) : ¬ IsJoin (fun x => -g x) σ := by
  intro hs
  set z : Sphere2 := ⟨σ, mem_sphere_zero_iff_norm.2 (norm_of_mem_sphereCritical hj.1)⟩
  obtain ⟨e, r, a, b, h1, h2, h3, h4, ha, hb, h5⟩ :=
    exists_square_model (x := z) hg hm hj.1
  have hsimple := isSimpleHeight hg hm hinj
  have hloc : ∀ x : Sphere2, g x = g z → x ≠ z →
      ∃ N ∈ 𝓝 x, z ∉ N ∧ IsPreconnected (N ∩ {y : Sphere2 | g y = g z}) := by
    intro x hx hne
    have hxC : (x : E) ∉ sphereCritical g := fun hc => hne (Subtype.ext (hinj hc hj.1 hx))
    obtain ⟨e', r', h1', h2', h3', h4', h5'⟩ := exists_linear_model hg hxC
    have hx0 : e'.symm 0 = x := by rw [← h2', e'.left_inv h1']
    obtain ⟨δ, hδ, hδz⟩ := Metric.mem_nhds_iff.1
      ((e'.continuousAt_symm (h4' (mem_closedBall_self h3'.le))).preimage_mem_nhds
        (isClosed_singleton.isOpen_compl.mem_nhds (show e'.symm 0 ≠ z by rwa [hx0])))
    set ρ := min δ r'
    have hρ : ball (0 : ℝ × ℝ) ρ ⊆ closedBall (0 : ℝ × ℝ) r' :=
      (ball_subset_ball (min_le_right _ _)).trans ball_subset_closedBall
    refine ⟨e'.symm '' ball 0 ρ,
      (e'.isOpen_image_symm_of_subset_target isOpen_ball (hρ.trans h4')).mem_nhds
        ⟨0, mem_ball_self (lt_min hδ h3'), hx0⟩, ?_, ?_⟩
    · rintro ⟨p, hp, e⟩
      exact hδz (ball_subset_ball (min_le_left _ _) hp) e
    have himg : e'.symm '' ball 0 ρ ∩ {y : Sphere2 | g y = g z} =
        e'.symm '' (ball (0 : ℝ × ℝ) ρ ∩ {p | p.1 = 0}) := by
      ext y
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hy⟩
        refine ⟨p, ⟨hp, ?_⟩, rfl⟩
        have hy' : g (e'.symm p : Sphere2) = g z := hy
        rw [h5' p (hρ hp), hx] at hy'
        change p.1 = 0
        linarith
      · rintro ⟨p, ⟨hp, hp0⟩, rfl⟩
        refine ⟨⟨p, hp, rfl⟩, ?_⟩
        change g (e'.symm p : Sphere2) = g z
        rw [h5' p (hρ hp), hx, show p.1 = 0 from hp0, add_zero]
    rw [himg]
    exact ((convex_ball _ _).inter (convex_hyperplane (LinearMap.fst ℝ ℝ ℝ).isLinear 0)
      ).isPreconnected.image _ (e'.continuousOn_symm.mono fun p hp => h4' (hρ hp.1))
  have main : ∀ e : OpenPartialHomeomorph Sphere2 (ℝ × ℝ), z ∈ e.source → e z = 0 →
      closedBall (0 : ℝ × ℝ) r ⊆ e.target →
      (∀ p ∈ closedBall (0 : ℝ × ℝ) r, g (e.symm p : Sphere2) = g σ + (p.1 ^ 2 - p.2 ^ 2)) →
      False := by
    intro e h1 h2 h4 hQ
    rcases Sphere2.joined_of_cross (h := fun x : Sphere2 => g x) hsimple (σ := z) hj.1 hloc e h1 h2
      h3 h4 hQ with hA | hD
    · exact hj.notMem_upper (z := z) rfl h1 h2 h3 h4 hQ hA
    · refine hs.notMem_upper (g := fun x => -g x) (z := z) rfl (r := r)
        (e := e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)) ?_ ?_ h3 ?_ (fun p hp => ?_) ?_
      · simpa using h1
      · simp [h2]
      · intro w hw
        simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
        exact h4 (by simpa [Prod.norm_def, max_comm] using hw)
      · show -g (e.symm p.swap : Sphere2) = -g σ + _
        rw [hQ p.swap (by simpa [Prod.norm_def, max_comm] using hp)]
        simp only [Prod.fst_swap, Prod.snd_swap]
        ring
      · simpa [Sphere2.upper, z] using hD
  have hside : ∀ {u : E → ℝ}, IsJoin u σ → ∃ p ∈ closedBall (0 : ℝ × ℝ) r,
      u σ < u (e.symm p : Sphere2) := by
    rintro u ⟨-, y₁, -, -, hy₁, -⟩
    have hN : e.symm '' ball (0 : ℝ × ℝ) r ∈ 𝓝 z :=
      (e.isOpen_image_symm_of_subset_target isOpen_ball
        (ball_subset_closedBall.trans h4)).mem_nhds
          ⟨0, mem_ball_self h3, by rw [← h2, e.left_inv h1]⟩
    obtain ⟨O, hO, hsub⟩ := (mem_nhds_subtype _ _ _).1 hN
    obtain ⟨x, hxO, hx⟩ := mem_closure_iff_nhds.1 hy₁ O hO
    obtain ⟨hn, hlt⟩ := connectedComponentIn_subset {x : E | ‖x‖ = 1 ∧ u σ < u x} y₁ hx
    obtain ⟨p, hp, he⟩ := hsub (show (⟨x, mem_sphere_zero_iff_norm.2 hn⟩ : Sphere2) ∈ _ from hxO)
    exact ⟨p, ball_subset_closedBall hp, by rw [he]; exact hlt⟩
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · obtain ⟨p, hp, hlt⟩ := hside hs
    simp only [h5 p hp, z] at hlt
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]
  · exact main e h1 h2 h4 fun p hp => by rw [h5 p hp]; simp [z]; ring
  · refine main (e.transHomeomorph (Homeomorph.prodComm ℝ ℝ)) (by simpa using h1) (by simp [h2])
      (fun w hw => ?_) fun p hp => ?_
    · simp only [OpenPartialHomeomorph.transHomeomorph_target, mem_preimage]
      exact h4 (by simpa [Prod.norm_def, max_comm] using hw)
    · show g (e.symm p.swap : Sphere2) = g σ + _
      rw [h5 p.swap (by simpa [Prod.norm_def, max_comm] using hp)]
      simp only [Prod.fst_swap, Prod.snd_swap, z]
      ring
  · obtain ⟨p, hp, hlt⟩ := hside hj
    simp only [h5 p hp, z] at hlt
    nlinarith [sq_nonneg p.1, sq_nonneg p.2]

end Canon.BridgeSphere

end
