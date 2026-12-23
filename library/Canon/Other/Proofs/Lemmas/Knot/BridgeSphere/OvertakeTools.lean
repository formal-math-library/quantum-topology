import Canon.Other.Proofs.Lemmas.Knot.BridgeSphere.SpherePatch

/-!
# The effects of a finger on the knot and on a leaf

A change of the position that only reparametrises the height along the knot keeps it Morse with no
more maxima. A change above the saddle of a leaf that makes a saddle inside it, with a part of the
leaf cut off beyond it, leaves a leaf with the old summit over the new saddle.

## Main statements

* `Canon.BridgeSphere.IsPrePosition.isRadialMorse_of_reparam`;
* `Canon.BridgeSphere.IsLeaf.exists_isLeaf_of_finger`.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function

namespace Canon.BridgeSphere

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {M : Knot} {φ φ' : AmbientIsotopy} {σ m : E} {D : Set E}

/-- A knot placed as a local reparametrisation of a placed knot with simple critical points of the
height has simple critical points and no more maxima. -/
theorem IsPrePosition.isRadialMorse_of_reparam (h : IsPrePosition M φ)
    (hne : ∀ t, φ'.toFun 1 (M.curve t) ≠ 0)
    (hθ : ∀ u, ∃ θ : ℝ → ℝ, ContDiffAt ℝ ∞ θ u ∧ deriv θ u ≠ 0 ∧
      ∀ᶠ w in 𝓝 u, φ'.toFun 1 (M.curve w) = φ.toFun 1 (M.curve (θ w))) :
    (M.move φ').IsRadialMorse ∧ maxima φ' M ≤ maxima φ M := by
  set f := fun t => radialHeight φ (M.curve t) with hf_def
  set f' := fun t => radialHeight φ' (M.curve t) with hf'_def
  have hf : ContDiff ℝ ∞ f := (contDiff_radialHeight φ).comp M.contDiff_curve
  have hsimple : HasSimpleCriticalPoints f := by
    have := h.knot.simple
    rwa [← radialHeight_curve] at this
  choose θ hθs hθd hθe using hθ
  have heq : ∀ u, f' =ᶠ[𝓝 u] f ∘ θ u := fun u => by
    filter_upwards [hθe u] with w hw
    simp only [hf_def, hf'_def, radialHeight, comp_apply, hw]
  have hd : ∀ u, deriv f' =ᶠ[𝓝 u] fun w => deriv f (θ u w) * deriv (θ u) w := fun u => by
    filter_upwards [(heq u).eventuallyEq_nhds,
      ((hθs u).of_le (m := 1) (by norm_cast)).eventually (by simp)] with w he hw
    rw [he.deriv_eq]
    exact deriv_comp w (hf.differentiable (by simp) _) (hw.differentiableAt one_ne_zero)
  refine ⟨⟨fun t => by rw [Knot.move_curve_apply]; exact hne t, ?_⟩, ?_⟩
  · rw [← radialHeight_curve]
    intro u hu
    change deriv f' u = 0 at hu
    rw [(hd u).eq_of_nhds] at hu
    have h0 := (mul_eq_zero.1 hu).resolve_right (hθd u)
    have hd₁ : HasDerivAt (θ u) (deriv (θ u) u) u :=
      ((hθs u).differentiableAt (by simp)).hasDerivAt
    have hd₂ : HasDerivAt (deriv (θ u)) (deriv (deriv (θ u)) u) u :=
      ((((hθs u).of_le (m := 2) (by norm_cast)).fderiv_right (m := 1) (by norm_num)).clm_apply
        contDiffAt_const |>.differentiableAt (by simp)).hasDerivAt
    have he := ((((contDiff_infty_iff_deriv.1 hf).2.differentiable (by simp) _).hasDerivAt.comp u
      hd₁).mul hd₂).deriv
    show deriv (deriv f') u ≠ 0
    rw [(hd u).deriv_eq]
    rw [show (fun w => deriv f (θ u w) * deriv (θ u) w) = (deriv f ∘ θ u) * deriv (θ u) from rfl,
      he, comp_apply, h0, zero_mul, add_zero]
    exact mul_ne_zero (mul_ne_zero (hsimple _ h0) (hθd u)) (hθd u)
  have hmax : ∀ t, IsLocalMax f' t → IsLocalMax f (θ t t) := fun t ht => by
    have hs : HasStrictDerivAt (θ t) (deriv (θ t) t) t :=
      (hθs t).hasStrictDerivAt (by simp)
    have h' : ∀ᶠ w in 𝓝 t, f (θ t w) ≤ f (θ t t) := by
      filter_upwards [ht, heq t] with w hw he
      rwa [he, (heq t).eq_of_nhds] at hw
    show ∀ᶠ v in 𝓝 (θ t t), f v ≤ f (θ t t)
    rw [← hs.map_nhds_eq (hθd t)]
    exact h'
  have hrep : ∀ q ∈ peaks f', ∃ t : ℝ, IsLocalMax f' t ∧ (t : UnitAddCircle) = q :=
    fun q ⟨t, ht, he⟩ => ⟨t, ht, he⟩
  choose T hT hTq using hrep
  classical
  refine ncard_le_ncard_of_injOn
    (fun q => if hq : q ∈ peaks f' then ((θ (T q hq) (T q hq) : ℝ) : UnitAddCircle) else 0)
    (fun q (hq : q ∈ peaks f') => ?_) (fun q (hq : q ∈ peaks f') q' (hq' : q' ∈ peaks f') he => ?_)
    (hsimple.finite_peaks hf fun t => by simp [hf_def, M.periodic_curve t])
  · rw [dif_pos hq]
    exact ⟨_, hmax _ (hT q hq), rfl⟩
  · replace he : ((θ (T q hq) (T q hq) : ℝ) : UnitAddCircle) =
        ((θ (T q' hq') (T q' hq') : ℝ) : UnitAddCircle) := by
      simpa [dif_pos hq, dif_pos hq'] using he
    rw [← hTq q hq, ← hTq q' hq']
    refine M.coe_eq_of_curve_eq (φ'.injective_at 1 ?_)
    obtain ⟨k, hk⟩ := unitAddCircle_coe_eq_iff.1 he
    rw [(hθe _).self_of_nhds, (hθe _).self_of_nhds]
    congr 1
    rw [hk]
    simpa using (M.periodic_curve.int_mul k (θ (T q hq) (T q hq))).symm

/-- A change above the saddle of a leaf that makes inside it a saddle `s` on the edge of a region
`O`, whose edge lies at or below `s`, leaves a leaf with the old summit over `s`, off that
region. -/
theorem IsLeaf.exists_isLeaf_of_finger {g g' : E → ℝ} (hl : IsLeaf g σ m D)
    (hg : ContDiff ℝ ∞ g) (hg' : ContDiff ℝ ∞ g') {c : ℝ} (hc : g σ < c)
    (hlow : ∀ x, g x ≤ c → g' x = g x) {s p : E} {O : Set E} (hO : IsOpen O) (hcs : c < g' s)
    (hsD : s ∈ D) (hs : s ∈ sphereCritical g') (hpO : p ∈ O) (hm : g' s < g' m)
    (hmc : m ∈ sphereCritical g') (hmO : m ∉ closure O)
    (hcrit : sphereCritical g' ∩ D ⊆ {m, s, p})
    (hfr : ∀ x, ‖x‖ = 1 → x ∈ closure O → x ∉ O → g' x ≤ g' s)
    (hin : s ∈ closure {x | ‖x‖ = 1 ∧ x ∈ O ∧ g' s < g' x})
    (hout : s ∈ closure {x | ‖x‖ = 1 ∧ x ∉ closure O ∧ g' s < g' x}) :
    ∃ D₁, IsLeaf g' s m D₁ ∧ D₁ ⊆ D ∧ Disjoint (closure D₁) O := by
  set S := {x : E | ‖x‖ = 1 ∧ g' s < g' x}
  have hSg : S ⊆ {x | ‖x‖ = 1 ∧ g σ < g x} := fun x hx => by
    refine ⟨hx.1, hc.trans (lt_of_not_ge fun hle => ?_)⟩
    linarith [hlow x hle, hx.2]
  -- a part above `s` through a point of `D` stays in `D` and on one side of the edge of `O`
  have hD : ∀ {x}, x ∈ D → x ∈ S → connectedComponentIn S x ⊆ D := fun {x} hxD hxS => by
    have e := connectedComponentIn_eq (hl.component ▸ hxD)
    rw [hl.component, e]
    exact connectedComponentIn_mono _ hSg
  have hside : ∀ {x}, x ∈ S →
      (x ∈ O → connectedComponentIn S x ⊆ O) ∧
        (x ∉ closure O → connectedComponentIn S x ⊆ (closure O)ᶜ) := fun {x} hxS => by
    have hcov : connectedComponentIn S x ⊆ O ∪ (closure O)ᶜ := fun z hz => by
      by_cases hzO : z ∈ O
      · exact Or.inl hzO
      · refine Or.inr fun hzc => ?_
        obtain ⟨hz1, hz2⟩ := connectedComponentIn_subset _ _ hz
        exact (hfr z hz1 hzc hzO).not_gt hz2
    have hdisj : Disjoint O (closure O)ᶜ :=
      disjoint_compl_right.mono_left subset_closure
    constructor <;> intro hx
    · exact isPreconnected_connectedComponentIn.subset_left_of_subset_union hO
        isClosed_closure.isOpen_compl hdisj hcov ⟨x, mem_connectedComponentIn hxS, hx⟩
    · exact isPreconnected_connectedComponentIn.subset_right_of_subset_union hO
        isClosed_closure.isOpen_compl hdisj hcov ⟨x, mem_connectedComponentIn hxS, hx⟩
  have hkey : ∀ {x}, x ∈ D → x ∈ S →
      (x ∈ O → p ∈ connectedComponentIn S x) ∧
        (x ∉ closure O → m ∈ connectedComponentIn S x) := fun {x} hxD hxS => by
    obtain ⟨z, hz, hzC⟩ := exists_sphereCritical_connectedComponentIn hg' hxS.1 hxS.2
    have hzS := connectedComponentIn_subset _ _ hzC
    have hz3 := hcrit ⟨hz, hD hxD hxS hzC⟩
    constructor <;> intro hx
    · rcases hz3 with rfl | rfl | rfl
      · exact absurd (subset_closure ((hside hxS).1 hx hzC)) hmO
      · exact absurd hzS.2 (lt_irrefl _)
      · exact hzC
    · rcases hz3 with rfl | rfl | rfl
      · exact hzC
      · exact absurd hzS.2 (lt_irrefl _)
      · exact absurd (subset_closure hpO) ((hside hxS).2 hx hzC)
  have hmS : m ∈ S := ⟨norm_of_mem_sphereCritical hmc, hm⟩
  have hD₁ : connectedComponentIn S m ⊆ D := hD hl.summit_mem hmS
  have hoff : connectedComponentIn S m ⊆ (closure O)ᶜ := (hside hmS).2 hmO
  have hev : ∀ᶠ z in 𝓝 s, ‖z‖ = 1 → z ∈ D := hl.eventually_mem hg.continuous hsD
  refine ⟨connectedComponentIn S m, ⟨hs, rfl, ?_, ?_, ?_⟩, hD₁, ?_⟩
  · refine subset_antisymm (fun z ⟨hz, hzC⟩ => ?_)
      (singleton_subset_iff.2 ⟨hmc, mem_connectedComponentIn hmS⟩)
    rcases hcrit ⟨hz, hD₁ hzC⟩ with rfl | rfl | rfl
    · rfl
    · exact absurd (connectedComponentIn_subset _ _ hzC).2 (lt_irrefl _)
    · exact absurd (subset_closure hpO) (hoff hzC)
  · refine mem_closure_iff_nhds.2 fun N hN => ?_
    obtain ⟨x, ⟨hxN, hxD⟩, hx1, hxO, hxs⟩ := mem_closure_iff_nhds.1 hout _ (inter_mem hN hev)
    refine ⟨x, hxN, ?_⟩
    rw [connectedComponentIn_eq ((hkey (hxD hx1) ⟨hx1, hxs⟩).2 hxO) |>.symm]
    exact mem_connectedComponentIn ⟨hx1, hxs⟩
  · have hev' : ∀ x, ‖x‖ = 1 ∧ x ∈ O ∧ g' s < g' x → (‖x‖ = 1 → x ∈ D) →
        x ∈ connectedComponentIn S p ∧ p ∈ S := fun x ⟨hx1, hxO, hxs⟩ hxD => by
      have hp := (hkey (hxD hx1) ⟨hx1, hxs⟩).1 hxO
      rw [← connectedComponentIn_eq hp]
      exact ⟨mem_connectedComponentIn ⟨hx1, hxs⟩, connectedComponentIn_subset _ _ hp⟩
    obtain ⟨x, hxD, hx⟩ := mem_closure_iff_nhds.1 hin _ hev
    obtain ⟨-, hp1, hps⟩ := hev' x hx hxD
    refine ⟨p, fun hpC => hoff hpC (subset_closure hpO), hp1, hps,
      mem_closure_iff_nhds.2 fun N hN => ?_⟩
    obtain ⟨x, ⟨hxN, hxD⟩, hx⟩ := mem_closure_iff_nhds.1 hin _ (inter_mem hN hev)
    exact ⟨x, hxN, (hev' x hx hxD).1⟩
  · exact (disjoint_left.2 fun z hz hzO => hoff hz (subset_closure hzO)).closure_left hO

end Canon.BridgeSphere

end
