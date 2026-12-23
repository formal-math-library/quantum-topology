/-
Homogeneity of a connected surface relative to finite sets.
-/
import Canon.Lemmas.Topology.ChartSupportedHomeomorph
import Canon.Lemmas.Topology.DiscHomogeneous
import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# Surfaces are homogeneous

On a Hausdorff space with charts in the complex plane a finite set does not separate a connected
open set, and two points of such a set are exchanged by a homeomorphism which rests outside it
and is homotopic to the identity.  So any two families of `n` distinct points of a connected
surface are carried to one another by such a homeomorphism.

* `SurfaceHomogeneous.isPreconnected_diff_finite`: a finite set does not separate.
* `SurfaceHomogeneous.exists_homeo_apply_eq`: a point is moved to another one inside an open
  preconnected set.
* `SurfaceHomogeneous.exists_homeo_comp_eq`: a family of distinct points is moved onto another.
-/

open Set Metric Topology

namespace SurfaceHomogeneous

variable {X : Type*} [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X]

omit [T2Space X] in
/-- In an open set every point has a connected open neighbourhood that stays connected, and is not
empty, when the point is taken away. -/
theorem exists_nhd_diff_singleton {S : Set X} (hS : IsOpen S) {x : X} (hx : x ∈ S) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ S ∧ IsPreconnected (U \ {x}) ∧ (U \ {x}).Nonempty := by
  let φ := chartAt ℂ x
  have hxs : x ∈ φ.source := mem_chart_source ℂ x
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
    (φ.isOpen_image_of_subset_source (hS.inter φ.open_source) inter_subset_right) (φ x)
    ⟨x, ⟨hx, hxs⟩, rfl⟩
  have htar : ball (φ x) ε ⊆ φ.target :=
    hball.trans (image_subset_iff.2 fun y hy => φ.map_source hy.2)
  let e : ℂ → X := fun z => φ.symm (φ x + (ε : ℂ) * ((Homeomorph.unitBall z : ball (0 : ℂ) 1) : ℂ))
  have hmem : ∀ z, φ x + (ε : ℂ) * ((Homeomorph.unitBall z : ball (0 : ℂ) 1) : ℂ) ∈ ball (φ x) ε := fun z => by
    have : ‖((Homeomorph.unitBall z : ball (0 : ℂ) 1) : ℂ)‖ < 1 :=
      mem_ball_zero_iff.1 (Homeomorph.unitBall z : ball (0 : ℂ) 1).2
    rw [mem_ball, dist_self_add_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hε]
    nlinarith
  have he : Continuous e := φ.continuousOn_symm.comp_continuous (by fun_prop) fun z => htar (hmem z)
  have h0 : e 0 = x := by simp [e, φ.left_inv hxs]
  have hinj : Function.Injective e := fun z w h => by
    have h2 := φ.symm.injOn (htar (hmem z)) (htar (hmem w)) h
    have h3 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hε.ne') (add_left_cancel h2)
    exact Homeomorph.unitBall.injective (Subtype.ext h3)
  have hU : range e = φ.symm '' ball (φ x) ε := by
    refine (range_subset_iff.2 fun z => mem_image_of_mem φ.symm (hmem z)).antisymm ?_
    rintro _ ⟨w, hw, rfl⟩
    have hu : (w - φ x) / ε ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε,
        div_lt_one hε]
      exact mem_ball_iff_norm.1 hw
    refine ⟨Homeomorph.unitBall.symm ⟨_, hu⟩, ?_⟩
    simp only [Homeomorph.apply_symm_apply]
    rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 hε.ne'), add_sub_cancel]
  have hdiff : range e \ {x} = e '' {(0 : ℂ)}ᶜ := by
    ext y
    constructor
    · rintro ⟨⟨z, rfl⟩, hy⟩
      exact ⟨z, fun hz => hy (by rw [mem_singleton_iff, mem_singleton_iff.1 hz, h0]), rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨mem_range_self z, fun hy => hz (hinj (hy.trans h0.symm))⟩
  refine ⟨range e, ?_, ⟨0, h0⟩, ?_, ?_, ?_⟩
  · rw [hU]
    exact φ.symm.isOpen_image_of_subset_source isOpen_ball htar
  · rw [hU]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hball hw
    rw [φ.left_inv hy.2]
    exact hy.1
  · rw [hdiff]
    exact ((isPathConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) 0).image he).isConnected.isPreconnected
  · rw [hdiff]
    exact Nonempty.image e ⟨1, one_ne_zero⟩

/-- An open preconnected set stays preconnected when one point is taken away. -/
theorem isPreconnected_diff_singleton {S : Set X} (hS : IsOpen S) (hc : IsPreconnected S)
    (x : X) : IsPreconnected (S \ {x}) := by
  by_cases hx : x ∈ S
  swap
  · rwa [sdiff_singleton_eq_self hx]
  obtain ⟨U, hUo, hxU, hUS, hUc, hUne⟩ := exists_nhd_diff_singleton hS hx
  intro u v hu hv hsub hSu hSv
  by_contra hne
  rw [not_nonempty_iff_eq_empty] at hne
  have key : ∀ u v : Set X, IsOpen u → IsOpen v → S \ {x} ⊆ u ∪ v →
      ((S \ {x}) ∩ (u ∩ v) = ∅) → ((S \ {x}) ∩ v).Nonempty → U \ {x} ⊆ u → False := by
    intro u v hu hv hsub hne hSv hUu
    obtain ⟨y, ⟨hyS, hyx⟩, hyv⟩ := hSv
    obtain ⟨w, hwS, hw1, hw2, hw3⟩ := hc (u ∪ U) (v ∩ {x}ᶜ) (hu.union hUo)
      (hv.inter isOpen_compl_singleton)
      (fun w hw => by
        by_cases hwx : w = x
        · exact Or.inl (Or.inr (hwx ▸ hxU))
        · rcases hsub ⟨hw, hwx⟩ with h | h
          exacts [Or.inl (Or.inl h), Or.inr ⟨h, hwx⟩])
      ⟨x, hx, Or.inr hxU⟩ ⟨y, hyS, hyv, hyx⟩
    have hwu : w ∈ u := hw1.elim id fun h => hUu ⟨h, hw3⟩
    exact (notMem_empty w) (hne ▸ ⟨⟨hwS, hw3⟩, hwu, hw2⟩)
  have hUsub : U \ {x} ⊆ u ∪ v := (sdiff_subset_sdiff_left hUS).trans hsub
  by_cases h : ((U \ {x}) ∩ v).Nonempty
  · refine key v u hv hu (union_comm u v ▸ hsub) (by rwa [inter_comm v u]) hSu fun w hw => ?_
    refine (hUsub hw).resolve_left fun hwu => ?_
    obtain ⟨z, hz, hzz⟩ := hUc u v hu hv hUsub ⟨w, hw, hwu⟩ h
    exact notMem_empty z (hne ▸ ⟨sdiff_subset_sdiff_left hUS hz, hzz⟩)
  · exact key u v hu hv hsub hne hSv fun w hw =>
      (hUsub hw).resolve_right fun hwv => h ⟨w, hw, hwv⟩

/-- A finite set does not separate an open preconnected set. -/
theorem isPreconnected_diff_finite {S : Set X} (hS : IsOpen S) (hc : IsPreconnected S)
    {F : Set X} (hF : F.Finite) : IsPreconnected (S \ F) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => rwa [sdiff_empty]
  | @insert a F _ hFfin ih =>
    rw [show S \ insert a F = (S \ F) \ {a} by ext y; simp; tauto]
    exact isPreconnected_diff_singleton (hS.sdiff hFfin.isClosed) ih a

/-- A point of an open set is moved to each nearby one by a homeomorphism which rests outside
the set and is homotopic to the identity. -/
theorem eventually_exists_homeo {W : Set X} (hW : IsOpen W) {a : X} (ha : a ∈ W) :
    ∀ᶠ b in 𝓝 a, ∃ h : X ≃ₜ X, (h : C(X, X)).Homotopic (ContinuousMap.id X) ∧
      (∀ y ∉ W, h y = y) ∧ h a = b := by
  let φ := chartAt ℂ a
  have has : a ∈ φ.source := mem_chart_source ℂ a
  obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    ((φ.isOpen_image_of_subset_source (hW.inter φ.open_source) inter_subset_right).mem_nhds
      ⟨a, ⟨ha, has⟩, rfl⟩)
  have htar : closedBall (φ a) r ⊆ φ.target :=
    hball.trans (image_subset_iff.2 fun y hy => φ.map_source hy.2)
  filter_upwards [φ.open_source.mem_nhds has,
    (φ.continuousAt has).preimage_mem_nhds (ball_mem_nhds (φ a) hr)] with b hbs hb
  set v := φ b - φ a with hvdef
  have hv : ‖v‖ < r := mem_ball_iff_norm.1 hb
  let f := DiscHomogeneous.push (φ a) r v
  have hbij : Function.Bijective f := ⟨DiscHomogeneous.push_injective _ hr hv, fun w => by
    obtain ⟨t, -, -, -, ht⟩ := DiscHomogeneous.exists_push_eq (φ a) hr v w
    exact ⟨_, ht⟩⟩
  have hlip : AntilipschitzWith ⟨(1 - ‖v‖ / r)⁻¹, by
      have := (div_lt_one hr).2 hv
      exact inv_nonneg.2 (by linarith)⟩ f := by
    refine AntilipschitzWith.of_le_mul_dist fun z z' => ?_
    have h1 : f z - f z' = (z - z') +
        ((DiscHomogeneous.bump (φ a) r z - DiscHomogeneous.bump (φ a) r z' : ℝ) : ℂ) * v := by
      simp only [f, DiscHomogeneous.push]
      push_cast
      ring
    have h2 := norm_sub_norm_le (z - z')
      (-(((DiscHomogeneous.bump (φ a) r z - DiscHomogeneous.bump (φ a) r z' : ℝ) : ℂ) * v))
    rw [sub_neg_eq_add, ← h1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h2
    have h3 := mul_le_mul_of_nonneg_right (DiscHomogeneous.abs_bump_sub_le (φ a) hr z z')
      (norm_nonneg v)
    rw [dist_eq_norm, dist_eq_norm]
    show ‖z - z'‖ ≤ (1 - ‖v‖ / r)⁻¹ * ‖f z - f z'‖
    rw [← div_eq_inv_mul, le_div_iff₀ (by have := (div_lt_one hr).2 hv; linarith)]
    calc ‖z - z'‖ * (1 - ‖v‖ / r) = ‖z - z'‖ - ‖z - z'‖ / r * ‖v‖ := by ring
      _ ≤ _ := by linarith
  let H : ℂ ≃ₜ ℂ :=
    { toEquiv := Equiv.ofBijective f hbij
      continuous_toFun := DiscHomogeneous.continuous_push _ _ _
      continuous_invFun :=
        (hlip.to_rightInverse (Equiv.ofBijective f hbij).right_inv).continuous }
  obtain ⟨h, hhom, hin, hout⟩ := φ.exists_homeomorph_homotopic_id
    (isCompact_closedBall (φ a) r) (convex_closedBall (φ a) r) htar H fun p hp =>
      DiscHomogeneous.push_of_le (φ a) hr v
        (le_of_lt (lt_of_not_ge fun hle => hp (mem_closedBall_iff_norm.2 hle)))
  refine ⟨h, hhom, fun y hy => ?_, ?_⟩
  · by_cases hys : y ∈ φ.source
    · refine φ.injOn (hin y hys).1 hys ((hin y hys).2.trans ?_)
      refine DiscHomogeneous.push_of_le (φ a) hr v (le_of_not_gt fun hlt => hy ?_)
      obtain ⟨w, hw, e⟩ := hball (mem_closedBall_iff_norm.2 hlt.le)
      exact φ.injOn hw.2 hys e ▸ hw.1
    · exact hout y hys
  · refine φ.injOn (hin a has).1 hbs ((hin a has).2.trans ?_)
    show DiscHomogeneous.push (φ a) r v (φ a) = φ b
    rw [DiscHomogeneous.push_self, hvdef, add_sub_cancel]

/-- Two points of an open preconnected set are exchanged by a homeomorphism which rests outside
it and is homotopic to the identity. -/
theorem exists_homeo_apply_eq {W : Set X} (hW : IsOpen W) (hc : IsPreconnected W) {a b : X}
    (ha : a ∈ W) (hb : b ∈ W) :
    ∃ h : X ≃ₜ X, (h : C(X, X)).Homotopic (ContinuousMap.id X) ∧
      (∀ y ∉ W, h y = y) ∧ h a = b := by
  refine hc.induction₂'
    (fun a b => ∃ h : X ≃ₜ X, (h : C(X, X)).Homotopic (ContinuousMap.id X) ∧
      (∀ y ∉ W, h y = y) ∧ h a = b) (fun x hx => ?_) ?_ ha hb
  · filter_upwards [nhdsWithin_le_nhds (eventually_exists_homeo hW hx)] with y ⟨h, hh, hf, he⟩
    refine ⟨⟨h, hh, hf, he⟩, h.symm, ?_, fun z hz => ?_, by rw [← he, h.symm_apply_apply]⟩
    · have h1 := (ContinuousMap.Homotopic.refl (h.symm : C(X, X))).comp hh
      rw [ContinuousMap.comp_id, show (h.symm : C(X, X)).comp (h : C(X, X)) = ContinuousMap.id X
        from ContinuousMap.ext h.symm_apply_apply] at h1
      exact h1.symm
    · conv_lhs => rw [← hf z hz, h.symm_apply_apply]
  · rintro x y z - - - ⟨h, hh, hf, he⟩ ⟨g, gh, gf, ge⟩
    refine ⟨h.trans g, ?_, fun w hw => by simp [hf w hw, gf w hw], by simp [he, ge]⟩
    have h1 := gh.comp hh
    rwa [ContinuousMap.id_comp] at h1

/-- Two families of distinct points of a connected surface are carried to one another by a
homeomorphism homotopic to the identity. -/
theorem exists_homeo_comp_eq [PreconnectedSpace X] {n : ℕ} {a b : Fin n → X}
    (ha : Function.Injective a) (hb : Function.Injective b) :
    ∃ h : X ≃ₜ X, (h : C(X, X)).Homotopic (ContinuousMap.id X) ∧ ∀ i, h (a i) = b i := by
  induction n with
  | zero => exact ⟨Homeomorph.refl X, ContinuousMap.Homotopic.refl _, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨h, hh, he⟩ := ih (a := a ∘ Fin.castSucc) (b := b ∘ Fin.castSucc)
      (ha.comp (Fin.castSucc_injective n)) (hb.comp (Fin.castSucc_injective n))
    have hF := (Set.finite_range (b ∘ Fin.castSucc))
    have hmem : ∀ c : Fin (n + 1) → X, Function.Injective c →
        (∀ i : Fin n, c i.castSucc = b i.castSucc) →
        c (Fin.last n) ∈ (Set.range (b ∘ Fin.castSucc))ᶜ := by
      rintro c hc hcb ⟨i, hi⟩
      exact (Fin.castSucc_lt_last i).ne (hc ((hcb i).trans hi))
    obtain ⟨g, gh, gf, ge⟩ := exists_homeo_apply_eq hF.isClosed.isOpen_compl
      (compl_eq_univ_sdiff (Set.range (b ∘ Fin.castSucc)) ▸
        isPreconnected_diff_finite isOpen_univ isPreconnected_univ hF)
      (hmem (h ∘ a) (h.injective.comp ha) he) (hmem b hb fun _ => rfl)
    refine ⟨h.trans g, ?_, Fin.lastCases ge fun i => ?_⟩
    · have h1 := gh.comp hh
      rwa [ContinuousMap.id_comp] at h1
    · show g (h (a i.castSucc)) = b i.castSucc
      rw [show h (a i.castSucc) = b i.castSucc from he i]
      exact gf _ fun hh' => hh' ⟨i, rfl⟩

end SurfaceHomogeneous
