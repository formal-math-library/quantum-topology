/-
Disjoint essential curves of the torus.
-/
import Canon.Lemmas.Jordan.TorusCoordinates

/-!
# Curves of a torus

Two disjoint simple closed curves of a torus that are not null-homotopic are two parallel circles
in some coordinates, so they cut it into two annuli.  Beside every such curve runs a parallel one,
homotopic to it and disjoint from it.  A null-homotopic simple closed curve bounds a disc, and a
curve that spans a continuous disc is null-homotopic.

## Main results

* `LowDimensionalTopology.Tower.nullhomotopic_of_disc`, `LowDimensionalTopology.Tower.exists_disc_of_nullhomotopic`.
* `LowDimensionalTopology.Tower.exists_parallel_curve`: **the parallel curve**.
* `LowDimensionalTopology.Tower.exists_torus_annuli`: **the two annuli**.

This file contains auxiliary lemmas only.
-/

open Set Metric Jordan Function Topology

noncomputable section

namespace LowDimensionalTopology.Tower

variable {T : Type*} [TopologicalSpace T]

/-- A curve that spans a continuous disc is null-homotopic. -/
theorem nullhomotopic_of_disc {γ : C(Circle, T)} (F : C(closedBall (0 : ℂ) 1, T))
    (h : ∀ z : Circle, F ⟨z, sphere_subset_closedBall z.2⟩ = γ z) : γ.Nullhomotopic := by
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall (0 : ℂ) 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let ι : C(Circle, closedBall (0 : ℂ) 1) :=
    ⟨fun z => ⟨z, sphere_subset_closedBall z.2⟩, continuous_subtype_val.subtype_mk _⟩
  obtain ⟨p, hp⟩ := ((id_nullhomotopic (closedBall (0 : ℂ) 1)).comp_left ι).comp_right F
  refine ⟨p, ?_⟩
  convert hp using 1
  exact ContinuousMap.ext fun z => (h z).symm

/-- A null-homotopic simple closed curve of a torus is the rim of an embedded disc. -/
theorem exists_disc_of_nullhomotopic (e : T ≃ₜ Circle × Circle) {γ : C(Circle, T)}
    (hγ : Injective γ) (hnull : γ.Nullhomotopic) :
    ∃ f : closedBall (0 : ℂ) 1 → T, IsEmbedding f ∧ f '' {z | ‖(z : ℂ)‖ = 1} = range γ := by
  obtain ⟨f, hf, hrim⟩ := exists_isEmbedding_closedBall_torus
    (γ := fun z => e (γ z)) (e.continuous.comp γ.continuous) (e.injective.comp hγ)
    (hnull.comp_right (e : C(T, Circle × Circle)))
  refine ⟨e.symm ∘ f, e.symm.isEmbedding.comp hf, ?_⟩
  rw [image_comp, hrim, ← range_comp]
  exact congrArg range (funext fun z => e.symm_apply_apply (γ z))

/-- A curve that is not null-homotopic in a torus is the meridian in some coordinates. -/
theorem exists_coordinates_meridian (e : T ≃ₜ Circle × Circle) {γ : C(Circle, T)}
    (hγ : Injective γ) (hess : ¬ γ.Nullhomotopic) :
    ∃ H : T ≃ₜ Circle × Circle, ∀ z, H (γ z) = (z, 1) := by
  obtain ⟨h, hh⟩ := exists_homeomorph_torus_meridian (γ := fun z => e (γ z))
    (e.continuous.comp γ.continuous) (e.injective.comp hγ) fun hn => hess (by
      have h' := hn.comp_right (e.symm : C(Circle × Circle, T))
      convert h'
      exact ContinuousMap.ext fun z => (e.symm_apply_apply (γ z)).symm)
  refine ⟨e.trans h.symm, fun z => ?_⟩
  rw [Homeomorph.trans_apply, ← hh z, h.symm_apply_apply]

/-- **The parallel curve.**  Beside a curve that is not null-homotopic runs a disjoint one that is
homotopic to it. -/
theorem exists_parallel_curve (e : T ≃ₜ Circle × Circle) {γ : C(Circle, T)}
    (hγ : Injective γ) (hess : ¬ γ.Nullhomotopic) :
    ∃ γ' : C(Circle, T), Injective γ' ∧ γ.Homotopic γ' ∧ Disjoint (range γ) (range γ') := by
  obtain ⟨H, hH⟩ := exists_coordinates_meridian e hγ hess
  refine ⟨⟨fun z => H.symm (z, Circle.exp Real.pi),
    H.symm.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    fun a b hab => congrArg Prod.fst (H.symm.injective hab), ⟨{
      toFun := fun p => H.symm (p.2, Circle.exp (Real.pi * p.1))
      continuous_toFun := H.symm.continuous.comp (continuous_snd.prodMk (Circle.exp.continuous.comp
        (continuous_const.mul (continuous_subtype_val.comp continuous_fst))))
      map_zero_left := fun z => H.injective (by simp [hH])
      map_one_left := fun z => by simp }⟩, ?_⟩
  refine disjoint_left.2 ?_
  rintro _ ⟨z, rfl⟩ ⟨w, hw⟩
  have h := congrArg (fun x => (H x).2) hw
  simp only [ContinuousMap.coe_mk, Homeomorph.apply_symm_apply, hH] at h
  rw [← Circle.exp_zero, Circle.exp_eq_exp] at h
  obtain ⟨m, hm⟩ := h
  rcases le_or_gt m 0 with hm0 | hm0
  · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
    nlinarith [Real.pi_pos]
  · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
    nlinarith [Real.pi_pos]

/-- Two disjoint curves that are not null-homotopic are the two meridians at the arguments `0`
and `θ` in some coordinates. -/
theorem exists_coordinates_meridians (e : T ≃ₜ Circle × Circle) {γ γ' : C(Circle, T)}
    (hγ : Injective γ) (hγ' : Injective γ') (hess : ¬ γ.Nullhomotopic)
    (hess' : ¬ γ'.Nullhomotopic) (hdisj : Disjoint (range γ) (range γ')) :
    ∃ (H : T ≃ₜ Circle × Circle) (θ : ℝ), θ ∈ Ioo 0 (2 * Real.pi) ∧
      H '' range γ = {x | x.2 = 1} ∧ H '' range γ' = {x | x.2 = Circle.exp θ} := by
  obtain ⟨H, hH⟩ := exists_coordinates_meridian e hγ hess
  set β : Circle → Circle × Circle := fun z => H (γ' z)
  have hβ : Continuous β := H.continuous.comp γ'.continuous
  have hH1 : H '' range γ = {x | x.2 = 1} := by
    rw [← range_comp]
    ext x
    exact ⟨by rintro ⟨z, rfl⟩; simp [hH], fun hx => ⟨x.1, by simp [hH, Prod.ext_iff, hx.out]⟩⟩
  have hoff : ∀ z, (β z).2 ≠ 1 := fun z h1 => by
    obtain ⟨y, hy, he⟩ := hH1.superset (show β z ∈ {x : Circle × Circle | x.2 = 1} from h1)
    exact disjoint_left.1 hdisj hy ⟨z, H.injective he.symm⟩
  have hβess : ¬ (⟨β, hβ⟩ : C(Circle, Circle × Circle)).Nullhomotopic := fun hn => hess' (by
    convert hn.comp_right (H.symm : C(Circle × Circle, T))
    exact ContinuousMap.ext fun z => (H.symm_apply_apply (γ' z)).symm)
  -- in the chart of the complement the second curve winds about the origin
  have hβc : Continuous fun z => torusChartInv 1 (β z) :=
    (continuousOn_torusChartInv 1).comp_continuous hβ hoff
  have hβi : Injective fun z => torusChartInv 1 (β z) := fun a b hab => by
    have h' := congrArg (torusChart 1) hab
    simp only [torusChart_torusChartInv 1 (hoff _)] at h'
    exact hγ' (H.injective h')
  have hK : IsCompact (range fun z => torusChartInv 1 (β z)) := isCompact_range hβc
  have hE : (range fun z => torusChartInv 1 (β z)) ⊆ {0}ᶜ := by
    rintro _ ⟨z, rfl⟩
    exact mapsTo_torusChartInv 1 (hoff z)
  have h0 : (0 : ℂ) ∈ inside (range fun z => torusChartInv 1 (β z)) :=
    (mem_inside_or_mem_outside fun h => hE h rfl).resolve_right fun h =>
      hβess (nullhomotopic_of_hasLogOn hβ 1 hoff (hasLogOn_id_of_zero_mem_outside hK h))
  obtain ⟨r, hr, hrsub⟩ := Metric.isOpen_iff.1 (isOpen_inside hK.isClosed) 0 h0
  obtain ⟨R, hR⟩ := hK.isBounded.subset_ball 0
  obtain ⟨K, hKc, hK0, hK1, hKsupp⟩ := exists_isotopy_sphere hβc hβi (half_pos hr)
    ((closedBall_subset_ball (half_lt_self hr)).trans hrsub) hR
  have hU : IsOpen {x : Circle × Circle | x.2 ≠ 1} := isOpen_ne_fun continuous_snd continuous_const
  obtain ⟨G, -, -, hG⟩ := exists_isotopy_conjugate hU (continuousOn_torusChart 1)
    (continuousOn_torusChartInv 1) (mapsTo_torusChart 1) (mapsTo_torusChartInv 1)
    (fun z hz => torusChartInv_torusChart 1 hz) (fun x hx => torusChart_torusChartInv 1 hx)
    hKc hK0 ((isCompact_closedBall 0 R).diff isOpen_ball) (fun z hz hz0 => hz.2 (by
      rw [mem_singleton_iff.1 hz0]
      exact mem_ball_self (by positivity))) hKsupp
  have hρ : 0 < 17 * (r / 2) / 18 := by positivity
  set ρ := 17 * (r / 2) / 18
  -- the isotopy keeps the first meridian
  have hsupp : ∀ z : ℂ, z = 0 → K 1 z = z := fun z hz => hKsupp 1 z fun h => h.2 (by
    rw [hz]
    exact mem_ball_self (by positivity))
  have hpunct : K 1 '' {0}ᶜ = {0}ᶜ := by
    rw [image_compl_eq (K 1).bijective, image_singleton, hsupp 0 rfl]
  have hrange : torusChart 1 '' {0}ᶜ = {x : Circle × Circle | x.2 ≠ 1} :=
    subset_antisymm (image_subset_iff.2 (mapsTo_torusChart 1)) fun x hx =>
      ⟨torusChartInv 1 x, mapsTo_torusChartInv 1 hx, torusChart_torusChartInv 1 hx⟩
  have hfix : G 1 '' {x | x.2 = 1} = {x | x.2 = 1} := by
    have h := hG 1 {0}ᶜ subset_rfl
    rw [hpunct, hrange] at h
    have h' := congrArg compl h
    rw [← image_compl_eq (G 1).bijective] at h'
    convert h' using 2 <;> ext x <;> simp
  refine ⟨H.trans (G 1), 4 * Real.arctan ρ, ⟨by have := Real.arctan_pos.2 hρ; positivity, ?_⟩,
    ?_, ?_⟩
  · nlinarith [Real.arctan_lt_pi_div_two ρ, Real.pi_pos]
  · show (fun x => G 1 (H x)) '' range γ = _
    rw [← image_image (G 1) H, hH1, hfix]
  · have hb : H '' range γ' = torusChart 1 '' range fun z => torusChartInv 1 (β z) := by
      rw [← range_comp, ← range_comp]
      exact congrArg range (funext fun z => (torusChart_torusChartInv 1 (hoff z)).symm)
    show (fun x => G 1 (H x)) '' range γ' = _
    rw [← image_image (G 1) H, hb, hG 1 _ hE, hK1, image_torusChart_sphere 1 hρ, one_mul]

/-- Angles of one turn that give one point are equal. -/
theorem eq_of_exp_eq {a b : ℝ} (h : Circle.exp a = Circle.exp b) (hlt : |a - b| < 2 * Real.pi) :
    a = b := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
  rcases eq_or_ne m 0 with rfl | h0
  · simpa using hm
  have h1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs h0
  rw [hm, add_sub_cancel_left, abs_mul, abs_of_pos Real.two_pi_pos] at hlt
  nlinarith [Real.pi_pos]

/-- **The two annuli.**  Two disjoint curves that are not null-homotopic cut a torus into two
closed annuli, each with the curves as its ends. -/
theorem exists_torus_annuli (e : T ≃ₜ Circle × Circle) {γ γ' : C(Circle, T)}
    (hγ : Injective γ) (hγ' : Injective γ') (hess : ¬ γ.Nullhomotopic)
    (hess' : ¬ γ'.Nullhomotopic) (hdisj : Disjoint (range γ) (range γ')) :
    ∃ k : Fin 2 → C(Circle × unitInterval, T),
      (∀ i, Injective (k i) ∧ (range fun z => k i (z, 0)) = range γ ∧
        (range fun z => k i (z, 1)) = range γ' ∧
        IsPreconnected (range (k i) \ (range γ ∪ range γ'))) ∧
      range (k 0) ∪ range (k 1) = univ ∧ range (k 0) ∩ range (k 1) = range γ ∪ range γ' := by
  obtain ⟨H, θ, ⟨hθ0, hθ2⟩, h1, h2⟩ := exists_coordinates_meridians e hγ hγ' hess hess' hdisj
  have hπ := Real.pi_pos
  -- an annulus over an interval of angles
  let k : ℝ → ℝ → C(Circle × unitInterval, T) := fun a b =>
    ⟨fun p => H.symm (p.1, Circle.exp (a + (p.2 : ℝ) * (b - a))), H.symm.continuous.comp
      (continuous_fst.prodMk (Circle.exp.continuous.comp (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).mul continuous_const))))⟩
  have hrange : ∀ (γ₀ : C(Circle, T)) (φ : ℝ), H '' range γ₀ = {x | x.2 = Circle.exp φ} →
      (range fun z => H.symm (z, Circle.exp φ)) = range γ₀ := fun γ₀ φ h => by
    rw [← H.preimage_image (range γ₀), h]
    ext y
    refine ⟨?_, fun hy => ⟨(H y).1, ?_⟩⟩
    · rintro ⟨z, rfl⟩
      simp
    · rw [← (show (H y).2 = Circle.exp φ from hy)]
      exact H.symm_apply_apply y
  have h1' : ∀ φ, Circle.exp φ = 1 → (range fun z => H.symm (z, Circle.exp φ)) = range γ :=
    fun φ hφ => hrange γ φ (hφ ▸ h1)
  have hpoint : ∀ y, y ∈ range γ ↔ (H y).2 = 1 := fun y =>
    (H.injective.mem_set_image (s := range γ)).symm.trans (Set.ext_iff.1 h1 (H y))
  have hpoint' : ∀ y, y ∈ range γ' ↔ (H y).2 = Circle.exp θ := fun y =>
    (H.injective.mem_set_image (s := range γ')).symm.trans (Set.ext_iff.1 h2 (H y))
  -- what the annulus of one arc is
  have key : ∀ a b : ℝ, |b - a| < 2 * Real.pi → a ≠ b → Circle.exp a = 1 →
      Circle.exp b = Circle.exp θ → Injective (k a b) ∧ (range fun z => k a b (z, 0)) = range γ ∧
        (range fun z => k a b (z, 1)) = range γ' ∧
        IsPreconnected (range (k a b) \ (range γ ∪ range γ')) := fun a b hab hne ha hb => by
    have hinj : Injective (k a b) := by
      rintro ⟨z, s⟩ ⟨w, t⟩ hst
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 (H.symm.injective hst)
      have hst' : |(s : ℝ) - t| ≤ 1 :=
        abs_le.2 ⟨by linarith [s.2.1, t.2.2], by linarith [s.2.2, t.2.1]⟩
      have := eq_of_exp_eq h₂ (by
        rw [show a + (s : ℝ) * (b - a) - (a + t * (b - a)) = (s - t) * (b - a) by ring, abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) hst').trans_lt hab)
      exact Prod.ext h₁ (Subtype.ext (mul_right_cancel₀ (sub_ne_zero.2 hne.symm) (by linarith)))
    have e0 : (range fun z => k a b (z, 0)) = range γ := by
      simpa [k] using h1' a ha
    have e1 : (range fun z => k a b (z, 1)) = range γ' := by
      simpa [k] using hrange γ' b (hb ▸ h2)
    refine ⟨hinj, e0, e1, ?_⟩
    have : range (k a b) \ (range γ ∪ range γ') =
        k a b '' (univ ×ˢ (Subtype.val ⁻¹' Ioo (0 : ℝ) 1)) := by
      refine subset_antisymm ?_ ?_
      · rintro _ ⟨⟨⟨z, t⟩, rfl⟩, hn⟩
        refine ⟨(z, t), ⟨mem_univ _, lt_of_le_of_ne t.2.1 fun h0 => hn (.inl (e0.subset
          ⟨z, ?_⟩)), lt_of_le_of_ne t.2.2 fun h0 => hn (.inr (e1.subset ⟨z, ?_⟩))⟩, rfl⟩
        · rw [show t = 0 from Subtype.ext h0.symm]
        · rw [show t = 1 from Subtype.ext h0]
      · rintro _ ⟨⟨z, t⟩, ⟨-, ht0, ht1⟩, rfl⟩
        refine ⟨mem_range_self _, ?_⟩
        rintro (h | h)
        · obtain ⟨w, hw⟩ := e0.superset h
          exact ht0.ne' (congrArg (Subtype.val ∘ Prod.snd) (hinj hw)).symm
        · obtain ⟨w, hw⟩ := e1.superset h
          exact ht1.ne (congrArg (Subtype.val ∘ Prod.snd) (hinj hw)).symm
    rw [this]
    refine (isPreconnected_univ.prod ?_).image _ (k a b).continuous.continuousOn
    rw [IsInducing.subtypeVal.isPreconnected_image.symm, Subtype.image_preimage_coe,
      inter_eq_right.2 Ioo_subset_Icc_self]
    exact isPreconnected_Ioo
  have hsnd : ∀ a b : ℝ, ∀ y, y ∈ range (k a b) ↔
      ∃ t ∈ Icc (0 : ℝ) 1, (H y).2 = Circle.exp (a + t * (b - a)) := fun a b y => by
    constructor
    · rintro ⟨⟨z, t⟩, rfl⟩
      exact ⟨t, t.2, by simp [k]⟩
    · rintro ⟨t, ht, he⟩
      exact ⟨((H y).1, ⟨t, ht⟩), by simp only [k, ContinuousMap.coe_mk, ← he, Prod.mk.eta,
        H.symm_apply_apply]⟩
  refine ⟨![k 0 θ, k (2 * Real.pi) θ], Fin.forall_fin_two.2
    ⟨key 0 θ (by rw [sub_zero, abs_of_pos hθ0]; exact hθ2) hθ0.ne Circle.exp_zero rfl,
     key (2 * Real.pi) θ (by rw [abs_of_neg (by linarith)]; linarith) hθ2.ne'
      Circle.exp_two_pi rfl⟩, ?_, ?_⟩
  · refine eq_univ_of_forall fun y => ?_
    obtain ⟨φ, hφ, hφ0, hφ2⟩ : ∃ φ : ℝ, Circle.exp φ = (H y).2 ∧ 0 ≤ φ ∧ φ ≤ 2 * Real.pi := by
      by_cases h0 : 0 ≤ Complex.arg ((H y).2 : ℂ)
      · exact ⟨_, Circle.exp_arg _, h0, by linarith [Complex.arg_le_pi ((H y).2 : ℂ)]⟩
      · refine ⟨Complex.arg ((H y).2 : ℂ) + 2 * Real.pi, ?_, ?_, by linarith⟩
        · rw [Circle.exp_add, Circle.exp_two_pi, mul_one, Circle.exp_arg]
        · linarith [Complex.neg_pi_lt_arg ((H y).2 : ℂ)]
    rcases le_or_gt φ θ with h | h
    · exact .inl ((hsnd 0 θ y).2 ⟨φ / θ, ⟨by positivity, (div_le_one hθ0).2 h⟩, by
        rw [zero_add, sub_zero, div_mul_cancel₀ _ hθ0.ne', hφ]⟩)
    · refine .inr ((hsnd (2 * Real.pi) θ y).2 ⟨(2 * Real.pi - φ) / (2 * Real.pi - θ),
        ⟨div_nonneg (by linarith) (by linarith), (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩)
      rw [show θ - 2 * Real.pi = -(2 * Real.pi - θ) by ring, mul_neg,
        div_mul_cancel₀ _ (by linarith), ← sub_eq_add_neg, sub_sub_cancel, hφ]
  · ext y
    rw [mem_inter_iff, show (![k 0 θ, k (2 * Real.pi) θ]) 0 = k 0 θ from rfl,
      show (![k 0 θ, k (2 * Real.pi) θ]) 1 = k (2 * Real.pi) θ from rfl, hsnd, hsnd, mem_union,
      hpoint, hpoint']
    constructor
    · rintro ⟨⟨s, hs, hs'⟩, t, ht, ht'⟩
      set u := 0 + s * (θ - 0) with hu
      set v := 2 * Real.pi + t * (θ - 2 * Real.pi) with hv
      have hu0 : 0 ≤ u ∧ u ≤ θ := by constructor <;> nlinarith [hs.1, hs.2]
      have hv0 : θ ≤ v ∧ v ≤ 2 * Real.pi := by constructor <;> nlinarith [ht.1, ht.2]
      by_cases hd : v - u = 2 * Real.pi
      · left
        rw [hs', show u = 0 by linarith, Circle.exp_zero]
      · right
        have := eq_of_exp_eq (ht'.symm.trans hs') (abs_lt.2 ⟨by linarith,
          lt_of_le_of_ne (by linarith) hd⟩)
        rw [hs', show u = θ by linarith]
    · rintro (h | h)
      · exact ⟨⟨0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩,
          0, ⟨le_rfl, zero_le_one⟩, by simp [h]⟩
      · exact ⟨⟨1, ⟨zero_le_one, le_rfl⟩, by simp [h]⟩,
          1, ⟨zero_le_one, le_rfl⟩, by simp [h]⟩

end LowDimensionalTopology.Tower
