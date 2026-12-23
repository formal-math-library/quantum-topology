/-
Loops that wind once monotonically around the axis of a closed braid.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.TopologicalTheories.Rank.Model.SmoothLoop

/-!
# Monotone loops in the complement of a closed braid

Every word in the generators of the group of a closed braid is the class of a smooth loop that
winds once and monotonically around the axis: it follows a smooth loop of the page during a short
stretch of angles and runs round a small circle about the axis for the rest of the turn, which
does not count.  Such a curve is unknotted, as it may be moved straight onto a round circle.

## Main results

* `FarTopology.Rank.exists_monotone_loop`: the loop and its class.
-/

open Set Metric Topology Filter Braid Braid.ClosedBraid Braid.Straighten
open scoped Manifold unitInterval ContDiff

noncomputable section

namespace FarTopology.Rank

variable {n m : ℕ} {w : List (Fin (n - 1) × Bool)}
  {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}

/-- Two loops of a subset joined by a family of loops of the subset are homotopic in it. -/
theorem homotopic_subtypeMk {X : Type*} [TopologicalSpace X] {s : Set X} {x : X} {p q : Path x x}
    (hp : ∀ u, p u ∈ s) (hq : ∀ u, q u ∈ s) (H : I × I → X) (hH : Continuous H)
    (hs : ∀ v, H v ∈ s) (h₀ : ∀ u, H (0, u) = p u) (h₁ : ∀ u, H (1, u) = q u)
    (hl : ∀ t, H (t, 0) = x) (hr : ∀ t, H (t, 1) = x) :
    (p.subtypeMk hp).Homotopic (q.subtypeMk hq) :=
  ⟨{ toFun := fun v => ⟨H v, hs v⟩
     continuous_toFun := hH.subtype_mk _
     map_zero_left := fun u => Subtype.ext (h₀ u)
     map_one_left := fun u => Subtype.ext (h₁ u)
     prop' := fun t u hu => Subtype.ext <| by
       rcases hu with rfl | rfl
       · exact (hl t).trans p.source.symm
       · exact (hr t).trans p.target.symm }⟩

/-- A function that rests outside the unit interval, sped up and repeated with period one, is
smooth. -/
theorem contDiff_comp_fract {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E}
    {b : E} (hf : ContDiff ℝ ∞ f) (h₀ : ∀ u ≤ 0, f u = b) (h₁ : ∀ u, 1 ≤ u → f u = b) {N : ℝ}
    (hN : 2 ≤ N) : ContDiff ℝ ∞ fun u => f (N * Int.fract u) := by
  refine contDiff_iff_contDiffAt.2 fun u => ?_
  by_cases h : u = ⌊u⌋
  · have hg : ContDiff ℝ ∞ fun x => f (N * (x - ⌊u⌋)) :=
      hf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (⌊u⌋ : ℝ) - 1 / 2 < u by linarith)
      (show u < (⌊u⌋ : ℝ) + 1 / 2 by linarith)] with x hx
    rcases le_or_gt (⌊u⌋ : ℝ) x with hle | hlt
    · have : ⌊x⌋ = ⌊u⌋ := Int.floor_eq_iff.2 ⟨hle, by linarith [hx.2]⟩
      rw [Int.fract, this]
    · have hfl : ⌊x⌋ = ⌊u⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
      rw [h₀ (N * (x - ⌊u⌋)) (by nlinarith), Int.fract, hfl]
      refine h₁ _ ?_
      push_cast
      nlinarith [hx.1]
  · have hg : ContDiff ℝ ∞ fun x => f (N * (x - ⌊u⌋)) :=
      hf.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
    refine hg.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne (Int.floor_le u) (Ne.symm h))
      (Int.lt_floor_add_one u)] with x hx
    rw [Int.fract, show ⌊x⌋ = ⌊u⌋ from Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩]

/-- **Monotone loops.** For every word `g` in the generators of the group of a closed braid there
is a smooth closed curve in the half-plane, radius and height as functions of the angle, whose
points at those angles avoid the braid and whose turn from `θ₀` has the class of `g`. -/
theorem exists_monotone_loop (hw : w ≠ []) (hL : IsClosedBraid w L) :
    ∃ (x₀ : ↥(L.carrierᶜ))
      (e : PresentedGroup (Set.range (artinRelator w)) ≃* FundamentalGroup ↥(L.carrierᶜ) x₀),
      ∀ g : FreeGroup (Fin n), ∃ (P : ℝ → ℝ × ℝ) (θ₀ : ℝ), ContDiff ℝ ∞ P ∧
        (∀ θ, P (θ + 2 * Real.pi) = P θ) ∧ (∀ θ, 0 < (P θ).1) ∧
        ∃ (γ : Path (x₀ : EuclideanSpace ℝ (Fin 3)) x₀) (hγ : ∀ u, γ u ∈ L.carrierᶜ),
          (∀ θ, cyl (P θ) θ ∈ L.carrierᶜ) ∧
          (∀ u : I, γ u = cyl (P (θ₀ + 2 * Real.pi * u)) (θ₀ + 2 * Real.pi * u)) ∧
          e (PresentedGroup.mk _ g) = FundamentalGroup.fromPath ⟦γ.subtypeMk hγ⟧ := by
  obtain ⟨ζ, ψ, -, e, hζ, -, -, -, -, -, -, he⟩ := hL.exists_mulEquiv_presentedGroup_slice hw
  refine ⟨_, e, fun g => ?_⟩
  obtain ⟨l, hl, hlg⟩ := VanKampen.exists_loopClass_eq (base_mem_page n) (ψ.symm g)
  set ℓ : ℝ := (w.length : ℝ) with hℓ
  have hℓ1 : 1 ≤ ℓ := by rw [hℓ]; exact_mod_cast List.length_pos_iff.2 hw
  have hUopen : IsOpen L.carrierᶜ := L.isCompact_carrier.isClosed.isOpen_compl
  set C : ℂ × ℝ → EuclideanSpace ℝ (Fin 3) := cylMap n ℓ with hC
  have hCc : Continuous C := continuous_cylMap n ℓ
  set V : Set ℂ := {q | q.re < n ∧ C (q, 1 / 4) ∈ L.carrierᶜ} with hV
  have hVopen : IsOpen V := (isOpen_lt Complex.continuous_re continuous_const).inter
    (hUopen.preimage (hCc.comp (continuous_id.prodMk continuous_const)))
  set l₁ : Path (base n) (base n) :=
    (l.map (continuous_wordMap w (1 / 4))).cast (wordMap_base w _).symm (wordMap_base w _).symm
    with hl₁
  have hl₁V : ∀ t, l₁ t ∈ V := fun t =>
    ⟨(wordMap_re_lt_iff w _ _ n (by linarith)).2 (hl t).1,
      hL.image_wordChart_subset_compl_carrier hw
        ⟨(⟨l t, hl t⟩, 1 / 4), ⟨mem_univ _, by norm_num, by rw [← hℓ]; linarith⟩, rfl⟩⟩
  obtain ⟨f, hf, hf0, hf1, hfV, l₂, hl₂, hl₂f, hhom⟩ := exists_smooth_loop hVopen l₁ hl₁V
  -- a short stretch of depths
  obtain ⟨ε, hε, hεU⟩ := (((isCompact_Icc (a := (0 : ℝ)) (b := 1)).image hf.continuous).prod
    (isCompact_singleton (x := (1 / 4 : ℝ)))).exists_thickening_subset_open
    (hUopen.preimage hCc) (by
      rintro ⟨q, s⟩ ⟨⟨u, -, rfl⟩, hs⟩
      obtain rfl : s = 1 / 4 := hs
      exact (hfV u).2)
  obtain ⟨N, hN2, hNε⟩ : ∃ N : ℝ, 2 ≤ N ∧ ℓ / N < ε := by
    refine ⟨max 2 (2 * ℓ / ε), le_max_left _ _, ?_⟩
    have h := le_max_right (2 : ℝ) (2 * ℓ / ε)
    rw [div_le_iff₀ hε] at h
    rw [div_lt_iff₀ (lt_of_lt_of_le two_pos (le_max_left _ _))]
    nlinarith
  have hbase : ∀ s, C (base n, s) ∈ L.carrierᶜ := fun s => by
    refine hL.axisTube_subset_compl_carrier hw ?_
    show cylMap n ℓ (base n, s) 0 ^ 2 + cylMap n ℓ (base n, s) 1 ^ 2 < 1 / 4
    rw [cylMap_sq_add_sq]
    simp [base]
    norm_num
  have hnear : ∀ u d, |d - 1 / 4| < ε → C (f u, d) ∈ L.carrierᶜ := fun u d hd => by
    by_cases hu : u ∈ Icc (0 : ℝ) 1
    · refine hεU (mem_thickening_iff.2 ⟨(f u, 1 / 4), ⟨mem_image_of_mem f hu, rfl⟩, ?_⟩)
      simp [Prod.dist_eq, Real.dist_eq]
      simpa using hd
    · rw [show f u = base n by
        rcases not_and_or.1 hu with h | h
        exacts [hf0 _ (le_of_lt (not_le.1 h)), hf1 _ (le_of_lt (not_le.1 h))]]
      exact hbase d
  -- the curve
  set F : ℝ → ℂ := fun v => f (N * Int.fract v) with hF
  set θ₀ : ℝ := Real.pi / (2 * ℓ) with hθ₀
  set P : ℝ → ℝ × ℝ := fun θ => pagePos n (F (θ / (2 * Real.pi) - 1 / (4 * ℓ))) with hP
  have hcyl : ∀ θ, cyl (P θ) θ = C (F (θ / (2 * Real.pi) - 1 / (4 * ℓ)),
      ℓ * θ / (2 * Real.pi)) := fun θ => by
    simp only [hP, hC, cylMap]
    congr 1
    field_simp
  have hθv : ∀ u : ℝ, cyl (P (θ₀ + 2 * Real.pi * u)) (θ₀ + 2 * Real.pi * u) =
      C (F u, 1 / 4 + ℓ * u) := fun u => by
    rw [hcyl]
    congr 2
    · congr 1
      rw [hθ₀]
      field_simp
      ring
    · rw [hθ₀]
      field_simp
      ring
  have hmemC : ∀ v : ℝ, C (F v, 1 / 4 + ℓ * v) ∈ L.carrierᶜ := fun v => by
    have hper : C (F v, 1 / 4 + ℓ * v) = C (F v, 1 / 4 + ℓ * Int.fract v) := by
      rw [hC, ← cylMap_add_int_mul ℓ (by linarith) _ (1 / 4 + ℓ * Int.fract v) ⌊v⌋, Int.fract]
      congr 2
      ring
    rw [hper]
    by_cases hfr : N * Int.fract v < 1
    · refine hnear _ _ ?_
      have h0 := Int.fract_nonneg v
      rw [abs_lt]
      rw [div_lt_iff₀ (by linarith)] at hNε
      constructor <;> nlinarith
    · simp only [hF]
      rw [hf1 _ (not_lt.1 hfr)]
      exact hbase _
  refine ⟨P, θ₀, ?_, fun θ => ?_, fun θ => ?_, ?_⟩
  · exact (contDiff_pagePos n).comp ((contDiff_comp_fract hf hf0 hf1 hN2).comp
      ((contDiff_id.div_const _).sub contDiff_const))
  · simp only [hP, hF]
    congr 3
    rw [show (θ + 2 * Real.pi) / (2 * Real.pi) - 1 / (4 * ℓ) =
      θ / (2 * Real.pi) - 1 / (4 * ℓ) + (1 : ℤ) by push_cast; field_simp; ring,
        Int.fract_add_intCast]
  · simp only [hP, hF, pagePos]
    have := (hfV (N * Int.fract (θ / (2 * Real.pi) - 1 / (4 * ℓ)))).1
    linarith
  set x₀ : EuclideanSpace ℝ (Fin 3) := (ζ ⟨base n, base_mem_page n⟩ :) with hx₀
  have hx : x₀ = C (base n, 1 / 4) := by
    rw [hx₀, hζ]
    simp only [wordChart, wordMap_base, hC, ← hℓ]
  have hCf : ∀ u, u ≤ 0 ∨ 1 ≤ u → C (f u, 1 / 4) = x₀ := fun u hu => by
    rw [hx, hu.elim (hf0 u) (hf1 u)]
  let γ : Path x₀ x₀ :=
    { toFun := fun u => C (f (N * u), 1 / 4 + ℓ * u)
      continuous_toFun := hCc.comp ((hf.continuous.comp (by fun_prop)).prodMk (by fun_prop))
      source' := by simp [hx, hf0]
      target' := by
        simp only [Icc.coe_one, mul_one]
        rw [hf1 N (by linarith), hx, hC]
        simpa using cylMap_add_int_mul ℓ (by linarith) (base n) (1 / 4) 1 }
  have hFu : ∀ u : I, F u = f (N * u) := fun u => by
    rcases eq_or_lt_of_le u.2.2 with h | h
    · simp only [hF, h, Int.fract_one, mul_zero, mul_one]
      rw [hf0 _ le_rfl, hf1 N (by linarith)]
    · simp only [hF, Int.fract_eq_self.2 ⟨u.2.1, h⟩]
  have hγC : ∀ u : I, γ u = C (F u, 1 / 4 + ℓ * u) := fun u => by
    rw [hFu]; rfl
  refine ⟨γ, fun u => hγC u ▸ hmemC u, fun θ => ?_, fun u => (hγC u).trans (hθv u).symm, ?_⟩
  · have h := hθv ((θ - θ₀) / (2 * Real.pi))
    rw [show θ₀ + 2 * Real.pi * ((θ - θ₀) / (2 * Real.pi)) = θ by field_simp; ring] at h
    rw [h]
    exact hmemC _
  rw [show PresentedGroup.mk _ g = PresentedGroup.mk _ (ψ (ψ.symm g)) by rw [ψ.apply_symm_apply],
    he, ← hlg]
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  -- the smooth loop at the depth one quarter
  let δ : Path x₀ x₀ :=
    { toFun := fun u => C (f u, 1 / 4)
      continuous_toFun := hCc.comp ((hf.continuous.comp continuous_subtype_val).prodMk
        continuous_const)
      source' := hCf _ (.inl le_rfl)
      target' := hCf _ (.inr le_rfl) }
  have hδ : ∀ u, δ u ∈ L.carrierᶜ := fun u => (hfV u).2
  refine Path.Homotopic.trans (p₁ := δ.subtypeMk hδ) ?_ ?_
  · -- carry the homotopy of the page into space
    obtain ⟨H⟩ := hhom
    refine ⟨{
      toFun := fun v => ⟨C ((H v : ℂ), 1 / 4), (H v).2.2⟩
      continuous_toFun := (hCc.comp ((continuous_subtype_val.comp H.continuous).prodMk
        continuous_const)).subtype_mk _
      map_zero_left := fun u => Subtype.ext ?_
      map_one_left := fun u => Subtype.ext ?_
      prop' := fun t u hu => Subtype.ext ?_ }⟩
    · rw [H.apply_zero]
      exact (hζ ⟨l u, hl u⟩).symm
    · rw [H.apply_one]
      exact congrArg (fun z => C (z, 1 / 4)) (hl₂f u)
    · have hend : (H (t, u) : ℂ) = base n := by
        rcases hu with rfl | rfl
        · rw [H.source]
        · rw [H.target]
      show C ((H (t, u) : ℂ), 1 / 4) = _
      rw [hend, ← hx]
      rcases hu with rfl | rfl
      · exact (congrArg Subtype.val (Path.source _)).symm
      · exact (congrArg Subtype.val (Path.target _)).symm
  -- speed up, go round the axis, and stretch back over the short stretch of depths
  let σ₀ : I → I := fun t => Set.projIcc 0 1 zero_le_one (N * t)
  have hσ0 : σ₀ 0 = 0 := Set.projIcc_of_le_left _ (by simp)
  have hσ1 : σ₀ 1 = 1 := Set.projIcc_of_right_le _ (by simp; linarith)
  refine Path.Homotopic.trans ⟨Path.Homotopy.reparam (δ.subtypeMk hδ) σ₀ (by fun_prop) hσ0 hσ1⟩ ?_
  have hσf : ∀ u : I, f (σ₀ u) = f (N * u) := fun u => by
    by_cases h : N * (u : ℝ) ≤ 1
    · simp only [σ₀, Set.projIcc_of_mem zero_le_one ⟨mul_nonneg (by linarith) u.2.1, h⟩]
    · simp only [σ₀, Set.projIcc_of_right_le _ (le_of_lt (not_le.1 h))]
      rw [hf1 _ le_rfl, hf1 _ (le_of_lt (not_le.1 h))]
  set c : ℝ → ℝ := fun u => max 0 ((N * u - 1) / (N - 1)) with hc
  have hcc : Continuous c := by simp only [hc]; fun_prop
  have hc0 : c 0 = 0 := by
    simp only [hc, mul_zero, zero_sub]
    exact max_eq_left (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by linarith))
  have hc1 : c 1 = 1 := by
    simp only [hc, mul_one]
    rw [div_self (by linarith)]
    exact max_eq_right zero_le_one
  have hcu : ∀ u : I, N * (u : ℝ) < 1 → c u = 0 := fun u h =>
    max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hcle : ∀ u : I, 0 ≤ c u ∧ c u ≤ u := fun u => by
    refine ⟨le_max_left _ _, max_le u.2.1 ?_⟩
    rw [div_le_iff₀ (by linarith)]
    nlinarith [u.2.2]
  let η : Path x₀ x₀ :=
    { toFun := fun u => C (f (N * u), 1 / 4 + ℓ * c u)
      continuous_toFun := hCc.comp ((hf.continuous.comp (by fun_prop)).prodMk (by fun_prop))
      source' := by simp [hx, hf0, hc0]
      target' := by
        simp only [Icc.coe_one, mul_one, hc1]
        rw [hf1 N (by linarith), hx, hC]
        simpa using cylMap_add_int_mul ℓ (by linarith) (base n) (1 / 4) 1 }
  have hηmem : ∀ (u : I) (d : ℝ), 0 ≤ d → d ≤ u → C (f (N * u), 1 / 4 + ℓ * d) ∈ L.carrierᶜ :=
    fun u d hd0 hdu => by
      by_cases h : N * (u : ℝ) < 1
      · refine hnear _ _ ?_
        rw [div_lt_iff₀ (by linarith)] at hNε
        rw [abs_lt]
        constructor <;> nlinarith
      · rw [hf1 _ (not_lt.1 h)]
        exact hbase _
  have hη : ∀ u, η u ∈ L.carrierᶜ := fun u => hηmem u _ (hcle u).1 (hcle u).2
  have hrep : ∀ u, ((δ.subtypeMk hδ).reparam σ₀ (by fun_prop) hσ0 hσ1 u :
      EuclideanSpace ℝ (Fin 3)) = C (f (N * u), 1 / 4) := fun u => by
    show C (f (σ₀ u), 1 / 4) = _
    rw [hσf]
  have hseg : ∀ v : I × I,
      (1 - (v.1 : ℝ)) • C (f (N * v.2), 1 / 4) + (v.1 : ℝ) • η v.2 ∈ L.carrierᶜ := by
    rintro ⟨t, u⟩
    by_cases h : N * (u : ℝ) < 1
    · have he' : η u = C (f (N * u), 1 / 4) := by
        show C (f (N * u), 1 / 4 + ℓ * c u) = _
        rw [hcu u h, mul_zero, add_zero]
      simp only [he', ← add_smul, sub_add_cancel, one_smul]
      exact hnear _ _ (by simpa using hε)
    · refine hL.axisTube_subset_compl_carrier hw ?_
      have hA : ∀ s, C (f (N * u), s) ∈ axisTube := fun s => by
        rw [hf1 _ (not_lt.1 h)]
        show cylMap n ℓ (base n, s) 0 ^ 2 + cylMap n ℓ (base n, s) 1 ^ 2 < 1 / 4
        rw [cylMap_sq_add_sq]
        simp [base]
        norm_num
      exact convex_axisTube (hA _) (hA _) (by linarith [t.2.2]) t.2.1 (by ring)
  refine Path.Homotopic.trans (p₁ := η.subtypeMk hη) ?_ ?_
  · refine ⟨{
      toFun := fun v => ⟨_, hseg v⟩
      continuous_toFun := Continuous.subtype_mk (((continuous_const.sub
        (continuous_subtype_val.comp continuous_fst)).smul (hCc.comp
          ((hf.continuous.comp (by fun_prop)).prodMk continuous_const))).add
        ((continuous_subtype_val.comp continuous_fst).smul (η.continuous.comp continuous_snd))) _
      map_zero_left := fun u => Subtype.ext
        ((by simp : _ = C (f (N * u), 1 / 4)).trans (hrep u).symm)
      map_one_left := fun u => Subtype.ext ((by simp : _ = η u))
      prop' := fun t u hu => Subtype.ext ?_ }⟩
    · show (1 - (t : ℝ)) • C (f (N * u), 1 / 4) + (t : ℝ) • η u = _
      refine Eq.trans ?_ (hrep u).symm
      rcases hu with rfl | rfl
      · rw [η.source, show C (f (N * (0 : I)), 1 / 4) = x₀ from hCf _ (.inl (by simp))]
        module
      · rw [η.target, show C (f (N * (1 : I)), 1 / 4) = x₀ from hCf _ (.inr (by simp; linarith))]
        module
  · refine homotopic_subtypeMk hη _
      (fun v => C (f (N * v.2), 1 / 4 + ℓ * ((1 - v.1) * c v.2 + v.1 * v.2)))
      (hCc.comp ((hf.continuous.comp (by fun_prop)).prodMk (by fun_prop))) (fun v => ?_)
      (fun u => by show _ = C (_, _); simp) (fun u => by show _ = C (_, _); simp)
      (fun t => by simp [hc0, hx, hf0]) fun t => ?_
    · have := hcle v.2
      exact hηmem _ _ (by nlinarith [v.1.2.1, v.1.2.2, v.2.2.1])
        (by nlinarith [v.1.2.1, v.1.2.2])
    · simp only [Icc.coe_one, mul_one, hc1, sub_add_cancel]
      rw [hf1 N (by linarith), hx, hC]
      simpa using cylMap_add_int_mul ℓ (by linarith) (base n) (1 / 4) 1

end FarTopology.Rank
