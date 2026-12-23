/-
Fields with the direction of the end field on the whole of the ends.
-/
import Canon.Lemmas.SeibergWitten.ConjugationChain
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions.Nondegenerate
import Canon.Lemmas.SeibergWitten.Cylinder.NeckRemainder
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.EndBounds

/-!
# Fields with the direction of the end field on the whole of the ends

A field of a structure has the direction of the end field beyond some distance along the ends.
Reading it further and further out along the ends gives a chain of nowhere antipodal directions,
constant off a compact set, so a map to the unit quaternions which is one off a compact set
conjugates it to a field which has the direction of the end field from distance one on.  A
monopole is carried by it to a monopole.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_conjugation_to_endField`: the conjugation.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_isConjugate_endField`: every monopole is
  conjugate to one of a field with the direction of the end field where the exhaustion is above
  one.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}

/-- The translation of the thickened torus by `τ` along the vector `a`, whose last entry is one. -/
private def slide (a : Fin 3 → ℝ) (τ : ℝ) (p : Torus × ℝ) : Torus × ℝ :=
  ((p.1.1 * Circle.exp (2 * Real.pi * (τ * a 0)), p.1.2 * Circle.exp (2 * Real.pi * (τ * a 1))),
    p.2 + τ)

private theorem slide_zero (a : Fin 3 → ℝ) (p : Torus × ℝ) : slide a 0 p = p := by simp [slide]

private theorem slide_slide (a : Fin 3 → ℝ) (σ τ : ℝ) (p : Torus × ℝ) :
    slide a τ (slide a σ p) = slide a (σ + τ) p := by
  simp [slide, add_mul, mul_add, Circle.exp_add, mul_assoc, add_assoc]

private theorem slide_torusCover {a : Fin 3 → ℝ} (ha : a 2 = 1) (τ : ℝ) (v : Fin 3 → ℝ) :
    slide a τ (torusCover v) = torusCover (v + τ • a) := by
  simp [slide, torusCover, mul_add, Circle.exp_add, ha]

private theorem continuous_slide (a : Fin 3 → ℝ) :
    Continuous fun z : ℝ × Torus × ℝ => slide a z.1 z.2 := by
  unfold slide
  fun_prop

namespace PreData

variable (d : P.PreData b)

private abbrev endVec (i : Fin P.numEnds) : Fin 3 → ℝ := d.endCoord i (Pi.single 2 1)

/-- On the ends the direction of the end field does not change along the last coordinate of their
linear coordinates. -/
private theorem direction_slide (i : Fin P.numEnds) {τ : ℝ} {p : Torus × ℝ} (hp : 0 < p.2)
    (hτ : 0 < p.2 + τ) :
    direction d.isFrame d.endField (P.torusEnd i (slide (d.endVec i) τ p)) =
      direction d.isFrame d.endField (P.torusEnd i p) := by
  obtain ⟨v, rfl⟩ := surjective_torusCover p
  set y := (d.endCoord i).symm v with hy
  have hv : d.endCoord i y = v := by simp [hy]
  have hy2 : y 2 = v 2 := by rw [← d.endCoord_two i y, hv]
  have hu : Function.update y 2 (y 2 + τ) = y + τ • Pi.single 2 1 := by
    funext k
    fin_cases k <;> simp [Function.update]
  have h := d.direction_endMap_update i (y := y) (hy2 ▸ hp) (t := y 2 + τ) (hy2 ▸ hτ)
  rw [slide_torusCover (by simp [endVec, d.endCoord_two])]
  simpa [hu, endMap, endCollar, hv, endVec] using h

/-- **A field is carried to one with the direction of the end field from distance one on** by a
conjugation which is one off a compact set. -/
theorem exists_conjugation_to_endField {u : P.Field}
    (hu : IsEndField d.isFrame d.endField u) :
    ∃ (v : P.Field) (g : P.carrier → ℍ[ℝ]) (L : Set P.carrier),
      IsEndField d.isFrame d.endField v ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      (∀ x, normSq (g x) = 1) ∧ IsCompact L ∧ (∀ x ∉ L, g x = 1) ∧
      (∀ x, imQ (direction d.isFrame v x) =
        star (g x) * imQ (direction d.isFrame u x) * g x) ∧
      ∀ x, 1 < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x := by
  classical
  obtain ⟨K, hK, hKu⟩ := hu.exists_compact
  obtain ⟨B, hB⟩ := (hK.image d.contMDiff_exhaustion.continuous).bddAbove
  set T : ℝ := max B 0 + 1
  have hT1 : 1 ≤ T := le_add_of_nonneg_left (le_max_right _ _)
  have hfar : ∀ x, T ≤ d.exhaustion x →
      direction d.isFrame u x = direction d.isFrame d.endField x := fun x hx =>
    hKu x fun hxK => by
      linarith [(le_max_left B 0).trans' (hB (mem_image_of_mem _ hxK))]
  set N : P.carrier → Fin 3 → ℝ := direction d.isFrame u
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ N :=
    contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero
  have hN1 : ∀ x, N x ⬝ᵥ N x = 1 := fun x =>
    dotProduct_direction_self d.isFrame u (hu.ne_zero x)
  -- the ends side by side
  set Φ : (Σ _ : Fin P.numEnds, Torus × ℝ) → P.carrier := fun z => P.torusEnd z.1 z.2
  have hΦ : Function.Injective Φ := by
    rintro ⟨i, p⟩ ⟨j, p'⟩ (h : P.torusEnd i p = P.torusEnd j p')
    obtain rfl : i = j := by_contra fun hij =>
      (P.disjoint_torusEnd hij).le_bot ⟨mem_range_self p, h ▸ mem_range_self p'⟩
    rw [(P.isOpenEmbedding_torusEnd i).injective h]
  -- the translations of the ends, faded in between distance one half and one
  set Sh : Fin P.numEnds → ℝ → Torus × ℝ → Torus × ℝ := fun i c p =>
    slide (d.endVec i) (c * Real.smoothTransition (2 * p.2 - 1)) p with hSh
  set G : ℝ → P.carrier → Fin 3 → ℝ := fun c =>
    Function.extend Φ (fun z => N (P.torusEnd z.1 (Sh z.1 c z.2))) N
  have hGe : ∀ c i p, G c (P.torusEnd i p) = N (P.torusEnd i (Sh i c p)) := fun c i p =>
    hΦ.extend_apply _ _ ⟨i, p⟩
  have hsh : ∀ i c (p : Torus × ℝ), p.2 ≤ 1 / 2 → Sh i c p = p := fun i c p hp => by
    simp [hSh, slide_zero, Real.smoothTransition.zero_of_nonpos (by linarith : 2 * p.2 - 1 ≤ 0)]
  have hout : ∀ c x, (∀ i, x ∉ P.torusEnd i '' {p | 0 ≤ p.2}) → G c x = N x := fun c x hx => by
    by_cases hr : ∃ z, Φ z = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := hr
      show G c (P.torusEnd i p) = N (P.torusEnd i p)
      rw [hGe, hsh i c p (by
        have : p.2 < 0 := not_le.1 fun hp => hx i ⟨p, hp, rfl⟩
        linarith)]
    · exact Function.extend_apply' _ _ _ hr
  have hG : ∀ c, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (G c) := fun c x => by
    by_cases hx : ∃ i, x ∈ range (P.torusEnd i)
    · obtain ⟨i, p, rfl⟩ := hx
      have hp := P.isLocalDiffeomorph_torusEnd i p
      have hσ : ContMDiff endModel 𝓘(ℝ) ∞
          fun p : Torus × ℝ => c * Real.smoothTransition (2 * p.2 - 1) :=
        (contDiff_const.mul (Real.smoothTransition.contDiff.comp
          ((contDiff_const.mul contDiff_id).sub contDiff_const))).contMDiff.comp contMDiff_snd
      have hexp : ∀ k, ContMDiff endModel (𝓡 1) ∞ fun p : Torus × ℝ => Circle.exp
          (2 * Real.pi * (c * Real.smoothTransition (2 * p.2 - 1) * d.endVec i k)) := fun k =>
        contMDiff_circleExp.comp (contMDiff_const.mul (hσ.mul contMDiff_const))
      have hS : ContMDiff endModel endModel ∞ (Sh i c) :=
        (((contMDiff_fst.comp contMDiff_fst).mul (hexp 0)).prodMk
          ((contMDiff_snd.comp contMDiff_fst).mul (hexp 1))).prodMk (contMDiff_snd.add hσ)
      refine ((((hN.comp (P.isLocalDiffeomorph_torusEnd i).contMDiff).comp hS) _).comp _
        hp.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hp.localInverse_eventuallyEq_right] with y hy
      have hy' : P.torusEnd i (hp.localInverse y) = y := hy
      conv_lhs => rw [← hy']
      exact hGe c i _
    · push Not at hx
      refine (hN x).congr_of_eventuallyEq ?_
      filter_upwards [((isClosed_iUnion_of_finite fun i =>
        P.isClosed_image_torusEnd i).isOpen_compl.mem_nhds
          (show x ∈ (⋃ i, P.torusEnd i '' {p | 0 ≤ p.2})ᶜ from fun h => by
            obtain ⟨i, hi⟩ := mem_iUnion.1 h
            exact hx i (image_subset_range _ _ hi)))] with y hy
      exact hout c y fun i hi => hy (mem_iUnion.2 ⟨i, hi⟩)
  have hGval : ∀ c x, ∃ y, G c x = N y := fun c x => by
    by_cases hr : ∃ z, Φ z = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := hr
      exact ⟨_, hGe c i p⟩
    · exact ⟨x, Function.extend_apply' _ _ _ hr⟩
  have hG1 : ∀ c x, G c x ⬝ᵥ G c x = 1 := fun c x => by
    obtain ⟨y, hy⟩ := hGval c x
    rw [hy, hN1]
  have hG0 : G 0 = N := funext fun x => by
    by_cases hr : ∃ z, Φ z = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := hr
      show G 0 (P.torusEnd i p) = N (P.torusEnd i p)
      simp [hGe, hSh, slide_zero]
    · exact Function.extend_apply' _ _ _ hr
  -- far out every shift is the end field
  have hbeyond : ∀ c, 0 ≤ c → ∀ i (p : Torus × ℝ), 0 < p.2 → T ≤ (Sh i c p).2 →
      N (P.torusEnd i (Sh i c p)) = direction d.isFrame d.endField (P.torusEnd i p) :=
    fun c hc i p hp hpT => by
      have hp' : 0 < (Sh i c p).2 := by linarith
      rw [hfar _ (by rwa [d.exhaustion_torusEnd i _ hp'])]
      exact d.direction_slide i hp hp'
  -- short translations along the ends move no direction to its antipode
  have hev : ∀ᶠ τ in 𝓝 (0 : ℝ), ∀ i, ∀ r ∈ (univ ×ˢ Icc 0 T : Set (Torus × ℝ)),
      0 < 1 + N (P.torusEnd i r) ⬝ᵥ N (P.torusEnd i (slide (d.endVec i) τ r)) := by
    refine eventually_all.2 fun i =>
      (isCompact_univ.prod isCompact_Icc).eventually_forall_of_forall_eventually fun r _ => ?_
    have hF : Continuous fun z : ℝ × Torus × ℝ =>
        1 + N (P.torusEnd i z.2) ⬝ᵥ N (P.torusEnd i (slide (d.endVec i) z.1 z.2)) :=
      continuous_const.add (((hN.continuous.comp (P.isOpenEmbedding_torusEnd i).continuous).comp
        continuous_snd).dotProduct
          ((hN.continuous.comp (P.isOpenEmbedding_torusEnd i).continuous).comp
            (continuous_slide _)))
    refine hF.continuousAt.eventually (isOpen_Ioi.mem_nhds ?_)
    simp [slide_zero, hN1]
  obtain ⟨h₀, hh₀, hsmall⟩ := Metric.eventually_nhds_iff.1 hev
  set h : ℝ := h₀ / 2
  have hh : 0 < h := half_pos hh₀
  have hclose : ∀ i (r : Torus × ℝ) (τ : ℝ), 0 ≤ r.2 → 0 ≤ τ → τ ≤ h →
      0 < 1 + N (P.torusEnd i r) ⬝ᵥ N (P.torusEnd i (slide (d.endVec i) τ r)) :=
    fun i r τ hr hτ hτh => by
      by_cases hrT : r.2 ≤ T
      · exact hsmall (by rw [Real.dist_0_eq_abs, abs_of_nonneg hτ]
                         exact hτh.trans_lt (half_lt_self hh₀)) i r ⟨mem_univ _, hr, hrT⟩
      · have hr0 : 0 < r.2 := by linarith
        have hτ0 : 0 < r.2 + τ := by linarith
        have hn : N (P.torusEnd i (slide (d.endVec i) τ r)) = N (P.torusEnd i r) := by
          rw [hfar _ (by rw [d.exhaustion_torusEnd i _ hτ0]; show T ≤ r.2 + τ; linarith),
            hfar _ (by rw [d.exhaustion_torusEnd i _ hr0]; linarith)]
          exact d.direction_slide i hr0 hτ0
        rw [hn, hN1]
        norm_num
  obtain ⟨m, hm⟩ := exists_nat_gt (T / h)
  have hm0 : 0 < (m : ℝ) := lt_trans (by positivity) hm
  have hstep : T / m ≤ h := by
    rw [div_lt_iff₀ hh] at hm
    rw [div_le_iff₀ hm0]
    linarith
  have hchain : ∀ i < m, ∀ x ∈ (univ : Set P.carrier),
      0 < 1 + G ((i : ℝ) * (T / m)) x ⬝ᵥ G (((i + 1 : ℕ) : ℝ) * (T / m)) x := fun k _ x _ => by
    by_cases hr : ∃ z, Φ z = x
    · obtain ⟨⟨i, p⟩, rfl⟩ := hr
      simp only [Φ, hGe]
      by_cases hp : p.2 ≤ 1 / 2
      · rw [hsh _ _ p hp, hsh _ _ p hp, hN1]
        norm_num
      · have hp0 : 0 < p.2 := by linarith [not_le.1 hp]
        have hχ := Real.smoothTransition.nonneg (2 * p.2 - 1)
        have hχ1 := Real.smoothTransition.le_one (2 * p.2 - 1)
        have hTm : 0 ≤ T / m := by positivity
        have hsucc : Sh i (((k + 1 : ℕ) : ℝ) * (T / m)) p =
            slide (d.endVec i) (T / m * Real.smoothTransition (2 * p.2 - 1))
              (Sh i ((k : ℝ) * (T / m)) p) := by
          simp only [hSh, slide_slide]
          push_cast
          ring_nf
        rw [hsucc]
        exact hclose i _ _ (add_nonneg hp0.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hTm) hχ))
          (mul_nonneg hTm hχ) ((mul_le_of_le_one_right hTm hχ1).trans hstep)
    · simp only [G, Function.extend_apply' _ _ _ hr, hN1]
      norm_num
  obtain ⟨g, hg, hgW, hgo⟩ := exists_conjugating_of_chain_eq_one
    (G := fun k => G ((k : ℝ) * (T / m))) (W := univ)
    (fun k _ => ⟨(hG _).contMDiffOn, fun x _ => hG1 _ x⟩) hchain m le_rfl
  have hend : (m : ℝ) * (T / m) = T := mul_div_cancel₀ T hm0.ne'
  simp only [hend, Nat.cast_zero, zero_mul, hG0] at hgW
  set v : P.Field := fun x => ∑ k, G T x k • d.frame k x
  have hv : ∀ x, direction d.isFrame v x = G T x := fun x => direction_sum_smul d.isFrame (by
    simpa [dotProduct, sq] using hG1 T x)
  have hvT : ∀ x, 1 < d.exhaustion x →
      direction d.isFrame v x = direction d.isFrame d.endField x := fun x hx => by
    obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 (by linarith)
    rw [d.exhaustion_torusEnd i p hp] at hx
    rw [hv, hGe]
    refine hbeyond T (by linarith) i p hp ?_
    simp [hSh, slide, Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 2 * p.2 - 1)]
    linarith
  refine ⟨v, g, {x | d.exhaustion x ≤ T}, ⟨ContMDiff.sum_section fun k _ =>
      ((contMDiff_pi_space.1 (hG T)) k).smul_section
        (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame k), fun x hx => ?_,
      {x | d.exhaustion x ≤ 1}, d.isCompact_le 1, fun x hx => hvT x (not_le.1 hx)⟩,
    contMDiffOn_univ.1 hg, fun x => (hgW x (mem_univ x)).1, d.isCompact_le T, fun x hx => ?_,
    fun x => by rw [hv]; exact (hgW x (mem_univ x)).2, hvT⟩
  · have h0 := hv x
    have h1 := hG1 T x
    rw [← h0] at h1
    simp [direction, hx] at h1
  · have hxT : T < d.exhaustion x := not_le.1 hx
    obtain ⟨i, p, hp, rfl⟩ := (d.exhaustion_pos_iff x).1 (by linarith)
    rw [d.exhaustion_torusEnd i p hp] at hxT
    refine hgo _ (mem_univ _) fun k _ => ?_
    have hall : ∀ c, 0 ≤ c → G c (P.torusEnd i p) =
        direction d.isFrame d.endField (P.torusEnd i p) := fun c hc => by
      rw [hGe]
      refine hbeyond c hc i p hp (le_add_of_le_of_nonneg hxT.le ?_)
      exact mul_nonneg hc (Real.smoothTransition.nonneg _)
    show G ((k : ℝ) * (T / m)) _ = G (((k + 1 : ℕ) : ℝ) * (T / m)) _
    rw [hall _ (by positivity), hall _ (by positivity)]

/-- **Every monopole is conjugate to one of a field which has the direction of the end field
where the exhaustion is above one.** -/
theorem exists_isConjugate_endField {u : P.Field} {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hu : IsEndField d.isFrame d.endField u)
    (hf : IsEndMonopole d.isFrame u (d.form u) d.reference f) :
    ∃ (v : P.Field) (f' : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)),
      IsConjugate d.isFrame (u, f) (v, f') ∧ IsEndField d.isFrame d.endField v ∧
      IsEndMonopole d.isFrame v (d.form v) d.reference f' ∧
      ∀ x, 1 < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x := by
  obtain ⟨v, g, L, hv, hg, hg1, hL, hgL, hgc, hdir⟩ := d.exists_conjugation_to_endField hu
  have hc : IsConjugate d.isFrame (u, f)
      (v, fun x => ((f x).1 * g x, (f x).2 + conjugationForm d.isFrame u g x)) :=
    ⟨g, hg, hg1, hgc, fun x => rfl⟩
  refine ⟨v, _, hc, hv, ?_, hdir⟩
  rw [show d.form v = d.form u from (d.form_conjugate _ _ hc).symm]
  exact hf.conjugate_of_eq_one (contMDiff_direction d.isFrame u hu.contMDiff hu.ne_zero)
    (fun x => dotProduct_direction_self d.isFrame u (hu.ne_zero x)) hg hg1 hgc hL hgL

end PreData

end SeibergWitten.TorsionSide.TorusManifold

end
