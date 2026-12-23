/-
Sweep-outs by spheres of small energy are trivial.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.SquareMean
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.UnitInterval

/-!
# Positivity of the width

Let `K` be a compact subset of a Banach space with a retraction of a neighbourhood onto it, for
instance an embedded closed manifold.  Then there is `ε > 0` such that every continuous family of
maps of the sphere `OnePoint ℂ` into `K`, continuously differentiable on the plane and with energy
at most `ε²` on every square, is homotopic to the family of its values at `∞`: the homotopy takes
means over larger and larger squares and retracts them onto `K`.

* `Riemannian.Width.exists_pos_homotopicRel_of_small_energy`.
* `Riemannian.Width.exists_pos_nullhomotopic_of_small_energy`: a map of a suspension all whose
  slices have small energy is nullhomotopic, so a class that is not trivial has positive width.
-/

open Set Filter Topology MeasureTheory Complex OnePoint
open scoped unitInterval

namespace Riemannian.Width

universe u

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- A point of the plane with large norm has a large coordinate. -/
theorem lt_abs_re_or_lt_abs_im {z : ℂ} {a : ℝ} (h : 2 * a < ‖z‖) : a < |z.re| ∨ a < |z.im| := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  linarith [Complex.norm_le_abs_re_add_abs_im z]

/-- The family of means over the squares of half side `t / (1 - t)`, extended by the values at
`∞`, is continuous. -/
theorem continuous_extendedMean {X : Type*} [TopologicalSpace X] {f : X × OnePoint ℂ → V}
    (hf : Continuous f) {C : ℝ} (hC : ∀ q, ‖f q‖ ≤ C) :
    Continuous fun q : I × (X × OnePoint ℂ) => q.2.2.elim (f (q.2.1, ∞)) fun z =>
      if (q.1 : ℝ) < 1 then
        squareMean (fun w => f (q.2.1, (w : OnePoint ℂ))) z ((q.1 : ℝ) / (1 - q.1))
      else f (q.2.1, ∞) := by
  set Φ : I × (X × OnePoint ℂ) → V := fun q => q.2.2.elim (f (q.2.1, ∞)) fun z =>
    if (q.1 : ℝ) < 1 then
      squareMean (fun w => f (q.2.1, (w : OnePoint ℂ))) z ((q.1 : ℝ) / (1 - q.1))
    else f (q.2.1, ∞)
  set u : X → ℂ → V := fun s w => f (s, (w : OnePoint ℂ))
  have hu : Continuous fun q : X × ℂ => u q.1 q.2 :=
    hf.comp (continuous_fst.prodMk (continuous_coe.comp continuous_snd))
  -- the points at which the value is the value at infinity
  have hedge : ∀ q₀ : I × (X × OnePoint ℂ), (q₀.2.2 = ∞ ∨ (q₀.1 : ℝ) = 1) →
      ContinuousAt Φ q₀ := by
    rintro ⟨t₀, s₀, p₀⟩ h₀
    have hval : Φ (t₀, s₀, p₀) = f (s₀, ∞) := by
      rcases h₀ with h | h
      · simp only at h
        simp [Φ, h]
      · cases p₀ using OnePoint.rec <;> simp_all [Φ]
    rw [ContinuousAt, hval, Metric.tendsto_nhds]
    intro η hη
    obtain ⟨W, hW, T', hT', hWT⟩ := mem_nhds_prod_iff.1
      ((hf.tendsto (s₀, ∞)).eventually (Metric.ball_mem_nhds (f (s₀, ∞))
        (show 0 < η / 8 by positivity)))
    obtain ⟨T, ⟨-, hTc⟩, hTsub⟩ := hasBasis_nhds_infty.mem_iff.1 hT'
    obtain ⟨R, hR, hTR⟩ := hTc.isBounded.exists_pos_norm_le
    set C' := 2 * |C| + 1
    set L := 4 * R + C' * R / (η / 4)
    have hL : 0 ≤ L := by positivity
    -- near `(t₀, p₀)` the squares are large or far away
    have hbig : ∀ᶠ tp : I × OnePoint ℂ in 𝓝 (t₀, p₀), ∀ z : ℂ, tp.2 = z → (tp.1 : ℝ) < 1 →
        L < (tp.1 : ℝ) / (1 - tp.1) ∨ (tp.1 : ℝ) / (1 - tp.1) + R < |z.re| ∨
          (tp.1 : ℝ) / (1 - tp.1) + R < |z.im| := by
      by_cases ht : (t₀ : ℝ) < 1
      · have hp : p₀ = ∞ := h₀.resolve_right ht.ne
        subst hp
        set t₁ : ℝ := (1 + t₀) / 2
        have h01 : (t₀ : ℝ) < t₁ ∧ t₁ < 1 := ⟨by simp only [t₁]; linarith, by simp only [t₁]; linarith⟩
        have hn : (↑) '' (Metric.closedBall (0 : ℂ) (2 * (t₁ / (1 - t₁) + R)))ᶜ ∪ {∞} ∈
            𝓝 (∞ : OnePoint ℂ) :=
          hasBasis_nhds_infty.mem_of_mem ⟨Metric.isClosed_closedBall, isCompact_closedBall _ _⟩
        filter_upwards [prod_mem_nhds ((continuous_subtype_val.tendsto t₀).eventually
          (gt_mem_nhds h01.1)) hn] with tp htp z hz hlt
        refine Or.inr ?_
        have hz' : ¬ ‖z‖ ≤ 2 * (t₁ / (1 - t₁) + R) := by
          rcases htp.2 with ⟨w, hw, hwe⟩ | hinf
          · rw [hz, OnePoint.coe_eq_coe] at hwe
            subst hwe
            simpa using hw
          · rw [hz] at hinf
            exact absurd hinf (OnePoint.coe_ne_infty z)
        have hmono : (tp.1 : ℝ) / (1 - tp.1) ≤ t₁ / (1 - t₁) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          have : (tp.1 : ℝ) < t₁ := htp.1
          nlinarith
        rcases lt_abs_re_or_lt_abs_im (not_le.1 hz') with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      · have h1 : (t₀ : ℝ) = 1 := le_antisymm t₀.2.2 (not_lt.1 ht)
        have hlt : L / (L + 1) < (t₀ : ℝ) := by
          rw [h1, div_lt_one (by linarith)]
          linarith
        filter_upwards [prod_mem_nhds ((continuous_subtype_val.tendsto t₀).eventually
          (lt_mem_nhds hlt)) univ_mem] with tp htp z _ hlt'
        refine Or.inl ?_
        have h2 : L / (L + 1) < (tp.1 : ℝ) := htp.1
        rw [div_lt_iff₀ (by linarith)] at h2
        rw [lt_div_iff₀ (by linarith)]
        linarith
    have hcs : ∀ᶠ s in 𝓝 s₀, dist (f (s, ∞)) (f (s₀, ∞)) < η / 8 ∧ s ∈ W :=
      (((hf.comp (continuous_id.prodMk continuous_const)).tendsto s₀).eventually
        (Metric.ball_mem_nhds _ (by positivity))).and hW
    have hmap : Tendsto (fun q : I × (X × OnePoint ℂ) => (q.1, q.2.2)) (𝓝 (t₀, s₀, p₀))
        (𝓝 (t₀, p₀)) :=
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _
    filter_upwards [hmap.eventually hbig,
      ((continuous_fst.comp continuous_snd).tendsto (t₀, s₀, p₀)).eventually hcs] with q hq hs
    obtain ⟨t, s, p⟩ := q
    simp only [Function.comp_apply] at hs
    cases p using OnePoint.rec with
    | infty =>
      simp only [Φ, OnePoint.elim_infty]
      linarith [hs.1]
    | coe z =>
      simp only [Φ, OnePoint.elim_some]
      split_ifs with hlt
      · have hfar : ∀ w : ℂ, R < |w.re| ∨ R < |w.im| → ‖u s w - f (s, ∞)‖ ≤ η / 4 := fun w hw => by
          have hwT : w ∉ T := fun hwT => by
            have := hTR w hwT
            rcases hw with h | h
            · linarith [Complex.abs_re_le_norm w]
            · linarith [Complex.abs_im_le_norm w]
          have hmem := hWT (mk_mem_prod hs.2 (hTsub (Or.inl ⟨w, hwT, rfl⟩)))
          have h3 : dist (f (s, (w : OnePoint ℂ))) (f (s₀, ∞)) < η / 8 := hmem
          rw [← dist_eq_norm]
          have := dist_triangle_right (u s w) (f (s, ∞)) (f (s₀, ∞))
          linarith [hs.1]
        have hbound : ∀ w, ‖u s w - f (s, ∞)‖ ≤ C' := fun w =>
          (norm_sub_le _ _).trans (by
            simp only [C', u]
            linarith [hC (s, (w : OnePoint ℂ)), hC (s, ∞), le_abs_self C])
        have hm := norm_squareMean_sub_le_of_far (c := z)
          (hu.comp (Continuous.prodMk_right s)) hR (show 0 < η / 4 by positivity)
          (div_nonneg t.2.1 (by linarith)) hbound hfar (hq z rfl hlt)
        rw [← dist_eq_norm] at hm
        have hm' : dist (squareMean (u s) z ((t : ℝ) / (1 - t))) (f (s, ∞)) ≤ 2 * (η / 4) := hm
        have := dist_triangle (squareMean (u s) z ((t : ℝ) / (1 - t))) (f (s, ∞)) (f (s₀, ∞))
        show dist (squareMean (u s) z ((t : ℝ) / (1 - t))) (f (s₀, ∞)) < η
        linarith [hs.1]
      · linarith [hs.1]
  refine continuous_iff_continuousAt.2 fun q => ?_
  obtain ⟨t, s, p⟩ := q
  cases p using OnePoint.rec with
  | infty => exact hedge _ (Or.inl rfl)
  | coe z =>
    rcases eq_or_lt_of_le t.2.2 with ht | ht
    · exact hedge _ (Or.inr ht)
    have he : IsOpenEmbedding fun q : I × (X × ℂ) => (q.1, q.2.1, (q.2.2 : OnePoint ℂ)) :=
      IsOpenEmbedding.id.prodMap (IsOpenEmbedding.id.prodMap isOpenEmbedding_coe)
    rw [← he.continuousAt_iff (x := (t, s, z))]
    have hev : ∀ᶠ q : I × (X × ℂ) in 𝓝 (t, s, z), (q.1 : ℝ) < 1 :=
      ((continuous_subtype_val.comp continuous_fst).tendsto (t, s, z)).eventually (gt_mem_nhds ht)
    have hd : ContinuousAt (fun q : I × (X × ℂ) => (q.1 : ℝ) / (1 - q.1)) (t, s, z) :=
      ContinuousAt.div (continuous_subtype_val.comp continuous_fst).continuousAt
        (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt
        (by simp only [ne_eq, sub_eq_zero]; exact ht.ne')
    refine (ContinuousAt.comp (g := fun q : X × ℂ × ℝ => squareMean (u q.1) q.2.1 q.2.2)
      (f := fun q : I × (X × ℂ) => (q.2.1, q.2.2, (q.1 : ℝ) / (1 - q.1)))
      (continuous_squareMean hu).continuousAt
      ((continuous_fst.comp continuous_snd).continuousAt.prodMk
        ((continuous_snd.comp continuous_snd).continuousAt.prodMk hd))).congr ?_
    filter_upwards [hev] with q hq
    simp only [Φ, Function.comp_apply, OnePoint.elim_some, if_pos hq]
    rfl

/-- **Small energy makes a family of spheres homotopically trivial.** There is `ε > 0` such that
a continuous family of maps of `OnePoint ℂ` into `K` whose members are `C¹` on the plane with
energy at most `ε²` on every square is homotopic to the family of its values at `∞`, relative to
the constant members. -/
theorem exists_pos_homotopicRel_of_small_energy {K U : Set V} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {ρ : V → V} (hρ : ContinuousOn ρ U) (hρK : MapsTo ρ U K)
    (hρid : ∀ v ∈ K, ρ v = v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (X : Type u) [TopologicalSpace X] (F : C(X × OnePoint ℂ, K)),
      (∀ s, ContDiff ℝ 1 fun z : ℂ => (F (s, (z : OnePoint ℂ)) : V)) →
      (∀ (s : X) (c : ℂ) (r : ℝ), 0 < r →
        ∫ x in (c.re - r)..(c.re + r), ∫ y in (c.im - r)..(c.im + r),
          ‖fderiv ℝ (fun z : ℂ => (F (s, (z : OnePoint ℂ)) : V)) ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2
            ≤ ε ^ 2) →
      F.HomotopicRel (F.comp ⟨fun q => (q.1, ∞), continuous_fst.prodMk continuous_const⟩)
        {q | ∀ p, F (q.1, p) = F (q.1, ∞)} := by
  obtain ⟨δ, hδ, hδU⟩ := hK.exists_thickening_subset_open hU hKU
  refine ⟨δ / 3, by positivity, fun X _ F hF hE => ?_⟩
  set f : X × OnePoint ℂ → V := fun q => F q
  have hf : Continuous f := continuous_subtype_val.comp F.continuous
  obtain ⟨C, hC⟩ := hK.isBounded.exists_norm_le
  set Φ : I × (X × OnePoint ℂ) → V := fun q => q.2.2.elim (f (q.2.1, ∞)) fun z =>
    if (q.1 : ℝ) < 1 then
      squareMean (fun w => f (q.2.1, (w : OnePoint ℂ))) z ((q.1 : ℝ) / (1 - q.1))
    else f (q.2.1, ∞)
  have hΦc : Continuous Φ := continuous_extendedMean hf fun q => hC _ (F q).2
  have hΦU : ∀ q, Φ q ∈ U := by
    rintro ⟨t, s, p⟩
    cases p using OnePoint.rec with
    | infty => exact hKU (F (s, ∞)).2
    | coe z =>
      simp only [Φ, OnePoint.elim_some]
      split_ifs with hlt
      · rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · rw [← h0, zero_div, squareMean_zero]
          exact hKU (F (s, (z : OnePoint ℂ))).2
        · have hr : 0 < (t : ℝ) / (1 - t) := div_pos h0 (by linarith)
          obtain ⟨w, hw⟩ := exists_norm_squareMean_sub_le (hF s) z hr
            (show 0 < δ / 3 by positivity) (hE s z _ hr)
          refine hδU (Metric.mem_thickening_iff.2 ⟨_, (F (s, (w : OnePoint ℂ))).2, ?_⟩)
          rw [dist_eq_norm]
          exact lt_of_le_of_lt hw (by linarith)
      · exact hKU (F (s, ∞)).2
  let H : C(I × (X × OnePoint ℂ), K) :=
    ⟨fun q => ⟨ρ (Φ q), hρK (hΦU q)⟩,
      (hρ.comp_continuous hΦc hΦU).subtype_mk _⟩
  refine ⟨{ toContinuousMap := H, map_zero_left := ?_, map_one_left := ?_, prop' := ?_ }⟩
  · rintro ⟨s, p⟩
    apply Subtype.ext
    show ρ (Φ (0, s, p)) = F (s, p)
    cases p using OnePoint.rec with
    | infty => exact hρid _ (F (s, ∞)).2
    | coe z =>
      simp only [Φ, OnePoint.elim_some, Icc.coe_zero, zero_lt_one, ↓reduceIte, zero_div,
        squareMean_zero]
      exact hρid _ (F (s, (z : OnePoint ℂ))).2
  · rintro ⟨s, p⟩
    apply Subtype.ext
    show ρ (Φ (1, s, p)) = F (s, ∞)
    cases p using OnePoint.rec with
    | infty => exact hρid _ (F (s, ∞)).2
    | coe z =>
      simp only [Φ, OnePoint.elim_some, Icc.coe_one, lt_irrefl, ↓reduceIte]
      exact hρid _ (F (s, ∞)).2
  · rintro t ⟨s, p⟩ hq
    apply Subtype.ext
    show ρ (Φ (t, s, p)) = F (s, p)
    have hconst : ∀ p', f (s, p') = f (s, ∞) := fun p' => congrArg Subtype.val (hq p')
    rw [show F (s, p) = F (s, ∞) from hq p]
    refine (congrArg ρ ?_).trans (hρid _ (F (s, ∞)).2)
    cases p using OnePoint.rec with
    | infty => rfl
    | coe z =>
      simp only [Φ, OnePoint.elim_some, hconst, squareMean_const, ite_self]
      rfl

/-- **A class that is not trivial has positive width.** There is `ε > 0` such that a map into
`K` of a compact Hausdorff quotient of `I × OnePoint ℂ` by collapsing slices, all whose slices
are `C¹` on the plane with energy at most `ε²` on every square, is nullhomotopic. -/
theorem exists_pos_nullhomotopic_of_small_energy {K U : Set V} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {ρ : V → V} (hρ : ContinuousOn ρ U) (hρK : MapsTo ρ U K)
    (hρid : ∀ v ∈ K, ρ v = v) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (Y : Type u) [TopologicalSpace Y] [T2Space Y] (q : C(I × OnePoint ℂ, Y))
      (f : C(Y, K)), Function.Surjective q →
      (∀ a b, q a = q b → a = b ∨ a.1 = b.1 ∧ ∀ p, q (a.1, p) = q a) →
      (∀ s, ContDiff ℝ 1 fun z : ℂ => (f (q (s, (z : OnePoint ℂ))) : V)) →
      (∀ (s : I) (c : ℂ) (r : ℝ), 0 < r →
        ∫ x in (c.re - r)..(c.re + r), ∫ y in (c.im - r)..(c.im + r),
          ‖fderiv ℝ (fun z : ℂ => (f (q (s, (z : OnePoint ℂ))) : V))
            ((x : ℂ) + (y : ℂ) * Complex.I)‖ ^ 2 ≤ ε ^ 2) →
      f.Nullhomotopic := by
  obtain ⟨ε, hε, h⟩ := exists_pos_homotopicRel_of_small_energy.{0} hK hU hKU hρ hρK hρid
  refine ⟨ε, hε, fun Y _ _ q f hq hfib hf hE => ?_⟩
  obtain ⟨H⟩ := h I (f.comp q) hf hE
  set P : C(I × (I × OnePoint ℂ), I × Y) := ⟨Prod.map id q, continuous_id.prodMap q.continuous⟩
  have hP : IsQuotientMap P :=
    P.continuous.isClosedMap.isQuotientMap P.continuous (Function.surjective_id.prodMap hq)
  have hqq : IsQuotientMap q := q.continuous.isClosedMap.isQuotientMap q.continuous hq
  have hfac : Function.FactorsThrough H.toContinuousMap P := by
    rintro ⟨t, a⟩ ⟨t', b⟩ hab
    simp only [P, ContinuousMap.coe_mk, Prod.map, id_eq, Prod.mk.injEq] at hab
    obtain ⟨rfl, hab⟩ := hab
    rcases hfib a b hab with rfl | ⟨h1, h2⟩
    · rfl
    · have hmem : ∀ p, (a.1, p) ∈ {x : I × OnePoint ℂ | ∀ p', (f.comp q) (x.1, p') =
          (f.comp q) (x.1, ∞)} := fun p p' => by
        show f (q (a.1, p')) = f (q (a.1, ∞))
        rw [h2 p', h2 ∞]
      show H (t, a) = H (t, b)
      rw [H.eq_fst t (hmem a.2), H.eq_fst t (x := b) (by
        have := hmem b.2
        rwa [h1] at this)]
      exact congrArg f hab
  set H' : C(I × Y, K) := hP.lift H.toContinuousMap hfac
  have hH' : ∀ t a, H' (t, q a) = H (t, a) := fun t a => congrArg (fun φ : C(_, _) => φ (t, a))
    (hP.lift_comp H.toContinuousMap hfac)
  set π : C(I × OnePoint ℂ, I) := ⟨Prod.fst, continuous_fst⟩
  have hπ : Function.FactorsThrough π q := fun a b hab => by
    rcases hfib a b hab with rfl | ⟨h1, -⟩
    · rfl
    · exact h1
  set τ : C(Y, I) := hqq.lift π hπ
  have hτ : ∀ a, τ (q a) = a.1 := fun a =>
    congrArg (fun φ : C(I × OnePoint ℂ, I) => φ a) (hqq.lift_comp π hπ)
  set γ : C(I, K) := ⟨fun s => f (q (s, ∞)),
    (f.continuous.comp q.continuous).comp (continuous_id.prodMk continuous_const)⟩
  have h1 : f.Homotopic (γ.comp τ) := ⟨{
    toContinuousMap := H'
    map_zero_left := fun y => by
      obtain ⟨a, rfl⟩ := hq y
      exact (hH' 0 a).trans (H.apply_zero a)
    map_one_left := fun y => by
      obtain ⟨a, rfl⟩ := hq y
      refine (hH' 1 a).trans ((H.apply_one a).trans ?_)
      show f (q (a.1, ∞)) = f (q (τ (q a), ∞))
      rw [hτ] }⟩
  refine ⟨γ 0, h1.trans ⟨{
    toContinuousMap := ⟨fun x => γ (σ x.1 * τ x.2), by fun_prop⟩
    map_zero_left := fun y => by simp
    map_one_left := fun y => by simp }⟩⟩

end Riemannian.Width
