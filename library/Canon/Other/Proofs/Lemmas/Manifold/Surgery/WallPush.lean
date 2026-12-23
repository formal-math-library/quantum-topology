import Canon.Other.Proofs.Lemmas.Knot.Isotopy.OpenFamily
import Canon.Other.Proofs.Manifold.Surgery.FullTwist
import Canon.Other.Proofs.Manifold.Surgery.KirbyMove
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Pushing a set off the wall of a cylinder

The wall of the cylinder shrinks vertically onto the unit circle. So a compact set off the circle
is pushed off the wall by an isotopy that moves only a compact set away from the circle and from
any given compact set off the wall.

## Main results

* `Canon.exists_ambientIsotopy_off_twistWall`
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- An increasing function that stretches the heights from `δ` on beyond `1` and is the identity
from `1 + η` on. -/
private lemma exists_stretch {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ z, 0 < deriv g z) ∧ g 0 = 0 ∧
      (∀ z, 1 + η ≤ |z| → g z = z) ∧ ∀ z, δ ≤ |z| → 1 < |g z| := by
  set A := 1 + η / 2 with hA
  have hA1 : 1 < A := by linarith
  have hA0 : 0 < A := by linarith
  have hlim : Tendsto (fun x : ℝ => A * (2 / π) * arctan x) atTop (𝓝 A) := by
    have := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).const_mul (A * (2 / π)))
    rwa [show A * (2 / π) * (π / 2) = A by field_simp] at this
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlim.eventually_const_lt hA1)
  set k := max N 1 / δ with hk
  have hk0 : 0 < k := div_pos (lt_of_lt_of_le one_pos (le_max_right _ _)) hδ
  set a := fun z : ℝ => A * (2 / π) * arctan (k * z) with ha
  set d := (1 + η) ^ 2 - A ^ 2 with hd
  have hd0 : 0 < d := by simp only [hd, hA]; nlinarith
  set S := fun z : ℝ => smoothTransition ((z ^ 2 - A ^ 2) / d) with hS
  have hSc : ContDiff ℝ ∞ S :=
    smoothTransition.contDiff.comp (((contDiff_id.pow 2).sub contDiff_const).div_const _)
  have hac : ContDiff ℝ ∞ a :=
    contDiff_const.mul (contDiff_arctan.comp (contDiff_const.mul contDiff_id))
  have haA : ∀ z, |a z| ≤ A := fun z => by
    have h1 := abs_le.2 ⟨(neg_pi_div_two_lt_arctan (k * z)).le, (arctan_lt_pi_div_two _).le⟩
    simp only [ha, abs_mul, abs_of_pos hA0, abs_of_pos (div_pos two_pos pi_pos)]
    calc A * (2 / π) * |arctan (k * z)| ≤ A * (2 / π) * (π / 2) := by gcongr
      _ = A := by field_simp
  have hpos : ∀ z, 0 < z → 0 < a z := fun z hz =>
    mul_pos (by positivity) (arctan_zero ▸ arctan_strictMono (mul_pos hk0 hz))
  have hneg : ∀ z, a (-z) = -a z := fun z => by simp [ha, mul_neg, arctan_neg]
  refine ⟨fun z => (1 - S z) * a z + S z * z, ((contDiff_const.sub hSc).mul hac).add
    (hSc.mul contDiff_id), fun z => ?_, by simp [ha], fun z hz => ?_, fun z hz => ?_⟩
  · have h1 := (hSc.differentiable (by simp) z).hasDerivAt
    have h2 : HasDerivAt a (A * (2 / π) * (1 / (1 + (k * z) ^ 2) * k)) z :=
      (((hasDerivAt_id z).const_mul k).arctan.congr_deriv (by simp)).const_mul _
    refine lt_of_lt_of_eq ?_ (((h1.const_sub 1).mul h2).add (h1.mul (hasDerivAt_id z))).deriv.symm
    have h3 : 0 ≤ deriv S z * (z - a z) := by
      have hin : HasDerivAt (fun y : ℝ => (y ^ 2 - A ^ 2) / d) (2 * z / d) z := by
        simpa using (((hasDerivAt_id z).pow 2).sub_const (A ^ 2)).div_const d
      have hst : DifferentiableAt ℝ smoothTransition ((z ^ 2 - A ^ 2) / d) :=
        (smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
      rw [show S = smoothTransition ∘ fun y => (y ^ 2 - A ^ 2) / d from rfl,
        (hst.hasDerivAt.comp z hin).deriv]
      rcases le_or_gt |z| A with hzA | hzA
      · have hle : (z ^ 2 - A ^ 2) / d ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by nlinarith [abs_nonneg z, sq_abs z]) hd0.le
        have h0 : deriv smoothTransition ((z ^ 2 - A ^ 2) / d) = 0 :=
          IsLocalMin.deriv_eq_zero (Eventually.of_forall fun y => by
            rw [smoothTransition.zero_of_nonpos hle]
            exact smoothTransition.nonneg y)
        simp [h0]
      · have h4 : 0 ≤ z * (z - a z) := by
          have h5 : z * a z ≤ |z| * |z| :=
            (le_abs_self _).trans ((abs_mul _ _).trans_le
              (mul_le_mul_of_nonneg_left ((haA z).trans hzA.le) (abs_nonneg z)))
          nlinarith [abs_mul_abs_self z]
        have h6 : 0 ≤ deriv smoothTransition ((z ^ 2 - A ^ 2) / d) :=
          smoothTransition.monotone.deriv_nonneg
        calc (0 : ℝ) ≤ deriv smoothTransition ((z ^ 2 - A ^ 2) / d) * (2 / d) * (z * (z - a z)) :=
              mul_nonneg (mul_nonneg h6 (by positivity)) h4
          _ = _ := by ring
    have hb : 0 < A * (2 / π) * (1 / (1 + (k * z) ^ 2) * k) := by positivity
    simp only [id, mul_one]
    rcases (smoothTransition.le_one ((z ^ 2 - A ^ 2) / d)).lt_or_eq with hlt | heq
    · nlinarith [mul_pos (sub_pos.2 hlt) hb, smoothTransition.nonneg ((z ^ 2 - A ^ 2) / d)]
    · simp only [hS] at h3 ⊢
      nlinarith
  · have h1 : S z = 1 := smoothTransition.one_of_one_le (by
      rw [le_div_iff₀ hd0, one_mul, hd]; nlinarith [sq_abs z, abs_nonneg z])
    simp [h1]
  · have key : ∀ y, δ ≤ y → 1 < (1 - S y) * a y + S y * y := fun y hy => by
      have h1 : 1 < a y := hN _ ((le_max_left N 1).trans (by
        rw [hk, div_mul_eq_mul_div, le_div_iff₀ hδ]
        exact mul_le_mul_of_nonneg_left hy (zero_le_one.trans (le_max_right _ _))))
      have hS0 := smoothTransition.nonneg ((y ^ 2 - A ^ 2) / d)
      have hS1 := smoothTransition.le_one ((y ^ 2 - A ^ 2) / d)
      rcases le_or_gt y A with hyA | hyA
      · have : S y = 0 := smoothTransition.zero_of_nonpos
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith) hd0.le)
        simp [this, h1]
      · simp only [hS]
        rcases hS0.lt_or_eq with hp | he
        · nlinarith [mul_nonneg (sub_nonneg.2 hS1) (sub_pos.2 h1).le,
            mul_pos hp (sub_pos.2 (hA1.trans hyA))]
        · simp [← he, h1]
    rcases le_or_gt 0 z with h0 | h0
    · rw [abs_of_nonneg h0] at hz
      exact (key z hz).trans_le (le_abs_self _)
    · rw [abs_of_neg h0] at hz
      have := key (-z) hz
      rw [hneg, show S (-z) = S z by simp [hS]] at this
      exact lt_of_lt_of_le (by linarith) (neg_le_abs _)

/-- A compact set off the circle and off a second compact set, which misses the wall, is pushed
off the wall by an isotopy moving only points of a compact set off both. -/
theorem exists_ambientIsotopy_off_twistWall {K F : Set (EuclideanSpace ℝ (Fin 3))}
    (hK : IsCompact K) (hF : IsCompact F) (hFW : Disjoint F twistWall)
    (hKd : Disjoint K (horizontalUnitCircle ∪ F)) :
    ∃ (φ : AmbientIsotopy) (C : Set (EuclideanSpace ℝ (Fin 3))), IsCompact C ∧
      Disjoint C (horizontalUnitCircle ∪ F) ∧ (∀ s, ∀ x ∉ C, φ.toFun s x = x) ∧
      Disjoint (φ.toFun 1 '' K) twistWall := by
  have hr : Continuous fun p : E => p 0 ^ 2 + p 1 ^ 2 := by fun_prop
  obtain ⟨η, hη, hFη⟩ : ∃ η > 0, ∀ p ∈ F,
      2 * η ≤ |p 0 ^ 2 + p 1 ^ 2 - 1| + max (|p 2| - 1) 0 := by
    obtain ⟨m, hm, hle⟩ := hF.exists_forall_le'
      (f := fun p : E => |p 0 ^ 2 + p 1 ^ 2 - 1| + max (|p 2| - 1) 0) (by fun_prop) (a := 0)
      fun p hp => lt_of_le_of_ne (by positivity) fun h0 => by
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (le_max_right _ _)).1 h0.symm
        exact disjoint_left.1 hFW hp ⟨by linarith [abs_eq_zero.1 h1],
          by linarith [le_max_left (|p 2| - 1) 0]⟩
    exact ⟨m / 2, half_pos hm, fun p hp => le_trans (by linarith) (hle p hp)⟩
  obtain ⟨δ, hδ, hKδ⟩ : ∃ δ > 0, ∀ p ∈ K, δ ≤ |p 0 ^ 2 + p 1 ^ 2 - 1| + |p 2| := by
    obtain ⟨m, hm, hle⟩ := hK.exists_forall_le'
      (f := fun p : E => |p 0 ^ 2 + p 1 ^ 2 - 1| + |p 2|) (by fun_prop) (a := 0)
      fun p hp => lt_of_le_of_ne (by positivity) fun h0 => by
        obtain ⟨h1, h2⟩ := (add_eq_zero_iff_of_nonneg (abs_nonneg _) (abs_nonneg _)).1 h0.symm
        exact disjoint_left.1 hKd hp (.inl ⟨by linarith [abs_eq_zero.1 h1], abs_eq_zero.1 h2⟩)
    exact ⟨m, hm, hle⟩
  obtain ⟨g, hg, hgd, hg0, hgout, hgin⟩ := exists_stretch hδ hη
  -- the share of the stretch at a time and a point
  set c := fun (u : ℝ) (p : E) => smoothTransition u *
    smoothTransition (1 - ((p 0 ^ 2 + p 1 ^ 2 - 1) / η) ^ 2) with hc
  set h := fun (u : ℝ) (p : E) (z : ℝ) => z + c u p * (g z - z) with hh
  set θ := fun (u : ℝ) (p : E) => (!₂[p 0, p 1, h u p (p 2)] : E) with hθ
  have hc0 : ∀ u p, 0 ≤ c u p := fun u p =>
    mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _)
  have hc1 : ∀ u p, c u p ≤ 1 := fun u p =>
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)
  have hcout : ∀ u p, η ≤ |p 0 ^ 2 + p 1 ^ 2 - 1| → c u p = 0 := fun u p hp => by
    refine mul_eq_zero_of_right _ (smoothTransition.zero_of_nonpos ?_)
    rw [sub_nonpos, div_pow, one_le_div (by positivity), ← sq_abs (p 0 ^ 2 + p 1 ^ 2 - 1)]
    exact pow_le_pow_left₀ hη.le hp 2
  have hmono : ∀ u p, StrictMono (h u p) := fun u p => by
    refine strictMono_of_deriv_pos fun z => ?_
    have hd := (hasDerivAt_id z).add
      (((hg.differentiable (by simp) z).hasDerivAt.sub (hasDerivAt_id z)).const_mul (c u p))
    rw [show deriv (h u p) z = _ from hd.deriv]
    rcases (hc1 u p).lt_or_eq with hlt | heq
    · nlinarith [mul_nonneg (hc0 u p) (hgd z).le]
    · rw [heq]; linarith [hgd z]
  have hzero : ∀ u p, h u p 0 = 0 := fun u p => by simp [hh, hg0]
  have hfix : ∀ u p z, 1 + η ≤ |z| → h u p z = z := fun u p z hz => by simp [hh, hgout z hz]
  have hθ01 : ∀ u p, θ u p 0 = p 0 ∧ θ u p 1 = p 1 ∧ θ u p 2 = h u p (p 2) := fun u p => by
    simp [hθ]
  have hext : ∀ {x y : E}, x 0 = y 0 → x 1 = y 1 → x 2 = y 2 → x = y := fun h0 h1 h2 => by
    ext i; fin_cases i <;> assumption
  have hθfix : ∀ u p, h u p (p 2) = p 2 → θ u p = p := fun u p e =>
    hext (hθ01 u p).1 (hθ01 u p).2.1 ((hθ01 u p).2.2.trans e)
  have hcc : ContDiff ℝ ∞ (Function.uncurry θ) := by
    have hp : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : ℝ × E => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hcd : ContDiff ℝ ∞ fun q : ℝ × E => c q.1 q.2 :=
      (smoothTransition.contDiff.comp contDiff_fst).mul (smoothTransition.contDiff.comp
        (contDiff_const.sub (((((hp 0).pow 2).add ((hp 1).pow 2)).sub
          contDiff_const).div_const η |>.pow 2)))
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i <;> simp only [Function.uncurry, hθ]
    · simpa using hp 0
    · simpa using hp 1
    · simpa [hh] using (hp 2).add (hcd.mul ((hg.comp (hp 2)).sub (hp 2)))
  -- the open set that the stretch keeps
  set Z := horizontalUnitCircle ∪ F with hZ
  have hcirc : IsClosed horizontalUnitCircle :=
    (isClosed_eq hr continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have hmaps : ∀ u, MapsTo (θ u) Zᶜ Zᶜ := fun u p hp => by
    rintro (⟨h1, h2⟩ | hF')
    · rw [(hθ01 u p).1, (hθ01 u p).2.1] at h1
      rw [(hθ01 u p).2.2, ← hzero u p] at h2
      exact hp (.inl ⟨h1, (hmono u p).injective h2⟩)
    · by_cases he : h u p (p 2) = p 2
      · rw [hθfix u p he] at hF'
        exact hp (.inr hF')
      have h1 : |p 0 ^ 2 + p 1 ^ 2 - 1| < η := lt_of_not_ge fun h1 =>
        he (by simp [hh, hcout u p h1])
      have h2 : |p 2| < 1 + η := lt_of_not_ge fun h2 => he (hfix u p _ h2)
      have h3 : |θ u p 2| < 1 + η := by
        rw [(hθ01 u p).2.2, abs_lt, ← hfix u p (1 + η) (le_abs_self _)]
        refine ⟨?_, hmono u p (abs_lt.1 h2).2⟩
        have := hmono u p (abs_lt.1 h2).1
        rwa [hfix u p (-(1 + η)) (by rw [abs_neg]; exact le_abs_self _),
          ← hfix u p (1 + η) (le_abs_self _)] at this
      have h4 := hFη _ hF'
      rw [(hθ01 u p).1, (hθ01 u p).2.1] at h4
      linarith [max_le (show |θ u p 2| - 1 ≤ η by linarith) hη.le]
  have hinj : ∀ u, Function.Injective (θ u) := fun u p q e => by
    have e0 : p 0 = q 0 := by rw [← (hθ01 u p).1, e, (hθ01 u q).1]
    have e1 : p 1 = q 1 := by rw [← (hθ01 u p).2.1, e, (hθ01 u q).2.1]
    have e2 : h u p (p 2) = h u q (q 2) := by rw [← (hθ01 u p).2.2, e, (hθ01 u q).2.2]
    have hcq : h u q = h u p := by funext z; simp [hh, hc, e0, e1]
    rw [hcq] at e2
    exact hext e0 e1 ((hmono u p).injective e2)
  have hdiff : ∀ u, ∀ p, Function.Injective (fderiv ℝ (θ u) p) := fun u p => by
    have hd : DifferentiableAt ℝ (θ u) p :=
      (hcc.comp (contDiff_prodMk_right u)).differentiable (by simp) p
    have hproj : ∀ i : Fin 3, HasFDerivAt (fun q => θ u q i)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ (θ u) p)) p := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p hd.hasFDerivAt
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hcomp : ∀ i : Fin 3, (θ u · i) = (fun q : E => q i) → v i = 0 := fun i e => by
      have h1 := (e ▸ hproj i).unique (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
      simpa [hv] using (DFunLike.congr_fun h1 v).symm
    have hv0 := hcomp 0 (funext fun q => (hθ01 u q).1)
    have hv1 := hcomp 1 (funext fun q => (hθ01 u q).2.1)
    have hl : HasDerivAt (fun s : ℝ => p + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add p
    have h2 := (hproj 2).comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have hline : ((fun q => θ u q 2) ∘ fun s : ℝ => p + s • v) =
        h u p ∘ fun s : ℝ => p 2 + s * v 2 := by
      funext s
      simp [hθ, hh, hc, hv0, hv1]
    have hz : HasDerivAt (fun s : ℝ => p 2 + s * v 2) (v 2) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (v 2)).const_add (p 2)
    have hhd := (hasDerivAt_id (p 2)).add
      (((hg.differentiable (by simp) (p 2)).hasDerivAt.sub (hasDerivAt_id _)).const_mul (c u p))
    rw [hline] at h2
    have hzero' := h2.unique (hhd.comp_of_eq (0 : ℝ) hz (by simp))
    simp [hv] at hzero'
    have hne : 1 + c u p * (deriv g (p 2) - 1) ≠ 0 := by
      refine ne_of_gt ?_
      rcases (hc1 u p).lt_or_eq with hlt | heq
      · nlinarith [mul_nonneg (hc0 u p) (hgd (p 2)).le]
      · rw [heq]; linarith [hgd (p 2)]
    exact hext hv0 hv1 (hzero'.resolve_left hne)
  have h0 : EqOn (θ 0) id Zᶜ := fun p _ =>
    hθfix 0 p (by simp [hh, hc, smoothTransition.zero])
  obtain ⟨φ, C, hC, hCZ, hout, hK1⟩ := exists_ambientIsotopy_of_openFamily
    (hcirc.union hF.isClosed).isOpen_compl hcc.contDiffOn hmaps (fun u => (hinj u).injOn)
    (fun u p _ => hdiff u p) h0 hK hKd.subset_compl_right
  refine ⟨φ, C, hC, subset_compl_iff_disjoint_right.1 hCZ, hout, disjoint_left.2 ?_⟩
  rintro _ ⟨p, hp, rfl⟩ ⟨h1, h2⟩
  rw [hK1 p hp, (hθ01 1 p).1, (hθ01 1 p).2.1] at h1
  rw [hK1 p hp, (hθ01 1 p).2.2] at h2
  have hz : δ ≤ |p 2| := by simpa [h1] using hKδ p hp
  have hc' : c 1 p = 1 := by
    simp [hc, h1, smoothTransition.one]
  simp [hh, hc'] at h2
  linarith [hgin _ hz]

end Canon

end
