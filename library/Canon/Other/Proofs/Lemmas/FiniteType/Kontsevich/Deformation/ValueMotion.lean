import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.HeightChange
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.IntegralUnique
import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Moving the critical values

Along a family of Morse curves with constant critical parameters whose critical values move
affinely, the values meet only at finitely many times. Between two of them an increasing change of
the height makes the values constant; at those times one uses continuity. So the integral is
constant if it is constant along families with constant critical values and continuous along
families with constant critical parameters.
-/

noncomputable section

open scoped ContDiff Topology
open Set Filter Function MeasureTheory

namespace Canon.Kontsevich

open FiniteType

variable {n : ℕ} {γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3)}

/-- An increasing change of the height takes the same critical parameters. -/
lemma deriv_height_mapHeight_eq_zero_iff {f : ℝ → ℝ} (hγ : ∀ i, ContDiff ℝ ∞ (γ i))
    (hf : ContDiff ℝ ∞ f) (hf' : ∀ x, 0 < deriv f x) (i : Fin n) (s : ℝ) :
    deriv (height ∘ mapHeight f γ i) s = 0 ↔ deriv (height ∘ γ i) s = 0 := by
  have h : heightSpeed (mapHeight f γ) (i, s) = deriv f (heightAt γ (i, s)) *
      heightSpeed γ (i, s) := heightSpeed_mapHeight hγ hf _
  simp only [heightSpeed] at h
  rw [h, mul_eq_zero]
  simp [(hf' _).ne']

/-- An increasing change of the height takes Morse curves to Morse curves. -/
lemma IsMorseCurves.mapHeight (h : IsMorseCurves γ) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ x, 0 < deriv f x) : IsMorseCurves (mapHeight f γ) := by
  have hh : ∀ i, ContDiff ℝ ∞ (height ∘ γ i) := fun i => contDiff_euclidean.1 (h.smooth i) 2
  have hsm : ∀ i, ContDiff ℝ ∞ (Kontsevich.mapHeight f γ i) := fun i =>
    contDiff_euclidean.2 fun l => by
      fin_cases l <;>
        simp [Kontsevich.mapHeight, withHeight, contDiff_euclidean.1 (h.smooth i) 0,
          contDiff_euclidean.1 (h.smooth i) 1]
      exact hf.comp (hh i)
  refine ⟨⟨hsm, fun i s => ?_, fun i t h0 => ?_, fun i j s t he => ?_⟩, fun i s hs => ?_⟩
  · simp [Kontsevich.mapHeight, withHeight, h.periodic i s]
  · refine h.deriv_ne_zero i t ?_
    have hd : ∀ l : Fin 3, deriv (fun u => Kontsevich.mapHeight f γ i u l) t = 0 := fun l => by
      have e := ((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t
        ((hsm i).differentiable (by simp) t).hasDerivAt).deriv
      rw [h0, map_zero] at e
      exact e
    have h2 : deriv (height ∘ γ i) t = 0 :=
      (deriv_height_mapHeight_eq_zero_iff h.smooth hf hf' i t).1 (hd 2)
    refine PiLp.ext fun l => ?_
    refine (((EuclideanSpace.proj (𝕜 := ℝ) l).hasFDerivAt.comp_hasDerivAt t
        ((h.smooth i).differentiable (by simp) t).hasDerivAt).deriv).symm.trans ?_
    rw [PiLp.zero_apply]
    fin_cases l
    · exact hd 0
    · exact hd 1
    · exact h2
  · refine h.eq_imp i j s t (PiLp.ext fun l => ?_)
    have e := congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p l) he
    fin_cases l <;> simp [Kontsevich.mapHeight, withHeight] at e
    · exact e
    · exact e
    · exact (strictMono_of_deriv_pos hf').injective e
  · have hs' := (deriv_height_mapHeight_eq_zero_iff h.smooth hf hf' i s).1 hs
    have e : deriv (height ∘ Kontsevich.mapHeight f γ i) =
        fun u => deriv f (height (γ i u)) * deriv (height ∘ γ i) u :=
      funext fun u => heightSpeed_mapHeight h.smooth hf (i, u)
    have hf2 : Differentiable ℝ (fun u => deriv f (height (γ i u))) :=
      ((contDiff_infty_iff_deriv.1 hf).2.comp (hh i)).differentiable (by simp)
    have hh2 : Differentiable ℝ (deriv (height ∘ γ i)) :=
      (contDiff_infty_iff_deriv.1 (hh i)).2.differentiable (by simp)
    rw [e, deriv_fun_mul (hf2 s) (hh2 s), hs', mul_zero, zero_add]
    exact mul_ne_zero (hf' _).ne' (h.morse i s hs')

/-- Around each of finitely many numbers there is a bump that is one nearby and zero near the
others. -/
lemma exists_valueBumps (W : Finset ℝ) :
    ∃ (r : ℝ) (κ : W → ℝ → ℝ) (C : ℝ), 0 < r ∧ 0 ≤ C ∧ (∀ w, ContDiff ℝ ∞ (κ w)) ∧
      (∀ (w : W) (z : ℝ), |z - (w : ℝ)| < r → κ w z = 1) ∧
      (∀ w w' : W, w ≠ w' → ∀ z : ℝ, |z - (w' : ℝ)| < r → κ w z = 0) ∧ ∀ w z, |deriv (κ w) z| ≤ C :=
          by
  classical
  set D := insert (1 : ℝ) (W.offDiag.image fun p => |p.1 - p.2|) with hD
  have hDpos : ∀ d ∈ D, (0 : ℝ) < d := fun d hd => by
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact one_pos
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.1 hd
    exact abs_pos.2 (sub_ne_zero.2 (Finset.mem_offDiag.1 hab).2.2)
  set r := D.min' ⟨1, Finset.mem_insert_self _ _⟩ / 3
  have hr : 0 < r := div_pos (hDpos _ (Finset.min'_mem _ _)) (by norm_num)
  have hsep : ∀ w w' : W, w ≠ w' → 3 * r ≤ |(w : ℝ) - w'| := fun w w' hne => by
    have := D.min'_le |(w : ℝ) - w'| (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨((w : ℝ), (w' : ℝ)), Finset.mem_offDiag.2 ⟨w.2, w'.2, fun e => hne (Subtype.ext e)⟩, rfl⟩))
    simp only [r]; linarith
  let χ : ∀ w : W, ContDiffBump (w : ℝ) := fun w => ⟨r, 2 * r, hr, by linarith⟩
  have hχ : ∀ w, ContDiff ℝ ∞ (χ w) := fun w => (χ w).contDiff
  have hb : ∀ w, ∃ C, ∀ z, |deriv (χ w) z| ≤ C := fun w => by
    obtain ⟨C, hC⟩ := ((hχ w).continuous_deriv (by simp)).bounded_above_of_compact_support
      (χ w).hasCompactSupport.deriv
    exact ⟨C, fun z => by simpa using hC z⟩
  choose C hC using hb
  refine ⟨r, fun w => χ w, ∑ w, |C w|, hr, Finset.sum_nonneg fun _ _ => abs_nonneg _, hχ,
    fun w z hz => (χ w).one_of_mem_closedBall ?_, fun w w' hne z hz => (χ w).zero_of_le_dist ?_,
    fun w z => ((hC w z).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun w => |C w|) (fun _ _ => abs_nonneg _) (Finset.mem_univ w))⟩
  · exact Metric.mem_closedBall.2 (by rw [Real.dist_eq]; exact hz.le)
  · show 2 * r ≤ _
    rw [Real.dist_eq]
    have := hsep w w' hne
    linarith [abs_sub_le (w : ℝ) z w', abs_sub_comm (w : ℝ) z]

/-- The critical parameters in one period of Morse curves, as a set of pairs, are finite. -/
lemma IsMorseCurves.finite_criticalPairs (h : IsMorseCurves γ) :
    {p : Fin n × ℝ | p.2 ∈ Ico (0 : ℝ) 1 ∧ deriv (height ∘ γ p.1) p.2 = 0}.Finite :=
  ((finite_univ (α := Fin n)).prod
    (finite_iUnion fun i : Fin n => h.isMorse_toLink.finite_criticalPoints i)).subset
      fun p hp => ⟨mem_univ _, mem_iUnion.2 ⟨p.1, hp⟩⟩

/-- The integral is constant along a family with constant critical parameters and affinely moving
critical values, given existence, constancy along families with constant critical values, and
continuity along families with constant critical parameters. -/
theorem hasIntegral_of_values_affine
    (hex : ∀ γ : Fin n → ℝ → EuclideanSpace ℝ (Fin 3), IsMorseCurves γ → ∃ Z, HasIntegral γ Z)
    (hI : ∀ H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ (uncurry (H i))) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ H i u) s = 0 ↔ deriv (height ∘ H i 0) s = 0) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ H i 0) s = 0 → height (H i u s) = height (H i 0 s)) →
      ∀ Z, HasIntegral (fun i => H i 0) Z → HasIntegral (fun i => H i 1) Z)
    (hcont : ∀ H : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ (uncurry (H i))) →
      (∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => H i u) →
      (∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ H i u) s = 0 ↔ deriv (height ∘ H i 0) s = 0) →
      ∀ Z : ℝ → ∀ m, ChordSpace ℂ (Skeleton.circles n) m,
        (∀ u ∈ Icc (0 : ℝ) 1, HasIntegral (fun i => H i u) (Z u)) →
        ∀ (m : ℕ) (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ),
          ContinuousOn (fun u => φ (Z u m)) (Icc 0 1))
    (B : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (hs : ∀ i, ContDiff ℝ ∞ (uncurry (B i)))
    (hM : ∀ u ∈ Icc (0 : ℝ) 1, IsMorseCurves fun i => B i u)
    (hq : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      deriv (height ∘ B i u) s = 0 ↔ deriv (height ∘ B i 0) s = 0)
    (hv : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, deriv (height ∘ B i 0) s = 0 →
      height (B i u s) = (1 - u) * height (B i 0 s) + u * height (B i 1 s))
    {Z₀ : ∀ m, ChordSpace ℂ (Skeleton.circles n) m} (hZ₀ : HasIntegral (fun i => B i 0) Z₀) :
    HasIntegral (fun i => B i 1) Z₀ := by
  classical
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  set P := (hM 0 h01).finite_criticalPairs.toFinset with hP
  have hPmem : ∀ p, p ∈ P ↔ p.2 ∈ Ico (0 : ℝ) 1 ∧ deriv (height ∘ B p.1 0) p.2 = 0 :=
    fun p => Set.Finite.mem_toFinset _
  let v : Fin n × ℝ → ℝ → ℝ := fun p b =>
    (1 - b) * height (B p.1 0 p.2) + b * height (B p.1 1 p.2)
  have hsm : ∀ u, ∀ i, ContDiff ℝ ∞ (B i u) := fun u i =>
    (hs i).comp (contDiff_const.prodMk contDiff_id)
  choose! Z hZ using fun u (hu : u ∈ Icc (0 : ℝ) 1) => hex _ (hM u hu)
  have hbad : {b : ℝ | ∃ p ∈ P, ∃ q ∈ P, v p b = v q b ∧ ∃ b', v p b' ≠ v q b'}.Finite := by
    refine (P.finite_toSet.biUnion fun p _ => P.finite_toSet.biUnion fun q _ => ?_).subset
      fun b ⟨p, hp, q, hq, e, hne⟩ => mem_biUnion hp (mem_biUnion hq (And.intro e hne))
    refine Set.Subsingleton.finite (s := {b | v p b = v q b ∧ ∃ b', v p b' ≠ v q b'}) ?_
    rintro b ⟨e, -⟩ b' ⟨e', b'', hne⟩
    by_contra hb
    refine hne ?_
    simp only [v] at e e' ⊢
    have hd : (height (B p.1 1 p.2) - height (B p.1 0 p.2)) -
        (height (B q.1 1 q.2) - height (B q.1 0 q.2)) = 0 := by
      have : (b - b') * ((height (B p.1 1 p.2) - height (B p.1 0 p.2)) -
          (height (B q.1 1 q.2) - height (B q.1 0 q.2))) = 0 := by linear_combination e - e'
      exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hb)
    linear_combination e + (b'' - b) * hd
  have key : ∀ (m : ℕ) (φ : ChordSpace ℂ (Skeleton.circles n) m →ₗ[ℂ] ℂ), ∀ b₀ ∈ Ioo (0 : ℝ) 1,
      (¬ ∃ p ∈ P, ∃ q ∈ P, v p b₀ = v q b₀ ∧ ∃ b', v p b' ≠ v q b') →
      ∀ᶠ b in 𝓝 b₀, φ (Z b m) = φ (Z b₀ m) := by
    intro m φ b₀ hb₀ hgood
    obtain ⟨r, κ, C, hr, hC, hκ, hκ1, hκ0, hκd⟩ := exists_valueBumps (P.image fun p => v p b₀)
    -- a representative of each value
    choose g hg hgv using fun w : {x // x ∈ P.image fun p => v p b₀} => Finset.mem_image.1 w.2
    have hsame : ∀ p (hp : p ∈ P) (b : ℝ),
        v (g ⟨v p b₀, Finset.mem_image_of_mem (fun p => v p b₀) hp⟩) b = v p b := fun p hp b => by
      by_contra hne
      exact hgood ⟨_, hg _, p, hp, hgv _, b, hne⟩
    let f : ℝ → ℝ → ℝ := fun b z =>
      z + ∑ w : {x // x ∈ P.image fun p => v p b₀}, κ w z * ((w : ℝ) - v (g w) b)
    have hfs : ContDiff ℝ ∞ (uncurry f) := by
      refine contDiff_snd.add (ContDiff.sum fun w _ => ((hκ w).comp contDiff_snd).mul
        (contDiff_const.sub ?_))
      exact ((contDiff_const.sub contDiff_fst).mul contDiff_const).add
        (contDiff_fst.mul contDiff_const)
    have hf0 : f b₀ = id := funext fun z => by simp [f, hgv]
    have hfd : ∀ b z, HasDerivAt (f b)
        (1 + ∑ w : {x // x ∈ P.image fun p => v p b₀}, deriv (κ w) z * ((w : ℝ) - v (g w) b)) z :=
      fun b z => (hasDerivAt_id' z).fun_add (HasDerivAt.fun_sum fun w _ =>
        (((hκ w).differentiable (by simp) z).hasDerivAt).mul_const _)
    have hvc : ∀ p, Continuous (v p) := fun p =>
      ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have hnear : ∀ᶠ b in 𝓝 b₀, b ∈ Icc (0 : ℝ) 1 ∧ (∀ p ∈ P, |v p b - v p b₀| < r) ∧
        ∑ w : {x // x ∈ P.image fun p => v p b₀}, C * |(w : ℝ) - v (g w) b| < 1 / 2 := by
      refine Eventually.and (Icc_mem_nhds hb₀.1 hb₀.2) (Eventually.and ?_ ?_)
      · exact (Filter.eventually_all_finset P).2 fun p _ =>
          (((hvc p).sub continuous_const).abs.continuousAt).eventually_lt_const
              (by simpa [v] using hr)
      · exact (continuous_finsetSum _ fun w _ => continuous_const.mul
          ((continuous_const.sub (hvc (g w))).abs)).continuousAt.eventually_lt_const
            (by simp [hgv])
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hnear
    refine mem_of_superset (Metric.ball_mem_nhds b₀ hρ) fun b hb => ?_
    have hbd : ∀ u ∈ Icc (0 : ℝ) 1, b₀ + u * (b - b₀) ∈ Metric.ball b₀ ρ := fun u hu => by
      have h1 : |u * (b - b₀)| ≤ |b - b₀| := by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.2 ⟨by linarith [hu.1], hu.2⟩)
      simp only [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left] at hb ⊢
      linarith
    have hpos : ∀ u ∈ Metric.ball b₀ ρ, ∀ z, 0 < deriv (f u) z := fun u hu z => by
      obtain ⟨-, -, h⟩ := hball hu
      rw [(hfd u z).deriv]
      have := Finset.abs_sum_le_sum_abs
        (fun w : {x // x ∈ P.image fun p => v p b₀} => deriv (κ w) z * ((w : ℝ) - v (g w) u))
        Finset.univ
      have h' : ∑ w : {x // x ∈ P.image fun p => v p b₀},
          |deriv (κ w) z * ((w : ℝ) - v (g w) u)| < 1 / 2 := lt_of_le_of_lt
        (Finset.sum_le_sum fun w _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hκd w z) (abs_nonneg _)) h
      linarith [abs_le.1 (this.trans h'.le)]
    have hfu : ∀ u, ContDiff ℝ ∞ (f u) := fun u => hfs.comp (contDiff_const.prodMk contDiff_id)
    have hval : ∀ u ∈ Metric.ball b₀ ρ, ∀ p ∈ P, f u (v p u) = v p b₀ := fun u hu p hp => by
      obtain ⟨-, hr', -⟩ := hball hu
      show v p u + _ = _
      rw [Finset.sum_eq_single (⟨v p b₀, Finset.mem_image_of_mem _ hp⟩ :
        {x // x ∈ P.image fun p => v p b₀}) (fun w _ hne => by
          rw [hκ0 w _ hne _ (hr' p hp), zero_mul]) (by simp), hκ1 _ _ (hr' p hp), hsame p hp]
      ring
    -- the family with constant values
    let K : Fin n → ℝ → ℝ → EuclideanSpace ℝ (Fin 3) := fun i u =>
      mapHeight (f (b₀ + u * (b - b₀))) (fun j => B j (b₀ + u * (b - b₀))) i
    have hIcc : ∀ u ∈ Icc (0 : ℝ) 1, b₀ + u * (b - b₀) ∈ Icc (0 : ℝ) 1 := fun u hu =>
      (hball (hbd u hu)).1
    have hKs : ∀ i, ContDiff ℝ ∞ (uncurry (K i)) := fun i => by
      have hb' : ContDiff ℝ ∞ fun x : ℝ × ℝ => b₀ + x.1 * (b - b₀) :=
        contDiff_const.add (contDiff_fst.mul contDiff_const)
      have hB : ContDiff ℝ ∞ fun x : ℝ × ℝ => B i (b₀ + x.1 * (b - b₀)) x.2 :=
        (hs i).comp (hb'.prodMk contDiff_snd)
      refine contDiff_euclidean.2 fun l => ?_
      fin_cases l <;> simp [K, uncurry, mapHeight, withHeight]
      · exact contDiff_euclidean.1 hB 0
      · exact contDiff_euclidean.1 hB 1
      · exact hfs.comp (hb'.prodMk (contDiff_euclidean.1 hB 2))
    have hK0 : (fun i => K i 0) = fun i => B i b₀ := by simp [K, hf0]
    have hcrit : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
        deriv (height ∘ K i u) s = 0 ↔ deriv (height ∘ B i 0) s = 0 := fun i u hu s =>
      (deriv_height_mapHeight_eq_zero_iff (hsm _) (hfu _) (hpos _ (hbd u hu)) i s).trans
        (hq i _ (hIcc u hu) s)
    have hK1 := hI K hKs
      (fun u hu => (hM _ (hIcc u hu)).mapHeight (hfu _) (hpos _ (hbd u hu)))
      (fun i u hu s => (hcrit i u hu s).trans (hcrit i 0 h01 s).symm)
      (fun i u hu s hs0 => by
        have hs' := (hcrit i 0 h01 s).1 hs0
        have hper : ∀ w ∈ Icc (0 : ℝ) 1, B i w (Int.fract s) = B i w s := fun w hw => by
          have := ((hM w hw).periodic i).sub_int_mul_eq (x := s) ⌊s⌋
          rwa [mul_one] at this
        have hp : (i, Int.fract s) ∈ P := (hPmem _).2 ⟨⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, by
          have := (periodic_deriv (((hM 0 h01).periodic i).comp height)).sub_int_mul_eq
            (x := s) ⌊s⌋
          rw [mul_one] at this
          exact this.trans hs'⟩
        have hw : ∀ w ∈ Icc (0 : ℝ) 1, height (B i w s) = v (i, Int.fract s) w := fun w hw => by
          simp only [v, hper 0 h01, hper 1 (right_mem_Icc.2 zero_le_one)]
          exact hv i w hw s hs'
        have hhK : ∀ w, height (K i w s) = f (b₀ + w * (b - b₀))
            (height (B i (b₀ + w * (b - b₀)) s)) := fun w =>
          congrFun (height_withHeight _ _) s
        rw [hhK, hhK, hw _ (hIcc u hu), hw _ (hIcc 0 h01), hval _ (hbd u hu) _ hp,
          hval _ (hbd 0 h01) _ hp])
      (Z b₀) (by rw [hK0]; exact hZ b₀ (Ioo_subset_Icc_self hb₀))
    have hbI : b ∈ Metric.ball b₀ ρ := hb
    have hZb := (hZ b (hball hbI).1).mapHeight (hsm b) ((hM b (hball hbI).1).periodic)
      (hfu b) (hpos b hbI)
    have he : (fun i => K i 1) = mapHeight (f b) (fun j => B j b) := by
      simp [K]
    rw [he] at hK1
    show φ (Z b m) = φ (Z b₀ m)
    rw [hZb.unique hK1]
  intro m φ
  have hc := hcont B hs hM hq Z hZ m φ
  have hFTC := integral_eq_of_hasDerivAt_off_countable (fun b => φ (Z b m)) (fun _ => 0)
    hbad.countable (a := 0) (b := 1) (by rwa [uIcc_of_le (zero_le_one' ℝ)])
    (fun x hx => by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
      exact (hasDerivAt_const x (φ (Z x m))).congr_of_eventuallyEq (key m φ x hx.1 hx.2))
    intervalIntegrable_const
  rw [intervalIntegral.integral_zero, eq_comm, sub_eq_zero] at hFTC
  obtain ⟨hint, hval⟩ := hZ 1 (right_mem_Icc.2 zero_le_one) m φ
  refine ⟨hint, ?_⟩
  rw [← hval, hFTC, (hZ 0 h01).unique hZ₀]

end Canon.Kontsevich
