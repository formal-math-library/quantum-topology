/-
Band lines of one period are homotopic off the barriers.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.BandLine
import Canon.Lemmas.Topology.TorusLoop
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.TorusCurve

/-!
# Homotopies of band lines

A line in the plane less the points `m + n * I`, periodic by a primitive lattice vector and with
disjoint lattice translates, is homotopic there, periodically, to a straight line: an isotopy of
the torus straightens its circle, and the translation back of the moving puncture keeps the
motion off the puncture. Two straight lines of one direction differ by a translation and a
motion inside a gap. As the barriers of one part collapse to the points of a lattice, two band
lines of one period are homotopic off the barriers, up to a translation by the periods.

## Main results

* `Manifold3.SeifertIsotopy.exists_homotopy_lattice_line`
* `Manifold3.SeifertIsotopy.exists_homotopy_of_lattice_lines`
* `Manifold3.SeifertIsotopy.IsBandLine.exists_homotopy`: band lines are homotopic.
-/

open Set Function Topology Complex
open scoped Real

noncomputable section

namespace Manifold3.SeifertIsotopy

open BandCoord

/-- The plane onto the torus of the lattice. -/
private def toTorus (z : ℂ) : Circle × Circle :=
  (Circle.exp (2 * π * z.re), Circle.exp (2 * π * z.im))

private theorem toTorus_eq_iff {z w : ℂ} :
    toTorus z = toTorus w ↔ ∃ m n : ℤ, z = w + (m + n * I) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  simp only [toTorus, Prod.mk.injEq, Circle.exp_eq_exp]
  constructor
  · rintro ⟨⟨m, hm⟩, n, hn⟩
    exact ⟨m, n, Complex.ext (by simp; nlinarith) (by simp; nlinarith)⟩
  · rintro ⟨m, n, rfl⟩
    exact ⟨⟨m, by simp; ring⟩, ⟨n, by simp; ring⟩⟩

private theorem continuous_toTorus : Continuous toTorus := by
  unfold toTorus; fun_prop

/-- **A simple periodic line off the lattice is homotopic to a straight one.** -/
theorem exists_homotopy_lattice_line {g : ℝ → ℂ} {p q : ℤ} (hpq : IsCoprime p q)
    (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t + (p + q * I))
    (hoff : ∀ t, g t ∉ latticePts)
    (hinj : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j) :
    ∃ a : ℂ, IsPeriodicHomotopy latticePts (p + q * I) g fun t => a + t * (p + q * I) := by
  have hpi : (0 : ℝ) < 2 * π := by positivity
  -- the circle in the torus
  have hq : IsQuotientMap (Circle.exp : ℝ → Circle) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.isQuotientMap
      Circle.exp.continuous Circle.exp_surjective
  have hint : ∀ (j : ℤ) t, toTorus (g (t + j)) = toTorus (g t) := by
    intro j
    have h1 : ∀ t, toTorus (g (t + 1)) = toTorus (g t) := fun t =>
      toTorus_eq_iff.2 ⟨p, q, hper t⟩
    have hP : Periodic (fun t => toTorus (g t)) 1 := h1
    intro t
    simpa using hP.int_mul j t
  let F : C(ℝ, Circle × Circle) :=
    ⟨fun s => toTorus (g (s / (2 * π))), continuous_toTorus.comp (hg.comp (by fun_prop))⟩
  have hfac : FactorsThrough F Circle.exp := fun s t h => by
    obtain ⟨j, rfl⟩ := Circle.exp_eq_exp.1 h
    show toTorus (g ((t + j * (2 * π)) / (2 * π))) = toTorus (g (t / (2 * π)))
    rw [show (t + j * (2 * π)) / (2 * π) = t / (2 * π) + j by field_simp, hint]
  set γ : C(Circle, Circle × Circle) := hq.lift F hfac
  have hγ : ∀ s, γ (Circle.exp s) = toTorus (g (s / (2 * π))) := fun s =>
    DFunLike.congr_fun (hq.lift_comp F hfac) s
  have hγi : Injective γ := fun x y h => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective x
    obtain ⟨t, rfl⟩ := Circle.exp_surjective y
    rw [hγ, hγ, toTorus_eq_iff] at h
    obtain ⟨m, n, h⟩ := h
    obtain ⟨j, hj⟩ := hinj _ _ m n h
    refine Circle.exp_eq_exp.2 ⟨j, ?_⟩
    field_simp at hj
    linarith
  have hγe : IsEmbedding γ := (γ.continuous.isClosedEmbedding hγi).isEmbedding
  have hlift : ∀ (c : Fin 2), (if c = 0 then p else q) = Torus.loopClass γ c := by
    intro c
    have hre : ∀ u : ℝ, (g (u + 1)).re = (g u).re + p := fun u => by rw [hper]; simp
    have him : ∀ u : ℝ, (g (u + 1)).im = (g u).im + q := fun u => by rw [hper]; simp
    fin_cases c <;> simp [Torus.loopClass]
    · refine (Circle.degree_eq_of_lift (F := fun s => 2 * π * (g (s / (2 * π))).re) (by fun_prop)
        (fun s => by simp [hγ, toTorus]) (t := 0) ?_).symm
      rw [show (0 + 2 * π) / (2 * π) = (0 : ℝ) + 1 by field_simp; ring, hre]; simp; ring
    · refine (Circle.degree_eq_of_lift (F := fun s => 2 * π * (g (s / (2 * π))).im) (by fun_prop)
        (fun s => by simp [hγ, toTorus]) (t := 0) ?_).symm
      rw [show (0 + 2 * π) / (2 * π) = (0 : ℝ) + 1 by field_simp; ring, him]; simp; ring
  have hnull : ¬γ.Nullhomotopic := fun hn => by
    have h0 := Torus.loopClass_eq_zero_iff.2 hn
    have hp0 : p = 0 := by simpa [h0] using hlift 0
    have hq0 : q = 0 := by simpa [h0] using hlift 1
    subst hp0 hq0
    exact not_isUnit_zero (isCoprime_self.1 hpq)
  obtain ⟨q', p', hpq₀, k, ⟨E, hE, hE0, hE1⟩, hk⟩ :=
    Canon.exists_areAmbientIsotopic_torusCurve ⟨γ, hγe, rfl, hnull⟩
  have hpq' : IsCoprime p' q' := hpq₀.symm
  -- the family of homeomorphisms of the isotopy
  have hslice : ∀ (s : unitInterval) x, E (s, x) = (s, (E (s, x)).2) := fun s x =>
    Prod.ext (hE _) rfl
  have hsliceS : ∀ (s : unitInterval) y, E.symm (s, y) = (s, (E.symm (s, y)).2) := fun s y =>
    Prod.ext (by rw [← hE (E.symm (s, y)), E.apply_symm_apply]) rfl
  let h : unitInterval → Circle × Circle ≃ₜ Circle × Circle := fun s =>
    { toFun := fun x => (E (s, x)).2
      invFun := fun y => (E.symm (s, y)).2
      left_inv := fun x => by simp only; rw [← hslice, E.symm_apply_apply]
      right_inv := fun y => by simp only; rw [← hsliceS, E.apply_symm_apply]
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hh : Continuous fun a : unitInterval × (Circle × Circle) => h a.1 a.2 :=
    continuous_snd.comp E.continuous
  have h0 : h 0 = Homeomorph.refl _ := Homeomorph.ext fun x => congrArg Prod.snd (hE0 x)
  have h1 : h 1 '' range γ = range fun z : Circle => (z ^ p', z ^ q') := by
    rw [show ⇑(h 1) = ⇑k from funext fun x => congrArg Prod.snd (hE1 x)]
    exact hk
  -- the motion, translated to fix the puncture
  let K : C(unitInterval × ℝ, Circle × Circle) :=
    ⟨fun a => h a.1 (toTorus (g a.2)) * (h a.1 (toTorus 0))⁻¹,
      (hh.comp (continuous_fst.prodMk (continuous_toTorus.comp (hg.comp continuous_snd)))).mul
        (hh.comp (continuous_fst.prodMk continuous_const)).inv⟩
  have hK1 : ∀ a, K a ≠ 1 := fun a e => hoff a.2 (by
    obtain ⟨m, n, hmn⟩ := toTorus_eq_iff.1 ((h a.1).injective (mul_inv_eq_one.1 e))
    exact ⟨m, n, by simpa using hmn⟩)
  have hK0 : ∀ t, K (0, t) = toTorus (g t) := fun t => by
    show h 0 _ * (h 0 _)⁻¹ = _
    simp [h0, toTorus]
  have hKp : ∀ s t, K (s, t + 1) = K (s, t) := fun s t => by
    show h s _ * _ = h s _ * _
    rw [show toTorus (g (t + 1)) = toTorus (g t) by simpa using hint 1 t]
  let fr : C(ℝ, ℝ) := ⟨fun t => 2 * π * (g t).re, by fun_prop⟩
  let fi : C(ℝ, ℝ) := ⟨fun t => 2 * π * (g t).im, by fun_prop⟩
  let Kr : C(unitInterval × ℝ, Circle) := ContinuousMap.fst.comp K
  let Ki : C(unitInterval × ℝ, Circle) := ContinuousMap.snd.comp K
  have h0r : ∀ t, Kr (0, t) = Circle.exp (fr t) := fun t => congrArg Prod.fst (hK0 t)
  have h0i : ∀ t, Ki (0, t) = Circle.exp (fi t) := fun t => congrArg Prod.snd (hK0 t)
  set R := Circle.isCoveringMap_exp.liftHomotopy Kr fr h0r
  set J := Circle.isCoveringMap_exp.liftHomotopy Ki fi h0i
  have hR : ∀ a, Circle.exp (R a) = (K a).1 := fun a =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Kr fr h0r) a
  have hJ : ∀ a, Circle.exp (J a) = (K a).2 := fun a =>
    congrFun (Circle.isCoveringMap_exp.liftHomotopy_lifts Ki fi h0i) a
  have hR0 : ∀ t, R (0, t) = 2 * π * (g t).re :=
    Circle.isCoveringMap_exp.liftHomotopy_zero Kr fr h0r
  have hJ0 : ∀ t, J (0, t) = 2 * π * (g t).im :=
    Circle.isCoveringMap_exp.liftHomotopy_zero Ki fi h0i
  have hRp : ∀ a : unitInterval × ℝ, R (a.1, a.2 + 1) = R a + p * (2 * π) := by
    obtain ⟨j, hj⟩ := Circle.exists_int_of_exp_eq (F := fun a : unitInterval × ℝ => R (a.1, a.2 + 1))
      (G := R) (by fun_prop) R.continuous fun a => by rw [hR, hR, hKp]
    have := hj (0, 0)
    rw [show R ((0 : unitInterval), (0 : ℝ) + 1) = R ((0 : unitInterval), 0) + p * (2 * π) by
      rw [hR0, hR0, hper]; simp; ring] at this
    have hjp : (p : ℝ) = j := mul_right_cancel₀ hpi.ne' (add_left_cancel this)
    intro a; rw [hjp]; exact hj a
  have hJp : ∀ a : unitInterval × ℝ, J (a.1, a.2 + 1) = J a + q * (2 * π) := by
    obtain ⟨j, hj⟩ := Circle.exists_int_of_exp_eq (F := fun a : unitInterval × ℝ => J (a.1, a.2 + 1))
      (G := J) (by fun_prop) J.continuous fun a => by rw [hJ, hJ, hKp]
    have := hj (0, 0)
    rw [show J ((0 : unitInterval), (0 : ℝ) + 1) = J ((0 : unitInterval), 0) + q * (2 * π) by
      rw [hJ0, hJ0, hper]; simp; ring] at this
    have hjp : (q : ℝ) = j := mul_right_cancel₀ hpi.ne' (add_left_cancel this)
    intro a; rw [hjp]; exact hj a
  let G : ℝ × ℝ → ℂ := fun a =>
    ((R (projIcc 0 1 zero_le_one a.1, a.2) / (2 * π) : ℝ) : ℂ) +
      ((J (projIcc 0 1 zero_le_one a.1, a.2) / (2 * π) : ℝ) : ℂ) * I
  have hGc : Continuous G := by fun_prop
  have hGre : ∀ s t, (G (s, t)).re = R (projIcc 0 1 zero_le_one s, t) / (2 * π) := fun s t => by
    simp [G, -ofReal_div, -ofReal_mul]
  have hGim : ∀ s t, (G (s, t)).im = J (projIcc 0 1 zero_le_one s, t) / (2 * π) := fun s t => by
    simp [G, -ofReal_div, -ofReal_mul]
  have hGt : ∀ s t, toTorus (G (s, t)) = K (projIcc 0 1 zero_le_one s, t) := fun s t =>
    Prod.ext (by simp only [toTorus, hGre, mul_div_cancel₀ _ hpi.ne', hR])
      (by simp only [toTorus, hGim, mul_div_cancel₀ _ hpi.ne', hJ])
  have hGp : ∀ s t, G (s, t + 1) = G (s, t) + (p + q * I) := fun s t => by
    apply Complex.ext <;> simp [hGre, hGim, hRp (_, t), hJp (_, t)] <;> field_simp
  have hG0 : ∀ t, G (0, t) = g t := fun t => by
    apply Complex.ext <;> simp only [hGre, hGim, projIcc_left]
    · exact (div_eq_iff hpi.ne').2 ((hR0 t).trans (by ring))
    · exact (div_eq_iff hpi.ne').2 ((hJ0 t).trans (by ring))
  have hGoff : ∀ s t, G (s, t) ∉ latticePts := by
    rintro s t ⟨m, n, hm⟩
    refine hK1 (projIcc 0 1 zero_le_one s, t) ?_
    rw [← hGt, toTorus_eq_iff (w := (0 : ℂ)) |>.2 ⟨m, n, by simpa using hm⟩]
    simp [toTorus]
  -- the end lies on one line
  have hline : ∀ t, (q : ℝ) * (G (1, t)).re - p * (G (1, t)).im =
      q * (G (1, 0)).re - p * (G (1, 0)).im := by
    let f : ℝ → ℝ := fun t => 2 * π * (q' * (G (1, t)).re - p' * (G (1, t)).im)
    have hf : ∀ t, Circle.exp (f t) = (((h 1 (toTorus 0))⁻¹).1 ^ q' *
        (((h 1 (toTorus 0))⁻¹).2 ^ p')⁻¹) := by
      intro t
      obtain ⟨x, hx⟩ : h 1 (toTorus (g t)) ∈ range fun z : Circle => (z ^ p', z ^ q') :=
        h1 ▸ mem_image_of_mem _ ⟨Circle.exp (2 * π * t), by
          rw [hγ, show 2 * π * t / (2 * π) = t by field_simp]⟩
      have e : Circle.exp (f t) = (toTorus (G (1, t))).1 ^ q' *
          ((toTorus (G (1, t))).2 ^ p')⁻¹ := by
        simp only [f, toTorus]
        rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← div_eq_mul_inv, ← Circle.exp_sub]
        congr 1; ring
      have hK : K (1, t) = (x ^ p', x ^ q') * (h 1 (toTorus 0))⁻¹ := by
        show h 1 (toTorus (g t)) * _ = _
        rw [← hx]
      rw [e, hGt, projIcc_right, show ((⟨1, by simp⟩ : unitInterval), t) = (1, t) from rfl, hK]
      simp only [Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv, mul_zpow, mul_inv,
        ← zpow_mul, mul_comm q' p']
      rw [mul_mul_mul_comm, mul_inv_cancel, one_mul]
    obtain ⟨j, hj⟩ := Circle.exists_int_of_exp_eq (F := f) (G := fun _ => f 0)
      (by simp only [f]; fun_prop) continuous_const fun t => by rw [hf, hf]
    have hconst : ∀ t, f t = f 0 := fun t => by linarith [hj t, hj 0]
    have hcross : (q' : ℝ) * p - p' * q = 0 := by
      have := hconst (0 + 1)
      simp only [f, hGp] at this
      have := mul_left_cancel₀ hpi.ne' this
      simp at this
      linarith
    intro t
    have ht := mul_left_cancel₀ hpi.ne' (hconst t)

    have hne : (p' : ℝ) ≠ 0 ∨ (q' : ℝ) ≠ 0 := by
      simp only [ne_eq, Int.cast_eq_zero]
      by_contra hz
      push Not at hz
      rw [hz.1, hz.2] at hpq'
      exact not_isUnit_zero (isCoprime_self.1 hpq')
    rcases hne with hz | hz
    · refine mul_left_cancel₀ hz ?_
      linear_combination (p : ℝ) * ht - ((G (1, t)).re - (G (1, 0)).re) * hcross
    · refine mul_left_cancel₀ hz ?_
      linear_combination (q : ℝ) * ht - ((G (1, t)).im - (G (1, 0)).im) * hcross
  -- along that line to constant speed
  set a := G (1, 0)
  have hn : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 := by
    have h0 : p ≠ 0 ∨ q ≠ 0 := by
      by_contra hz
      push Not at hz
      rw [hz.1, hz.2] at hpq
      exact not_isUnit_zero (isCoprime_self.1 hpq)
    rcases h0 with hz | hz
    · have : (p : ℝ) ≠ 0 := by exact_mod_cast hz
      positivity
    · have : (q : ℝ) ≠ 0 := by exact_mod_cast hz
      positivity
  let τ : ℝ → ℝ := fun t =>
    (((G (1, t)).re - a.re) * p + ((G (1, t)).im - a.im) * q) / ((p : ℝ) ^ 2 + q ^ 2)
  have hτ : ∀ t, G (1, t) = a + (τ t : ℂ) * (p + q * I) := fun t => by
    have := hline t
    apply Complex.ext <;> simp [τ, -ofReal_div] <;> field_simp
    · linear_combination (q : ℝ) * this
    · linear_combination -(p : ℝ) * this
  have hτc : Continuous τ := by simp only [τ]; fun_prop
  have hτp : Periodic (fun t => τ t - t) 1 := fun t => by
    simp only [τ, hGp]; simp; field_simp; ring
  have hsurj : Surjective τ := by
    obtain ⟨N, hN⟩ := (hτp.isBounded_of_continuous one_ne_zero (by fun_prop)).exists_norm_le
    intro u
    have hb : ∀ t, |τ t - t| ≤ N := fun t => hN _ ⟨t, rfl⟩
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc
      (show u - N ≤ u + N by linarith [(abs_nonneg _).trans (hb 0)]) hτc.continuousOn
      (show u ∈ Icc (τ (u - N)) (τ (u + N)) from
        ⟨by linarith [(abs_le.1 (hb (u - N))).2], by linarith [(abs_le.1 (hb (u + N))).1]⟩)
    exact ⟨t, ht⟩
  refine ⟨a, IsPeriodicHomotopy.trans (g' := fun t => G (1, t))
    ⟨G, hGc, hG0, fun t => rfl, hGp, hGoff⟩ ⟨fun b => a +
      ((1 - b.1) * τ b.2 + b.1 * b.2 : ℝ) * (p + q * I), by fun_prop, fun t => by simp [hτ],
      fun t => by simp, fun s t => ?_, fun s t hm => ?_⟩⟩
  · have h := hτp t
    simp only at h
    show _ + (((1 - s) * τ (t + 1) + s * (t + 1) : ℝ) : ℂ) * _ = _
    rw [show τ (t + 1) = τ t + 1 by linarith]
    push_cast; ring
  · obtain ⟨u, hu⟩ := hsurj ((1 - s) * τ t + s * t)
    refine hGoff 1 u ?_
    rw [hτ, hu]
    exact hm

/-- **Any two simple periodic lines off the lattice with one period are homotopic** up to a
lattice translation. -/
theorem exists_homotopy_of_lattice_lines {g g' : ℝ → ℂ} {p q : ℤ} (hpq : IsCoprime p q)
    (hg : Continuous g) (hper : ∀ t, g (t + 1) = g t + (p + q * I))
    (hoff : ∀ t, g t ∉ latticePts)
    (hinj : ∀ s t, ∀ m n : ℤ, g t = g s + (m + n * I) → ∃ j : ℤ, t = s + j)
    (hg' : Continuous g') (hper' : ∀ t, g' (t + 1) = g' t + (p + q * I))
    (hoff' : ∀ t, g' t ∉ latticePts)
    (hinj' : ∀ s t, ∀ m n : ℤ, g' t = g' s + (m + n * I) → ∃ j : ℤ, t = s + j) :
    ∃ m n : ℤ, IsPeriodicHomotopy latticePts (p + q * I) g fun t => g' t + (m + n * I) := by
  obtain ⟨a, ha⟩ := exists_homotopy_lattice_line hpq hg hper hoff hinj
  obtain ⟨a', ha'⟩ := exists_homotopy_lattice_line hpq hg' hper' hoff' hinj'
  obtain ⟨r, s, hrs⟩ := hpq
  let f : ℂ → ℝ := fun z => q * z.re - p * z.im
  -- a straight line off the lattice has a height between two lattice heights
  have hgap : ∀ {b : ℂ} {h : ℝ → ℂ}, IsPeriodicHomotopy latticePts (p + q * I) h
      (fun t => b + t * (p + q * I)) → ∀ (k : ℤ) (t : ℝ), f (b + t * (p + q * I)) ≠ k := by
    rintro b h ⟨G, -, -, h1, -, hS⟩ k t hk
    let w : ℂ := ((k * s : ℤ) : ℂ) + ((-(k * r) : ℤ) : ℂ) * I
    have hw : f w = k := by
      have : (r : ℝ) * p + s * q = 1 := by exact_mod_cast hrs
      simp [f, w]
      linear_combination (k : ℝ) * this
    -- the point of the line over `w`
    have hv : (0 : ℝ) < (p : ℝ) ^ 2 + q ^ 2 := by
      by_contra hz
      have : (r : ℝ) * p + s * q = 1 := by exact_mod_cast hrs
      nlinarith [sq_nonneg ((p : ℝ) * s - q * r), sq_nonneg (r : ℝ), sq_nonneg (s : ℝ)]
    set d := w - b with hd
    have hfd : f d = 0 := by
      have e : f (b + t * (p + q * I)) = f b := by simp [f]; ring
      rw [e] at hk
      simp [f, hd] at hw hk ⊢
      linarith
    refine hS 1 ((d.re * p + d.im * q) / ((p : ℝ) ^ 2 + q ^ 2)) ⟨k * s, -(k * r), ?_⟩
    rw [h1]
    show _ = w
    rw [show w = b + d by simp [hd]]
    simp only [f] at hfd
    apply Complex.ext <;> simp [-ofReal_div] <;> field_simp
    · linear_combination -(q : ℝ) * hfd
    · linear_combination (p : ℝ) * hfd
  have ha0 : ∀ k : ℤ, f a ≠ k := fun k => by simpa using hgap ha k 0
  have ha0' : ∀ k : ℤ, f a' ≠ k := fun k => by simpa using hgap ha' k 0
  obtain ⟨k, hk⟩ : ∃ k : ℤ, k = ⌊f a⌋ - ⌊f a'⌋ := ⟨_, rfl⟩
  refine ⟨k * s, -(k * r), ha.trans (IsPeriodicHomotopy.trans ?_
    ((ha'.add_const fun z hz => (add_mem_latticePts_iff _ _).1 hz).symm))⟩
  set w : ℂ := ((k * s : ℤ) : ℂ) + ((-(k * r) : ℤ) : ℂ) * I with hw'
  have hw : f w = k := by
    have : (r : ℝ) * p + s * q = 1 := by exact_mod_cast hrs
    simp [f, w]
    linear_combination (k : ℝ) * this
  refine ⟨fun b => ((1 - max 0 (min 1 b.1) : ℝ) : ℂ) * a + (max 0 (min 1 b.1) : ℝ) * (a' + w) +
      (b.2 : ℂ) * (p + q * I), by fun_prop, fun t => by simp, fun t => by simp; ring,
    fun u t => by push_cast; ring, ?_⟩
  intro u t
  set x : ℝ := max 0 (min 1 u) with hx
  have hx0 : 0 ≤ x := le_max_left _ _
  have hx1 : x ≤ 1 := max_le zero_le_one (min_le_left _ _)
  rintro ⟨m, n, hm⟩
  simp only at hm
  rw [← hx] at hm
  have hval := congrArg f hm
  have e : f (((1 - x : ℝ) : ℂ) * a + (x : ℝ) * (a' + w) + (t : ℂ) * (p + q * I)) =
      (1 - x) * f a + x * (f a' + f w) := by simp [f]; ring
  rw [e, hw, show f ((m : ℂ) + n * I) = ((q * m - p * n : ℤ) : ℝ) by simp [f]] at hval
  -- both heights are in one gap
  have hfl : ⌊f a' + k⌋ = ⌊f a⌋ := by rw [Int.floor_add_intCast, hk]; ring
  have ha1 := Int.floor_le (f a)
  have ha2 := Int.lt_floor_add_one (f a)
  have hb1 := Int.floor_le (f a' + k)
  have hb2 := Int.lt_floor_add_one (f a' + k)
  rw [hfl] at hb1 hb2
  have ha3 : (⌊f a⌋ : ℝ) < f a := lt_of_le_of_ne ha1 fun h => ha0 _ h.symm
  have hb3 : (⌊f a⌋ : ℝ) < f a' + k := lt_of_le_of_ne hb1 fun h =>
    ha0' (⌊f a⌋ - k) (by push_cast; linarith)
  have h1 : (⌊f a⌋ : ℝ) < ((q * m - p * n : ℤ) : ℝ) := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h] at hval; linarith
    · nlinarith
  have h2 : ((q * m - p * n : ℤ) : ℝ) < (⌊f a⌋ : ℝ) + 1 := by
    rcases hx0.eq_or_lt with h | h
    · rw [← h] at hval; linarith
    · nlinarith
  have h1' : ⌊f a⌋ < q * m - p * n := by exact_mod_cast h1
  have h2' : q * m - p * n < ⌊f a⌋ + 1 := by exact_mod_cast h2
  omega

/-- **Band lines with one period are homotopic off the barriers**, up to a translation by the
periods of the frame. -/
theorem IsBandLine.exists_homotopy {i : Fin 3} {d p q : ℤ} {g g' : ℝ → ℂ} (hi : i ≠ 0)
    (hpq : IsCoprime p q) (hg : IsBandLine i d (p + q * I) g)
    (hg' : IsBandLine i d (p + q * I) g') :
    ∃ m n : ℤ, IsPeriodicHomotopy (barriers i d) (p + q * I) g fun t => g' t + (m + n * I) := by
  -- the lines in the plane less the lattice
  have hline : ∀ {f : ℝ → ℂ}, IsBandLine i d (p + q * I) f →
      Continuous (squeeze i d ∘ f) ∧
      (∀ t, squeeze i d (f (t + 1)) = squeeze i d (f t) + ((q - d * p : ℤ) + p * I)) ∧
      (∀ t, squeeze i d (f t) ∉ latticePts) ∧
      ∀ s t, ∀ m n : ℤ, squeeze i d (f t) = squeeze i d (f s) + (m + n * I) →
        ∃ j : ℤ, t = s + j := by
    refine fun {f} hf => ⟨(continuous_squeeze i d).comp hf.continuous,
      fun t => by rw [hf.add_one, squeeze_add], fun t => by
        rw [squeeze_mem_iff hi]; exact hf.notMem t, fun s t m n h => ?_⟩
    refine hf.eq_of_eq s t n (m + d * n) ?_
    rw [← release_squeeze hi d (hf.notMem t), h,
      show (m : ℂ) + n * I = ((m + d * n - d * n : ℤ) : ℂ) + n * I by simp,
      release_add hi d n (m + d * n) (by rw [squeeze_mem_iff hi]; exact hf.notMem s),
      release_squeeze hi d (hf.notMem s)]
  have hpq' : IsCoprime (q - d * p) p := by
    obtain ⟨r, s, h⟩ := hpq
    exact ⟨s, r + s * d, by linear_combination h⟩
  obtain ⟨c1, c2, c3, c4⟩ := hline hg
  obtain ⟨d1, d2, d3, d4⟩ := hline hg'
  obtain ⟨a, b, G, hGc, hG0, hG1, hGp, hGS⟩ :=
    exists_homotopy_of_lattice_lines hpq' c1 c2 c3 c4 d1 d2 d3 d4
  refine ⟨b, a + d * b, fun x => release i d (G x), ?_, fun t => ?_, fun t => ?_, fun s t => ?_,
    fun s t => release_notMem hi d (hGS s t)⟩
  · exact continuous_iff_continuousAt.2 fun x =>
      (continuousAt_release i d (hGS x.1 x.2)).comp hGc.continuousAt
  · simp only [hG0]; exact release_squeeze hi d (hg.notMem t)
  · simp only [hG1, comp_apply]
    rw [show (a : ℂ) + b * I = ((a + d * b - d * b : ℤ) : ℂ) + b * I by simp,
      release_add hi d b (a + d * b) (d3 t), release_squeeze hi d (hg'.notMem t)]
  · simp only [hGp, release_add hi d p q (hGS s t)]

end Manifold3.SeifertIsotopy

end
