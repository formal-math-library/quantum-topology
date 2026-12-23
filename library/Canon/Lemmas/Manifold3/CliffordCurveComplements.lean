/-
Complements in the 3-sphere of simple closed curves on the Clifford torus.
-/
import Canon.Lemmas.Jordan.NestedIsotopy
import Canon.Lemmas.Manifold.SphereChart
import Canon.Lemmas.Manifold3.SeifertComplements
import Canon.Lemmas.Surface.TorusDiscShrink
import Canon.Lemmas.Topology.HomeomorphExtend

/-!
# Complements of curves on the Clifford torus

The 3-sphere is the unit sphere of Euclidean 4-space and `Knot.cliffordMap` is the standard
parametrisation of its Clifford torus by `Circle × Circle`.

* `Manifold3.exists_homeomorph_image_cliffordMap`: an ambient isotopy of the torus extends to a
  homeomorphism of the sphere, supported in a collar of the torus.
* `Manifold3.nonempty_seifertFibration_compl_cliffordMap_axis`: the complements of the two
  circle factors of the torus admit Seifert fibrations.
* `Manifold3.nonempty_seifertFibration_compl_of_nullhomotopic`: so does the complement of a
  simple closed curve of the torus that is null-homotopic there.  The curve is moved into a
  hemisphere, where the torus is a graph over a plane in the gnomonic chart, flattened onto that
  plane, and moved there onto a round circle.
-/

namespace Manifold3

open Function Set Metric Topology Knot

/-! ### Two constructions of homeomorphisms -/

/-- A homeomorphism of a compact Hausdorff space that respects, in both directions, the fibres
of a surjection onto a Hausdorff space induces a homeomorphism of that space. -/
theorem exists_homeomorph_semiconj {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    [CompactSpace A] [T2Space M] {Q : A → M} (hQ : Continuous Q) (hsurj : Surjective Q)
    (G : A ≃ A) (hG : Continuous G) (hrel : ∀ a b, Q (G a) = Q (G b) ↔ Q a = Q b) :
    ∃ Φ : M ≃ₜ M, ∀ a, Φ (Q a) = Q (G a) := by
  have : CompactSpace M := hsurj.compactSpace hQ
  set f : M → M := fun x => Q (G (surjInv hsurj x))
  have hf : ∀ a, f (Q a) = Q (G a) := fun a => (hrel _ _).2 (surjInv_eq hsurj (Q a))
  have hfc : Continuous f := by
    refine (hQ.isClosedMap.isQuotientMap hQ hsurj).continuous_iff.2 ?_
    rw [show f ∘ Q = Q ∘ G from funext hf]
    exact hQ.comp hG
  have hfb : Bijective f := by
    refine ⟨fun x y hxy => ?_, fun x => ?_⟩
    · obtain ⟨a, rfl⟩ := hsurj x
      obtain ⟨b, rfl⟩ := hsurj y
      rw [hf, hf] at hxy
      exact (hrel a b).1 hxy
    · obtain ⟨a, rfl⟩ := hsurj x
      exact ⟨Q (G.symm a), by rw [hf, G.apply_symm_apply]⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb) hfc, hf⟩

/-! ### The collar of the Clifford torus -/

/-- An ambient isotopy of the torus extends to a homeomorphism of the 3-sphere: it is run on the
tori parallel to the Clifford torus, less and less far as they move away from it. -/
theorem exists_homeomorph_image_cliffordMap {A B : Set (Circle × Circle)}
    (h : AmbientIsotopic A B) :
    ∃ Φ : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      Φ '' ((fun p : Circle × Circle => cliffordMap p.1 p.2) '' A) =
        (fun p : Circle × Circle => cliffordMap p.1 p.2) '' B := by
  obtain ⟨h, hc, h0, hAB⟩ := h
  have hsum : ∀ a : (Circle × Circle) × unitInterval,
      (√(a.2 : ℝ) * (a.1.1 : ℂ).re) ^ 2 + (√(a.2 : ℝ) * (a.1.1 : ℂ).im) ^ 2 +
        (√(1 - (a.2 : ℝ)) * (a.1.2 : ℂ).re) ^ 2 +
        (√(1 - (a.2 : ℝ)) * (a.1.2 : ℂ).im) ^ 2 = 1 := by
    intro a
    rw [mul_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt a.2.2.1,
      Real.sq_sqrt (sub_nonneg.2 a.2.2.2)]
    linear_combination (a.2 : ℝ) * circle_re_sq_add_im_sq a.1.1 +
      (1 - (a.2 : ℝ)) * circle_re_sq_add_im_sq a.1.2
  obtain ⟨Q, hQ⟩ : ∃ Q : (Circle × Circle) × unitInterval →
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ∀ a, Q a = sphereMk _ _ _ _ (hsum a) :=
    ⟨_, fun _ => rfl⟩
  have hQc : Continuous Q := by
    rw [show Q = fun a => sphereMk _ _ _ _ (hsum a) from funext hQ]
    apply continuous_sphereMk <;> fun_prop
  -- the level of a point and its two angles
  have hlevel : ∀ a, (Q a).1 0 ^ 2 + (Q a).1 1 ^ 2 = (a.2 : ℝ) := by
    intro a
    rw [hQ, sphereMk_apply_zero, sphereMk_apply_one, mul_pow, mul_pow, Real.sq_sqrt a.2.2.1]
    linear_combination (a.2 : ℝ) * circle_re_sq_add_im_sq a.1.1
  have hsurj : Surjective Q := by
    intro x
    have hang : ∀ a b : ℝ, ∃ u : Circle,
        √(a ^ 2 + b ^ 2) * (u : ℂ).re = a ∧ √(a ^ 2 + b ^ 2) * (u : ℂ).im = b := by
      intro a b
      refine ⟨Circle.exp (Complex.arg ⟨a, b⟩), ?_⟩
      have hn : ‖(⟨a, b⟩ : ℂ)‖ = √(a ^ 2 + b ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_mk, sq, sq]
      have he := Complex.norm_mul_exp_arg_mul_I (⟨a, b⟩ : ℂ)
      rw [hn, ← Circle.coe_exp] at he
      exact ⟨by simpa using congrArg Complex.re he, by simpa using congrArg Complex.im he⟩
    obtain ⟨u, hu0, hu1⟩ := hang (x.1 0) (x.1 1)
    obtain ⟨v, hv2, hv3⟩ := hang (x.1 2) (x.1 3)
    have hx := sum_sq_apply_sphere x
    have h1 : (1 : ℝ) - (x.1 0 ^ 2 + x.1 1 ^ 2) = x.1 2 ^ 2 + x.1 3 ^ 2 := by linarith
    refine ⟨((u, v), ⟨x.1 0 ^ 2 + x.1 1 ^ 2, ⟨by positivity, by nlinarith⟩⟩), ?_⟩
    rw [hQ]
    apply sphere_ext_apply <;> simp only [sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, h1]
    exacts [hu0, hu1, hv2, hv3]
  -- how far the isotopy is run at each level
  set lam : unitInterval → unitInterval := fun s =>
    projIcc 0 1 zero_le_one (1 - 4 * |2 * (s : ℝ) - 1|) with hlam
  have hlamc : Continuous lam := continuous_projIcc.comp (by fun_prop)
  let G : (Circle × Circle) × unitInterval ≃ (Circle × Circle) × unitInterval :=
    { toFun := fun a => (h (lam a.2) a.1, a.2)
      invFun := fun a => ((h (lam a.2)).symm a.1, a.2)
      left_inv := fun a => by simp
      right_inv := fun a => by simp }
  have hGc : Continuous G := (hc.comp ((hlamc.comp continuous_snd).prodMk continuous_fst)).prodMk
    continuous_snd
  have hcases : ∀ a b, Q a = Q b → (G a = a ∧ G b = b) ∨ a = b := by
    intro a b hab
    have hs : a.2 = b.2 := Subtype.ext (by rw [← hlevel a, ← hlevel b, hab])
    rcases eq_or_ne (lam a.2) 0 with hl | hl
    · left
      constructor
      · show (h (lam a.2) a.1, a.2) = a
        rw [hl, h0]
        rfl
      · show (h (lam b.2) b.1, b.2) = b
        rw [← hs, hl, h0]
        simp [hs]
    · right
      have hpos : 0 < 1 - 4 * |2 * (a.2 : ℝ) - 1| := by
        by_contra! hle
        exact hl (Subtype.ext (by simp [hlam, projIcc_of_le_left zero_le_one hle]))
      have hb := abs_lt.1 (show |2 * (a.2 : ℝ) - 1| < 1 by linarith)
      have ha0 : √(a.2 : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have ha1 : √(1 - (a.2 : ℝ)) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
      have e : ∀ i, (Q a).1 i = (Q b).1 i := fun i => by rw [hab]
      have e0 := e 0
      have e1 := e 1
      have e2 := e 2
      have e3 := e 3
      simp only [hQ, sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two,
        sphereMk_apply_three, ← hs] at e0 e1 e2 e3
      exact Prod.ext (Prod.ext
        (Circle.ext (Complex.ext (mul_left_cancel₀ ha0 e0) (mul_left_cancel₀ ha0 e1)))
        (Circle.ext (Complex.ext (mul_left_cancel₀ ha1 e2) (mul_left_cancel₀ ha1 e3)))) hs
  have hrel : ∀ a b, Q (G a) = Q (G b) ↔ Q a = Q b := by
    intro a b
    constructor
    · intro hab
      rcases hcases _ _ hab with ⟨ha, hb⟩ | hab'
      · rw [G.injective ha, G.injective hb] at hab
        exact hab
      · rw [G.injective hab']
    · intro hab
      rcases hcases _ _ hab with ⟨ha, hb⟩ | rfl
      · rwa [ha, hb]
      · rfl
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_semiconj hQc hsurj G hGc hrel
  refine ⟨Φ, ?_⟩
  let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hhalf : ∀ p : Circle × Circle, Q (p, half) = cliffordMap p.1 p.2 := by
    intro p
    have hr : √(1 / 2 : ℝ) = cliffordRadius := by
      rw [cliffordRadius, one_div, Real.sqrt_inv]
    have hr' : √(1 - 1 / 2 : ℝ) = cliffordRadius := by rw [← hr]; norm_num
    rw [hQ]
    apply sphere_ext_apply <;> simp only [sphereMk_apply_zero, sphereMk_apply_one,
      sphereMk_apply_two, sphereMk_apply_three, cliffordMap, half, hr, hr']
  have hlhalf : lam half = 1 := by
    have e : (1 : ℝ) - 4 * |2 * (1 / 2) - 1| = 1 := by norm_num
    exact Subtype.ext (by simp only [hlam, half, e, projIcc_right]; rfl)
  rw [image_image, ← hAB, image_image]
  refine image_congr fun p _ => ?_
  rw [← hhalf p, hΦ]
  show Q (h (lam half) p, half) = _
  rw [hlhalf, hhalf]

/-- Ambient isotopic subsets of the torus, seen on the Clifford torus, have complements that both
admit a Seifert fibration or neither does. -/
theorem nonempty_seifertFibration_compl_cliffordMap_iff {A B : Set (Circle × Circle)}
    (h : AmbientIsotopic A B) :
    Nonempty (SeifertFibration ↥((fun p : Circle × Circle => cliffordMap p.1 p.2) '' A)ᶜ) ↔
      Nonempty (SeifertFibration ↥((fun p : Circle × Circle => cliffordMap p.1 p.2) '' B)ᶜ) := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_image_cliffordMap h
  rw [← hΦ]
  exact (nonempty_seifertFibration_compl_image_iff Φ _).symm

/-- The complement in the 3-sphere of either circle factor of the Clifford torus admits a Seifert
fibration. -/
theorem nonempty_seifertFibration_compl_cliffordMap_axis :
    Nonempty (SeifertFibration
        ↥((fun p : Circle × Circle => cliffordMap p.1 p.2) '' {p | p.1 = 1})ᶜ) ∧
      Nonempty (SeifertFibration
        ↥((fun p : Circle × Circle => cliffordMap p.1 p.2) '' {p | p.2 = 1})ᶜ) := by
  have hr : cliffordRadius ^ 2 < 1 := by rw [cliffordRadius_sq]; norm_num
  have h1 : (fun p : Circle × Circle => cliffordMap p.1 p.2) '' {p | p.1 = 1} =
      {x | x.1 0 = cliffordRadius ∧ x.1 1 = 0} := by
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, hu, rfl⟩
      obtain rfl : u = 1 := hu
      simp [cliffordMap]
    · rintro ⟨h0, h1⟩
      obtain ⟨u, v, rfl⟩ := exists_cliffordMap_eq x (by
        have hx := sum_sq_apply_sphere x
        rw [h0, h1, cliffordRadius_sq] at hx ⊢
        linarith)
      refine ⟨(u, v), Circle.ext (Complex.ext ?_ ?_), rfl⟩
      · exact mul_left_cancel₀ cliffordRadius_pos.ne' (by simpa [cliffordMap] using h0)
      · exact mul_left_cancel₀ cliffordRadius_pos.ne' (by simpa [cliffordMap] using h1)
  have h2 : (fun p : Circle × Circle => cliffordMap p.1 p.2) '' {p | p.2 = 1} =
      {x | x.1 2 = cliffordRadius ∧ x.1 3 = 0} := by
    ext x
    constructor
    · rintro ⟨⟨u, v⟩, hv, rfl⟩
      obtain rfl : v = 1 := hv
      simp [cliffordMap]
    · rintro ⟨h2, h3⟩
      obtain ⟨u, v, rfl⟩ := exists_cliffordMap_eq x (by
        have hx := sum_sq_apply_sphere x
        rw [h2, h3, cliffordRadius_sq] at hx ⊢
        linarith)
      refine ⟨(u, v), Circle.ext (Complex.ext ?_ ?_), rfl⟩
      · exact mul_left_cancel₀ cliffordRadius_pos.ne' (by simpa [cliffordMap] using h2)
      · exact mul_left_cancel₀ cliffordRadius_pos.ne' (by simpa [cliffordMap] using h3)
  exact ⟨h1 ▸ nonempty_seifertFibration_compl_setOf_coord_eq (by decide) hr,
    h2 ▸ nonempty_seifertFibration_compl_setOf_coord_eq (by decide) hr⟩

/-! ### Curves that bound a disc on the torus -/

/-- A shear of `ℂ × ℝ` along the last factor that moves the plane onto the graph of a bounded
function, tapered off at a large height: a continuous bijection. -/
theorem exists_bijective_shear {δ : ℂ → ℝ} (hδ : Continuous δ) {S C : ℝ} (hC : 0 < C)
    (hb : ∀ v, |δ v| ≤ C) (hout : ∀ v, S < ‖v‖ → δ v = 0) :
    ∃ g : ℂ × ℝ → ℂ × ℝ, Continuous g ∧ Bijective g ∧
      (∃ A, IsCompact A ∧ ∀ e ∉ A, g e = e) ∧ ∀ v, g (v, 0) = (v, δ v) := by
  set τ : ℝ → ℝ := fun s => max 0 (1 - |s| / (2 * C)) with hτ
  have hlip : ∀ s t, |τ s - τ t| ≤ |s - t| / (2 * C) := by
    intro s t
    calc |τ s - τ t| = |max (1 - |s| / (2 * C)) 0 - max (1 - |t| / (2 * C)) 0| := by
          simp only [hτ, max_comm (0 : ℝ)]
      _ ≤ |(1 - |s| / (2 * C)) - (1 - |t| / (2 * C))| := abs_max_sub_max_le_abs _ _ _
      _ ≤ |s - t| / (2 * C) := by
        rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_pos (by positivity : 0 < 2 * C),
          abs_sub_comm s]
        exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub t s) (by positivity)
  have hτ0 : ∀ s, 2 * C ≤ |s| → τ s = 0 := fun s hs =>
    max_eq_left (sub_nonpos.2 ((one_le_div (by positivity)).2 hs))
  refine ⟨fun e => (e.1, e.2 + τ e.2 * δ e.1), by fun_prop, ⟨?_, ?_⟩, ?_, fun v => ?_⟩
  · rintro ⟨v, s⟩ ⟨w, t⟩ hst
    obtain ⟨rfl, hst⟩ := Prod.mk.inj hst
    refine Prod.ext rfl ?_
    have he : s - t = (τ t - τ s) * δ v := by linarith
    have hle : |s - t| ≤ |s - t| / (2 * C) * C := by
      calc |s - t| = |τ t - τ s| * |δ v| := by rw [he, abs_mul]
        _ ≤ |s - t| / (2 * C) * C :=
          mul_le_mul (by rw [abs_sub_comm]; exact hlip s t) (hb v) (abs_nonneg _) (by positivity)
    have hhalf : |s - t| / (2 * C) * C = |s - t| / 2 := by field_simp
    have h0 : |s - t| = 0 := le_antisymm (by linarith [hhalf ▸ hle]) (abs_nonneg _)
    exact sub_eq_zero.1 (abs_eq_zero.1 h0)
  · rintro ⟨v, t⟩
    by_cases ht : 2 * C ≤ |t|
    · exact ⟨(v, t), by simp [hτ0 t ht]⟩
    have ht' := abs_lt.1 (not_le.1 ht)
    have e1 : τ (-(2 * C)) = 0 := hτ0 _ (by rw [abs_neg]; exact le_abs_self _)
    have e2 : τ (2 * C) = 0 := hτ0 _ (le_abs_self _)
    have hc : ContinuousOn (fun s => s + τ s * δ v) (Icc (-(2 * C)) (2 * C)) := by fun_prop
    obtain ⟨s, -, hs⟩ := intermediate_value_Icc (by linarith) hc
      (show t ∈ Icc (-(2 * C) + τ (-(2 * C)) * δ v) (2 * C + τ (2 * C) * δ v) by
        rw [e1, e2]
        exact ⟨by linarith, by linarith⟩)
    exact ⟨(v, s), Prod.ext rfl hs⟩
  · refine ⟨closedBall 0 S ×ˢ Icc (-(2 * C)) (2 * C),
      (isCompact_closedBall _ _).prod isCompact_Icc, fun e he => Prod.ext rfl ?_⟩
    rw [mem_prod, not_and_or] at he
    rcases he with he | he
    · simp [hout e.1 (by simpa [mem_closedBall_zero_iff] using he)]
    · simp [hτ0 e.2 (not_lt.1 fun hlt => he ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩)]
  · simp [hτ]

/-- An isotopy of the plane with compact support, tapered off in a third coordinate, gives a
continuous bijection of `ℂ × ℝ` that agrees with its last map on the plane. -/
theorem exists_bijective_taper {K : unitInterval → ℂ ≃ₜ ℂ}
    (hK : Continuous fun p : unitInterval × ℂ => K p.1 p.2) (h0 : K 0 = Homeomorph.refl ℂ)
    {A : Set ℂ} (hA : IsCompact A) (hfix : ∀ t z, z ∉ A → K t z = z) :
    ∃ g : ℂ × ℝ → ℂ × ℝ, Continuous g ∧ Bijective g ∧
      (∃ A, IsCompact A ∧ ∀ e ∉ A, g e = e) ∧ ∀ v, g (v, 0) = (K 1 v, 0) := by
  set lam : ℝ → unitInterval := fun s => projIcc 0 1 zero_le_one (1 - |s|) with hlam
  have hlamc : Continuous lam := continuous_projIcc.comp (by fun_prop)
  refine ⟨fun e => (K (lam e.2) e.1, e.2),
    (hK.comp ((hlamc.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd,
    ⟨?_, ?_⟩, ?_, fun v => ?_⟩
  · rintro ⟨v, s⟩ ⟨w, t⟩ hst
    obtain ⟨hv, rfl⟩ := Prod.mk.inj hst
    exact Prod.ext ((K _).injective hv) rfl
  · exact fun e => ⟨((K (lam e.2)).symm e.1, e.2), by simp⟩
  · refine ⟨A ×ˢ Icc (-1) 1, hA.prod isCompact_Icc, fun e he => Prod.ext ?_ rfl⟩
    rw [mem_prod, not_and_or] at he
    rcases he with he | he
    · exact hfix _ _ he
    · have h1 : 1 - |e.2| ≤ 0 :=
        sub_nonpos.2 (not_lt.1 fun hlt => he ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩)
      simp [hlam, projIcc_of_le_left zero_le_one h1, h0]
  · simp [hlam]

/-- A simple closed curve on the Clifford torus inside the hemisphere where the sum of the real
parts of the two angles is positive has a complement that admits a Seifert fibration. -/
theorem nonempty_seifertFibration_compl_of_re_add_re_pos {γ : Circle → Circle × Circle}
    (hγ : Continuous γ) (hinj : Injective γ)
    (hpos : ∀ ζ, 0 < ((γ ζ).1 : ℂ).re + ((γ ζ).2 : ℂ).re) :
    Nonempty (SeifertFibration
      ↥((fun p : Circle × Circle => cliffordMap p.1 p.2) '' range γ)ᶜ) := by
  set T := tilt (-(Real.pi / 4)) with hT
  set y : Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun ζ => T (cliffordMap (γ ζ).1 (γ ζ).2) with hy
  have hyc : Continuous y := T.continuous.comp (continuous_cliffordMap.comp hγ)
  have hyinj : Injective y := fun a b hab => hinj
    (Prod.ext (cliffordMap_injective (T.injective hab)).1
      (cliffordMap_injective (T.injective hab)).2)
  -- the chart of the hemisphere
  let L : ℂ × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun e => !₂[e.1.re, e.2, e.1.im]
      invFun := fun u => (⟨u 0, u 2⟩, u 1)
      left_inv := fun e => by simp
      right_inv := fun u => by ext i; fin_cases i <;> simp
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> simp <;> fun_prop)
      continuous_invFun := (Complex.equivRealProdCLM.symm.continuous.comp
        ((by fun_prop : Continuous fun u : EuclideanSpace ℝ (Fin 3) => (u 0, u 2)))).prodMk
          (by fun_prop) }
  have hL : ∀ e, L e = !₂[e.1.re, e.2, e.1.im] := fun _ => rfl
  set j : ℂ × ℝ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    fun e => Manifold.gnomonicChart.symm (L e) with hj
  have hjo : IsOpenEmbedding j :=
    (Manifold.gnomonicChart.symm.isOpenEmbedding Manifold.gnomonicChart_target).comp
      L.isOpenEmbedding
  -- the curve is a graph over a Jordan curve of the plane
  set w : Circle → ℂ := fun ζ => ⟨(y ζ).1 1 / (y ζ).1 0, (y ζ).1 3 / (y ζ).1 0⟩ with hw
  have hy0 : ∀ ζ, 0 < (y ζ).1 0 := by
    intro ζ
    have := mul_pos (mul_pos (by positivity : (0 : ℝ) < √2 / 2) cliffordRadius_pos) (hpos ζ)
    simp only [hy, hT, tilt, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, tiltFun, cliffordMap,
      sphereMk_apply_zero, sphereMk_apply_two, Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four,
      Real.sin_pi_div_four]
    linarith
  have hquad : ∀ ζ, (y ζ).1 2 * (y ζ).1 0 + (y ζ).1 3 * (y ζ).1 1 = 0 := by
    intro ζ
    have hu := circle_re_sq_add_im_sq (γ ζ).1
    have hv := circle_re_sq_add_im_sq (γ ζ).2
    simp only [hy, hT, tilt, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, tiltFun, cliffordMap,
      sphereMk_apply_zero, sphereMk_apply_one, sphereMk_apply_two, sphereMk_apply_three,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_four, Real.sin_pi_div_four]
    linear_combination (√2 / 2) ^ 2 * cliffordRadius ^ 2 * (hv - hu)
  have hyj : ∀ ζ, j (w ζ, -((w ζ).re * (w ζ).im)) = y ζ := by
    intro ζ
    have h2 : (y ζ).1 2 / (y ζ).1 0 = -((w ζ).re * (w ζ).im) := by
      simp only [hw]
      field_simp [(hy0 ζ).ne']
      linear_combination hquad ζ
    have hchart : Manifold.gnomonicChart (y ζ) = L (w ζ, -((w ζ).re * (w ζ).im)) := by
      rw [Manifold.gnomonicChart_apply, ← h2]
      ext i
      fin_cases i <;> simp [Manifold.gnomonicFun, hL, hw, div_eq_inv_mul]
    show Manifold.gnomonicChart.symm _ = _
    rw [← hchart]
    exact Manifold.gnomonicChart.left_inv (by simpa using hy0 ζ)
  have hwc : Continuous w := by
    have hci : ∀ i, Continuous fun ζ => (y ζ).1 i := fun i => (continuous_apply_sphere i).comp hyc
    exact Complex.equivRealProdCLM.symm.continuous.comp
      (((hci 1).div (hci 0) fun ζ => (hy0 ζ).ne').prodMk
        ((hci 3).div (hci 0) fun ζ => (hy0 ζ).ne'))
  have hwinj : Injective w := fun a b hab => hyinj (by rw [← hyj a, ← hyj b, hab])
  -- a large disc around the plane curve
  obtain ⟨R, hR⟩ := (isCompact_range hwc).isBounded.subset_ball_lt 0 0
  obtain ⟨hR0, hwR⟩ := hR
  -- flattening the graph
  set δ : ℂ → ℝ := fun v => -(v.re * v.im) * max 0 (min 1 (R + 1 - ‖v‖)) with hδ
  have hb : ∀ v, |δ v| ≤ (R + 1) ^ 2 := by
    intro v
    by_cases hv : R + 1 < ‖v‖
    · have : max 0 (min 1 (R + 1 - ‖v‖)) = 0 :=
        max_eq_left ((min_le_right _ _).trans (by linarith))
      simp only [hδ, this, mul_zero, abs_zero]
      positivity
    · simp only [hδ, abs_mul, abs_neg]
      rw [abs_of_nonneg (le_max_left (0 : ℝ) (min 1 (R + 1 - ‖v‖)))]
      calc |v.re| * |v.im| * max 0 (min 1 (R + 1 - ‖v‖))
          ≤ (R + 1) * (R + 1) * 1 := by
            refine mul_le_mul (mul_le_mul ((Complex.abs_re_le_norm v).trans (by linarith))
              ((Complex.abs_im_le_norm v).trans (by linarith)) (abs_nonneg _) (by linarith))
              (max_le zero_le_one (min_le_left _ _)) (le_max_left _ _) (by positivity)
        _ = (R + 1) ^ 2 := by ring
  have hout : ∀ v, R + 1 < ‖v‖ → δ v = 0 := by
    intro v hv
    have h0 : max 0 (min 1 (R + 1 - ‖v‖)) = 0 :=
      max_eq_left ((min_le_right _ _).trans (by linarith))
    simp only [hδ, h0, mul_zero]
  obtain ⟨g₁, hg₁c, hg₁b, ⟨A₁, hA₁, hA₁'⟩, hg₁⟩ :=
    exists_bijective_shear (by fun_prop : Continuous δ) (by positivity) hb hout
  obtain ⟨f₁, hf₁⟩ := exists_homeomorph_extend hjo hg₁c hg₁b hA₁ hA₁'
  -- rounding the plane curve
  have hJ : Jordan.IsJordanCurve (range w) := ⟨w, hwc, hwinj, rfl⟩
  obtain ⟨K, hKc, hK0, hK1, A₂, hA₂, -, hfix⟩ := Jordan.isotopicIn_of_subset_inside hJ
    (Jordan.isJordanCurve_sphere hR0) (Jordan.inside_sphere hR0 ▸ hwR) isOpen_univ (subset_univ _)
  obtain ⟨g₂, hg₂c, hg₂b, ⟨A, hA, hA'⟩, hg₂⟩ := exists_bijective_taper hKc hK0 hA₂ hfix
  obtain ⟨f₂, hf₂⟩ := exists_homeomorph_extend hjo hg₂c hg₂b hA hA'
  have hδw : ∀ ζ, δ (w ζ) = -((w ζ).re * (w ζ).im) := by
    intro ζ
    have : ‖w ζ‖ < R := mem_ball_zero_iff.1 (hwR (mem_range_self ζ))
    simp [hδ, min_eq_left (by linarith : (1 : ℝ) ≤ R + 1 - ‖w ζ‖)]
  have hstep : f₁ '' (f₂ '' ((fun v => j (v, 0)) '' sphere (0 : ℂ) R)) = range y := by
    rw [image_image, image_image]
    calc (fun v => f₁ (f₂ (j (v, 0)))) '' sphere (0 : ℂ) R
        = (fun v => f₁ (j (v, 0))) '' (K 1 '' sphere (0 : ℂ) R) := by
          rw [image_image]
          exact image_congr fun v _ => by rw [hf₂, hg₂]
      _ = range y := by
          rw [hK1, ← range_comp]
          congr 1
          funext ζ
          show f₁ (j (w ζ, 0)) = y ζ
          rw [hf₁, hg₁, hδw, hyj]
  -- the flat circle is round
  have hc : ((√(1 + R ^ 2))⁻¹) ^ 2 < 1 := by
    rw [inv_pow, Real.sq_sqrt (by positivity)]
    exact inv_lt_one_of_one_lt₀ (by nlinarith)
  have hround : (fun v => j (v, 0)) '' sphere (0 : ℂ) R =
      {x | x.1 0 = (√(1 + R ^ 2))⁻¹ ∧ x.1 2 = 0} := by
    have hn : ∀ e : ℂ × ℝ, ‖L e‖ ^ 2 = ‖e.1‖ ^ 2 + e.2 ^ 2 := by
      intro e
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Complex.sq_norm,
        Complex.normSq_apply]
      simp [hL]
      ring
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hnv : ‖L (v, 0)‖ ^ 2 = R ^ 2 := by
        rw [hn, mem_sphere_zero_iff_norm.1 hv]
        ring
      refine ⟨?_, ?_⟩
      · simp [hj, Manifold.coe_gnomonicChart_symm, Manifold.gnomonicInvFun_apply_zero, hnv]
      · simp [hj, Manifold.coe_gnomonicChart_symm, Manifold.gnomonicInvFun_apply_two, hL]
    · rintro ⟨h0, h2⟩
      have hx0 : 0 < x.1 0 := h0 ▸ by positivity
      have hx := sum_sq_apply_sphere x
      refine ⟨⟨x.1 1 / x.1 0, x.1 3 / x.1 0⟩, ?_, ?_⟩
      · rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) hR0.le, Complex.sq_norm,
          Complex.normSq_mk]
        have hsq : x.1 0 ^ 2 * (1 + R ^ 2) = 1 := by
          rw [h0, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
        field_simp
        rw [h2] at hx
        linear_combination hx - hsq
      · have hchart : Manifold.gnomonicChart x =
            L (⟨x.1 1 / x.1 0, x.1 3 / x.1 0⟩, 0) := by
          rw [Manifold.gnomonicChart_apply]
          ext i
          fin_cases i <;> simp [Manifold.gnomonicFun, hL, h2, div_eq_inv_mul]
        show Manifold.gnomonicChart.symm _ = _
        rw [← hchart]
        exact Manifold.gnomonicChart.left_inv (by simpa using hx0)
  have h := nonempty_seifertFibration_compl_setOf_coord_eq (show (0 : Fin 4) ≠ 2 by decide) hc
  rw [← hround, ← nonempty_seifertFibration_compl_image_iff f₂,
    ← nonempty_seifertFibration_compl_image_iff f₁, hstep] at h
  have hTy : T '' ((fun p : Circle × Circle => cliffordMap p.1 p.2) '' range γ) = range y := by
    rw [← range_comp, ← range_comp]
    rfl
  rw [← hTy] at h
  exact (nonempty_seifertFibration_compl_image_iff T _).1 h

/-- The complement in the 3-sphere of a simple closed curve of the Clifford torus that is
null-homotopic on the torus admits a Seifert fibration. -/
theorem nonempty_seifertFibration_compl_of_nullhomotopic {γ : C(Circle, Circle × Circle)}
    (hγ : IsEmbedding γ) (hnull : γ.Nullhomotopic) :
    Nonempty (SeifertFibration
      ↥((fun p : Circle × Circle => cliffordMap p.1 p.2) '' range γ)ᶜ) := by
  obtain ⟨⟨a, b⟩, hx₀⟩ := Surface.TorusEven.exists_isotopic_subset_of_boundsDisk
    (Surface.IsContractibleCurve.boundsDisk_torus ⟨γ, hγ, rfl, hnull⟩)
  obtain ⟨s, rfl⟩ := Circle.exp_surjective a
  obtain ⟨t, rfl⟩ := Circle.exp_surjective b
  -- turning the torus carries the point to `(1, 1)`
  let τ : unitInterval → Circle × Circle ≃ₜ Circle × Circle := fun r =>
    Homeomorph.mulLeft (Circle.exp (-((r : ℝ) * s)), Circle.exp (-((r : ℝ) * t)))
  have hτc : Continuous fun p : unitInterval × (Circle × Circle) => τ p.1 p.2 := by
    show Continuous fun p : unitInterval × (Circle × Circle) =>
      (Circle.exp (-((p.1 : ℝ) * s)), Circle.exp (-((p.1 : ℝ) * t))) * p.2
    fun_prop
  have hτ0 : τ 0 = Homeomorph.refl _ := by
    ext p <;> simp [τ]
  set U : Set (Circle × Circle) := {p | 0 < (p.1 : ℂ).re + (p.2 : ℂ).re}
  have hU : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  obtain ⟨β, hβ, hβU⟩ := hx₀ (τ 1 ⁻¹' U) ((hU.preimage (τ 1).continuous).mem_nhds (by
    show 0 < (((τ 1) (Circle.exp s, Circle.exp t)).1 : ℂ).re +
      (((τ 1) (Circle.exp s, Circle.exp t)).2 : ℂ).re
    simp [τ]))
  have hiso : AmbientIsotopic (range γ) (τ 1 '' β) :=
    hβ.ambientIsotopic.trans (AmbientIsotopic.of_family τ hτc hτ0 β)
  obtain ⟨e, he⟩ := hiso.exists_homeomorph
  have hrange : τ 1 '' β = range (e ∘ γ) := by rw [range_comp, he]
  rw [nonempty_seifertFibration_compl_cliffordMap_iff hiso, hrange]
  refine nonempty_seifertFibration_compl_of_re_add_re_pos (e.continuous.comp γ.continuous)
    (e.injective.comp hγ.injective) fun ζ => ?_
  obtain ⟨p, hp, hpe⟩ : e (γ ζ) ∈ τ 1 '' β := hrange ▸ mem_range_self ζ
  show 0 < (((e (γ ζ)).1 : Circle) : ℂ).re + (((e (γ ζ)).2 : Circle) : ℂ).re
  rw [← hpe]
  exact hβU hp

end Manifold3
