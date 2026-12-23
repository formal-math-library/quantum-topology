/-
A collar of a vertical annulus in the boundary of a fibred solid torus.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Annulus.OrbitCoord
import Canon.Lemmas.Port.Topology.CircleInjective
import Mathlib.Topology.Homotopy.Lifting

/-!
# A collar of a vertical annulus in the model

An annulus in the boundary of the fibred solid torus whose circles are fibres has a collar whose
circles are fibres, open off its top, in which the lines over the rims lie in the boundary.

Route: the orbit invariant and the distance from the boundary are coordinates on the space of
fibres near the boundary; there the collar is a square bent onto a half disc along its bottom.

## Main results

* `Manifold3.SeifertIsotopy.exists_eq_of_fibred`
* `Manifold3.SeifertIsotopy.exists_modelCollar`
-/

noncomputable section

open Set Function Topology Metric Real
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- An injective loop in a fibre of the model is the whole fibre. -/
theorem exists_eq_of_fibred {p q : ℤ} (hpq : IsCoprime p q)
    {l : Circle → closedBall (0 : ℂ) 1 × Circle} (hl : Continuous l) (hli : Injective l)
    (hrel : ∀ z, fibredSolidTorus p q (l 1) (l z)) {y : closedBall (0 : ℂ) 1 × Circle}
    (hy : fibredSolidTorus p q (l 1) y) : ∃ z, l z = y := by
  obtain ⟨m, n, hmn⟩ := hpq
  by_cases h0 : ((l 1).1 : ℂ) = 0
  · have h1 : ∀ x, fibredSolidTorus p q (l 1) x → (x.1 : ℂ) = 0 := fun x ⟨θ, e, _⟩ => by
      rw [e, h0, mul_zero]
    obtain ⟨z, hz⟩ := Port.surjective_of_injective_circle
      (continuous_snd.comp hl : Continuous fun z => (l z).2) (fun a b hab => hli
        (Prod.ext (Subtype.ext ((h1 _ (hrel a)).trans (h1 _ (hrel b)).symm)) hab)) y.2
    exact ⟨z, Prod.ext (Subtype.ext ((h1 _ (hrel z)).trans (h1 _ hy).symm)) hz⟩
  · choose θ hθ1 hθ2 using hrel
    -- the parameter of a point of the fibre is a function of the point
    have hval : ∀ z, θ z = (Jordan.dir (l z).1 / Jordan.dir (l 1).1) ^ m *
        ((l z).2 / (l 1).2) ^ n := fun z => by
      have hd : Jordan.dir (l z).1 = θ z ^ p * Jordan.dir (l 1).1 := by
        have h := Jordan.dir_ofReal_mul (norm_pos_iff.2 h0) (θ z ^ p * Jordan.dir (l 1).1)
        rw [Circle.coe_mul, mul_left_comm, Jordan.norm_mul_dir h0, ← hθ1 z] at h
        exact h
      rw [hd, hθ2 z, mul_div_cancel_right, mul_div_cancel_right, ← zpow_mul, ← zpow_mul,
        ← zpow_add, show p * m + q * n = 1 by linarith, zpow_one]
    have hne : ∀ z, ((l z).1 : ℂ) ≠ 0 := fun z => by
      rw [hθ1 z]
      exact mul_ne_zero (Circle.coe_ne_zero _) h0
    have hθc : Continuous θ := by
      rw [funext hval]
      have hd : Continuous fun z => Jordan.dir (l z).1 :=
        Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun z => hne z
      fun_prop
    have hθi : Injective θ := fun a b hab => hli (Prod.ext
      (Subtype.ext (by rw [hθ1 a, hθ1 b, hab])) (by rw [hθ2 a, hθ2 b, hab]))
    obtain ⟨η, e1, e2⟩ := hy
    obtain ⟨z, hz⟩ := Port.surjective_of_injective_circle hθc hθi η
    exact ⟨z, Prod.ext (Subtype.ext (by rw [hθ1 z, hz, e1])) (by rw [hθ2 z, hz, e2])⟩

/-- The bent square: the bottom stays and the sides lie along the axis. -/
private theorem bend_injective {u u' t t' : ℝ} (hu : u ∈ Icc (-1 : ℝ) 1)
    (hu' : u' ∈ Icc (-1 : ℝ) 1)
    (ht : 0 ≤ t) (ht' : 0 ≤ t') (hX : u * (1 + t) = u' * (1 + t'))
    (hY : t * (1 - u ^ 2) = t' * (1 - u' ^ 2)) : u = u' ∧ t = t' := by
  obtain ⟨h1, h2⟩ := hu
  obtain ⟨h1', h2'⟩ := hu'
  -- the sign of `u` is that of the first coordinate, and along it the two coordinates determine `u`
  have key : ∀ {a b s s' : ℝ}, 0 ≤ a → a < b → b ≤ 1 → 0 ≤ s → 0 ≤ s' →
      a * (1 + s) = b * (1 + s') → s * (1 - a ^ 2) ≠ s' * (1 - b ^ 2) := by
    intro a b s s' ha hab hb hs hs' hX hY
    have hlt : s' < s := by
      by_contra hc
      nlinarith [mul_le_mul_of_nonneg_left (not_lt.1 hc) ha,
        mul_lt_mul_of_pos_right hab (show 0 < 1 + s' by linarith)]
    have hab2 : 1 - b ^ 2 ≤ 1 - a ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hab2 hs',
      mul_lt_mul_of_pos_right hlt (show 0 < 1 - a ^ 2 by nlinarith)]
  have hne : ∀ {a b s s' : ℝ}, -1 ≤ a → a < b → b ≤ 1 → 0 ≤ s → 0 ≤ s' →
      a * (1 + s) = b * (1 + s') → s * (1 - a ^ 2) ≠ s' * (1 - b ^ 2) := by
    intro a b s s' ha hab hb hs hs' hX hY
    rcases le_or_gt 0 a with hp | hp
    · exact key hp hab hb hs hs' hX hY
    rcases le_or_gt b 0 with hp' | hp'
    · exact key (neg_nonneg.2 hp') (neg_lt_neg hab) (neg_le.1 ha) hs' hs (by linarith)
        (by rw [neg_sq, neg_sq]; exact hY.symm)
    · nlinarith [mul_neg_of_neg_of_pos hp (show 0 < 1 + s by linarith),
        mul_pos hp' (show 0 < 1 + s' by linarith)]
  rcases lt_trichotomy u u' with h | h | h
  · exact absurd hY (hne h1 h h2' ht ht' hX)
  · subst h
    refine ⟨rfl, ?_⟩
    rcases eq_or_ne u 0 with rfl | h0
    · simpa using hY
    · linarith [mul_left_cancel₀ h0 hX]
  · exact absurd hY.symm (hne h1' h h2 ht' ht hX.symm)

/-- The bent square off its top covers the open half of the parabolic cap. -/
private theorem exists_bend_eq {X Y : ℝ} (hX : |X| < 2) (hY : 0 ≤ Y) (hXY : Y < 1 - X ^ 2 / 4) :
    ∃ u ∈ Icc (-1 : ℝ) 1, ∃ t ∈ Ico (0 : ℝ) 1, u * (1 + t) = X ∧ t * (1 - u ^ 2) = Y := by
  obtain ⟨hX1, hX2⟩ := abs_lt.1 hX
  rcases hY.eq_or_lt with rfl | hY
  · rcases le_or_gt |X| 1 with h | h
    · exact ⟨X, abs_le.1 h, 0, ⟨le_rfl, one_pos⟩, by ring, by ring⟩
    · rcases le_total 0 X with hp | hp
      · rw [abs_of_nonneg hp] at h
        exact ⟨1, ⟨by norm_num, le_rfl⟩, X - 1, ⟨by linarith, by linarith⟩, by ring, by ring⟩
      · rw [abs_of_nonpos hp] at h
        exact ⟨-1, ⟨le_rfl, by norm_num⟩, -X - 1, ⟨by linarith, by linarith⟩, by ring, by ring⟩
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (show (-1 : ℝ) ≤ 1 by norm_num)
    (f := fun u => u * (1 - u ^ 2 + Y) - X * (1 - u ^ 2)) (by fun_prop)
    (show (0 : ℝ) ∈ Icc _ _ by constructor <;> nlinarith)
  simp only at hu0
  have hu2 : 0 < 1 - u ^ 2 := by
    by_contra hne
    have hsq : u ^ 2 = 1 := by nlinarith [hu.1, hu.2]
    rw [hsq] at hu0
    have : u * Y = 0 := by linarith
    rcases mul_eq_zero.1 this with e | e
    · rw [e] at hsq; norm_num at hsq
    · linarith
  refine ⟨u, hu, Y / (1 - u ^ 2), ⟨by positivity, ?_⟩, ?_, div_mul_cancel₀ _ hu2.ne'⟩
  · by_contra ht
    set t := Y / (1 - u ^ 2) with ht'
    have hYt : Y = t * (1 - u ^ 2) := (div_mul_cancel₀ _ hu2.ne').symm
    have hXt : X = u * (1 + t) := by
      refine mul_right_cancel₀ hu2.ne' ?_
      rw [hYt] at hu0
      linarith
    rw [hXt, hYt] at hXY
    nlinarith [mul_nonneg (sub_nonneg.2 (not_lt.1 ht)) hu2.le,
      mul_nonneg (sq_nonneg u) (mul_nonneg (sub_nonneg.2 (not_lt.1 ht))
        (show (0 : ℝ) ≤ 3 + t by linarith [not_lt.1 ht]))]
  · field_simp
    linarith

/-- An injective path in the circle is the restriction of an angle function on the line that is
open and does not repeat a point of the circle on `[-2, 2]`. -/
theorem exists_angle (g : C(I, Circle)) (hgi : Injective g) :
    ∃ α : ℝ → ℝ, Continuous α ∧ IsOpenMap α ∧ (∀ r : I, Circle.exp (α (2 * r - 1)) = g r) ∧
      ∀ x y : ℝ, |x| ≤ 2 → |y| ≤ 2 → Circle.exp (α x) = Circle.exp (α y) → x = y := by
  have hπ := Real.pi_pos
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (g 0)
  let L := Circle.isCoveringMap_exp.liftPath g e₀ he₀.symm
  have hL : ∀ r, Circle.exp (L r) = g r := fun r =>
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts g e₀ he₀.symm) r
  have hLi : Injective L := fun r r' h => hgi (by
    show g r = g r'
    rw [← hL, ← hL, h])
  set D : ℝ := L 1 - L 0 with hD
  have hD2 : |D| < 2 * π := by
    by_contra hge
    rw [not_lt, le_abs] at hge
    have hmem : L 0 + 2 * π ∈ uIcc (L 0) (L 1) ∨ L 0 - 2 * π ∈ uIcc (L 0) (L 1) := by
      rcases hge with hge | hge
      · exact Or.inl (Icc_subset_uIcc ⟨by linarith, by linarith⟩)
      · exact Or.inr (Icc_subset_uIcc' ⟨by linarith, by linarith⟩)
    have himg : uIcc (L 0) (L 1) ⊆ range L :=
      (isPreconnected_range L.continuous).ordConnected.uIcc_subset (mem_range_self _)
        (mem_range_self _)
    rcases hmem with hm | hm <;> obtain ⟨r, hr⟩ := himg hm <;>
      obtain rfl : r = 0 := hgi (by
        show g r = g 0
        rw [← hL, ← hL, hr]
        first
        | rw [Circle.exp_add, Circle.exp_two_pi, mul_one]
        | rw [Circle.exp_sub, Circle.exp_two_pi, div_one]) <;>
      linarith
  obtain ⟨sg, hsg, hsgL⟩ : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ StrictMono fun r => s * L r := by
    rcases L.continuous.strictMono_of_inj_boundedOrder' hLi with h | h
    · exact ⟨1, Or.inl rfl, fun a b hab => by simpa using h hab⟩
    · exact ⟨-1, Or.inr rfl, fun a b hab => by simpa using h hab⟩
  set δ : ℝ := (2 * π * sg - D) / 3 with hδ
  have hsgD : 0 ≤ sg * D := by
    have := hsgL.monotone (show (0 : I) ≤ 1 from zero_le_one)
    rw [hD, mul_sub]
    linarith
  have hsg2 : sg * sg = 1 := by rcases hsg with rfl | rfl <;> norm_num
  have hsgδ : 0 < sg * δ := by
    rw [hδ]
    rcases hsg with rfl | rfl <;> linarith [abs_lt.1 hD2]
  let cl : ℝ → ℝ := fun X => max (-1) (min 1 X)
  let rr : ℝ → I := fun X => projIcc 0 1 zero_le_one ((X + 1) / 2)
  let α : ℝ → ℝ := fun X => L (rr X) + δ * (X - cl X)
  have hαc : Continuous α := by fun_prop
  have hαm : StrictMono fun X => sg * α X := fun x y hxy => by
    have hr : rr x ≤ rr y := monotone_projIcc _ (by linarith)
    have hcl : cl x ≤ cl y ∧ x - cl x ≤ y - cl y := by
      simp only [cl]
      constructor
      · exact max_le_max le_rfl (min_le_min le_rfl hxy.le)
      · rcases le_total x (-1) with h1 | h1 <;> rcases le_total 1 x with h2 | h2 <;>
          rcases le_total y (-1) with h3 | h3 <;> rcases le_total 1 y with h4 | h4 <;>
          simp [max_def, min_def] <;> split_ifs <;> linarith
    show sg * (L (rr x) + δ * (x - cl x)) < sg * (L (rr y) + δ * (y - cl y))
    have h1 : sg * L (rr x) ≤ sg * L (rr y) := hsgL.monotone hr
    rcases hr.lt_or_eq with hlt | heq
    · have : sg * L (rr x) < sg * L (rr y) := hsgL hlt
      nlinarith [mul_le_mul_of_nonneg_left hcl.2 hsgδ.le]
    · have hc : cl x = cl y := by
        have e : ∀ X, cl X = 2 * (rr X : ℝ) - 1 := fun X => by
          simp only [cl, rr, coe_projIcc]
          rcases le_total X (-1) with h1 | h1 <;> rcases le_total 1 X with h2 | h2 <;>
            simp [max_def, min_def] <;> split_ifs <;> linarith
        rw [e, e, heq]
      rw [heq, hc]
      nlinarith [mul_lt_mul_of_pos_left (show x - cl y < y - cl y by linarith) hsgδ]
  have hαs : Surjective α := fun v => by
    have key : ∀ X, 1 ≤ |X| → sg * α X = sg * L (rr X) + sg * δ * (X - cl X) := fun X _ => by
      simp only [α]
      ring
    obtain ⟨N, hN, hlo, hhi⟩ : ∃ N : ℝ, 1 ≤ N ∧ sg * α (-N) ≤ sg * v ∧ sg * v ≤ sg * α N := by
      refine ⟨1 + (|sg * v| + |sg * L 0| + |sg * L 1|) / (sg * δ), le_add_of_nonneg_right
        (by positivity), ?_, ?_⟩
      all_goals
        set N := 1 + (|sg * v| + |sg * L 0| + |sg * L 1|) / (sg * δ)
        have hN : 1 ≤ N := le_add_of_nonneg_right (by positivity)
        have hNe : sg * δ * (N - 1) = |sg * v| + |sg * L 0| + |sg * L 1| := by
          simp only [N, add_sub_cancel_left]
          exact mul_div_cancel₀ _ hsgδ.ne'
      · have e1 : rr (-N) = 0 := projIcc_of_le_left _ (by linarith)
        have e2 : cl (-N) = -1 := by simp [cl, hN, min_eq_right (by linarith : -N ≤ 1)]
        rw [key _ (by rw [abs_neg, abs_of_pos (by linarith)]; exact hN), e1, e2]
        linarith [neg_abs_le (sg * v), le_abs_self (sg * L 0), abs_nonneg (sg * L 1)]
      · have e1 : rr N = 1 := projIcc_of_right_le _ (by linarith)
        have e2 : cl N = 1 := by simp [cl, hN]
        rw [key _ (by rw [abs_of_pos (by linarith)]; exact hN), e1, e2]
        linarith [le_abs_self (sg * v), neg_abs_le (sg * L 1), abs_nonneg (sg * L 0)]
    obtain ⟨X, -, hX⟩ := intermediate_value_Icc (show -N ≤ N by linarith)
      (hαc.const_smul sg |>.continuousOn) ⟨hlo, hhi⟩
    exact ⟨X, mul_left_cancel₀ (by rintro rfl; simp at hsg2) hX⟩
  have hαi : Injective α := fun x y h => hαm.injective (congrArg (sg * ·) h)
  have hαopen : IsOpenMap α := by
    let e : ℝ ≃o ℝ := hαm.orderIsoOfSurjective _ fun v => by
      obtain ⟨X, hX⟩ := hαs (sg * v)
      exact ⟨X, by simp only [hX, ← mul_assoc, hsg2, one_mul]⟩
    have : α = (fun v => sg * v) ∘ e := funext fun X => by
      show α X = sg * (sg * α X)
      rw [← mul_assoc, hsg2, one_mul]
    rw [this]
    exact (Homeomorph.mulLeft₀ sg (by rintro rfl; simp at hsg2)).isOpenMap.comp
      e.toHomeomorph.isOpenMap
  have hαr : ∀ r : I, Circle.exp (α (2 * r - 1)) = g r := fun r => by
    have e1 : rr (2 * r - 1) = r := by
      simp only [rr]
      rw [show (2 * (r : ℝ) - 1 + 1) / 2 = r by ring, projIcc_val]
    have e2 : cl (2 * r - 1) = 2 * r - 1 := by
      simp only [cl]
      rw [min_eq_right (by linarith [r.2.2]), max_eq_right (by linarith [r.2.1])]
    rw [← hL r]
    simp only [α, e1, e2, sub_self, mul_zero, add_zero]
  have hα2 : ∀ {x y : ℝ}, |x| ≤ 2 → |y| ≤ 2 → Circle.exp (α x) = Circle.exp (α y) → x = y := by
    intro x y hx hy h
    have hb : ∀ z : ℝ, |z| ≤ 2 → sg * α (-2) ≤ sg * α z ∧ sg * α z ≤ sg * α 2 := fun z hz =>
      ⟨hαm.monotone (abs_le.1 hz).1, hαm.monotone (abs_le.1 hz).2⟩
    have hw : sg * α 2 - sg * α (-2) < 2 * π := by
      have e1 : rr 2 = 1 := projIcc_of_right_le _ (by norm_num)
      have e2 : rr (-2) = 0 := projIcc_of_le_left _ (by norm_num)
      have e3 : cl 2 = 1 := by norm_num [cl]
      have e4 : cl (-2) = -1 := by norm_num [cl]
      simp only [α, e1, e2, e3, e4, hδ]
      rcases hsg with rfl | rfl <;> linarith [abs_lt.1 hD2]
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 h
    have hk' : |(k : ℝ)| < 1 := by
      have e : sg * α x - sg * α y = sg * k * (2 * π) := by rw [hk]; ring
      have : |sg * k * (2 * π)| < 1 * (2 * π) := by
        rw [← e, abs_lt]
        constructor <;> linarith [hb x hx, hb y hy]
      rw [abs_mul, abs_mul, abs_of_pos Real.two_pi_pos,
        show |sg| = 1 by rcases hsg with rfl | rfl <;> simp, one_mul] at this
      exact lt_of_mul_lt_mul_right this Real.two_pi_pos.le
    obtain rfl : k = 0 := by
      have : |k| < 1 := by exact_mod_cast hk'
      simpa using this
    exact hαi (by simpa using hk)
  exact ⟨α, hαc, hαopen, hαr, fun x y hx hy => hα2 hx hy⟩

/-- **The collar.** An annulus in the boundary of the model whose circles lie in fibres has a
collar in the model with the same property. -/
theorem exists_modelCollar {p q : ℤ} (hpq : IsCoprime p q) (hq : q ≠ 0)
    (A : C(Circle × I, closedBall (0 : ℂ) 1 × Circle)) (hA : Injective A)
    (hAb : ∀ a, ‖((A a).1 : ℂ)‖ = 1)
    (hAl : ∀ z z' r, fibredSolidTorus p q (A (z, r)) (A (z', r))) :
    ∃ E : (Circle × I) × I → closedBall (0 : ℂ) 1 × Circle, IsEmbedding E ∧
      (∀ a, E (a, 0) = A a) ∧
      (∀ z z' r t, fibredSolidTorus p q (E ((z, r), t)) (E ((z', r), t))) ∧
      (∀ a t, ‖((E (a, t)).1 : ℂ)‖ = 1 ↔ a.2 = 0 ∨ a.2 = 1 ∨ t = 0) ∧
      IsOpen (E '' {x | x.2 ≠ 1}) := by
  classical
  have hpq' := hpq
  obtain ⟨m, n, hmn⟩ := hpq
  have hA0 : ∀ a, ((A a).1 : ℂ) ≠ 0 := fun a => norm_ne_zero_iff.1 (by rw [hAb]; norm_num)
  let inv : Circle × I → Circle := fun a =>
    orbitCoord p q (Jordan.dir (A a).1, (A a).2)
  have hinvc : Continuous inv := by
    have hd : Continuous fun a => Jordan.dir (A a).1 :=
      Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun a => hA0 a
    unfold inv orbitCoord
    fun_prop
  have hinv : ∀ z z' r r', inv (z, r) = inv (z', r') ↔ r = r' := fun z z' r r' => by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hrel : fibredSolidTorus p q (A (1, r)) (A (z', r')) := by
        refine Setoid.trans' _ (hAl 1 z r) ((fibredSolidTorus_iff_orbitCoord hmn (hA0 _)).2 ⟨?_, h⟩)
        rw [hAb, hAb]
      obtain ⟨y, hy⟩ := exists_eq_of_fibred hpq' (l := fun z => A (z, r)) (by fun_prop)
        (fun a b hab => congrArg Prod.fst (hA hab)) (fun z => hAl 1 z r) hrel
      exact congrArg Prod.snd (hA hy)
    · subst h
      exact ((fibredSolidTorus_iff_orbitCoord hmn (hA0 _)).1 (hAl z z' r)).2
  -- a monotone lift of the invariant
  let g : C(I, Circle) := ⟨fun r => inv (1, r), by fun_prop⟩
  obtain ⟨α, hαc, hαopen, hαr, hα2⟩ := exists_angle g fun r r' h => (hinv 1 1 r r').1 h
  -- the collar
  let uu : I → ℝ := fun r => 2 * r - 1
  have huu : ∀ r, uu r ∈ Icc (-1 : ℝ) 1 := fun r =>
    ⟨by show -1 ≤ 2 * (r : ℝ) - 1; linarith [r.2.1], by show 2 * (r : ℝ) - 1 ≤ 1; linarith [r.2.2]⟩
  let XX : (Circle × I) × I → ℝ := fun x => uu x.1.2 * (1 + x.2)
  let YY : (Circle × I) × I → ℝ := fun x => x.2 * (1 - uu x.1.2 ^ 2)
  have hXX : ∀ x, |XX x| ≤ 2 := fun x => by
    rw [abs_le]
    constructor <;> simp only [XX] <;> nlinarith [huu x.1.2 |>.1, huu x.1.2 |>.2, x.2.2.1, x.2.2.2]
  have hYY : ∀ x, 0 ≤ YY x := fun x =>
    mul_nonneg x.2.2.1 (by nlinarith [huu x.1.2 |>.1, huu x.1.2 |>.2])
  let rot : (Circle × I) × I → ℂ := fun x => ((1 / (1 + YY x) : ℝ) : ℂ) *
    (Circle.exp ((α (XX x) - α (uu x.1.2)) / q) * Jordan.dir (A x.1).1 : Circle)
  have hrot : ∀ x, ‖rot x‖ = 1 / (1 + YY x) := fun x => by
    have := hYY x
    simp only [rot]
    rw [norm_mul, Complex.norm_real, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_nonneg]
    positivity
  let E : (Circle × I) × I → closedBall (0 : ℂ) 1 × Circle := fun x =>
    (⟨rot x, mem_closedBall_zero_iff.2 (by
      rw [hrot, div_le_one (by linarith [hYY x])]
      linarith [hYY x])⟩, (A x.1).2)
  have hEpos : ∀ x, 0 < 1 / (1 + YY x) := fun x => div_pos one_pos (by linarith [hYY x])
  have hEn : ∀ x, ‖((E x).1 : ℂ)‖ = 1 / (1 + YY x) := hrot
  have hEne : ∀ x, ((E x).1 : ℂ) ≠ 0 := fun x => norm_ne_zero_iff.1 (by
    rw [hEn]; exact (hEpos x).ne')
  have hEd : ∀ x, Jordan.dir (E x).1 =
      Circle.exp ((α (XX x) - α (uu x.1.2)) / q) * Jordan.dir (A x.1).1 := fun x =>
    Jordan.dir_ofReal_mul (hEpos x) _
  have hEinv : ∀ x, orbitCoord p q (Jordan.dir (E x).1, (E x).2) = Circle.exp (α (XX x)) := by
    intro x
    have hi : inv x.1 = Circle.exp (α (uu x.1.2)) := by
      show _ = Circle.exp (α (2 * x.1.2 - 1))
      rw [hαr]
      exact (hinv _ _ _ _).2 rfl
    rw [hEd]
    show (_ * _) ^ q * (A x.1).2 ^ (-p) = _
    rw [mul_zpow, mul_assoc, ← Circle.exp_zsmul, zsmul_eq_mul,
      mul_div_cancel₀ _ (Int.cast_ne_zero.2 hq)]
    show _ * inv x.1 = _
    rw [hi, ← Circle.exp_add, sub_add_cancel]
  have hEc : Continuous E := by
    have hd : Continuous fun x : (Circle × I) × I => Jordan.dir (A x.1).1 :=
      Jordan.continuousOn_dir.comp_continuous (by fun_prop) fun x => hA0 x.1
    have hy : Continuous fun x => 1 / (1 + YY x) :=
      continuous_const.div (by fun_prop) fun x => by linarith [hYY x]
    refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (by fun_prop)
    exact (Complex.continuous_ofReal.comp hy).mul (continuous_subtype_val.comp
      ((Circle.exp.continuous.comp (by fun_prop)).mul hd))
  have hEi : Injective E := fun x y he => by
    have e2 : (A x.1).2 = (A y.1).2 := (congrArg Prod.snd he :)
    have hY : YY x = YY y := by
      have := hEn x
      rw [he, hEn] at this
      have := inv_inj.1 (by simpa [one_div] using this : (1 + YY y)⁻¹ = (1 + YY x)⁻¹)
      linarith
    have hX : XX x = XX y := hα2 _ _ (hXX x) (hXX y) (by rw [← hEinv, ← hEinv, he])
    obtain ⟨e3, e4⟩ := bend_injective (huu x.1.2) (huu y.1.2) x.2.2.1 y.2.2.1 hX hY
    have e5 : x.1.2 = y.1.2 := Subtype.ext (by simp only [uu] at e3; linarith)
    have e6 : Jordan.dir (A x.1).1 = Jordan.dir (A y.1).1 := by
      have := hEd x
      rw [he, hEd, hX, e3] at this
      exact (mul_left_cancel this).symm
    have e7 : A x.1 = A y.1 := by
      refine Prod.ext (Subtype.ext ?_) e2
      rw [← Jordan.norm_mul_dir (hA0 x.1), ← Jordan.norm_mul_dir (hA0 y.1), hAb, hAb, e6]
    exact Prod.ext (hA e7) (Subtype.ext e4)
  have hline : ∀ z z' r t, fibredSolidTorus p q (E ((z, r), t)) (E ((z', r), t)) :=
    fun z z' r t => by
      rw [fibredSolidTorus_iff_orbitCoord hmn (hEne _), hEn, hEn, hEinv, hEinv]
      exact ⟨rfl, rfl⟩
  refine ⟨E, (hEc.isClosedEmbedding hEi).isEmbedding, fun a => ?_, hline, fun a t => ?_, ?_⟩
  · refine Prod.ext (Subtype.ext ?_) rfl
    show rot (a, 0) = _
    simp only [rot, XX, YY, Icc.coe_zero, zero_mul, add_zero, div_one, mul_one, sub_self,
      zero_div, Circle.exp_zero, one_mul, Complex.ofReal_one]
    have := Jordan.norm_mul_dir (hA0 a)
    rwa [hAb, Complex.ofReal_one, one_mul] at this
  · rw [hEn, div_eq_one_iff_eq (by linarith [hYY (a, t)]), left_eq_add]
    simp only [YY, uu, mul_eq_zero, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one]
    constructor
    · rintro (e | e)
      · exact Or.inr (Or.inr e)
      · rcases mul_self_eq_one_iff.1 (show (2 * (a.2 : ℝ) - 1) * (2 * a.2 - 1) = 1 by linarith)
          with e' | e'
        exacts [Or.inr (Or.inl (by linarith)), Or.inl (by linarith)]
    · rintro (e | e | e)
      exacts [Or.inr (by rw [e]; ring), Or.inr (by rw [e]; ring), Or.inl e]
  · -- the collar off its top is open
    let cap : Set (ℝ × ℝ) := {P | |P.1| < 2 ∧ P.2 < 1 - P.1 ^ 2 / 4}
    have hcap : IsOpen cap :=
      (isOpen_lt (f := fun P : ℝ × ℝ => |P.1|) (by fun_prop) continuous_const).inter
        (isOpen_lt (f := fun P : ℝ × ℝ => P.2) (g := fun P => 1 - P.1 ^ 2 / 4) (by fun_prop)
          (by fun_prop))
    have hR : IsOpen ((fun P : ℝ × ℝ => (Circle.exp (α P.1), P.2)) '' cap) :=
      ((Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp hαopen).prodMap IsOpenMap.id) _
        hcap
    set N : Set (closedBall (0 : ℂ) 1 × Circle) := {y | (y.1 : ℂ) ≠ 0}
    have hN : IsOpen N := isOpen_ne_fun (by fun_prop) continuous_const
    have hcont : ContinuousOn (fun y : closedBall (0 : ℂ) 1 × Circle =>
        (orbitCoord p q (Jordan.dir y.1, y.2), 1 / ‖(y.1 : ℂ)‖ - 1)) N := by
      have hd : ContinuousOn (fun y : closedBall (0 : ℂ) 1 × Circle => Jordan.dir y.1) N :=
        Jordan.continuousOn_dir.comp (Continuous.continuousOn (by fun_prop)) fun y hy => hy
      have hdepth : ContinuousOn
          (fun y : closedBall (0 : ℂ) 1 × Circle => 1 / ‖(y.1 : ℂ)‖ - 1) N :=
        ((continuousOn_const (c := (1 : ℝ))).div (Continuous.continuousOn (by fun_prop))
          fun y hy => norm_ne_zero_iff.2 hy).sub continuousOn_const
      refine ContinuousOn.prodMk ?_ hdepth
      exact (by unfold orbitCoord; fun_prop : Continuous fun x : Circle × Circle =>
        orbitCoord p q x).comp_continuousOn (hd.prodMk continuous_snd.continuousOn)
    convert hcont.isOpen_inter_preimage hN hR using 1
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨hEne x, (XX x, YY x), ⟨?_, ?_⟩, Prod.ext (hEinv x).symm ?_⟩
      all_goals have ht : (x.2 : ℝ) < 1 := lt_of_le_of_ne x.2.2.2 fun e => hx (Subtype.ext e)
      · rw [abs_lt]
        obtain ⟨h1, h2⟩ := huu x.1.2
        constructor <;> simp only [XX] <;> nlinarith [x.2.2.1]
      · simp only [XX, YY]
        obtain ⟨h1, h2⟩ := huu x.1.2
        have hu2 : 0 ≤ 1 - uu x.1.2 ^ 2 := by nlinarith
        rcases hu2.eq_or_lt with e | e
        · rw [← e, mul_zero, mul_pow, show uu x.1.2 ^ 2 = 1 by linarith, one_mul]
          nlinarith [x.2.2.1]
        · nlinarith [mul_pos (sub_pos.2 ht) e, mul_nonneg (sq_nonneg (uu x.1.2))
            (mul_nonneg (sub_pos.2 ht).le (show (0 : ℝ) ≤ 3 + x.2 by linarith [x.2.2.1]))]
      · show YY x = 1 / ‖((E x).1 : ℂ)‖ - 1
        rw [hEn, one_div_one_div, add_sub_cancel_left]
    · rintro ⟨hy, ⟨X, Y⟩, ⟨hX, hXY⟩, he⟩
      have eY : Y = 1 / ‖(y.1 : ℂ)‖ - 1 := congrArg Prod.snd he
      have hY : 0 ≤ Y := by
        rw [eY, sub_nonneg]
        exact (one_le_div (norm_pos_iff.2 hy)).2 (mem_closedBall_zero_iff.1 y.1.2)
      obtain ⟨u, hu, t, ht, hXu, hYu⟩ := exists_bend_eq hX hY hXY
      let x : (Circle × I) × I := ((1, ⟨(u + 1) / 2, by linarith [hu.1], by linarith [hu.2]⟩),
        ⟨t, ht.1, ht.2.le⟩)
      have hux : uu x.1.2 = u := by show 2 * ((u + 1) / 2) - 1 = u; ring
      have hrel : fibredSolidTorus p q (E x) y := by
        rw [fibredSolidTorus_iff_orbitCoord hmn (hEne x), hEn, hEinv]
        simp only [XX, YY, hux]
        refine ⟨?_, ?_⟩
        · show ‖(y.1 : ℂ)‖ = 1 / (1 + t * (1 - u ^ 2))
          rw [hYu, eY, add_sub_cancel, one_div_one_div]
        · show Circle.exp (α (u * (1 + t))) = _
          rw [hXu]
          exact congrArg Prod.fst he
      obtain ⟨z, hz⟩ := exists_eq_of_fibred hpq' (l := fun z => E ((z, x.1.2), x.2))
        (by fun_prop) (fun a b hab => congrArg (fun w => w.1.1) (hEi hab))
        (fun z => hline 1 z _ _) hrel
      exact ⟨((z, x.1.2), x.2), fun e => absurd (congrArg Subtype.val e) ht.2.ne, hz⟩

end Manifold3.SeifertIsotopy

end
