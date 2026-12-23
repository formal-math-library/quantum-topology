import Canon.Models.LinkingNumber.Knots
import Canon.Models.LinkingNumber.Local
import Canon.Topology.Knot.Diagram.Basic

noncomputable section

open Set Function Metric Filter Topology
open scoped unitInterval

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace Linking.Crossing

variable {c : C(I × I, E) → ℤ}

/-- A curve of period `1`. -/
def Per (f : C(ℝ, E)) : Prop := ∀ x, f (x + 1) = f x

lemma Per.arc_add_one {f : C(ℝ, E)} (hf : Per f) (a : ℝ) : arc f 1 (a + 1) = arc f 0 a :=
  ContinuousMap.ext fun u => by
    simp only [arc_apply]
    rw [show 1 + u * (a + 1 - 1) = 0 + u * (a - 0) + 1 by ring, hf]

/-- A cocycle on `ℝ` which is invariant under the shift by `1` takes the same value on every
interval of length `1`. -/
lemma rot_of_add (Φ : ℝ → ℝ → ℤ) (hadd : ∀ a b d, Φ a d = Φ a b + Φ b d) (a : ℝ)
    (hp : Φ 1 (a + 1) = Φ 0 a) : Φ a (a + 1) = Φ 0 1 := by
  have := hadd a 1 (a + 1); have := hadd 0 a 1; have := hadd a 0 a; have := hadd a a a
  omega

/-- Passages over a closed curve are additive along the first curve. -/
theorem pass_arc_add (hc : IsCount c) (f : C(ℝ, E)) (γ : C(I, E)) (hγ : γ 0 = γ 1)
    (hne : ∀ x v, f x ≠ γ v) (a b d : ℝ) :
    pass c (arc f a d) γ = pass c (arc f a b) γ + pass c (arc f b d) γ := by
  let H : C(I × I × I, E) :=
    ⟨fun p => f (a + p.2.1 * (b + p.1 * (d - b) - a)) - γ p.2.2, by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _))
  have e : ∀ a' b', (arc f a' b').comp ContinuousMap.fst - γ.comp ContinuousMap.snd =
      ⟨fun p => f (a' + p.1 * (b' - a')) - γ p.2, by fun_prop⟩ := fun _ _ => rfl
  have f0 : ∀ e', face H 0 e' = ⟨fun p => f (a + p.1 * (b + e' * (d - b) - a)) - γ p.2,
      by fun_prop⟩ := fun _ => rfl
  have f10 : face H 1 0 = (⟨fun v => f a - γ v, by fun_prop⟩ : C(I, E)).comp
      ContinuousMap.snd := ContinuousMap.ext fun p => congrArg (fun x => f x - γ p.2) (by simp)
  have f11 : face H 1 1 = (arc f b d).comp ContinuousMap.fst - γ.comp ContinuousMap.snd :=
    ContinuousMap.ext fun p => congrArg (fun x => f x - γ p.2) (by simp)
  have f2 : face H 2 1 = face H 2 0 :=
    ContinuousMap.ext fun p => congrArg (fun y => f _ - y) hγ.symm
  unfold pass
  rw [f0, f0, f10, f11, f2, (hc.deg _ fun v => sub_ne_zero.2 (hne _ _)).2] at key
  simp only [e, Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero,
    add_sub_cancel] at key ⊢
  omega

/-- Passages of a full period of a closed curve do not depend on the starting point. -/
theorem pass_arc_rot (hc : IsCount c) {f : C(ℝ, E)} (hf : Per f) (γ : C(I, E)) (hγ : γ 0 = γ 1)
    (hne : ∀ x v, f x ≠ γ v) (a : ℝ) : pass c (arc f a (a + 1)) γ = pass c (arc f 0 1) γ :=
  rot_of_add (fun a b => pass c (arc f a b) γ) (pass_arc_add hc f γ hγ hne) a
    (by simp only [hf.arc_add_one])

/-- Passages over arcs of a curve are additive along that curve, when the ends of the first
curve stay off the rays. -/
theorem pass_arc_add₂ (hc : IsCount c) (α : C(I, E)) (g : C(ℝ, E))
    (hend : ∀ y, α 0 - g y ∉ ray ∧ α 1 - g y ∉ ray) (hne : ∀ u y, α u ≠ g y) (a b d : ℝ) :
    pass c α (arc g a d) = pass c α (arc g a b) + pass c α (arc g b d) := by
  let H : C(I × I × I, E) :=
    ⟨fun p => α p.2.1 - g (a + p.2.2 * (b + p.1 * (d - b) - a)), by fun_prop⟩
  have key := hc.cube H (fun p => sub_ne_zero.2 (hne _ _))
  have e : ∀ a' b', α.comp ContinuousMap.fst - (arc g a' b').comp ContinuousMap.snd =
      ⟨fun p => α p.1 - g (a' + p.2 * (b' - a')), by fun_prop⟩ := fun _ _ => rfl
  have f0 : ∀ e', face H 0 e' = ⟨fun p => α p.1 - g (a + p.2 * (b + e' * (d - b) - a)),
      by fun_prop⟩ := fun _ => rfl
  have f20 : face H 2 0 = (⟨fun u => α u - g a, by fun_prop⟩ : C(I, E)).comp
      ContinuousMap.snd := ContinuousMap.ext fun p => congrArg (fun x => α p.2 - g x) (by simp)
  have f21 : face H 2 1 = (α.comp ContinuousMap.fst - (arc g b d).comp ContinuousMap.snd).comp
      ContinuousMap.prodSwap :=
    ContinuousMap.ext fun p => congrArg (fun x => α p.2 - g x) (by simp)
  unfold pass
  rw [f0, f0, hc.van (face H 1 1) fun p => (hend _).2, hc.van (face H 1 0) fun p => (hend _).1,
    f20, f21, (hc.deg _ fun u => sub_ne_zero.2 (hne _ _)).2,
    hc.swap _ fun p => sub_ne_zero.2 (hne _ _)] at key
  simp only [e, Set.Icc.coe_one, Set.Icc.coe_zero, one_mul, zero_mul, add_zero,
    add_sub_cancel] at key ⊢
  omega

/-- Passages over a full period of a closed curve do not depend on its starting point. -/
theorem pass_arc_rot₂ (hc : IsCount c) (α : C(I, E)) {g : C(ℝ, E)} (hg : Per g)
    (hend : ∀ y, α 0 - g y ∉ ray ∧ α 1 - g y ∉ ray) (hne : ∀ u y, α u ≠ g y) (a : ℝ) :
    pass c α (arc g a (a + 1)) = pass c α (arc g 0 1) :=
  rot_of_add (fun a b => pass c α (arc g a b)) (pass_arc_add₂ hc α g hend hne) a
    (by simp only [hg.arc_add_one])

/-- The sum of `sg` over the points of `Z` in `[u, v)`. -/
def S (Z : Set ℝ) (sg : ℝ → ℤ) (u v : ℝ) : ℤ := ∑ᶠ z ∈ Z ∩ Ico u v, sg z

lemma S_add {Z : Set ℝ} (sg : ℝ → ℤ) (hZ : ∀ u v, (Z ∩ Ico u v).Finite) {u v w : ℝ}
    (h1 : u ≤ v) (h2 : v ≤ w) : S Z sg u w = S Z sg u v + S Z sg v w := by
  unfold S
  rw [← finsum_mem_union ((Ico_disjoint_Ico_same).mono inter_subset_right inter_subset_right)
    (hZ u v) (hZ v w), ← inter_union_distrib_left, Ico_union_Ico_eq_Ico h1 h2]

lemma S_self (Z : Set ℝ) (sg : ℝ → ℤ) (u : ℝ) : S Z sg u u = 0 := by
  simp [S]

/-- The signed sum from a base point `a`. -/
def M (Z : Set ℝ) (sg : ℝ → ℤ) (a y : ℝ) : ℤ := if a ≤ y then S Z sg a y else -S Z sg y a

lemma M_sub {Z : Set ℝ} (sg : ℝ → ℤ) (hZ : ∀ u v, (Z ∩ Ico u v).Finite) (a : ℝ) {u v : ℝ}
    (huv : u ≤ v) : M Z sg a v - M Z sg a u = S Z sg u v := by
  unfold M
  by_cases hu : a ≤ u
  · rw [if_pos (hu.trans huv), if_pos hu, S_add sg hZ hu huv]; ring
  · rw [if_neg hu]
    by_cases hv : a ≤ v
    · rw [if_pos hv, S_add sg hZ (le_of_not_ge hu) hv]; ring
    · rw [if_neg hv, S_add sg hZ huv (le_of_not_ge hv)]; ring

/-- Local data at `x`: near `x` no point of `Z` but `x`, and `Φ` is the sum of `sg` on
intervals with ends off `Z`. -/
def LocGood (Φ : ℝ → ℝ → ℤ) (Z : Set ℝ) (sg : ℝ → ℤ) (x δ : ℝ) : Prop :=
  0 < δ ∧ (∀ y, dist y x < δ → y ∈ Z → y = x) ∧
    ∀ u v, dist u x < δ → dist v x < δ → u ∉ Z → v ∉ Z → u ≤ v → Φ u v = S Z sg u v

lemma finite_of_loc {Φ : ℝ → ℝ → ℤ} {Z : Set ℝ} {sg : ℝ → ℤ}
    (hloc : ∀ x, ∃ δ, LocGood Φ Z sg x δ) (u v : ℝ) : (Z ∩ Ico u v).Finite := by
  choose δ hδ using hloc
  obtain ⟨t, ht⟩ := (isCompact_Icc (a := u) (b := v)).elim_finite_subcover
    (fun x => ball x (δ x)) (fun _ => isOpen_ball)
    (fun y _ => mem_iUnion.2 ⟨y, mem_ball_self (hδ y).1⟩)
  refine t.finite_toSet.subset fun y hy => ?_
  obtain ⟨x, hx, hyx⟩ := mem_iUnion₂.1 (ht (Ico_subset_Icc_self hy.2))
  rw [(hδ x).2.1 y hyx hy.1]
  exact hx

/-- Local to global: a cocycle `Φ` which near every point is the sum of `sg` over `Z` is that
sum on every interval with ends off `Z`. -/
theorem cocycle_eq_S (Φ : ℝ → ℝ → ℤ) (Z : Set ℝ) (sg : ℝ → ℤ)
    (hadd : ∀ a b d, Φ a d = Φ a b + Φ b d) (hloc : ∀ x, ∃ δ, LocGood Φ Z sg x δ)
    {a b : ℝ} (ha : a ∉ Z) (hb : b ∉ Z) (hab : a ≤ b) : Φ a b = S Z sg a b := by
  have hZ := finite_of_loc hloc
  choose δ hδ using hloc
  let d : ℝ → ℤ := fun y => Φ a y - M Z sg a y
  have hd : ∀ x u v, dist u x < δ x → dist v x < δ x → u ∉ Z → v ∉ Z → d u = d v := by
    intro x u v hu hv hu' hv'
    wlog huv : u ≤ v generalizing u v
    · exact (this v u hv hu hv' hu' (le_of_not_ge huv)).symm
    have h1 := hadd a u v; have h2 := M_sub sg hZ a huv
    have h3 := (hδ x).2.2 u v hu hv hu' hv' huv
    simp only [d]; omega
  have hiso : ∀ x y, dist y x < δ x → y ≠ x → y ∉ Z := fun x y hy hne hZy =>
    hne ((hδ x).2.1 y hy hZy)
  let p : ℝ → ℝ := fun y => y - δ y / 2
  have hp : ∀ y, dist (p y) y < δ y ∧ p y ≠ y := fun y => by
    have := (hδ y).1
    refine ⟨?_, ?_⟩
    · rw [Real.dist_eq, show p y - y = -(δ y / 2) by simp [p], abs_neg,
        abs_of_pos (by positivity)]
      linarith
    · simp only [p]; intro h; linarith
  have hpZ : ∀ y, p y ∉ Z := fun y => hiso y _ (hp y).1 (hp y).2
  let e : ℝ → ℤ := fun y => d (p y)
  have he : IsLocallyConstant e := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    filter_upwards [ball_mem_nhds x (hδ x).1] with y hy
    rw [mem_ball] at hy
    by_cases hyx : y = x
    · rw [hyx]
    have hz : y ∉ Z := hiso x y hy hyx
    show d (p y) = d (p x)
    rw [hd y (p y) y (hp y).1 (by simpa using (hδ y).1) (hpZ y) hz,
      hd x y (p x) hy (hp x).1 hz (hpZ x)]
  have hea : e a = d a := hd a (p a) a (hp a).1 (by simpa using (hδ a).1) (hpZ a) ha
  have heb : e b = d b := hd b (p b) b (hp b).1 (by simpa using (hδ b).1) (hpZ b) hb
  have hab' : d a = d b := by rw [← hea, ← heb]; exact he.apply_eq_of_preconnectedSpace a b
  have h0 : Φ a a = 0 := by have := hadd a a a; omega
  simp only [d, M, le_refl, if_pos, S_self, if_pos hab, h0] at hab'
  omega

/-- The parameters at which `f` passes behind `g`. -/
def Z (f g : C(ℝ, E)) : Set ℝ := {s | ∃ t, f s - g t ∈ ray}

/-- The crossing determinant of `f` at `s` and `g` at `t` in the plane `(x, z)`. -/
def xdet (f g : C(ℝ, E)) (s t : ℝ) : ℝ :=
  (deriv f s).2.2 * (deriv g t).1 - (deriv f s).1 * (deriv g t).2.2

open scoped Classical in
/-- The sign of the passage of `f` behind `g` at the parameter `s` (`0` if there is none). -/
def sig (f g : C(ℝ, E)) (s : ℝ) : ℤ :=
  if h : ∃ t, f s - g t ∈ ray then (SignType.sign (xdet f g s h.choose) : ℤ) else 0

/-- Two disjoint closed smooth curves of period `1` whose passages are transverse and happen
at most once per parameter. -/
structure Good (f g : C(ℝ, E)) : Prop where
  per_f : Per f
  per_g : Per g
  ne : ∀ x y, f x ≠ g y
  diff_f : Differentiable ℝ f
  diff_g : Differentiable ℝ g
  tr : ∀ s t, f s - g t ∈ ray → xdet f g s t ≠ 0
  uniq : ∀ s t t', f s - g t ∈ ray → f s - g t' ∈ ray → ∃ k : ℤ, t' = t + k

lemma isClosed_ray : IsClosed ray := by
  have h1 : IsClosed {p : E | p.1 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  have h2 : IsClosed {p : E | 0 ≤ p.2.1} := isClosed_le (by fun_prop) (by fun_prop)
  have h3 : IsClosed {p : E | p.2.2 = 0} := isClosed_eq (by fun_prop) (by fun_prop)
  exact h1.inter (h2.inter h3)

/-- The parameters passing behind `g` at a parameter in a compact set form a closed set. -/
lemma isClosed_hitOn (f g : C(ℝ, E)) {C : Set ℝ} (hC : IsCompact C) :
    IsClosed {s | ∃ t ∈ C, f s - g t ∈ ray} := by
  have := isCompact_iff_compactSpace.mp hC
  have hK : IsClosed {q : ℝ × C | f q.1 - g q.2 ∈ ray} :=
    isClosed_ray.preimage (by fun_prop)
  convert isClosedMap_fst_of_compactSpace _ hK using 1
  ext s
  constructor
  · rintro ⟨t, ht, h⟩; exact ⟨(s, ⟨t, ht⟩), h, rfl⟩
  · rintro ⟨⟨s', t⟩, h, rfl⟩; exact ⟨t, t.2, h⟩

lemma Good.g_int {f g : C(ℝ, E)} (hfg : Good f g) (t : ℝ) (k : ℤ) : g (t + k) = g t := by
  simpa using (show Periodic g 1 from hfg.per_g).int_mul k t

/-- The passage parameters form a closed set. -/
theorem Z_closed {f g : C(ℝ, E)} (hfg : Good f g) : IsClosed (Z f g) := by
  convert isClosed_hitOn f g (isCompact_Icc (a := (0 : ℝ)) (b := 1)) using 1
  ext s
  constructor
  · rintro ⟨t, h⟩
    refine ⟨Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have e : g (Int.fract t) = g t := by
      rw [show Int.fract t = t + ((-⌊t⌋ : ℤ) : ℝ) by unfold Int.fract; push_cast; ring,
        hfg.g_int]
    rwa [e]
  · rintro ⟨t, -, h⟩; exact ⟨t, h⟩

lemma no_int {k n : ℤ} (h1 : (n : ℝ) < k) (h2 : (k : ℝ) < n + 1) : False := by
  have := (Int.cast_le (R := ℝ)).2 (Int.add_one_le_of_lt (Int.cast_lt.1 h1)); push_cast at this
  linarith

/-- Near a transverse passage there is no other passage. -/
lemma hit_local {f g : C(ℝ, E)} (hfg : Good f g) {s₀ t₀ : ℝ} (hh : f s₀ - g t₀ ∈ ray) :
    ∃ δ > 0, ∀ s t, |s - s₀| < δ → |t - t₀| < δ → f s - g t ∈ ray → s = s₀ := by
  have hΔ := hfg.tr _ _ hh
  rw [xdet] at hΔ
  set f' := deriv f s₀; set g' := deriv g t₀
  set Δ := f'.2.2 * g'.1 - f'.1 * g'.2.2
  set K := |f'.1| + |f'.2.2| + |g'.1| + |g'.2.2| + 1
  have hK : 0 < K := by positivity
  have hΔ' : 0 < |Δ| := abs_pos.2 hΔ; have hε : 0 < |Δ| / (8 * K) := by positivity
  set ε := |Δ| / (8 * K)
  have hεK : ε * K * 8 = |Δ| := by simp only [ε]; field_simp
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.eventually_nhds_iff.1
    ((hfg.diff_f s₀).hasDerivAt.isLittleO.def hε)
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.eventually_nhds_iff.1
    ((hfg.diff_g t₀).hasDerivAt.isLittleO.def hε)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s t hs ht hit => ?_⟩
  have r1 := h₁ (y := s) (by rw [Real.dist_eq]; exact lt_of_lt_of_le hs (min_le_left _ _))
  have r2 := h₂ (y := t) (by rw [Real.dist_eq]; exact lt_of_lt_of_le ht (min_le_right _ _))
  set a := s - s₀
  set b := t - t₀
  set R₁ := f s - f s₀ - a • f'
  set R₂ := g t - g t₀ - b • g'
  rw [Real.norm_eq_abs] at r1 r2
  obtain ⟨hx, -, hz⟩ := hit; obtain ⟨hx₀, -, hz₀⟩ := hh
  simp only [Prod.fst_sub, Prod.snd_sub] at hx hz hx₀ hz₀
  have hE1 : |a * f'.1 - b * g'.1| ≤ ε * (|a| + |b|) := by
    have e : a * f'.1 - b * g'.1 = -R₁.1 + R₂.1 := by
      simp only [R₁, R₂, Prod.fst_sub, Prod.smul_fst, smul_eq_mul]; linarith
    have := abs_add_le (-R₁.1) R₂.1
    have c1 : |R₁.1| ≤ ε * |a| := (norm_fst_le R₁).trans r1
    have c2 : |R₂.1| ≤ ε * |b| := (norm_fst_le R₂).trans r2
    rw [abs_neg] at this; rw [e]; linarith
  have hE2 : |a * f'.2.2 - b * g'.2.2| ≤ ε * (|a| + |b|) := by
    have e : a * f'.2.2 - b * g'.2.2 = -R₁.2.2 + R₂.2.2 := by
      simp only [R₁, R₂, Prod.snd_sub, Prod.smul_snd, smul_eq_mul]; linarith
    have := abs_add_le (-R₁.2.2) R₂.2.2
    have c1 : |R₁.2.2| ≤ ε * |a| := ((norm_snd_le R₁.2).trans (norm_snd_le R₁)).trans r1
    have c2 : |R₂.2.2| ≤ ε * |b| := ((norm_snd_le R₂.2).trans (norm_snd_le R₂)).trans r2
    rw [abs_neg] at this; rw [e]; linarith
  have bound : ∀ p q : ℝ, |p| ≤ K → |q| ≤ K → |(a * f'.2.2 - b * g'.2.2) * p -
      (a * f'.1 - b * g'.1) * q| ≤ 2 * (ε * (|a| + |b|) * K) := fun p q hp hq => by
    have hm : 0 ≤ ε * (|a| + |b|) := le_trans (abs_nonneg _) hE1
    calc _ ≤ |a * f'.2.2 - b * g'.2.2| * |p| + |a * f'.1 - b * g'.1| * |q| := by
          rw [← abs_mul, ← abs_mul]; exact abs_sub _ _
      _ ≤ ε * (|a| + |b|) * K + ε * (|a| + |b|) * K := by gcongr
      _ = _ := by ring
  have n1 := abs_nonneg f'.1; have n2 := abs_nonneg f'.2.2
  have n3 := abs_nonneg g'.1; have n4 := abs_nonneg g'.2.2
  have ha := bound g'.1 g'.2.2 (by linarith) (by linarith)
  have hb := bound f'.1 f'.2.2 (by linarith) (by linarith)
  rw [show (a * f'.2.2 - b * g'.2.2) * g'.1 - (a * f'.1 - b * g'.1) * g'.2.2 = a * Δ by ring,
    abs_mul] at ha
  rw [show (a * f'.2.2 - b * g'.2.2) * f'.1 - (a * f'.1 - b * g'.1) * f'.2.2 = b * Δ by ring,
    abs_mul] at hb
  have h8 : 8 * (ε * (|a| + |b|) * K) = (|a| + |b|) * |Δ| := by rw [← hεK]; ring
  have : (|a| + |b|) * |Δ| ≤ 0 := by nlinarith
  have : |a| + |b| ≤ 0 := nonpos_of_mul_nonpos_left this hΔ'
  have : a = 0 := abs_eq_zero.1 (le_antisymm (by linarith [abs_nonneg b]) (abs_nonneg a))
  simp only [a] at this
  linarith

/-- A passage parameter is isolated among passage parameters. -/
theorem Z_isolated {f g : C(ℝ, E)} (hfg : Good f g) {s₀ : ℝ} (hs : s₀ ∈ Z f g) :
    ∃ δ > 0, ∀ y, dist y s₀ < δ → y ∈ Z f g → y = s₀ := by
  obtain ⟨t₀, hh⟩ := hs
  obtain ⟨δ₁, hδ₁, hloc⟩ := hit_local hfg hh
  set r := min (δ₁ / 2) (1 / 4)
  have hr : 0 < r := lt_min (by linarith) (by norm_num)
  have hr1 : r ≤ δ₁ / 2 := min_le_left _ _
  have hr2 : r ≤ 1 / 4 := min_le_right _ _
  set C := Icc (t₀ - 1 / 2) (t₀ - r) ∪ Icc (t₀ + r) (t₀ + 1 / 2)
  have hW := isClosed_hitOn f g (C := C) (isCompact_Icc.union isCompact_Icc)
  have hs₀ : s₀ ∉ {s | ∃ t ∈ C, f s - g t ∈ ray} := by
    rintro ⟨t, ht, h⟩
    obtain ⟨k, rfl⟩ := hfg.uniq s₀ t₀ t hh h
    rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact no_int (n := -1) (by push_cast; linarith) (by push_cast; linarith)
    · exact no_int (n := 0) (by push_cast; linarith) (by push_cast; linarith)
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.1 hW.isOpen_compl s₀ hs₀
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun y hy ⟨t, h⟩ => ?_⟩
  set t' := t₀ - 1 / 2 + Int.fract (t - (t₀ - 1 / 2))
  have ht' : g t' = g t := by
    have : t' = t + (-⌊t - (t₀ - 1 / 2)⌋ : ℤ) := by
      simp only [t', Int.fract]; push_cast; ring
    rw [this, hfg.g_int]
  rw [← ht'] at h
  have hf0 := Int.fract_nonneg (t - (t₀ - 1 / 2))
  have hf1 := Int.fract_lt_one (t - (t₀ - 1 / 2))
  by_cases hnear : |t' - t₀| < r
  · exact hloc y t' (by rw [← Real.dist_eq]; exact lt_of_lt_of_le hy (min_le_left _ _))
      (by linarith) h
  · exfalso
    refine hball (mem_ball.2 (lt_of_lt_of_le hy (min_le_right _ _))) ⟨t', ?_, h⟩
    rw [abs_lt, not_and_or] at hnear
    rcases hnear with hn | hn
    · left; constructor <;> simp only [t'] at hn ⊢ <;> linarith
    · right; constructor <;> simp only [t'] at hn ⊢ <;> linarith

lemma Good.deriv_g_int {f g : C(ℝ, E)} (hfg : Good f g) (t : ℝ) (k : ℤ) :
    deriv g (t + k) = deriv g t := by
  rw [← deriv_comp_add_const, show (fun x => g (x + k)) = g from funext fun x => hfg.g_int x k]

lemma Good.sig_eq {f g : C(ℝ, E)} (hfg : Good f g) {s t : ℝ} (h : f s - g t ∈ ray) :
    sig f g s = SignType.sign (xdet f g s t) := by
  have hex : ∃ t, f s - g t ∈ ray := ⟨t, h⟩
  rw [sig, dif_pos hex]
  obtain ⟨k, hk⟩ := hfg.uniq s t hex.choose h hex.choose_spec
  rw [hk, xdet, xdet, hfg.deriv_g_int]

/-- The passages of `f` over the period `arc g 0 1` along `arc f u v`. -/
def Φ (c : C(I × I, E) → ℤ) (f g : C(ℝ, E)) (u v : ℝ) : ℤ := pass c (arc f u v) (arc g 0 1)

lemma Good.ne_arc {f g : C(ℝ, E)} (hfg : Good f g) (a b : ℝ) : ∀ x v, f x ≠ arc g a b v :=
  fun _ _ => hfg.ne _ _

lemma Good.closed {f g : C(ℝ, E)} (hfg : Good f g) : arc g 0 1 0 = arc g 0 1 1 := by
  simp only [arc_apply]; simpa using (hfg.per_g 0).symm

lemma mem_arc_Icc {u v : ℝ} (huv : u ≤ v) (τ : I) : u + τ * (v - u) ∈ Icc u v := by
  obtain ⟨τ, h0, h1⟩ := τ
  constructor <;> dsimp only <;> nlinarith

/-- No passage parameter in `[u, v]`: no passage. -/
lemma Φ_van (hc : IsCount c) {f g : C(ℝ, E)} {u v : ℝ} (huv : u ≤ v)
    (h : ∀ w ∈ Icc u v, w ∉ Z f g) : Φ c f g u v = 0 :=
  hc.van _ fun p hp => h _ (mem_arc_Icc huv p.1) ⟨_, hp⟩

lemma Z_add_int {f g : C(ℝ, E)} (hfg : Good f g) (s : ℝ) : s + 1 ∈ Z f g ↔ s ∈ Z f g := by
  simp only [Z, mem_ofPred_eq, show f (s + 1) = f s from hfg.per_f s]

lemma S_eq_zero {Z : Set ℝ} (sg : ℝ → ℤ) {u v : ℝ} (h : ∀ w ∈ Ico u v, w ∉ Z) :
    S Z sg u v = 0 := by
  have : Z ∩ Ico u v = ∅ := eq_empty_iff_forall_notMem.2 fun w hw => h w hw.2 hw.1
  simp [S, this]

lemma S_eq_single {Z : Set ℝ} (sg : ℝ → ℤ) {u v s : ℝ} (hs : s ∈ Z ∩ Ico u v)
    (h : ∀ w ∈ Ico u v, w ∈ Z → w = s) : S Z sg u v = sg s := by
  have : Z ∩ Ico u v = {s} := by
    ext w
    exact ⟨fun hw => h w hw.2 hw.1, fun hw => hw ▸ hs⟩
  simp [S, this]

/-- The value at a passage: the crossing sign. -/
lemma Φ_hit (hc : IsCount c) {f g : C(ℝ, E)} (hfg : Good f g) {s₀ t₀ : ℝ}
    (hh : f s₀ - g t₀ ∈ ray) {δ : ℝ} (hδ : 0 < δ)
    (hiso : ∀ y, dist y s₀ < δ → y ∈ Z f g → y = s₀) :
    ∃ δ' > 0, δ' ≤ δ ∧ ∀ u v, s₀ - δ' < u → u < s₀ → s₀ < v → v < s₀ + δ' →
      Φ c f g u v = sig f g s₀ := by
  obtain ⟨δ₁, hδ₁, hloc⟩ := pass_local hc f g s₀ t₀ _ _ (hfg.diff_f s₀).hasDerivAt
    (hfg.diff_g t₀).hasDerivAt hh (hfg.ne _ _) (hfg.tr s₀ t₀ hh)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, min_le_left _ _, fun u v hu1 hu2 hv1 hv2 => ?_⟩
  have hm1 := min_le_left δ δ₁; have hm2 := min_le_right δ δ₁
  have hZw : ∀ w, s₀ - min δ δ₁ < w → w < s₀ + min δ δ₁ → w ∈ Z f g → w = s₀ := by
    intro w h1 h2 hw
    refine hiso w ?_ hw
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hu : u ∉ Z f g := fun hw => by have := hZw u (by linarith) (by linarith) hw; linarith
  have hv : v ∉ Z f g := fun hw => by have := hZw v (by linarith) (by linarith) hw; linarith
  have hend : ∀ y, arc f u v 0 - g y ∉ ray ∧ arc f u v 1 - g y ∉ ray := fun y =>
    ⟨fun h => hu ⟨y, by simpa using h⟩, fun h => hv ⟨y, by simpa using h⟩⟩
  have hne : ∀ w y, arc f u v w ≠ g y := fun _ _ => hfg.ne _ _
  set ε := min (δ₁ / 2) (1 / 4) with hε
  have hε0 : 0 < ε := lt_min (by linarith) (by norm_num)
  have hε1 : ε < δ₁ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε2 : ε ≤ 1 / 4 := min_le_right _ _
  have hrot := pass_arc_rot₂ hc (arc f u v) hfg.per_g hend hne (t₀ - 1 / 2)
  rw [show t₀ - 1 / 2 + 1 = t₀ + 1 / 2 by ring] at hrot
  have hs1 := pass_arc_add₂ hc (arc f u v) g hend hne (t₀ - 1 / 2) (t₀ - ε) (t₀ + 1 / 2)
  have hs2 := pass_arc_add₂ hc (arc f u v) g hend hne (t₀ - ε) (t₀ + ε) (t₀ + 1 / 2)
  have hmid := hloc u v (t₀ - ε) (t₀ + ε) (by linarith) hu2 hv1 (by linarith) (by linarith)
    (by linarith) (by linarith) (by linarith)
  have hout : ∀ a b, (∀ k : ℤ, t₀ + k ∉ Icc a b) → a ≤ b →
      pass c (arc f u v) (arc g a b) = 0 := by
    intro a b hk hab
    refine hc.van _ fun p hp => ?_
    have hw : u + p.1 * (v - u) ∈ Z f g := ⟨_, hp⟩
    have huv : u ≤ v := by linarith
    have hw' := hZw _ (by linarith [(mem_arc_Icc huv p.1).1])
      (by linarith [(mem_arc_Icc huv p.1).2]) hw
    have hp' : f s₀ - g (a + p.2 * (b - a)) ∈ ray := by
      have : f (u + p.1 * (v - u)) - g (a + p.2 * (b - a)) ∈ ray := hp
      rwa [hw'] at this
    obtain ⟨k, hk'⟩ := hfg.uniq s₀ t₀ _ hh hp'
    exact hk k (hk' ▸ mem_arc_Icc hab p.2)
  have ho1 := hout (t₀ - 1 / 2) (t₀ - ε) (fun k hk =>
    no_int (n := -1) (by push_cast; linarith [hk.1]) (by push_cast; linarith [hk.2]))
    (by linarith)
  have ho2 := hout (t₀ + ε) (t₀ + 1 / 2) (fun k hk =>
    no_int (n := 0) (by push_cast; linarith [hk.1]) (by push_cast; linarith [hk.2]))
    (by linarith)
  rw [hfg.sig_eq hh]
  show pass c (arc f u v) (arc g 0 1) = _
  rw [← hrot, hs1, hs2, ho1, ho2, hmid]
  simp [xdet]

/-- Local data of `Φ` at every point. -/
theorem locGood (hc : IsCount c) {f g : C(ℝ, E)} (hfg : Good f g) (x : ℝ) :
    ∃ δ, LocGood (Φ c f g) (Z f g) (sig f g) x δ := by
  by_cases hx : x ∈ Z f g
  · obtain ⟨δ, hδ, hiso⟩ := Z_isolated hfg hx
    obtain ⟨t₀, hh⟩ := hx
    obtain ⟨δ', hδ', hle, hval⟩ := Φ_hit hc hfg hh hδ hiso
    have hiso' : ∀ y, dist y x < δ' → y ∈ Z f g → y = x := fun y hy =>
      hiso y (lt_of_lt_of_le hy hle)
    refine ⟨δ', hδ', hiso', fun u v hu hv hu' hv' huv => ?_⟩
    rw [Real.dist_eq, abs_lt] at hu hv
    have hux : u ≠ x := fun h => hu' (h ▸ ⟨t₀, hh⟩)
    have hvx : v ≠ x := fun h => hv' (h ▸ ⟨t₀, hh⟩)
    have hZ : ∀ w ∈ Icc u v, w ∈ Z f g → w = x := fun w hw =>
      hiso' w (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2])
    by_cases hin : u < x ∧ x < v
    · rw [hval u v (by linarith) hin.1 hin.2 (by linarith)]
      exact (S_eq_single (Z := Z f g) (sig f g) (s := x) ⟨⟨t₀, hh⟩, hin.1.le, hin.2⟩
        fun w hw hwZ => hZ w (Ico_subset_Icc_self hw) hwZ).symm
    · have hnx : ∀ w ∈ Icc u v, w ∉ Z f g := fun w hw hwZ => by
        have := hZ w hw hwZ
        subst this
        exact hin ⟨lt_of_le_of_ne hw.1 hux, lt_of_le_of_ne hw.2 (Ne.symm hvx)⟩
      rw [Φ_van hc huv hnx, S_eq_zero _ fun w hw => hnx w (Ico_subset_Icc_self hw)]
  · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (Z_closed hfg).isOpen_compl x hx
    have hn : ∀ y, dist y x < δ → y ∉ Z f g := fun y hy => hball (mem_ball.2 hy)
    refine ⟨δ, hδ, fun y hy hyZ => absurd hyZ (hn y hy), fun u v hu hv _ _ huv => ?_⟩
    have hnx : ∀ w ∈ Icc u v, w ∉ Z f g := fun w hw => hn w (by
      rw [Real.dist_eq, abs_lt] at hu hv ⊢; constructor <;> linarith [hw.1, hw.2])
    rw [Φ_van hc huv hnx, S_eq_zero _ fun w hw => hnx w (Ico_subset_Icc_self hw)]

/-- The crossing formula for curves on `ℝ`: the passages over one period are the sum of the
crossing signs over the passage parameters in one period. -/
theorem pass_eq_S (hc : IsCount c) {f g : C(ℝ, E)} (hfg : Good f g) {a : ℝ}
    (ha : a ∉ Z f g) : pass c (arc f 0 1) (arc g 0 1) = S (Z f g) (sig f g) a (a + 1) := by
  rw [← pass_arc_rot hc hfg.per_f _ hfg.closed (hfg.ne_arc 0 1) a]
  exact cocycle_eq_S (Φ c f g) (Z f g) (sig f g)
    (fun a b d => pass_arc_add hc f _ hfg.closed (hfg.ne_arc 0 1) a b d) (locGood hc hfg) ha
    ((Z_add_int hfg a).not.2 ha) (by linarith)

/-- Some parameter is not a passage parameter. -/
theorem exists_notMem_Z (hc : IsCount c) {f g : C(ℝ, E)} (hfg : Good f g) :
    ∃ a, a ∉ Z f g := by
  obtain ⟨δ, hδ, hiso, -⟩ := locGood hc hfg 0
  refine ⟨-(δ / 2), fun h => ?_⟩
  linarith [hiso _ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith) h]

open Real

variable (L : ParametrizedLink 2)

/-- The component `i` of `L` on the angle `t`. -/
def cv (i : Fin 2) (t : ℝ) : ℝ³ := L.toFun (i, Circle.exp t)

lemma cv_hasDerivAt (i : Fin 2) (t : ℝ) : HasDerivAt (cv L i) (deriv (cv L i) t) t :=
  ((L.contDiff' i).differentiable (by simp)).differentiableAt.hasDerivAt

lemma cv_coord (i : Fin 2) (t : ℝ) (k : Fin 3) :
    HasDerivAt (fun t => cv L i t k) (deriv (cv L i) t k) t :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) k).hasFDerivAt.comp_hasDerivAt t
    (cv_hasDerivAt L i t)

lemma cv_continuous (i : Fin 2) : Continuous (cv L i) := (L.contDiff' i).continuous

/-- The component `i` of `L` in the coordinates `coords`, of period `1`. -/
def crv (i : Fin 2) : C(ℝ, E) :=
  ⟨fun x => coords (cv L i (2 * π * x)), by have := cv_continuous L i; fun_prop⟩

lemma crv_apply (i : Fin 2) (x : ℝ) :
    crv L i x = (cv L i (2 * π * x) 1, cv L i (2 * π * x) 2, cv L i (2 * π * x) 0) := rfl

lemma crv_hasDerivAt (i : Fin 2) (x : ℝ) : HasDerivAt (crv L i)
    (deriv (cv L i) (2 * π * x) 1 * (2 * π), deriv (cv L i) (2 * π * x) 2 * (2 * π),
      deriv (cv L i) (2 * π * x) 0 * (2 * π)) x := by
  have hm : HasDerivAt (fun x : ℝ => 2 * π * x) (2 * π) x := by
    simpa using (hasDerivAt_id x).const_mul (2 * π)
  have h : ∀ k, HasDerivAt (fun x => cv L i (2 * π * x) k)
      (deriv (cv L i) (2 * π * x) k * (2 * π)) x := fun k =>
    (cv_coord L i (2 * π * x) k).comp x hm
  exact (h 1).prodMk ((h 2).prodMk (h 0))

lemma crv_per (i : Fin 2) : Per (crv L i) := fun x => by
  simp only [crv_apply, cv, mul_add, mul_one, Circle.exp_add_two_pi]

lemma velocity_eq (D : LinkDiagram 2) (hproj : ∀ p, (L.toFun p 0, L.toFun p 1) = D.toFun p)
    (i : Fin 2) (t : ℝ) : deriv (fun t => D.toFun (i, Circle.exp t)) t =
      (deriv (cv L i) t 0, deriv (cv L i) t 1) := by
  have : (fun t => D.toFun (i, Circle.exp t)) = fun t => (cv L i t 0, cv L i t 1) :=
    funext fun t => (hproj _).symm
  rw [this]
  exact ((cv_coord L i t 0).prodMk (cv_coord L i t 1)).deriv

lemma xdet_eq (s t : ℝ) : xdet (crv L 0) (crv L 1) s t = (2 * π) ^ 2 *
    (deriv (cv L 0) (2 * π * s) 0 * deriv (cv L 1) (2 * π * t) 1 -
      deriv (cv L 0) (2 * π * s) 1 * deriv (cv L 1) (2 * π * t) 0) := by
  rw [xdet, (crv_hasDerivAt L 0 s).deriv, (crv_hasDerivAt L 1 t).deriv]; ring

lemma sign_xdet (s t : ℝ) : SignType.sign (xdet (crv L 0) (crv L 1) s t) = SignType.sign
    (deriv (cv L 0) (2 * π * s) 0 * deriv (cv L 1) (2 * π * t) 1 -
      deriv (cv L 0) (2 * π * s) 1 * deriv (cv L 1) (2 * π * t) 0) := by
  rw [xdet_eq, sign_mul, sign_pos (by positivity), one_mul]

lemma exp_ne (s t : ℝ) : ((0 : Fin 2), Circle.exp s) ≠ (1, Circle.exp t) := by simp

/-- The hits of the ray are the crossings of the diagram where component `0` is over. -/
lemma hit_iff (D : LinkDiagram 2) (hproj : ∀ p, (L.toFun p 0, L.toFun p 1) = D.toFun p)
    (hover : ∀ p ∈ D.over, ∀ q, q ≠ p → D.toFun q = D.toFun p → L.toFun q 2 < L.toFun p 2)
    (s t : ℝ) : crv L 0 s - crv L 1 t ∈ ray ↔
      (0, Circle.exp (2 * π * s)) ∈ D.over ∧
        D.toFun (1, Circle.exp (2 * π * t)) = D.toFun (0, Circle.exp (2 * π * s)) := by
  simp only [ray, mem_ofPred_eq, crv_apply, Prod.fst_sub, Prod.snd_sub, sub_eq_zero,
    sub_nonneg, cv]
  constructor
  · rintro ⟨h1, h2, h0⟩
    have hD : D.toFun (1, Circle.exp (2 * π * t)) = D.toFun (0, Circle.exp (2 * π * s)) := by
      rw [← hproj, ← hproj, h1, h0]
    refine ⟨?_, hD⟩
    by_contra hn
    have hq : (1, Circle.exp (2 * π * t)) ∈ D.over := by
      by_contra hq
      exact hn ((D.over_iff' _ _ (exp_ne _ _) hD.symm).2 hq)
    have := hover _ hq _ (exp_ne _ _) hD.symm
    linarith
  · rintro ⟨hp, hD⟩
    have := hover _ hp _ (exp_ne _ _).symm hD
    rw [← hproj, ← hproj] at hD
    simp only [Prod.mk.injEq] at hD
    exact ⟨hD.2.symm, this.le, hD.1.symm⟩

lemma good (D : LinkDiagram 2) (hproj : ∀ p, (L.toFun p 0, L.toFun p 1) = D.toFun p)
    (hover : ∀ p ∈ D.over, ∀ q, q ≠ p → D.toFun q = D.toFun p → L.toFun q 2 < L.toFun p 2) :
    Good (crv L 0) (crv L 1) where
  per_f := crv_per L 0
  per_g := crv_per L 1
  ne x y h := by
    have := L.injective' (Linking.coords_injective
      (show coords (cv L 0 (2 * π * x)) = coords (cv L 1 (2 * π * y)) from h))
    simp at this
  diff_f x := (crv_hasDerivAt L 0 x).differentiableAt
  diff_g x := (crv_hasDerivAt L 1 x).differentiableAt
  tr s t h := by
    obtain ⟨-, hD⟩ := (hit_iff L D hproj hover s t).1 h
    have := D.transversal' 0 1 (2 * π * s) (2 * π * t) (exp_ne _ _) hD.symm
    rw [xdet_eq]
    refine mul_ne_zero (by positivity) ?_
    rwa [velocity_eq L D hproj, velocity_eq L D hproj] at this
  uniq s t t' h h' := by
    obtain ⟨-, hD⟩ := (hit_iff L D hproj hover s t).1 h
    obtain ⟨-, hD'⟩ := (hit_iff L D hproj hover s t').1 h'
    rcases D.double' _ _ _ hD.symm (hD'.symm) with e | e | e
    · exact absurd e (exp_ne _ _)
    · exact absurd e (exp_ne _ _)
    · obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj e).2
      refine ⟨-m, ?_⟩
      push_cast
      have := pi_pos
      field_simp at hm
      nlinarith [hm]

lemma loop_eq (A : ParametrizedKnot) (i : Fin 2) (hA : ∀ z, A z = L.toFun (i, z)) :
    A.loop = arc (crv L i) 0 1 := by
  ext u : 1
  simp only [ParametrizedKnot.loop, loopOf, arc_apply, crv_apply, cv]
  simp [coords, hA]

/-- The crossing formula for every count. -/
theorem pass_eq_sum (hc : IsCount c) (D : LinkDiagram 2)
    (A B : ParametrizedKnot) (hA : ∀ z, A z = L.toFun (0, z)) (hB : ∀ z, B z = L.toFun (1, z))
    (hproj : ∀ p, (L.toFun p 0, L.toFun p 1) = D.toFun p)
    (hover : ∀ p ∈ D.over, ∀ q, q ≠ p → D.toFun q = D.toFun p → L.toFun q 2 < L.toFun p 2)
    (w : Fin 2 × Circle → ℤ) (hw : ∀ p (ε : SignType), D.HasCrossingSign p ε → w p = (ε : ℤ))
    (IBA : Set (Fin 2 × Circle))
    (hIBA : IBA = {p | p ∈ D.over ∧ p.1 = 0 ∧ ∃ q, q.1 = 1 ∧ D.toFun q = D.toFun p}) :
    pass c A.loop B.loop = ∑ᶠ p ∈ IBA, w p := by
  have hg := good L D hproj hover
  obtain ⟨a, ha⟩ := exists_notMem_Z hc hg
  rw [loop_eq L A 0 hA, loop_eq L B 1 hB, pass_eq_S hc hg ha, S]
  have hpi := pi_pos
  refine finsum_mem_eq_of_bijOn (fun s => ((0 : Fin 2), Circle.exp (2 * π * s))) ⟨?_, ?_, ?_⟩ ?_
  · rintro s ⟨⟨t, h⟩, -⟩
    obtain ⟨hp, hD⟩ := (hit_iff L D hproj hover s t).1 h
    rw [hIBA]
    exact ⟨hp, rfl, _, rfl, hD⟩
  · rintro s ⟨-, hs1, hs2⟩ s' ⟨-, hs1', hs2'⟩ e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Prod.mk.inj e).2
    have hm' : s = s' + m := by
      have : 2 * π * (s - s' - m) = 0 := by linarith
      have := (mul_eq_zero.1 this).resolve_left (by positivity)
      linarith
    have : m < 1 := by exact_mod_cast (by linarith : (m : ℝ) < 1)
    have : -1 < m := by exact_mod_cast (by linarith : (-1 : ℝ) < m)
    rw [hm', show m = 0 by omega]; simp
  · rintro ⟨i, z⟩ hp
    rw [hIBA] at hp
    obtain ⟨hp, hi, ⟨j, z'⟩, hj, hD⟩ := hp
    dsimp only at hi hj
    subst hi hj
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective z'
    set s := a + Int.fract (θ / (2 * π) - a)
    have hs : Circle.exp (2 * π * s) = Circle.exp θ := by
      refine Circle.exp_eq_exp.2 ⟨-⌊θ / (2 * π) - a⌋, ?_⟩
      simp only [s, Int.fract]; field_simp; push_cast; ring
    have ht : Circle.exp (2 * π * (θ' / (2 * π))) = Circle.exp θ' := by
      congr 1; field_simp
    refine ⟨s, ⟨⟨θ' / (2 * π), (hit_iff L D hproj hover _ _).2 ?_⟩, ?_, ?_⟩, ?_⟩
    · rw [hs, ht]; exact ⟨hp, hD⟩
    · simp only [s]; linarith [Int.fract_nonneg (θ / (2 * π) - a)]
    · simp only [s]; linarith [Int.fract_lt_one (θ / (2 * π) - a)]
    · simp only [hs]
  · rintro s ⟨⟨t, h⟩, -⟩
    rw [hg.sig_eq h, sign_xdet]
    obtain ⟨hp, hD⟩ := (hit_iff L D hproj hover s t).1 h
    refine (hw _ _ ⟨hp, 1, 2 * π * s, 2 * π * t, rfl, (exp_ne _ _).symm, hD, ?_⟩).symm
    simp only [LinkDiagram.velocity, velocity_eq L D hproj]

end Linking.Crossing

namespace ParametrizedKnot

/-- The combinatorial formula (Chmutov–Duzhin–Mostovoy, Proposition 2.2.1, first sum) for
the passage count: `lk(A, B)` is the sum of the crossing signs over the crossings where `A`
passes over `B` in the projection to the first two coordinates. -/
theorem lkCount_eq_sum_crossing_signs (L : ParametrizedLink 2) (D : LinkDiagram 2)
    (A B : ParametrizedKnot) (hA : ∀ z, A z = L.toFun (0, z)) (hB : ∀ z, B z = L.toFun (1, z))
    (hproj : ∀ p, (L.toFun p 0, L.toFun p 1) = D.toFun p)
    (hover : ∀ p ∈ D.over, ∀ q, q ≠ p → D.toFun q = D.toFun p → L.toFun q 2 < L.toFun p 2)
    (w : Fin 2 × Circle → ℤ) (hw : ∀ p (ε : SignType), D.HasCrossingSign p ε → w p = (ε : ℤ))
    (IBA : Set (Fin 2 × Circle))
    (hIBA : IBA = {p | p ∈ D.over ∧ p.1 = 0 ∧ ∃ q, q.1 = 1 ∧ D.toFun q = D.toFun p}) :
    A.lkCount B = ∑ᶠ p ∈ IBA, w p :=
  Linking.Crossing.pass_eq_sum L Linking.isCount_theCount D A B hA hB hproj hover w hw IBA hIBA

end ParametrizedKnot
