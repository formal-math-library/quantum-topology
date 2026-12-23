/-
Vertex sets of deep directions and short arcs around them.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Arcs.Deep
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Deep directions as vertices

The orbits of finitely many deep directions, with one vector for each direction, form a set on
which a torsion-free group acts freely with finitely many orbits.  Finitely many short arcs of
deep directions cover the directions of depth one, and a short arc holds finitely many vertices.

## Main definitions and results

* `LowDimensionalTopology.Lerf.PlaneVec.Cyc`, `chart`: cyclic order and coordinates near a vector.
* `LowDimensionalTopology.Lerf.PlaneVec.exists_eq_smul_chart`: what lies between two points of a chart.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_arcs`: the covering arcs.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.exists_vertices`: the vertices.
* `LowDimensionalTopology.Lerf.PlaneVec.Lift.finite_chart`: an arc holds finitely many vertices.
-/

open Set MulAction
open scoped MatrixGroups

noncomputable section

namespace LowDimensionalTopology.Lerf.PlaneVec

/-- A vector turned by a right angle. -/
def turn (v : ℝ × ℝ) : ℝ × ℝ := (-v.2, v.1)

/-- The point with coordinate `β` of the chart at a vector. -/
def chart (u : ℝ × ℝ) (β : ℝ) : ℝ × ℝ := u + β • turn u

/-- The directions of three vectors follow each other in the positive sense. -/
def Cyc (a b c : ℝ × ℝ) : Prop := 0 < det₂ a b * det₂ b c * det₂ a c

variable {a b c d u v w : ℝ × ℝ}

theorem det₂_self (v : ℝ × ℝ) : det₂ v v = 0 := by simp only [det₂]; ring

theorem det₂_comm (v w : ℝ × ℝ) : det₂ v w = -det₂ w v := by simp only [det₂]; ring

theorem det₂_smul_left (r : ℝ) (v w : ℝ × ℝ) : det₂ (r • v) w = r * det₂ v w := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

theorem det₂_smul_right (r : ℝ) (v w : ℝ × ℝ) : det₂ v (r • w) = r * det₂ v w := by
  simp only [det₂, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring

/-- Plücker's identity for four vectors. -/
theorem det₂_mul_det₂ (a b c d : ℝ × ℝ) :
    det₂ a c * det₂ b d = det₂ a b * det₂ c d + det₂ a d * det₂ b c := by
  simp only [det₂]; ring

/-- Vectors that span no area have one direction. -/
theorem exists_smul_of_det₂_eq_zero (hu : u ≠ 0) (h : det₂ u v = 0) : ∃ r : ℝ, r • u = v := by
  refine ⟨(u.1 * v.1 + u.2 * v.2) / sqNorm u, ?_⟩
  have hn : sqNorm u ≠ 0 := fun h => hu (sqNorm_eq_zero.1 h)
  simp only [det₂] at h
  refine Prod.ext ?_ ?_ <;> simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_eq_iff hn, sqNorm]
  · linear_combination u.2 * h
  · linear_combination -u.1 * h

theorem det₂_trans (hb : b ≠ 0) (h₁ : det₂ a b = 0) (h₂ : det₂ b c = 0) : det₂ a c = 0 := by
  obtain ⟨r, rfl⟩ := exists_smul_of_det₂_eq_zero hb h₂
  rw [det₂_smul_right, h₁, mul_zero]

theorem cyc_rot (h : Cyc a b c) : Cyc b c a := by
  simp only [Cyc, det₂_comm c a, det₂_comm b a] at h ⊢; linarith

theorem cyc_asymm (h : Cyc a b c) : ¬ Cyc c b a := by
  simp only [Cyc, det₂_comm c b, det₂_comm b a, det₂_comm c a] at h ⊢; linarith

theorem cyc_trans (h₁ : Cyc a b c) (h₂ : Cyc a c d) : Cyc a b d := by
  simp only [Cyc] at h₁ h₂ ⊢
  have hB : det₂ a c ≠ 0 := fun h => by simp [h] at h₁
  refine pos_of_mul_pos_right ?_ (sq_nonneg (det₂ a c))
  rw [show det₂ a c ^ 2 * (det₂ a b * det₂ b d * det₂ a d) =
    det₂ a c * det₂ a b * det₂ a d * (det₂ a c * det₂ b d) by ring, det₂_mul_det₂ a b c d,
    show det₂ a c * det₂ a b * det₂ a d * (det₂ a b * det₂ c d + det₂ a d * det₂ b c) =
      det₂ a b ^ 2 * (det₂ a c * det₂ c d * det₂ a d) +
        det₂ a d ^ 2 * (det₂ a b * det₂ b c * det₂ a c) by ring]
  have hA : det₂ a b ≠ 0 := fun h => by simp [h] at h₁
  positivity

theorem cyc_or_cyc (hab : det₂ a b ≠ 0) (hbc : det₂ b c ≠ 0) (hac : det₂ a c ≠ 0) :
    Cyc a b c ∨ Cyc c b a := by
  rcases (mul_ne_zero (mul_ne_zero hab hbc) hac).lt_or_gt with h | h
  · right
    simp only [Cyc, det₂_comm c b, det₂_comm b a, det₂_comm c a]; linarith
  · exact Or.inl h

theorem cyc_smul {r s t : ℝ} (hr : r ≠ 0) (hs : s ≠ 0) (ht : t ≠ 0) :
    Cyc (r • a) (s • b) (t • c) ↔ Cyc a b c := by
  simp only [Cyc, det₂_smul_left, det₂_smul_right]
  rw [show s * (r * det₂ a b) * (t * (s * det₂ b c)) * (t * (r * det₂ a c)) =
    (r * s * t) ^ 2 * (det₂ a b * det₂ b c * det₂ a c) by ring]
  exact mul_pos_iff_of_pos_left (pow_two_pos_of_ne_zero (mul_ne_zero (mul_ne_zero hr hs) ht))

theorem cyc_act (A : SL(2, ℝ)) : Cyc (act A a) (act A b) (act A c) ↔ Cyc a b c := by
  simp only [Cyc, det₂_act]

theorem sqNorm_chart_sub (u : ℝ × ℝ) (β : ℝ) : sqNorm (chart u β - u) = β ^ 2 * sqNorm u := by
  simp only [chart, add_sub_cancel_left, sqNorm_smul]
  simp only [sqNorm, turn]; ring

/-- Coordinates in the chart at a unit vector. -/
theorem eq_dot_smul_add (hu : sqNorm u = 1) (z : ℝ × ℝ) :
    z = (u.1 * z.1 + u.2 * z.2) • u + det₂ u z • turn u := by
  simp only [sqNorm] at hu
  refine Prod.ext ?_ ?_ <;>
    simp only [det₂, turn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  · linear_combination -z.1 * hu
  · linear_combination -z.2 * hu

theorem det₂_chart_chart (hu : sqNorm u = 1) (p q : ℝ) :
    det₂ (chart u p) (chart u q) = q - p := by
  simp only [sqNorm] at hu
  simp only [det₂, chart, turn, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    smul_eq_mul]
  linear_combination (q - p) * hu

/-- A direction between two points of a chart is in the chart, between them. -/
theorem exists_eq_smul_chart (hu : sqNorm u = 1) {p q : ℝ} (hpq : p < q)
    (h : Cyc (chart u p) v (chart u q)) :
    ∃ α : ℝ, α ≠ 0 ∧ ∃ γ, p < γ ∧ γ < q ∧ v = α • chart u γ := by
  set α := u.1 * v.1 + u.2 * v.2
  set β := det₂ u v with hβ
  have hu' := hu
  simp only [sqNorm] at hu'
  have e1 : det₂ (chart u p) v = β - p * α := by
    simp only [hβ, det₂, chart, turn, α, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  have e2 : det₂ v (chart u q) = q * α - β := by
    simp only [hβ, det₂, chart, turn, α, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    ring
  rw [Cyc, det₂_chart_chart hu, e1, e2] at h
  have h' : 0 < (β - p * α) * (q * α - β) := pos_of_mul_pos_left h (sub_pos.2 hpq).le
  have hα : α ≠ 0 := fun h0 => by rw [h0] at h'; nlinarith [sq_nonneg β]
  have key : 0 < (β / α - p) * (q - β / α) := by
    have e : (β / α - p) * (q - β / α) = (β - p * α) * (q * α - β) / α ^ 2 := by field_simp
    rw [e]; exact div_pos h' (pow_two_pos_of_ne_zero hα)
  refine ⟨α, hα, β / α, ?_, ?_, ?_⟩
  · by_contra hle
    nlinarith [not_lt.1 hle]
  · by_contra hle
    nlinarith [not_lt.1 hle]
  · rw [chart, smul_add, smul_smul, mul_div_cancel₀ _ hα]
    exact eq_dot_smul_add hu v

namespace Lift

variable {G : Type*} [Group G] (L : Lift G)

/-- The matrix of the inverse undoes the matrix up to sign. -/
theorem exists_sign_inv_act (g : G) :
    ∃ s : ℝ, s ^ 2 = 1 ∧ ∀ v, act (L.mat g⁻¹) (act (L.mat g) v) = s • v := by
  obtain ⟨s, hs, h⟩ := L.exists_sign g⁻¹ g
  rw [inv_mul_cancel] at h
  have hss : s * s = 1 := by rw [← sq, hs]
  rcases L.mat_one with h1 | h1
  · refine ⟨s, hs, fun v => ?_⟩
    have := congrArg (s • ·) (h v)
    simp only [h1, act_one, smul_smul, hss, one_smul] at this
    exact this.symm
  · refine ⟨-s, by rw [neg_sq, hs], fun v => ?_⟩
    have := congrArg (s • ·) (h v)
    simp only [h1, act_neg, act_one, smul_smul, hss, one_smul, smul_neg] at this
    rw [neg_smul, this]

theorem IsDeep.ne_zero {L : Lift G} (h : L.IsDeep v) : v ≠ 0 :=
  let ⟨_, _, hd⟩ := h; hd.1

/-- **Covering arcs.**  Finitely many short arcs of deep directions cover those of depth one. -/
theorem exists_arcs : ∃ t : ℝ, 0 < t ∧ ∃ ε : ℝ, 0 < ε ∧ ∃ U : Finset (ℝ × ℝ),
    (∀ u ∈ U, sqNorm u = 1 ∧ ∀ β, |β| ≤ t → L.Deep ε (chart u β)) ∧
    ∀ z, L.Deep 1 z → ∃ u ∈ U, ∃ α : ℝ, α ≠ 0 ∧ ∃ β, |β| < t ∧ z = α • chart u β := by
  classical
  obtain ⟨η, hη, ε, hε, hnear⟩ := L.exists_deep_nhds one_pos
  set t := min 1 η
  have ht : 0 < t := lt_min one_pos hη
  have hsqc : Continuous sqNorm := by unfold sqNorm; fun_prop
  set K := {u : ℝ × ℝ | sqNorm u = 1 ∧ L.Deep 1 u} with hK
  have hKc : IsCompact K := by
    have e : K = {u | sqNorm u = 1} ∩
        ⋂ g, {u | 1 * sqNorm u ≤ sqNorm (act (L.mat g) u)} := by
      ext u
      refine ⟨fun h => ⟨h.1, mem_iInter.2 h.2.2⟩, fun h => ⟨h.1, ?_, mem_iInter.1 h.2⟩⟩
      rintro rfl
      simp [sqNorm] at h
    rw [e]
    refine ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
      (isCompact_Icc (a := (-1 : ℝ)) (b := 1))).of_isClosed_subset
      ((isClosed_eq hsqc continuous_const).inter (isClosed_iInter fun g =>
        isClosed_le (continuous_const.mul hsqc) (hsqc.comp (by unfold act; fun_prop))))
      fun v hv => ?_
    have hv' : v.1 ^ 2 + v.2 ^ 2 = 1 := hv.1
    exact ⟨abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) zero_le_one),
      abs_le.1 (abs_le_of_sq_le_sq (by nlinarith) zero_le_one)⟩
  obtain ⟨U, hU, hcov⟩ := hKc.elim_nhds_subcover
    (fun u => {z : ℝ × ℝ | |det₂ u z| < t * |u.1 * z.1 + u.2 * z.2|})
    fun u hu => (isOpen_lt (by unfold det₂; fun_prop) (by fun_prop)).mem_nhds (by
      have : u.1 * u.1 + u.2 * u.2 = 1 := by rw [← hu.1, sqNorm]; ring
      simp [det₂_self, this, ht])
  refine ⟨t, ht, ε, hε, U, fun u hu => ⟨(hU u hu).1, fun β hβ => hnear u _ (hU u hu).2 ?_⟩,
    fun z hz => ?_⟩
  · rw [sqNorm_chart_sub]
    refine mul_le_mul_of_nonneg_right ?_ (sqNorm_nonneg u)
    calc β ^ 2 ≤ t ^ 2 := sq_le_sq' (abs_le.1 hβ).1 (abs_le.1 hβ).2
      _ ≤ t * 1 := by rw [sq]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) ht.le
      _ ≤ η := by rw [mul_one]; exact min_le_right _ _
  · set r := (√(sqNorm z))⁻¹
    have hr : 0 < r := inv_pos.2 (Real.sqrt_pos.2 hz.sqNorm_pos)
    have hzK : r • z ∈ K := ⟨by
      rw [sqNorm_smul, inv_pow, Real.sq_sqrt (sqNorm_nonneg z), inv_mul_cancel₀ hz.sqNorm_pos.ne'],
      hz.smul hr.ne'⟩
    obtain ⟨u, hu, hmem⟩ := mem_iUnion₂.1 (hcov hzK)
    simp only [mem_ofPred_eq, det₂_smul_right, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hmem
    rw [show u.1 * (r * z.1) + u.2 * (r * z.2) = r * (u.1 * z.1 + u.2 * z.2) by ring, abs_mul,
      abs_mul, mul_left_comm] at hmem
    have hlt := lt_of_mul_lt_mul_left hmem (abs_nonneg r)
    have hα : u.1 * z.1 + u.2 * z.2 ≠ 0 := fun h0 => by
      rw [h0, abs_zero, mul_zero] at hlt
      exact absurd hlt (not_lt.2 (abs_nonneg _))
    refine ⟨u, hu, _, hα, det₂ u z / (u.1 * z.1 + u.2 * z.2), ?_, ?_⟩
    · rwa [abs_div, div_lt_iff₀ (abs_pos.2 hα)]
    · rw [chart, smul_add, smul_smul, mul_div_cancel₀ _ hα]
      exact eq_dot_smul_add (hU u hu).1 z

/-- A free action has an equivariant map to the group. -/
theorem exists_equivariant {V : Type*} [MulAction G V]
    (hfree : ∀ (g : G) (x : V), g • x = x → g = 1) :
    ∃ τ : V → G, ∀ g x, τ (g • x) = g * τ x := by
  set r : V → V := fun x => (Quotient.mk (orbitRel G V) x).out
  have h : ∀ x, ∃ g : G, g • r x = x := fun x => by
    obtain ⟨g, hg⟩ := Quotient.mk_out (s := orbitRel G V) x
    exact ⟨g⁻¹, inv_smul_eq_iff.2 hg.symm⟩
  choose τ hτ using h
  refine ⟨τ, fun g x => ?_⟩
  have hr : r (g • x) = r x :=
    congrArg Quotient.out (Quotient.sound (s := orbitRel G V) ⟨g, rfl⟩)
  have h1 := hτ (g • x)
  rw [hr] at h1
  refine (inv_mul_eq_one.1 (hfree ((g * τ x)⁻¹ * τ (g • x)) (r x) ?_)).symm
  rw [mul_smul, inv_smul_eq_iff, h1, mul_smul, hτ]

/-- **The vertices.**  The orbits of finitely many deep directions, each with one vector, with a
label that carries each back to depth one. -/
theorem exists_vertices {G : Type} [Group G] (L : Lift G)
    (htor : ∀ (g : G) (n : ℕ), 0 < n → g ^ n = 1 → g = 1) (Q : Finset (ℝ × ℝ))
    (hQ : ∀ q ∈ Q, L.IsDeep q) :
    ∃ (V : Type) (_ : MulAction G V) (vec : V → ℝ × ℝ) (Ψ : V → G),
      (∀ x, L.IsDeep (vec x)) ∧
      (∀ (g : G) (x : V), ∃ s : ℝ, s ^ 2 = 1 ∧ vec (g • x) = s • act (L.mat g) (vec x)) ∧
      (∀ x y, det₂ (vec x) (vec y) = 0 → x = y) ∧
      (∀ q ∈ Q, ∀ g, ∃ x, det₂ (vec x) (act (L.mat g) q) = 0) ∧
      (∀ (g : G) (x : V), g • x = x → g = 1) ∧
      (∃ S : Finset V, S.card ≤ Q.card ∧ ∀ x : V, ∃ g : G, ∃ q ∈ S, g • q = x) ∧
      (∀ (g : G) (x : V), Ψ (g • x) = g * Ψ x) ∧ ∀ x, L.Deep 1 (act (L.mat (Ψ x)⁻¹) (vec x)) := by
  classical
  set f : G × Q → ℝ × ℝ := fun p => act (L.mat p.1) p.2
  have hf : ∀ p, L.IsDeep (f p) := fun p => (hQ _ p.2.2).act p.1
  let R : Setoid (G × Q) :=
    ⟨fun a b => det₂ (f a) (f b) = 0, fun a => det₂_self _, fun {a b} h => by
      rw [det₂_comm, h, neg_zero], fun {a b c} h h' => det₂_trans (hf b).ne_zero h h'⟩
  let V := Quotient R
  have hsmul : ∀ (g : G) (a : G × Q), ∃ s : ℝ, s ^ 2 = 1 ∧
      f (g * a.1, a.2) = s • act (L.mat g) (f a) := fun g a => by
    obtain ⟨s, hs, h⟩ := L.exists_sign g a.1
    exact ⟨s, hs, h _⟩
  let act' : MulAction G V :=
    { smul := fun g => Quotient.map (fun a => (g * a.1, a.2)) fun a b h => by
        obtain ⟨s, -, hs⟩ := hsmul g a
        obtain ⟨s', -, hs'⟩ := hsmul g b
        show det₂ _ _ = 0
        rw [hs, hs', det₂_smul_left, det₂_smul_right, det₂_act, show det₂ (f a) (f b) = 0 from h]
        ring
      one_smul := fun x => Quotient.inductionOn x fun a =>
        congrArg (Quotient.mk R) (Prod.ext (one_mul _) rfl)
      mul_smul := fun g h x => Quotient.inductionOn x fun a =>
        congrArg (Quotient.mk R) (Prod.ext (mul_assoc _ _ _) rfl) }
  have hfree : ∀ (g : G) (x : V), g • x = x → g = 1 := by
    intro g x
    induction x using Quotient.inductionOn with
    | h a =>
      intro h
      have h1 : det₂ (f a) (f (g * a.1, a.2)) = 0 := by
        rw [det₂_comm, neg_eq_zero]; exact Quotient.exact h
      obtain ⟨s, hs, e⟩ := hsmul g a
      obtain ⟨r, hr⟩ := exists_smul_of_det₂_eq_zero (hf a).ne_zero h1
      refine L.eq_one_of_act_eq_smul htor (hf a) (t := s * r) ?_
      rw [← smul_smul, hr, e, smul_smul, ← sq, hs, one_smul]
  obtain ⟨τ, hτ⟩ := exists_equivariant hfree
  set vec0 : V → ℝ × ℝ := fun x => f x.out
  set base : V → V := fun x => (τ x)⁻¹ • x
  have hbase : ∀ (g : G) (x : V), base (g • x) = base x := fun g x => by
    simp only [base, hτ, mul_inv_rev, mul_smul, inv_smul_smul]
  have hd1 : ∀ x : V, ∃ h : G, L.Deep 1 (act (L.mat h⁻¹) (vec0 x)) := fun x => by
    obtain ⟨h, hh⟩ := (hf x.out).exists_deep_one
    exact ⟨h⁻¹, by rwa [inv_inv]⟩
  choose lab hlab using hd1
  set vec : V → ℝ × ℝ := fun x => act (L.mat (τ x)) (vec0 (base x))
  have hmk : ∀ x, det₂ (vec x) (vec0 x) = 0 := fun x => by
    obtain ⟨s, hs, e⟩ := hsmul (τ x) (base x).out
    have h1 : det₂ (f (τ x * (base x).out.1, (base x).out.2)) (f x.out) = 0 := by
      refine Quotient.exact (s := R) ?_
      rw [Quotient.out_eq]
      calc Quotient.mk R (τ x * (base x).out.1, (base x).out.2)
          = τ x • Quotient.mk R (base x).out := rfl
        _ = x := by rw [Quotient.out_eq, smul_inv_smul]
    rw [e, det₂_smul_left, mul_eq_zero] at h1
    exact h1.resolve_left fun h => by simp [h] at hs
  refine ⟨V, act', vec, fun x => τ x * lab (base x), fun x => (hf _).act _, fun g x => ?_,
    fun x y h => ?_, fun q hq g => ⟨Quotient.mk R (g, ⟨q, hq⟩), ?_⟩, hfree,
    ⟨Finset.univ.image fun q : Q => Quotient.mk R (1, q), ?_, fun x => ?_⟩,
    fun g x => by simp only [hτ, hbase, mul_assoc], fun x => ?_⟩
  · simp only [vec, hτ, hbase]
    obtain ⟨s, hs, e⟩ := L.exists_sign g (τ x)
    exact ⟨s, hs, e _⟩
  · rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    refine Quotient.sound (show det₂ (vec0 x) (vec0 y) = 0 from det₂_trans (b := vec x)
      ((hf _).act _).ne_zero ?_ (det₂_trans (b := vec y) ((hf _).act _).ne_zero h (hmk y)))
    rw [det₂_comm, neg_eq_zero]
    exact hmk x
  · exact det₂_trans (hf _).ne_zero (hmk _)
      (Quotient.mk_out (s := R) (g, ⟨q, hq⟩))
  · exact Finset.card_image_le.trans_eq (by simp)
  · induction x using Quotient.inductionOn with
    | h a =>
      exact ⟨a.1, Quotient.mk R (1, a.2), Finset.mem_image.2 ⟨a.2, Finset.mem_univ _, rfl⟩,
        congrArg (Quotient.mk R) (Prod.ext (mul_one _) rfl)⟩
  · obtain ⟨s, hs, e⟩ := L.exists_sign (lab (base x))⁻¹ (τ x)⁻¹
    obtain ⟨s', hs', e'⟩ := L.exists_sign_inv_act (τ x)
    rw [mul_inv_rev, e, e', act_smul, smul_smul]
    exact (hlab _).smul (mul_ne_zero (fun h => by simp [h] at hs) fun h => by simp [h] at hs')

/-- An arc of deep directions holds finitely many vertices. -/
theorem finite_chart {V : Type*} [MulAction G V] {vec : V → ℝ × ℝ} {S : Finset V} {t ε : ℝ}
    (hε : 0 < ε) (hdeep : ∀ x, L.IsDeep (vec x))
    (hvec : ∀ (g : G) x, ∃ s : ℝ, s ^ 2 = 1 ∧ vec (g • x) = s • act (L.mat g) (vec x))
    (hS : ∀ x, ∃ g : G, ∃ q ∈ S, g • q = x) (hu : ∀ β, |β| ≤ t → L.Deep ε (chart u β)) :
    {x | ∃ α : ℝ, α ≠ 0 ∧ ∃ β, |β| ≤ t ∧ vec x = α • chart u β}.Finite := by
  choose e he hd using hdeep
  refine ((S.finite_toSet.biUnion fun q _ =>
    (L.finite_deep_deep (lt_min (he q) hε)).image (· • q))).subset ?_
  rintro x ⟨α, hα, β, hβ, hx⟩
  obtain ⟨g, q, hq, rfl⟩ := hS x
  refine mem_biUnion hq ⟨g, ⟨vec q, (hd q).mono (min_le_left _ _), ?_⟩, rfl⟩
  obtain ⟨s, hs, h⟩ := hvec g q
  rw [h] at hx
  have : act (L.mat g) (vec q) = (s * α) • chart u β := by
    rw [← smul_smul, ← hx, smul_smul, ← sq, hs, one_smul]
  rw [this]
  exact ((hu β hβ).smul (mul_ne_zero (fun h => by simp [h] at hs) hα)).mono (min_le_right _ _)

end Lift

end LowDimensionalTopology.Lerf.PlaneVec
