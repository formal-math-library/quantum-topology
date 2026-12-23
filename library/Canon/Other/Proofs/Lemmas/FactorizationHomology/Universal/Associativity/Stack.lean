import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Scale
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.LoopRelations.Shrink
import Mathlib.Analysis.Convex.Contractible

/-!
# Stacks of discs on the west ray of a puncture

Discs inside the marked disc at a puncture, pushed away by scalings of the depth, and a pushed
family beyond them form stacks on the west ray. In the factors of the scalings and the centres and
radii of the discs, both multiplied by the factors, the conditions on a stack are linear, so stacks
of one order form a convex, hence simply connected, space.

## Main definitions

* `Canon.DiscEmbeddings.stackSet`: the parameters of stacks of a number of discs in a given order.
* `Canon.DiscEmbeddings.stack`: the family of discs of a stack and a family beyond it.

## Main results

* `Canon.DiscEmbeddings.homotopic_of_follows`: two paths through stacks with the same ends are
  homotopic.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon.DiscEmbeddings

universe u

/-- The parameters of a stack: for each disc the factor of the depths, the centre and the radius,
both in the marked disc and times the factor, and the factor of the depths of the family beyond. -/
abbrev StackData (n : ℕ) : Type := (Fin n → ℝ × ℝ × ℝ) × ℝ

/-- The parameters for which the discs lie in the marked disc scaled, each after the first deeper
than those before, and the first deeper than the family beyond. -/
def stackSet (n : ℕ) : Set (StackData n) :=
  {p | (1 / 4 ≤ p.2 ∧ p.2 ≤ 1) ∧
    (∀ i, 1 / 4 ≤ (p.1 i).1 ∧ (p.1 i).1 ≤ 1 ∧ 0 < (p.1 i).2.2 ∧
      (p.1 i).2.1 + (p.1 i).2.2 ≤ (p.1 i).1 ∧ (p.1 i).2.2 - (p.1 i).2.1 ≤ (p.1 i).1 ∧
      3 * p.2 / 8 ≤ (p.1 i).1 / 2 + ((p.1 i).2.1 - (p.1 i).2.2) / 8) ∧
    ∀ i j, i < j → (p.1 i).1 / 2 + ((p.1 i).2.1 + (p.1 i).2.2) / 8 ≤
      (p.1 j).1 / 2 + ((p.1 j).2.1 - (p.1 j).2.2) / 8}

theorem convex_stackSet (n : ℕ) : Convex ℝ (stackSet n) := by
  intro p hp q hq a b ha hb hab
  obtain rfl : a = 1 - b := by linarith
  have key : ∀ {x y z w : ℝ}, x ≤ y → z ≤ w → (1 - b) * x + b * z ≤ (1 - b) * y + b * w :=
    fun h h' => add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb)
  refine ⟨⟨?_, ?_⟩, fun i => ?_, fun i j h => ?_⟩
  · have := key hp.1.1 hq.1.1
    simp; linarith
  · have := key hp.1.2 hq.1.2
    simp; linarith
  · obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hp.2.1 i
    obtain ⟨g₁, g₂, g₃, g₄, g₅, g₆⟩ := hq.2.1 i
    have k₁ := key h₁ g₁
    have k₂ := key h₂ g₂
    have k₄ := key h₄ g₄
    have k₅ := key h₅ g₅
    have k₆ := key h₆ g₆
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    refine ⟨by linarith, by linarith, ?_, by linarith, by linarith, by linarith⟩
    rcases eq_or_lt_of_le hb with rfl | hb'
    · simpa using h₃
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha h₃.le) (mul_pos hb' g₃)
  · have := key (hp.2.2 i j h) (hq.2.2 i j h)
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    linarith

/-- The straight segment between two stacks of one order. -/
def stackSegment {n : ℕ} (p q : stackSet n) : Path p q where
  toFun t := ⟨(1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1,
    convex_stackSet n p.2 q.2 (by linarith [t.2.2]) t.2.1 (by ring)⟩
  source' := Subtype.ext (by simp)
  target' := Subtype.ext (by simp)

theorem stackSegment_apply {n : ℕ} (p q : stackSet n) (t : I) :
    (stackSegment p q t).1 = (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 :=
  rfl

theorem stackSet_simplyConnected {n : ℕ} (p : stackSet n) : SimplyConnectedSpace (stackSet n) :=
  have := (convex_stackSet n).contractibleSpace ⟨p.1, p.2⟩
  inferInstance

theorem stackSet_factor_bounds {n : ℕ} (p : stackSet n) (i : Fin n) :
    1 / 4 ≤ (p.1.1 i).1 ∧ (p.1.1 i).1 ≤ 1 :=
  ⟨(p.2.2.1 i).1, (p.2.2.1 i).2.1⟩

theorem stackSet_factor_ne_zero {n : ℕ} (p : stackSet n) (i : Fin n) : (p.1.1 i).1 ≠ 0 := by
  linarith [(stackSet_factor_bounds p i).1]

/-- A disc of a stack inside the marked disc, before it is pushed. -/
def stackConfiguration {n : ℕ} (p : stackSet n) (i : Fin n) : DiscConfiguration 1 1 where
  target := id
  centre _ := (((p.1.1 i).2.1 / (p.1.1 i).1 : ℝ) : ℂ)
  scale _ := (((p.1.1 i).2.2 / (p.1.1 i).1 : ℝ) : ℂ)
  scale_ne_zero _ := Complex.ofReal_ne_zero.2
    (div_ne_zero (p.2.2.1 i).2.2.1.ne' (stackSet_factor_ne_zero p i))
  inside _ := by
    obtain ⟨h₁, -, h₃, h₄, h₅, -⟩ := p.2.2.1 i
    have hl : 0 < (p.1.1 i).1 := by linarith
    rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_div,
      abs_of_pos hl, abs_of_pos h₃, ← add_div, div_le_one hl, ← le_sub_iff_add_le, abs_le]
    constructor <;> linarith
  separated i j h _ := absurd (Subsingleton.elim i j) h

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {n r N : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

/-- One disc of a stack. -/
def stackDisc (p : stackSet n) (i : Fin n) :
    DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) 1 :=
  d.scaleStage (p.1.1 i).1 ((stackConfiguration p i).precomp d.punctureInterval.disc)

/-- The family beyond a stack. -/
def stackRest (p : stackSet n) :
    DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r :=
  d.scaleStage p.1.2 (d.punctureInterval.pushStage 1 e)

/-- The points of a stack and the family beyond it. -/
def stackPoint (p : stackSet n) (s : Fin n ⊕ Fin r) (z : PlaneDisc) : ({d.centrePoint}ᶜ : Set S) :=
  Sum.elim (fun i => (d.stackDisc p i).1 (0, z)) (fun j => (d.stackRest e p).1 (j, z)) s

theorem continuous_stackPoint_apply (p : stackSet n) (s : Fin n ⊕ Fin r) :
    Continuous (d.stackPoint e p s) := by
  rcases s with i | j
  · exact (d.stackDisc p i).1.continuous.comp (Continuous.prodMk_right 0)
  · exact (d.stackRest e p).1.continuous.comp (Continuous.prodMk_right j)

theorem depth_stackPoint_inl (p : stackSet n) (i : Fin n) (z : PlaneDisc) :
    3 / 4 - d.radius (d.stackPoint e p (.inl i) z : S) ∈
      Ioo ((p.1.1 i).1 / 2 + ((p.1.1 i).2.1 - (p.1.1 i).2.2) / 8)
        ((p.1.1 i).1 / 2 + ((p.1.1 i).2.1 + (p.1.1 i).2.2) / 8) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, -⟩ := p.2.2.1 i
  set c := (p.1.1 i).1
  set m := (p.1.1 i).2.1
  set s := (p.1.1 i).2.2
  have hc : 0 < c := by linarith
  have hm : ((-(1 / 4 : ℂ) + 1 / 8 * (((m / c : ℝ) : ℂ) + ((s / c : ℝ) : ℂ) * z))) ∈
      ball (0 : ℂ) 1 := by
    simpa [stackConfiguration, c, m, s] using
      (orbitPoint_mem norm_one ((stackConfiguration p i).mem_ball 0 z)).1
  have hb : d.radius (d.stackPoint e p (.inl i) z : S) = pushRadius (2 - 2 * c)
      ‖-(1 / 4 : ℂ) + 1 / 8 * (((m / c : ℝ) : ℂ) + ((s / c : ℝ) : ℂ) * z)‖ := by
    refine (d.radius_scalePush h₁ h₂ _).trans ?_
    rw [show ((((stackConfiguration p i).precomp d.punctureInterval.disc).1 (0, z)) : S) =
        d.coord.symm (-(1 / 4 : ℂ) + 1 / 8 * (((m / c : ℝ) : ℂ) + ((s / c : ℝ) : ℂ) * z)) from
      d.punctureInterval_disc _, d.radius_coord_symm hm]
  rw [hb]
  have hsplit : (-(1 / 4 : ℂ) + 1 / 8 * (((m / c : ℝ) : ℂ) + ((s / c : ℝ) : ℂ) * z)) =
      ((-(1 / 4) + m / c / 8 : ℝ) : ℂ) + ((s / c / 8 : ℝ) : ℂ) * z := by
    push_cast; ring
  have hneg : -(1 / 4 : ℝ) + m / c / 8 ≤ 0 := by
    have : m / c ≤ 1 := (div_le_one hc).2 (by linarith)
    linarith
  have hs : 0 < s / c / 8 := by positivity
  have hz : ‖(z : ℂ)‖ < 1 := mem_ball_zero_iff.1 z.2
  have hx : ‖((-(1 / 4) + m / c / 8 : ℝ) : ℂ)‖ = 1 / 4 - m / c / 8 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hneg]; ring
  have hy : ‖((s / c / 8 : ℝ) : ℂ) * z‖ < s / c / 8 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs]
    exact mul_lt_of_lt_one_right hs hz
  have hup := norm_add_le ((-(1 / 4) + m / c / 8 : ℝ) : ℂ) (((s / c / 8 : ℝ) : ℂ) * z)
  have hlo := norm_sub_le (((-(1 / 4) + m / c / 8 : ℝ) : ℂ) + ((s / c / 8 : ℝ) : ℂ) * z)
    (((s / c / 8 : ℝ) : ℂ) * z)
  rw [add_sub_cancel_right] at hlo
  rw [hx] at hup hlo
  rw [← hsplit] at hup hlo
  have hsm : (s - m) / c ≤ 1 := (div_le_one hc).2 h₅
  rw [sub_div] at hsm
  rw [pushRadius_of_le (by linarith)]
  have ea : m = c * (m / c) := by field_simp
  have eb : s = c * (s / c) := by field_simp
  constructor <;> nlinarith

theorem depth_stackPoint_inr (p : stackSet n) (j : Fin r) (z : PlaneDisc) :
    3 / 4 - d.radius (d.stackPoint e p (.inr j) z : S) < 3 * p.1.2 / 8 := by
  obtain ⟨h₀, h₁⟩ := p.2.1
  set y := e.1 (j, z)
  have hy := d.radius_pos y.2
  rw [show d.radius (d.stackPoint e p (.inr j) z : S) =
      pushRadius (2 - 2 * p.1.2) (pushRadius 1 (d.radius y)) from
    (d.radius_scalePush h₀ h₁ _).trans
      (congrArg _ (d.radius_pushPoint zero_le_one one_le_two y.2))]
  have h := lt_pushRadius_one hy
  rcases le_total (pushRadius 1 (d.radius y)) (3 / 4) with h' | h'
  · rw [pushRadius_of_le h']
    nlinarith
  · rw [pushRadius_of_ge h']
    linarith

theorem eq_of_stackPoint_eq (p : stackSet n) {s s' : Fin n ⊕ Fin r} {z w : PlaneDisc}
    (h : d.stackPoint e p s z = d.stackPoint e p s' w) : s = s' ∧ z = w := by
  have hr : d.radius (d.stackPoint e p s z : S) = d.radius (d.stackPoint e p s' w : S) := by rw [h]
  rcases s with i | i <;> rcases s' with j | j
  · have hi := d.depth_stackPoint_inl e p i z
    have hj := d.depth_stackPoint_inl e p j w
    rw [hr] at hi
    rcases lt_trichotomy i j with hij | rfl | hij
    · linarith [hi.2, hj.1, p.2.2.2 i j hij]
    · have := (d.stackDisc p i).2.1.injective (a₁ := (0, z)) (a₂ := (0, w)) h
      exact ⟨rfl, congrArg Prod.snd this⟩
    · linarith [hj.2, hi.1, p.2.2.2 j i hij]
  · have hi := d.depth_stackPoint_inl e p i z
    rw [hr] at hi
    linarith [hi.1, d.depth_stackPoint_inr e p j w, (p.2.2.1 i).2.2.2.2.2]
  · have hj := d.depth_stackPoint_inl e p j w
    rw [← hr] at hj
    linarith [hj.1, d.depth_stackPoint_inr e p i z, (p.2.2.1 j).2.2.2.2.2]
  · have := (d.stackRest e p).2.1.injective (a₁ := (i, z)) (a₂ := (j, w)) h
    exact ⟨congrArg (Sum.inr ∘ Prod.fst) this, congrArg Prod.snd this⟩

variable {c : Fin N → Fin n ⊕ Fin r} (hc : Function.Injective c)

/-- The family of discs of a stack and a family beyond it, numbered by `c`. -/
def stack (p : stackSet n) :
    DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) N :=
  ⟨⟨fun q => d.stackPoint e p (c q.1) q.2,
    continuous_prod_of_discrete_left.2 fun i => d.continuous_stackPoint_apply e p (c i)⟩,
    isPositiveEmbedding_of_singleDisc (fun i => by
      obtain ⟨g, hg⟩ : ∃ g : DiscEmbeddings
          (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) 1,
          ∀ z, d.stackPoint e p (c i) z = g.1 (0, z) := by
        rcases c i with j | j
        · exact ⟨d.stackDisc p j, fun _ => rfl⟩
        · refine ⟨(DiscConfiguration.select j).precomp (d.stackRest e p), fun z => ?_⟩
          rw [DiscConfiguration.precomp_apply, DiscConfiguration.toFun_select]
          rfl
      convert g.2 using 1
      refine ContinuousMap.ext fun ⟨k, z⟩ => ?_
      obtain rfl := Subsingleton.elim k 0
      exact hg z)
      fun ⟨i, z⟩ ⟨j, w⟩ h => Prod.ext (hc (d.eq_of_stackPoint_eq e p h).1)
        (d.eq_of_stackPoint_eq e p h).2⟩

theorem stack_apply (p : stackSet n) (i : Fin N) (z : PlaneDisc) :
    (d.stack e hc p).1 (i, z) = d.stackPoint e p (c i) z :=
  rfl

theorem continuous_scalePush {X : Type*} [TopologicalSpace X] {f : X → ℝ}
    {g : X → ({d.centrePoint}ᶜ : Set S)} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => d.scalePush (f x) (g x) := by
  have h₁ : Continuous fun x => firstTime (f x) :=
    (continuous_projIcc (h := zero_le_one (α := ℝ))).comp
      (continuous_const.sub (continuous_const.mul hf))
  have h₂ : Continuous fun x => secondTime (f x) :=
    (continuous_projIcc (h := zero_le_one (α := ℝ))).comp
      (continuous_const.sub (continuous_const.mul hf))
  exact d.puncturePush.continuous.comp (h₂.prodMk (d.puncturePush.continuous.comp (h₁.prodMk hg)))

theorem continuous_stackPoint (s : Fin n ⊕ Fin r) :
    Continuous fun q : stackSet n × PlaneDisc => d.stackPoint e q.1 s q.2 := by
  have hp : Continuous fun q : stackSet n × PlaneDisc => (q.1 : StackData n) :=
    continuous_subtype_val.comp continuous_fst
  rcases s with i | j
  · have hv : Continuous fun q : stackSet n × PlaneDisc => q.1.1.1 i :=
      (continuous_apply i).comp hp.fst
    have hne : ∀ q : stackSet n × PlaneDisc, (q.1.1.1 i).1 ≠ 0 :=
      fun q => stackSet_factor_ne_zero q.1 i
    have hu : Continuous fun q : stackSet n × PlaneDisc =>
        (((q.1.1.1 i).2.1 / (q.1.1.1 i).1 : ℝ) : ℂ) +
          (((q.1.1.1 i).2.2 / (q.1.1.1 i).1 : ℝ) : ℂ) * (q.2 : ℂ) :=
      (Complex.continuous_ofReal.comp (hv.snd.fst.div hv.fst hne)).add
        ((Complex.continuous_ofReal.comp (hv.snd.snd.div hv.fst hne)).mul
          (continuous_subtype_val.comp continuous_snd))
    exact d.continuous_scalePush hv.fst (d.punctureInterval.disc.1.continuous.comp
      ((continuous_const (y := (0 : Fin 1))).prodMk (hu.subtype_mk fun q =>
        (stackConfiguration q.1 i).mem_ball 0 q.2)))
  · exact d.continuous_scalePush hp.snd ((d.punctureInterval.pushStage 1 e).1.continuous.comp
      ((continuous_const (y := j)).prodMk continuous_snd))

theorem continuous_stack : Continuous (d.stack e hc) := by
  refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
  have h : Continuous fun q : Fin N × (stackSet n × PlaneDisc) =>
      d.stackPoint e q.2.1 (c q.1) q.2.2 :=
    continuous_prod_of_discrete_left.2 fun i => d.continuous_stackPoint e (c i)
  have h' : Continuous fun q : stackSet n × (Fin N × PlaneDisc) => (q.2.1, (q.1, q.2.2)) :=
    (continuous_fst.comp continuous_snd).prodMk
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  refine (h.comp h').congr ?_
  rintro ⟨p, i, z⟩
  exact (d.stack_apply e hc p i z).symm

/-- A path followed by `f` runs through the stacks of a path of parameters. -/
def Follows {X : Type u} [TopologicalSpace X] {x y : X} (f : X → DiscEmbeddings
      (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) N)
    (γ : Path x y) {p q : stackSet n} (s : Path p q) : Prop :=
  ∀ t, f (γ t) = d.stack e hc (s t)

variable {d e hc} {X : Type u} [TopologicalSpace X] {x y z : X}
  {f : X → DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) N}

theorem Follows.trans {γ : Path x y} {γ' : Path y z} {p q q' : stackSet n} {s : Path p q}
    {s' : Path q q'} (h : d.Follows e hc f γ s) (h' : d.Follows e hc f γ' s') :
    d.Follows e hc f (γ.trans γ') (s.trans s') := fun t => by
  simp only [Path.trans_apply]
  split_ifs
  · exact h _
  · exact h' _

theorem Follows.symm {γ : Path x y} {p q : stackSet n} {s : Path p q}
    (h : d.Follows e hc f γ s) : d.Follows e hc f γ.symm s.symm :=
  fun _ => h _

/-- Two paths through stacks of one order with the same ends of parameters are homotopic. -/
theorem homotopic_of_follows
    {x y : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) N}
    {γ γ' : Path x y} {p q : stackSet n} {s s' : Path p q}
    (h : d.Follows e hc id γ s) (h' : d.Follows e hc id γ' s') : γ.Homotopic γ' := by
  have := stackSet_simplyConnected p
  have hx : x = d.stack e hc p := by
    simpa using h 0
  have hy : y = d.stack e hc q := by
    simpa using h 1
  subst hx hy
  have e₁ : γ = s.map (d.continuous_stack e hc) := Path.ext (funext h)
  have e₂ : γ' = s'.map (d.continuous_stack e hc) := Path.ext (funext h')
  rw [e₁, e₂]
  exact (SimplyConnectedSpace.paths_homotopic s s').map ⟨_, d.continuous_stack e hc⟩

end Canon.DiscEmbeddings

end
