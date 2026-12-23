import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Stack
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.Associativity.Carry

/-!
# The two ways of sliding three discs down

Three discs slid down to one disc at a puncture, the first two first or the last two first, give
isotopies through stacks of one order, so the two ways are homotopic. This is the geometry of the
pentagon for the associativity of the action.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace Canon.DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] {o : SurfaceOrientation S}
  (d : DiscEmbeddings o 1) {n r N : ℕ}
  (e : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl) r)

theorem pushBy_eq_scalePush (t : I) (y : ({d.centrePoint}ᶜ : Set S)) :
    d.punctureInterval.pushBy (t, y) = d.scalePush (1 - t / 2) y := by
  conv_lhs => rw [← d.scalePush_one y]
  exact (d.puncturePush_scalePush (by norm_num) le_rfl t y).trans (by rw [one_mul])

theorem pushBy_scalePush {c : ℝ} (h₀ : 1 / 2 ≤ c) (h₁ : c ≤ 1) (t : I)
    (y : ({d.centrePoint}ᶜ : Set S)) :
    d.punctureInterval.pushBy (t, d.scalePush c y) = d.scalePush (c * (1 - t / 2)) y :=
  d.puncturePush_scalePush h₀ h₁ t y

/-- A point of the marked disc scaled is the point of a stack with this factor and position. -/
theorem scalePush_disc_eq (p : stackSet n) (i : Fin n) {c : ℝ} (u z : PlaneDisc)
    (hc : c = (p.1.1 i).1)
    (hu : (c : ℂ) * u = ((p.1.1 i).2.1 : ℂ) + ((p.1.1 i).2.2 : ℂ) * z) :
    d.scalePush c (d.punctureInterval.disc.1 (0, u)) = d.stackPoint e p (.inl i) z := by
  subst hc
  refine congrArg (fun v => d.scalePush _ (d.punctureInterval.disc.1 (0, v))) (Subtype.ext ?_)
  show (u : ℂ) = (((p.1.1 i).2.1 / (p.1.1 i).1 : ℝ) : ℂ) +
    (((p.1.1 i).2.2 / (p.1.1 i).1 : ℝ) : ℂ) * z
  have hne : (((p.1.1 i).1 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (stackSet_factor_ne_zero p i)
  push_cast
  field_simp
  linear_combination hu

theorem disc_eq_stackPoint (p : stackSet n) (i : Fin n) (u z : PlaneDisc) (hc : (p.1.1 i).1 = 1)
    (hu : (u : ℂ) = ((p.1.1 i).2.1 : ℂ) + ((p.1.1 i).2.2 : ℂ) * z) :
    d.punctureInterval.disc.1 (0, u) = d.stackPoint e p (.inl i) z := by
  rw [← d.scalePush_disc_eq e p i u z hc.symm (by rw [Complex.ofReal_one, one_mul, hu]),
    d.scalePush_one]

theorem scalePush_rest_eq (p : stackSet n) (j : Fin r) {c : ℝ} (z : PlaneDisc) (hc : c = p.1.2) :
    d.scalePush c (d.punctureInterval.pushBy (1, e.1 (j, z))) = d.stackPoint e p (.inr j) z := by
  subst hc
  rfl

theorem rest_eq_stackPoint (p : stackSet n) (j : Fin r) (u z : PlaneDisc) (hu : (u : ℂ) = z)
    (hc : p.1.2 = 1) :
    d.punctureInterval.pushBy (1, e.1 (j, u)) = d.stackPoint e p (.inr j) z := by
  obtain rfl : u = z := Subtype.ext hu
  rw [← d.scalePush_rest_eq e p j u hc.symm, d.scalePush_one]

theorem pushed_disc_eq_stackPoint (p : stackSet n) (i : Fin n) (t : I) (u z : PlaneDisc)
    (hc : (p.1.1 i).1 = 1 - t / 2)
    (hu : ((1 - t / 2 : ℝ) : ℂ) * u = ((p.1.1 i).2.1 : ℂ) + ((p.1.1 i).2.2 : ℂ) * z) :
    d.punctureInterval.pushBy (t, d.punctureInterval.disc.1 (0, u)) =
      d.stackPoint e p (.inl i) z :=
  (d.pushBy_eq_scalePush t _).trans (d.scalePush_disc_eq e p i u z hc.symm hu)

theorem pushed_pushed_disc_eq_stackPoint (p : stackSet n) (i : Fin n) (t t' : I) (u z : PlaneDisc)
    (hc : (p.1.1 i).1 = (1 - t / 2) * (1 - t' / 2))
    (hu : (((1 - t / 2) * (1 - t' / 2) : ℝ) : ℂ) * u =
      ((p.1.1 i).2.1 : ℂ) + ((p.1.1 i).2.2 : ℂ) * z) :
    d.punctureInterval.pushBy (t',
        d.punctureInterval.pushBy (t, d.punctureInterval.disc.1 (0, u))) =
      d.stackPoint e p (.inl i) z := by
  rw [d.pushBy_eq_scalePush t, d.pushBy_scalePush (by linarith [t.2.2]) (by linarith [t.2.1])]
  exact d.scalePush_disc_eq e p i u z hc.symm hu

theorem pushed_rest_eq_stackPoint (p : stackSet n) (j : Fin r) (t : I) (u z : PlaneDisc)
    (hu : (u : ℂ) = z) (hc : p.1.2 = 1 - t / 2) :
    d.punctureInterval.pushBy (t, d.punctureInterval.pushBy (1, e.1 (j, u))) =
      d.stackPoint e p (.inr j) z := by
  obtain rfl : u = z := Subtype.ext hu
  exact (d.pushBy_eq_scalePush t _).trans (d.scalePush_rest_eq e p j u hc.symm)

theorem pushed_pushed_rest_eq_stackPoint (p : stackSet n) (j : Fin r) (t t' : I) (u z : PlaneDisc)
    (hu : (u : ℂ) = z) (hc : p.1.2 = (1 - t / 2) * (1 - t' / 2)) :
    d.punctureInterval.pushBy (t', d.punctureInterval.pushBy (t,
        d.punctureInterval.pushBy (1, e.1 (j, u)))) = d.stackPoint e p (.inr j) z := by
  obtain rfl : u = z := Subtype.ext hu
  rw [d.pushBy_eq_scalePush t, d.pushBy_scalePush (by linarith [t.2.2]) (by linarith [t.2.1])]
  exact d.scalePush_rest_eq e p j u hc.symm

theorem relabel_stack {c c' : Fin N → Fin n ⊕ Fin r} (hc : Function.Injective c)
    (hc' : Function.Injective c') (τ : Equiv.Perm (Fin N)) (hτ : c ∘ τ = c') (p : stackSet n) :
    (DiscConfiguration.relabel τ).precomp (d.stack e hc p) = d.stack e hc' p := by
  subst hτ
  refine DiscEmbeddings.ext fun i z => ?_
  simp [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.relabel,
    stack_apply]

variable {d e} in
/-- The composite of two renumbered moves through stacks is a move through stacks. -/
theorem Follows.carryPath {c c' : Fin N → Fin n ⊕ Fin r} {hc : Function.Injective c}
    {hc' : Function.Injective c'} {τ τ' : Equiv.Perm (Fin N)}
    {x y z : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
      N}
    {γ : Path ((DiscConfiguration.relabel τ).precomp x) y}
    {γ' : Path ((DiscConfiguration.relabel τ').precomp y) z} {p q q' : stackSet n} {s : Path p q}
    {s' : Path q q'} (h : d.Follows e hc id γ s) (h' : d.Follows e hc' id γ' s')
    (hτ : c ∘ τ' = c') :
    d.Follows e hc' id (DiscConfiguration.carryPath τ τ' γ γ') (s.trans s') :=
  Follows.trans (fun t => (congrArg _ (h t)).trans (d.relabel_stack e hc hc' τ' hτ _)) h'

theorem cons_two {α : Type*} {m : ℕ} (x : α) (p : Fin (m + 2) → α) :
    (Fin.cons x p : Fin (m + 3) → α) 2 = p 1 := by
  rw [← Fin.succ_one_eq_two, Fin.cons_succ]

theorem cases_one {α : Type*} {m : ℕ} (x : α) (p : Fin (m + 1) → α) :
    (Fin.cases x p : Fin (m + 2) → α) 1 = p 0 := by
  rfl

/-- The numbering of three discs of a stack and the family beyond in a given order. -/
def threeNumbering (r : ℕ) (π : Fin 3 → Fin 3) : Fin (r + 3) → Fin 3 ⊕ Fin r :=
  Fin.cons (.inl (π 0)) (Fin.cons (.inl (π 1)) (Fin.cons (.inl (π 2)) .inr))

theorem injective_threeNumbering (r : ℕ) {π : Fin 3 → Fin 3} (hπ : Function.Injective π) :
    Function.Injective (threeNumbering r π) := by
  simp [threeNumbering, Fin.cons_injective_iff, Sum.inr_injective, hπ.eq_iff]

/-- A stack of three discs. -/
def threeStack (a b c : ℝ × ℝ × ℝ) (l : ℝ)
    (h : ((![a, b, c], l) : StackData 3) ∈ stackSet 3) : stackSet 3 :=
  ⟨(![a, b, c], l), h⟩

theorem threeStack_mem {a b c : ℝ × ℝ × ℝ} {l : ℝ} (hl : 1 / 4 ≤ l ∧ l ≤ 1)
    (h : ∀ v ∈ [a, b, c], 1 / 4 ≤ v.1 ∧ v.1 ≤ 1 ∧ 0 < v.2.2 ∧ v.2.1 + v.2.2 ≤ v.1 ∧
      v.2.2 - v.2.1 ≤ v.1 ∧ 3 * l / 8 ≤ v.1 / 2 + (v.2.1 - v.2.2) / 8)
    (hab : a.1 / 2 + (a.2.1 + a.2.2) / 8 ≤ b.1 / 2 + (b.2.1 - b.2.2) / 8)
    (hbc : b.1 / 2 + (b.2.1 + b.2.2) / 8 ≤ c.1 / 2 + (c.2.1 - c.2.2) / 8) :
    ((![a, b, c], l) : StackData 3) ∈ stackSet 3 := by
  have hb := (h b (by simp)).2.2.1
  refine ⟨hl, fun i => ?_, fun i j hij => ?_⟩
  · fin_cases i <;> exact h _ (by simp)
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

/-- Three discs in the marked disc, bracketed to the left. -/
def bracketLeft : stackSet 3 :=
  threeStack (1, -3/4, 1/4) (1, -1/4, 1/4) (1, 1/2, 1/2) (1) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- The first two discs pushed, in the bracketing to the left. -/
def leftHalfPushed : stackSet 3 :=
  threeStack (1/2, -3/8, 1/8) (1/2, -1/8, 1/8) (1, 1/2, 1/2) (1/2) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- Two discs in the pushed marked disc, the third the marked disc. -/
def pairBelow : stackSet 3 :=
  threeStack (1/2, -1/4, 1/4) (1/2, 1/4, 1/4) (1, 0, 1) (1/2) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- The first of two discs below pushed again. -/
def pairPushed : stackSet 3 :=
  threeStack (1/4, -1/8, 1/8) (1/2, 1/4, 1/4) (1, 0, 1) (1/4) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- Three discs at three levels. -/
def threeLevels : stackSet 3 :=
  threeStack (1/4, 0, 1/4) (1/2, 0, 1/2) (1, 0, 1) (1/4) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- Three discs in the marked disc, bracketed to the right. -/
def bracketRight : stackSet 3 :=
  threeStack (1, -1/2, 1/2) (1, 1/4, 1/4) (1, 3/4, 1/4) (1) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- The first disc pushed, in the bracketing to the right. -/
def farHalfPushed : stackSet 3 :=
  threeStack (1/2, -1/4, 1/4) (1, 1/4, 1/4) (1, 3/4, 1/4) (1/2) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- Two discs in the marked disc, the first disc pushed. -/
def pairAbove : stackSet 3 :=
  threeStack (1/2, 0, 1/2) (1, -1/2, 1/2) (1, 1/2, 1/2) (1/2) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- The first disc twice pushed and the second once. -/
def nearHalfPushed : stackSet 3 :=
  threeStack (1/4, 0, 1/4) (1/2, -1/4, 1/4) (1, 1/2, 1/2) (1/4) (threeStack_mem (by norm_num)
    (by simp; norm_num) (by norm_num) (by norm_num))

/-- The slide of two discs below a third joined to them. -/
theorem follows_join_motionAt :
    d.Follows e (injective_threeNumbering r (π := ![2, 0, 1]) (by decide))
      (d.punctureInterval.join (r + 2)) (d.punctureInterval.motionAt e)
      ((stackSegment pairBelow pairPushed).trans (stackSegment pairPushed threeLevels)) := by
  refine Follows.trans (fun t => DiscEmbeddings.ext ?_) (fun t => DiscEmbeddings.ext ?_) <;>
    refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairBelow, pairPushed, threeStack]
  · refine d.pushed_pushed_disc_eq_stackPoint e _ 0 t 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairBelow, pairPushed, DiscConfiguration.toFun, DiscConfiguration.pair, threeStack]
        <;> ring
  · refine d.pushed_pushed_disc_eq_stackPoint e _ 1 0 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairBelow, pairPushed, DiscConfiguration.toFun, DiscConfiguration.pair, threeStack]
        <;> ring
  · refine d.pushed_pushed_rest_eq_stackPoint e _ i t 1 _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, Fin.cons, Fin.cases_succ']) ?_
    rw [stackSegment_apply]
    simp [pairBelow, pairPushed, threeStack]
    ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairPushed, threeLevels, threeStack]
  · refine d.pushed_pushed_disc_eq_stackPoint e _ 0 1 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairPushed, threeLevels, DiscConfiguration.toFun, DiscConfiguration.relabel,
        swapFirst, threeStack, MarkedInterval.growHalves] <;> ring
  · refine d.pushed_disc_eq_stackPoint e _ 1 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairPushed, threeLevels, DiscConfiguration.toFun, DiscConfiguration.relabel,
        swapFirst, threeStack, cases_one, MarkedInterval.growHalves] <;> ring
  · refine d.pushed_pushed_rest_eq_stackPoint e _ i 1 1 _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves, Fin.cons,
        Fin.cases_succ']) ?_
    rw [stackSegment_apply]
    simp [pairPushed, threeLevels, threeStack]
    ring

theorem follows_pair_swap_join :
    d.Follows e (injective_threeNumbering r (π := ![0, 1, 2]) (by decide)) id
      (Path.refl ((DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.relabel
        (swapFirst r)).precomp (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e)))))
      (Path.refl pairBelow) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.pushed_disc_eq_stackPoint e _ 0 1 _ z ?_ ?_ <;> rw [Path.refl_apply] <;>
      simp [pairBelow, DiscConfiguration.toFun, DiscConfiguration.pair, DiscConfiguration.relabel,
        swapFirst, threeStack] <;> ring
  · refine d.pushed_disc_eq_stackPoint e _ 1 1 _ z ?_ ?_ <;> rw [Path.refl_apply] <;>
      simp [pairBelow, DiscConfiguration.toFun, DiscConfiguration.pair, DiscConfiguration.relabel,
        swapFirst, threeStack] <;> ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [Path.refl_apply] <;>
      simp [pairBelow, DiscConfiguration.toFun, DiscConfiguration.pair, DiscConfiguration.relabel,
        swapFirst, threeStack, cons_two, cases_one]
  · refine d.pushed_rest_eq_stackPoint e _ i 1 _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, DiscConfiguration.relabel, swapFirst, Fin.cons]) ?_
    rw [Path.refl_apply]
    simp [pairBelow, threeStack]
    ring

theorem follows_pair_motionAt :
    d.Follows e (injective_threeNumbering r (π := ![0, 1, 2]) (by decide))
      (DiscConfiguration.pair (r + 1)).precomp (d.punctureInterval.motionAt e)
      ((stackSegment bracketLeft leftHalfPushed).trans
        (stackSegment leftHalfPushed pairBelow)) := by
  refine Follows.trans (fun t => DiscEmbeddings.ext ?_) (fun t => DiscEmbeddings.ext ?_) <;>
    refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.pushed_disc_eq_stackPoint e _ 0 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketLeft, leftHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        threeStack] <;> ring
  · refine d.pushed_disc_eq_stackPoint e _ 1 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketLeft, leftHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        threeStack] <;> ring
  · refine d.pushed_disc_eq_stackPoint e _ 2 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketLeft, leftHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        threeStack, cons_two]
    ring
  · refine d.pushed_rest_eq_stackPoint e _ i t _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [bracketLeft, leftHalfPushed, threeStack]
    ring
  · refine d.pushed_disc_eq_stackPoint e _ 0 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [leftHalfPushed, pairBelow, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, MarkedInterval.growHalves] <;> ring
  · refine d.pushed_disc_eq_stackPoint e _ 1 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [leftHalfPushed, pairBelow, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, MarkedInterval.growHalves] <;> ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [leftHalfPushed, pairBelow, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, cons_two, cases_one,
        MarkedInterval.growHalves]
    ring
  · refine d.pushed_rest_eq_stackPoint e _ i 1 _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves,
        Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [leftHalfPushed, pairBelow, threeStack]
    ring

theorem follows_assoc :
    d.Follows e (injective_threeNumbering r (π := ![0, 1, 2]) (by decide)) id
      ((DiscMotion.assoc r).path (d.punctureInterval.join r e)
        (DiscMotion.assoc_zero _) (DiscMotion.assoc_one _))
      (stackSegment bracketLeft bracketRight) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.disc_eq_stackPoint e _ 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketLeft, bracketRight, DiscConfiguration.toFun, threeStack, DiscMotion.assoc]
    ring
  · refine d.disc_eq_stackPoint e _ 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketLeft, bracketRight, DiscConfiguration.toFun, threeStack, DiscMotion.assoc]
    ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketLeft, bracketRight, DiscConfiguration.toFun, threeStack, cons_two,
        DiscMotion.assoc]
    ring
  · refine d.rest_eq_stackPoint e _ i _ z (by simp [DiscConfiguration.toFun, DiscMotion.assoc,
        Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [bracketLeft, bracketRight, threeStack]

theorem follows_pair_swap_pair :
    d.Follows e (injective_threeNumbering r (π := ![1, 2, 0]) (by decide)) id
      (Path.refl ((DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.relabel
        (swapFirst r)).precomp ((DiscConfiguration.pair r).precomp
          (d.punctureInterval.join r e)))))
      (Path.refl bracketRight) := by
  refine fun t => DiscEmbeddings.ext ?_
  refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.disc_eq_stackPoint e _ 1 _ z ?_ ?_ <;> rw [Path.refl_apply] <;>
      simp [bracketRight, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack]
    ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [Path.refl_apply] <;>
      simp [bracketRight, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack]
    ring
  · refine d.disc_eq_stackPoint e _ 0 _ z ?_ ?_ <;> rw [Path.refl_apply] <;>
      simp [bracketRight, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, cons_two, cases_one]
  · refine d.rest_eq_stackPoint e _ i _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, DiscConfiguration.relabel, swapFirst, Fin.cons]) ?_
    rw [Path.refl_apply]
    simp [bracketRight, threeStack]

theorem follows_motionAt_join :
    d.Follows e (injective_threeNumbering r (π := ![1, 2, 0]) (by decide)) id
      (d.punctureInterval.motionAt (d.punctureInterval.join r e))
      ((stackSegment pairAbove nearHalfPushed).trans
        (stackSegment nearHalfPushed threeLevels)) := by
  refine Follows.trans (fun t => DiscEmbeddings.ext ?_) (fun t => DiscEmbeddings.ext ?_) <;>
    refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.pushed_disc_eq_stackPoint e _ 1 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairAbove, nearHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        threeStack] <;> ring
  · refine d.pushed_disc_eq_stackPoint e _ 2 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairAbove, nearHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        threeStack]
    ring
  · refine d.pushed_pushed_disc_eq_stackPoint e _ 0 1 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [pairAbove, nearHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        threeStack, cons_two] <;> ring_nf
    simp
  · refine d.pushed_pushed_rest_eq_stackPoint e _ i 1 t _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [pairAbove, nearHalfPushed, threeStack]
    ring
  · refine d.pushed_disc_eq_stackPoint e _ 1 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [nearHalfPushed, threeLevels, DiscConfiguration.toFun, DiscConfiguration.relabel,
        swapFirst, threeStack, MarkedInterval.growHalves] <;> ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [nearHalfPushed, threeLevels, DiscConfiguration.toFun, DiscConfiguration.relabel,
        swapFirst, threeStack, cases_one, MarkedInterval.growHalves]
    ring
  · refine d.pushed_pushed_disc_eq_stackPoint e _ 0 1 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [nearHalfPushed, threeLevels, DiscConfiguration.toFun, DiscConfiguration.relabel,
        swapFirst, threeStack, cons_two, MarkedInterval.growHalves] <;> ring_nf
    simp
  · refine d.pushed_pushed_rest_eq_stackPoint e _ i 1 1 _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves, Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [nearHalfPushed, threeLevels, threeStack]
    ring

theorem follows_pair_swap_motionAt :
    d.Follows e (injective_threeNumbering r (π := ![1, 2, 0]) (by decide))
      (fun y => (DiscConfiguration.pair (r + 1)).precomp
        ((DiscConfiguration.relabel (swapFirst r)).precomp y))
      (d.punctureInterval.motionAt e)
      ((stackSegment bracketRight farHalfPushed).trans (stackSegment farHalfPushed pairAbove)) := by
  refine Follows.trans (fun t => DiscEmbeddings.ext ?_) (fun t => DiscEmbeddings.ext ?_) <;>
    refine Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) (Fin.cases (fun z => ?_) fun i z => ?_))
  · refine d.pushed_disc_eq_stackPoint e _ 1 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketRight, farHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack]
    ring
  · refine d.pushed_disc_eq_stackPoint e _ 2 0 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketRight, farHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack]
    ring
  · refine d.pushed_disc_eq_stackPoint e _ 0 t _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [bracketRight, farHalfPushed, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, cons_two, cases_one] <;> ring
  · refine d.pushed_rest_eq_stackPoint e _ i t _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, DiscConfiguration.relabel, swapFirst, Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [bracketRight, farHalfPushed, threeStack]
    ring
  · refine d.disc_eq_stackPoint e _ 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [farHalfPushed, pairAbove, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, cases_one, MarkedInterval.growHalves]
    ring
  · refine d.disc_eq_stackPoint e _ 2 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [farHalfPushed, pairAbove, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, cases_one, MarkedInterval.growHalves]
    ring
  · refine d.pushed_disc_eq_stackPoint e _ 0 1 _ z ?_ ?_ <;> rw [stackSegment_apply] <;>
      simp [farHalfPushed, pairAbove, DiscConfiguration.toFun, DiscConfiguration.pair,
        DiscConfiguration.relabel, swapFirst, threeStack, cons_two, cases_one,
        MarkedInterval.growHalves] <;> ring
  · refine d.pushed_rest_eq_stackPoint e _ i 1 _ z (by simp [DiscConfiguration.toFun,
        DiscConfiguration.pair, DiscConfiguration.relabel, swapFirst, MarkedInterval.growHalves,
        Fin.cons]) ?_
    rw [stackSegment_apply]
    simp [farHalfPushed, pairAbove, threeStack]
    ring

theorem swapFirst_mul_swapFirst (r : ℕ) : swapFirst r * swapFirst r = 1 :=
  Equiv.ext (Fin.cases rfl (Fin.cases rfl fun _ => rfl))

theorem relabel_swapFirst_relabel_swapFirst {r : ℕ}
    (y : DiscEmbeddings (o.restrict (U := {d.centrePoint}ᶜ) isClosed_singleton.isOpen_compl)
      (r + 2)) :
    (DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp y) = y := by
  rw [← DiscConfiguration.relabel_mul_precomp, swapFirst_mul_swapFirst,
    DiscConfiguration.relabel_one_precomp]

theorem relabel_rotateThree_inv_join_pair :
    (DiscConfiguration.relabel (rotateThree r)⁻¹).precomp (d.punctureInterval.join (r + 2)
        ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e))) =
      (DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.relabel
        (swapFirst r)).precomp (d.punctureInterval.join (r + 1)
          (d.punctureInterval.join r e))) := by
  rw [MarkedInterval.join_pair, DiscConfiguration.relabel_symm_precomp]

/-- The slide of the first two discs joined to the third. -/
def joinedSlide : Path
    ((DiscConfiguration.relabel (fixFirst (swapFirst r))).precomp (d.punctureInterval.join (r + 2)
      (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))))
    (d.punctureInterval.join (r + 2)
      ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e))) :=
  ((d.punctureInterval.motionAt e).map (d.punctureInterval.join (r + 2)).continuous).symm.cast
    (d.punctureInterval.join_relabel _ _).symm rfl

/-- The slide of the fused first two discs beside the third, and the straightening of the three. -/
def fusedSlide : Path
    ((DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.relabel
      (swapFirst r)).precomp (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))))
    ((DiscConfiguration.relabel (rotateThree r)).precomp ((DiscConfiguration.pair (r + 1)).precomp
      ((DiscConfiguration.relabel (swapFirst r)).precomp ((DiscConfiguration.pair r).precomp
        (d.punctureInterval.join r e))))) :=
  ((d.punctureInterval.motionAt e).map
      (DiscConfiguration.pair (r + 1)).precomp.continuous).symm.trans
    ((DiscMotion.assoc r).path (d.punctureInterval.join r e)
      (DiscMotion.assoc_zero _) (DiscMotion.assoc_one _))

/-- The slide of the last two discs, then that of their fusion beside the first. -/
def innerSlide : Path
    ((DiscConfiguration.relabel (swapFirst (r + 1))).precomp (d.punctureInterval.join (r + 2)
      (d.punctureInterval.join (r + 1) (d.punctureInterval.join r e))))
    ((DiscConfiguration.pair (r + 1)).precomp ((DiscConfiguration.relabel (swapFirst r)).precomp
      ((DiscConfiguration.pair r).precomp (d.punctureInterval.join r e)))) :=
  (d.punctureInterval.motionAt (d.punctureInterval.join r e)).symm.trans
    (((d.punctureInterval.motionAt e).map
      ((DiscConfiguration.pair (r + 1)).precomp.continuous.comp
        (DiscConfiguration.relabel (swapFirst r)).precomp.continuous)).symm.cast
      (congrArg _ (d.relabel_swapFirst_relabel_swapFirst _).symm) rfl)

theorem slide_permutation (r : ℕ) :
    fixFirst (swapFirst r) * (rotateThree r)⁻¹ * 1 * (rotateThree r)⁻¹ = swapFirst (r + 1) :=
  Equiv.ext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

/-- The two ways of sliding three discs down are homotopic. -/
theorem homotopic_slides :
    (DiscConfiguration.carryPath (fixFirst (swapFirst r) * (rotateThree r)⁻¹ * 1)
        (rotateThree r)⁻¹
        (DiscConfiguration.carryPath (fixFirst (swapFirst r) * (rotateThree r)⁻¹) 1
          (DiscConfiguration.carryPath (fixFirst (swapFirst r)) (rotateThree r)⁻¹
            (d.joinedSlide e)
            ((Path.refl _).cast (d.relabel_rotateThree_inv_join_pair e) rfl))
          ((d.fusedSlide e).cast (DiscConfiguration.relabel_one_precomp _) rfl))
        ((Path.refl _).cast (DiscConfiguration.relabel_symm_precomp _ _) rfl)).Homotopic
      ((d.innerSlide e).cast (by rw [slide_permutation]) rfl) := by
  have hA : d.Follows e (injective_threeNumbering r (π := ![2, 0, 1]) (by decide)) id
      (d.joinedSlide e)
      ((stackSegment pairBelow pairPushed).trans (stackSegment pairPushed threeLevels)).symm :=
    fun t => (d.follows_join_motionAt e).symm t
  have hC : d.Follows e (injective_threeNumbering r (π := ![0, 1, 2]) (by decide)) id
      (d.fusedSlide e)
      (((stackSegment bracketLeft leftHalfPushed).trans
        (stackSegment leftHalfPushed pairBelow)).symm.trans
          (stackSegment bracketLeft bracketRight)) :=
    Follows.trans (fun t => (d.follows_pair_motionAt e).symm t) (d.follows_assoc e)
  have hR : d.Follows e (injective_threeNumbering r (π := ![1, 2, 0]) (by decide)) id
      (d.innerSlide e)
      ((((stackSegment pairAbove nearHalfPushed).trans
        (stackSegment nearHalfPushed threeLevels))).symm.trans
          ((stackSegment bracketRight farHalfPushed).trans
            (stackSegment farHalfPushed pairAbove)).symm) :=
    Follows.trans (d.follows_motionAt_join e).symm
      (fun t => (d.follows_pair_swap_motionAt e).symm t)
  refine homotopic_of_follows (Follows.carryPath (Follows.carryPath (Follows.carryPath hA
    (γ' := (Path.refl _).cast (d.relabel_rotateThree_inv_join_pair e) rfl)
    (fun t => d.follows_pair_swap_join e t) ?_) (γ' := (d.fusedSlide e).cast _ rfl)
    (fun t => hC t) ?_) (γ' := (Path.refl _).cast _ rfl)
    (fun t => d.follows_pair_swap_pair e t) ?_) (fun t => hR t)
  all_goals exact funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl fun _ => rfl)))

end Canon.DiscEmbeddings

end
