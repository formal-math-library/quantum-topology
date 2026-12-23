/-
A rational cocycle that is not null, by counting.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Coorientation
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Counting
import Canon.Lemmas.NormalSurfaces.Knottedness.Complexity.CutSides
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariants
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Field.Rat

/-!
# More cocycles than coboundaries

The sums of a cochain round the regions of a cell sum to nothing, and so do those round the
regions of a component of caps in the boundary. As every component has lakes these relations are
independent. With disc links this leaves more cocycles than coboundaries when the Euler
characteristic of the boundary is less than twice the number of its components.

## Main definitions

* `PatternedComplex.CapComponent`: the components of caps in the boundary.
* `PatternedComplex.relationMap`: the sums round each cell and each component of caps.

## Main results

* `PatternedComplex.exists_cocycle_not_isNull`: a rational cocycle that is not null, when some
  component of the boundary is no sphere.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles FlagSurface

/-- A component of caps in the boundary. -/
abbrev CapComponent (C : PatternedComplex) : Type :=
  {q : Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm) // C.kind q.out.1.1 = .cap}

variable {C : PatternedComplex} {A : Type*} [AddCommGroup A]

/-- The two ends of an edge in the boundary have opposite values. -/
theorem apply_boundaryMate_eq_neg {w : Fin C.size → A} (hflip : ∀ d, w (C.flip d) = -w d)
    (hglue : ∀ d, C.kind d = .glued → w (C.glue d) = -w d) {d : Fin C.size}
    (hd : C.kind d ≠ .glued) : w (C.boundaryMate d) = -w d := by
  obtain ⟨x, hx, hxe⟩ := exists_apply_eq_chainEnd C.flip_flip C.flip_ne C.glue_glue
    (glue_eq_self_iff.2 hd) (P := fun x => w x = w d) rfl fun x hx hne => by
      rw [hglue _ ((C.glue_ne_iff _).1 hne), hflip, neg_neg, hx]
  change w (chainEnd C.flip C.glue C.flip_flip C.flip_ne C.glue_glue d) = -w d
  rw [← hxe, hflip, hx]

/-- A flag is of the component of the tail flag of its dart. -/
theorem flagSetoid_fst (φ : C.BoundaryFlag) :
    flagSetoid C.endPerm C.cornerPerm C.matePerm φ (φ.1, false) := by
  obtain ⟨d, _ | _⟩ := φ
  · exact Setoid.refl' _ _
  · exact flagSetoid_apply₀ C.endPerm C.cornerPerm C.matePerm (d, true)

/-- A face of the boundary is in one component of it. -/
theorem flagSetoid_of_sameRegion {d e : Fin C.size} (h : C.SameRegion d e)
    (hd : C.kind d ≠ .glued) (he : C.kind e ≠ .glued) :
    flagSetoid C.endPerm C.cornerPerm C.matePerm (⟨d, hd⟩, false) (⟨e, he⟩, false) := by
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    have h' : C.kind ((C.next ^ n) d) ≠ .glued := by
      rwa [pow_succ', Perm.mul_apply, kind_next_ne_iff] at he
    refine Setoid.trans' _ (ih h') (Setoid.trans' _ (flagSetoid_apply₀ C.endPerm C.cornerPerm
      C.matePerm ((⟨(C.next ^ n) d, h'⟩, false) : C.BoundaryFlag)) ?_)
    have := flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm
      ((⟨(C.next ^ n) d, h'⟩, true) : C.BoundaryFlag)
    simp only [cornerPerm_head, ← Perm.mul_apply, ← pow_succ'] at this
    exact this

/-- Regions of one cell make one region of the complex. -/
theorem circleSetoid_of_sameRegion {d e : Fin C.size} (h : C.SameRegion d e) :
    circleSetoid C.next C.glue d e := by
  obtain ⟨n, rfl⟩ := Perm.SameCycle.exists_nat_pow_eq h
  clear h
  induction n with
  | zero => exact Setoid.refl' _ _
  | succ n ih =>
    refine Setoid.trans' _ ih ?_
    rw [pow_succ', Perm.mul_apply]
    exact circleSetoid_left _ _ _

/-- The rims of glued regions have opposite sums. -/
theorem sum_regionDarts_glue {w : Fin C.size → A}
    (hw : ∀ d, C.kind d = .glued → w (C.glue d) = -w d) {d : Fin C.size} (hd : C.kind d = .glued) :
    ∑ e ∈ C.regionDarts (C.glue d), w e = -∑ e ∈ C.regionDarts d, w e := by
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_nbij' C.glue C.glue (fun e he => ?_) (fun e he => ?_)
    (fun e _ => C.glue_glue e) (fun e _ => C.glue_glue e) fun e he => ?_
  · rw [mem_regionDarts] at he ⊢
    have := sameRegion_glue ((C.kind_glue d).trans hd) he
    rwa [C.glue_glue] at this
  · rw [mem_regionDarts] at he ⊢
    exact sameRegion_glue hd he
  · rw [mem_regionDarts] at he
    rw [hw e (by rw [C.kind_eq_of_sameRegion he, C.kind_glue, hd]), neg_neg]

/-- Of one rim, one sum. -/
theorem sum_regionDarts_congr (w : Fin C.size → A) {d e : Fin C.size} (h : C.SameRegion d e) :
    ∑ x ∈ C.regionDarts d, w x = ∑ x ∈ C.regionDarts e, w x := by
  refine Finset.sum_congr (Finset.ext fun x => ?_) fun _ _ => rfl
  simp only [mem_regionDarts]
  exact ⟨h.symm.trans, h.trans⟩

open scoped Classical in
/-- A sum over whole regions, region by region. -/
theorem sum_sum_regionDarts [Fintype (Quotient (Perm.SameCycle.setoid C.next))]
    (w : Fin C.size → A) {P : Fin C.size → Prop} (hP : ∀ a b, C.SameRegion a b → (P a ↔ P b))
    (Q : Quotient (Perm.SameCycle.setoid C.next) → Prop) (hQ : ∀ c, Q c ↔ P c.out) :
    ∑ c with Q c, ∑ e ∈ C.regionDarts c.out, w e = ∑ d with P d, w d := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := ({d | P d} : Finset (Fin C.size)))
    (t := ({c | Q c} : Finset (Quotient (Perm.SameCycle.setoid C.next)))) (g := fun d => ⟦d⟧)
    fun d hd => ?_]
  · refine Finset.sum_congr rfl fun c hc => Finset.sum_congr (Finset.ext fun e => ?_) fun _ _ => rfl
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_regionDarts, hQ] at hc ⊢
    exact ⟨fun h => ⟨(hP _ _ h).1 hc, (Quotient.sound h.symm).trans c.out_eq⟩,
      fun h => (Quotient.exact (h.2.trans c.out_eq.symm)).symm⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, hQ] at hd ⊢
    exact (hP _ _ (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d)).2 hd

/-- Lakes joined along the boundary are of one component of it. -/
theorem flagSetoid_of_boundarySetoid {d e : Fin C.size} (h : C.boundarySetoid d e) :
    d = e ∨ ∃ (hd : C.kind d ≠ .glued) (he : C.kind e ≠ .glued),
      flagSetoid C.endPerm C.cornerPerm C.matePerm (⟨d, hd⟩, false) (⟨e, he⟩, false) := by
  induction h with
  | rel x y hxy =>
    obtain ⟨hx, hy, hxy⟩ := hxy
    have hx' : C.kind x ≠ .glued := by rw [hx]; decide
    refine Or.inr ⟨hx', by rw [hy]; decide, ?_⟩
    rcases hxy with rfl | rfl
    · refine Setoid.trans' _
        (flagSetoid_apply₀ C.endPerm C.cornerPerm C.matePerm (⟨x, hx'⟩, false)) ?_
      have := flagSetoid_apply₁ C.endPerm C.cornerPerm C.matePerm
        ((⟨x, hx'⟩, true) : C.BoundaryFlag)
      rwa [cornerPerm_head] at this
    · refine Setoid.trans' _
        (flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm (⟨x, hx'⟩, false)) ?_
      exact flagSetoid_apply₀ C.endPerm C.cornerPerm C.matePerm
        (C.matePerm (⟨x, hx'⟩, false))
  | refl => exact Or.inl rfl
  | symm _ _ _ ih =>
    rcases ih with rfl | ⟨h, h', e⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨h', h, Setoid.symm' _ e⟩
  | trans _ _ _ _ _ ih ih' =>
    rcases ih with rfl | ⟨h, h', e⟩
    · exact ih'
    · rcases ih' with rfl | ⟨g, g', e'⟩
      · exact Or.inr ⟨h, h', e⟩
      · exact Or.inr ⟨h, g', Setoid.trans' _ e e'⟩

/-- The components of the boundary are no more than those of the complex and those of caps. -/
theorem card_boundary_le (hb : C.HasConnectedBoundary) :
    Nat.card (Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm)) ≤
      Nat.card (Quotient C.componentSetoid) + Nat.card C.CapComponent := by
  classical
  rw [← Nat.card_sum]
  refine Nat.card_le_card_of_injective
    (fun q => if hq : C.kind q.out.1.1 = .cap then Sum.inr ⟨q, hq⟩ else Sum.inl ⟦q.out.1.1⟧)
    fun q r h => ?_
  by_cases hq : C.kind q.out.1.1 = .cap <;> by_cases hr : C.kind r.out.1.1 = .cap
  · simp only [dif_pos hq, dif_pos hr, Sum.inr.injEq, Subtype.mk.injEq] at h
    exact h
  · simp [hq, hr] at h
  · simp [hq, hr] at h
  · simp only [dif_neg hq, dif_neg hr, Sum.inl.injEq] at h
    have hlake : ∀ φ : C.BoundaryFlag, C.kind φ.1.1 ≠ .cap → C.kind φ.1.1 = .lake := fun φ hφ => by
      have := φ.1.2
      cases hk : C.kind φ.1.1 <;> simp_all
    rw [← q.out_eq, ← r.out_eq]
    refine Quotient.sound (Setoid.trans' _ (flagSetoid_fst _) ?_)
    refine Setoid.trans' _ ?_ (Setoid.symm' _ (flagSetoid_fst _))
    rcases flagSetoid_of_boundarySetoid
      (hb.2 _ _ (hlake _ hq) (hlake _ hr) (Quotient.exact h)) with e | ⟨_, _, e⟩
    · rw [show (q.out).1 = (r.out).1 from Subtype.ext e]
    · exact e

/-- A dart of a region of caps in a component of the boundary. -/
def IsCapOf (q : Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm)) (d : Fin C.size) : Prop :=
  ∃ h : C.kind d = .cap, (⟦(⟨d, by rw [h]; decide⟩, false)⟧ :
    Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm)) = q

/-- A dart of a cap is not glued. -/
theorem IsCapOf.kind_ne {q : Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm)}
    {d : Fin C.size} (h : IsCapOf q d) : C.kind d ≠ .glued := by
  rw [h.1]; decide

/-- A region of caps is in one component. -/
theorem IsCapOf.of_sameRegion {q : Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm)}
    {d e : Fin C.size} (h : IsCapOf q d) (hde : C.SameRegion d e) : IsCapOf q e := by
  refine ⟨(C.kind_eq_of_sameRegion hde).trans h.1, ?_⟩
  rw [← h.2]
  exact (Quotient.sound (flagSetoid_of_sameRegion hde _ _)).symm

/-- A component of caps is closed under going across edges. -/
theorem IsCapOf.boundaryMate (hS : C.HasSeparateCaps)
    {q : Quotient (flagSetoid C.endPerm C.cornerPerm C.matePerm)} {d : Fin C.size}
    (h : IsCapOf q d) : IsCapOf q (C.boundaryMate d) := by
  have hflag := flagSetoid_apply₂ C.endPerm C.cornerPerm C.matePerm
    ((⟨d, h.kind_ne⟩, false) : C.BoundaryFlag)
  refine ⟨(hS.kind_eq_of_flagSetoid hflag).trans h.1, ?_⟩
  exact (Quotient.sound (Setoid.trans' _ hflag (flagSetoid_fst _))).symm.trans h.2

/-- A combination of the values of an indicator is a sum over its fibre. -/
theorem sum_single_eq {ι κ : Type*} [Fintype ι] [DecidableEq κ] (cls : ι → κ) (r : κ)
    (coef : ι → ℚ) (p : ι → Prop) [DecidablePred p] :
    ∑ c with p c, coef c * (Pi.single r (1 : ℚ) : κ → ℚ) (cls c) =
      ∑ c with cls c = r, if p c then coef c else 0 := by
  simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_filter]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h₁ : p c <;> by_cases h₂ : cls c = r <;> simp [h₁, h₂]

/-- A rim is of a cell when it lies in it, and of a component of caps when it is of a cap of the
component. -/
def IsRimOf (C : PatternedComplex) :
    Quotient C.cellSetoid ⊕ C.CapComponent → Quotient (Perm.SameCycle.setoid C.next) → Prop :=
  Sum.elim (fun t c => ⟦c.out⟧ = t) fun t c => IsCapOf t.1 c.out

open scoped Classical in
/-- The sign of a rim in its region of the complex: one for the rim chosen there, minus one for
the rim glued to it. -/
noncomputable def rimSign (C : PatternedComplex) (c : Quotient (Perm.SameCycle.setoid C.next)) :
    ℚ :=
  if c = ⟦(⟦c.out⟧ : Quotient (circleSetoid C.next C.glue)).out⟧ then 1 else -1

open scoped Classical in
/-- The sums of values at the regions of the complex round each cell and round each component of
caps. -/
noncomputable def relationMap (C : PatternedComplex) :
    (Quotient (circleSetoid C.next C.glue) → ℚ) →ₗ[ℚ]
      (Quotient C.cellSetoid ⊕ C.CapComponent → ℚ) :=
  haveI : Fintype (Quotient (Perm.SameCycle.setoid C.next)) := Fintype.ofFinite _
  LinearMap.pi fun t => ∑ c with C.IsRimOf t c, C.rimSign c •
    LinearMap.proj (R := ℚ) (φ := fun _ : Quotient (circleSetoid C.next C.glue) => ℚ) ⟦c.out⟧

open scoped Classical in
/-- The relations, applied. -/
theorem relationMap_apply [inst : Fintype (Quotient (Perm.SameCycle.setoid C.next))]
    (f : Quotient (circleSetoid C.next C.glue) → ℚ) (t : Quotient C.cellSetoid ⊕ C.CapComponent) :
    C.relationMap f t = ∑ c with C.IsRimOf t c, C.rimSign c * f ⟦c.out⟧ := by
  obtain rfl : inst = Fintype.ofFinite _ := Subsingleton.elim _ _
  simp [relationMap, LinearMap.sum_apply]

open scoped Classical in
/-- With its sign, the sum round a region of the complex is that round the region of the cell. -/
theorem rimSign_mul_sum {w : Fin C.size → ℚ} (hw : ∀ d, C.kind d = .glued → w (C.glue d) = -w d)
    (c : Quotient (Perm.SameCycle.setoid C.next)) :
    C.rimSign c * ∑ e ∈ C.regionDarts (⟦c.out⟧ : Quotient (circleSetoid C.next C.glue)).out, w e =
      ∑ e ∈ C.regionDarts c.out, w e := by
  let Cyc := Quotient (Perm.SameCycle.setoid C.next)
  let cls : Cyc → Quotient (circleSetoid C.next C.glue) := fun c => ⟦c.out⟧
  let sg : Cyc → ℚ := fun c => if c = ⟦(cls c).out⟧ then 1 else -1
  show sg c * ∑ e ∈ C.regionDarts (cls c).out, w e = _
  have hout : circleSetoid C.next C.glue c.out (cls c).out :=
    Setoid.symm' _ (Quotient.mk_out (s := circleSetoid C.next C.glue) c.out)
  by_cases hc : c = ⟦(cls c).out⟧
  · simp only [sg, if_pos hc, one_mul]
    exact sum_regionDarts_congr _ (Quotient.exact (hc.symm.trans c.out_eq.symm))
  · simp only [sg, if_neg hc, neg_one_mul]
    rcases sameRegion_or_of_circleSetoid hout with h | h
    · exact absurd (c.out_eq.symm.trans (Quotient.sound h)) hc
    · by_cases hk : C.kind c.out = .glued
      · rw [← sum_regionDarts_congr _ h, sum_regionDarts_glue hw hk, neg_neg]
      · rw [C.glue_eq_self hk] at h
        exact absurd (c.out_eq.symm.trans (Quotient.sound h)) hc

open scoped Classical in
/-- **The sums of a cochain round the regions have no sum round a cell or a component of caps.** -/
theorem relationMap_regionSums (hS : C.HasSeparateCaps) {w : Fin C.size → ℚ}
    (hflip : ∀ d, w (C.flip d) = -w d) (hglue : ∀ d, C.kind d = .glued → w (C.glue d) = -w d) :
    C.relationMap (fun q => ∑ e ∈ C.regionDarts q.out, w e) = 0 := by
  have : Fintype (Quotient (Perm.SameCycle.setoid C.next)) := Fintype.ofFinite _
  funext t
  rw [relationMap_apply, Pi.zero_apply, Finset.sum_congr rfl fun c _ => rimSign_mul_sum hglue c]
  rcases t with t | t
  · rw [sum_sum_regionDarts w (P := fun d => (⟦d⟧ : Quotient C.cellSetoid) = t)
      (fun a b h => Eq.congr (Quotient.sound (cellSetoid_of_sameRegion h)) rfl)
      (C.IsRimOf (Sum.inl t)) fun c => Iff.rfl]
    refine Finset.sum_involution (fun d _ => C.flip d) (fun d _ => by rw [hflip, add_neg_cancel])
      (fun d _ _ => C.flip_ne d) (fun d hd => ?_) fun d _ => C.flip_flip d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
    exact (Quotient.sound (circleSetoid_right C.rot C.flip d)).symm.trans hd
  · rw [sum_sum_regionDarts w (P := IsCapOf t.1) (fun a b h => ⟨?_, ?_⟩)
      (C.IsRimOf (Sum.inr t)) fun c => Iff.rfl]
    rotate_left
    · exact fun ha => ha.of_sameRegion h
    · exact fun hb => hb.of_sameRegion h.symm
    refine Finset.sum_involution (fun d _ => C.boundaryMate d) (fun d hd => ?_)
      (fun d hd _ => boundaryMate_ne ?_) (fun d hd => ?_) fun d _ => boundaryMate_boundaryMate d
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [apply_boundaryMate_eq_neg hflip hglue hd.kind_ne, add_neg_cancel]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      exact hd.kind_ne
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact hd.boundaryMate hS

/-- A rim over a region of the complex is that of a dart there or of its glued dart. -/
theorem eq_or_eq_glue_of_circle_eq {d : Fin C.size}
    {c : Quotient (Perm.SameCycle.setoid C.next)}
    (h : (⟦c.out⟧ : Quotient (circleSetoid C.next C.glue)) = ⟦d⟧) :
    c = ⟦d⟧ ∨ c = ⟦C.glue d⟧ := by
  rcases sameRegion_or_of_circleSetoid (Setoid.symm' _ (Quotient.exact h)) with e | e
  · exact Or.inl (c.out_eq.symm.trans (Quotient.sound e).symm)
  · exact Or.inr (c.out_eq.symm.trans (Quotient.sound e).symm)

open scoped Classical in
/-- A region with one rim gives one to what that rim is of. -/
theorem relationMap_single {d : Fin C.size} (hd : C.kind d ≠ .glued) :
    C.relationMap (Pi.single ⟦d⟧ 1) = fun t => if C.IsRimOf t ⟦d⟧ then 1 else 0 := by
  let Cyc := Quotient (Perm.SameCycle.setoid C.next)
  let Reg := Quotient (circleSetoid C.next C.glue)
  have : Fintype Cyc := Fintype.ofFinite _
  let cls : Cyc → Reg := fun c => ⟦c.out⟧
  have hclsmk : ∀ d, cls ⟦d⟧ = ⟦d⟧ := fun d => Quotient.sound
    (circleSetoid_of_sameRegion (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d))
  funext t
  rw [relationMap_apply, sum_single_eq cls (⟦d⟧ : Reg) C.rimSign (C.IsRimOf t),
    show ({c | cls c = ⟦d⟧} : Finset Cyc) = {⟦d⟧} from ?_, Finset.sum_singleton]
  · have hone : C.rimSign ⟦d⟧ = 1 := if_pos (by
      rcases eq_or_eq_glue_of_circle_eq (d := d) (c := ⟦(cls ⟦d⟧).out⟧)
        ((hclsmk _).trans ((Quotient.out_eq _).trans (hclsmk d))) with e | e
      · exact e.symm
      · rw [e, C.glue_eq_self hd])
    rw [hone]
  · ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ hclsmk d⟩
    rcases eq_or_eq_glue_of_circle_eq h with e | e
    · exact e
    · rwa [C.glue_eq_self hd] at e

open scoped Classical in
/-- A region with two glued rims gives opposite signs to what they are of. -/
theorem rimSign_mul_relationMap_single {d : Fin C.size} (hd : C.kind d = .glued)
    (t : Quotient C.cellSetoid ⊕ C.CapComponent) :
    C.rimSign ⟦d⟧ * C.relationMap (Pi.single ⟦d⟧ 1) t =
      (if C.IsRimOf t ⟦d⟧ then 1 else 0) - if C.IsRimOf t ⟦C.glue d⟧ then 1 else 0 := by
  let Cyc := Quotient (Perm.SameCycle.setoid C.next)
  let Reg := Quotient (circleSetoid C.next C.glue)
  have : Fintype Cyc := Fintype.ofFinite _
  let cls : Cyc → Reg := fun c => ⟦c.out⟧
  have hclsmk : ∀ d, cls ⟦d⟧ = ⟦d⟧ := fun d => Quotient.sound
    (circleSetoid_of_sameRegion (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d))
  have hne : (⟦d⟧ : Cyc) ≠ ⟦C.glue d⟧ := fun e => C.glue_not_sameCycle d hd (Quotient.exact e)
  have hcls : cls ⟦C.glue d⟧ = ⟦d⟧ :=
    (hclsmk _).trans (Quotient.sound (circleSetoid_right C.next C.glue d)).symm
  have hopp : C.rimSign ⟦C.glue d⟧ = -C.rimSign ⟦d⟧ := by
    show (if _ = (⟦(cls ⟦C.glue d⟧).out⟧ : Cyc) then (1 : ℚ) else -1) =
      -if _ = (⟦(cls ⟦d⟧).out⟧ : Cyc) then (1 : ℚ) else -1
    rw [hcls, hclsmk]
    rcases eq_or_eq_glue_of_circle_eq (d := d) (c := ⟦(⟦d⟧ : Reg).out⟧)
      ((hclsmk _).trans (Quotient.out_eq _)) with e | e
    · rw [e, if_pos rfl, if_neg hne.symm]
    · rw [e, if_pos rfl, if_neg hne, neg_neg]
  rw [relationMap_apply, sum_single_eq cls (⟦d⟧ : Reg) C.rimSign (C.IsRimOf t),
    show ({c | cls c = ⟦d⟧} : Finset Cyc) = {⟦d⟧, ⟦C.glue d⟧} from ?_, Finset.sum_pair hne, hopp]
  · have hsq : C.rimSign ⟦d⟧ * C.rimSign ⟦d⟧ = 1 := by
      unfold rimSign
      split <;> norm_num
    split_ifs <;> linarith
  · ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨eq_or_eq_glue_of_circle_eq, fun h => h.elim (fun e => e ▸ hclsmk d) fun e => e ▸ hcls⟩

open scoped Classical in
/-- The rim at a dart is of the cell of the dart alone. -/
theorem ite_isRimOf_inl (d : Fin C.size) (t : Quotient C.cellSetoid) :
    (if C.IsRimOf (Sum.inl t) ⟦d⟧ then (1 : ℚ) else 0) =
      (Pi.single (Sum.inl ⟦d⟧) 1 : Quotient C.cellSetoid ⊕ C.CapComponent → ℚ) (Sum.inl t) := by
  have hout : (⟦(⟦d⟧ : Quotient (Perm.SameCycle.setoid C.next)).out⟧ : Quotient C.cellSetoid) =
      ⟦d⟧ := Quotient.sound (cellSetoid_of_sameRegion
    (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d))
  by_cases h : t = ⟦d⟧
  · subst h
    simp [IsRimOf, hout]
  · simp [IsRimOf, hout, h, Ne.symm h]

/-- The rim at a dart that is no cap is of no component of caps. -/
theorem not_isRimOf_inr {d : Fin C.size} (hd : C.kind d ≠ .cap) (t : C.CapComponent) :
    ¬ C.IsRimOf (Sum.inr t) ⟦d⟧ := fun h => hd
  ((C.kind_eq_of_sameRegion (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d)).trans h.1)

open scoped Classical in
/-- **The relations are independent**, every component having a lake. -/
theorem range_relationMap (hb : C.HasConnectedBoundary) :
    LinearMap.range C.relationMap = ⊤ := by
  let Cyc := Quotient (Perm.SameCycle.setoid C.next)
  let Reg := Quotient (circleSetoid C.next C.glue)
  let Tgt := Quotient C.cellSetoid ⊕ C.CapComponent
  have : Fintype Cyc := Fintype.ofFinite _
  have : Fintype Tgt := Fintype.ofFinite _
  let inTgt : Tgt → Cyc → Prop := C.IsRimOf
  let δ₂ : (Reg → ℚ) →ₗ[ℚ] (Tgt → ℚ) := C.relationMap
  let ind : Fin C.size → (Tgt → ℚ) := fun d => Pi.single (Sum.inl ⟦d⟧) 1
  have hfree : ∀ d, C.kind d ≠ .glued →
      δ₂ (Pi.single (⟦d⟧ : Reg) 1) = fun t => if inTgt t ⟦d⟧ then 1 else 0 :=
    fun d hd => relationMap_single hd
  have hcell : ∀ d (t : Quotient C.cellSetoid),
      (if inTgt (Sum.inl t) ⟦d⟧ then (1 : ℚ) else 0) = ind d (Sum.inl t) :=
    ite_isRimOf_inl
  have hlake : ∀ d, C.kind d = .lake → ind d ∈ LinearMap.range δ₂ := fun d hd => by
    refine ⟨Pi.single ⟦d⟧ 1, (hfree d (by rw [hd]; decide)).trans (funext fun t => ?_)⟩
    rcases t with t | t
    · exact hcell d t
    · rw [if_neg (not_isRimOf_inr (by rw [hd]; decide) t)]
      simp [ind]
  have hglue : ∀ d, C.kind d = .glued →
      ind d - ind (C.glue d) ∈ LinearMap.range δ₂ := by
    intro d hd
    refine ⟨C.rimSign ⟦d⟧ • Pi.single ⟦d⟧ 1, funext fun t => ?_⟩
    rw [map_smul, Pi.smul_apply, smul_eq_mul, rimSign_mul_relationMap_single hd]
    rcases t with t | t
    · simp only [Pi.sub_apply, ← hcell]
      rfl
    · rw [if_neg (not_isRimOf_inr (by rw [hd]; decide) t),
        if_neg (not_isRimOf_inr (by rw [C.kind_glue, hd]; decide) t)]
      simp [ind]
  have hcells : ∀ d, ind d ∈ LinearMap.range δ₂ := by
    intro d
    obtain ⟨e, hde, he⟩ := hb.1 d
    have hiff : ∀ {x y}, C.componentSetoid x y →
        (ind x ∈ LinearMap.range δ₂ ↔ ind y ∈ LinearMap.range δ₂) := by
      intro x y h
      induction h with
      | rel a b hab =>
        rcases hab with rfl | rfl | rfl
        · rw [show ind (C.rot a) = ind a by
            simp only [ind, (Quotient.sound (circleSetoid_left C.rot C.flip a) :
              (⟦a⟧ : Quotient C.cellSetoid) = ⟦C.rot a⟧)]]
        · rw [show ind (C.flip a) = ind a by
            simp only [ind, (Quotient.sound (circleSetoid_right C.rot C.flip a) :
              (⟦a⟧ : Quotient C.cellSetoid) = ⟦C.flip a⟧)]]
        · by_cases ha : C.kind a = .glued
          · exact ⟨fun h => (Submodule.sub_mem_iff_right _ h).1 (hglue a ha),
              fun h => (Submodule.sub_mem_iff_left _ h).1 (hglue a ha)⟩
          · rw [C.glue_eq_self ha]
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
    exact (hiff hde).2 (hlake e he)
  refine Submodule.eq_top_iff'.2 fun f => ?_
  rw [← Finset.univ_sum_single f]
  refine Submodule.sum_mem _ fun t _ => ?_
  suffices h : (Pi.single t (1 : ℚ) : Tgt → ℚ) ∈ LinearMap.range δ₂ by
    rw [show (Pi.single t (f t) : Tgt → ℚ) = f t • Pi.single t (1 : ℚ) by
      rw [← Pi.single_smul', smul_eq_mul, mul_one]]
    exact Submodule.smul_mem _ _ h
  rcases t with t | ⟨q, hq⟩
  · induction t using Quotient.inductionOn with
    | _ d => exact hcells d
  · -- a region of caps gives its component and its cell
    let d := q.out.1.1
    have hd : C.kind d = .cap := hq
    have hcap : IsCapOf q d := ⟨hq, by
      rw [← Quotient.out_eq q]
      exact (Quotient.sound (flagSetoid_fst q.out)).symm⟩
    have hqd : IsCapOf q (⟦d⟧ : Cyc).out :=
      hcap.of_sameRegion (Quotient.mk_out (s := Perm.SameCycle.setoid C.next) d).symm
    have hrange : δ₂ (Pi.single (⟦d⟧ : Reg) 1) ∈ LinearMap.range δ₂ := ⟨_, rfl⟩
    have heq : (Pi.single (Sum.inr ⟨q, hq⟩) (1 : ℚ) : Tgt → ℚ) =
        δ₂ (Pi.single (⟦d⟧ : Reg) 1) - ind d := by
      rw [hfree d (by rw [hd]; decide)]
      funext t
      rcases t with t | t
      · simp only [Pi.sub_apply, hcell, sub_self]
        simp
      · have hiff : inTgt (Sum.inr t) ⟦d⟧ ↔ t = ⟨q, hq⟩ := by
          constructor
          · exact fun h => Subtype.ext (h.2.symm.trans hqd.2)
          · rintro rfl
            exact hqd
        by_cases e : t = ⟨q, hq⟩
        · subst e
          simp [hiff, ind]
        · have e' : (Sum.inr t : Tgt) ≠ Sum.inr ⟨q, hq⟩ := fun h => e (Sum.inr.inj h)
          simp [hiff, ind, e, e']
    rw [heq]
    exact Submodule.sub_mem _ hrange (hcells d)

open scoped Classical in
/-- **Some boundary component is no sphere: a rational cocycle is not null.** -/
theorem exists_cocycle_not_isNull (hC : C.IsSpherical) (hL : C.HasDiscLinks)
    (hS : C.HasSeparateCaps) (hb : C.HasConnectedBoundary) {φ₀ : C.BoundaryFlag}
    (hφ₀ : ¬ C.IsSphereAt φ₀) : ∃ w : Fin C.size → ℚ, C.IsCocycle w ∧ ¬ C.IsNull w := by
  let Edge := Quotient (circleSetoid C.flip C.glue)
  let Reg := Quotient (circleSetoid C.next C.glue)
  let Vert := Quotient C.vertexSetoid
  let Tgt := Quotient C.cellSetoid ⊕ C.CapComponent
  have : Fintype Edge := Fintype.ofFinite _
  have : Fintype Reg := Fintype.ofFinite _
  have : Fintype Vert := Fintype.ofFinite _
  have : Fintype Tgt := Fintype.ofFinite _
  have : Fintype (Quotient C.componentSetoid) := Fintype.ofFinite _
  obtain ⟨ε, hεf, hεg⟩ := exists_alternating C.flip_flip C.flip_ne C.glue_glue
  let σ : Fin C.size → ℚ := fun d => if ε d then 1 else -1
  have hσσ : ∀ d, σ d * σ d = 1 := fun d => by simp only [σ]; split <;> norm_num
  have hσf : ∀ d, σ (C.flip d) = -σ d := fun d => by
    simp only [σ, hεf]; cases ε d <;> simp
  have hσg : ∀ d, C.kind d = .glued → σ (C.glue d) = -σ d := fun d hd => by
    simp only [σ, hεg d ((C.glue_ne_iff d).2 hd)]; cases ε d <;> simp
  let wOf : (Edge → ℚ) → Fin C.size → ℚ := fun x d => σ d * x ⟦d⟧
  have hwf : ∀ x d, wOf x (C.flip d) = -wOf x d := fun x d => by
    have : (⟦C.flip d⟧ : Edge) = ⟦d⟧ := (Quotient.sound (circleSetoid_left C.flip C.glue d)).symm
    simp only [wOf, hσf, this, neg_mul]
  have hwg : ∀ x d, C.kind d = .glued → wOf x (C.glue d) = -wOf x d := fun x d hd => by
    have : (⟦C.glue d⟧ : Edge) = ⟦d⟧ := (Quotient.sound (circleSetoid_right C.flip C.glue d)).symm
    simp only [wOf, hσg d hd, this, neg_mul]
  let δ₀ : (Vert → ℚ) →ₗ[ℚ] (Edge → ℚ) := LinearMap.pi fun q =>
    σ q.out • (LinearMap.proj (R := ℚ) (φ := fun _ : Vert => ℚ) ⟦C.next q.out⟧ -
      LinearMap.proj (R := ℚ) (φ := fun _ : Vert => ℚ) ⟦q.out⟧)
  let δ₁ : (Edge → ℚ) →ₗ[ℚ] (Reg → ℚ) := LinearMap.pi fun q =>
    ∑ e ∈ C.regionDarts q.out, σ e • LinearMap.proj (R := ℚ) (φ := fun _ : Edge => ℚ) ⟦e⟧
  have hδ₁ : ∀ x q, δ₁ x q = ∑ e ∈ C.regionDarts q.out, wOf x e := fun x q => by
    simp [δ₁, wOf, LinearMap.sum_apply]
  let δ₂ : (Reg → ℚ) →ₗ[ℚ] (Tgt → ℚ) := C.relationMap
  have hle : LinearMap.range δ₁ ≤ LinearMap.ker δ₂ := by
    rintro _ ⟨x, rfl⟩
    rw [LinearMap.mem_ker, show δ₁ x = fun q => ∑ e ∈ C.regionDarts q.out, wOf x e from
      funext (hδ₁ x)]
    exact relationMap_regionSums hS (hwf x) (hwg x)
  have htop : LinearMap.range δ₂ = ⊤ := range_relationMap hb
  -- count
  by_contra hall
  simp only [not_exists, not_and, not_not] at hall
  have hker : LinearMap.ker δ₁ ≤ LinearMap.range δ₀ := fun x hx => by
    have hrim0 : ∀ d, ∑ e ∈ C.regionDarts d, wOf x e = 0 := fun d => by
      have h := congrFun (LinearMap.mem_ker.1 hx) ⟦d⟧
      rw [Pi.zero_apply, hδ₁] at h
      rcases sameRegion_or_of_circleSetoid
        (Setoid.symm' _ (Quotient.mk_out (s := circleSetoid C.next C.glue) d)) with e | e
      · rwa [sum_regionDarts_congr _ e]
      · by_cases hd : C.kind d = .glued
        · rw [← sum_regionDarts_congr _ e, sum_regionDarts_glue (hwg x) hd, neg_eq_zero] at h
          exact h
        · rw [C.glue_eq_self hd] at e
          rwa [sum_regionDarts_congr _ e]
    obtain ⟨g, hg, hgw⟩ := hall (wOf x) ⟨hwf x, hwg x, hrim0⟩
    refine ⟨Quotient.lift g hg, funext fun q => ?_⟩
    have e : g (C.next q.out) - g q.out = wOf x q.out := by rw [hgw]; ring
    simp only [δ₀, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, Quotient.lift_mk, e, smul_eq_mul, wOf, ← mul_assoc, hσσ, one_mul,
      Quotient.out_eq]
  let comp : (Quotient C.componentSetoid → ℚ) →ₗ[ℚ] (Vert → ℚ) :=
    LinearMap.funLeft ℚ ℚ (Quotient.map' id fun a b h => componentSetoid_of_vertexSetoid h)
  have hcomp : Function.Injective comp := by
    refine LinearMap.funLeft_injective_of_surjective ℚ ℚ _ fun q => ?_
    induction q using Quotient.inductionOn with
    | _ d => exact ⟨⟦d⟧, rfl⟩
  have hconst : LinearMap.range comp ≤ LinearMap.ker δ₀ := by
    rintro _ ⟨f, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun q => ?_)
    have e : (⟦C.next q.out⟧ : Quotient C.componentSetoid) = ⟦q.out⟧ :=
      (Quotient.sound (Relation.EqvGen.trans _ (C.flip q.out) _
        (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
        (Relation.EqvGen.rel _ _ (Or.inl rfl)))).symm
    simp only [δ₀, LinearMap.pi_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      LinearMap.proj_apply, comp, LinearMap.funLeft_apply, Pi.zero_apply]
    rw [show Quotient.map' id _ (⟦C.next q.out⟧ : Vert) =
      (⟦C.next q.out⟧ : Quotient C.componentSetoid) from rfl,
      show Quotient.map' id _ (⟦q.out⟧ : Vert) = (⟦q.out⟧ : Quotient C.componentSetoid) from rfl,
      e, sub_self, smul_zero]
  have d₀ := LinearMap.finrank_range_add_finrank_ker δ₀
  have d₁ := LinearMap.finrank_range_add_finrank_ker δ₁
  have d₂ := LinearMap.finrank_range_add_finrank_ker δ₂
  have i₁ := Submodule.finrank_mono hker
  have i₂ := Submodule.finrank_mono hle
  have i₀ := Submodule.finrank_mono hconst
  rw [LinearMap.finrank_range_of_inj hcomp] at i₀
  rw [htop, finrank_top] at d₂
  simp only [Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card] at d₀ d₁ d₂ i₀
  rw [Nat.card_sum] at d₂
  have hχ := hL.two_mul_eulerChar_le hC
  have hcard := card_boundary_le hb
  have hdef : 0 < FlagMove.defect C.endPerm C.cornerPerm C.matePerm :=
    lt_of_le_of_ne (FlagMove.defect_nonneg C.isFlagSurface_boundary) fun e =>
      hφ₀ (FlagMove.IsSpherical.eulerChar_component C.isFlagSurface_boundary e.symm φ₀)
  unfold FlagMove.defect at hdef
  have hn3 : numCircles C.rot C.flip = Nat.card (Quotient C.cellSetoid) := rfl
  simp only [Edge, Reg, Vert] at *
  omega

end NormalSurfaces.Knottedness.PatternedComplex
