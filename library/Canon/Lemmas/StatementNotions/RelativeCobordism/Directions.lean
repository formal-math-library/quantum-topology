/-
Directions of the strands of a Kirby tangle.
-/
import Canon.Lemmas.FurtherTheory.Kirby.AdmissibleFixed
import Canon.Lemmas.StatementNotions.RelativeCobordism.DrawnHandles
import Mathlib.Data.ZMod.Basic

/-!
# Directions of the strands of a Kirby tangle

Directions at the ends of a diagram extend to its strands as soon as they fit every union of
strands: the numbers of strands that enter and leave it at the bottom and at the top agree modulo
`4`.  When diagrams are stacked the directions between them solve a system of linear equations.

## Main results

* `StatementNotions.drawsBetween_of_flow`: directions at the ends extend to the strands.
* `StatementNotions.exists_drawsBetween`: the strands of every diagram can be directed.
* `StatementNotions.drawsBetween_of_isAdmissible`: the strands of an admissible diagram can be
  directed from the first end of each pair to the second.
-/

open Kirby
open FurtherTheory.KirbyArcs
open FiniteTypeFoundations (pairSigns)

namespace StatementNotions

/-- Labels of the strands can be combined. -/
theorem arcLabels_zipWith {α β γ : Type*} (f : α → β → γ) {a b : ℕ} {D : KirbyDiagram a b} :
    ∀ {x y : List α} {x' y' : List β}, arcLabels D x y → arcLabels D x' y' →
      arcLabels D (List.zipWith f x x') (List.zipWith f y y') := by
  induction D with
  | id a => rintro x _ x' _ ⟨rfl, h⟩ ⟨rfl, h'⟩; exact ⟨rfl, by simp [h, h']⟩
  | comp D E hD hE => rintro x y x' y' ⟨z, h, k⟩ ⟨z', h', k'⟩; exact ⟨_, hD h h', hE k k'⟩
  | tensor D E hD hE =>
    rintro x y x' y' ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, k⟩ ⟨x₁', x₂', y₁', y₂', rfl, rfl, h', k'⟩
    refine ⟨_, _, _, _, List.zipWith_append ?_, List.zipWith_append ?_, hD h h', hE k k'⟩
    · rw [(arcLabels_length h).1, (arcLabels_length h').1]
    · rw [(arcLabels_length h).2, (arcLabels_length h').2]
  | crossing a b =>
    rintro x y x' y' ⟨u, v, hu, hv, rfl, rfl⟩ ⟨u', v', hu', hv', rfl, rfl⟩
    exact ⟨_, _, by simp [hu, hu'], by simp [hv, hv'], List.zipWith_append (hu.trans hu'.symm),
      List.zipWith_append (hv.trans hv'.symm)⟩
  | crossingInv a b =>
    rintro x y x' y' ⟨u, v, hu, hv, rfl, rfl⟩ ⟨u', v', hu', hv', rfl, rfl⟩
    exact ⟨_, _, by simp [hu, hu'], by simp [hv, hv'], List.zipWith_append (hv.trans hv'.symm),
      List.zipWith_append (hu.trans hu'.symm)⟩
  | cup => rintro x y x' y' ⟨rfl, c, rfl⟩ ⟨rfl, c', rfl⟩; exact ⟨rfl, f c c', rfl⟩
  | cap => rintro x y x' y' ⟨rfl, c, rfl⟩ ⟨rfl, c', rfl⟩; exact ⟨rfl, f c c', rfl⟩
  | ring n => rintro x _ x' _ ⟨rfl, h⟩ ⟨rfl, h'⟩; exact ⟨rfl, by simp [h, h']⟩

/-- The sign of a direction modulo `4`. -/
def sgn (s : Bool) : ZMod 4 :=
  bif s then 1 else -1

/-- The sum of the signs of the ends chosen by `x` when the ends have the directions `v`. -/
def flow : List Bool → List Bool → ZMod 4
  | c :: x, s :: v => (bif c then sgn s else 0) + flow x v
  | _, _ => 0

/-- The number of common members of two sets of ends, modulo `4`. -/
def common : List Bool → List Bool → ZMod 4
  | c :: x, d :: y => (bif c && d then 1 else 0) + common x y
  | _, _ => 0

theorem flow_append : ∀ {x v x' v' : List Bool}, x.length = v.length →
    flow (x ++ x') (v ++ v') = flow x v + flow x' v'
  | [], [], _, _, _ => (zero_add _).symm
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: x, s :: v, x', v', h => by
    simp only [List.cons_append, flow, flow_append (Nat.succ.inj h), add_assoc]

theorem flow_replicate : ∀ (n : ℕ) (v : List Bool), flow (List.replicate n false) v = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: v => (zero_add _).trans (flow_replicate n v)

theorem common_replicate : ∀ (n : ℕ) (x : List Bool), common (List.replicate n false) x = 0
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, _ :: x => (zero_add _).trans (common_replicate n x)

theorem replicate_xor {x : List Bool} : ∀ {n : ℕ}, x.length = n →
    List.zipWith xor (List.replicate n false) x = x := by
  rintro _ rfl
  induction x with
  | nil => rfl
  | cons c x ih => simpa [List.replicate_succ] using ih

theorem common_comm : ∀ x y : List Bool, common x y = common y x
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | c :: x, d :: y => by simp only [common, common_comm x y, Bool.and_comm]

theorem common_append : ∀ {x y x' y' : List Bool}, x.length = y.length →
    common (x ++ x') (y ++ y') = common x y + common x' y'
  | [], [], _, _, _ => (zero_add _).symm
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | c :: x, d :: y, x', y', h => by
    simp only [List.cons_append, common, common_append (Nat.succ.inj h), add_assoc]

theorem flow_xor : ∀ {x y v : List Bool}, x.length = v.length → y.length = v.length →
    flow (List.zipWith xor x y) v = flow x v + flow y v - 2 * common x y
  | [], [], [], _, _ => by simp [flow, common]
  | c :: x, d :: y, s :: v, hx, hy => by
    have h : ∀ c d s, (bif c ^^ d then sgn s else 0) = (bif c then sgn s else 0) +
        (bif d then sgn s else 0) - 2 * (bif c && d then 1 else 0) := by decide
    simp only [List.zipWith_cons_cons, flow, common, flow_xor (Nat.succ.inj hx) (Nat.succ.inj hy),
      h]
    ring
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h

theorem two_mul_common_xor : ∀ {x y z : List Bool}, x.length = z.length → y.length = z.length →
    2 * common (List.zipWith xor x y) z = 2 * common x z + 2 * common y z
  | [], [], [], _, _ => by simp [common]
  | c :: x, d :: y, e :: z, hx, hy => by
    have h : ∀ c d e : Bool, (2 * bif (c ^^ d) && e then 1 else 0 : ZMod 4) =
        2 * (bif c && e then 1 else 0) + 2 * (bif d && e then 1 else 0) := by decide
    simp only [List.zipWith_cons_cons, common, mul_add, h,
      two_mul_common_xor (Nat.succ.inj hx) (Nat.succ.inj hy)]
    ring
  | [], _, _ :: _, h, _ => by simp at h
  | _ :: _, _, [], h, _ => by simp at h
  | _, [], _ :: _, _, h => by simp at h
  | _, _ :: _, [], _, h => by simp at h

theorem two_mul_common_xor_xor {n : ℕ} {x y z w : List Bool} (hx : x.length = n)
    (hy : y.length = n) (hz : z.length = n) (hw : w.length = n) :
    2 * common (List.zipWith xor x y) (List.zipWith xor z w) =
      2 * common x z + 2 * common x w + 2 * common y z + 2 * common y w := by
  rw [two_mul_common_xor (by simp [hx, hz, hw]) (by simp [hy, hz, hw]), common_comm x,
    common_comm y, two_mul_common_xor (hz.trans hx.symm) (hw.trans hx.symm),
    two_mul_common_xor (hz.trans hy.symm) (hw.trans hy.symm), common_comm z x, common_comm w x,
    common_comm z y, common_comm w y]
  ring

theorem two_mul_flow : ∀ {x v : List Bool}, x.length = v.length → 2 * flow x v = 2 * common x x
  | [], [], _ => rfl
  | c :: x, s :: v, h => by
    have e : ∀ c s, (2 * bif c then sgn s else 0 : ZMod 4) = 2 * (bif c && c then 1 else 0) := by
      decide
    simp only [flow, common, mul_add, e, two_mul_flow (Nat.succ.inj h)]

/-- Two unions of strands have as many common ends at the bottom as at the top, up to a multiple
of `2`. -/
theorem two_mul_common_eq {a b : ℕ} {D : KirbyDiagram a b} : ∀ {x y x' y' : List Bool},
    arcLabels D x y → arcLabels D x' y' → 2 * common x x' = 2 * common y y' := by
  induction D with
  | id a => rintro x _ x' _ ⟨rfl, -⟩ ⟨rfl, -⟩; rfl
  | comp D E hD hE => rintro x y x' y' ⟨z, h, k⟩ ⟨z', h', k'⟩; exact (hD h h').trans (hE k k')
  | tensor D E hD hE =>
    rintro x y x' y' ⟨x₁, x₂, y₁, y₂, rfl, rfl, h, k⟩ ⟨x₁', x₂', y₁', y₂', rfl, rfl, h', k'⟩
    rw [common_append ((arcLabels_length h).1.trans (arcLabels_length h').1.symm),
      common_append ((arcLabels_length h).2.trans (arcLabels_length h').2.symm), mul_add, mul_add,
      hD h h', hE k k']
  | crossing a b =>
    rintro x y x' y' ⟨u, v, hu, hv, rfl, rfl⟩ ⟨u', v', hu', hv', rfl, rfl⟩
    rw [common_append (hu.trans hu'.symm), common_append (hv.trans hv'.symm), add_comm]
  | crossingInv a b =>
    rintro x y x' y' ⟨u, v, hu, hv, rfl, rfl⟩ ⟨u', v', hu', hv', rfl, rfl⟩
    rw [common_append (hu.trans hu'.symm), common_append (hv.trans hv'.symm), add_comm]
  | cup => rintro x y x' y' ⟨rfl, c, rfl⟩ ⟨rfl, c', rfl⟩; revert c c'; decide
  | cap => rintro x y x' y' ⟨rfl, c, rfl⟩ ⟨rfl, c', rfl⟩; revert c c'; decide
  | ring n => rintro x _ x' _ ⟨rfl, -⟩ ⟨rfl, -⟩; rfl

/-- **A consistent system of equations for directions is solvable.** -/
theorem exists_flow_eq : ∀ (n : ℕ) (C : List Bool → ZMod 4 → Prop),
    (∀ y c, C y c → y.length = n) →
    (∀ y c z d, C y c → C z d → C (List.zipWith xor y z) (c + d - 2 * common y z)) →
    (∀ c, C (List.replicate n false) c → c = 0) → (∀ y c, C y c → 2 * c = 2 * common y y) →
    ∃ w : List Bool, w.length = n ∧ ∀ y c, C y c → flow y w = c
  | 0, C, hl, _, h0, _ => ⟨[], rfl, fun y c h => by
      obtain rfl := List.eq_nil_of_length_eq_zero (hl y c h)
      exact (h0 c h).symm⟩
  | n + 1, C, hl, hadd, h0, hodd => by
    obtain ⟨s, hs⟩ : ∃ s, ∀ c, C (true :: List.replicate n false) c → c = sgn s := by
      by_cases h : ∃ c, C (true :: List.replicate n false) c
      · obtain ⟨d, hd⟩ := h
        have h2 := hodd _ _ hd
        simp only [common, common_replicate, add_zero] at h2
        obtain ⟨s, rfl⟩ := (show ∀ d : ZMod 4, 2 * d = 2 * (bif true && true then 1 else 0) →
          ∃ s, d = sgn s by decide) d h2
        refine ⟨s, fun c hc => ?_⟩
        have h3 := h0 _ (by simpa [List.replicate_succ] using hadd _ _ _ _ hc hd)
        simp only [common, common_replicate, add_zero] at h3
        exact (show ∀ (c : ZMod 4) s, c + sgn s - 2 * (bif true && true then 1 else 0) = 0 →
          c = sgn s by decide) c s h3
      · exact ⟨true, fun c hc => absurd ⟨c, hc⟩ h⟩
    let C' : List Bool → ZMod 4 → Prop := fun y c => ∃ b, C (b :: y) (c + bif b then sgn s else 0)
    have hadd' : ∀ y c z d, C' y c → C' z d →
        C' (List.zipWith xor y z) (c + d - 2 * common y z) := by
      rintro y c z d ⟨b, h⟩ ⟨e, k⟩
      refine ⟨b ^^ e, ?_⟩
      have h' : ∀ b e s, (bif b ^^ e then sgn s else 0) = (bif b then sgn s else 0) +
        (bif e then sgn s else 0) - 2 * (bif b && e then 1 else 0) := by decide
      have e' := hadd _ _ _ _ h k
      rwa [show (c + bif b then sgn s else 0) + (d + bif e then sgn s else 0) -
          2 * common (b :: y) (e :: z) = c + d - 2 * common y z + bif b ^^ e then sgn s else 0 by
        rw [h', common]
        ring] at e'
    have h0' : ∀ c, C' (List.replicate n false) c → c = 0 := by
      rintro c ⟨b, h⟩
      cases b
      · exact h0 _ (by simpa [List.replicate_succ] using h)
      · simpa using hs _ h
    have hodd' : ∀ y c, C' y c → 2 * c = 2 * common y y := by
      rintro y c ⟨b, h⟩
      have h' : ∀ b s, (2 * bif b then sgn s else 0 : ZMod 4) = 2 * (bif b && b then 1 else 0) := by
        decide
      have := hodd _ _ h
      rw [common, mul_add, mul_add, h'] at this
      linear_combination this
    obtain ⟨w, hw, hC⟩ := exists_flow_eq n C' (fun y c ⟨b, h⟩ => Nat.succ.inj (hl _ _ h)) hadd' h0'
      hodd'
    refine ⟨s :: w, by simp [hw], fun y c h => ?_⟩
    obtain ⟨b, y, rfl⟩ := List.exists_cons_of_length_eq_add_one (hl _ _ h)
    rw [flow, hC y (c - bif b then sgn s else 0) ⟨b, by simpa using h⟩]
    ring

/-- Two words are equal when all sums of their signs are. -/
theorem eq_of_flow_eq : ∀ {n : ℕ} {v w : List Bool}, v.length = n → w.length = n →
    (∀ x : List Bool, x.length = n → flow x v = flow x w) → v = w
  | 0, v, w, hv, hw, _ => by
    rw [List.eq_nil_of_length_eq_zero hv, List.eq_nil_of_length_eq_zero hw]
  | n + 1, v, w, hv, hw, h => by
    obtain ⟨s, v, rfl⟩ := List.exists_cons_of_length_eq_add_one hv
    obtain ⟨t, w, rfl⟩ := List.exists_cons_of_length_eq_add_one hw
    have h₁ := h (true :: List.replicate n false) (by simp)
    simp only [flow, flow_replicate, add_zero] at h₁
    rw [(show ∀ s t, (bif true then sgn s else 0) = (bif true then sgn t else 0) → s = t by decide)
      s t h₁, eq_of_flow_eq (Nat.succ.inj hv) (Nat.succ.inj hw) fun x hx => ?_]
    simpa [flow] using h (false :: x) (by simp [hx])

/-- **Directions at the ends extend to the strands** if they fit every union of strands. -/
theorem drawsBetween_of_flow {a b : ℕ} {D : KirbyDiagram a b} : ∀ {v w : List Bool},
    v.length = a → w.length = b → (∀ x y, arcLabels D x y → flow x v = flow y w) →
      DrawsBetween D v w := by
  induction D with
  | id a =>
    intro v w hv hw h
    rw [eq_of_flow_eq hv hw fun x hx => h x x ⟨rfl, hx⟩]
    exact .id hw
  | @comp a b c D E hD hE =>
    intro v u hv hu h
    let C : List Bool → ZMod 4 → Prop := fun y e => ∃ x p q z, arcLabels D x p ∧ arcLabels E q z ∧
      y = List.zipWith xor p q ∧ e = flow x v + flow z u - 2 * common p q
    have hadd : ∀ y c z d, C y c → C z d → C (List.zipWith xor y z) (c + d - 2 * common y z) := by
      rintro _ _ _ _ ⟨x, p, q, z, hx, hz, rfl, rfl⟩ ⟨x', p', q', z', hx', hz', rfl, rfl⟩
      have hp := (arcLabels_length hx).2
      have hp' := (arcLabels_length hx').2
      have hq := (arcLabels_length hz).1
      have hq' := (arcLabels_length hz').1
      refine ⟨_, _, _, _, arcLabels_zipWith xor hx hx', arcLabels_zipWith xor hz hz', ?_, ?_⟩
      · refine List.ext_getElem (by simp [hp, hp', hq, hq']) fun i _ _ => ?_
        simp only [List.getElem_zipWith]
        exact (show ∀ a b c d : Bool, ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) by decide)
          _ _ _ _
      · rw [flow_xor ((arcLabels_length hx).1.trans hv.symm) ((arcLabels_length hx').1.trans hv.symm),
          flow_xor ((arcLabels_length hz).2.trans hu.symm) ((arcLabels_length hz').2.trans hu.symm),
          two_mul_common_eq hx hx', ← two_mul_common_eq hz hz',
          two_mul_common_xor_xor hp hq hp' hq', two_mul_common_xor_xor hp hp' hq hq',
          common_comm q p']
        ring
    have h0 : ∀ c, C (List.replicate b false) c → c = 0 := by
      rintro e ⟨x, p, q, z, hx, hz, hpq, rfl⟩
      have hp := (arcLabels_length hx).2
      have hq := (arcLabels_length hz).1
      obtain rfl : p = q := List.ext_getElem (hp.trans hq.symm) fun i h h' => by
        have := congrArg (·[i]?) hpq
        simpa [h, h', hp ▸ h] using this
      have h2 := two_mul_common_eq hx hx
      rw [← two_mul_flow ((arcLabels_length hx).1.trans hv.symm)] at h2
      rw [← h x z ⟨p, hx, hz⟩]
      linear_combination h2
    have hodd : ∀ y c, C y c → 2 * c = 2 * common y y := by
      rintro _ _ ⟨x, p, q, z, hx, hz, rfl, rfl⟩
      have h4 : (4 : ZMod 4) = 0 := rfl
      rw [two_mul_common_xor_xor (arcLabels_length hx).2 (arcLabels_length hz).1
        (arcLabels_length hx).2 (arcLabels_length hz).1, ← two_mul_common_eq hx hx,
        two_mul_common_eq hz hz, ← two_mul_flow ((arcLabels_length hx).1.trans hv.symm),
        ← two_mul_flow ((arcLabels_length hz).2.trans hu.symm), common_comm q p]
      linear_combination (-2 * common p q) * h4
    obtain ⟨w, hw, hC⟩ := exists_flow_eq b C (by
      rintro y e ⟨x, p, q, z, hx, hz, rfl, rfl⟩
      simp [(arcLabels_length hx).2, (arcLabels_length hz).1]) hadd h0 hodd
    refine .comp (hD hv hw fun x y hx => ?_) (hE hw hu fun y z hy => ?_)
    · refine (hC y (flow x v) ⟨x, y, _, _, hx, arcLabels_replicate false E, ?_, ?_⟩).symm
      · rw [List.zipWith_comm_of_comm Bool.xor_comm, replicate_xor (arcLabels_length hx).2]
      · rw [flow_replicate, common_comm, common_replicate]
        ring
    · refine hC y (flow z u) ⟨_, _, y, z, arcLabels_replicate false D, hy, ?_, ?_⟩
      · rw [replicate_xor (arcLabels_length hy).1]
      · rw [flow_replicate, common_replicate]
        ring
  | @tensor a b c d D E hD hE =>
    intro v w hv hw h
    obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₁.length = a ∧ v₂.length = c :=
      ⟨v.take a, v.drop a, by simp, by simp [hv], by simp [hv]⟩
    obtain ⟨w₁, w₂, rfl, hw₁, hw₂⟩ : ∃ w₁ w₂, w = w₁ ++ w₂ ∧ w₁.length = b ∧ w₂.length = d :=
      ⟨w.take b, w.drop b, by simp, by simp [hw], by simp [hw]⟩
    refine .tensor (hD hv₁ hw₁ fun x y hx => ?_) (hE hv₂ hw₂ fun x y hx => ?_)
    · have := h _ _ ⟨_, _, _, _, rfl, rfl, hx, arcLabels_replicate false E⟩
      rwa [flow_append ((arcLabels_length hx).1.trans hv₁.symm),
        flow_append ((arcLabels_length hx).2.trans hw₁.symm), flow_replicate, flow_replicate,
        add_zero, add_zero] at this
    · have := h _ _ ⟨_, _, _, _, rfl, rfl, arcLabels_replicate false D, hx⟩
      rwa [flow_append (by simp [hv₁]), flow_append (by simp [hw₁]), flow_replicate, flow_replicate,
        zero_add, zero_add] at this
  | crossing a b =>
    intro v w hv hw h
    obtain ⟨v₁, v₂, rfl, hv₁, hv₂⟩ : ∃ v₁ v₂, v = v₁ ++ v₂ ∧ v₁.length = a ∧ v₂.length = b :=
      ⟨v.take a, v.drop a, by simp, by simp [hv], by simp [hv]⟩
    obtain rfl : w = v₂ ++ v₁ := by
      refine eq_of_flow_eq (n := b + a) (by omega) (by simp [hv₁, hv₂]) fun x hx => ?_
      obtain ⟨x₂, x₁, rfl, h₂, h₁⟩ : ∃ x₂ x₁, x = x₂ ++ x₁ ∧ x₂.length = b ∧ x₁.length = a :=
        ⟨x.take b, x.drop b, by simp, by simp [hx], by simp [hx]⟩
      rw [← h (x₁ ++ x₂) (x₂ ++ x₁) ⟨x₁, x₂, h₁, h₂, rfl, rfl⟩, flow_append (h₁.trans hv₁.symm),
        flow_append (h₂.trans hv₂.symm), add_comm]
    exact .crossing hv₁ hv₂
  | crossingInv a b =>
    intro v w hv hw h
    obtain ⟨v₂, v₁, rfl, hv₂, hv₁⟩ : ∃ v₂ v₁, v = v₂ ++ v₁ ∧ v₂.length = b ∧ v₁.length = a :=
      ⟨v.take b, v.drop b, by simp, by simp [hv], by simp [hv]⟩
    obtain rfl : w = v₁ ++ v₂ := by
      refine eq_of_flow_eq (n := a + b) (by omega) (by simp [hv₁, hv₂]) fun x hx => ?_
      obtain ⟨x₁, x₂, rfl, h₁, h₂⟩ : ∃ x₁ x₂, x = x₁ ++ x₂ ∧ x₁.length = a ∧ x₂.length = b :=
        ⟨x.take a, x.drop a, by simp, by simp [hx], by simp [hx]⟩
      rw [← h (x₂ ++ x₁) (x₁ ++ x₂) ⟨x₁, x₂, h₁, h₂, rfl, rfl⟩, flow_append (h₁.trans hv₁.symm),
        flow_append (h₂.trans hv₂.symm), add_comm]
    exact .crossingInv hv₁ hv₂
  | cup =>
    intro v w hv hw h
    obtain rfl := List.eq_nil_of_length_eq_zero hv
    obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 hw
    rw [(show ∀ s t, flow [] [] = flow [true, true] [s, t] → t = !s by decide) s t
      (h _ _ ⟨rfl, true, rfl⟩)]
    exact .cup s
  | cap =>
    intro v w hv hw h
    obtain rfl := List.eq_nil_of_length_eq_zero hw
    obtain ⟨s, t, rfl⟩ := List.length_eq_two.1 hv
    rw [(show ∀ s t, flow [true, true] [s, t] = flow [] [] → t = !s by decide) s t
      (h _ _ ⟨rfl, true, rfl⟩)]
    exact .cap s
  | ring n =>
    intro v w hv hw h
    rw [eq_of_flow_eq hv hw fun x hx => h x x ⟨rfl, hx⟩]
    exact .ring hw

theorem flow_not : ∀ x v : List Bool, flow x (v.map not) = -flow x v
  | [], _ => by simp [flow]
  | _ :: _, [] => by simp [flow]
  | c :: x, s :: v => by
    have e : ∀ c s, (bif c then sgn !s else 0 : ZMod 4) = -bif c then sgn s else 0 := by decide
    rw [List.map_cons, flow, flow, flow_not x v, e, neg_add]

/-- **The strands of every diagram can be directed.** -/
theorem exists_drawsBetween {a b : ℕ} (D : KirbyDiagram a b) :
    ∃ v w : List Bool, DrawsBetween D v w := by
  have h4 : (2 + 2 : ZMod 4) = 0 := rfl
  have key := exists_flow_eq (a + b)
    (fun z c => c = 0 ∧ ∃ x y, arcLabels D x y ∧ z = x ++ y) ?_ ?_ (fun c h => h.1) ?_
  · obtain ⟨u, hu, h⟩ := key
    refine ⟨u.take a, (u.drop a).map not, drawsBetween_of_flow (by simp [hu]) (by simp [hu])
      fun x y hD => ?_⟩
    have e := h _ _ ⟨rfl, x, y, hD, rfl⟩
    rw [← u.take_append_drop a, flow_append (by simp [hu, (arcLabels_length hD).1])] at e
    rw [flow_not, eq_neg_of_add_eq_zero_left e]
  · rintro _ _ ⟨-, x, y, h, rfl⟩
    rw [List.length_append, (arcLabels_length h).1, (arcLabels_length h).2]
  · rintro _ _ _ _ ⟨rfl, x, y, h, rfl⟩ ⟨rfl, x', y', h', rfl⟩
    have hx := (arcLabels_length h).1.trans (arcLabels_length h').1.symm
    refine ⟨?_, _, _, arcLabels_zipWith xor h h', List.zipWith_append hx⟩
    rw [common_append hx, mul_add, two_mul_common_eq h h', ← add_mul, h4, zero_mul, add_zero,
      sub_zero]
  · rintro _ _ ⟨rfl, x, y, h, rfl⟩
    rw [common_append rfl, mul_add, two_mul_common_eq h h, ← add_mul, h4, zero_mul, mul_zero]

/-- As many strands enter as leave the ends of a union of pairs with the signs `+-`. -/
theorem flow_pairSigns {σ : Bool → ℕ} (hσ : Function.Injective σ) : ∀ {n : ℕ} {x : List Bool},
    Paired n (x.map σ) → flow x (pairSigns n) = 0
  | 0, _, h => by
    rw [List.map_eq_nil_iff.1 h]
    rfl
  | n + 1, x, ⟨y, c, e, h⟩ => by
    obtain ⟨x, z, rfl, rfl, hz⟩ := List.map_eq_append_iff.1 e
    obtain ⟨d, d', rfl⟩ := List.length_eq_two.1 ((List.length_map σ).symm.trans (congrArg _ hz))
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at hz
    obtain rfl := hσ (hz.1.trans hz.2.symm)
    have hl : x.length = (pairSigns n).length := by
      rw [length_pairSigns, ← h.length_eq, List.length_map]
    rw [pairSigns_add n 1, flow_append hl, flow_pairSigns hσ h, zero_add]
    exact (show ∀ d, flow [d, d] (pairSigns 1) = 0 by decide) d

/-- **The strands of an admissible diagram can be directed** from the first end of each pair at the
bottom to the second, and back at the top. -/
theorem drawsBetween_of_isAdmissible {s t : ℕ} {D : KirbyDiagram (2 * s) (2 * t)}
    (hD : IsAdmissible D) : DrawsBetween D (pairSigns s) (pairSigns t) := by
  have hσ : Function.Injective fun b : Bool => if b then 1 else 0 := by decide
  refine drawsBetween_of_flow (length_pairSigns s) (length_pairSigns t) fun x y h => ?_
  have h' := arcLabels_zipWith (fun b _ => if b then 1 else 0) h h
  simp only [List.zipWith_self] at h'
  obtain ⟨hx, hy⟩ := (isAdmissible_iff_paired.1 hD _ _).1 h'
  rw [flow_pairSigns hσ hx, flow_pairSigns hσ hy]

end StatementNotions
