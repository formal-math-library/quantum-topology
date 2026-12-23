/-
Four classes of cocycles bound the Euler characteristic of the lakes from below.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeLoop
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeSide
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# The Euler characteristic of the lakes

When the cocycles of the lakes come, up to changes at their vertices, from values on pairs of
vertices of which there are at most four classes, counting cochains shows that there are at least
as many vertices and regions of the lakes as edges.

## Main results

* `PatternedComplex.card_lake_le`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv

/-- An additive map with a value other than zero on a finite group has a range of two elements
at least. -/
theorem two_le_card_range {A B : Type*} [AddGroup A] [AddGroup B] [Finite B] (f : A →+ B) {a : A}
    (ha : f a ≠ 0) : 2 ≤ Nat.card f.range :=
  Finite.one_lt_card_iff_nontrivial.2
    ⟨⟨0, ⟨f a, a, rfl⟩, fun e => ha (congrArg Subtype.val e).symm⟩⟩

/-- An additive map counts its source by kernel and range. -/
theorem card_eq_card_range_mul_card_ker {A B : Type*} [AddGroup A] [AddGroup B] (f : A →+ B) :
    Nat.card A = Nat.card f.range * Nat.card f.ker := by
  rw [AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup f.ker,
    Nat.card_congr (QuotientAddGroup.quotientKerEquivRange f).toEquiv]

/-- A subgroup of functions mod two keyed by two bits, with any two members of one key
differing inside `R`, has at most four times as many elements as `R`. -/
theorem card_le_four_mul {X : Type*} [Finite X] {K R : AddSubgroup (X → ZMod 2)}
    (key : K → ZMod 2 × ZMod 2) (h : ∀ x y, key x = key y → x.1 + y.1 ∈ R) :
    Nat.card K ≤ 4 * Nat.card R := by
  classical
  have hrep : ∀ x : K, ∃ y, key y = key x := fun x => ⟨x, rfl⟩
  let rep : ZMod 2 × ZMod 2 → K := fun c => if hc : ∃ y, key y = c then hc.choose else 0
  have hrep' : ∀ x : K, key (rep (key x)) = key x := fun x => by
    simp only [rep, dif_pos (hrep x)]
    exact (hrep x).choose_spec
  let Φ : K → (ZMod 2 × ZMod 2) × R := fun x =>
    (key x, ⟨x.1 + (rep (key x)).1, h _ _ (hrep' x).symm⟩)
  refine (Nat.card_le_card_of_injective Φ fun x y e => ?_).trans (le_of_eq ?_)
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    refine Subtype.ext ?_
    have e₂ := congrArg Subtype.val e₂
    simp only [Φ] at e₁ e₂
    rw [e₁] at e₂
    exact add_right_cancel e₂
  · simp

/-- **Counting a short complex mod two**: with kernel and total not zero and at most four classes
there are at most as many middle as outer basis elements. -/
theorem card_le_add_of_complex {V E R : Type} [Finite V] [Finite E] [Finite R]
    {δ₀ : (V → ZMod 2) →+ (E → ZMod 2)} {δ₁ : (E → ZMod 2) →+ (R → ZMod 2)}
    {tot : (R → ZMod 2) →+ ZMod 2} (htot : ∀ x, tot (δ₁ x) = 0)
    (hker : Nat.card δ₁.ker ≤ 4 * Nat.card δ₀.range) {a : R → ZMod 2} (ha : tot a ≠ 0)
    {b : V → ZMod 2} (hb : δ₀ b = 0) (hb' : b ≠ 0) :
    Nat.card E ≤ Nat.card V + Nat.card R := by
  have hfun : ∀ (X : Type) [Finite X], Nat.card (X → ZMod 2) = 2 ^ Nat.card X := fun X _ => by
    rw [Nat.card_fun, Nat.card_zmod]
  have hE := card_eq_card_range_mul_card_ker δ₁
  have hR := card_eq_card_range_mul_card_ker tot
  have hV := card_eq_card_range_mul_card_ker δ₀
  rw [hfun] at hE hR hV
  have hR2 : 2 ≤ Nat.card tot.range := two_le_card_range tot ha
  have hV2 : 2 ≤ Nat.card δ₀.ker := Finite.one_lt_card_iff_nontrivial.2
    ⟨⟨0, ⟨b, hb⟩, fun e => hb' (congrArg Subtype.val e).symm⟩⟩
  have h₁ : Nat.card δ₁.range ≤ Nat.card tot.ker :=
    Nat.card_le_card_of_injective (fun y => ⟨y.1, by
      obtain ⟨x, hx⟩ := y.2
      rw [AddMonoidHom.mem_ker, ← hx, htot]⟩) fun a b e =>
        Subtype.ext (congrArg (fun z : tot.ker => z.1) e)
  refine (Nat.pow_le_pow_iff_right one_lt_two).1 ?_
  rw [hE, pow_add, hR, hV]
  calc Nat.card δ₁.range * Nat.card δ₁.ker
      ≤ Nat.card tot.ker * (4 * Nat.card δ₀.range) := Nat.mul_le_mul h₁ hker
    _ = Nat.card δ₀.range * 2 * (2 * Nat.card tot.ker) := by ring
    _ ≤ Nat.card δ₀.range * Nat.card δ₀.ker * (Nat.card tot.range * Nat.card tot.ker) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hV2) (Nat.mul_le_mul_right _ hR2)

/-- Values equal on the pairs of an involution add up to zero over all fibres of a map. -/
theorem sum_fiber_sum_eq_zero {L R : Type*} [Fintype L] [Fintype R] [DecidableEq R] {m : L → L}
    (hmm : ∀ d, m (m d) = d) (hmne : ∀ d, m d ≠ d) {π : L → R} {x : L → ZMod 2}
    (hx : ∀ d, x (m d) = x d) : ∑ q, ∑ d : L with π d = q, x d = 0 := by
  rw [Finset.sum_fiberwise]
  exact Finset.sum_involution (fun d _ => m d)
    (fun d _ => by rw [hx, CharTwo.add_self_eq_zero]) (fun d _ _ => hmne d)
    (fun d _ => Finset.mem_univ _) fun d _ => hmm d

variable (C : PatternedComplex)

open scoped Classical in
/-- A value on the edges in the lakes that sums to zero round each region is a lake cocycle. -/
theorem isLakeCocycle_of_edgeValue (hsep : C.HasSeparateCaps)
    (hlake : ∀ d, C.kind (C.boundaryMate d) = .lake ↔ C.kind d = .lake)
    {x : Quotient (Perm.SameCycle.setoid (C.boundaryMate.subtypePerm
      (p := fun d => C.kind d = .lake) hlake)) → ZMod 2}
    (hx : ∀ d : {d // C.kind d = .lake},
      ∑ e : {d // C.kind d = .lake} with
        (⟦e⟧ : Quotient ((Perm.SameCycle.setoid C.next).comap Subtype.val)) = ⟦d⟧, x ⟦e⟧ = 0) :
    C.IsLakeCocycle fun d => if hd : C.kind d = .lake then x ⟦⟨d, hd⟩⟧ else 0 := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · simp only [dif_pos hd, dif_pos (hsep d hd)]
    exact congrArg x (Quotient.sound (Perm.SameCycle.symm ⟨1, rfl⟩))
  · refine Eq.trans ?_ (hx ⟨d, hd⟩)
    refine Finset.sum_bij' (fun e he => ⟨e, (C.kind_eq_of_sameRegion
        (mem_regionDarts.1 he)).trans hd⟩) (fun e _ => e.1) (fun e he => ?_) (fun e he => ?_)
      (fun e _ => rfl) (fun e _ => rfl) fun e he => ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound (Perm.SameCycle.symm (mem_regionDarts.1 he))
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      exact mem_regionDarts.2 (Perm.SameCycle.symm (Quotient.exact he :))
    · rw [dif_pos ((C.kind_eq_of_sameRegion (mem_regionDarts.1 he)).trans hd)]


/-- **At most four classes of cocycles leave the lakes an Euler characteristic of at least
zero.** -/
theorem card_lake_le (hsep : C.HasSeparateCaps) {V : Type*} {ω : Fin C.size → V}
    (hω : ∀ d e, C.vertexSetoid d e → ω e = ω d) (Wf : (V → V → ZMod 2) → Prop)
    (hz : ∀ z, C.IsLakeCocycle z → ∃ (w : V → V → ZMod 2) (g : Fin C.size → ZMod 2), Wf w ∧
      (∀ d e, C.vertexSetoid d e → g e = g d) ∧
      ∀ d, C.kind d = .lake → z d = w (ω d) (ω (C.next d)) + (g d + g (C.next d)))
    (F : (V → V → ZMod 2) → ZMod 2 × ZMod 2)
    (hF : ∀ w w', Wf w → Wf w' → F w = F w' → ∃ f : V → ZMod 2, ∀ d, C.kind d = .lake →
      w (ω d) (ω (C.next d)) + w' (ω d) (ω (C.next d)) = f (ω d) + f (ω (C.next d))) :
    Nat.card {d // C.kind d = .lake} ≤
      2 * (Nat.card (Quotient (C.vertexSetoid.comap
          (Subtype.val : {d // C.kind d = .lake} → Fin C.size))) +
        Nat.card (Quotient ((Perm.SameCycle.setoid C.next).comap
          (Subtype.val : {d // C.kind d = .lake} → Fin C.size)))) := by
  classical
  set L := {d // C.kind d = .lake}
  rcases isEmpty_or_nonempty L with hL | ⟨⟨d₀⟩⟩
  · rw [Nat.card_of_isEmpty]
    exact Nat.zero_le _
  have hlake : ∀ d, C.kind (C.boundaryMate d) = .lake ↔ C.kind d = .lake := fun d =>
    ⟨fun h => by simpa [boundaryMate_boundaryMate] using hsep _ h, hsep d⟩
  let m : Perm L := C.boundaryMate.subtypePerm hlake
  have hmm : ∀ x, m (m x) = x := fun x => Subtype.ext (C.boundaryMate_boundaryMate x.1)
  have hmne : ∀ x, m x ≠ x := fun x e =>
    boundaryMate_ne (show C.kind x.1 ≠ .glued by rw [x.2]; decide) (congrArg Subtype.val e)
  let nx : L → L := fun x => ⟨C.next x.1,
      (C.kind_eq_of_sameRegion (show C.SameRegion x.1 (C.next x.1) from
    Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _))).trans x.2⟩
  set sE := Perm.SameCycle.setoid m
  set sV := C.vertexSetoid.comap (Subtype.val : L → Fin C.size)
  set sR := (Perm.SameCycle.setoid C.next).comap (Subtype.val : L → Fin C.size)
  let EQ := Quotient sE
  let VQ := Quotient sV
  let RQ := Quotient sR
  have : Fintype EQ := Fintype.ofFinite _
  have : Fintype VQ := Fintype.ofFinite _
  have : Fintype RQ := Fintype.ofFinite _
  -- changes at the vertices
  let c₀ : (VQ → ZMod 2) → L → ZMod 2 := fun f x => f ⟦x⟧ + f ⟦nx x⟧
  have hc₀ : ∀ f x, c₀ f (m x) = c₀ f x := fun f x => by
    have hne : C.kind x.1 ≠ .glued := by rw [x.2]; decide
    have h₁ : (⟦nx (m x)⟧ : VQ) = ⟦x⟧ :=
      Quotient.sound (Setoid.symm' _ (vertexSetoid_next_boundaryMate hne))
    have h₂ : (⟦m x⟧ : VQ) = ⟦nx x⟧ := by
      refine Quotient.sound ?_
      have := vertexSetoid_next_boundaryMate (C := C) (kind_boundaryMate_ne hne)
      rw [boundaryMate_boundaryMate] at this
      exact this
    simp only [c₀, h₁, h₂, add_comm]
  let δ₀ : (VQ → ZMod 2) →+ (EQ → ZMod 2) := AddMonoidHom.mk' (fun f q => c₀ f q.out)
    fun f g => funext fun q => by simp only [c₀, Pi.add_apply]; exact add_add_add_comm _ _ _ _
  have hδ₀ : ∀ f x, δ₀ f ⟦x⟧ = c₀ f x := fun f x => by
    show c₀ f (⟦x⟧ : EQ).out = c₀ f x
    rcases (sameCycle_iff_of_involutive hmm).1
      (Perm.SameCycle.symm (Quotient.exact (Quotient.out_eq (⟦x⟧ : EQ)))) with e | e <;> rw [e]
    exact hc₀ f x
  let δ₁ : (EQ → ZMod 2) →+ (RQ → ZMod 2) := AddMonoidHom.mk'
    (fun x q => ∑ d : L with (⟦d⟧ : RQ) = q, x ⟦d⟧)
    fun x y => funext fun q => Finset.sum_add_distrib
  let tot : (RQ → ZMod 2) →+ ZMod 2 := AddMonoidHom.mk' (fun y => ∑ q, y q)
    fun x y => Finset.sum_add_distrib
  have htot : ∀ x, tot (δ₁ x) = 0 := fun x =>
    sum_fiber_sum_eq_zero hmm hmne fun d =>
      congrArg x (Quotient.sound ⟨1, by simp [hmm]⟩ : (⟦m d⟧ : EQ) = ⟦d⟧)
  -- cochains of kernel one as cocycles
  have hcoc : ∀ x ∈ δ₁.ker, C.IsLakeCocycle
      fun d => if hd : C.kind d = .lake then x ⟦⟨d, hd⟩⟧ else 0 := fun x hx =>
    C.isLakeCocycle_of_edgeValue hsep hlake fun d => congrFun (AddMonoidHom.mem_ker.1 hx) ⟦d⟧
  choose w g hw hg hwg using fun x : δ₁.ker => hz _ (hcoc x.1 x.2)
  have hdiff : ∀ x y : δ₁.ker, F (w x) = F (w y) → x.1 + y.1 ∈ δ₀.range := by
    intro x y e
    obtain ⟨f, hf⟩ := hF _ _ (hw x) (hw y) e
    refine ⟨Quotient.lift (fun d : L => f (ω d.1) + (g x d.1 + g y d.1)) fun a b hab => by
      have hab' : C.vertexSetoid a.1 b.1 := hab
      simp only [hω _ _ hab', hg x _ _ hab', hg y _ _ hab'], funext fun q => ?_⟩
    induction q using Quotient.inductionOn with | _ d => ?_
    rw [hδ₀]
    have h₁ := hwg x d.1 d.2
    have h₂ := hwg y d.1 d.2
    have h₃ := hf d.1 d.2
    simp only [dif_pos d.2] at h₁ h₂
    show f (ω d.1) + (g x d.1 + g y d.1) + (f (ω (nx d).1) + (g x (nx d).1 + g y (nx d).1)) =
      x.1 ⟦d⟧ + y.1 ⟦d⟧
    rw [h₁, h₂]
    generalize w x (ω d.1) (ω (C.next d.1)) = a, w y (ω d.1) (ω (C.next d.1)) = a',
      f (ω d.1) = b at h₃ ⊢
    show b + (g x d.1 + g y d.1) + (f (ω (C.next d.1)) + (g x (C.next d.1) + g y (C.next d.1))) =
      a + (g x d.1 + g x (C.next d.1)) + (a' + (g y d.1 + g y (C.next d.1)))
    generalize f (ω (C.next d.1)) = b', g x d.1 = c, g x (C.next d.1) = c', g y d.1 = c'',
      g y (C.next d.1) = c''' at h₃ ⊢
    revert a a' b b' c c' c'' c'''
    decide
  -- counting
  rw [← two_mul_card_cycles_of_involutive hmm hmne]
  refine Nat.mul_le_mul_left 2 (card_le_add_of_complex htot
    (card_le_four_mul (fun x => F (w x)) hdiff) (a := Pi.single ⟦d₀⟧ 1) ?_ (b := fun _ => 1)
    (funext fun q => CharTwo.add_self_eq_zero 1) fun e => one_ne_zero (congrFun e ⟦d₀⟧))
  show ∑ q, (Pi.single ⟦d₀⟧ 1 : RQ → ZMod 2) q ≠ 0
  rw [Finset.sum_pi_single']
  simp

end NormalSurfaces.Knottedness.PatternedComplex
