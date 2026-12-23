/-
A disc without a colouring has an odd boundary loop.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Class.Level
import Canon.Lemmas.NormalSurfaces.Knottedness.Disc
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeColouring
import Mathlib.Data.Sym.Sym2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Odd boundary loops

Send the corners of a complex to vertices, one for each vertex of the complex, so that cocycles of
the lakes come from values on pairs of these vertices up to changes at the vertices of the lakes.
Either the boundary of a disc parts the lakes into two colours, or by duality some such values
are odd along the loop of vertices that this boundary passes. This loop is null in every group of
values on the cells, as a disc is simply connected.

## Main definitions

* `PatternedComplex.IsLakeCocycle`: values mod two on the edges of the lakes, summing to zero
  round each lake.
* `PatternedComplex.endVertex`, `Pattern.pointValue`: one end of an edge; the value of a point
  moved there.

## Main results

* `PatternedComplex.Pattern.IsDisc.exists_isColouring_or_oddLoop`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable (C : PatternedComplex)

/-- Values mod two on the edges of the lakes with sum zero round every lake. -/
structure IsLakeCocycle (z : Fin C.size → ZMod 2) : Prop where
  /-- The two darts of an edge of the lakes have one value. -/
  mate : ∀ d, C.kind d = .lake → z (C.boundaryMate d) = z d
  /-- The values round a lake add up to zero. -/
  rim : ∀ d, C.kind d = .lake → ∑ e ∈ C.regionDarts d, z e = 0

/-- A linear functional on functions is the sum against its values on the units. -/
theorem apply_eq_sum_single {X : Type*} [Fintype X] [DecidableEq X]
    (φ : Module.Dual (ZMod 2) (X → ZMod 2)) (f : X → ZMod 2) :
    φ f = ∑ x, f x * φ (Pi.single x 1) := by
  conv_lhs => rw [← Finset.univ_sum_single f]
  rw [map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul', smul_eq_mul, mul_one]

variable {C}

/-- Either numbers on the lakes change as values at their vertices do, or they meet some cycle of
edges oddly, spread over the corners. -/
theorem exists_potential_or_oddCycle (hsep : C.HasSeparateCaps) (n : Fin C.size → ZMod 2) :
    (∃ c : Fin C.size → ZMod 2, (∀ d, c (C.turn d) = c d) ∧
      ∀ d, C.kind d = .lake → c d + c (C.boundaryMate d) = n d) ∨
    ∃ q χ₀ : Fin C.size → ZMod 2,
      (∀ d, C.kind d = .lake → q d + q (C.turn d) = χ₀ d + χ₀ (C.boundaryMate d)) ∧
      ∑ d with C.kind d = .lake, n d * χ₀ d = 1 := by
  classical
  have hlake : ∀ d, C.kind (C.boundaryMate d) = .lake ↔ C.kind d = .lake := fun d =>
    ⟨fun h => by simpa [boundaryMate_boundaryMate] using hsep _ h, hsep d⟩
  let Q := Quotient (Perm.SameCycle.setoid C.turn)
  let T₀ : (Q → ZMod 2) →ₗ[ZMod 2] (Fin C.size → ZMod 2) :=
    { toFun := fun h d => if C.kind d = .lake then h ⟦d⟧ + h ⟦C.boundaryMate d⟧ else 0
      map_add' := fun h h' => funext fun d => by
        by_cases hd : C.kind d = .lake <;> simp [hd, add_add_add_comm]
      map_smul' := fun a h => funext fun d => by
        by_cases hd : C.kind d = .lake <;> simp [hd, mul_add] }
  let n' : Fin C.size → ZMod 2 := fun d => if C.kind d = .lake then n d else 0
  by_cases hn : n' ∈ LinearMap.range T₀
  · obtain ⟨h, hh⟩ := hn
    refine Or.inl ⟨fun d => h ⟦d⟧, fun d => congrArg h (Quotient.sound
      (Perm.SameCycle.symm ⟨1, by simp⟩)), fun d hd => ?_⟩
    simpa [T₀, n', hd] using congrFun hh d
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hn
  push Not at hn
  obtain ⟨φ, hφ, hφn⟩ := hn
  set χ₀ : Fin C.size → ZMod 2 := fun d => φ (Pi.single d 1) with hχ₀
  let χ : Fin C.size → ZMod 2 := fun d =>
    if C.kind d = .lake then χ₀ d + χ₀ (C.boundaryMate d) else 0
  have hkill : ∀ h : Q → ZMod 2, ∑ d, χ d * h ⟦d⟧ = 0 := fun h => by
    have h0 := (Submodule.mem_dualAnnihilator φ).1 hφ _ ⟨h, rfl⟩
    rw [apply_eq_sum_single] at h0
    rw [← h0]
    simp only [T₀, LinearMap.coe_mk, AddHom.coe_mk, χ, ite_mul, zero_mul, add_mul,
      ← Finset.sum_filter, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun d _ => mul_comm _ _
    · refine Finset.sum_equiv C.boundaryMate (fun d => by simp [hlake]) fun d _ => ?_
      rw [boundaryMate_boundaryMate, mul_comm]
  let T₁ : (Fin C.size → ZMod 2) →ₗ[ZMod 2] (Fin C.size → ZMod 2) :=
    { toFun := fun q d => q d + q (C.turn d)
      map_add' := fun q q' => funext fun d => add_add_add_comm _ _ _ _
      map_smul' := fun a q => funext fun d => (mul_add a _ _).symm }
  obtain ⟨q, hq⟩ : χ ∈ LinearMap.range T₁ := by
    rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff]
    intro ψ hψ
    set a : Fin C.size → ZMod 2 := fun d => ψ (Pi.single d 1) with ha
    have hturn : ∀ d, a (C.turn d) = a d := fun d => by
      have h0 := (Submodule.mem_dualAnnihilator ψ).1 hψ _ ⟨Pi.single (C.turn d) 1, rfl⟩
      rw [apply_eq_sum_single] at h0
      simp only [T₁, LinearMap.coe_mk, AddHom.coe_mk, add_mul, Finset.sum_add_distrib,
        Pi.single_apply, (C.turn).injective.eq_iff, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true] at h0
      exact CharTwo.add_eq_zero.1 h0
    have hcls : ∀ x y, C.turn.SameCycle x y → a x = a y := fun x y h => by
      obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
      clear h
      induction k with
      | zero => rfl
      | succ k ih => rw [pow_succ', Perm.mul_apply, hturn, ih]
    rw [apply_eq_sum_single]
    exact (Finset.sum_congr rfl fun d _ => rfl).trans (hkill (Quotient.lift a hcls))
  refine Or.inr ⟨q, χ₀, fun d hd => by simpa [T₁, χ, hd] using congrFun hq d, ?_⟩
  have h1 : φ n' = 1 := by
    revert hφn
    generalize φ n' = y
    revert y
    decide
  rw [← h1, apply_eq_sum_single, Finset.sum_filter]
  simp [n', χ₀, ite_mul]

section Ends

variable {V : Type*} {ω : Fin C.size → V}

/-- One of the two ends of an edge, the same for all its darts. -/
noncomputable def endVertex (ω : Fin C.size → V) (d : Fin C.size) : V :=
  (s(ω d, ω (C.next d))).out.1

/-- The chosen end is one of the two. -/
theorem endVertex_eq_or (ω : Fin C.size → V) (d : Fin C.size) :
    endVertex ω d = ω d ∨ endVertex ω d = ω (C.next d) :=
  Sym2.mem_iff.1 (Sym2.out_fst_mem _)

/-- The chosen end is a corner of the region. -/
theorem exists_sameRegion_endVertex (ω : Fin C.size → V) (d : Fin C.size) :
    ∃ a, C.SameRegion d a ∧ endVertex ω d = ω a := by
  rcases endVertex_eq_or ω d with h | h
  · exact ⟨d, Perm.SameCycle.refl _ _, h⟩
  · exact ⟨C.next d, ⟨1, by simp⟩, h⟩

variable (hω : ∀ d e, C.vertexSetoid d e → ω e = ω d)
include hω

/-- All darts of an edge have one chosen end. -/
theorem endVertex_congr {d e : Fin C.size} (h : circleSetoid C.flip C.glue d e) :
    endVertex ω e = endVertex ω d := by
  have hωrot : ∀ d, ω (C.rot d) = ω d := fun d => hω _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))
  have hωnext : ∀ d, ω (C.next d) = ω (C.flip d) := fun d => by rw [next_apply, hωrot]
  refine (circleSetoid_le (r := Setoid.ker (endVertex ω)) (fun x => ?_) (fun x => ?_) h).symm
  · show (endVertex ω) x = (endVertex ω) (C.flip x)
    simp only [endVertex, hωnext, C.flip_flip]
    rw [Sym2.eq_swap]
  · show (endVertex ω) x = (endVertex ω) (C.glue x)
    by_cases hx : C.kind x = .glued
    · have h1 : ω (C.next (C.glue x)) = ω x :=
        hω _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hx, rfl⟩))
      have h2 : ω (C.glue x) = ω (C.next x) := by
        have hx' : C.kind (C.next x) = .glued := by rw [next_apply, C.kind_next, hx]
        have := hω _ _ (Relation.EqvGen.rel (C.next x) _ (Or.inr ⟨hx', rfl⟩))
        rwa [show C.next (C.glue (C.next x)) = C.glue x from C.next_glue_next x hx] at this
      simp only [endVertex, h1, h2]
      rw [Sym2.eq_swap]
    · rw [C.glue_eq_self hx]

/-- Mated darts have one chosen end. -/
theorem endVertex_boundaryMate (d : Fin C.size) :
    endVertex ω (C.boundaryMate d) = endVertex ω d :=
  endVertex_congr hω (circleSetoid_boundaryMate d)

end Ends

/-- The cycle of edges gives values on the edges of the lakes. -/
theorem isLakeCocycle_of_oddCycle (hsep : C.HasSeparateCaps) {q χ₀ : Fin C.size → ZMod 2}
    (hq : ∀ d, C.kind d = .lake → q d + q (C.turn d) = χ₀ d + χ₀ (C.boundaryMate d)) :
    C.IsLakeCocycle fun d => if C.kind d = .lake then q d + q (C.next d) else 0 := by
  refine ⟨fun d hd => ?_, fun d hd => ?_⟩
  · have hm := hsep d hd
    have h1 := hq d hd
    have h2 := hq (C.boundaryMate d) hm
    simp only [turn_apply, boundaryMate_boundaryMate] at h1 h2
    simp only [hm, hd, if_true]
    generalize q d = a, q (C.next d) = b, q (C.boundaryMate d) = a',
      q (C.next (C.boundaryMate d)) = b', χ₀ d = u, χ₀ (C.boundaryMate d) = u' at h1 h2
    revert a b a' b' u u'
    decide
  · rw [Finset.sum_congr rfl fun e he => if_pos
      ((C.kind_eq_of_sameRegion (mem_regionDarts.1 he)).trans hd), Finset.sum_add_distrib,
      Finset.sum_equiv C.next (t := C.regionDarts d) (g := q)
        (fun e => by simp [SameRegion, -next_apply]) (fun e _ => rfl), CharTwo.add_self_eq_zero]

/-- The values of the cocycle and of the changes agree round a lake. -/
theorem add_eq_of_sameRegion {V : Type*} {ω : Fin C.size → V}
    {w : V → V → ZMod 2}
    (hW : ∀ d, C.kind d = .lake → ∀ a b c, C.SameRegion d a → C.SameRegion d b →
      C.SameRegion d c → w (ω a) (ω b) + w (ω b) (ω c) = w (ω a) (ω c))
    {q g : Fin C.size → ZMod 2}
    (hwg : ∀ d, C.kind d = .lake → (if C.kind d = .lake then q d + q (C.next d) else 0) =
      w (ω d) (ω (C.next d)) + (g d + g (C.next d)))
    {d : Fin C.size} (hd : C.kind d = .lake) {a : Fin C.size} (ha : C.SameRegion d a) :
    q a + g a + (q d + g d) = w (ω d) (ω a) := by
  have hdd := hW d hd
  obtain ⟨k, rfl⟩ := ha.exists_nat_pow_eq
  clear ha
  induction k with
  | zero =>
    have := hdd d d d (Perm.SameCycle.refl _ _) (Perm.SameCycle.refl _ _)
      (Perm.SameCycle.refl _ _)
    simp only [pow_zero, Perm.one_apply]
    rw [CharTwo.add_self_eq_zero]
    exact ((add_eq_left).1 this).symm
  | succ k ih =>
    have hr : C.SameRegion d ((C.next ^ k) d) := ⟨k, by simp⟩
    have hr' : C.SameRegion d ((C.next ^ (k + 1)) d) := ⟨(k + 1 : ℕ), by rw [zpow_natCast]⟩
    have hk : C.kind ((C.next ^ k) d) = .lake := (C.kind_eq_of_sameRegion hr).trans hd
    have h1 := hdd d _ _ (Perm.SameCycle.refl _ _) hr hr'
    have h2 := hwg _ hk
    simp only [if_pos hk] at h2
    rw [pow_succ', Perm.mul_apply] at h1 hr' ⊢
    beta_reduce at ih ⊢
    generalize q ((C.next ^ k) d) = a, g ((C.next ^ k) d) = b,
      q (C.next ((C.next ^ k) d)) = a', g (C.next ((C.next ^ k) d)) = b',
      w (ω ((C.next ^ k) d)) (ω (C.next ((C.next ^ k) d))) = u, w (ω d) (ω ((C.next ^ k) d)) = s,
      w (ω d) (ω (C.next ((C.next ^ k) d))) = s', q d = a₀, g d = b₀ at h1 h2 ih ⊢
    revert a b a' b' u s s' a₀ b₀
    decide

namespace Pattern

variable {P : C.Pattern} {V : Type*} {ω : Fin C.size → V}

/-- The value of a point, moved to the chosen end of its edge. -/
noncomputable def pointValue (ω : Fin C.size → V) (w : V → V → ZMod 2)
    (q g : Fin C.size → ZMod 2) (p : Point P.count) : ZMod 2 :=
  q p.1 + g p.1 + w (ω p.1) (endVertex ω p.1)

/-- Along an arc the values change as the pairs of ends do. -/
theorem pointValue_arc
    {w : V → V → ZMod 2}
    (hW : ∀ d, C.kind d = .lake → ∀ a b c, C.SameRegion d a → C.SameRegion d b →
      C.SameRegion d c → w (ω a) (ω b) + w (ω b) (ω c) = w (ω a) (ω c))
    {q g : Fin C.size → ZMod 2}
    (hwg : ∀ d, C.kind d = .lake → (if C.kind d = .lake then q d + q (C.next d) else 0) =
      w (ω d) (ω (C.next d)) + (g d + g (C.next d)))
    (p : Point P.count) (hp : C.kind p.1 = .lake) :
    pointValue ω w q g p + pointValue ω w q g (P.arc p) =
      w (endVertex ω p.1) (endVertex ω (P.arc p).1) := by
  obtain ⟨a, ha, hπa⟩ := exists_sameRegion_endVertex ω p.1
  obtain ⟨b, hb, hπb⟩ := exists_sameRegion_endVertex ω (P.arc p).1
  have hd := hW p.1 hp
  have hpp := Perm.SameCycle.refl C.next p.1
  have hpa := P.sameRegion_arc p
  have h1 := hd _ _ _ hpp hpa (hpa.trans hb)
  have h2 := hd _ _ _ hpp ha (hpa.trans hb)
  have h3 := add_eq_of_sameRegion hW hwg hp hpa
  simp only [pointValue, hπa, hπb]
  generalize q p.1 = q₁, g p.1 = g₁, q (P.arc p).1 = q₂, g (P.arc p).1 = g₂,
    w (ω p.1) (ω (P.arc p).1) = s,
    w (ω (P.arc p).1) (ω b) = s', w (ω p.1) (ω b) = m, w (ω p.1) (ω a) = r,
    w (ω a) (ω b) = r' at h1 h2 h3 ⊢
  revert q₁ g₁ q₂ g₂ s s' m r r'
  decide

/-- At mated points the values change as the cycle does. -/
theorem pointValue_matePoint (hsep : C.HasSeparateCaps)
    (hω : ∀ d e, C.vertexSetoid d e → ω e = ω d)
    {w : V → V → ZMod 2}
    (hW : ∀ d, C.kind d = .lake → ∀ a b c, C.SameRegion d a → C.SameRegion d b →
      C.SameRegion d c → w (ω a) (ω b) + w (ω b) (ω c) = w (ω a) (ω c))
    {q g : Fin C.size → ZMod 2}
    (hwg : ∀ d, C.kind d = .lake → (if C.kind d = .lake then q d + q (C.next d) else 0) =
      w (ω d) (ω (C.next d)) + (g d + g (C.next d)))
    {χ₀ : Fin C.size → ZMod 2}
    (hq : ∀ d, C.kind d = .lake → q d + q (C.turn d) = χ₀ d + χ₀ (C.boundaryMate d))
    (hg : ∀ d, C.kind d = .lake → g (C.turn d) = g d)
    (p : Point P.count) (hp : C.kind p.1 = .lake) :
    pointValue ω w q g p + pointValue ω w q g (P.matePoint p) =
      χ₀ p.1 + χ₀ (C.boundaryMate p.1) := by
  have hm := hsep _ hp
  have hωm : ω (C.boundaryMate p.1) = ω (C.next p.1) := by
    have := hω _ _
      (vertexSetoid_next_boundaryMate (d := C.boundaryMate p.1) (by rw [hm]; decide))
    rw [boundaryMate_boundaryMate] at this
    exact this.symm
  have h1 := hq _ hm
  have h2 := hg _ hm
  have h3 := hwg _ hp
  simp only [turn_apply, boundaryMate_boundaryMate] at h1 h2
  simp only [if_pos hp] at h3
  obtain ⟨a, ha, hπa⟩ := exists_sameRegion_endVertex ω p.1
  have hd := hW p.1 hp
  have hpp := Perm.SameCycle.refl C.next p.1
  have h4 := hd _ (C.next p.1) _ hpp ⟨1, by simp⟩ ha
  simp only [pointValue, fst_matePoint, endVertex_boundaryMate hω, hωm, hπa]
  generalize q p.1 = u, g p.1 = v, q (C.boundaryMate p.1) = u', g (C.boundaryMate p.1) = v',
    q (C.next p.1) = u'', g (C.next p.1) = v'', χ₀ p.1 = c, χ₀ (C.boundaryMate p.1) = c',
    w (ω p.1) (ω (C.next p.1)) = s, w (ω (C.next p.1)) (ω a) = s',
    w (ω p.1) (ω a) = r at h1 h2 h3 h4 ⊢
  subst h2
  revert u v u' v'' u'' c c' s s' r
  decide

/-- Values that change at mated points as an odd cycle does have an odd total. -/
theorem sum_lakePoints_eq_one (hsep : C.HasSeparateCaps) {χ₀ : Fin C.size → ZMod 2}
    (hodd : ∑ d with C.kind d = .lake, (P.count d : ZMod 2) * χ₀ d = 1)
    {e : Point P.count → ZMod 2} (hmate : ∀ p : Point P.count, C.kind p.1 = .lake →
      e p + e (P.matePoint p) = χ₀ p.1 + χ₀ (C.boundaryMate p.1)) :
    ∑ p : Point P.count with C.kind p.1 = .lake, e p = 1 := by
  classical
  set T : Finset (Point P.count) := {p | C.kind p.1 = .lake} with hT
  have hTm : ∀ p ∈ T, P.matePoint p ∈ T := fun p hp => by
    simp only [hT, Finset.mem_filter, Finset.mem_univ, true_and, fst_matePoint] at hp ⊢
    exact hsep _ hp
  have h0 : ∑ p ∈ T, (e p + χ₀ p.1) = 0 := by
    refine Finset.sum_involution (fun p _ => P.matePoint p) (fun p hp => ?_) (fun p hp _ h => ?_)
      hTm fun p _ => P.matePoint_matePoint p
    · have hk : C.kind p.1 = .lake := by simpa [hT] using hp
      have := hmate p hk
      simp only [fst_matePoint]
      generalize e p = u, e (P.matePoint p) = u', χ₀ p.1 = c,
        χ₀ (C.boundaryMate p.1) = c' at this ⊢
      revert u u' c c'
      decide
    · have hk : C.kind p.1 = .lake := by simpa [hT] using hp
      exact boundaryMate_ne (by rw [hk]; decide) (by rw [← fst_matePoint, h])
  rw [Finset.sum_add_distrib, CharTwo.add_eq_zero] at h0
  rw [h0, ← hodd, hT, Finset.sum_filter, Fintype.sum_sigma, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d _ => ?_
  by_cases hd : C.kind d = .lake <;> simp [hd]

/-- The boundary of a disc stays in the lakes. -/
theorem kind_of_sameCycle_turnPoint (hsep : C.HasSeparateCaps)
    {p₀ p : Point P.count} (hp₀ : C.kind p₀.1 = .lake) (hp : P.turnPoint.SameCycle p₀ p) :
    C.kind p.1 = .lake := by
  obtain ⟨n, rfl⟩ := hp.exists_nat_pow_eq
  clear hp
  induction n with
  | zero => exact hp₀
  | succ n ih =>
    rw [pow_succ', Perm.mul_apply]
    exact (P.kind_arc _).trans (by rw [fst_matePoint]; exact hsep _ ih)

/-- A turn of the boundary does not meet its mated one. -/
theorem not_sameCycle_turnPoint_matePoint (hsep : C.HasSeparateCaps)
    {p₀ p : Point P.count} (hp₀ : C.kind p₀.1 = .lake) (hp : P.turnPoint.SameCycle p₀ p) :
    ¬ P.turnPoint.SameCycle p₀ (P.matePoint p) := by
  intro hm
  set τ := P.turnPoint
  obtain ⟨k, hk⟩ := (hp.symm.trans hm).exists_nat_pow_eq
  let U := {p : Point P.count // C.kind p.1 ≠ .glued}
  have hgm : ∀ p : Point P.count, C.kind (P.matePoint p).1 ≠ .glued ↔ C.kind p.1 ≠ .glued :=
    fun p => by
      rw [fst_matePoint]
      exact ⟨fun h => by simpa [boundaryMate_boundaryMate] using kind_boundaryMate_ne h,
        kind_boundaryMate_ne⟩
  have hga : ∀ p : Point P.count, C.kind (P.arc p).1 ≠ .glued ↔ C.kind p.1 ≠ .glued :=
    fun p => by rw [P.kind_arc]
  refine apply_ne_iterate (r₀ := P.matePoint.subtypePerm hgm) (r₁ := P.arc.subtypePerm hga)
    (fun u : U => Subtype.ext (P.matePoint_matePoint _))
    (fun u e => boundaryMate_ne u.2 (by
      have := congrArg (fun v : U => v.1.1) e
      simpa using this))
    (fun u => Subtype.ext (P.arc_arc _)) (fun u e => P.arc_ne _ (congrArg Subtype.val e))
    k ⟨p, by rw [kind_of_sameCycle_turnPoint hsep hp₀ hp]; decide⟩ (Subtype.ext ?_)
  let r : Perm U := P.arc.subtypePerm hga * P.matePoint.subtypePerm hgm
  rw [(show Semiconj Subtype.val r τ from fun _ => rfl).iterate_right k, ← Perm.coe_pow]
  exact hk.symm

open scoped Classical in
/-- Values that add up to one over the lakes change oddly along one turn of the boundary. -/
theorem IsDisc.sum_turn_eq_one (hP : P.IsDisc) (hsep : C.HasSeparateCaps) {p₀ : Point P.count}
    (hp₀ : C.kind p₀.1 = .lake) {π : Fin C.size → V}
    (hπmate : ∀ d, π (C.boundaryMate d) = π d) {w : V → V → ZMod 2}
    {e : Point P.count → ZMod 2}
    (harc : ∀ p : Point P.count, C.kind p.1 = .lake →
      e p + e (P.arc p) = w (π p.1) (π (P.arc p).1))
    (htotal : ∑ p : Point P.count with C.kind p.1 = .lake, e p = 1) :
    ∑ p : Point P.count with P.turnPoint.SameCycle p₀ p, w (π p.1) (π (P.turnPoint p).1) = 1 := by
  classical
  set τ := P.turnPoint
  set T : Finset (Point P.count) := {p | C.kind p.1 = .lake} with hT
  set O : Finset (Point P.count) := {p | τ.SameCycle p₀ p} with hO
  have hlakeO : ∀ p, τ.SameCycle p₀ p → C.kind p.1 = .lake :=
    fun p hp => kind_of_sameCycle_turnPoint hsep hp₀ hp
  have hdisj : ∀ p, τ.SameCycle p₀ p → ¬ τ.SameCycle p₀ (P.matePoint p) :=
    fun p hp => not_sameCycle_turnPoint_matePoint hsep hp₀ hp
  have hsplit : T = O ∪ O.image P.matePoint := by
    ext p
    simp only [hT, hO, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image]
    refine ⟨fun hp => ?_, ?_⟩
    · rcases hP.sameCycle_turnPoint_or hp₀ hp with h | h
      · exact Or.inl h
      · refine Or.inr ⟨P.matePoint p, ?_, P.matePoint_matePoint p⟩
        have := P.sameCycle_turnPoint_matePoint h
        rwa [P.matePoint_matePoint] at this
    · rintro (h | ⟨x, hx, rfl⟩)
      · exact hlakeO p h
      · rw [fst_matePoint]
        exact hsep _ (hlakeO x hx)
  show ∑ p ∈ O, w (π p.1) (π (τ p).1) = 1
  rw [← htotal, hsplit, Finset.sum_union,
    Finset.sum_image fun x _ y _ h => P.matePoint.injective h,
    add_comm, ← Finset.sum_equiv τ (s := O) (t := O) (f := fun p => e (τ p)) (g := e)
      (fun p => by simp [hO, Perm.sameCycle_apply_right]) (fun p _ => rfl),
    ← Finset.sum_add_distrib]
  · refine Finset.sum_congr rfl fun p hp => ?_
    have hk := hlakeO p (by simpa [hO] using hp)
    rw [← hπmate, ← fst_matePoint]
    exact (harc _ (by rw [fst_matePoint]; exact hsep _ hk)).symm
  · rw [Finset.disjoint_left]
    intro p hp hp'
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hp'
    simp only [hO, Finset.mem_filter, Finset.mem_univ, true_and] at hx hp
    exact hdisj x hx hp

/-- The turn of the boundary of a disc is null in every group of values on the cells. -/
theorem IsDisc.prod_turn_eq_one (hP : P.IsDisc) (hsep : C.HasSeparateCaps)
    (hω : ∀ d e, C.vertexSetoid d e → ω e = ω d) {p₀ : Point P.count}
    (hp₀ : C.kind p₀.1 = .lake) {G : Type} [Group G] {ρ : V → V → G}
    (hρ : ∀ a b c, C.cellSetoid a b → C.cellSetoid a c →
      ρ (ω a) (ω b) * ρ (ω b) (ω c) = ρ (ω a) (ω c)) :
    ((List.range (minimalPeriod P.turnPoint p₀)).map fun i =>
      ρ (endVertex ω ((⇑P.turnPoint)^[i] p₀).1)
        (endVertex ω ((⇑P.turnPoint)^[i + 1] p₀).1)).prod = 1 := by
  set τ := P.turnPoint
  let π := endVertex ω
  have hπmem : ∀ d, π d = ω d ∨ π d = ω (C.next d) := endVertex_eq_or ω
  have hωnext : ∀ d, ω (C.next d) = ω (C.flip d) := fun d => by
    rw [next_apply, hω _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))]
  have hπmate : ∀ d, π (C.boundaryMate d) = π d := endVertex_boundaryMate hω
  have hiter : ∀ i, τ.SameCycle p₀ ((⇑τ)^[i] p₀) := fun i =>
    ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  have hlakeO : ∀ p, τ.SameCycle p₀ p → C.kind p.1 = .lake :=
    fun p hp => kind_of_sameCycle_turnPoint hsep hp₀ hp
  have hπedge : ∀ {d e}, circleSetoid C.flip C.glue d e → π e = π d := endVertex_congr hω
  let x : ℕ → V := fun i => π ((⇑τ)^[i] p₀).1
  let base : Fin C.size → Fin C.size := fun d => (Quotient.mk C.cellSetoid d).out
  have hbase : ∀ d, C.cellSetoid (base d) d := fun d => Quotient.mk_out (s := C.cellSetoid) d
  have hflip : ∀ d, C.cellSetoid d (C.flip d) := fun d => circleSetoid_right C.rot C.flip d
  have hcellπ : ∀ d, ∃ a, C.cellSetoid d a ∧ π d = ω a := fun d => by
    rcases hπmem d with h | h
    · exact ⟨d, Setoid.refl' _ _, h⟩
    · exact ⟨C.flip d, hflip d, h.trans (hωnext d)⟩
  have hnextcell : ∀ d, C.cellSetoid d (C.next d) := fun d =>
    Setoid.trans' _ (hflip d) (circleSetoid_left C.rot C.flip (C.flip d))
  have hregcell : ∀ {d a}, C.SameRegion d a → C.cellSetoid d a := by
    intro d a h
    obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
    clear h
    induction n with
    | zero => exact Setoid.refl' _ _
    | succ n ih =>
      rw [pow_succ', Perm.mul_apply]
      exact Setoid.trans' _ ih (hnextcell _)
  let ψ : Point P.count → G := fun p => ρ (ω (base p.1)) (π p.1)
  have hψ : ∀ p, ψ (P.flipPoint p) = ψ p := fun p => by
    simp only [ψ, fst_flipPoint]
    rw [hπedge (circleSetoid_left C.flip C.glue p.1), show base (C.flip p.1) = base p.1 from
      congrArg Quotient.out (Quotient.sound (Setoid.symm' _ (hflip p.1)))]
  have hquot : ∀ p, (ψ p)⁻¹ * ψ (P.arc p) = ρ (π p.1) (π (P.arc p).1) := by
    intro p
    obtain ⟨a, ha, hπa⟩ := hcellπ p.1
    obtain ⟨b, hb, hπb⟩ := hcellπ (P.arc p).1
    have hc : C.cellSetoid p.1 (P.arc p).1 := hregcell (P.sameRegion_arc p)
    simp only [ψ, hπa, hπb, show base (P.arc p).1 = base p.1 from
      congrArg Quotient.out (Quotient.sound (Setoid.symm' _ hc))]
    rw [inv_mul_eq_iff_eq_mul, hρ (base p.1) a b (Setoid.trans' _ (hbase _) ha)
      (Setoid.trans' _ (hbase _) (Setoid.trans' _ hc hb))]
  have hπglue : ∀ p : Point P.count, π (P.gluePoint p).1 = π p.1 := fun p => by
    rw [fst_gluePoint]; exact hπedge (circleSetoid_right C.flip C.glue p.1)
  obtain ⟨φ, hφ₁, hφ₂, hφ₀⟩ := P.isBorderedSurface.exists_potential hP.1.flags
    hP.2.1 ⟨p₀, P.gluePoint_eq_self (by rw [hp₀]; decide)⟩ hψ fun p => by
      rw [hquot, hquot, P.arc_gluePoint, hπglue, hπglue]
  have hstep : ∀ p, C.kind p.1 = .lake → ρ (π p.1) (π (τ p).1) = (φ p)⁻¹ * φ (τ p) := by
    intro p hp
    have hm : φ (P.matePoint p) = φ p := by
      refine ((circleSetoid_le (r := Setoid.ker φ) (fun x => (hφ₁ x).symm)
        (fun x => (hφ₂ x).symm)) ((P.circleSetoid_iff_matePoint (by rw [hp]; decide)
          (by rw [fst_matePoint]; exact kind_boundaryMate_ne (by rw [hp]; decide))).2
          (Or.inr rfl))).symm
    rw [← hm, ← hπmate, ← fst_matePoint]
    exact ((hquot _).symm.trans (hφ₀ _).symm)
  have hprod : ∀ j, ((List.range j).map fun i => ρ (x i) (x (i + 1))).prod =
      (φ p₀)⁻¹ * φ ((⇑τ)^[j] p₀) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [List.range_succ, List.map_append, List.prod_append, ih, List.map_singleton,
        List.prod_singleton]
      show _ * ρ (π ((⇑τ)^[j] p₀).1) (π ((⇑τ)^[j + 1] p₀).1) = _
      rw [iterate_succ_apply', hstep _ (hlakeO _ (hiter j)), mul_assoc, mul_inv_cancel_left]
  show ((List.range _).map fun i => ρ (x i) (x (i + 1))).prod = 1
  rw [hprod, iterate_minimalPeriod, inv_mul_cancel]

/-- **No colouring makes an odd loop.** Corners sent to vertices so that cocycles of the lakes
come from values on pairs of vertices: either the boundary of a disc colours the lakes, or such
values are odd along a loop of vertices of the lakes that is null in every group of values on the
cells. -/
theorem IsDisc.exists_isColouring_or_oddLoop (hP : P.IsDisc) (hsep : C.HasSeparateCaps)
    {V : Type*} {ω : Fin C.size → V} (hω : ∀ d e, C.vertexSetoid d e → ω e = ω d)
    (Wf : (V → V → ZMod 2) → Prop)
    (hW : ∀ w, Wf w → ∀ d, C.kind d = .lake → ∀ a b c, C.SameRegion d a → C.SameRegion d b →
      C.SameRegion d c → w (ω a) (ω b) + w (ω b) (ω c) = w (ω a) (ω c))
    (hz : ∀ z, C.IsLakeCocycle z → ∃ (w : V → V → ZMod 2) (g : Fin C.size → ZMod 2), Wf w ∧
      (∀ d, C.kind d = .lake → g (C.turn d) = g d) ∧
      ∀ d, C.kind d = .lake → z d = w (ω d) (ω (C.next d)) + (g d + g (C.next d))) :
    (∃ col, P.IsColouring col) ∨
    ∃ w, Wf w ∧ ∃ (x : ℕ → V) (k : ℕ), x k = x 0 ∧
      (∀ i < k, ∃ d a b, C.kind d = .lake ∧ C.SameRegion d a ∧ C.SameRegion d b ∧
        x i = ω a ∧ x (i + 1) = ω b) ∧
      ∑ i ∈ Finset.range k, w (x i) (x (i + 1)) = 1 ∧
      ∀ (G : Type) [Group G] (ρ : V → V → G),
        (∀ a b c, C.cellSetoid a b → C.cellSetoid a c →
          ρ (ω a) (ω b) * ρ (ω b) (ω c) = ρ (ω a) (ω c)) →
        ((List.range k).map fun i => ρ (x i) (x (i + 1))).prod = 1 := by
  classical
  rcases exists_potential_or_oddCycle hsep (fun d => (P.count d : ZMod 2)) with
    ⟨c, hc, hcn⟩ | ⟨q, χ₀, hq, hodd⟩
  · exact Or.inl (P.exists_isColouring_of_potential hsep (fun d _ => hc d) hcn)
  right
  obtain ⟨w, g, hw, hg, hwg⟩ := hz _ (isLakeCocycle_of_oddCycle hsep hq)
  refine ⟨w, hw, ?_⟩
  obtain ⟨-, -, p₀, hp₀⟩ := id hP
  have hsum := hP.sum_turn_eq_one hsep hp₀ (endVertex_boundaryMate hω)
    (e := pointValue ω w q g) (fun p hp => pointValue_arc (hW w hw) hwg p hp)
    (sum_lakePoints_eq_one hsep hodd
      fun p hp => pointValue_matePoint hsep hω (hW w hw) hwg hq hg p hp)
  let π := endVertex ω
  set τ := P.turnPoint
  have hlakeO : ∀ p, τ.SameCycle p₀ p → C.kind p.1 = .lake :=
    fun p hp => kind_of_sameCycle_turnPoint hsep hp₀ hp
  have hπreg : ∀ d, ∃ a, C.SameRegion d a ∧ π d = ω a := exists_sameRegion_endVertex ω
  have hπmate : ∀ d, π (C.boundaryMate d) = π d := endVertex_boundaryMate hω
  have hperp : p₀ ∈ periodicPts τ := τ.injective.mem_periodicPts p₀
  set k := minimalPeriod τ p₀ with hk
  have hk0 : 0 < k := minimalPeriod_pos_of_mem_periodicPts hperp
  let x : ℕ → V := fun i => π ((⇑τ)^[i] p₀).1
  have hiter : ∀ i, τ.SameCycle p₀ ((⇑τ)^[i] p₀) := fun i =>
    ⟨i, by rw [zpow_natCast, Perm.coe_pow]⟩
  refine ⟨x, k, ?_, fun i _ => ?_, ?_, ?_⟩
  · show π ((⇑τ)^[k] p₀).1 = _
    rw [hk, iterate_minimalPeriod]
    rfl
  · set p := (⇑τ)^[i] p₀ with hp
    have hk : C.kind (P.matePoint p).1 = .lake := by
      rw [fst_matePoint]; exact hsep _ (hlakeO p (hiter i))
    obtain ⟨a, ha, hπa⟩ := hπreg (P.matePoint p).1
    obtain ⟨b, hb, hπb⟩ := hπreg (τ p).1
    refine ⟨(P.matePoint p).1, a, b, hk, ha, (P.sameRegion_arc _).trans hb, ?_, ?_⟩
    · rw [← hπa, fst_matePoint, hπmate]
    · show π ((⇑τ)^[i + 1] p₀).1 = _
      rw [iterate_succ_apply', ← hp, hπb]
  · rw [← hsum]
    refine Finset.sum_nbij (fun i => (⇑τ)^[i] p₀) (fun i _ => ?_) (fun a ha b hb h => ?_)
      (fun p hp => ?_) fun i _ => ?_
    · simpa using hiter i
    · exact iterate_injOn_Iio_minimalPeriod (Finset.mem_range.1 (Finset.mem_coe.1 ha))
        (Finset.mem_range.1 (Finset.mem_coe.1 hb)) h
    · have hp : τ.SameCycle p₀ p := by simpa using hp
      obtain ⟨n, rfl⟩ := hp.exists_nat_pow_eq
      exact ⟨n % k, Finset.mem_coe.2 (Finset.mem_range.2 (Nat.mod_lt _ hk0)), by
        simp only [hk, iterate_mod_minimalPeriod_eq, Perm.coe_pow]⟩
    · simp only [x, π, τ, iterate_succ_apply']
  · intro G _ ρ hρ
    exact hP.prod_turn_eq_one hsep hω hp₀ hρ

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
