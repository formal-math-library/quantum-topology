/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.GeneratorEquations
import Canon.Lemmas.OblomkovRozansky.GeneratorStagesCrossing
import Mathlib.Algebra.DualNumber

/-!
# Stabilisations for images of crossings

The equations of an image of crossings are those of the unit, with those of an interval closed
list of roots of `u` replaced by others which, in its order, are unchanged by unipotent upper
triangular changes of the frames where the ones before vanish, over any ring. Applied to the dual
numbers over the quotient by the earlier equations, along the derivatives by root subgroups, this
makes the derivatives triangular. So the equations have a Koszul stabilisation once they present
their zeros and make the conjugate of `X̃` by `u` upper triangular.

Route: the derivatives are placed in the ideals by dual numbers rather than by explicit
coefficients, and the potential by the conjugate being triangular in the quotient.

## Main definitions

* `OblomkovRozansky.IsImageFamily`.

## Main results

* `OblomkovRozansky.IsImageFamily.exists_level_lie`.
* `OblomkovRozansky.IsImageFamily.exists_isKoszulStabilisation`.
-/

noncomputable section

open Matrix MatrixFactorization

namespace MatrixFactorization.IsInvariantPresentation

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}
  {Z : SubMulAction (EquivGroup G n ℓ) S.Point} {ι : Type} [LinearOrder ι]
  {row : ι → S.leftInvariants} {l : List ι} {r : S.ring →ₐ[ℂ] S.leftInvariants}

/-- The equations of a presentation are weakly regular among the invariant functions. -/
theorem isWeaklyRegular_leftInvariants (hP : IsInvariantPresentation S Z row l r) :
    RingTheory.Sequence.IsWeaklyRegular S.leftInvariants (l.map row) := by
  refine ⟨fun i hi => ?_⟩
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro a ha
  rw [smul_eq_mul, smul_eq_mul, Ideal.mul_top] at ha
  rw [smul_eq_mul, Ideal.mul_top]
  let inc : S.leftInvariants →+* S.ring :=
    { toFun := fun a => ⟨a, a.2.1⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hreg := hP.regular.regular_mod_prev i (by simpa using hi)
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hreg
  have h := Ideal.mem_map_of_mem inc ha
  rw [map_mul, Ideal.map_ofList, List.getElem_map, ← List.map_take, List.map_map] at h
  have hz := hreg (inc a) (by
    rw [smul_eq_mul, smul_eq_mul, Ideal.mul_top, List.getElem_map, ← List.map_take]
    exact h)
  rw [smul_eq_mul, Ideal.mul_top, ← List.map_take] at hz
  have h' := Ideal.mem_map_of_mem r.toRingHom hz
  rw [Ideal.map_ofList, List.map_map, show r.toRingHom (inc a) = a from hP.retract a _,
    show r.toRingHom ∘ (fun b => (⟨(row b : S.Point → ℂ), (row b).2.1⟩ : S.ring)) = row from
      funext fun b => hP.retract (row b) _] at h'
  rwa [← List.map_take]

end MatrixFactorization.IsInvariantPresentation

namespace OblomkovRozansky

variable {n : ℕ}

/-- The derivative of an invariant function is invariant. -/
theorem lie_mem_leftInvariants (r : Root n 2) {f : (configurationSpace n 2).Point → ℂ}
    (hf : f ∈ (configurationSpace n 2).leftInvariants) :
    (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) r f ∈
      (configurationSpace n 2).leftInvariants := by
  obtain ⟨hreg, hinv⟩ := BorelSpace.mem_leftInvariants.1 hf
  refine BorelSpace.mem_leftInvariants.2 ⟨regularMaps_complex.1
    (BorelSpace.lie_mem_regularMaps isRationalRep_trivial r (regularMaps_complex.2 hreg)),
    fun g z => ?_⟩
  let s : StrongGroup (GL (Fin n) ℂ) n 2 := (g, 1, 1)
  have hs : strongIncl (GL (Fin n) ℂ) n 2 s = (g, 1, 1) := by
    refine Prod.ext rfl (Prod.ext (_root_.funext fun k => ?_) rfl)
    exact map_one borelDiag
  have hfix : (configurationSpace n 2).mapRep
      (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ) (strongIncl _ n 2 s) f = f := by
    funext y
    have h := hinv g⁻¹ y
    rw [BorelSpace.mapRep_apply, hs]
    simp only [MonoidHom.one_apply, Module.End.one_apply]
    simpa using h
  have h := congrFun (BorelSpace.mapRep_lie (S := configurationSpace n 2) (s := s)
    isRationalRep_trivial r (regularMaps_complex.2 hreg))
    (strongIncl (GL (Fin n) ℂ) n 2 s • z)
  rw [BorelSpace.mapRep_apply, inv_smul_smul, hfix, hs] at h
  simpa [s] using h.symm

/-- The entries of `X̃` as invariant functions. -/
def invariantX (n : ℕ) : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => ⟨_, framedX_mem k l⟩

/-- The entries of `u` as invariant functions. -/
def invariantU (n : ℕ) : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => ⟨_, transition_mem k l⟩

/-- The entries of `u⁻¹` as invariant functions. -/
def invariantUInv (n : ℕ) : Matrix (Fin n) (Fin n) (configurationSpace n 2).leftInvariants :=
  .of fun k l => ⟨_, transitionInv_mem k l⟩

theorem invariantUInv_mul_invariantU (n : ℕ) : invariantUInv n * invariantU n = 1 := by
  refine Matrix.ext fun k l => Subtype.ext (_root_.funext fun z => ?_)
  let ev : (configurationSpace n 2).leftInvariants →+* ℂ :=
    (Pi.evalRingHom (fun _ => ℂ) z).comp (configurationSpace n 2).leftInvariants.val.toRingHom
  show ev ((invariantUInv n * invariantU n) k l) = ev ((1 : Matrix _ _ _) k l)
  have h1 : (invariantUInv n).map ev = transitionInv z := rfl
  have h2 : (invariantU n).map ev = transition z := rfl
  rw [← Matrix.map_apply (f := ev), ← Matrix.map_apply (f := ev) (M := 1), Matrix.map_mul, h1, h2,
    transitionInv_mul_transition, Matrix.map_one _ (map_zero _) (map_one _)]

/-- Mutually inverse unipotent upper triangular matrices. -/
structure IsUnipotentPair {A : Type*} [CommRing A] (B B' : Matrix (Fin n) (Fin n) A) : Prop where
  upper : B.IsUpperTriangular
  upper' : B'.IsUpperTriangular
  mul : B * B' = 1
  mul' : B' * B = 1
  diag : ∀ i, B i i = 1
  diag' : ∀ i, B' i i = 1

theorem isUnipotentPair_one {A : Type*} [CommRing A] :
    IsUnipotentPair (1 : Matrix (Fin n) (Fin n) A) 1 :=
  ⟨blockTriangular_one, blockTriangular_one, Matrix.one_mul _, Matrix.one_mul _,
    fun i => one_apply_eq i, fun i => one_apply_eq i⟩

/-- A transvection with its inverse. -/
theorem isUnipotentPair_transvection {A : Type*} [CommRing A] {i j : Fin n} (hij : i < j)
    (t : A) :
    IsUnipotentPair (1 + Matrix.single i j t) (1 + Matrix.single i j (-t)) := by
  have hu : ∀ c : A, (1 + Matrix.single i j c).IsUpperTriangular := fun c => by
    intro p q h
    rw [Matrix.add_apply, one_apply_ne (show p ≠ q from fun e => h.ne' e),
      Matrix.single_apply_of_ne _ _ _ _ _ (fun e => absurd h (by simp [← e.1, ← e.2, hij.le])),
      add_zero]
  have hd : ∀ (c : A) p, (1 + Matrix.single i j c) p p = 1 := fun c p => by
    rw [Matrix.add_apply, one_apply_eq,
      Matrix.single_apply_of_ne _ _ _ _ _ (fun e => hij.ne (e.1.trans e.2.symm)), add_zero]
  have hm : ∀ c : A, (1 + Matrix.single i j c) * (1 + Matrix.single i j (-c)) = 1 := fun c => by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.single_mul_single_of_ne _ _ _ _ hij.ne' _, add_zero, add_assoc, ← Matrix.single_add]
    simp
  exact ⟨hu _, hu _, hm t, by simpa using hm (-t), hd _, hd _⟩

/-- A trace lies in an ideal modulo which the conjugate of `X` is upper triangular. -/
theorem trace_mem_of_conj {R : Type*} [CommRing R] {I : Ideal R}
    {X a a' Y : Matrix (Fin n) (Fin n) R} (hY : ∀ k l, l ≤ k → Y k l = 0)
    (h : (a'.map (Ideal.Quotient.mk I) * X.map (Ideal.Quotient.mk I) *
      a.map (Ideal.Quotient.mk I)).IsUpperTriangular) : (X * a * Y * a').trace ∈ I :=
  trace_mem_of_map_eq_zero
    (trace_eq_zero_of_upper (fun k l hkl => by simp [hY k l hkl]) fun _ _ hkl => h hkl)

/-- The combinations of equations of level above a bound grow with the set of these equations. -/
theorem upperSpan_mono {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
    {level level' : Root n 2 → ℕ} {m m' : ℕ} (h : ∀ c, m' < level' c → m < level c) :
    upperSpan row level' m' ≤ upperSpan row level m := by
  rintro f ⟨C, hC, hC0, rfl⟩
  exact ⟨C, hC, fun c hc => hC0 c fun hc' => hc (h c hc'), rfl⟩

/-- The roots outside a list. -/
def otherRoots (P : List (Root n 2)) : List (Root n 2) :=
  (Finset.univ.filter (· ∉ P)).toList

theorem mem_otherRoots {P : List (Root n 2)} {a : Root n 2} : a ∈ otherRoots P ↔ a ∉ P := by
  simp [otherRoots]

/-- Equations of an image of crossings: those of the unit outside the list `P` of roots of `u`
and, in the order of `P`, equations that unipotent changes of the two frames do not change where
the ones before vanish. -/
structure IsImageFamily (P : List (Root n 2))
    (row : Root n 2 → (configurationSpace n 2).Point → ℂ) : Prop where
  nodup : P.Nodup
  copy : ∀ a ∈ P, a.copy = 1
  interval : ∀ a ∈ P, ∀ l k (h : l < k), a.row ≤ l → k ≤ a.col → (⟨1, l, k, h⟩ : Root n 2) ∈ P
  row_of_notMem : ∀ a ∉ P, row a = unitRow a
  mem : ∀ a, row a ∈ (configurationSpace n 2).leftInvariants
  semiInvariant : ∀ (m : ℕ) (h : m < P.length) (A : Type) [CommRing A]
    (ψ φ : (configurationSpace n 2).leftInvariants →+* A) (B B' C C' : Matrix (Fin n) (Fin n) A),
    IsUnipotentPair B B' → IsUnipotentPair C C' →
    (invariantX n).map φ = B * (invariantX n).map ψ * B' →
    (invariantU n).map φ = B * (invariantU n).map ψ * C →
    (invariantUInv n).map φ = C' * (invariantUInv n).map ψ * B' →
    (∀ a ∈ otherRoots P ++ P.take m, ψ ⟨row a, mem a⟩ = 0) →
    φ ⟨row P[m], mem _⟩ = ψ ⟨row P[m], mem _⟩

/-- The first order change of an invariant function along a root, mapped to a ring. -/
def rootDerivHom (r : Root n 2) {Q : Type*} [CommRing Q]
    (f : (configurationSpace n 2).leftInvariants →+* Q) :
    (configurationSpace n 2).leftInvariants →+* DualNumber Q where
  toFun a := TrivSqZeroExt.inl (f a) + TrivSqZeroExt.inr (f ⟨_, lie_mem_leftInvariants r a.2⟩)
  map_zero' := by
    have h : (⟨_, lie_mem_leftInvariants r (0 : (configurationSpace n 2).leftInvariants).2⟩ :
        (configurationSpace n 2).leftInvariants) = 0 := Subtype.ext (BorelSpace.lie_zero r)
    rw [h, map_zero, TrivSqZeroExt.inl_zero, TrivSqZeroExt.inr_zero, add_zero]
  map_one' := by
    have h : (⟨_, lie_mem_leftInvariants r (1 : (configurationSpace n 2).leftInvariants).2⟩ :
        (configurationSpace n 2).leftInvariants) = 0 := Subtype.ext (by
      have hone := regularMaps_complex.2 (one_mem (configurationSpace n 2).ring)
      have h2 := lie_mul (r := r) hone hone
      rw [mul_one, mul_one, one_mul] at h2
      simpa using h2)
    rw [h, map_zero, map_one, TrivSqZeroExt.inl_one, TrivSqZeroExt.inr_zero, add_zero]
  map_add' a b := by
    have h : (⟨_, lie_mem_leftInvariants r (a + b).2⟩ :
        (configurationSpace n 2).leftInvariants) =
        ⟨_, lie_mem_leftInvariants r a.2⟩ + ⟨_, lie_mem_leftInvariants r b.2⟩ :=
      Subtype.ext (BorelSpace.lie_add isRationalRep_trivial r (regularMaps_complex.2 a.2.1)
        (regularMaps_complex.2 b.2.1))
    rw [h, map_add, map_add, TrivSqZeroExt.inl_add, TrivSqZeroExt.inr_add]
    abel
  map_mul' a b := by
    have h : (⟨_, lie_mem_leftInvariants r (a * b).2⟩ :
        (configurationSpace n 2).leftInvariants) =
        ⟨_, lie_mem_leftInvariants r a.2⟩ * b + a * ⟨_, lie_mem_leftInvariants r b.2⟩ :=
      Subtype.ext (lie_mul (regularMaps_complex.2 a.2.1) (regularMaps_complex.2 b.2.1))
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · have h' := congrArg f h
      simp only [map_add, map_mul] at h'
      simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr,
        add_zero, zero_add, smul_eq_mul, op_smul_eq_mul]
      rw [h']
      ring

theorem snd_rootDerivHom (r : Root n 2) {Q : Type*} [CommRing Q]
    (f : (configurationSpace n 2).leftInvariants →+* Q)
    (a : (configurationSpace n 2).leftInvariants) :
    (rootDerivHom r f a).snd = f ⟨_, lie_mem_leftInvariants r a.2⟩ := by
  simp [rootDerivHom]

namespace IsImageFamily

variable {P : List (Root n 2)} {row : Root n 2 → (configurationSpace n 2).Point → ℂ}
  (hI : IsImageFamily P row)
include hI

/-- Along a root the derivative of an equation of `P` dies with the equations before it. -/
theorem map_lie_eq_zero (r : Root n 2) {m : ℕ} (hm : m < P.length) {Q : Type} [CommRing Q]
    (f : (configurationSpace n 2).leftInvariants →+* Q)
    (hf : ∀ a ∈ otherRoots P ++ P.take m, f ⟨row a, hI.mem a⟩ = 0) :
    f ⟨_, lie_mem_leftInvariants r (hI.mem P[m])⟩ = 0 := by
  let ψ : (configurationSpace n 2).leftInvariants →+* DualNumber Q :=
    (TrivSqZeroExt.inlHom Q Q).comp f
  let φ : (configurationSpace n 2).leftInvariants →+* DualNumber Q := rootDerivHom r f
  set t : DualNumber Q := TrivSqZeroExt.inr 1 with ht
  have hE : IsUnipotentPair (1 + Matrix.single r.row r.col (-t))
      (1 + Matrix.single r.row r.col t) := by
    simpa using isUnipotentPair_transvection r.row_lt_col (-t)
  let B : Matrix (Fin n) (Fin n) (DualNumber Q) :=
    if r.copy = 0 then 1 + Matrix.single r.row r.col (-t) else 1
  let B' : Matrix (Fin n) (Fin n) (DualNumber Q) :=
    if r.copy = 0 then 1 + Matrix.single r.row r.col t else 1
  let C : Matrix (Fin n) (Fin n) (DualNumber Q) :=
    if r.copy = 0 then 1 else 1 + Matrix.single r.row r.col t
  let C' : Matrix (Fin n) (Fin n) (DualNumber Q) :=
    if r.copy = 0 then 1 else 1 + Matrix.single r.row r.col (-t)
  have hB : IsUnipotentPair B B' := by
    by_cases h : r.copy = 0
    · simp only [B, B', if_pos h]; exact hE
    · simp only [B, B', if_neg h]; exact isUnipotentPair_one
  have hC : IsUnipotentPair C C' := by
    by_cases h : r.copy = 0
    · simp only [C, C', if_pos h]; exact isUnipotentPair_one
    · simp only [C, C', if_neg h]
      exact ⟨hE.upper', hE.upper, hE.mul', hE.mul, hE.diag', hE.diag⟩
  have hX : (invariantX n).map φ = B * (invariantX n).map ψ * B' := by
    refine Matrix.ext fun k l => ?_
    have hd : (⟨_, lie_mem_leftInvariants r (invariantX n k l).2⟩ :
        (configurationSpace n 2).leftInvariants) = if r.copy = 0 then
          (if l = r.col then invariantX n k r.row else 0) -
            (if k = r.row then invariantX n r.col l else 0) else 0 := Subtype.ext (by
      refine (lie_framedX r k l).trans (_root_.funext fun z => ?_)
      unfold framedDeriv
      split_ifs <;>
        simp [invariantX, mul_rootMatrix_apply, rootMatrix_mul_apply, *])
    by_cases h : r.copy = 0
    · rw [if_pos h] at hd
      have h3 : Matrix.single r.row r.col (-t) * (invariantX n).map ψ *
          Matrix.single r.row r.col t = 0 := by
        rw [Matrix.single_mul_mul_single, mul_comm (-t), mul_assoc, ht, neg_mul,
          TrivSqZeroExt.inr_mul_inr, neg_zero, mul_zero, Matrix.single_zero]
      simp only [B, B', if_pos h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_add, Matrix.mul_one,
        h3, add_zero]
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.add_apply, Matrix.map_apply]
      rcases eq_or_ne k r.row with rfl | hk <;> rcases eq_or_ne l r.col with rfl | hl <;>
      · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [φ, ψ, rootDerivHom, t, *] <;> ring
    · rw [if_neg h] at hd
      simp [B, B', if_neg h, φ, ψ, rootDerivHom, hd]
  have hU : (invariantU n).map φ = B * (invariantU n).map ψ * C := by
    refine Matrix.ext fun k l => ?_
    have hd : (⟨_, lie_mem_leftInvariants r (invariantU n k l).2⟩ :
        (configurationSpace n 2).leftInvariants) = if r.copy = 0 then
          -(if k = r.row then invariantU n r.col l else 0) else
            (if l = r.col then invariantU n k r.row else 0) := Subtype.ext (by
      refine (lie_transition r k l).trans (_root_.funext fun z => ?_)
      unfold transitionDeriv
      split_ifs <;>
        simp [invariantU, mul_rootMatrix_apply, rootMatrix_mul_apply, *])
    by_cases h : r.copy = 0
    · rw [if_pos h] at hd
      simp only [B, C, if_pos h, Matrix.add_mul, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.map_apply]
      rcases eq_or_ne k r.row with rfl | hk <;>
      · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [φ, ψ, rootDerivHom, t, *]
    · rw [if_neg h] at hd
      simp only [B, C, if_neg h, Matrix.mul_add, Matrix.one_mul, Matrix.mul_one]
      rw [Matrix.map_apply, Matrix.add_apply, Matrix.map_apply]
      rcases eq_or_ne l r.col with rfl | hl <;>
      · refine TrivSqZeroExt.ext ?_ ?_ <;> simp [φ, ψ, rootDerivHom, t, *]
  have hU' : (invariantUInv n).map φ = C' * (invariantUInv n).map ψ * B' := by
    have h1 : (invariantUInv n).map φ * (invariantU n).map φ = 1 := by
      rw [← Matrix.map_mul, invariantUInv_mul_invariantU, Matrix.map_one _ (map_zero _) (map_one _)]
    have h2 : (invariantU n).map ψ * (invariantUInv n).map ψ = 1 := by
      rw [← Matrix.map_mul, mul_eq_one_comm.1 (invariantUInv_mul_invariantU n),
        Matrix.map_one _ (map_zero _) (map_one _)]
    refine left_inv_eq_right_inv h1 ?_
    rw [hU, Matrix.mul_assoc, ← Matrix.mul_assoc C, ← Matrix.mul_assoc C, hC.mul, Matrix.one_mul,
      Matrix.mul_assoc B, ← Matrix.mul_assoc _ _ B', h2, Matrix.one_mul, hB.mul]
  have key := congrArg TrivSqZeroExt.snd (hI.semiInvariant m hm (DualNumber Q) ψ φ B B' C C'
    hB hC hX hU hU' fun a ha => by simp [ψ, hf a ha])
  simpa [φ, ψ, snd_rootDerivHom] using key

/-- The derivatives of the equations are triangular, those of `P` coming last in its order. -/
theorem exists_level_lie :
    ∃ level : Root n 2 → ℕ, ∀ r b,
      (configurationSpace n 2).lie (1 : Representation ℂ (EquivGroup (GL (Fin n) ℂ) n 2) ℂ)
        r (row b) ∈ upperSpan row level (level b) := by
  let level : Root n 2 → ℕ := fun a =>
    if a ∈ P then P.length - 1 - P.idxOf a else P.length + rootLevel a
  refine ⟨level, fun r b => ?_⟩
  have hr : (r.row : ℕ) < r.col := r.row_lt_col
  by_cases hb : b ∈ P
  · set m := P.idxOf b with hm
    have hm' : m < P.length := List.idxOf_lt_length_iff.2 hb
    have hlev : ∀ c ∈ otherRoots P ++ P.take m, level b < level c := fun c hc => by
      rw [show level b = P.length - 1 - m from if_pos hb]
      rcases List.mem_append.1 hc with hc | hc
      · rw [show level c = P.length + rootLevel c from if_neg (mem_otherRoots.1 hc)]
        omega
      · obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hc
        rw [List.length_take] at hq
        rw [List.getElem_take,
          show level P[q] = P.length - 1 - q by
            simp [level, hI.nodup.idxOf_getElem]]
        omega
    let I := Ideal.ofList ((otherRoots P ++ P.take m).map fun a =>
      (⟨row a, hI.mem a⟩ : (configurationSpace n 2).leftInvariants))
    have h0 := hI.map_lie_eq_zero (Q := (configurationSpace n 2).leftInvariants ⧸ I) r hm'
      (Ideal.Quotient.mk I) fun a ha => by
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.subset_span (List.mem_map.2 ⟨a, ha, rfl⟩)
    simp only [m, List.getElem_idxOf hm'] at h0
    have hz := Ideal.Quotient.eq_zero_iff_mem.1 h0
    suffices key : ∀ a ∈ I, (a : (configurationSpace n 2).Point → ℂ) ∈
        upperSpan row level (level b) from key _ hz
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hx
      exact row_mem_upperSpan (hlev d hd)
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul e x _ hx => exact mul_mem_upperSpan e.2 hx
  · have hbl : (b.row : ℕ) < b.col := b.row_lt_col
    rw [show level b = P.length + rootLevel b from if_neg hb]
    refine upperSpan_mono (level' := fun a => level a - P.length) (m' := rootLevel b)
      (fun c hc => by omega) ?_
    have hX : ∀ k l : Fin n, l < k → rootLevel b < (k : ℕ) - l →
        (fun z => framedX z k l) ∈ upperSpan row (fun a => level a - P.length) (rootLevel b) := by
      intro k l h hlev
      have hne : (⟨0, l, k, h⟩ : Root n 2) ∉ P := fun e => absurd (hI.copy _ e) (by simp)
      rw [show (fun z => framedX z k l) = row ⟨0, l, k, h⟩ by
        rw [hI.row_of_notMem _ hne]; funext z; simp [unitRow]]
      refine row_mem_upperSpan ?_
      simp only [level, if_neg hne, Nat.add_sub_cancel_left]
      exact hlev
    rw [hI.row_of_notMem b hb]
    rcases Fin.exists_fin_two.1 ⟨b.copy, rfl⟩ with hc | hc
    · rw [show unitRow b = fun z => framedX z b.col b.row from funext fun z => if_pos hc,
        lie_framedX]
      refine framedDeriv_mem hX b.row_lt_col.le le_rfl r ?_
      rintro ⟨e, e'⟩
      rw [e, e'] at hbl
      omega
    · have hu : ∀ k l (h : l < k), b.col ≤ k → l ≤ b.row → rootLevel b < (k : ℕ) - l →
          (fun z => transition z k l) ∈
            upperSpan row (fun a => level a - P.length) (rootLevel b) := fun k l h hk hl hlev => by
        have hne : (⟨1, l, k, h⟩ : Root n 2) ∉ P := fun e => hb (by
          convert hI.interval _ e b.row b.col b.row_lt_col hl hk using 1
          exact Root.ext hc rfl rfl)
        rw [show (fun z => transition z k l) = row ⟨1, l, k, h⟩ by
          rw [hI.row_of_notMem _ hne]; funext z; simp [unitRow]]
        refine row_mem_upperSpan ?_
        simp only [level, if_neg hne, Nat.add_sub_cancel_left]
        exact hlev
      rw [show unitRow b = fun z => transition z b.col b.row from
        funext fun z => if_neg (by simp [hc]), lie_transition]
      refine transitionDeriv_mem r (fun _ e => ?_) fun _ e => ?_
      · exact hu _ _ (b.row_lt_col.trans (e ▸ r.row_lt_col)) (e ▸ r.row_lt_col.le) le_rfl
          (by rw [rootLevel, e]; rw [e] at hbl; omega)
      · exact hu _ _ ((e ▸ r.row_lt_col : r.row < b.row).trans b.row_lt_col) le_rfl
          (e ▸ r.row_lt_col.le) (by rw [rootLevel, e]; rw [e] at hbl; omega)

/-- The potential is in the ideal of the equations, if these make the conjugate of `X̃` by `u`
upper triangular. -/
theorem potential_mem_span
    (hW : ∀ (A : Type) [CommRing A] (ψ : (configurationSpace n 2).leftInvariants →+* A),
      (∀ a, ψ ⟨row a, hI.mem a⟩ = 0) →
        ((invariantUInv n).map ψ * (invariantX n).map ψ * (invariantU n).map ψ).IsUpperTriangular) :
    (⟨potential n, potential_mem_leftInvariants n⟩ : (configurationSpace n 2).leftInvariants) ∈
      Ideal.span (Set.range fun a =>
        (⟨row a, hI.mem a⟩ : (configurationSpace n 2).leftInvariants)) := by
  obtain ⟨X, a, a', Y₀, Y₁, hX, ha, haa, hY₀, hY₁, hpot⟩ := exists_invariant_matrices n
  obtain rfl : X = invariantX n :=
    Matrix.ext fun k l => Subtype.ext (_root_.funext fun z => hX z k l)
  obtain rfl : a = invariantU n :=
    Matrix.ext fun k l => Subtype.ext (_root_.funext fun z => ha z k l)
  obtain rfl : a' = invariantUInv n :=
    left_inv_eq_right_inv haa (mul_eq_one_comm.1 (invariantUInv_mul_invariantU n))
  set I := Ideal.span (Set.range fun a =>
    (⟨row a, hI.mem a⟩ : (configurationSpace n 2).leftInvariants))
  rw [hpot]
  refine sub_mem (trace_mul_mem (fun k l h => ?_) hY₀) ?_
  · have hne : (⟨0, l, k, h⟩ : Root n 2) ∉ P := fun e => absurd (hI.copy _ e) (by simp)
    refine Ideal.subset_span ⟨⟨0, l, k, h⟩, Subtype.ext (_root_.funext fun z => ?_)⟩
    simp [hI.row_of_notMem _ hne, unitRow, invariantX]
  · let R := (configurationSpace n 2).leftInvariants
    let mk : R →+* R ⧸ I := Ideal.Quotient.mk I
    have h0 : ∀ a, mk ⟨row a, hI.mem a⟩ = 0 := fun a =>
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨a, rfl⟩)
    have h := hW (R ⧸ I) mk h0
    exact trace_mem_of_conj (I := I) hY₁ h

/-- The equations of an image have a Koszul stabilisation with any bottom character and parity
once they present their zeros. -/
theorem exists_isKoszulStabilisation {χ : Root n 2 → StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hχ : ∀ a, χ a ∈ regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2)
    (hw : ∀ a, (configurationSpace n 2).HasWeight (muCharacter _ n 2 * (χ a)⁻¹) (row a))
    (hW : ∀ (A : Type) [CommRing A] (ψ : (configurationSpace n 2).leftInvariants →+* A),
      (∀ a, ψ ⟨row a, hI.mem a⟩ = 0) →
        ((invariantUInv n).map ψ * (invariantX n).map ψ * (invariantU n).map ψ).IsUpperTriangular)
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    {l : List (Root n 2)}
    {r : (configurationSpace n 2).ring →ₐ[ℂ] (configurationSpace n 2).leftInvariants}
    (hP : IsInvariantPresentation (configurationSpace n 2) Z (fun a => ⟨row a, hI.mem a⟩) l r)
    {bottom : StrongGroup (GL (Fin n) ℂ) n 2 →* ℂˣ}
    (hb : bottom ∈ regularCharacters (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2)
    (p₀ : ℕ) :
    ∃ X : MixedFactorization (configurationSpace n 2) (potential n),
      IsKoszulStabilisation row (fun a s => χ a s) (fun s => bottom s) p₀ X := by
  obtain ⟨level, hlevel⟩ := hI.exists_level_lie
  let K : KoszulData (configurationSpace n 2) (potential n) (Root n 2) :=
    { row := row
      char := χ
      bottom := bottom
      p₀ := p₀
      row_mem := hI.mem
      row_weight := hw
      char_left := fun a => (hχ a).1
      bottom_left := hb.1
      char_regular := fun a => (hχ a).2.1
      bottom_regular := hb.2.1
      order := l
      order_nodup := hP.nodup
      mem_order := hP.mem
      regular := hP.isWeaklyRegular_leftInvariants
      potential_mem := potential_mem_leftInvariants n
      potential_mem_ideal := hI.potential_mem_span hW
      potential_weight := hasWeight_potential
      lie_potential := lie_potential
      level := level
      lie_row := hlevel }
  exact K.exists_isKoszulStabilisation

end IsImageFamily

end OblomkovRozansky
