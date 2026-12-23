import Canon.Other.Proofs.Lemmas.Algebra.AdjointPowers
import Canon.Other.Proofs.Lemmas.Algebra.InjectiveModPrime
import Canon.Other.Proofs.Lemmas.QuantumGroup.DividedPresentation.Grading
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Set.Finite.List

/-!
# The algebra on divided powers maps onto the form over `ℤ`

The divided powers `e i ^ n / n!` satisfy the higher Serre relations, so the algebra on divided
powers maps onto the integral form of the positive part of the enveloping algebra.

## Main definitions

* `Canon.DividedPresentation.toEnveloping`: the map, with range the integral form.
* `Canon.DividedPresentation.baseChange`: extension of scalars from `ℤ`.
* `Canon.PositiveEnvelopingAlgebra.grade`, `weightPiece`: the weight grading over `ℚ`.

## Main statements

* `Canon.PositiveEnvelopingAlgebra.isDividedFamily_dividedPower`: the relations hold over `ℚ`.
* `Canon.DividedPresentation.toEnveloping_injective`: the map is injective once the weight pieces
  modulo every prime are no larger than those over `ℚ`.
-/

noncomputable section

open Finset

namespace Canon

variable {I : Type*} {C : GeneralizedCartanMatrix I}

open ExpAdjoint in
/-- The Serre element as a power of an inner derivation. -/
lemma GeneralizedCartanMatrix.serre_eq_adjoint_pow {A : Type*} (C : GeneralizedCartanMatrix I)
    [Ring A] [Algebra ℚ A] (x : I → A) (i j : I) :
    C.serre x i j = (adjoint ℚ (x i) ^ (1 - C.a i j).toNat) (x j) := by
  rw [ad_pow_apply, Nat.sum_antidiagonal_eq_sum_range_succ
    (fun r s => ((-1 : ℤ) ^ s * ((1 - C.a i j).toNat.choose r : ℤ)) •
      (x i ^ r * x j * x i ^ s)), ← sum_range_reflect]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  rw [show (1 - C.a i j).toNat + 1 - 1 - s = (1 - C.a i j).toNat - s by omega,
    Nat.choose_symm (by omega), Nat.sub_sub_self (by omega)]

namespace PositiveEnvelopingAlgebra

/-- The product rule of divided powers. -/
lemma dividedPower_mul_dividedPower (i : I) (a b : ℕ) :
    dividedPower (C := C) i a * dividedPower i b =
      (a + b).choose a • dividedPower i (a + b) := by
  rw [dividedPower, dividedPower, dividedPower, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ,
    smul_smul, ← pow_add]
  congr 1
  rw [Nat.cast_choose ℚ (Nat.le_add_right a b), Nat.add_sub_cancel_left]
  have := Nat.cast_ne_zero (R := ℚ).2 (a + b).factorial_ne_zero
  field_simp

/-- `(ad e_i)^(1 - a i j)` kills `e_j`. -/
lemma ad_pow_serre {i j : I} (h : i ≠ j) :
    (ExpAdjoint.adjoint ℚ (e (C := C) i) ^ (1 - C.a i j).toNat) (e j) = 0 := by
  rw [← C.serre_eq_adjoint_pow, serre_e h]

/-- The divided powers satisfy the higher Serre relations. -/
lemma higherSerre_dividedPower {i j : I} (h : i ≠ j) {n m : ℕ} (hm : (n : ℤ) * -C.a i j < m) :
    GeneralizedCartanMatrix.higherSerre (dividedPower (C := C)) i j n m = 0 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ, (1 - C.a i j).toNat = a + 1 :=
    ⟨(-C.a i j).toNat, by have := C.a_nonpos h; omega⟩
  have hle : n * a + 1 ≤ m := by
    have e : (a : ℤ) = -C.a i j := by have := C.a_nonpos h; omega
    rw [← e] at hm
    exact_mod_cast hm
  have hz := Module.End.pow_map_zero_of_le hle
    (ExpAdjoint.ad_pow_pow_eq_zero (ha ▸ ad_pow_serre (C := C) h) n)
  rw [ExpAdjoint.ad_pow_apply] at hz
  have key : GeneralizedCartanMatrix.higherSerre (dividedPower (C := C)) i j n m =
      ((-1 : ℚ) ^ m * (n.factorial : ℚ)⁻¹ * (m.factorial : ℚ)⁻¹) •
        ∑ p ∈ antidiagonal m, ((-1 : ℤ) ^ p.2 * (m.choose p.1 : ℤ)) •
          (e (C := C) i ^ p.1 * e j ^ n * e i ^ p.2) := by
    rw [GeneralizedCartanMatrix.higherSerre, smul_sum]
    refine sum_congr rfl fun p hp => ?_
    rw [mem_antidiagonal] at hp
    subst hp
    simp only [dividedPower, smul_mul_assoc, mul_smul_comm, ← Int.cast_smul_eq_zsmul ℚ, smul_smul]
    congr 1
    push_cast
    rw [Nat.cast_choose ℚ (Nat.le_add_right p.1 p.2), Nat.add_sub_cancel_left]
    have := Nat.cast_ne_zero (R := ℚ).2 (p.1 + p.2).factorial_ne_zero
    rcases neg_one_pow_eq_or (R := ℚ) p.1 with h1 | h1 <;>
      rcases neg_one_pow_eq_or (R := ℚ) p.2 with h2 | h2 <;>
      simp only [pow_add, h1, h2] <;> field_simp
  rw [key, hz, smul_zero]

/-- The divided powers satisfy the relations of the divided presentation. -/
lemma isDividedFamily_dividedPower : C.IsDividedFamily (dividedPower (C := C)) where
  zero i := by simp [dividedPower]
  mul := dividedPower_mul_dividedPower
  serre _ _ h _ _ _ hm := higherSerre_dividedPower h hm

end PositiveEnvelopingAlgebra

namespace DividedPresentation

variable (C) in
/-- The map onto the integral form. -/
def toEnveloping : DividedPresentation C ℤ →ₐ[ℤ] PositiveEnvelopingAlgebra C :=
  lift PositiveEnvelopingAlgebra.dividedPower PositiveEnvelopingAlgebra.isDividedFamily_dividedPower

@[simp] lemma toEnveloping_x (i : I) (n : ℕ) :
    toEnveloping C (x i n) = PositiveEnvelopingAlgebra.dividedPower i n :=
  lift_x _ _ i n

lemma range_toEnveloping :
    (toEnveloping C).toRingHom.range = PositiveEnvelopingAlgebra.integralForm C := by
  refine le_antisymm ?_ (Subring.closure_le.2 ?_)
  · rintro _ ⟨u, rfl⟩
    obtain ⟨v, rfl⟩ := mk_surjective C ℤ u
    induction v using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 p =>
      exact toEnveloping_x p.1 p.2 ▸
        PositiveEnvelopingAlgebra.dividedPower_mem_integralForm p.1 p.2
    | mul a b ha hb => simpa using mul_mem ha hb
    | add a b ha hb => simpa using add_mem ha hb
  · rintro _ ⟨p, rfl⟩
    exact ⟨x p.1 p.2, toEnveloping_x p.1 p.2⟩

end DividedPresentation

/-- The lists of positive divided letters of a given content are finite in number. -/
lemma finite_setOf_letters (ν : I →₀ ℕ) :
    {w : List (I × ℕ) | (∀ p ∈ w, p.2 ≠ 0) ∧
      (w.map fun p => Finsupp.single p.1 p.2).sum = ν}.Finite := by
  let N := ν.sum fun _ n => n
  let T := ν.support ×ˢ range (N + 1)
  have hT : ((fun l : List T => l.map Subtype.val) '' {l | l.length ≤ N}).Finite :=
    (List.finite_length_le T N).image _
  refine hT.subset ?_
  rintro w ⟨hpos, hw⟩
  have key : ∀ v : List (I × ℕ), (∀ p ∈ v, p.2 ≠ 0) →
      v.length ≤ (v.map fun p => Finsupp.single p.1 p.2).sum.sum fun _ n => n := fun v hv => by
    induction v with
    | nil => simp
    | cons p v ih =>
      have h1 := ih fun q hq => hv q (List.mem_cons_of_mem _ hq)
      have h0 := hv p List.mem_cons_self
      rw [List.map_cons, List.sum_cons, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl,
        Finsupp.sum_single_index rfl, List.length_cons]
      omega
  have hlen : w.length ≤ N := by simpa [N, hw] using key w hpos
  have hle : ∀ p ∈ w, p ∈ T := fun p hp => by
    have h1 : Finsupp.single p.1 p.2 ≤ ν :=
      hw ▸ List.le_sum_of_mem (List.mem_map_of_mem hp)
    have h2 : p.2 ≤ ν p.1 := by simpa using h1 p.1
    have h3 : p.1 ∈ ν.support := Finsupp.mem_support_iff.2 (by have := hpos p hp; omega)
    exact mem_product.2 ⟨h3, mem_range.2 (Nat.lt_succ_of_le (h2.trans
      (Finset.single_le_sum (f := fun l => ν l) (fun _ _ => Nat.zero_le _) h3)))⟩
  exact ⟨w.attach.map fun p => ⟨p.1, hle p.1 p.2⟩, by simpa using hlen,
    by simp [List.map_map, Function.comp_def, List.attach_map_subtype_val]⟩

namespace DividedPresentation

variable (R : Type*) [CommRing R]

/-- Words in the divided letters span. -/
lemma span_words : Submodule.span R (Set.range fun w : {w : List (I × ℕ) // ∀ p ∈ w, p.2 ≠ 0} =>
    ((w.1.map fun p => x p.1 p.2).prod : DividedPresentation C R)) = ⊤ := by
  let s : Set (DividedPresentation C R) := (fun p : I × ℕ => x p.1 p.2) '' {p | p.2 ≠ 0}
  have hs : Algebra.adjoin R s = ⊤ := by
    refine Algebra.eq_top_iff.2 fun u => ?_
    obtain ⟨a, rfl⟩ := mk_surjective C R u
    induction a using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | grade1 p =>
      by_cases hp : p.2 = 0
      · exact (show x p.1 p.2 ∈ _ by rw [hp, isDividedFamily_x.zero]; exact one_mem _)
      · exact Algebra.subset_adjoin ⟨p, hp, rfl⟩
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
  rw [← Algebra.top_toSubmodule, ← hs, Algebra.adjoin_eq_span]
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_mono fun u hu => ?_)
  · rintro _ ⟨w, rfl⟩
    exact Submonoid.list_prod_mem _ fun u hu => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hu
      exact Submonoid.subset_closure ⟨p, w.2 p hp, rfl⟩
  · induction hu using Submonoid.closure_induction with
    | mem v hv =>
      obtain ⟨p, hp, rfl⟩ := hv
      exact ⟨⟨[p], by simpa using hp⟩, by simp⟩
    | one => exact ⟨⟨[], by simp⟩, rfl⟩
    | mul u v _ _ hu hv =>
      obtain ⟨a, rfl⟩ := hu
      obtain ⟨b, rfl⟩ := hv
      exact ⟨⟨a.1 ++ b.1, fun p hp => (List.mem_append.1 hp).elim (a.2 p) (b.2 p)⟩, by simp⟩

variable {R} in
lemma prod_mem_weightPiece (w : List (I × ℕ)) :
    ((w.map fun p => x p.1 p.2).prod : DividedPresentation C R) ∈
      weightPiece C R (w.map fun p => Finsupp.single p.1 p.2).sum := by
  induction w with
  | nil => exact one_mem_weightPiece
  | cons p w ih => simpa using mul_mem_weightPiece (x_mem_weightPiece p.1 p.2) ih

/-- A weight piece is spanned by the words of its content. -/
lemma weightPiece_eq_span (ν : I →₀ ℕ) : weightPiece C R ν =
    Submodule.span R ((fun w : List (I × ℕ) => (w.map fun p => x p.1 p.2).prod) ''
      {w | (∀ p ∈ w, p.2 ≠ 0) ∧ (w.map fun p => Finsupp.single p.1 p.2).sum = ν}) := by
  refine le_antisymm (fun u hu => ?_) (Submodule.span_le.2 ?_)
  · have hu' : u ∈ Submodule.map (weightProj C R ν) ⊤ := ⟨u, trivial, weightProj_of_mem hu⟩
    rw [← span_words R, Submodule.map_span] at hu'
    refine Submodule.span_le.2 ?_ hu'
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    by_cases hw : (w.1.map fun p => Finsupp.single p.1 p.2).sum = ν
    · rw [weightProj_of_mem (hw ▸ prod_mem_weightPiece w.1)]
      exact Submodule.subset_span ⟨w.1, ⟨w.2, hw⟩, rfl⟩
    · rw [weightProj_of_mem_of_ne (prod_mem_weightPiece w.1) hw]
      exact zero_mem _
  · rintro _ ⟨w, ⟨-, rfl⟩, rfl⟩
    exact prod_mem_weightPiece w

instance finite_weightPiece (ν : I →₀ ℕ) : Module.Finite R (weightPiece C R ν) := by
  rw [weightPiece_eq_span]
  exact Module.Finite.span_of_finite R ((finite_setOf_letters ν).image _)

variable (C)

/-- Extension of scalars from `ℤ`. -/
def baseChange : DividedPresentation C ℤ →ₐ[ℤ] DividedPresentation C R :=
  lift x isDividedFamily_x

variable {C} in
@[simp] lemma baseChange_x (i : I) (n : ℕ) : baseChange C R (x i n) = x i n :=
  lift_x _ _ i n

variable {C R}

lemma baseChange_mem_weightPiece {ν : I →₀ ℕ} {u : DividedPresentation C ℤ}
    (hu : u ∈ weightPiece C ℤ ν) : baseChange C R u ∈ weightPiece C R ν := by
  rw [weightPiece_eq_span] at hu
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    rw [map_list_prod, List.map_map]
    simpa [Function.comp_def, hw.2] using prod_mem_weightPiece (C := C) (R := R) w
  | zero => simp
  | add u v _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul r u _ hu => simpa using zsmul_mem hu r

/-- Only multiples of `p` vanish over `ℤ / p`. -/
lemma exists_eq_nsmul_of_baseChange_eq_zero {p : ℕ}
    {u : DividedPresentation C ℤ} (h : baseChange C (ZMod p) u = 0) :
    ∃ v : DividedPresentation C ℤ, u = p • v := by
  let D := DividedPresentation C ℤ
  let P : Submodule ℤ D :=
    (AddMonoidHom.range (nsmulAddMonoidHom p : D →+ D)).toIntSubmodule
  have hP : ∀ a : D, P ≤ P.comap (LinearMap.mulLeft ℤ a) := by
    rintro a _ ⟨v, rfl⟩
    exact ⟨a * v, (mul_smul_comm p a v).symm⟩
  let L : D →+* Module.End ℤ (D ⧸ P) :=
    { toFun := fun a => P.mapQ P (LinearMap.mulLeft ℤ a) (hP a)
      map_one' := by ext; simp
      map_mul' := fun a b => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun a b => by ext; simp [add_mul] }
  have hp : Int.castAddHom (Module.End ℤ (D ⧸ P)) (p : ℤ) = 0 := by
    ext v
    simp only [Int.coe_castAddHom]
    exact (Submodule.Quotient.mk_eq_zero P).2 ⟨v, rfl⟩
  let ι : ZMod p →+* Module.End ℤ (D ⧸ P) :=
    { ZMod.lift p ⟨Int.castAddHom (Module.End ℤ (D ⧸ P)), hp⟩ with
      map_one' := by
        show ZMod.lift p _ 1 = 1
        rw [← Int.cast_one (R := ZMod p), ZMod.lift_coe]
        simp
      map_mul' := fun a b => by
        show ZMod.lift p _ (a * b) = ZMod.lift p _ a * ZMod.lift p _ b
        obtain ⟨a, rfl⟩ := ZMod.intCast_surjective a
        obtain ⟨b, rfl⟩ := ZMod.intCast_surjective b
        rw [← Int.cast_mul, ZMod.lift_coe, ZMod.lift_coe, ZMod.lift_coe]
        simp }
  let alg : Algebra (ZMod p) (Module.End ℤ (D ⧸ P)) := ι.toAlgebra' fun c a => by
    obtain ⟨z, rfl⟩ := ZMod.intCast_surjective c
    rw [map_intCast]
    exact (Int.cast_commute z a).eq
  let ψ := lift (R := ZMod p) (fun i n => L (x i n)) (isDividedFamily_x.map L)
  have hψ : ∀ a, ψ (baseChange C (ZMod p) a) = L a := fun a => by
    obtain ⟨a, rfl⟩ := mk_surjective C ℤ a
    induction a using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 q =>
      show ψ (baseChange C (ZMod p) (x q.1 q.2)) = L (x q.1 q.2)
      simp [ψ]
    | mul a b ha hb => simp only [map_mul, ha, hb]
    | add a b ha hb => simp only [map_add, ha, hb]
  have h1 : L u (Submodule.Quotient.mk 1) = 0 := by rw [← hψ, h, map_zero, LinearMap.zero_apply]
  have h2 : (Submodule.Quotient.mk (u * 1) : D ⧸ P) = 0 := h1
  obtain ⟨v, hv⟩ := (Submodule.Quotient.mk_eq_zero P).1 h2
  exact ⟨v, by simpa using hv.symm⟩

end DividedPresentation

namespace PositiveEnvelopingAlgebra

/-- The generators, each carrying its weight. -/
def gradedGenerator (i : I) :
    AddMonoidAlgebra (PositiveEnvelopingAlgebra C) (I →₀ ℕ) :=
  AddMonoidAlgebra.single (Finsupp.single i 1) (e i)

lemma serre_gradedGenerator {i j : I} (h : i ≠ j) :
    C.serre (gradedGenerator (C := C)) i j = 0 := by
  rw [GeneralizedCartanMatrix.serre]
  set N := (1 - C.a i j).toNat
  have e : ∀ s ∈ range (N + 1), ((-1 : ℤ) ^ s * (N.choose s : ℤ)) •
      (gradedGenerator (C := C) i ^ (N - s) * gradedGenerator j * gradedGenerator i ^ s) =
      AddMonoidAlgebra.singleAddHom (Finsupp.single i N + Finsupp.single j 1)
        (((-1 : ℤ) ^ s * (N.choose s : ℤ)) •
          (e (C := C) i ^ (N - s) * e j * e i ^ s)) := fun s hs => by
    rw [mem_range] at hs
    simp only [gradedGenerator, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_mul_single,
      AddMonoidAlgebra.smul_single, AddMonoidAlgebra.singleAddHom_apply]
    congr 1
    rw [Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      add_right_comm, ← Finsupp.single_add, Nat.sub_add_cancel (by omega)]
  rw [sum_congr rfl e, ← map_sum]
  exact (congrArg _ (serre_e h)).trans (map_zero _)

variable (C) in
/-- The coaction that records weights. -/
def grade : PositiveEnvelopingAlgebra C →ₐ[ℚ]
    AddMonoidAlgebra (PositiveEnvelopingAlgebra C) (I →₀ ℕ) :=
  lift gradedGenerator fun _ _ h => serre_gradedGenerator h

variable (C) in
/-- The span of the products of generators of content `ν`. -/
def weightPiece (ν : I →₀ ℕ) : Submodule ℚ (PositiveEnvelopingAlgebra C) :=
  Submodule.span ℚ ((fun w : List I => (w.map e).prod) ''
    {w | (w.map (Finsupp.single · 1)).sum = ν})

instance finite_weightPiece (ν : I →₀ ℕ) : Module.Finite ℚ (weightPiece C ν) := by
  refine Module.Finite.span_of_finite ℚ (Set.Finite.image _ ?_)
  refine ((finite_setOf_letters ν).image (List.map Prod.fst)).subset fun w hw => ?_
  exact ⟨w.map (·, 1), ⟨by simp, by simpa [Function.comp_def] using hw⟩,
    by simp [Function.comp_def]⟩

lemma grade_toEnveloping_word (w : List (I × ℕ)) :
    grade C (DividedPresentation.toEnveloping C
        (w.map fun p => DividedPresentation.x p.1 p.2).prod) =
      AddMonoidAlgebra.single (w.map fun p => Finsupp.single p.1 p.2).sum
        (DividedPresentation.toEnveloping C
          (w.map fun p => DividedPresentation.x p.1 p.2).prod) := by
  induction w with
  | nil => simp [AddMonoidAlgebra.one_def]
  | cons p w ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih,
      DividedPresentation.toEnveloping_x]
    simp [grade, dividedPower, gradedGenerator, AddMonoidAlgebra.single_pow,
      AddMonoidAlgebra.smul_single, AddMonoidAlgebra.single_mul_single]

end PositiveEnvelopingAlgebra

namespace DividedPresentation

lemma toEnveloping_weightProj (u : DividedPresentation C ℤ) (ν : I →₀ ℕ) :
    toEnveloping C (weightProj C ℤ ν u) =
      (PositiveEnvelopingAlgebra.grade C (toEnveloping C u)).coeff ν := by
  have hu := (span_words (C := C) ℤ).ge (Submodule.mem_top (x := u))
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, rfl⟩ := hu
    rw [PositiveEnvelopingAlgebra.grade_toEnveloping_word]
    rcases eq_or_ne (w.1.map fun p => Finsupp.single p.1 p.2).sum ν with h | h
    · subst h
      simp [weightProj_of_mem (prod_mem_weightPiece w.1)]
    · simp [weightProj_of_mem_of_ne (prod_mem_weightPiece w.1) h, h]
  | zero => simp
  | add u v _ _ hu hv => simp [hu, hv]
  | smul r u _ hu => simp [map_smul, map_zsmul, hu, -zsmul_eq_mul]

/-- The presentation embeds in the enveloping algebra once each of its weight pieces modulo every
prime is no larger than that of the enveloping algebra. -/
theorem toEnveloping_injective
    (h : ∀ (p : ℕ) [Fact p.Prime] (ν : I →₀ ℕ),
      Module.finrank (ZMod p) (weightPiece C (ZMod p) ν) ≤
        Module.finrank ℚ (PositiveEnvelopingAlgebra.weightPiece C ν)) :
    Function.Injective (toEnveloping C) := by
  have piece : ∀ ν, Function.Injective
      fun u : weightPiece C ℤ ν => toEnveloping C u.1 := by
    intro ν
    have hM : Module.Finite ℤ (weightPiece C ℤ ν) := by
      obtain ⟨s, hs⟩ := (finite_weightPiece (C := C) ℤ ν).fg_top
      refine ⟨⟨s, eq_top_iff.2 fun u hu0 => ?_⟩⟩
      clear hu0
      have hu := hs.ge (Submodule.mem_top (x := u))
      induction hu using Submodule.span_induction with
      | mem v hv => exact Submodule.subset_span hv
      | zero => exact zero_mem _
      | add v w _ _ hv hw => exact add_mem hv hw
      | smul r v _ hv => exact int_smul_eq_zsmul (M := weightPiece C ℤ ν) _ r v ▸ zsmul_mem hv r
    set f := ((toEnveloping C).toRingHom.toAddMonoidHom.comp
      (weightPiece C ℤ ν).subtype.toAddMonoidHom).toIntLinearMap
    refine injective_of_finrank_mod_prime f
      (Module.finrank ℚ (PositiveEnvelopingAlgebra.weightPiece C ν)) ?_ fun p _ => ?_
    · have hr : Module.Finite ℚ (Submodule.span ℚ
          ((LinearMap.range f : Submodule ℤ _) : Set (PositiveEnvelopingAlgebra C))) := by
        obtain ⟨s, hs⟩ := hM.fg_top
        rw [← Submodule.map_top, ← hs, Submodule.map_span, Submodule.span_span_of_tower]
        exact Module.Finite.span_of_finite ℚ (s.finite_toSet.image f)
      refine Submodule.finrank_mono (Submodule.span_le.2 ?_)
      rintro _ ⟨w, hw, rfl⟩
      refine Submodule.subset_span ⟨⟨((w.map (·, 1)).map fun p => x p.1 p.2).prod, ?_⟩, ?_⟩
      · rw [Set.mem_ofPred_eq] at hw
        simpa [Function.comp_def, hw] using prod_mem_weightPiece (C := C) (R := ℤ) (w.map (·, 1))
      · simp [f, map_list_prod, Function.comp_def, PositiveEnvelopingAlgebra.dividedPower]
    · refine ⟨weightPiece C (ZMod p) ν, inferInstance, inferInstance, inferInstance,
        AddMonoidHom.mk' (fun m => ⟨baseChange C (ZMod p) m.1, baseChange_mem_weightPiece m.2⟩)
          (fun a b => Subtype.ext (map_add _ _ _)), h p ν, fun m hm => ?_⟩
      obtain ⟨v, e⟩ := exists_eq_nsmul_of_baseChange_eq_zero (congrArg Subtype.val hm)
      refine ⟨⟨weightProj C ℤ ν v, weightProj_mem ν v⟩, Subtype.ext ?_⟩
      exact (weightProj_of_mem m.2).symm.trans ((congrArg _ e).trans (map_nsmul _ _ _))
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  rw [← sum_weightProj u]
  refine Finset.sum_eq_zero fun ν _ => ?_
  exact congrArg Subtype.val (piece ν (a₁ := ⟨weightProj C ℤ ν u, weightProj_mem ν u⟩) (a₂ := 0)
    (by simp [toEnveloping_weightProj, hu]))

end DividedPresentation

end Canon

end
