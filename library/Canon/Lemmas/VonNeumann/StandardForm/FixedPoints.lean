import Canon.Lemmas.VonNeumann.CentralCorner.StandardForm
import Canon.Lemmas.VonNeumann.StandardForm.Basic

/-!
# The standard form of the fixed points of an inner involution

Let `p` be a selfadjoint unitary of a von Neumann algebra `M` that anticommutes with an involution
`u` of `M`. The elements of `M` that commute with `p` form a von Neumann algebra, and the vectors
`ξ` of a standard form of `M` with `p ξ p = ξ` are a standard form of it.

## Main definitions

* `VonNeumannAlgebra.StandardForm.fixedPoints`: this standard form.

## Main results

* `VonNeumannAlgebra.exists_fixed_extension`: an operator on the fixed vectors of an involution
  extends to one that commutes with an anticommuting involution.
-/

universe u

open Filter Topology
open scoped InnerProductSpace ComplexOrder

noncomputable section

namespace VonNeumannAlgebra

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

section Extension

variable {Q U : K →L[ℂ] K}

omit [CompleteSpace K] in
/-- Twice the part of a vector that an involution fixes is the sum of the vector and its image. -/
theorem half_add_mem_fixedSpace (hQ : Q * Q = 1) (v : K) :
    ((2⁻¹ : ℂ) • (1 + Q)) v ∈ fixedSpace Q := by
  have h : Q (Q v) = v := congrArg (fun T : K →L[ℂ] K => T v) hQ
  rw [mem_fixedSpace]
  show Q ((2⁻¹ : ℂ) • (v + Q v)) = (2⁻¹ : ℂ) • (v + Q v)
  rw [map_smul, map_add, h, add_comm]

/-- The part of a vector that an involution fixes. -/
def fixedPart (hQ : Q * Q = 1) : K →L[ℂ] fixedSpace Q :=
  ((2⁻¹ : ℂ) • (1 + Q)).codRestrict _ (half_add_mem_fixedSpace hQ)

omit [CompleteSpace K] in
/-- The value of the fixed part. -/
theorem coe_fixedPart (hQ : Q * Q = 1) (v : K) :
    (fixedPart hQ v : K) = (2⁻¹ : ℂ) • (v + Q v) := rfl

omit [CompleteSpace K] in
/-- A fixed vector is its own fixed part. -/
theorem fixedPart_coe (hQ : Q * Q = 1) (v : fixedSpace Q) : fixedPart hQ v = v := by
  refine Subtype.ext ?_
  rw [coe_fixedPart, (mem_fixedSpace Q).1 v.2, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ two_ne_zero,
    one_smul]

omit [CompleteSpace K] in
/-- An involution that anticommutes takes fixed vectors to vectors without fixed part. -/
theorem fixedPart_apply_coe (hQ : Q * Q = 1) (hQU : Q * U = -(U * Q)) (v : fixedSpace Q) :
    fixedPart hQ (U v) = 0 := by
  have h : Q (U v) = -U (Q v) := congrArg (fun T : K →L[ℂ] K => T v) hQU
  refine Subtype.ext ?_
  rw [coe_fixedPart, h, (mem_fixedSpace Q).1 v.2, add_neg_cancel, smul_zero]
  rfl

omit [CompleteSpace K] in
/-- Every vector comes from two fixed ones. -/
theorem fixedPart_add (hQ : Q * Q = 1) (hU : U * U = 1) (hQU : Q * U = -(U * Q)) (v : K) :
    (fixedPart hQ v : K) + U (fixedPart hQ (U v)) = v := by
  have h : Q (U v) = -U (Q v) := congrArg (fun T : K →L[ℂ] K => T v) hQU
  have h' : ∀ w, U (U w) = w := fun w => congrArg (fun T : K →L[ℂ] K => T w) hU
  rw [coe_fixedPart, coe_fixedPart, h, map_smul, map_add, map_neg, h', h', ← smul_add,
    add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℂ, smul_smul,
    inv_mul_cancel₀ two_ne_zero, one_smul]

omit [CompleteSpace K] in
/-- Operators that agree at the fixed vectors and at their images are equal. -/
theorem ext_fixed (hQ : Q * Q = 1) (hU : U * U = 1) (hQU : Q * U = -(U * Q)) {A B : K →L[ℂ] K}
    (h₁ : ∀ v : fixedSpace Q, A v = B v) (h₂ : ∀ v : fixedSpace Q, A (U v) = B (U v)) : A = B :=
  ContinuousLinearMap.ext fun v => by
    rw [← fixedPart_add hQ hU hQU v, map_add, map_add, h₁, h₂]

omit [CompleteSpace K] in
/-- **Extension.** An operator on the fixed vectors of an involution `Q` extends to one that
commutes with `Q` and with an anticommuting involution `U`. The extension commutes with an operator
that commutes with `Q`, if the given one commutes with its restriction and that of its conjugate. -/
theorem exists_fixed_extension (hQ : Q * Q = 1) (hU : U * U = 1) (hQU : Q * U = -(U * Q))
    (z : fixedSpace Q →L[ℂ] fixedSpace Q) : ∃ Z : K →L[ℂ] K, (∀ v : fixedSpace Q, Z v = z v) ∧
      Commute Q Z ∧ Commute U Z ∧ ∀ T (h : Commute Q T) (h' : Commute Q (U * T * U)),
        Commute (fixedRestrict Q T h) z → Commute (fixedRestrict Q (U * T * U) h') z →
          Commute T Z := by
  have hU' : ∀ w, U (U w) = w := fun w => congrArg (fun T : K →L[ℂ] K => T w) hU
  let Z : K →L[ℂ] K := (fixedSpace Q).subtypeL ∘L z ∘L fixedPart hQ +
    U ∘L (fixedSpace Q).subtypeL ∘L z ∘L fixedPart hQ ∘L U
  have h₁ : ∀ v : fixedSpace Q, Z v = z v := fun v => by
    show (z (fixedPart hQ v) : K) + U (z (fixedPart hQ (U v))) = z v
    rw [fixedPart_coe, fixedPart_apply_coe hQ hQU, map_zero]
    exact (congrArg _ (map_zero U)).trans (add_zero _)
  have h₂ : ∀ v : fixedSpace Q, Z (U v) = U (z v) := fun v => by
    show (z (fixedPart hQ (U v)) : K) + U (z (fixedPart hQ (U (U v)))) = U (z v)
    rw [hU', fixedPart_coe, fixedPart_apply_coe hQ hQU, map_zero]
    exact zero_add _
  refine ⟨Z, h₁, ext_fixed hQ hU hQU (fun v => ?_) fun v => ?_,
    ext_fixed hQ hU hQU (fun v => ?_) fun v => ?_, fun T h h' hz hz' =>
      ext_fixed hQ hU hQU (fun v => ?_) fun v => ?_⟩
  · show Q (Z v) = Z (Q v)
    rw [(mem_fixedSpace Q).1 v.2, h₁, (mem_fixedSpace Q).1 (z v).2]
  · have hq : ∀ w : fixedSpace Q, Q (U w) = -U w := fun w =>
      (congrArg (fun T : K →L[ℂ] K => T w) hQU).trans
        (congrArg (fun w => -U w) ((mem_fixedSpace Q).1 w.2))
    show Q (Z (U v)) = Z (Q (U v))
    rw [h₂, hq, hq, map_neg, h₂]
  · show U (Z v) = Z (U v)
    rw [h₁, h₂]
  · show U (Z (U v)) = Z (U (U v))
    rw [h₂, hU', hU', h₁]
  · show T (Z v) = Z (T v)
    rw [h₁]
    exact (congrArg (fun A : fixedSpace Q →L[ℂ] fixedSpace Q => (A v : K)) hz.eq).trans
      (h₁ (fixedRestrict Q T h v)).symm
  · have hT : ∀ w, T (U w) = U ((U * T * U) w) := fun w => (hU' _).symm
    show T (Z (U v)) = Z (T (U v))
    rw [h₂, hT, hT]
    exact (congrArg (fun A : fixedSpace Q →L[ℂ] fixedSpace Q => U (A v : K)) hz'.eq).trans
      (h₂ (fixedRestrict Q (U * T * U) h' v)).symm

end Extension

namespace StandardForm

variable {M N : VonNeumannAlgebra H} (S : StandardForm M) {p u : M.toStarSubalgebra}

/-- The conjugation of vectors by an element. -/
def conjugation (p : M.toStarSubalgebra) : S.space →L[ℂ] S.space := S.rep p * (S.right p).unop

/-- Left and right actions commute. -/
theorem commute_rep_right (x y : M.toStarSubalgebra) : Commute (S.rep x) (S.right y).unop :=
  (S.mem_commutant _).2 ⟨y, rfl⟩ (S.rep x) ⟨x, rfl⟩

/-- The right action reverses products. -/
theorem right_mul (x y : M.toStarSubalgebra) :
    (S.right (x * y)).unop = (S.right y).unop * (S.right x).unop := by
  rw [map_mul, MulOpposite.unop_mul]

/-- The right action is faithful. -/
theorem right_inj {x y : M.toStarSubalgebra} (h : (S.right x).unop = (S.right y).unop) : x = y := by
  refine star_injective (S.rep_injective (ContinuousLinearMap.ext fun v => ?_))
  have h₁ := congrArg (fun T : S.space →L[ℂ] S.space => S.J (T (S.J v))) h
  simpa only [S.right_apply, S.J_J] using h₁

/-- The conjugation by an involution is an involution. -/
theorem conjugation_mul_self (hp : p * p = 1) : S.conjugation p * S.conjugation p = 1 := by
  rw [conjugation, mul_assoc, ← mul_assoc _ (S.rep p), ← (S.commute_rep_right p p).eq, mul_assoc,
    ← S.right_mul, ← mul_assoc, ← map_mul, hp, map_one, map_one, MulOpposite.unop_one, one_mul]

/-- The conjugation commutes with the left action of what commutes with `p`. -/
theorem commute_conjugation_rep {x : M.toStarSubalgebra} (h : Commute x p) :
    Commute (S.conjugation p) (S.rep x) :=
  (h.symm.map S.rep).mul_left (S.commute_rep_right x p).symm

/-- The conjugation commutes with the right action of what commutes with `p`. -/
theorem commute_conjugation_right {x : M.toStarSubalgebra} (h : Commute x p) :
    Commute (S.conjugation p) (S.right x).unop :=
  (S.commute_rep_right p x).mul_left ((h.symm.map S.right).unop)

/-- The conjugation anticommutes with the left action of what anticommutes with `p`. -/
theorem conjugation_mul_rep (h : p * u = -(u * p)) :
    S.conjugation p * S.rep u = -(S.rep u * S.conjugation p) := by
  rw [conjugation, mul_assoc, ← (S.commute_rep_right u p).eq, ← mul_assoc, ← map_mul, h, map_neg,
    map_mul, neg_mul, mul_assoc]

/-- The conjugation anticommutes with the right action of what anticommutes with `p`. -/
theorem conjugation_mul_right (h : p * u = -(u * p)) :
    S.conjugation p * (S.right u).unop = -((S.right u).unop * S.conjugation p) := by
  have h' : u * p = -(p * u) := by rw [h, neg_neg]
  rw [conjugation, mul_assoc, ← S.right_mul, h', map_neg, MulOpposite.unop_neg, mul_neg,
    S.right_mul, ← mul_assoc, ← mul_assoc, (S.commute_rep_right p u).eq]

end StandardForm

/-! ### Restriction of representations -/

section Restrict

variable {A : Type*} [Semiring A] [Algebra ℂ A] [Star A] {Q : K →L[ℂ] K}

/-- The restriction of a representation to the fixed vectors of an operator that commutes with
it. -/
def fixedRep (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)) (h : ∀ a, Commute Q (f a)) :
    A →⋆ₐ[ℂ] (fixedSpace Q →L[ℂ] fixedSpace Q) where
  toFun a := fixedRestrict Q (f a) (h a)
  map_one' := ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
  map_mul' a b := ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
  map_zero' := ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
  map_add' a b := ContinuousLinearMap.ext fun v => Subtype.ext (by simp)
  commutes' c := ContinuousLinearMap.ext fun v => Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one])
  map_star' a := by
    rw [star_fixedRestrict _ (by rw [← map_star f]; exact h _)]
    exact ContinuousLinearMap.ext fun v => Subtype.ext (by simp [map_star])

/-- The restriction of an antirepresentation. -/
def fixedRepOp (f : A →⋆ₐ[ℂ] (K →L[ℂ] K)ᵐᵒᵖ) (h : ∀ a, Commute Q (f a).unop) :
    A →⋆ₐ[ℂ] (fixedSpace Q →L[ℂ] fixedSpace Q)ᵐᵒᵖ where
  toFun a := MulOpposite.op (fixedRestrict Q (f a).unop (h a))
  map_one' := MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext (by simp))
  map_mul' a b := MulOpposite.unop_injective
    (ContinuousLinearMap.ext fun v => Subtype.ext (by simp))
  map_zero' := MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext (by simp))
  map_add' a b := MulOpposite.unop_injective
    (ContinuousLinearMap.ext fun v => Subtype.ext (by simp))
  commutes' c := MulOpposite.unop_injective (ContinuousLinearMap.ext fun v => Subtype.ext (by
    simp [Algebra.algebraMap_eq_smul_one]))
  map_star' a := by
    rw [← MulOpposite.op_star, star_fixedRestrict _ (by
      rw [← MulOpposite.unop_star, ← map_star f]; exact h _)]
    exact MulOpposite.unop_injective
      (ContinuousLinearMap.ext fun v => Subtype.ext (by simp [map_star]))

end Restrict

/-! ### The standard form -/

section FixedPoints

variable {M N : VonNeumannAlgebra H} {p u : M.toStarSubalgebra}

/-- Every element is the sum of one that commutes with `p` and of the product of such an element
with the anticommuting involution. -/
theorem exists_eq_add_mul (hp : p * p = 1) (hu : u * u = 1) (hpu : p * u = -(u * p))
    (x : M.toStarSubalgebra) : ∃ a b, Commute a p ∧ Commute b p ∧ x = a + b * u := by
  have h₁ : p * (x + p * x * p) = (x + p * x * p) * p := by
    rw [mul_add, add_mul, mul_assoc (p * x), hp, mul_one, mul_assoc p x p, ← mul_assoc p p, hp,
      one_mul, add_comm]
  have h₂ : p * (x - p * x * p) = -((x - p * x * p) * p) := by
    rw [mul_sub, sub_mul, mul_assoc (p * x), hp, mul_one, mul_assoc p x p, ← mul_assoc p p, hp,
      one_mul, neg_sub]
  refine ⟨(2⁻¹ : ℂ) • (x + p * x * p), (2⁻¹ : ℂ) • ((x - p * x * p) * u), ?_, ?_, ?_⟩
  · exact (show Commute (x + p * x * p) p from h₁.symm).smul_left _
  · refine (show Commute ((x - p * x * p) * u) p from ?_).smul_left _
    generalize x - p * x * p = d at h₂
    show d * u * p = p * (d * u)
    rw [← mul_assoc p, h₂, neg_mul, mul_assoc, mul_assoc, hpu, mul_neg, neg_neg]
  · rw [smul_mul_assoc, mul_assoc (x - p * x * p), hu, mul_one, ← smul_add, add_add_sub_cancel,
      ← two_smul ℂ x, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-- Conjugation by the anticommuting involution preserves what commutes with `p`. -/
theorem commute_conj (hpu : p * u = -(u * p)) {a : M.toStarSubalgebra} (h : Commute a p) :
    Commute (u * a * u) p := by
  have h' : u * p = -(p * u) := by rw [hpu, neg_neg]
  calc u * a * u * p = -(u * (a * p) * u) := by
        rw [mul_assoc, h', mul_neg, ← mul_assoc, mul_assoc u]
    _ = p * (u * a * u) := by
        rw [h.eq, ← mul_assoc u, h', neg_mul, neg_mul, neg_neg, mul_assoc p, mul_assoc p]

variable (hN : ∀ x, x ∈ N ↔ x ∈ M ∧ Commute x (p : H →L[ℂ] H))

/-- The inclusion of the fixed points. -/
def fixedIncl : N.toStarSubalgebra →⋆ₐ[ℂ] M.toStarSubalgebra :=
  StarSubalgebra.inclusion fun x hx => ((hN x).1 hx).1

/-- The fixed points commute with `p`. -/
theorem commute_fixedIncl (x : N.toStarSubalgebra) : Commute (fixedIncl hN x) p :=
  Subtype.ext ((hN x).1 x.2).2.eq

/-- What commutes with `p` is a fixed point. -/
theorem exists_fixedIncl_eq {x : M.toStarSubalgebra} (h : Commute x p) :
    ∃ y, fixedIncl hN y = x :=
  ⟨⟨x, (hN _).2 ⟨x.2, congrArg Subtype.val h.eq⟩⟩, rfl⟩

namespace StandardForm

variable (S : StandardForm M)

/-- The left action of the fixed points. -/
def fixedLeft : N.toStarSubalgebra →⋆ₐ[ℂ]
    (fixedSpace (S.conjugation p) →L[ℂ] fixedSpace (S.conjugation p)) :=
  fixedRep (S.rep.comp (fixedIncl hN)) fun x => S.commute_conjugation_rep (commute_fixedIncl hN x)

/-- The right action of the fixed points. -/
def fixedRight : N.toStarSubalgebra →⋆ₐ[ℂ]
    (fixedSpace (S.conjugation p) →L[ℂ] fixedSpace (S.conjugation p))ᵐᵒᵖ :=
  fixedRepOp (S.right.comp (fixedIncl hN)) fun x =>
    S.commute_conjugation_right (commute_fixedIncl hN x)

/-- The value of the left action. -/
theorem coe_fixedLeft_apply (x : N.toStarSubalgebra) (v : fixedSpace (S.conjugation p)) :
    (S.fixedLeft hN x v : S.space) = S.rep (fixedIncl hN x) v := rfl

/-- The value of the right action. -/
theorem coe_fixedRight_apply (x : N.toStarSubalgebra) (v : fixedSpace (S.conjugation p)) :
    ((S.fixedRight hN x).unop v : S.space) = (S.right (fixedIncl hN x)).unop v := rfl

variable (hp : p * p = 1) (hu : u * u = 1) (hpu : p * u = -(u * p))

include hp hu hpu

/-- The left action is faithful. -/
theorem fixedLeft_injective : Function.Injective (S.fixedLeft hN) := fun x y h => by
  have h₁ : ∀ v : fixedSpace (S.conjugation p),
      S.rep (fixedIncl hN x) v = S.rep (fixedIncl hN y) v :=
    fun v => congrArg Subtype.val (congrArg
      (fun T : fixedSpace (S.conjugation p) →L[ℂ] fixedSpace (S.conjugation p) => T v) h)
  have hU : (S.right u).unop * (S.right u).unop = 1 := by
    rw [← S.right_mul, hu, map_one, MulOpposite.unop_one]
  have h₂ : S.rep (fixedIncl hN x) = S.rep (fixedIncl hN y) :=
    ext_fixed (S.conjugation_mul_self hp) hU (S.conjugation_mul_right hpu) h₁ fun v => by
      have h₃ : ∀ z, S.rep z ((S.right u).unop v) = (S.right u).unop (S.rep z v) := fun z =>
        congrArg (fun T : S.space →L[ℂ] S.space => T v) (S.commute_rep_right z u).eq
      rw [h₃, h₃, h₁]
  exact Subtype.ext
    (congrArg (fun a : M.toStarSubalgebra => (a : H →L[ℂ] H)) (S.rep_injective h₂))

/-- The commutant of the left action is the right action. -/
theorem mem_centralizer_fixedLeft_iff
    (z : fixedSpace (S.conjugation p) →L[ℂ] fixedSpace (S.conjugation p)) :
    z ∈ Set.centralizer (Set.range (S.fixedLeft hN)) ↔ ∃ y, (S.fixedRight hN y).unop = z := by
  refine ⟨fun hz => ?_, ?_⟩
  · have hU : S.rep u * S.rep u = 1 := by rw [← map_mul, hu, map_one]
    obtain ⟨Z, hZ, hQ, hZU, hT⟩ := exists_fixed_extension (S.conjugation_mul_self hp) hU
      (S.conjugation_mul_rep hpu) z
    have hz' : ∀ {a : M.toStarSubalgebra} (h : Commute a p),
        Commute (fixedRestrict _ (S.rep a) (S.commute_conjugation_rep h)) z := fun h => by
      obtain ⟨y, rfl⟩ := exists_fixedIncl_eq hN h
      exact hz _ ⟨y, rfl⟩
    have hc : ∀ {a : M.toStarSubalgebra}, Commute a p → Commute (S.rep a) Z := fun {a} h => by
      have e : S.rep u * S.rep a * S.rep u = S.rep (u * a * u) := by rw [map_mul, map_mul]
      have h' := S.commute_conjugation_rep (commute_conj hpu h)
      refine hT _ (S.commute_conjugation_rep h) (e ▸ h') (hz' h) ?_
      have := hz' (commute_conj hpu h)
      simp only [← e] at this
      exact this
    obtain ⟨y, hy⟩ := (S.mem_commutant Z).1 <| Set.mem_centralizer_iff.2 <| by
      rintro _ ⟨x, rfl⟩
      obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_add_mul hp hu hpu x
      rw [map_add, map_mul]
      exact ((hc ha).add_left ((hc hb).mul_left hZU)).eq
    have hyp : Commute y p := by
      have e : (S.right p).unop = S.rep p * S.conjugation p := by
        rw [conjugation, ← mul_assoc, ← map_mul, hp, map_one, one_mul]
      have h := ((hc (Commute.refl p)).mul_left hQ).eq
      rw [← e, ← hy, ← S.right_mul, ← S.right_mul] at h
      exact S.right_inj h
    obtain ⟨x, rfl⟩ := exists_fixedIncl_eq hN hyp
    refine ⟨x, ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
    rw [coe_fixedRight_apply, hy, hZ]
  · rintro ⟨y, rfl⟩
    refine Set.mem_centralizer_iff.2 ?_
    rintro _ ⟨x, rfl⟩
    exact ContinuousLinearMap.ext fun v => Subtype.ext
      (congrArg (fun T : S.space →L[ℂ] S.space => T v) (S.commute_rep_right _ _).eq)

/-- The image of the left action is its own bicommutant. -/
theorem mem_range_fixedLeft (z : fixedSpace (S.conjugation p) →L[ℂ] fixedSpace (S.conjugation p))
    (hz : z ∈ Set.centralizer (Set.centralizer (Set.range (S.fixedLeft hN)))) :
    z ∈ Set.range (S.fixedLeft hN) := by
  have hU : (S.right u).unop * (S.right u).unop = 1 := by
    rw [← S.right_mul, hu, map_one, MulOpposite.unop_one]
  obtain ⟨Z, hZ, hQ, hZU, hT⟩ := exists_fixed_extension (S.conjugation_mul_self hp) hU
    (S.conjugation_mul_right hpu) z
  have hz' : ∀ {a : M.toStarSubalgebra} (h : Commute a p),
      Commute (fixedRestrict _ (S.right a).unop (S.commute_conjugation_right h)) z := fun h => by
    obtain ⟨y, rfl⟩ := exists_fixedIncl_eq hN h
    exact hz _ ((S.mem_centralizer_fixedLeft_iff hN hp hu hpu _).2 ⟨y, rfl⟩)
  have hc : ∀ {a : M.toStarSubalgebra}, Commute a p → Commute (S.right a).unop Z := fun {a} h => by
    have e : (S.right u).unop * (S.right a).unop * (S.right u).unop =
        (S.right (u * a * u)).unop := by rw [S.right_mul, S.right_mul, mul_assoc]
    have h' := S.commute_conjugation_right (commute_conj hpu h)
    refine hT _ (S.commute_conjugation_right h) (e ▸ h') (hz' h) ?_
    have := hz' (commute_conj hpu h)
    simp only [← e] at this
    exact this
  obtain ⟨x, hx⟩ := S.mem_range_rep Z <| Set.mem_centralizer_iff.2 fun g hg => by
    obtain ⟨y, rfl⟩ := (S.mem_commutant g).1 hg
    obtain ⟨a, b, ha, hb, rfl⟩ := exists_eq_add_mul hp hu hpu y
    have e : b * u = u * (u * b * u) := by rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    rw [e, map_add, MulOpposite.unop_add, S.right_mul]
    exact ((hc ha).add_left ((hc (commute_conj hpu hb)).mul_left hZU)).eq
  have hxp : Commute x p := by
    have e : S.rep p = S.conjugation p * (S.right p).unop := by
      rw [conjugation, mul_assoc, ← S.right_mul, hp, map_one, MulOpposite.unop_one, mul_one]
    have h := (hQ.mul_left (hc (Commute.refl p))).eq
    rw [← e, ← hx, ← map_mul, ← map_mul] at h
    exact (S.rep_injective h).symm
  obtain ⟨y, rfl⟩ := exists_fixedIncl_eq hN hxp
  refine ⟨y, ContinuousLinearMap.ext fun v => Subtype.ext ?_⟩
  rw [coe_fixedLeft_apply, hx, hZ]

/-- For a central element of the fixed points the two actions agree. -/
theorem fixedRight_of_mem_center (c : N.toStarSubalgebra) (hc : (c : H →L[ℂ] H) ∈ N.commutant) :
    (S.fixedRight hN c).unop = S.fixedLeft hN c := by
  obtain ⟨c', hc'⟩ : ∃ c', c' = fixedIncl hN c := ⟨_, rfl⟩
  have hcN : ∀ {a : M.toStarSubalgebra}, Commute a p → Commute a c' := fun {a} h => by
    obtain ⟨y, rfl⟩ := exists_fixedIncl_eq hN h
    exact hc' ▸ Subtype.ext (mem_commutant_iff.1 hc y.1 y.2)
  have hcu : ∀ {a : M.toStarSubalgebra}, Commute a p → Commute a (u * c' * u) := fun {a} h => by
    have h₁ := (hcN (commute_conj hpu h)).eq
    calc a * (u * c' * u) = u * ((u * a * u) * c') * u := by
          simp only [← mul_assoc, hu, one_mul]
      _ = u * c' * u * a := by
          rw [h₁]
          simp only [mul_assoc, hu, mul_one]
  have key : ∀ d : M.toStarSubalgebra, (∀ a, Commute a p → Commute a d) → Commute u d →
      (S.right d).unop = S.rep d := fun d h₁ h₂ => S.right_of_mem_center d <|
    mem_commutant_iff.2 fun g hg => by
      obtain ⟨a, b, ha, hb, hab⟩ := exists_eq_add_mul hp hu hpu ⟨g, hg⟩
      have h := ((h₁ a ha).add_left ((h₁ b hb).mul_left h₂)).eq
      rw [← hab] at h
      exact congrArg Subtype.val h
  have h₁ := key (c' + u * c' * u) (fun a h => (hcN h).add_right (hcu h)) <| by
    show u * (c' + u * c' * u) = (c' + u * c' * u) * u
    rw [mul_add, add_mul, mul_assoc (u * c'), hu, mul_one, ← mul_assoc, ← mul_assoc, hu, one_mul,
      add_comm]
  have h₂ := key ((c' - u * c' * u) * p) (fun a h => ((hcN h).sub_right (hcu h)).mul_right h) <| by
    show u * ((c' - u * c' * u) * p) = (c' - u * c' * u) * p * u
    have e : u * (c' - u * c' * u) = -((c' - u * c' * u) * u) := by
      rw [mul_sub, sub_mul, mul_assoc (u * c'), hu, mul_one, ← mul_assoc, ← mul_assoc, hu, one_mul,
        neg_sub]
    rw [← mul_assoc, e, mul_assoc _ p u, hpu, mul_neg, neg_mul, mul_assoc]
  refine ContinuousLinearMap.ext fun v => Subtype.ext ?_
  rw [coe_fixedRight_apply, coe_fixedLeft_apply, ← hc']
  have hpp : ∀ w, S.rep p (S.rep p w) = w := fun w => by
    rw [← mul_apply_eq_comp, ← map_mul, hp, map_one, one_apply_eq_self]
  have hv : (S.right p).unop v = S.rep p v :=
    (hpp _).symm.trans (congrArg (S.rep p) ((mem_fixedSpace _).1 v.2))
  have hd : c' + c' = (c' + u * c' * u) + (c' - u * c' * u) * p * p := by
    rw [mul_assoc _ p p, hp, mul_one, add_add_sub_cancel]
  generalize c' + u * c' * u = d at h₁ hd
  generalize (c' - u * c' * u) * p = e at h₂ hd
  have h₃ : (S.right (c' + c')).unop v = S.rep (c' + c') v := by
    rw [hd, map_add, map_add, MulOpposite.unop_add, add_apply, add_apply, h₁, S.right_mul, h₂,
      map_mul S.rep _ p, mul_apply_eq_comp, mul_apply_eq_comp, ← hv]
    congr 1
    exact congrArg (fun T : S.space →L[ℂ] S.space => T v) (S.commute_rep_right _ p).eq.symm
  rw [map_add, map_add, MulOpposite.unop_add, add_apply, add_apply, ← two_smul ℂ,
    ← two_smul ℂ (S.rep c' v)] at h₃
  exact smul_right_injective S.space two_ne_zero h₃

omit hp hu hpu

variable (hs : star p = p)

include hs

/-- The modular conjugation commutes with the conjugation by a selfadjoint element. -/
theorem conjugation_J (v : S.space) : S.conjugation p (S.J v) = S.J (S.conjugation p v) := by
  have h₁ : ∀ w, (S.right p).unop w = S.J (S.rep p (S.J w)) := fun w => by rw [S.right_apply, hs]
  have h₂ : S.rep p ((S.right p).unop v) = (S.right p).unop (S.rep p v) :=
    congrArg (fun T : S.space →L[ℂ] S.space => T v) (S.commute_rep_right p p).eq
  show S.rep p ((S.right p).unop (S.J v)) = S.J (S.rep p ((S.right p).unop v))
  rw [h₂, h₁, S.J_J, h₁, S.J_J]

/-- The modular conjugation on the fixed vectors. -/
def fixedJ : fixedSpace (S.conjugation p) ≃ₗᵢ⋆[ℂ] fixedSpace (S.conjugation p) :=
  have h : ∀ v : fixedSpace (S.conjugation p), S.J v ∈ fixedSpace (S.conjugation p) := fun v =>
    (mem_fixedSpace _).2 (by rw [S.conjugation_J hs, (mem_fixedSpace _).1 v.2])
  { toFun := fun v => ⟨S.J v, h v⟩
    map_add' := fun v w => Subtype.ext (map_add S.J (v : S.space) w)
    map_smul' := fun c v => Subtype.ext (map_smulₛₗ S.J c (v : S.space))
    invFun := fun v => ⟨S.J v, h v⟩
    left_inv := fun v => Subtype.ext (S.J_J v)
    right_inv := fun v => Subtype.ext (S.J_J v)
    norm_map' := fun v => S.J.norm_map (v : S.space) }

/-- The cone of the fixed vectors is self-dual. -/
theorem fixedCone_eq (hp : p * p = 1) :
    {v : fixedSpace (S.conjugation p) | (v : S.space) ∈ S.cone} =
      {v | ∀ w ∈ {v : fixedSpace (S.conjugation p) | (v : S.space) ∈ S.cone}, 0 ≤ ⟪v, w⟫_ℂ} := by
  refine Set.ext fun v => ⟨fun hv w hw => ?_, fun hv => ?_⟩
  · exact (Set.ext_iff.1 S.cone_eq (v : S.space)).1 hv (w : S.space) hw
  · show (v : S.space) ∈ S.cone
    rw [S.cone_eq]
    intro η hη
    have hQη : S.conjugation p η ∈ S.cone := by
      have h := S.mul_right_mem_cone p η hη
      rwa [hs] at h
    have hmem : (fixedPart (S.conjugation_mul_self hp) η : S.space) ∈ S.cone := by
      rw [coe_fixedPart]
      have := S.smul_mem_cone (t := 2⁻¹) (by norm_num) (S.add_mem_cone hη hQη)
      simpa using this
    have h := hv (fixedPart (S.conjugation_mul_self hp) η) hmem
    have hQ : star (S.conjugation p) = S.conjugation p := by
      rw [conjugation, star_mul, ← map_star S.rep, hs, ← MulOpposite.unop_star, ← map_star, hs,
        (S.commute_rep_right p p).eq]
    have e : ⟪(v : S.space), S.conjugation p η⟫_ℂ = ⟪(v : S.space), η⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, hQ,
        (mem_fixedSpace _).1 v.2]
    rwa [Submodule.coe_inner, coe_fixedPart, inner_smul_right, inner_add_right, e, ← two_mul,
      ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul] at h

/-- **The standard form of the fixed points of an inner involution.** -/
def fixedPoints : StandardForm N where
  space := fixedSpace (S.conjugation p)
  rep := S.fixedLeft hN
  rep_injective := S.fixedLeft_injective hN hp hu hpu
  rep_normal := isNormalMap_compress_fixed _
    (S.rep_normal.comp_map (φ := fixedIncl hN) (NormalStarAlgHom.id N).isNormal) _ fun _ _ => rfl
  mem_range_rep := S.mem_range_fixedLeft hN hp hu hpu
  J := S.fixedJ hs
  J_J v := Subtype.ext (S.J_J v)
  cone := {v | (v : S.space) ∈ S.cone}
  cone_eq := S.fixedCone_eq hs hp
  right := S.fixedRight hN
  right_apply y v := Subtype.ext (S.right_apply (fixedIncl hN y) v)
  right_normal := isNormalMap_compress_fixed _
    (S.right_normal.comp_map (φ := fixedIncl hN) (NormalStarAlgHom.id N).isNormal) _ fun _ _ => rfl
  mem_commutant := S.mem_centralizer_fixedLeft_iff hN hp hu hpu
  right_of_mem_center := S.fixedRight_of_mem_center hN hp hu hpu
  J_of_mem_cone v hv := Subtype.ext (S.J_of_mem_cone v hv)
  mul_right_mem_cone a v hv := S.mul_right_mem_cone (fixedIncl hN a) v hv

end StandardForm

end FixedPoints

end VonNeumannAlgebra
