/-
The positive and negative coordinates of the l-centre and their degrees.
-/
import Canon.RingTheory.Poisson.TensorProduct
import Canon.Lemmas.QuantumGroup.DCK.LinearBracket
import Canon.Lemmas.QuantumGroup.DCK.BracketNeg

/-!
# The positive coordinates of `Z₀`

In the coordinates `y^a c^μ x^b` of `Z₀` the monomials `x^b` span the part of `Z₀` in the positive
part of `U_ζ`; they are graded by the root lattice, the degree is the eigenvalue of the brackets
with the torus, and the brackets with the coordinate of a simple root raise it by that root.

## Main definitions

* `Uq.lCenterHom`: the inclusion of the coordinate ring of `Z₀` into `U_ζ`.
* `Uq.posMonomial`, `Uq.posWeight`, `Uq.posDegree`: the monomials `x^b` and their degrees.
* `Uq.coordinateSwap`: the Chevalley involution in the coordinates.

## Main results

* `Uq.lCenterHom_mem_specPos_iff`: `x^b` span the preimage of the positive part.
* `Uq.exists_E_pow_eq_smul`: `E_i ^ l` is a multiple of the coordinate of `α_i`.
* `Uq.bracket_mem_posDegree`: brackets with the coordinate of a simple root raise the degree.
* `Uq.lCenterHom_coordinateSwap`, `Uq.coordinateSwap_bracket`: the Chevalley involution.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} {k : Type v} [Field k] {C : CartanDatum I} {w : List I}

section Monomial

variable (k w) in
/-- The monomial `x^b`. -/
def posMonomial (b : Fin w.length → ℕ) :
    AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  single (0, 0, b) 1

theorem posMonomial_single_one (r : Fin w.length) :
    posMonomial k w (Pi.single r 1) = rootCoordinate k w (.inl r) :=
  rfl

theorem posMonomial_zero : posMonomial k w 0 = 1 := by
  rw [posMonomial, AddMonoidAlgebra.one_def]
  rfl

theorem posMonomial_add (b b' : Fin w.length → ℕ) :
    posMonomial k w (b + b') = posMonomial k w b * posMonomial k w b' := by
  simp [posMonomial, AddMonoidAlgebra.single_mul_single]

/-- A torus monomial times a positive one. -/
theorem single_torus_mul_posMonomial (μ : I →₀ ℤ) (b : Fin w.length → ℕ) :
    single ((0 : Fin w.length → ℕ), μ, (0 : Fin w.length → ℕ)) (1 : k) * posMonomial k w b =
      single ((0 : Fin w.length → ℕ), μ, b) 1 := by
  simp [posMonomial, AddMonoidAlgebra.single_mul_single]

/-- The positive monomials lie in every subalgebra with the coordinates of their support. -/
theorem posMonomial_mem
    (A : Subalgebra k (AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))))
    {b : Fin w.length → ℕ} (h : ∀ r, b r ≠ 0 → rootCoordinate k w (.inl r) ∈ A) :
    posMonomial k w b ∈ A := by
  let M : AddSubmonoid (Fin w.length → ℕ) :=
    { carrier := {b | posMonomial k w b ∈ A}
      zero_mem' := by rw [Set.mem_ofPred_eq, posMonomial_zero]; exact one_mem A
      add_mem' := fun {b b'} hb hb' => by
        rw [Set.mem_ofPred_eq, posMonomial_add]; exact mul_mem hb hb' }
  show b ∈ M
  rw [← Finset.univ_sum_single b]
  refine sum_mem fun r _ => ?_
  rcases eq_or_ne (b r) 0 with h0 | h0
  · rw [h0, Pi.single_zero]; exact M.zero_mem
  · rw [← mul_one (b r), ← smul_eq_mul, Pi.single_smul]
    exact M.nsmul_mem (show posMonomial k w (Pi.single r 1) ∈ A from h r h0) _

/-- The subalgebra of the positive coordinates is spanned by the positive monomials. -/
theorem mem_adjoin_posCoordinate_iff
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))} :
    f ∈ Algebra.adjoin k (Set.range fun r => rootCoordinate k w (.inl r)) ↔
      f ∈ Submodule.span k (Set.range (posMonomial k w)) := by
  constructor
  · intro hf
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      exact Submodule.subset_span ⟨_, posMonomial_single_one r⟩
    | algebraMap c =>
      rw [Algebra.algebraMap_eq_smul_one, ← posMonomial_zero]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy =>
      have h := Submodule.mul_mem_mul hx hy
      rw [Submodule.span_mul_span] at h
      refine (Submodule.span_le.2 ?_) h
      rintro _ ⟨_, ⟨b, rfl⟩, _, ⟨b', rfl⟩, rfl⟩
      exact Submodule.subset_span ⟨b + b', posMonomial_add b b'⟩
  · intro hf
    refine (Submodule.span_le.2 ?_ :
      _ ≤ Subalgebra.toSubmodule (Algebra.adjoin k _)) hf
    rintro _ ⟨b, rfl⟩
    exact posMonomial_mem _ fun r _ => Algebra.subset_adjoin ⟨r, rfl⟩

variable (C w) in
/-- The degree of `x^b`. -/
def posWeight : (Fin w.length → ℕ) →+ (I →₀ ℤ) where
  toFun b := ∑ r, b r • C.wordRoot w r
  map_zero' := by simp
  map_add' b b' := by simp [add_smul, Finset.sum_add_distrib]

theorem posWeight_single (r : Fin w.length) (n : ℕ) :
    posWeight C w (Pi.single r n) = n • C.wordRoot w r := by
  show ∑ s, (Pi.single r n : Fin w.length → ℕ) s • C.wordRoot w s = _
  rw [Finset.sum_eq_single r (fun s _ hs => by rw [Pi.single_eq_of_ne hs, zero_smul]) (by simp),
    Pi.single_eq_same]

variable (k C w) in
/-- The span of the positive monomials of degree `δ`. -/
def posDegree (δ : I →₀ ℤ) :
    Submodule k (AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :=
  Submodule.span k (posMonomial k w '' {b | posWeight C w b = δ})

theorem posMonomial_mem_posDegree (b : Fin w.length → ℕ) :
    posMonomial k w b ∈ posDegree k C w (posWeight C w b) :=
  Submodule.subset_span ⟨b, rfl, rfl⟩

theorem posDegree_le_span (δ : I →₀ ℤ) :
    posDegree k C w δ ≤ Submodule.span k (Set.range (posMonomial k w)) :=
  Submodule.span_mono (Set.image_subset_range _ _)

/-- A positive element of the degree of a positive root, split off the coordinate of that root. -/
theorem exists_sub_smul_mem_span_lower (hw : C.IsReducedWord w) (r : Fin w.length)
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hf : f ∈ posDegree k C w (C.wordRoot w r)) :
    ∃ c : k, f - c • rootCoordinate k w (.inl r) ∈ Submodule.span k (posMonomial k w ''
      {b | posWeight C w b = C.wordRoot w r ∧
        ∀ s, b s ≠ 0 → C.wordRoot w s < C.wordRoot w r}) := by
  induction hf using Submodule.span_induction with
  | zero => exact ⟨0, by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨c, hc⟩ := hf
    obtain ⟨c', hc'⟩ := hg
    refine ⟨c + c', ?_⟩
    rw [add_smul, add_sub_add_comm]
    exact add_mem hc hc'
  | smul a f _ hf =>
    obtain ⟨c, hc⟩ := hf
    refine ⟨a * c, ?_⟩
    rw [mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ _ hc
  | mem f hf =>
    obtain ⟨b, hb, rfl⟩ := hf
    by_cases hlow : ∀ s, b s ≠ 0 → C.wordRoot w s < C.wordRoot w r
    · refine ⟨0, ?_⟩
      rw [zero_smul, sub_zero]
      exact Submodule.subset_span ⟨b, ⟨hb, hlow⟩, rfl⟩
    · push Not at hlow
      obtain ⟨s, hs, hlt⟩ := hlow
      have hle : ∀ t, C.wordRoot w t ≤ b t • C.wordRoot w t ∨ b t = 0 := fun t => by
        rcases eq_or_ne (b t) 0 with h | h
        · exact Or.inr h
        · refine Or.inl ?_
          nth_rw 1 [← one_smul ℕ (C.wordRoot w t)]
          exact nsmul_le_nsmul_left (hw.wordRoot_nonneg C t) (Nat.one_le_iff_ne_zero.2 h)
      have hsplit : b = Pi.single s (b s) + Function.update b s 0 := by
        funext t
        rcases eq_or_ne t s with rfl | h
        · simp
        · simp [h]
      have hrest : 0 ≤ posWeight C w (Function.update b s 0) :=
        Finset.sum_nonneg fun t _ => nsmul_nonneg (hw.wordRoot_nonneg C t) _
      have hsum : C.wordRoot w r = b s • C.wordRoot w s + posWeight C w (Function.update b s 0) := by
        rw [← hb, ← posWeight_single, ← map_add, ← hsplit]
      have h1 : C.wordRoot w s ≤ C.wordRoot w r :=
        ((hle s).resolve_right hs).trans (hsum ▸ le_add_of_nonneg_right hrest)
      obtain rfl := hw.wordRoot_injective C (h1.eq_of_not_lt hlt)
      have hb1 : b = Pi.single s 1 := by
        funext t
        have h2 : posWeight C w (b - Pi.single s 1) = 0 := by
          have e : b = Pi.single s 1 + (b - Pi.single s 1) := by
            funext t
            rcases eq_or_ne t s with rfl | h
            · simp; omega
            · simp [h]
          have h3 := congrArg (posWeight C w) e
          rw [map_add, posWeight_single, one_smul, hb, left_eq_add] at h3
          exact h3
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
          (f := fun u => (b - Pi.single s 1 : Fin w.length → ℕ) u • C.wordRoot w u) fun u _ =>
          nsmul_nonneg (hw.wordRoot_nonneg C u) _).1 h2 t (Finset.mem_univ t)
        have h5 : (b - Pi.single s 1 : Fin w.length → ℕ) t = 0 := by
          by_contra hne
          obtain ⟨i, hi⟩ := Finsupp.ne_iff.1 (C.wordRoot_ne_zero w t)
          have := DFunLike.congr_fun h4 i
          simp at this
          exact hi (this.resolve_left (by simpa [Pi.sub_apply] using hne))
        rcases eq_or_ne t s with rfl | h
        · simp at h5 ⊢; omega
        · simpa [h] using h5
      exact ⟨1, by rw [one_smul, hb1, posMonomial_single_one, sub_self]; exact zero_mem _⟩

/-- The degree of a root of a simple position. -/
theorem eq_single_of_posWeight_eq_single {b : Fin w.length → ℕ} (hw : C.IsReducedWord w) {i : I}
    {r : Fin w.length} (hr : C.wordRoot w r = Finsupp.single i 1)
    (hb : posWeight C w b = Finsupp.single i 1) : b = Pi.single r 1 := by
  obtain ⟨s, hs⟩ : ∃ s, b s ≠ 0 := by
    by_contra h
    push Not at h
    have : b = 0 := funext h
    rw [this, map_zero] at hb
    simpa using DFunLike.congr_fun hb i
  have hge : C.wordRoot w s ≤ Finsupp.single i 1 := by
    rw [← hb]
    refine le_trans ?_ (Finset.single_le_sum (fun t _ =>
      nsmul_nonneg (hw.wordRoot_nonneg C t) (b t)) (Finset.mem_univ s))
    nth_rw 1 [← one_smul ℕ (C.wordRoot w s)]
    exact nsmul_le_nsmul_left (hw.wordRoot_nonneg C s) (Nat.one_le_iff_ne_zero.2 hs)
  have hkey : ∀ t, C.wordRoot w t ≤ Finsupp.single i 1 → t = r := fun t ht => by
    refine hw.wordRoot_injective C ?_
    rw [hr]
    refine le_antisymm ht fun j => ?_
    have h0 := hw.wordRoot_nonneg C t
    rcases eq_or_ne j i with rfl | hj
    · rw [Finsupp.single_eq_same]
      by_contra hlt
      refine C.wordRoot_ne_zero w t (Finsupp.ext fun m => ?_)
      have h1 : C.wordRoot w t m ≤ Finsupp.single j (1 : ℤ) m := ht m
      have h2 : 0 ≤ C.wordRoot w t m := h0 m
      rcases eq_or_ne m j with rfl | hm
      · rw [Finsupp.coe_zero, Pi.zero_apply]
        omega
      · rw [Finsupp.single_eq_of_ne hm] at h1
        rw [Finsupp.coe_zero, Pi.zero_apply]
        omega
    · rw [Finsupp.single_eq_of_ne hj]
      exact h0 j
  funext t
  rcases eq_or_ne t r with heq | ht
  · have hsr := hkey s hge
    have h1 : b r • C.wordRoot w r ≤ Finsupp.single i 1 := hb ▸ Finset.single_le_sum
      (fun u _ => nsmul_nonneg (hw.wordRoot_nonneg C u) (b u)) (Finset.mem_univ r)
    have h2 := h1 i
    rw [hr, Finsupp.smul_apply, Finsupp.single_eq_same, nsmul_eq_mul, mul_one] at h2
    rw [heq, Pi.single_eq_same]
    rw [hsr] at hs
    omega
  · rw [Pi.single_eq_of_ne ht]
    by_contra h
    refine ht (hkey t ?_)
    rw [← hb]
    refine le_trans ?_ (Finset.single_le_sum (fun u _ =>
      nsmul_nonneg (hw.wordRoot_nonneg C u) (b u)) (Finset.mem_univ t))
    nth_rw 1 [← one_smul ℕ (C.wordRoot w t)]
    exact nsmul_le_nsmul_left (hw.wordRoot_nonneg C t) (Nat.one_le_iff_ne_zero.2 h)

end Monomial

variable [Fintype I] [DecidableEq I] [CharZero k] {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType)
  (hl : 1 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
  (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)

/-- The inclusion of the coordinate ring of `Z₀` into `U_ζ`. -/
def lCenterHom : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[k]
    deConciniKacSpecialization k C ζ :=
  (deConciniKacSpecialization.lCenter k C ζ w l).val.comp
    (lCenterEquiv hC hl hodd hd hζ hw).toAlgHom

include hC hl hodd hd hζ hw

omit [CharZero k] in
theorem lCenterHom_apply
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lCenterHom hC hl hodd hd hζ hw f = (lCenterEquiv hC hl hodd hd hζ hw f :
      deConciniKacSpecialization k C ζ) :=
  rfl

omit [CharZero k] in
theorem lCenterHom_injective : Function.Injective (lCenterHom hC hl hodd hd hζ hw) :=
  Subtype.val_injective.comp (lCenterEquiv hC hl hodd hd hζ hw).injective

omit [CharZero k] in
theorem lCenterHom_mem_center
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lCenterHom hC hl hodd hd hζ hw f ∈
      Subalgebra.center k (deConciniKacSpecialization k C ζ) :=
  coe_lCenterEquiv_mem_center hC hl hodd hd hζ hw f

omit [CharZero k] in
theorem range_lCenterHom :
    (lCenterHom hC hl hodd hd hζ hw).range = deConciniKacSpecialization.lCenter k C ζ w l := by
  refine le_antisymm ?_ fun z hz => ⟨(lCenterEquiv hC hl hodd hd hζ hw).symm ⟨z, hz⟩, ?_⟩
  · rintro _ ⟨f, rfl⟩
    exact (lCenterEquiv hC hl hodd hd hζ hw f).2
  · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, lCenterHom_apply, AlgEquiv.apply_symm_apply]

theorem lCenterHom_bracket
    (f g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lCenterHom hC hl hodd hd hζ hw ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      centreBracket (lCenterHom hC hl hodd hd hζ hw f) (lCenterHom hC hl hodd hd hζ hw g) :=
  coe_lCenterEquiv_bracket hC hl hodd hd hζ hw f g

omit [CharZero k] in
/-- **The positive monomials span the preimage of the positive part.** -/
theorem lCenterHom_mem_specPos_iff
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))} :
    lCenterHom hC hl hodd hd hζ hw f ∈ specPos k C ζ ↔
      f ∈ Submodule.span k (Set.range (posMonomial k w)) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  have hmap : (Algebra.adjoin k (Set.range fun r => rootCoordinate k w (.inl r))).map
      (lCenterHom hC hl hodd hd hζ hw) = Algebra.adjoin k
        (Set.range fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ l) := by
    rw [AlgHom.map_adjoin, ← Set.range_comp]
    congr 2
    funext r
    exact coe_lCenterEquiv_pos hC hl hodd hd hζ hw r
  constructor
  · intro h
    have h1 := mem_adjoin_posRootVector_pow hC hl hodd hd hζ hw
      (lCenterHom_mem_center hC hl hodd hd hζ hw f) h
    rw [← hmap] at h1
    obtain ⟨g, hg, e⟩ := Subalgebra.mem_map.1 h1
    obtain rfl := lCenterHom_injective hC hl hodd hd hζ hw e
    exact mem_adjoin_posCoordinate_iff.1 hg
  · intro h
    have h1 : lCenterHom hC hl hodd hd hζ hw f ∈ Algebra.adjoin k
        (Set.range fun r => deConciniKacSpecialization.posRootVector k C ζ w r ^ l) := by
      rw [← hmap]
      exact Subalgebra.mem_map.2 ⟨f, mem_adjoin_posCoordinate_iff.2 h, rfl⟩
    refine Algebra.adjoin_le ?_ h1
    rintro _ ⟨r, rfl⟩
    exact pow_mem (posRootVector_mem_adjoin_E hC hgood hw.1 r) l

/-- **The positive monomials are eigenvectors of the brackets with the torus.** -/
theorem bracket_posMonomial_torus (b : Fin w.length → ℕ) (ν : I →₀ ℤ) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket (posMonomial k w b) (single (0, ν, 0) 1) =
      torusEigenvalue k C ζ l (posWeight C w b) ν •
        (posMonomial k w b * single (0, ν, 0) 1) := by
  set P := lCenterBracket hC hl hodd hd hζ hw
  let M : AddSubmonoid (Fin w.length → ℕ) :=
    { carrier := {b | P.bracket (posMonomial k w b) (single (0, ν, 0) 1) =
        torusEigenvalue k C ζ l (posWeight C w b) ν • (posMonomial k w b * single (0, ν, 0) 1)}
      zero_mem' := by
        have h := P.bracket_skew_and_leibniz.2 1 1 (single (0, ν, 0) 1)
        rw [mul_one, one_mul, left_eq_add] at h
        show P.bracket (posMonomial k w 0) _ = _
        rw [posMonomial_zero, h, map_zero]
        simp [torusEigenvalue]
      add_mem' := fun {b b'} (hb : _ = _) (hb' : _ = _) => by
        show P.bracket (posMonomial k w (b + b')) _ = _
        rw [posMonomial_add, P.bracket_skew_and_leibniz.2, hb, hb', map_add, torusEigenvalue_add,
          add_smul, mul_smul_comm, mul_smul_comm, add_comm, mul_assoc,
          mul_left_comm (posMonomial k w b')] }
  show b ∈ M
  rw [← Finset.univ_sum_single b]
  refine sum_mem fun r _ => ?_
  rw [← mul_one (b r), ← smul_eq_mul, Pi.single_smul]
  refine M.nsmul_mem ?_ _
  show P.bracket (posMonomial k w (Pi.single r 1)) _ = _
  rw [posMonomial_single_one, posWeight_single, one_smul,
    bracket_rootCoordinate_torus hC hl hodd hd hζ hw]
  rfl

omit [Fintype I] [DecidableEq I] [CharZero k] hC hl hodd hd hζ in
/-- A nonzero degree has a nonzero eigenvalue. -/
theorem exists_torusEigenvalue_ne_zero [CharZero k] (hl0 : l ≠ 0) {δ : I →₀ ℤ} (hδ : δ ≠ 0) :
    ∃ ν, torusEigenvalue k C ζ l δ ν ≠ 0 := by
  obtain ⟨ν, hν⟩ := exists_latticeForm_ne_zero C hw hδ
  refine ⟨ν, mul_ne_zero (neg_ne_zero.2 (Int.cast_ne_zero.2 (mul_ne_zero ?_ hν))) (Units.ne_zero _)⟩
  simp [hl0]

/-- **The eigenvalue determines the degree of a positive element.** -/
theorem mem_posDegree_of_bracket_torus
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hf : f ∈ Submodule.span k (Set.range (posMonomial k w))) {δ : I →₀ ℤ}
    (h : ∀ ν, (lCenterBracket hC hl hodd hd hζ hw).bracket f (single (0, ν, 0) 1) =
      torusEigenvalue k C ζ l δ ν • (f * single (0, ν, 0) 1)) :
    f ∈ posDegree k C w δ := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hf
  refine Submodule.sum_mem _ fun b hb => Submodule.smul_mem _ _ ?_
  rcases eq_or_ne (posWeight C w b) δ with rfl | hne
  · exact posMonomial_mem_posDegree b
  exfalso
  obtain ⟨ν, hν⟩ := exists_torusEigenvalue_ne_zero (k := k) (ζ := ζ) hw (l := l) (by omega)
    (sub_ne_zero.2 hne)
  have e : ∀ b : Fin w.length → ℕ, posMonomial k w b * single (0, ν, 0) 1 =
      single ((0 : Fin w.length → ℕ), ν, b) (1 : k) := fun b => by
    rw [mul_comm, single_torus_mul_posMonomial]
  have h2 := congrArg (fun g => g.coeff ((0 : Fin w.length → ℕ), ν, b)) (h ν)
  simp only [Finsupp.sum, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    bracket_posMonomial_torus hC hl hodd hd hζ hw, Finset.smul_sum, Finset.sum_mul,
    smul_mul_assoc, e, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply, AddMonoidAlgebra.coeff_single,
    Finsupp.single_apply, Prod.mk.injEq, true_and, smul_eq_mul, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', if_pos hb] at h2
  have hsub : torusEigenvalue k C ζ l (posWeight C w b - δ) ν =
      torusEigenvalue k C ζ l (posWeight C w b) ν - torusEigenvalue k C ζ l δ ν := by
    rw [eq_sub_iff_add_eq, ← torusEigenvalue_add, sub_add_cancel]
  refine hν (hsub.trans ?_)
  have hc : c b ≠ 0 := Finsupp.mem_support_iff.1 hb
  exact (mul_eq_zero.1 (show c b * (_ - _) = 0 by rw [mul_sub, h2]; ring)).resolve_left hc

/-- The degree of a positive element is its eigenvalue. -/
theorem bracket_torus_of_mem_posDegree {δ : I →₀ ℤ}
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hf : f ∈ posDegree k C w δ) (ν : I →₀ ℤ) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket f (single (0, ν, 0) 1) =
      torusEigenvalue k C ζ l δ ν • (f * single (0, ν, 0) 1) := by
  induction hf using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨b, rfl, rfl⟩ := hx
    exact bracket_posMonomial_torus hC hl hodd hd hζ hw b ν
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_mul, smul_add]
  | smul a x _ hx => rw [map_smul, LinearMap.smul_apply, hx, smul_mul_assoc, smul_comm]

/-- Degrees add under the bracket. -/
theorem bracket_bracket_torus {δ δ' : I →₀ ℤ}
    {f g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hf : ∀ ν, (lCenterBracket hC hl hodd hd hζ hw).bracket f (single (0, ν, 0) 1) =
      torusEigenvalue k C ζ l δ ν • (f * single (0, ν, 0) 1))
    (hg : ∀ ν, (lCenterBracket hC hl hodd hd hζ hw).bracket g (single (0, ν, 0) 1) =
      torusEigenvalue k C ζ l δ' ν • (g * single (0, ν, 0) 1)) (ν : I →₀ ℤ) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket
        ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) (single (0, ν, 0) 1) =
      torusEigenvalue k C ζ l (δ + δ') ν •
        ((lCenterBracket hC hl hodd hd hζ hw).bracket f g * single (0, ν, 0) 1) := by
  set P := lCenterBracket hC hl hodd hd hζ hw
  have hj := P.jacobi f g (single (0, ν, 0) 1)
  rw [hg, hf, map_smul, map_smul, P.leibniz, P.leibniz, hf, hg,
    P.bracket_skew_and_leibniz.1 f g] at hj
  rw [← sub_eq_iff_eq_add] at hj
  rw [← hj, torusEigenvalue_add]
  simp only [Algebra.smul_def, map_add]
  ring

/-- **`E_i ^ l` is a multiple of the coordinate of `α_i`.** -/
theorem exists_E_pow_eq_smul {i : I} {r : Fin w.length}
    (hr : C.wordRoot w r = Finsupp.single i 1) :
    ∃ c : k, c ≠ 0 ∧ deConciniKacSpecialization.E k C ζ i ^ l =
      c • lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl r)) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  obtain ⟨hE, -⟩ := generator_pow_mem_lCenter hC hl hodd hd hζ hw i
  rw [← range_lCenterHom hC hl hodd hd hζ hw] at hE
  obtain ⟨f, hf⟩ := hE
  change lCenterHom hC hl hodd hd hζ hw f = _ at hf
  have hpos : f ∈ Submodule.span k (Set.range (posMonomial k w)) :=
    (lCenterHom_mem_specPos_iff hC hl hodd hd hζ hw).1
      (hf ▸ pow_mem (show deConciniKacSpecialization.E k C ζ i ∈
        specPos k C ζ from Algebra.subset_adjoin (Set.mem_range_self i)) l)
  have hne : deConciniKacSpecialization.E k C ζ i ^ l ≠ 0 := by
    obtain ⟨u, hu⟩ := CartanDatum.IsLongestWord.exists_isLongestWord_cons C hw i
    have e := specMonomial_single_pos hC hgood hu ⟨0, Nat.succ_pos _⟩ l
    rw [(specRootVector_eq_foldr hgood hC _ _).1] at e
    exact fun h => (linearIndependent_specMonomial hC hgood hu).ne_zero _ (e.trans h)
  have hdeg : f ∈ posDegree k C w (Finsupp.single i 1) := by
    refine mem_posDegree_of_bracket_torus hC hl hodd hd hζ hw hpos fun ν =>
      lCenterHom_injective hC hl hodd hd hζ hw ?_
    have hc := lCenterHom_mem_center hC hl hodd hd hζ hw f
    have hK := lCenterHom_mem_center hC hl hodd hd hζ hw (single (0, ν, 0) 1)
    rw [lCenterHom_bracket, map_smul, map_mul]
    rw [lCenterHom_apply hC hl hodd hd hζ hw (single _ _), coe_lCenterEquiv_torus,
      ← dckLocalMk_localK] at hK ⊢
    rw [hf, ← dckLocalMk_localE, ← map_pow] at hc ⊢
    rw [centreBracket_mk hc hK, map_pow, dckLocalMk_localE, dckLocalMk_localK,
      dckPoisson_E_pow_K i l _ (by
        rw [zpow_mul, zpow_natCast, (IsPrimitiveRoot.coe_units_iff.1 hζ).pow_eq_one, one_zpow])]
    congr 3
    rw [rootLattice_pairing_eq, map_zsmul, smul_eq_mul, C.latticeForm_comm,
      C.latticeForm_single_right]
    push_cast
    ring
  obtain ⟨c, hc⟩ : ∃ c : k, f = c • rootCoordinate k w (.inl r) := by
    have h : f ∈ Submodule.span k {rootCoordinate k w (.inl r)} := by
      refine Submodule.span_mono ?_ hdeg
      rintro _ ⟨b, hb, rfl⟩
      rw [eq_single_of_posWeight_eq_single hw.1 hr hb]
      rfl
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨c, hc.symm⟩
  refine ⟨c, fun h0 => hne ?_, ?_⟩
  · rw [← hf, hc, h0, zero_smul, map_zero]
  · rw [← hf, hc, map_smul]

/-- **The bracket with the coordinate of a simple root raises the degree.** -/
theorem bracket_mem_posDegree {i : I} {r : Fin w.length}
    (hr : C.wordRoot w r = Finsupp.single i 1) {δ : I →₀ ℤ}
    {f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    (hf : f ∈ posDegree k C w δ) :
    (lCenterBracket hC hl hodd hd hζ hw).bracket (rootCoordinate k w (.inl r)) f ∈
      posDegree k C w (Finsupp.single i 1 + δ) := by
  have hgood := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  refine mem_posDegree_of_bracket_torus hC hl hodd hd hζ hw ?_
    (bracket_bracket_torus hC hl hodd hd hζ hw (fun ν => ?_)
      fun ν => bracket_torus_of_mem_posDegree hC hl hodd hd hζ hw hf ν)
  · obtain ⟨c, hc, e⟩ := exists_E_pow_eq_smul hC hl hodd hd hζ hw hr
    rw [← lCenterHom_mem_specPos_iff hC hl hodd hd hζ hw, lCenterHom_bracket]
    have hx : lCenterHom hC hl hodd hd hζ hw (rootCoordinate k w (.inl r)) =
        dckLocalMk k C ζ (c⁻¹ • localE C ζ i ^ l) := by
      rw [map_smul, map_pow, dckLocalMk_localE, e, inv_smul_smul₀ hc]
    have hxc := lCenterHom_mem_center hC hl hodd hd hζ hw (rootCoordinate k w (.inl r))
    rw [hx] at hxc ⊢
    rw [centreBracket_eq_dckAd hxc (lCenterHom_mem_center hC hl hodd hd hζ hw f)]
    refine dckAd_mem_specPos hgood hxc ?_
      ((lCenterHom_mem_specPos_iff hC hl hodd hd hζ hw).2 (posDegree_le_span δ hf))
    rw [SetLike.val_smul, SubmonoidClass.coe_pow, ← algebraMap_smul (RatFunc k) c⁻¹]
    exact Subalgebra.smul_mem _ (pow_mem (Algebra.subset_adjoin (Set.mem_range_self i)) l) _
  · rw [bracket_rootCoordinate_torus hC hl hodd hd hζ hw, rootCoordinateWeight, hr]
    rfl

omit [Fintype I] [DecidableEq I] [CharZero k] hC hl hodd hd hζ hw in
variable (k w) in
/-- The Chevalley involution in coordinates: `x ↔ y`, `c ↦ c⁻¹`. -/
def coordinateSwap : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ≃ₐ[k]
    AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) :=
  AddMonoidAlgebra.domCongr k k
    { toFun := fun s => (s.2.2, -s.2.1, s.1)
      invFun := fun s => (s.2.2, -s.2.1, s.1)
      left_inv := fun s => by simp
      right_inv := fun s => by simp
      map_add' := fun s t => by simp [add_comm (-t.2.1)] }

omit [Fintype I] [DecidableEq I] [CharZero k] hC hl hodd hd hζ hw in
theorem coordinateSwap_single (a b : Fin w.length → ℕ) (μ : I →₀ ℤ) (c : k) :
    coordinateSwap k w (single (a, μ, b) c) = single (b, -μ, a) c := by
  simp [coordinateSwap]

omit [CharZero k] in
/-- **`coordinateSwap` is the Chevalley involution.** -/
theorem lCenterHom_coordinateSwap
    (f : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    lCenterHom hC hl hodd hd hζ hw (coordinateSwap k w f) =
      chevalleySpec k C ζ (lCenterHom hC hl hodd hd hζ hw f) := by
  let A := AlgHom.equalizer ((lCenterHom hC hl hodd hd hζ hw).comp (coordinateSwap k w).toAlgHom)
    ((chevalleySpec k C ζ).comp (lCenterHom hC hl hodd hd hζ hw))
  have hinv := fun z => DFunLike.congr_fun (chevalleySpec_comp_self (k := k) (C := C) (ζ := ζ)) z
  refine mem_of_coordinates A (fun r => ?_) (fun i => ?_) (fun i => ?_) (fun r => ?_) f
  all_goals
    show lCenterHom hC hl hodd hd hζ hw (coordinateSwap k w _) =
      chevalleySpec k C ζ (lCenterHom hC hl hodd hd hζ hw _)
    rw [coordinateSwap_single, lCenterHom_apply, lCenterHom_apply]
  · rw [neg_zero, coe_lCenterEquiv_pos, coe_lCenterEquiv_neg, map_pow]
    exact congrArg (· ^ l) (hinv _).symm
  · rw [coe_lCenterEquiv_torus, coe_lCenterEquiv_torus, chevalleySpec_K, smul_neg]
  · rw [coe_lCenterEquiv_torus, coe_lCenterEquiv_torus, chevalleySpec_K, smul_neg]
  · rw [neg_zero, coe_lCenterEquiv_pos, coe_lCenterEquiv_neg, map_pow]

/-- The involution commutes with the bracket. -/
theorem coordinateSwap_bracket
    (f g : AddMonoidAlgebra k ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) :
    coordinateSwap k w ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).bracket (coordinateSwap k w f)
        (coordinateSwap k w g) := by
  refine lCenterHom_injective hC hl hodd hd hζ hw ?_
  rw [lCenterHom_coordinateSwap, lCenterHom_bracket, lCenterHom_bracket,
    lCenterHom_coordinateSwap, lCenterHom_coordinateSwap,
    chevalleySpec_centreBracket (lCenterHom_mem_center hC hl hodd hd hζ hw f)
      (lCenterHom_mem_center hC hl hodd hd hζ hw g)]

end Uq

end QuantumGroup
