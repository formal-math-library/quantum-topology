/-
Dual bases of the halves of Lusztig's form and of the De Concini–Kac form.
-/
import Canon.Lemmas.QuantumGroup.DCK.DecreasingMonomials
import Canon.Lemmas.QuantumGroup.QuasiRFamily.DividedMonomials
import Canon.Lemmas.StatementNotions.GenusOne.HalfRMatrix
import Canon.Lemmas.StatementNotions.GenusOne.WeightAction

/-!
# The monomials in the root vectors as dual bases

The monomials in the divided powers of the root vectors of a longest word, in Lusztig's form, and
the monomials in the root vectors, in the De Concini–Kac form `U`, are dual bases of the halves, up
to coefficients.

* `StatementNotions.GenusOne.monomialBases`: the `HalfRMatrix` of these bases.
-/

open QuantumGroup

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {w : List I}

/-- The degree of a monomial in the root vectors, with natural coefficients. -/
def monomialDegree (G : ReductiveDatum I Λ) (w : List I) (n : Fin w.length → ℕ) : I →₀ ℕ :=
  (G.cartan.wordWeight w n).mapRange Int.toNat rfl

omit [DecidableEq I] in
/-- The monomials of a degree. -/
theorem setOf_monomialDegree_eq (hw : G.cartan.IsReducedWord w) (ν : I →₀ ℕ) :
    {n | monomialDegree G w n = ν} =
      {n | G.cartan.wordWeight w n = ν.mapRange (↑) Nat.cast_zero} := by
  ext n
  have h0 : 0 ≤ G.cartan.wordWeight w n := by
    rw [CartanDatum.wordWeight_apply]
    exact Finset.sum_nonneg fun r _ =>
      nsmul_nonneg (CartanDatum.IsReducedWord.wordRoot_nonneg _ hw r) _
  simp only [monomialDegree, Set.mem_ofPred_eq, Finsupp.ext_iff, Finsupp.mapRange_apply]
  refine forall_congr' fun i => ?_
  have := h0 i
  simp only [Finsupp.coe_zero, Pi.zero_apply] at this
  omega

/-- Coefficients that are not zero do not change the span of a part of a family. -/
theorem span_image_units_smul {k A ι : Type*} [Field k] [Ring A] [Algebra k A] (c : ι → kˣ)
    (v : ι → A) (s : Set ι) :
    Submodule.span k ((fun n => (c n : k) • v n) '' s) = Submodule.span k (v '' s) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨n, hn, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)
  · rintro _ ⟨n, hn, rfl⟩
    have h := Submodule.smul_mem (Submodule.span k ((fun n => (c n : k) • v n) '' s))
      (((c n)⁻¹ : kˣ) : k) (Submodule.subset_span ⟨n, hn, rfl⟩)
    rwa [smul_smul, Units.inv_mul, one_smul] at h

omit [Fintype I] [DecidableEq I] in
/-- The products of some elements of an algebra, in a degree, and those of their images. -/
theorem map_span_words {A B : Type*} [Ring A] [Algebra ℂ A] [Ring B] [Algebra ℂ B] (φ : A →ₐ[ℂ] B)
    {a : I → A} {b : I → B} (h : ∀ i, φ (a i) = b i) (ν : I →₀ ℕ) :
    (Submodule.span ℂ {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
      (l.map a).prod = u}).map φ.toLinearMap =
    Submodule.span ℂ {u | ∃ l : List I, (l.map fun i => Finsupp.single i 1).sum = ν ∧
      (l.map b).prod = u} := by
  rw [Submodule.map_span]
  congr 1
  ext u
  constructor
  · rintro ⟨_, ⟨l, hl, rfl⟩, rfl⟩
    refine ⟨l, hl, ?_⟩
    simp [map_list_prod, h, Function.comp_def]
  · rintro ⟨l, hl, rfl⟩
    refine ⟨_, ⟨l, hl, rfl⟩, ?_⟩
    simp [map_list_prod, h, Function.comp_def]

private theorem isGoodValue (hq : G.IsFrobeniusOrder q) : Uq.IsGoodValue G.cartan q :=
  Uq.isGoodValue_of_isPrimitiveRoot G.isFiniteType hq.one_lt hq.odd hq.coprime
    (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q))

private theorem mem_center_of_span_eq {A ι : Type*} [Semiring A] [Algebra ℂ A] {e : ι → A}
    {s : Set ι} {S : Subalgebra ℂ A}
    (h : Submodule.span ℂ (e '' s) = Subalgebra.toSubmodule (S ⊓ Subalgebra.center ℂ A)) :
    ∀ n ∈ s, e n ∈ Subalgebra.center ℂ A := by
  intro n hn
  have hx : e n ∈ Submodule.span ℂ (e '' s) := Submodule.subset_span ⟨n, hn, rfl⟩
  rw [h, Subalgebra.mem_toSubmodule, Algebra.mem_inf] at hx
  exact hx.2

/-- **The monomials in the root vectors** are dual bases of the halves of Lusztig's form and of `U`,
up to the coefficients `c n`. -/
def monomialBases (hq : G.IsFrobeniusOrder q) (hw : G.cartan.IsLongestWord w)
    (c : (Fin w.length → ℕ) → ℂˣ) : HalfRMatrix G q where
  ι := Fin w.length → ℕ
  deg := monomialDegree G w
  finite_deg ν := by
    rw [setOf_monomialDegree_eq hw.1]
    exact hw.1.finite_setOf_sum_smul_wordRoot_eq G.cartan _
  raise n := (c n : ℂ) • RestrictedUq.dividedE G.isFiniteType hw q n
  lower n := (c n : ℂ) • RestrictedUq.dividedF G.isFiniteType hw q n
  e n := Uq.latticeSpecialization.ofRootLattice G.weightDatum (Uq.specE G.cartan q w n)
  f n := Uq.latticeSpecialization.ofRootLattice G.weightDatum (Uq.specF G.cartan q w n)
  linearIndependent := Uq.linearIndependent_specF_mul_K_mul_specE G.isFiniteType hw
    (isGoodValue hq) G.weightDatum (injective_rootSum_weightDatum G)
  span_e ν := by
    rw [setOf_monomialDegree_eq hw.1, ← map_span_words
      (Uq.latticeSpecialization.ofRootLattice G.weightDatum)
      Uq.latticeSpecialization.ofRootLattice_E,
      ← Uq.span_specE G.isFiniteType hw (isGoodValue hq), Submodule.map_span, Set.image_image]
    rfl
  span_f ν := by
    rw [setOf_monomialDegree_eq hw.1, ← map_span_words
      (Uq.latticeSpecialization.ofRootLattice G.weightDatum)
      Uq.latticeSpecialization.ofRootLattice_F,
      ← Uq.span_specF G.isFiniteType hw (isGoodValue hq), Submodule.map_span, Set.image_image]
    rfl
  span_raise ν := by
    rw [setOf_monomialDegree_eq hw.1]
    exact (span_image_units_smul c _ _).trans (RestrictedUq.span_dividedE G.isFiniteType hw ν)
  span_lower ν := by
    rw [setOf_monomialDegree_eq hw.1]
    exact (span_image_units_smul c _ _).trans (RestrictedUq.span_dividedF G.isFiniteType hw ν)
  powers := {n | ∀ r, orderOf q ∣ n r}
  e_mem_center := mem_center_of_span_eq <|
    Uq.span_specE_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) G.weightDatum
      (injective_rootSum_weightDatum G)
  f_mem_center := mem_center_of_span_eq <|
    Uq.span_specF_powers G.isFiniteType hw hq.one_lt hq.odd hq.coprime
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)) G.weightDatum
      (injective_rootSum_weightDatum G)
  map_raise_eq_zero ψ hψ n hn := by
    obtain ⟨r, hr⟩ := not_forall.1 hn
    rw [map_smul, RestrictedUq.map_dividedE_eq_zero G.isFiniteType hw ψ hψ hr, smul_zero]
  map_lower_eq_zero ψ hψ n hn := by
    obtain ⟨r, hr⟩ := not_forall.1 hn
    rw [map_smul, RestrictedUq.map_dividedF_eq_zero G.isFiniteType hw ψ hψ hr, smul_zero]

end StatementNotions.GenusOne

end
