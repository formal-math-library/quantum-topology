/-
The bigraded pieces of the homology of a complex over F[U,V]/(UV) split it.
-/
import Canon.BorderedKnot.UVComplex
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Homogeneous components

Every element of a free bigraded module over `F[U, V] / (U V)` is in exactly one way a sum of
homogeneous elements, and the differential of a complex respects the components, so that the
homology is the direct sum of its pieces.

## Main results

* `BorderedKnot.BigradedUVComplex.mem_iSup_piece`: homogeneous elements generate.
* `BorderedKnot.BigradedUVComplex.IsComplex.mem_closure_homologyPiece`: every class is a sum of
  homogeneous ones.
* `BorderedKnot.BigradedUVComplex.IsComplex.eq_zero_of_sum_homologyPiece`: in only one way.
-/

namespace BorderedKnot

set_option maxSynthPendingDepth 3

namespace UVRing

/-- The bidegree of `U ^ a V ^ b`. -/
def monomialDegree (a b : ℕ) : ℤ × ℚ := (-2 * (a : ℤ), (b : ℚ) - a)

/-- The ring with each monomial marked by its bidegree. -/
noncomputable def marked : UVRing →+* AddMonoidAlgebra UVRing (ℤ × ℚ) :=
  Ideal.Quotient.lift _ (MvPolynomial.eval₂Hom
      (AddMonoidAlgebra.singleZeroRingHom.comp (algebraMap (ZMod 2) UVRing))
      ![AddMonoidAlgebra.single (monomialDegree 1 0) U,
        AddMonoidAlgebra.single (monomialDegree 0 1) V])
    fun p hp => by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.1 hp
      have h : U * V = 0 := by
        rw [U, V, ← map_mul]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
      simp [AddMonoidAlgebra.single_mul_single, h]

/-- A monomial is marked by its bidegree. -/
theorem marked_monomial (a b : ℕ) :
    marked (U ^ a * V ^ b) = AddMonoidAlgebra.single (monomialDegree a b) (U ^ a * V ^ b) := by
  have hU : marked U = AddMonoidAlgebra.single (monomialDegree 1 0) U := by simp [marked, U]
  have hV : marked V = AddMonoidAlgebra.single (monomialDegree 0 1) V := by simp [marked, V]
  rw [map_mul, map_pow, map_pow, hU, hV, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single]
  congr 1
  simp [monomialDegree]
  constructor <;> ring

/-- The monomials span the ring. -/
theorem mem_span_monomial (r : UVRing) :
    r ∈ Submodule.span (ZMod 2) {x | ∃ a b : ℕ, x = U ^ a * V ^ b} := by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective r
  induction p using MvPolynomial.induction_on with
  | C c =>
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · simp
    · exact Submodule.subset_span ⟨0, 0, by simp⟩
  | add p q hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | mul_X p i hp =>
    rw [map_mul]
    generalize Ideal.Quotient.mk _ p = y at hp ⊢
    induction hp using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      fin_cases i
      · exact Submodule.subset_span ⟨a + 1, b, by simp [U, V]; ring⟩
      · exact Submodule.subset_span ⟨a, b + 1, by simp [U, V]; ring⟩

end UVRing

namespace BigradedUVComplex

variable (C : BigradedUVComplex)

/-- The homogeneous component of bidegree `(d, s)`. -/
noncomputable def component (d : ℤ) (s : ℚ) : (C.Gen →₀ UVRing) →+ (C.Gen →₀ UVRing) where
  toFun v := ∑ g, Finsupp.single g ((UVRing.marked (v g)).coeff (d - C.maslov g, s - C.alexander g))
  map_zero' := by simp
  map_add' v w := by
    simp [Finset.sum_add_distrib]

/-- The component of a homogeneous element is the element or zero. -/
theorem component_of_mem {d e : ℤ} {s t : ℚ} {v : C.Gen →₀ UVRing} (hv : v ∈ C.piece e t) :
    C.component d s v = if e = d ∧ t = s then v else 0 := by
  induction hv using Submodule.span_induction with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add, hu, hw]; split_ifs <;> simp
  | smul c u _ hu =>
    rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
    · simp
    · rw [one_smul, hu]
  | mem u hu =>
    obtain ⟨g, a, b, hM, hA, rfl⟩ := hu
    change (∑ h, Finsupp.single h _) = _
    rw [Finset.sum_eq_single g (fun h _ hh => by simp [Ne.symm hh]) (by simp),
      Finsupp.single_eq_same, UVRing.marked_monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply]
    by_cases hc : e = d ∧ t = s
    · rw [if_pos, if_pos hc]
      obtain ⟨rfl, rfl⟩ := hc
      simp only [UVRing.monomialDegree, Prod.mk.injEq]
      exact ⟨by omega, by linarith⟩
    · rw [if_neg, if_neg hc, Finsupp.single_zero]
      simp only [UVRing.monomialDegree, Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      exact hc ⟨by omega, by linarith⟩

/-- Homogeneous elements generate the module. -/
theorem mem_iSup_piece (v : C.Gen →₀ UVRing) : v ∈ ⨆ p : ℤ × ℚ, C.piece p.1 p.2 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add u w hu hw => exact Submodule.add_mem _ hu hw
  | single g r =>
    induction UVRing.mem_span_monomial r using Submodule.span_induction with
    | zero => simp
    | add x y _ _ hx hy => rw [Finsupp.single_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [← Finsupp.smul_single]; exact Submodule.smul_mem _ c hx
    | mem x hx =>
      obtain ⟨a, b, rfl⟩ := hx
      exact Submodule.mem_iSup_of_mem (C.maslov g - 2 * a, C.alexander g - a + b)
        (Submodule.subset_span ⟨g, a, b, rfl, rfl, rfl⟩)

/-- A component is homogeneous. -/
theorem component_mem (d : ℤ) (s : ℚ) (v : C.Gen →₀ UVRing) :
    C.component d s v ∈ C.piece d s := by
  induction C.mem_iSup_piece v using Submodule.iSup_induction' with
  | zero => simp
  | add u w _ _ hu hw => rw [map_add]; exact Submodule.add_mem _ hu hw
  | mem p u hu =>
    rw [C.component_of_mem hu]
    split_ifs with h
    · rw [← h.1, ← h.2]; exact hu
    · exact Submodule.zero_mem _

variable {C}

/-- The differential of a complex respects the components. -/
theorem IsComplex.differential_component (hC : C.IsComplex) (d : ℤ) (s : ℚ)
    (v : C.Gen →₀ UVRing) :
    C.differential (C.component d s v) = C.component (d - 1) s (C.differential v) := by
  induction C.mem_iSup_piece v using Submodule.iSup_induction' with
  | zero => simp
  | add u w _ _ hu hw => simp only [map_add, hu, hw]
  | mem p u hu =>
    rw [C.component_of_mem hu, C.component_of_mem (hC.2 _ _ u hu)]
    by_cases h : p.1 = d ∧ p.2 = s
    · rw [if_pos h, if_pos ⟨by omega, h.2⟩]
    · rw [if_neg h, if_neg fun h' => h ⟨by omega, h'.2⟩, map_zero]

/-- Every homology class is a sum of homogeneous ones. -/
theorem IsComplex.mem_closure_homologyPiece (hC : C.IsComplex) (x : C.homology) :
    x ∈ AddSubmonoid.closure (⋃ p : ℤ × ℚ, C.homologyPiece p.1 p.2) := by
  classical
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (C.mem_iSup_piece z)
  have hc : ∀ p, f p = C.component p.1 p.2 z := fun p => by
    rw [← hsum, Finsupp.sum, map_sum, Finset.sum_eq_single p]
    · rw [C.component_of_mem (hf p), if_pos ⟨rfl, rfl⟩]
    · intro q _ hq
      rw [C.component_of_mem (hf q), if_neg fun h => hq (Prod.ext h.1 h.2)]
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]
  have hcyc : ∀ p, f p ∈ LinearMap.ker C.differential := fun p => by
    rw [LinearMap.mem_ker, hc, hC.differential_component, LinearMap.mem_ker.1 z.2, map_zero]
  have hz : z = ∑ p ∈ f.support, (⟨f p, hcyc p⟩ : LinearMap.ker C.differential) :=
    Subtype.ext (by rw [AddSubmonoidClass.coe_finsetSum]; exact hsum.symm)
  rw [hz, ← Submodule.mkQ_apply, map_sum]
  exact sum_mem fun p _ => AddSubmonoid.subset_closure
    (Set.mem_iUnion.2 ⟨p, ⟨f p, hcyc p⟩, hf p, rfl⟩)

/-- Homogeneous classes of distinct bidegrees that add up to zero vanish. -/
theorem IsComplex.eq_zero_of_sum_homologyPiece (hC : C.IsComplex) (T : Finset (ℤ × ℚ))
    (x : ℤ × ℚ → C.homology) (hx : ∀ p ∈ T, x p ∈ C.homologyPiece p.1 p.2)
    (hsum : ∑ p ∈ T, x p = 0) : ∀ p ∈ T, x p = 0 := by
  classical
  have hx' : ∀ p ∈ T, ∃ z : LinearMap.ker C.differential,
      (z : C.Gen →₀ UVRing) ∈ C.piece p.1 p.2 ∧ Submodule.Quotient.mk z = x p := hx
  choose z hzp hzx using hx'
  intro q hq
  have h0 : Submodule.Quotient.mk (∑ p ∈ T.attach, z p.1 p.2) = (0 : C.homology) := by
    rw [← hsum, ← Submodule.mkQ_apply, map_sum, ← Finset.sum_attach T x]
    exact Finset.sum_congr rfl fun p _ => hzx p.1 p.2
  obtain ⟨w, hw⟩ := Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h0)
  rw [← hzx q hq]
  refine (Submodule.Quotient.mk_eq_zero _).2 ⟨C.component (q.1 + 1) q.2 w, ?_⟩
  rw [hC.differential_component, hw, Submodule.subtype_apply, AddSubmonoidClass.coe_finsetSum,
    map_sum, Finset.sum_eq_single ⟨q, hq⟩]
  · rw [C.component_of_mem (hzp q hq), if_pos ⟨(add_sub_cancel_right _ _).symm, rfl⟩]
    rfl
  · intro p _ hp
    rw [C.component_of_mem (hzp p.1 p.2), if_neg]
    rintro ⟨h1, h2⟩
    exact hp (Subtype.ext (Prod.ext (h1.trans (add_sub_cancel_right _ _)) h2))
  · simp

end BigradedUVComplex

end BorderedKnot
