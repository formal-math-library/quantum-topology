import Canon.KnotContact.StableTameIsomorphism
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff

/-!
# The grading of the homology of a semifree algebra

When the differential lowers the degree by one, the homogeneous parts of a cycle are cycles, so
the graded pieces `KnotContact.homologyDegree deg d k` span the whole homology algebra.
-/

noncomputable section

namespace NgDGA

open KnotContact Polynomial

variable {R : Type*} [CommRing R] {X : Type*} (deg : X → ℕ)

/-- Multiply a generator of degree `k` by the `k`-th power of a variable. -/
def gradedExpansion : FreeAlgebra R X →ₐ[R] (FreeAlgebra R X)[X] :=
  FreeAlgebra.lift R fun x => monomial (deg x) (FreeAlgebra.ι R x)

/-- The homogeneous part of degree `k`. -/
def degreePart (k : ℕ) : FreeAlgebra R X →ₗ[R] FreeAlgebra R X :=
  ((lcoeff (FreeAlgebra R X) k).restrictScalars R).comp (gradedExpansion deg).toLinearMap

variable {deg}

/-- A homogeneous element is carried to a monomial of its degree. -/
theorem gradedExpansion_of_mem_homog {j : ℕ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg j) :
    gradedExpansion deg p = monomial j p := by
  induction hp using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, rfl, rfl⟩ := hx
    induction u with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, ih]
      simp [gradedExpansion, monomial_mul_monomial]
  | zero => simp
  | add a b _ _ iha ihb => simp [iha, ihb]
  | smul r a _ ih => rw [map_smul, ih, smul_monomial]

/-- The homogeneous part of a homogeneous element. -/
theorem degreePart_of_mem_homog {j : ℕ} {p : FreeAlgebra R X} (hp : p ∈ homog R deg j) (k : ℕ) :
    degreePart deg k p = if j = k then p else 0 := by
  simp [degreePart, gradedExpansion_of_mem_homog hp, coeff_monomial]

/-- Every element is a sum of homogeneous ones. -/
theorem iSup_homog : ⨆ k, homog R deg k = ⊤ := by
  refine eq_top_iff.2 fun p _ => ?_
  have mul_mem : ∀ a b, a ∈ ⨆ k, homog R deg k → b ∈ ⨆ k, homog R deg k →
      a * b ∈ ⨆ k, homog R deg k := by
    intro a b ha hb
    induction ha using Submodule.iSup_induction' with
    | mem i x hx =>
      induction hb using Submodule.iSup_induction' with
      | mem j y hy => exact Submodule.mem_iSup_of_mem _ (mul_mem_homog hx hy)
      | zero => simp
      | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact add_mem hx hy
  induction p using FreeAlgebra.induction with
  | grade0 r => exact Submodule.mem_iSup_of_mem 0 (algebraMap_mem_homog r)
  | grade1 x => exact Submodule.mem_iSup_of_mem _ (ι_mem_homog deg x)
  | mul a b ha hb => exact mul_mem a b (ha trivial) (hb trivial)
  | add a b ha hb => exact add_mem (ha trivial) (hb trivial)

/-- A homogeneous part has its degree. -/
theorem degreePart_mem_homog (k : ℕ) (p : FreeAlgebra R X) :
    degreePart deg k p ∈ homog R deg k := by
  have hp : p ∈ ⨆ j, homog R deg j := by simp [iSup_homog]
  induction hp using Submodule.iSup_induction' with
  | mem j x hx =>
    rw [degreePart_of_mem_homog hx]
    split
    · next h => exact h ▸ hx
    · exact zero_mem _
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

/-- An element is the sum of its homogeneous parts. -/
theorem sum_degreePart (p : FreeAlgebra R X) :
    ((gradedExpansion deg p).sum fun k _ => degreePart deg k p) = p := by
  have h : ∀ q : FreeAlgebra R X, ((gradedExpansion (R := R) deg q).sum fun _ c => c) = q := by
    intro q
    have hq : q ∈ ⨆ j, homog R deg j := by simp [iSup_homog]
    induction hq using Submodule.iSup_induction' with
    | mem j x hx => rw [gradedExpansion_of_mem_homog hx, sum_monomial_index _ _ rfl]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add, sum_add_index _ _ _ (fun _ => rfl) (fun _ _ _ => rfl), hx, hy]
  conv_rhs => rw [← h p]
  simp [Polynomial.sum, degreePart]

/-- A differential that lowers the degree commutes with taking homogeneous parts. -/
theorem signedDer_degreePart {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) (k : ℕ)
    (p : FreeAlgebra R X) :
    signedDer deg d (degreePart deg (k + 1) p) = degreePart deg k (signedDer deg d p) := by
  have hp : p ∈ ⨆ j, homog R deg j := by simp [iSup_homog]
  induction hp using Submodule.iSup_induction' with
  | mem j x hx =>
    rw [degreePart_of_mem_homog hx]
    rcases j with _ | j
    · simp [signedDer_eq_zero_of_mem_homog_zero hd0 hx]
    · rw [degreePart_of_mem_homog (signedDer_mem_homog hd hd0 hx)]
      by_cases h : j = k
      · subst h; simp
      · simp [h]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]

/-- The graded pieces span the homology. -/
theorem iSup_homologyDegree {d : X → FreeAlgebra R X}
    (hd : ∀ x, d x ∈ homog R deg (deg x - 1)) (hd0 : ∀ x, deg x = 0 → d x = 0) :
    ⨆ k, homologyDegree deg d k = ⊤ := by
  refine eq_top_iff.2 fun z _ => ?_
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (Homologous deg d) z
  have hc : ∀ k, signedDer deg d (degreePart deg k (a : FreeAlgebra R X)) = 0 := by
    intro k
    rcases k with _ | k
    · exact signedDer_eq_zero_of_mem_homog_zero hd0 (degreePart_mem_homog 0 _)
    · rw [signedDer_degreePart hd hd0, show signedDer deg d (a : FreeAlgebra R X) = 0 from a.2,
        map_zero]
  have e : a = (gradedExpansion deg (a : FreeAlgebra R X)).support.sum
      fun k => (⟨degreePart deg k (a : FreeAlgebra R X), hc k⟩ : cycles deg d) := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact (sum_degreePart (a : FreeAlgebra R X)).symm
  rw [e, map_sum]
  exact sum_mem fun k _ => Submodule.mem_iSup_of_mem k
    ⟨⟨degreePart deg k (a : FreeAlgebra R X), hc k⟩, degreePart_mem_homog k _, rfl⟩

end NgDGA
