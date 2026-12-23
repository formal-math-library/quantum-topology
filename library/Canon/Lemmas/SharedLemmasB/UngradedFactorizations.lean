/-
Graded factorizations without their grading, and the factorization of an arc.
-/
import Canon.Algebra.Homology.MatrixFactorization.ArcFactorization
import Canon.KhovanovRozansky.Resolution
import Canon.Lemmas.Checks.MatrixFactorization.HomPairs

/-!
# Graded factorizations without their grading

A graded factorization over a polynomial ring has a homogeneous basis with parities.  The elements
of one parity span a module, and the differential goes from one of the two modules to the other and
back.  So the factorization is a pair of maps whose composites are multiplication by the potential,
as for factorizations over any commutative ring.  The two factorizations of an arc agree.

## Main definitions

* `SharedLemmasB.ungraded M`: the pair of maps between the parts of parity `0` and `1`.

## Main results

* `SharedLemmasB.ungradedArc`: the two factorizations of an arc are isomorphic.
-/

open CategoryTheory Checks.GradedHoms MatrixFactorization MvPolynomial

noncomputable section

namespace SharedLemmasB

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ} {wt : ι → ℤ}
  (M : MatrixFactorization.GradedFactorization ι n w wt)

/-- The factorization without its grading. -/
def ungraded : Duplex (MvPolynomial ι ℚ) w where
  X₀ := ModuleCat.of _ (part M 0)
  X₁ := ModuleCat.of _ (part M 1)
  d₀ := M.d.restrict fun _ => d_mem_part
  d₁ := M.d.restrict fun _ => d_mem_part
  d₁_comp_d₀ := LinearMap.ext fun m => Subtype.ext (M.d_sq m.1)
  d₀_comp_d₁ := LinearMap.ext fun m => Subtype.ext (M.d_sq m.1)

/-- The elements of one parity of the factorization of an arc. -/
theorem mem_part_arc_iff {i j : ι} {k : Fin 2} {m : Fin 2 → MvPolynomial ι ℚ} :
    m ∈ part (KhovanovRozansky.arcFactorizationB n i j) k ↔ ∀ l, l ≠ k → m l = 0 := by
  have h : ∀ l : Fin 2, (if l = 0 then (0 : ZMod 2) else 1) = l := fun l => by
    fin_cases l <;> rfl
  exact mem_part_iff.trans
    (forall_congr' fun l => imp_congr (not_congr (iff_of_eq (congrArg (· = k) (h l)))) Iff.rfl)

/-- The differential of the factorization of an arc. -/
theorem d_arc (i j : ι) (m : Fin 2 → MvPolynomial ι ℚ) :
    (KhovanovRozansky.arcFactorizationB n i j).d m = ![(X i - X j) * m 1,
      (∑ k ∈ Finset.range (n + 1), X i ^ (n - k) * X j ^ k) * m 0] := by
  have h : KhovanovRozansky.arcPoly n (X i : MvPolynomial ι ℚ) (X j) =
      ∑ k ∈ Finset.range (n + 1), X i ^ (n - k) * X j ^ k := by
    rw [KhovanovRozansky.arcPoly, ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega]
  rw [← h]
  refine (Matrix.toLin'_apply _ m).trans (funext fun k => ?_)
  fin_cases k <;> simp [Matrix.mulVec, Matrix.vecHead, Matrix.vecTail]

/-- The elements of one parity are the multiples of one basis element. -/
def arcComponent (n : ℕ) (i j : ι) (k : Fin 2) :
    part (KhovanovRozansky.arcFactorizationB n i j) k ≃ₗ[MvPolynomial ι ℚ]
      MvPolynomial ι ℚ where
  __ := (LinearMap.proj (φ := fun _ : Fin 2 => MvPolynomial ι ℚ) k).comp (Submodule.subtype _)
  invFun a := ⟨Pi.single (M := fun _ : Fin 2 => MvPolynomial ι ℚ) k a,
    mem_part_arc_iff.2 fun _ hl => Pi.single_eq_of_ne hl _⟩
  left_inv m := Subtype.ext (funext fun l => by
    by_cases hl : l = k
    · subst hl
      exact Pi.single_eq_same _ _
    · exact (Pi.single_eq_of_ne hl _).trans (mem_part_arc_iff.1 m.2 l hl).symm)
  right_inv a := Pi.single_eq_same _ _

/-- **The two factorizations of an arc are isomorphic.** -/
def ungradedArc (n : ℕ) (i j : ι) : ungraded (KhovanovRozansky.arcFactorizationB n i j) ≅
    Duplex.arcFactorization n (X i : MvPolynomial ι ℚ) (X j) where
  hom :=
    { f₀ := (arcComponent n i j 0).toLinearMap
      f₁ := (arcComponent n i j 1).toLinearMap
      comm₀ := LinearMap.ext fun m => congrFun (d_arc i j m.1) 1
      comm₁ := LinearMap.ext fun m => congrFun (d_arc i j m.1) 0 }
  inv :=
    { f₀ := (arcComponent n i j 0).symm.toLinearMap
      f₁ := (arcComponent n i j 1).symm.toLinearMap
      comm₀ := LinearMap.ext fun a => (arcComponent n i j 1).symm_apply_eq.2
        (congrFun (d_arc i j ((arcComponent n i j 0).symm a).1) 1).symm
      comm₁ := LinearMap.ext fun a => (arcComponent n i j 0).symm_apply_eq.2
        (congrFun (d_arc i j ((arcComponent n i j 1).symm a).1) 0).symm }
  hom_inv_id := Duplex.Hom.ext (LinearMap.ext (arcComponent n i j 0).symm_apply_apply)
    (LinearMap.ext (arcComponent n i j 1).symm_apply_apply)
  inv_hom_id := Duplex.Hom.ext (LinearMap.ext (arcComponent n i j 0).apply_symm_apply)
    (LinearMap.ext (arcComponent n i j 1).apply_symm_apply)

end SharedLemmasB
