import Canon.Models.SingularCupGraded
import Canon.Models.FirstHomology


open CategoryTheory Opposite TopPair AlgebraicTopology Simplicial FirstHomology

noncomputable section

namespace CircleCohomology

variable (R : Type) [CommRing R]

abbrev S : TopCat.{0} := TopCat.of Circle

def wind : (TopCat.toSSet.obj S) _⦋1⦌ → R :=
  fun σ => ev (windR R) (Singular.pth1 Circle σ).2.2

theorem coboundary_apply (n : ℕ) (c : (TopCat.toSSet.obj S) _⦋n⦌ → R)
    (σ : (TopCat.toSSet.obj S) _⦋n + 1⦌) :
    singularCochainCoboundary R R S n c σ =
      (-1 : ℤ) ^ n • ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        c ((TopCat.toSSet.obj S).δ i σ) := by
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_apply, Pi.smul_apply, LinearMap.funLeft_apply]
  rfl

theorem wind_mem : wind R ∈ relativeSingularCocycles R R S {SingularCup.absSet S} 1 := by
  refine Submodule.mem_inf.2 ⟨?_, ?_⟩
  · simp only [relativeSingularCochains, Submodule.mem_iInf]
    rintro σ ⟨A, hA, hσ⟩
    rw [Set.mem_singleton_iff] at hA
    subst hA
    obtain ⟨y, _⟩ := hσ (Set.range_nonempty _).some_mem
    exact y.elim
  · simp only [singularCocycles, LinearMap.mem_ker]
    funext σ
    have h := Pairing.tri (windR R) σ
    rw [coboundary_apply, Fin.sum_univ_three, Pi.zero_apply]
    simp only [wind, zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.val_zero,
      Fin.val_one, Fin.val_two]
    linear_combination -h

def windClass : relativeSingularCohomology R R S {SingularCup.absSet S} 1 :=
  Submodule.Quotient.mk ⟨wind R, wind_mem R⟩

def loop : (TopCat.toSSet.obj S) _⦋1⦌ := Singular.sim1 (pth circPath)

theorem wind_loop : wind R (loop) = 1 := by
  rw [wind, loop, Pairing.ev_sim1, ev_windR_circPath]

theorem loop_faces : (TopCat.toSSet.obj S).δ 0 loop = (TopCat.toSSet.obj S).δ 1 loop :=
  (Singular.δ_zero_sim1 circPath).trans (Singular.δ_one_sim1 circPath).symm

variable [Nontrivial R]

theorem windClass_ne_zero : windClass R ≠ 0 := by
  intro h
  rw [windClass, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at h
  obtain ⟨b, -, hb⟩ := h
  have e := congrFun hb loop
  change _ = wind R loop at e
  rw [wind_loop] at e
  rw [coboundary_apply, Fin.sum_univ_two, loop_faces] at e
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.val_zero,
    Fin.val_one] at e
  exact zero_ne_one (by linear_combination e)

theorem exists_ne_zero : ∃ x : (SingularCohomology.cohomology R (ModuleCat.of R R) 1).obj
    (op (incl.obj (TopCat.of Circle))), x ≠ 0 :=
  ⟨(SingularCup.absEquiv R S 1).symm (windClass R), fun h =>
    windClass_ne_zero R ((SingularCup.absEquiv R S 1).symm.injective (h.trans (map_zero _).symm))⟩

end CircleCohomology
