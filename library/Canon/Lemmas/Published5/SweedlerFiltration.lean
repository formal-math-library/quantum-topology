import Canon.Lemmas.Hopf.Sweedler
import Canon.Published5.FilteredBialgebra
import Canon.Published5.GradedSymbol

/-!
# The coradical filtration of Sweedler's Hopf algebra

Sweedler's Hopf algebra, with basis `1`, `g`, `x`, `gx`, is neither commutative nor cocommutative.
Its filtration by the subspaces `⟨1, g⟩ ⊆ ⟨1, g, x, gx⟩` makes it a filtered bialgebra.
-/

noncomputable section

open Hopf TensorProduct

namespace Published5.SweedlerFiltration

/-- The coradical filtration of Sweedler's Hopf algebra: its first subspace is spanned by the
group-like elements `1` and `g`, and the next is everything. -/
def filtration : IncreasingFiltration ℚ (Sweedler ℚ) where
  toFun
    | 0 => Submodule.span ℚ {1, Sweedler.g}
    | _ + 1 => ⊤
  monotone := monotone_nat_of_le_succ fun
    | 0 => le_top
    | _ + 1 => le_rfl

theorem one_mem (n : ℕ) : 1 ∈ filtration n :=
  filtration.monotone (Nat.zero_le n) (Submodule.subset_span (Set.mem_insert _ _))

theorem g_mem (n : ℕ) : Sweedler.g ∈ filtration n :=
  filtration.monotone (Nat.zero_le n) (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))

theorem tmul_mem {n p q : ℕ} (h : p + q = n) {a b : Sweedler ℚ} (ha : a ∈ filtration p)
    (hb : b ∈ filtration q) : a ⊗ₜ[ℚ] b ∈ Submodule.tensorAntidiagonal filtration n :=
  Submodule.mem_iSup_of_mem (p, q) (Submodule.mem_iSup_of_mem h (Submodule.apply_mem_map₂ _ ha hb))

theorem mul_le : ∀ p q, filtration p * filtration q ≤ filtration (p + q)
  | 0, 0 => by
    change Submodule.span ℚ _ * Submodule.span ℚ _ ≤ _
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
    · simpa using one_mem 0
    · simpa using g_mem 0
    · simpa using g_mem 0
    · simpa using one_mem 0
  | 0, _ + 1 => le_top
  | p + 1, q => (Nat.add_right_comm p 1 q) ▸ le_top

theorem comul_mem (n : ℕ) (a : Sweedler ℚ) (ha : a ∈ filtration n) :
    Coalgebra.comul (R := ℚ) a ∈ Submodule.tensorAntidiagonal filtration n := by
  have h1 := tmul_mem (zero_add n) (one_mem 0) (one_mem n)
  have hg := tmul_mem (zero_add n) (g_mem 0) (g_mem n)
  cases n with
  | zero =>
    refine (Submodule.span_le (p := (Submodule.tensorAntidiagonal filtration 0).comap
      (Coalgebra.comul (R := ℚ)))).2 ?_ ha
    rintro _ (rfl | rfl)
    · rwa [SetLike.mem_coe, Submodule.mem_comap, Sweedler.comul_one_eq]
    · rwa [SetLike.mem_coe, Submodule.mem_comap, Sweedler.comul_g]
  | succ n =>
    rw [Sweedler.eq_sum a, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
    refine add_mem (add_mem (add_mem ?_ ?_) ?_) ?_ <;> refine Submodule.smul_mem _ _ ?_
    · rwa [Sweedler.comul_one_eq]
    · rwa [Sweedler.comul_g]
    · rw [Sweedler.comul_x]
      exact add_mem (tmul_mem (add_zero (n + 1)) Submodule.mem_top (g_mem 0))
        (tmul_mem (zero_add (n + 1)) (one_mem 0) Submodule.mem_top)
    · rw [Sweedler.comul_gx]
      exact add_mem (tmul_mem (add_zero (n + 1)) Submodule.mem_top (one_mem 0))
        (tmul_mem (zero_add (n + 1)) (g_mem 0) Submodule.mem_top)

/-- Sweedler's Hopf algebra with its coradical filtration is a filtered bialgebra. -/
instance isFilteredBialgebra : IsFilteredBialgebra (.increasing filtration) where
  one_mem := one_mem 0
  mul_le := mul_le
  comul_mem := comul_mem

/-- The associated graded space of Sweedler's Hopf algebra with its coradical filtration. -/
abbrev Graded : Type := (VectorSpaceFiltration.increasing filtration).AssocGraded

/-- The class of `1` in degree `0`. -/
def one : Graded := symbol (.increasing filtration) 0 ⟨1, one_mem 0⟩

/-- The class of `g` in degree `0`. -/
def g : Graded := symbol (.increasing filtration) 0 ⟨Sweedler.g, g_mem 0⟩

/-- The class of `x` in degree `1`. -/
def x : Graded := symbol (.increasing filtration) 1 ⟨Sweedler.x, Submodule.mem_top⟩

/-- The class of `gx` in degree `1`. -/
def gx : Graded := symbol (.increasing filtration) 1 ⟨Sweedler.gx, Submodule.mem_top⟩

theorem gx_ne_zero : gx ≠ 0 := fun h => by
  have h1 : Sweedler.gx ∈ Submodule.span ℚ {1, Sweedler.g} :=
    (symbol_eq_zero_iff (.increasing filtration) 1 ⟨Sweedler.gx, Submodule.mem_top⟩).1 h
  obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.1 h1
  simpa using congrArg Sweedler.coeffGX hab

/-- The coefficient of `x ⊗ g` in an element of the tensor square of Sweedler's Hopf algebra. -/
def coeffXG : Sweedler ℚ ⊗[ℚ] Sweedler ℚ →ₗ[ℚ] ℚ :=
  Sweedler.tensorCoeff Sweedler.coeffXLin Sweedler.coeffGLin

theorem coeffXG_eq_zero {t : Sweedler ℚ ⊗[ℚ] Sweedler ℚ}
    (ht : t ∈ Submodule.tensorAntidiagonal filtration 0) : coeffXG t = 0 := by
  refine (iSup₂_le fun pq hpq => Submodule.map₂_le.2 fun p hp q _ => ?_ :
    Submodule.tensorAntidiagonal filtration 0 ≤ LinearMap.ker coeffXG) ht
  rw [(by omega : pq.1 = 0)] at hp
  obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.1 hp
  simp [coeffXG]

/-- Exchanging the factors changes `x ⊗ g + 1 ⊗ x`, also for the classes. -/
theorem tmul_add_tmul_ne : x ⊗ₜ[ℚ] g + one ⊗ₜ[ℚ] x ≠ g ⊗ₜ[ℚ] x + x ⊗ₜ[ℚ] one := by
  intro h
  have hadd : ∀ {a b} (ha : a ∈ step (tensorSquare (.increasing filtration)) 1)
      (hb : b ∈ step (tensorSquare (.increasing filtration)) 1),
      symbol _ 1 ⟨a, ha⟩ + symbol _ 1 ⟨b, hb⟩ = symbol _ 1 ⟨a + b, add_mem ha hb⟩ :=
    fun _ _ => (map_add (symbol _ 1) _ _).symm
  have h1 := congrArg (gradedTensor (.increasing filtration)) h
  rw [map_add, map_add, x, g, one, gradedTensor_symbol, gradedTensor_symbol, gradedTensor_symbol,
    gradedTensor_symbol] at h1
  rw [hadd, hadd, symbol_eq_iff] at h1
  have h2 := coeffXG_eq_zero h1
  simp [coeffXG] at h2

end Published5.SweedlerFiltration
