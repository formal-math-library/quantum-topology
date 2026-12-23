import Canon.Other.Proofs.HigherCategory.EnAlgebra.Algebra
import Canon.Other.Proofs.HigherCategory.FactorizationHomology.Algebra
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.FamilyBoxes

/-!
# Boxes over given maps

Over every map of simplices into the parameters and every map of indices into `k` there are boxes:
in each cutting interval the ends are convex combinations of its ends, with weights increasing
along the edges. Boxes restrict along inert maps of indices by keeping the intervals of the edges
which remain.

## Main definitions

* `Canon.Bordism.FamilyBoxes.ofOver`
* `Canon.Bordism.FamilyBoxes.inertPart`, `Canon.Bordism.FamilyBoxes.toInertPart`
-/

open CategoryTheory Opposite Set

namespace Canon.Bordism

variable {n : ℕ} {k : MultiSimplex n} {a : SimplexCategory}
  {I : IntervalGrid (fun i ↦ (k i).len) a.len}

/-- The point at position `t` of the `j`-th interval of a family. -/
noncomputable def IntervalFamily.pointAt {m l : ℕ} (J : IntervalFamily m l) (j : Fin (m + 1))
    (t : ℝ) : C(TopologicalSimplex l, ℝ) :=
  ⟨fun s ↦ (1 - t) * J.lo j s + t * J.hi j s,
    ((continuous_const.mul (J.continuous_lo j)).add (continuous_const.mul (J.continuous_hi j)))⟩

theorem IntervalFamily.pointAt_mem {m l : ℕ} (J : IntervalFamily m l) (j : Fin (m + 1)) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) (s : TopologicalSimplex l) :
    J.pointAt j t s ∈ Ioo (J.lo j s) (J.hi j s) := by
  have h := J.lo_lt_hi j s
  simp only [pointAt, ContinuousMap.coe_mk, mem_Ioo]
  constructor <;> nlinarith [ht.1, ht.2]

theorem IntervalFamily.pointAt_lt {m l : ℕ} (J : IntervalFamily m l) {j j' : Fin (m + 1)}
    (hj : j ≤ j') {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (htt : t < t') (s : TopologicalSimplex l) :
    J.pointAt j t s < J.pointAt j' t' s := by
  have h₀ := J.monotone_lo s hj
  have h₁ := J.monotone_hi s hj
  have h := J.lo_lt_hi j' s
  simp only [pointAt, ContinuousMap.coe_mk]
  nlinarith [ht.1, ht.2, mul_le_mul_of_nonneg_left h₀ (sub_nonneg.2 ht.2),
    mul_le_mul_of_nonneg_left h₁ ht.1]

/-- The weight of the `r`-th of the ends of `N` edges, increasing in `r` and between `0` and
`1`. -/
noncomputable def endWeight (N r : ℕ) : ℝ := (r + 1) / (2 * N + 2)

theorem endWeight_mem {N r : ℕ} (h : r < 2 * N) : endWeight N r ∈ Ioo (0 : ℝ) 1 := by
  have hpos : (0 : ℝ) < 2 * N + 2 := by positivity
  refine ⟨div_pos (by positivity) hpos, (div_lt_one hpos).2 ?_⟩
  have : (r : ℝ) < 2 * N := by exact_mod_cast h
  linarith

theorem endWeight_lt {N r r' : ℕ} (h : r < r') : endWeight N r < endWeight N r' := by
  unfold endWeight
  gcongr

namespace FamilyBoxes

variable {base : SimplexCategory} {index : MultiSimplex n}

/-- Boxes over given maps: the ends are points of the cutting intervals, at positions increasing
along the edges. -/
noncomputable def ofOver (t : base ⟶ a) (o : index ⟶ k) : FamilyBoxes k I where
  base := base
  toParam := t
  index := index
  over := o
  left i e := ((I i).pointAt ((o i).toOrderHom e.castSucc)
    (endWeight (index i).len (2 * e))).comp (TopologicalSimplex.map t)
  right i e := ((I i).pointAt ((o i).toOrderHom e.succ)
    (endWeight (index i).len (2 * e + 1))).comp (TopologicalSimplex.map t)
  left_lt_right i e s := (I i).pointAt_lt ((o i).toOrderHom.monotone (Fin.castSucc_le_succ e))
    (Ioo_subset_Icc_self (endWeight_mem (by omega))) (endWeight_lt (by omega)) _
  left_mem i e s := (I i).pointAt_mem _ (endWeight_mem (by omega)) _
  right_mem i e s := (I i).pointAt_mem _ (endWeight_mem (by omega)) _
  ordered i e e' h s := (I i).pointAt_lt
    ((o i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 h))
    (Ioo_subset_Icc_self (endWeight_mem (by omega))) (endWeight_lt (by
      have : (e : ℕ) < e' := h
      omega)) _

/-- A map of simplices over the parameters maps the boxes over given maps. -/
noncomputable def ofOverMap {base' : SimplexCategory} (u : base' ⟶ base) (t : base ⟶ a)
    (o : index ⟶ k) : (ofOver (u ≫ t) o : FamilyBoxes k I) ⟶ ofOver t o where
  base := u
  index := 𝟙 index
  base_comp := rfl
  index_comp := Category.id_comp _
  nests i e γ h s := by
    obtain rfl : γ = e := h.unique ⟨le_rfl, Nat.lt_succ_self _⟩
    simp only [ofOver, TopologicalSimplex.map_comp]
    exact ⟨le_rfl, le_rfl⟩

variable {index' : MultiSimplex n}

/-- The edge to which an inert map sends an edge. -/
def inertEdge {x y : MultiSimplex n} {θ : x ⟶ y} (hθ : MultiSimplex.IsInert θ) (i : Fin n)
    (γ : Fin (x i).len) : Fin (y i).len :=
  ⟨(θ i).toOrderHom γ.castSucc, by
    have := hθ i γ
    have := ((θ i).toOrderHom γ.succ).isLt
    omega⟩

theorem castSucc_inertEdge {x y : MultiSimplex n} {θ : x ⟶ y} (hθ : MultiSimplex.IsInert θ)
    (i : Fin n) (γ : Fin (x i).len) :
    (inertEdge hθ i γ).castSucc = (θ i).toOrderHom γ.castSucc :=
  Fin.ext rfl

theorem succ_inertEdge {x y : MultiSimplex n} {θ : x ⟶ y} (hθ : MultiSimplex.IsInert θ)
    (i : Fin n) (γ : Fin (x i).len) :
    (inertEdge hθ i γ).succ = (θ i).toOrderHom γ.succ :=
  Fin.ext (hθ i γ).symm

theorem covers_inert_iff {x y : MultiSimplex n} {θ : x ⟶ y} (hθ : MultiSimplex.IsInert θ)
    (i : Fin n) (γ : Fin (x i).len) (e : Fin (y i).len) :
    SegalGamma.Covers (θ i) γ e ↔ e = inertEdge hθ i γ := by
  have := hθ i γ
  simp only [SegalGamma.Covers, Fin.ext_iff, inertEdge]
  omega

/-- The map of finite pointed sets under an inert map of multi-simplices is inert. -/
theorem isInert_ofSimplicesHom {x y : MultiSimplex n} {θ : x ⟶ y}
    (hθ : MultiSimplex.IsInert θ) : SegalGamma.IsInert (SegalGamma.ofSimplicesHom θ) := by
  intro γ
  refine ⟨finPiFinEquiv fun i ↦ inertEdge hθ i (finPiFinEquiv.symm γ i), ?_, fun β hβ ↦ ?_⟩
  · refine (SegalGamma.ofSimplicesHom_eq_some_iff θ _ γ).2 fun i ↦ ?_
    rw [covers_inert_iff hθ, Equiv.symm_apply_apply]
  · replace hβ := (SegalGamma.ofSimplicesHom_eq_some_iff θ β γ).1 hβ
    rw [← Equiv.apply_symm_apply finPiFinEquiv β]
    exact congrArg finPiFinEquiv (funext fun i ↦ (covers_inert_iff hθ i _ _).1 (hβ i))

/-- The boxes of the edges which remain under an inert map of indices. -/
noncomputable def inertPart (c : FamilyBoxes k I) {θ : index' ⟶ c.index}
    (hθ : MultiSimplex.IsInert θ) : FamilyBoxes k I where
  base := c.base
  toParam := c.toParam
  index := index'
  over := θ ≫ c.over
  left i γ := c.left i (inertEdge hθ i γ)
  right i γ := c.right i (inertEdge hθ i γ)
  left_lt_right i γ s := c.left_lt_right i _ s
  left_mem i γ s := by
    have := c.left_mem i (inertEdge hθ i γ) s
    rw [castSucc_inertEdge] at this
    exact this
  right_mem i γ s := by
    have := c.right_mem i (inertEdge hθ i γ) s
    rw [succ_inertEdge] at this
    exact this
  ordered i γ γ' h s := c.ordered i _ _ (by
    have h₁ := hθ i γ
    have h₂ : ((θ i).toOrderHom γ.succ : ℕ) ≤ (θ i).toOrderHom γ'.castSucc :=
      (θ i).toOrderHom.monotone (Fin.succ_le_castSucc_iff.2 h)
    show ((θ i).toOrderHom γ.castSucc : ℕ) < (θ i).toOrderHom γ'.castSucc
    omega) s

/-- Boxes map to their part under an inert map of indices. -/
noncomputable def toInertPart (c : FamilyBoxes k I) {θ : index' ⟶ c.index}
    (hθ : MultiSimplex.IsInert θ) : c ⟶ c.inertPart hθ where
  base := 𝟙 _
  index := θ
  base_comp := Category.id_comp _
  index_comp := rfl
  nests i e γ h s := by
    obtain rfl := (covers_inert_iff hθ i γ e).1 h
    have hs : TopologicalSimplex.map (𝟙 c.base) s = s := by rw [TopologicalSimplex.map_id]; rfl
    exact ⟨le_of_eq (congrArg (c.left i _) hs), le_of_eq (congrArg (c.right i _) hs).symm⟩

end FamilyBoxes

end Canon.Bordism
