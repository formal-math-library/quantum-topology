/-
The exchange of the diagonals of a quadrilateral on coordinates.
-/
import Canon.Lemmas.Brouwer.InvarianceOfDomain
import Canon.Lemmas.Triangulation.Realization
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The exchange of the diagonals on coordinates

Moving the common part of the weights at `c` and `d` to `a` and `b` carries the two triangles
`acd`, `bcd` to the triangles `abc`, `abd` and keeps the place in the plane where the four
vertices are the corners of a square.  A motion of the two triangles fixed on their rim is an
injective map of that plane.

## Main definitions

* `diagonalShift`: the move of the common weight.
* `squarePoint`, `squareLift`: the place in the plane and the coordinates of a place.

## Main results

* `diagonalShift_diagonalShift`: the move back.
* `exists_square_motion`: the map of the plane.
-/

open Set Filter Function AbstractSimplicialComplex
open scoped Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

variable {n : ℕ} (a b c d : Fin n)

/-- The common weight at `c` and `d` moved to `a` and `b`. -/
def diagonalShift (x : Fin n → ℝ) : Fin n → ℝ :=
  x + min (x c) (x d) • (Pi.single a 1 + Pi.single b 1 - Pi.single c 1 - Pi.single d 1)

/-- The place in the plane of a point on four vertices at the corners of a square. -/
def squarePoint (x : Fin n → ℝ) : E2 :=
  WithLp.toLp 2 ![x b - x a, x c - x d]

/-- The coordinates of a place in the square, on the triangles `acd` and `bcd`. -/
def squareLift (z : E2) : Fin n → ℝ :=
  Pi.single a (max (-z 0) 0) + Pi.single b (max (z 0) 0) +
    Pi.single c ((1 - |z 0| + z 1) / 2) + Pi.single d ((1 - |z 0| - z 1) / 2)

/-- The size of a place, one on the rim of the square. -/
def squareNorm (z : E2) : ℝ :=
  |z 0| + |z 1|

theorem continuous_diagonalShift : Continuous (diagonalShift a b c d) :=
  continuous_id.add (((continuous_apply c).min (continuous_apply d)).smul continuous_const)

theorem continuous_squarePoint : Continuous (squarePoint a b c d) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

theorem continuous_squareLift : Continuous (squareLift a b c d) := by
  refine continuous_pi fun i => ?_
  simp only [squareLift, Pi.add_apply, Pi.single_apply]
  split_ifs <;> fun_prop

variable {a b c d} (hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d)
include hne

theorem diagonalShift_apply (x : Fin n → ℝ) :
    diagonalShift a b c d x a = x a + min (x c) (x d) ∧
      diagonalShift a b c d x b = x b + min (x c) (x d) ∧
      diagonalShift a b c d x c = x c - min (x c) (x d) ∧
      diagonalShift a b c d x d = x d - min (x c) (x d) ∧
      ∀ k, k ≠ a → k ≠ b → k ≠ c → k ≠ d → diagonalShift a b c d x k = x k := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  refine ⟨?_, ?_, ?_, ?_, fun k e1 e2 e3 e4 => ?_⟩ <;>
    simp [diagonalShift, sub_eq_add_neg, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, h6.symm, *]

omit hne in
/-- The move rests where one of the two weights is zero. -/
theorem diagonalShift_eq_self {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i) (h : x c = 0 ∨ x d = 0) :
    diagonalShift a b c d x = x := by
  have : min (x c) (x d) = 0 := by rcases h with h | h <;> simp [h, hx]
  simp [diagonalShift, this]

/-- **The move back.** -/
theorem diagonalShift_diagonalShift {x : Fin n → ℝ} (h : min (x a) (x b) = 0) :
    diagonalShift c d a b (diagonalShift a b c d x) = x := by
  obtain ⟨ha, hb, -⟩ := diagonalShift_apply hne x
  rw [diagonalShift, ha, hb, min_add_add_right, h, zero_add, diagonalShift]
  ext k
  simp [Pi.single_apply]
  ring

/-- The move keeps the place in the plane. -/
theorem squarePoint_diagonalShift (x : Fin n → ℝ) :
    squarePoint a b c d (diagonalShift a b c d x) = squarePoint a b c d x := by
  obtain ⟨ha, hb, hc, hd, -⟩ := diagonalShift_apply hne x
  refine PiLp.ext fun i => ?_
  fin_cases i <;> simp [squarePoint, ha, hb, hc, hd]

/-- The weights on four vertices add up to one. -/
theorem sum_four {x : Fin n → ℝ} (hx : x ∈ closedFace {a, b, c, d}) :
    x a + x b + x c + x d = 1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have h := hx.1.2
  rw [← Finset.sum_subset (Finset.subset_univ ({a, b, c, d} : Finset (Fin n)))
    fun u _ hu => hx.2 u hu, Finset.sum_insert (by simp [h1, h2, h3]),
    Finset.sum_insert (by simp [h4, h5]), Finset.sum_insert (by simp [h6]),
    Finset.sum_singleton] at h
  linarith

/-- A point on four vertices is moved to one of `abc` and `abd`. -/
theorem diagonalShift_mem {x : Fin n → ℝ} (hx : x ∈ closedFace {a, b, c, d}) :
    diagonalShift a b c d x ∈ closedFace {a, b, c} ∨
      diagonalShift a b c d x ∈ closedFace {a, b, d} := by
  obtain ⟨ha, hb, hc, hd, ho⟩ := diagonalShift_apply hne x
  have hμ : 0 ≤ min (x c) (x d) := le_min (hx.1.1 c) (hx.1.1 d)
  have h0 : ∀ k, k ∉ ({a, b, c, d} : Finset (Fin n)) →
      diagonalShift a b c d x k = 0 := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    rw [ho k hk.1 hk.2.1 hk.2.2.1 hk.2.2.2]
    exact hx.2 k (by simp [hk.1, hk.2.1, hk.2.2.1, hk.2.2.2])
  have hnn : ∀ k, 0 ≤ diagonalShift a b c d x k := fun k => by
    by_cases hk : k ∈ ({a, b, c, d} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [ha]; linarith [hx.1.1 k]
      · rw [hb]; linarith [hx.1.1 k]
      · rw [hc]; linarith [min_le_left (x k) (x d)]
      · rw [hd]; linarith [min_le_right (x c) (x k)]
    · rw [h0 k hk]
  have hsum : ∑ k, diagonalShift a b c d x k = 1 := by
    simp [diagonalShift, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hx.1.2]
  rcases le_total (x d) (x c) with h | h
  · refine Or.inl ⟨⟨hnn, hsum⟩, fun k hk => ?_⟩
    by_cases hkd : k = d
    · rw [hkd, hd, min_eq_right h, sub_self]
    · exact h0 k (by simp_all)
  · refine Or.inr ⟨⟨hnn, hsum⟩, fun k hk => ?_⟩
    by_cases hkc : k = c
    · rw [hkc, hc, min_eq_left h, sub_self]
    · exact h0 k (by simp_all)

/-- The coordinates of a point of `acd` or `bcd` are those of its place. -/
theorem squareLift_squarePoint {x : Fin n → ℝ} (hx : x ∈ closedFace {a, b, c, d})
    (h : x a = 0 ∨ x b = 0) : squareLift a b c d (squarePoint a b c d x) = x := by
  have hs := sum_four hne hx
  have ha0 := hx.1.1 a
  have hb0 := hx.1.1 b
  have h0 : squarePoint a b c d x 0 = x b - x a := by simp [squarePoint]
  have h1 : squarePoint a b c d x 1 = x c - x d := by simp [squarePoint]
  have habs : |x b - x a| = x a + x b ∧ max (-(x b - x a)) 0 = x a ∧ max (x b - x a) 0 = x b := by
    rcases h with h | h <;> simp [h, ha0, hb0, abs_of_nonneg]
  obtain ⟨h1', h2', h3', h4', h5', h6'⟩ := hne
  funext k
  simp only [squareLift, Pi.add_apply, Pi.single_apply, h0, h1, habs.1, habs.2.1, habs.2.2]
  split_ifs <;> subst_vars <;> first
    | contradiction
    | linarith [hx.1.1 k]
    | (rw [hx.2 k (by simp_all)]; ring)

/-- A place of size at most one is that of a point of `acd` or `bcd`. -/
theorem squareLift_mem {z : E2} (hz : squareNorm z ≤ 1) :
    squarePoint a b c d (squareLift a b c d z) = z ∧
      (squareLift a b c d z ∈ closedFace {a, c, d} ∨
        squareLift a b c d z ∈ closedFace {b, c, d}) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hne
  have hv : squareLift a b c d z a = max (-z 0) 0 ∧ squareLift a b c d z b = max (z 0) 0 ∧
      squareLift a b c d z c = (1 - |z 0| + z 1) / 2 ∧
      squareLift a b c d z d = (1 - |z 0| - z 1) / 2 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [squareLift, h1, h2, h3, h4, h5, h6, h1.symm, h2.symm,
      h3.symm, h4.symm, h5.symm, h6.symm]
  obtain ⟨ha, hb, hc, hd⟩ := hv
  have h0 : ∀ k, k ∉ ({a, b, c, d} : Finset (Fin n)) → squareLift a b c d z k = 0 := fun k hk => by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [squareLift, hk.1, hk.2.1, hk.2.2.1, hk.2.2.2]
  have hnn : ∀ k, 0 ≤ squareLift a b c d z k := fun k => by
    have := abs_le.1 (show |z 1| ≤ 1 - |z 0| by unfold squareNorm at hz; linarith)
    by_cases hk : k ∈ ({a, b, c, d} : Finset (Fin n))
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with rfl | rfl | rfl | rfl
      · rw [ha]; exact le_max_right _ _
      · rw [hb]; exact le_max_right _ _
      · rw [hc]; linarith [this.1]
      · rw [hd]; linarith [this.2]
    · rw [h0 k hk]
  have hab : max (-z 0) 0 + max (z 0) 0 = |z 0| ∧ max (z 0) 0 - max (-z 0) 0 = z 0 := by
    rcases le_total (z 0) 0 with h | h <;> simp [h, abs_of_nonpos, abs_of_nonneg]
  have hsum : ∑ k, squareLift a b c d z k = 1 := by
    simp only [squareLift, Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single',
      Finset.mem_univ, if_true, ← hab.1]
    ring
  refine ⟨PiLp.ext fun i => ?_, ?_⟩
  · fin_cases i
    · simp [squarePoint, ha, hb, hab.2]
    · simp [squarePoint, hc, hd]
      ring
  rcases le_total (z 0) 0 with h | h
  · refine Or.inl ⟨⟨hnn, hsum⟩, fun k hk => ?_⟩
    by_cases hkb : k = b
    · rw [hkb, hb, max_eq_right h]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact h0 k (by simp [hk.1, hk.2.1, hk.2.2, hkb])
  · refine Or.inr ⟨⟨hnn, hsum⟩, fun k hk => ?_⟩
    by_cases hka : k = a
    · rw [hka, ha, max_eq_right (by linarith)]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      exact h0 k (by simp [hk.1, hk.2.1, hk.2.2, hka])

/-- The place of a point on four vertices has size at most one, and less unless a weight at `c`
or `d` is zero. -/
theorem squareNorm_squarePoint {x : Fin n → ℝ} (hx : x ∈ closedFace {a, b, c, d}) :
    squareNorm (squarePoint a b c d x) ≤ 1 ∧
      (squareNorm (squarePoint a b c d x) = 1 → x c = 0 ∨ x d = 0) := by
  have hs := sum_four hne hx
  have h1 : |x b - x a| ≤ x a + x b :=
    abs_sub_le_iff.2 ⟨by linarith [hx.1.1 a], by linarith [hx.1.1 b]⟩
  have e : squareNorm (squarePoint a b c d x) = |x b - x a| + |x c - x d| := by
    simp [squareNorm, squarePoint]
  rw [e]
  refine ⟨?_, fun h => ?_⟩
  · rcases abs_cases (x c - x d) with ⟨hcd, -⟩ | ⟨hcd, -⟩ <;>
      linarith [hx.1.1 c, hx.1.1 d]
  · rcases abs_cases (x c - x d) with ⟨hcd, -⟩ | ⟨hcd, -⟩
    · exact Or.inr (by linarith [hx.1.1 d])
    · exact Or.inl (by linarith [hx.1.1 c])

variable {K : AbstractSimplicialComplex (Fin n)}

/-- **The map of the plane.**  A motion of a complex with the triangles `acd` and `bcd` which
keeps them and rests where `c` or `d` has no weight is, outside the square continued by the
identity, an injective map of the plane; the places inside stay inside and, near any place, some
are moved off the line of the other diagonal. -/
theorem exists_square_motion (hA : {a, c, d} ∈ K.faces) (hB : {b, c, d} ∈ K.faces)
    (e : K.stdRealization ≃ₜ K.stdRealization)
    (hkeep : ∀ s ∈ K.faces, ∀ y : K.stdRealization,
      (y : Fin n → ℝ) ∈ closedFace s → (e y : Fin n → ℝ) ∈ closedFace s)
    (hrest : ∀ y : K.stdRealization, ((y : Fin n → ℝ) c = 0 ∨ (y : Fin n → ℝ) d = 0) → e y = y) :
    ∃ m : E2 → E2, Continuous m ∧ Injective m ∧ (∀ z, 1 < squareNorm z → m z = z) ∧
      (∀ z, squareNorm z < 1 → squareNorm (m z) < 1) ∧
      (∀ z, squareNorm z ≤ 1 → ∀ y : K.stdRealization, (y : Fin n → ℝ) = squareLift a b c d z →
        m z = squarePoint a b c d (e y)) ∧
      ∀ O : Set E2, IsOpen O → O.Nonempty → ∃ z ∈ O, m z 1 ≠ 0 := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := id hne
  have hmemA : ({a, c, d} : Finset (Fin n)) ⊆ {a, b, c, d} ∧
      ({b, c, d} : Finset (Fin n)) ⊆ {a, b, c, d} := ⟨by simp [Finset.subset_iff],
    Finset.subset_insert _ _⟩
  let pt : {z : E2 // squareNorm z ≤ 1} → K.stdRealization := fun z =>
    ⟨squareLift a b c d z.1, (squareLift_mem hne z.2).2.elim
      (fun h => closedFace_subset_realization K hA h) fun h => closedFace_subset_realization K hB h⟩
  have hsq : ∀ z, (e (pt z) : Fin n → ℝ) ∈ closedFace {a, b, c, d} ∧
      ((e (pt z) : Fin n → ℝ) a = 0 ∨ (e (pt z) : Fin n → ℝ) b = 0) := fun z => by
    rcases (squareLift_mem hne z.2).2 with h | h
    · have := hkeep _ hA (pt z) h
      exact ⟨closedFace_mono hmemA.1 this, Or.inr (this.2 b (by simp [h1.symm, h4, h5]))⟩
    · have := hkeep _ hB (pt z) h
      exact ⟨closedFace_mono hmemA.2 this, Or.inl (this.2 a (by simp [h1, h2, h3]))⟩
  let m : E2 → E2 := fun z =>
    if hz : squareNorm z ≤ 1 then squarePoint a b c d (e (pt ⟨z, hz⟩)) else z
  have hin : ∀ z (hz : squareNorm z ≤ 1), m z = squarePoint a b c d (e (pt ⟨z, hz⟩)) :=
    fun z hz => dif_pos hz
  have hrim : ∀ z, 1 ≤ squareNorm z → m z = z := fun z hz => by
    by_cases hz' : squareNorm z ≤ 1
    · obtain ⟨hp, hmem⟩ := squareLift_mem hne hz'
      have hx : squareLift a b c d z ∈ closedFace {a, b, c, d} :=
        hmem.elim (closedFace_mono hmemA.1 ·) (closedFace_mono hmemA.2 ·)
      have h0 := (squareNorm_squarePoint hne hx).2 (by rw [hp]; exact le_antisymm hz' hz)
      rw [hin z hz', hrest (pt ⟨z, hz'⟩) h0]
      exact hp
    · exact dif_neg hz'
  have hle : ∀ z, squareNorm z ≤ 1 → squareNorm (m z) ≤ 1 := fun z hz => by
    rw [hin z hz]
    exact (squareNorm_squarePoint hne (hsq _).1).1
  have hnorm : Continuous (squareNorm : E2 → ℝ) := by unfold squareNorm; fun_prop
  have hc : Continuous m := by
    rw [← continuousOn_univ, show (univ : Set E2) = {z | squareNorm z ≤ 1} ∪ {z | 1 ≤ squareNorm z}
      from (eq_univ_of_forall fun z => le_total (squareNorm z) 1).symm]
    refine ContinuousOn.union_of_isClosed ?_ (continuousOn_id.congr fun z hz => hrim z hz)
      (isClosed_le hnorm continuous_const) (isClosed_le continuous_const hnorm)
    rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_squarePoint a b c d).comp (continuous_subtype_val.comp (e.continuous.comp
      (((continuous_squareLift a b c d).comp continuous_subtype_val).subtype_mk _)))).congr
        fun z => (hin z.1 z.2).symm
  have hinj : Injective m := by
    intro z z' he
    by_cases hz : squareNorm z ≤ 1 <;> by_cases hz' : squareNorm z' ≤ 1
    · rw [hin z hz, hin z' hz'] at he
      have h := congrArg (squareLift a b c d) he
      rw [squareLift_squarePoint hne (hsq _).1 (hsq _).2,
        squareLift_squarePoint hne (hsq _).1 (hsq _).2] at h
      have h' := congrArg Subtype.val (e.injective (Subtype.ext h))
      rw [← (squareLift_mem hne hz).1, ← (squareLift_mem hne hz').1]
      exact congrArg (squarePoint a b c d) h'
    · rw [hrim z' (le_of_not_ge hz')] at he
      exact absurd (he ▸ hle z hz) hz'
    · rw [hrim z (le_of_not_ge hz)] at he
      exact absurd (he.symm ▸ hle z' hz') hz
    · rwa [hrim z (le_of_not_ge hz), hrim z' (le_of_not_ge hz')] at he
  refine ⟨m, hc, hinj, fun z hz => hrim z hz.le, fun z hz => ?_, fun z hz y hy => ?_,
    fun O hO hne' => ?_⟩
  · refine lt_of_le_of_ne (hle z hz.le) fun h => ?_
    have := hinj (hrim (m z) h.ge)
    rw [this] at h
    exact hz.ne h
  · rw [hin z hz, show pt ⟨z, hz⟩ = y from Subtype.ext hy.symm]
  · by_contra! hno
    obtain ⟨z, hz⟩ := hne'
    have hopen : IsOpen (m '' O) :=
      Brouwer.isOpen_image_of_injOn_of_finrank_eq rfl hO hc.continuousOn hinj.injOn
    have hline : ∀ᶠ t : ℝ in 𝓝 0, m z + WithLp.toLp 2 ![0, t] ∈ m '' O := by
      have hcont : Continuous fun t : ℝ => m z + (WithLp.toLp 2 ![0, t] : E2) :=
        continuous_const.add ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
          fin_cases i <;> simp <;> fun_prop))
      refine hcont.continuousAt.preimage_mem_nhds ?_
      rw [show (WithLp.toLp 2 ![(0 : ℝ), 0] : E2) = 0 from
          PiLp.ext fun i => by fin_cases i <;> simp,
        add_zero]
      exact hopen.mem_nhds (mem_image_of_mem m hz)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hline
    obtain ⟨z', hz', he⟩ := hball (y := ε / 2) (by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
      linarith)
    have h := congrArg (fun u : E2 => u 1) he
    simp [hno z hz, hno z' hz'] at h
    linarith

end ShortProofs.TuraevViroExtended
