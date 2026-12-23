/-
The index of two sides of a splitting near a vertex of the sweep.
-/
import Canon.Lemmas.Walker.Triangle.VertexAngle

/-!
# The index near a vertex

The characters of the first side of a splitting that are common to the second side move along a line
in the sweep.  At a vertex the line reaches a character that is central on one handle.  The index of
the first side and the lines of the second side is constant shortly before the vertex, and it is the
average of the indices at the vertex for the two handlebodies on which one of the generators is
central.

## Main definitions

* `ComparisonTheorems.Walker.lineArgument`: the argument of a product of lines.
* `ComparisonTheorems.Walker.lineIndex`: the index of a Lagrangian subspace and a product of lines.

## Main results

* `ComparisonTheorems.Walker.exists_hasMatrix_angleSide`: the matrices of products of lines.
* `ComparisonTheorems.Walker.eventually_two_mul_lineIndex_eq`: the index near a vertex.
-/

open Matrix Set Complex
open scoped ComplexOrder Topology Real

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F : Type*} [Group F] {a b : Fin g → F} {B : FreeGroupBasis (Fin g ⊕ Fin g) F}
  {j : Fin g}

/-- The argument, in turns, of the handle `i` in the product of the lines on which the second
generator is trivial and one line with the components `X` and `Y` on the handle `j`. -/
def lineArgument (a b : Fin g → F) (j : Fin g) (v : Additive F →+ ℝ) (X Y : ℝ) (i : Fin g) : ℝ :=
  if i = j then sideAngle (v (.ofMul (a j))) (v (.ofMul (b j))) X Y + 1 / 2
  else (2 * v (.ofMul (a i)) - round (2 * v (.ofMul (a i)))) ^ 2 - 4 * v (.ofMul (a i)) ^ 2 + 1 / 2

/-- The index of a Lagrangian subspace `L`, with the argument `A`, and a product of lines at the
logarithm `v`. -/
def lineIndex (a b : Fin g → F) (j : Fin g) (v : Additive F →+ ℝ) (L : Set (F → ℂ)) (A X Y : ℝ) :
    ℝ :=
  A - ∑ i, lineArgument a b j v X Y i -
    meetingAngle a b v L (angleSide a b v (Function.update 1 j X) (Function.update 0 j Y))

section Family

variable (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i)) {S : Type*}
  [TopologicalSpace S] {v : S → Additive F →+ ℝ} {X Y : S → ℝ} (hX : Continuous X)
  (hY : Continuous Y) (hva : ∀ i, Continuous fun p => v p (.ofMul (a i)))
  (hvb : ∀ i ≠ j, ∀ p, v p (.ofMul (b i)) = 0) (hvj : Continuous fun p => v p (.ofMul (b j)))
  (h : ∀ p, IsSidePoint (v p (.ofMul (a j))) (v p (.ofMul (b j))) (X p) (Y p))
include hX hY hva hvj h

/-- The arguments of a continuous family of lines are continuous. -/
theorem continuous_lineArgument (i : Fin g) :
    Continuous fun p => lineArgument a b j (v p) (X p) (Y p) i := by
  by_cases hi : i = j
  · simp only [lineArgument, if_pos hi]
    exact (continuous_sideAngle (hva j) hvj hX hY h).add_const _
  · simp only [lineArgument, if_neg hi]
    exact ((continuous_sub_round_sq.comp ((hva i).const_mul 2)).sub
      (((hva i).pow 2).const_mul 4)).add_const _

include ha hb hvb

/-- **The matrices of a continuous family of products of lines.** -/
theorem exists_hasMatrix_angleSide : ∃ W : C(S, unitaryGroup (Fin g) ℂ), ∀ p,
    HasMatrix a b (v p) (W p).1
        (angleSide a b (v p) (Function.update 1 j (X p)) (Function.update 0 j (Y p))) ∧
      unitaryDet (W p) = Circle.exp (2 * π * ∑ i, lineArgument a b j (v p) (X p) (Y p) i) := by
  let τ (p : S) (i : Fin g) : ℝ := lineArgument a b j (v p) (X p) (Y p) i
  have hτ (i : Fin g) : Continuous fun p => τ p i := continuous_lineArgument hX hY hva hvj h i
  refine ⟨⟨fun p => ⟨diagonal fun i => exp ((2 * π * τ p i : ℝ) * I),
    diagonal_exp_mem_unitaryGroup _⟩, ?_⟩, fun p => ⟨?_, ?_⟩⟩
  · refine Continuous.subtype_mk (Continuous.matrix_diagonal (continuous_pi fun i => ?_)) _
    have := hτ i
    fun_prop
  · have h1 (i : Fin g) : exp ((2 * π * τ p i : ℝ) * I) =
        -(exp (-(8 * π * round (2 * (v p (.ofMul (a i)) + v p (.ofMul (b i)))) *
          v p (.ofMul (a i))) * I) *
        (((-1) ^ round (2 * (v p (.ofMul (a i)) + v p (.ofMul (b i)))) *
          Function.update (1 : Fin g → ℝ) j (X p) i +
            Function.update (0 : Fin g → ℝ) j (Y p) i * I) /
          ((-1) ^ round (2 * (v p (.ofMul (a i)) + v p (.ofMul (b i)))) *
          Function.update (1 : Fin g → ℝ) j (X p) i -
            Function.update (0 : Fin g → ℝ) j (Y p) i * I))) := by
      rcases eq_or_ne i j with rfl | hi
      · simpa [τ, lineArgument] using (h p).exp_sideAngle
      · simpa [τ, lineArgument, hi, hvb i hi p] using exp_sub_round_sq (v p (.ofMul (a i)))
    have h2 (i : Fin g) := handleForm_angleVector (x := v p (.ofMul (a i)))
      (y := v p (.ofMul (b i))) (X := Function.update (1 : Fin g → ℝ) j (X p) i)
      (Y := Function.update (0 : Fin g → ℝ) j (Y p) i) (by
        rcases eq_or_ne i j with rfl | hi
        · simpa using (h p).mul_sin
        · simp [hi, hvb i hi p]) (by
        rcases eq_or_ne i j with rfl | hi
        · simpa using (h p).ne_zero
        · simp [hi])
    exact hasMatrix_diagonal B (fun i => (congrFun ha i).symm) (fun i => (congrFun hb i).symm)
      (fun i => (h2 i).1) fun i => by rw [(h2 i).2, h1]
  · refine Circle.ext ?_
    change Matrix.det (diagonal _) = _
    rw [det_diagonal, Circle.coe_exp, ← exp_sum, Finset.mul_sum, ← Finset.sum_mul, ← ofReal_sum]

/-- **The index is constant** near a point at which the two subspaces have only the multiples of one
common vector, if this vector is continued. -/
theorem eventually_lineIndex_eq {L : S → Set (F → ℂ)} {V : C(S, unitaryGroup (Fin g) ℂ)}
    (hV : ∀ p, HasMatrix a b (v p) (V p).1 (L p)) {A : S → ℝ} (hA : IsArgument a b v L A)
    (hL : ∀ p, ∀ z ∈ L p, IsCrossed (character (v p)) z) {c : S → F → ℂ} (hc : Continuous c)
    (hcL : ∀ p, c p ∈ L p)
    (hcS : ∀ p, c p ∈
      angleSide a b (v p) (Function.update 1 j (X p)) (Function.update 0 j (Y p))) {p₀ : S}
    (hc₀ : c p₀ ≠ 0)
    (hclean : ∀ z ∈ L p₀, z ∈ angleSide a b (v p₀) (Function.update 1 j (X p₀))
      (Function.update 0 j (Y p₀)) → ∃ r : ℂ, z = r • c p₀) :
    ∀ᶠ p in 𝓝 p₀, lineIndex a b j (v p) (L p) (A p) (X p) (Y p) =
      lineIndex a b j (v p₀) (L p₀) (A p₀) (X p₀) (Y p₀) := by
  obtain ⟨W, hW⟩ := exists_hasMatrix_angleSide ha hb hX hY hva hvb hvj h
  have hvb' (i : Fin g) : Continuous fun p => v p (.ofMul (b i)) := by
    rcases eq_or_ne i j with rfl | hi
    · exact hvj
    · simpa only [hvb i hi] using continuous_const
  have hc₁ : coordinate a b (v p₀) 1 (c p₀) ≠ 0 := fun h0 => hc₀ (eq_of_coordinate_eq ha hb
    (hL p₀ _ (hcL p₀)) (fun _ _ => by simp) (by rw [h0, map_zero])
    (by rw [(hV p₀).2 _ (hcL p₀), h0, mulVec_zero, map_zero]))
  have key := eventually_sub_phase_eq (V := V) (W := W) V.continuous W.continuous hA.1
    (continuous_finsetSum _ fun i _ => continuous_lineArgument hX hY hva hvj h i)
    (fun p => Circle.ext (by
      rw [Circle.coe_exp]
      exact (hA.det_eq (hV p)).trans (by push_cast; rfl))) (fun p => (hW p).2)
    (c := fun p => coordinate a b (v p) 1 (c p)) (continuous_coordinate hva hvb' hc (.inl rfl))
    (fun p => (hV p).mulVec_coordinate (hW p).1 (hcL p) (hcS p)) hc₁
    ((hV p₀).isFixedProjection ha hb (hW p₀).1 (hL p₀) (fun z hz => hz.1) (hcL p₀) (hcS p₀) hclean)
  filter_upwards [key] with p hp
  rw [lineIndex, lineIndex, (hV p).meetingAngle_eq (hW p).1, (hV p₀).meetingAngle_eq (hW p₀).1]
  exact hp

end Family

/-- Two lines at a point of the torus that is not central are the same. -/
theorem IsSidePoint.exists_smul {x y X Y X' Y' : ℝ} (h : IsSidePoint x y X Y)
    (h' : IsSidePoint x y X' Y') (h0 : Real.sin (2 * π * x) ≠ 0 ∨ Real.sin (2 * π * y) ≠ 0) :
    ∃ r > 0, X' = r * X ∧ Y' = r * Y := by
  have h1 := h.mul_sin
  have h2 := h'.mul_sin
  have h3 : X * Y' = X' * Y := by
    rcases h0 with h0 | h0
    · exact mul_right_cancel₀ h0 (by linear_combination X' * h1 - X * h2)
    · exact mul_right_cancel₀ h0 (by linear_combination Y' * h1 - Y * h2)
  rcases h.fst_nonneg.lt_or_eq with hX | hX
  · refine ⟨X' / X, div_pos (h'.fst_nonneg.lt_of_ne' fun h4 => ?_) hX, by field_simp, ?_⟩
    · rw [h4, zero_mul] at h3
      exact h'.ne_zero.elim (fun h => h h4) fun h => h ((mul_eq_zero.1 h3).resolve_left hX.ne')
    · field_simp
      linarith
  · have hY : Y ≠ 0 := h.ne_zero.resolve_left fun h => h hX.symm
    rw [← hX, zero_mul, eq_comm, mul_eq_zero, or_iff_left hY] at h3
    have hY' : Y' ≠ 0 := h'.ne_zero.resolve_left fun h => h h3
    exact ⟨Y' / Y, div_pos_of_neg_of_neg (h'.snd_nonpos.lt_of_ne hY') (h.snd_nonpos.lt_of_ne hY),
      by rw [h3, ← hX, mul_zero], by field_simp⟩

/-- The index depends on the line alone. -/
theorem lineIndex_smul {v : Additive F →+ ℝ} {L : Set (F → ℂ)} {A r : ℝ} (hr : 0 < r) (X Y : ℝ) :
    lineIndex a b j v L A (r * X) (r * Y) = lineIndex a b j v L A X Y := by
  have h1 : arg ((r * X : ℝ) + (r * Y : ℝ) * I) = arg (X + Y * I) :=
    (congrArg arg (by push_cast; ring)).trans (arg_real_mul (X + Y * I) hr)
  have h2 : angleSide a b v (Function.update 1 j (r * X)) (Function.update 0 j (r * Y)) =
      angleSide a b v (Function.update 1 j X) (Function.update 0 j Y) := by
    have h3 (i : Fin g) (z : ℂ × ℂ) : (∃ c : ℂ, z = c • angleVector (v (.ofMul (a i)))
        (v (.ofMul (b i))) (Function.update (1 : Fin g → ℝ) j (r * X) i)
          (Function.update (0 : Fin g → ℝ) j (r * Y) i)) ↔ ∃ c : ℂ, z = c • angleVector
            (v (.ofMul (a i))) (v (.ofMul (b i))) (Function.update (1 : Fin g → ℝ) j X i)
              (Function.update (0 : Fin g → ℝ) j Y i) := by
      rcases eq_or_ne i j with rfl | hi
      · have h4 : angleVector (v (.ofMul (a i))) (v (.ofMul (b i))) (r * X) (r * Y) =
            (r : ℂ) • angleVector (v (.ofMul (a i))) (v (.ofMul (b i))) X Y := by
          ext <;> simp [angleVector, mul_assoc]
        have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
        simp only [Function.update_self, h4]
        exact ⟨fun ⟨c, hc⟩ => ⟨c * r, by rw [hc, smul_smul]⟩,
          fun ⟨c, hc⟩ => ⟨c / r, by rw [hc, smul_smul, div_mul_cancel₀ _ hr']⟩⟩
      · simp [hi]
    simp only [angleSide, h3]
  simp only [lineIndex, lineArgument, sideAngle, h1, h2]

/-- The members of a space of crossed homomorphisms that has a matrix. -/
theorem HasMatrix.mem_iff (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {w : Additive F →+ ℝ} {L : Set (F → ℂ)} {V : Matrix (Fin g) (Fin g) ℂ}
    (hV : HasMatrix a b w V L) (hL : ∀ z ∈ L, IsCrossed (character w) z) {z : F → ℂ} :
    z ∈ L ↔ IsCrossed (character w) z ∧ coordinate a b w (-1) z = V *ᵥ coordinate a b w 1 z := by
  refine ⟨fun hz => ⟨hL z hz, hV.2 z hz⟩, fun ⟨h1, h2⟩ => ?_⟩
  obtain ⟨y, hy, h3⟩ : coordinate a b w 1 z ∈ coordinate a b w 1 '' L := by rw [hV.1]; trivial
  rwa [← eq_of_coordinate_eq ha hb (hL y hy) h1 h3 (by rw [hV.2 y hy, h3, h2])]

/-- A product of lines is closed under multiplication by scalars. -/
theorem smul_mem_angleSide {v : Additive F →+ ℝ} {X Y : Fin g → ℝ} {z : F → ℂ}
    (hz : z ∈ angleSide a b v X Y) (r : ℂ) : r • z ∈ angleSide a b v X Y := by
  refine ⟨hz.1.smul r, fun i => ?_⟩
  obtain ⟨c, hc⟩ := hz.2 i
  refine ⟨r * c, ?_⟩
  rw [mul_smul, ← hc]
  ext <;> simp [handleValue] <;> ring

/-- If a space has no common vectors with one product of lines, all vectors in common with the
product of lines that differs on one handle are multiples of one. -/
theorem HasMatrix.exists_smul_eq (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
    {w : Additive F →+ ℝ} {L : Set (F → ℂ)} {V : Matrix (Fin g) (Fin g) ℂ}
    (hV : HasMatrix a b w V L) (hL : ∀ z ∈ L, IsCrossed (character w) z)
    (h : ∀ z ∈ L, z ∈ angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0) → z = 0)
    {c : F → ℂ} (hc₀ : c ≠ 0) (hc : c ∈ L) {X Y : ℝ}
    (hc' : c ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) {z : F → ℂ}
    (hz : z ∈ L) (hz' : z ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) :
    ∃ r : ℂ, z = r • c := by
  have hsub (r : ℂ) (y y' : F → ℂ) (i : Fin g) : handleValue a b (character w) (y - r • y') i =
      handleValue a b (character w) y i - r • handleValue a b (character w) y' i := by
    ext <;> simp [handleValue] <;> ring
  have key (r : ℂ) {y y' : F → ℂ} (hy : y ∈ L) (hy' : y' ∈ L)
      (h1 : y ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y))
      (h2 : y' ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y))
      (h3 : handleValue a b (character w) y j = r • handleValue a b (character w) y' j) :
      y = r • y' := by
    have h4 : IsCrossed (character w) (y - r • y') := by
      simpa [sub_eq_add_neg] using (hL y hy).add ((hL y' hy').smul (-r))
    refine sub_eq_zero.1 (h _ ((hV.mem_iff ha hb hL).2 ⟨h4, ?_⟩) ⟨h4, fun i => ?_⟩)
    · rw [map_sub, map_sub, map_smul, map_smul, hV.2 y hy, hV.2 y' hy', mulVec_sub, mulVec_smul]
    · rw [hsub]
      rcases eq_or_ne i j with rfl | hi
      · exact ⟨0, by rw [h3, sub_self, zero_smul]⟩
      · obtain ⟨c, hc⟩ := h1.2 i
        obtain ⟨c', hc'⟩ := h2.2 i
        refine ⟨c - r * c', ?_⟩
        rw [hc, hc', smul_smul, ← sub_smul]
        simp [hi]
  obtain ⟨d, hd⟩ := hc'.2 j
  obtain ⟨d', hd'⟩ := hz'.2 j
  have hd0 : d ≠ 0 := fun h0 => hc₀ (by
    simpa using key 0 hc hc hc' hc' (by rw [hd, h0, zero_smul, smul_zero]))
  exact ⟨d' / d, key _ hz hc hz' hc' (by rw [hd, hd', smul_smul, div_mul_cancel₀ _ hd0])⟩

section Vertex

/-- The sine as a multiple of its argument. -/
theorem sin_eq_mul_sinc (t : ℝ) : Real.sin t = t * Real.sinc t := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [Real.sinc_of_ne_zero ht, mul_div_cancel₀ _ ht]

variable {w ℓ : Additive F →+ ℝ} (hw : w (.ofMul (a j)) = 0 ∧ |w (.ofMul (b j))| = 1 / 2 ∨
    |w (.ofMul (a j))| = 1 / 2 ∧ w (.ofMul (b j)) = 0)
include hw

/-- At a vertex the values on the two generators are `1` and `-1`. -/
theorem cos_sin_vertex : Real.sin (2 * π * w (.ofMul (a j))) = 0 ∧
    Real.sin (2 * π * w (.ofMul (b j))) = 0 ∧
    Real.cos (2 * π * w (.ofMul (a j))) = -Real.cos (2 * π * w (.ofMul (b j))) ∧
    (Real.cos (2 * π * w (.ofMul (a j))) = 1 ∨ Real.cos (2 * π * w (.ofMul (a j))) = -1) ∧
    |w (.ofMul (a j)) + w (.ofMul (b j))| = 1 / 2 := by
  have h1 {t : ℝ} (ht : |t| = 1 / 2) : Real.sin (2 * π * t) = 0 ∧ Real.cos (2 * π * t) = -1 := by
    rcases (abs_eq (by norm_num)).1 ht with rfl | rfl
    · rw [show 2 * π * (1 / 2) = π by ring]
      simp
    · rw [show 2 * π * -(1 / 2) = -π by ring]
      simp
  rcases hw with ⟨h2, h3⟩ | ⟨h3, h2⟩
  · rw [h2, (h1 h3).1, (h1 h3).2, zero_add]
    simpa using h3
  · rw [h2, (h1 h3).1, (h1 h3).2, add_zero]
    simpa using h3

/-- The argument of a line at a vertex. -/
theorem sum_lineArgument_vertex (X Y : ℝ) : ∑ i, lineArgument a b j w X Y i =
    ∑ i, lineArgument a b j w 1 0 i - arg (X + Y * I) / π := by
  have h1 (X Y : ℝ) : sideAngle (w (.ofMul (a j))) (w (.ofMul (b j))) X Y =
      -1 - arg (X + Y * I) / π := by
    rcases hw with ⟨h2, h3⟩ | ⟨h3, h2⟩
    · rw [sideAngle, h2, h3]
      norm_num
    · rw [sideAngle, h2, h3]
      norm_num
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have h2 : ∑ i ∈ Finset.univ.erase j, lineArgument a b j w X Y i =
      ∑ i ∈ Finset.univ.erase j, lineArgument a b j w 1 0 i :=
    Finset.sum_congr rfl fun i hi => by
      simp only [lineArgument, if_neg (Finset.ne_of_mem_erase hi)]
  rw [h2, lineArgument, lineArgument, if_pos rfl, if_pos rfl, h1, h1]
  simp
  ring

variable (hwb : ∀ i ≠ j, w (.ofMul (b i)) = 0)
include hwb

/-- The logarithm of a one-parameter group, as a crossed homomorphism of a central character. -/
theorem coe_mem_angleSide (h : ∀ γ, (character w γ : ℂ) ^ 2 = 1)
    (hℓb : ∀ i ≠ j, ℓ (.ofMul (b i)) = 0) : (fun γ => (ℓ (.ofMul γ) : ℂ)) ∈
      angleSide a b w (Function.update 1 j (ℓ (.ofMul (a j))))
        (Function.update 0 j (-ℓ (.ofMul (b j)))) := by
  obtain ⟨hx, hy, hxy, hx1, -⟩ := cos_sin_vertex hw
  have hE (t : ℝ) : exp (2 * π * t * I) = Real.cos (2 * π * t) + Real.sin (2 * π * t) * I := by
    rw [exp_mul_I]
    push_cast
    rfl
  refine ⟨fun γ δ => ?_, fun i => ?_⟩
  · simp [h γ]
  · have h1 : ℓ (.ofMul (SU2Rep.commutatorProd a b i)) = 0 := by
      have h2 : AddMonoidHom.toMultiplicativeRight ℓ (SU2Rep.commutatorProd a b i) = 1 := by
        rw [SU2Rep.map_commutatorProd,
          SU2Rep.commutatorProd_eq_one_of_commute _ _ fun i => mul_comm _ _]
      exact h2
    simp only [handleValue, h1, ofReal_zero, zero_div, zero_mul, sub_zero, angleVector, hE]
    rcases eq_or_ne i j with rfl | hi
    · refine ⟨Real.cos (2 * π * w (.ofMul (a i))), ?_⟩
      rw [hx, hy, Function.update_self, Function.update_self]
      have h3 : (Real.cos (2 * π * w (.ofMul (a i))) : ℂ) ^ 2 = 1 := by
        rcases hx1 with h3 | h3 <;> rw [h3] <;> simp
      have h4 : Real.cos (2 * π * w (.ofMul (b i))) = -Real.cos (2 * π * w (.ofMul (a i))) := by
        rw [hxy, neg_neg]
      rw [h4]
      generalize Real.cos (2 * π * w (.ofMul (a i))) = C at h3
      ext
      · simp only [Prod.smul_fst, smul_eq_mul, ofReal_zero]
        linear_combination (-(ℓ (.ofMul (a i)) : ℂ)) * h3
      · simp only [Prod.smul_snd, smul_eq_mul]
        push_cast
        linear_combination (-(ℓ (.ofMul (b i)) : ℂ)) * h3
    · refine ⟨ℓ (.ofMul (a i)) / exp (2 * π * w (.ofMul (a i)) * I), ?_⟩
      rw [← hE, hℓb i hi, hwb i hi]
      ext <;> simp [hi]

variable (ha : a = fun i => B (.inl i)) (hb : b = fun i => B (.inr i))
include ha hb

/-- The average of the indices of the two other sides at a vertex. -/
theorem two_mul_lineIndex_vertex {L : Set (F → ℂ)} {V : unitaryGroup (Fin g) ℂ}
    (hV : HasMatrix a b w V.1 L) (hL : ∀ z ∈ L, IsCrossed (character w) z) {c : F → ℂ}
    (hc₀ : c ≠ 0) (hc : c ∈ L)
    (h : (∀ z ∈ L, z ∈ angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0) → z = 0) ∨
      ∀ X Y : ℝ, 0 ≤ X → Y ≤ 0 → X ≠ 0 ∨ Y ≠ 0 →
        c ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) ∧
        ∀ z ∈ L, z ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) →
          ∃ r : ℂ, z = r • c) {X Y A : ℝ} (hX : 0 < X) (hY : Y < 0)
    (hc' : c ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y)) :
    2 * lineIndex a b j w L A X Y = lineIndex a b j w L A 1 0 + lineIndex a b j w L A 0 (-1) := by
  obtain ⟨hx, hy, -, -, hxy⟩ := cos_sin_vertex hw
  have h1 : arg ((0 : ℝ) + (-1 : ℝ) * I) / π = -(1 / 2) := by
    have h3 : ((0 : ℝ) + (-1 : ℝ) * I : ℂ) = -I := by push_cast; ring
    have := Real.pi_ne_zero
    rw [h3, arg_neg_I]
    field_simp
  rw [lineIndex, lineIndex, lineIndex, sum_lineArgument_vertex hw X Y,
    sum_lineArgument_vertex hw 0 (-1), h1]
  rcases h with h | h
  · have h2 := meetingAngle_vertex ha hb hwb hx hy hxy hV hL hX hY hc hc' hc₀ h
    linarith
  · have h2 := meetingAngle_vertex_of_ne ha hb hwb hx hy hxy hV hL hc h hX.le hY.le (.inl hX.ne')
    have h3 := meetingAngle_vertex_of_ne ha hb hwb hx hy hxy hV hL hc h le_rfl
      (Y := -1) (by norm_num) (.inr (by norm_num))
    rw [h1] at h3
    linarith

/-- **The index near a vertex** is the average of the indices of the two other sides at the
vertex. -/
theorem eventually_two_mul_lineIndex_eq (hℓb : ∀ i ≠ j, ℓ (.ofMul (b i)) = 0)
    (hP : 0 < ℓ (.ofMul (a j))) (hQ : 0 < ℓ (.ofMul (b j))) {L : ℝ → Set (F → ℂ)}
    {V : C(ℝ, unitaryGroup (Fin g) ℂ)} (hV : ∀ s : ℝ, HasMatrix a b (w + s • ℓ) (V s).1 (L s))
    {A : ℝ → ℝ} (hA : IsArgument a b (fun s : ℝ => w + s • ℓ) L A)
    (hL : ∀ s : ℝ, ∀ z ∈ L s, IsCrossed (character (w + s • ℓ)) z)
    (hLc : ∀ (s : ℝ) (r : ℂ), (fun γ => r * ((character (w + s • ℓ) γ : ℂ) ^ 2 - 1)) ∈ L s)
    (h₁ : (∀ γ, (character w γ : ℂ) ^ 2 = 1) → (fun γ => (ℓ (.ofMul γ) : ℂ)) ∈ L 0 ∧
      ∀ z ∈ L 0, z ∈ angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0) → z = 0)
    (h₂ : (∃ γ, (character w γ : ℂ) ^ 2 ≠ 1) → ∀ X Y : ℝ, 0 ≤ X → Y ≤ 0 → X ≠ 0 ∨ Y ≠ 0 →
      ∀ z ∈ L 0, z ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) →
        ∃ r : ℂ, z = r • fun γ => (character w γ : ℂ) ^ 2 - 1) :
    ∀ᶠ s : ℝ in 𝓝 0, s ≠ 0 → ∀ X Y, IsSidePoint ((w + s • ℓ) (.ofMul (a j)))
      ((w + s • ℓ) (.ofMul (b j))) X Y → 2 * lineIndex a b j (w + s • ℓ) (L s) (A s) X Y =
        lineIndex a b j w (L 0) (A 0) 1 0 + lineIndex a b j w (L 0) (A 0) 0 (-1) := by
  obtain ⟨hx, hy, hxy, hx1, -⟩ := cos_sin_vertex hw
  set P := ℓ (.ofMul (a j)) with hPdef
  set Q := ℓ (.ofMul (b j)) with hQdef
  let X (s : ℝ) : ℝ := P * Real.sinc (2 * π * (s * P))
  let Y (s : ℝ) : ℝ := -(Q * Real.sinc (2 * π * (s * Q)))
  have hsinc := Real.continuous_sinc
  have hXc : Continuous X := by fun_prop
  have hYc : Continuous Y := by fun_prop
  have hX0 : X 0 = P := by simp [X]
  have hY0 : Y 0 = -Q := by simp [Y]
  -- the lines of conjugation
  have hsa (s : ℝ) : Real.sin (2 * π * (w + s • ℓ) (.ofMul (a j))) =
      Real.cos (2 * π * w (.ofMul (a j))) * (2 * π * s * X s) := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul, ← hPdef, mul_add,
      Real.sin_add, hx, sin_eq_mul_sinc (2 * π * (s * P))]
    simp only [X]
    ring
  have hsb (s : ℝ) : Real.sin (2 * π * (w + s • ℓ) (.ofMul (b j))) =
      Real.cos (2 * π * w (.ofMul (a j))) * (2 * π * s * Y s) := by
    rw [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul, ← hQdef, mul_add,
      Real.sin_add, hy, sin_eq_mul_sinc (2 * π * (s * Q)), hxy]
    simp only [Y]
    ring
  have hXY (s : ℝ) : X s * Real.sin (2 * π * (w + s • ℓ) (.ofMul (b j))) =
      Y s * Real.sin (2 * π * (w + s • ℓ) (.ofMul (a j))) := by
    rw [hsa, hsb]
    ring
  let S : Set ℝ := {s | IsSidePoint ((w + s • ℓ) (.ofMul (a j))) ((w + s • ℓ) (.ofMul (b j)))
    (X s) (Y s)}
  have hv0 : w + (0 : ℝ) • ℓ = w := by rw [zero_smul, add_zero]
  have h0 : (0 : ℝ) ∈ S := by
    change IsSidePoint ((w + (0 : ℝ) • ℓ) _) ((w + (0 : ℝ) • ℓ) _) _ _
    rw [hv0, hX0, hY0]
    refine ⟨?_, ?_, ?_, hP.le, by linarith, .inl hP.ne', by rw [hx, hy, mul_zero, mul_zero]⟩
    · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, abs_zero]; norm_num
      · exact h3.le
    · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · exact h4.le
      · rw [h4, abs_zero]; norm_num
    · rcases hw with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [h3, h4]
  -- the common vectors
  obtain ⟨c, hc, hcL, hcS, hc₀, hclean⟩ : ∃ c : ℝ → F → ℂ, Continuous c ∧ (∀ s, c s ∈ L s) ∧
      (∀ s ∈ S, c s ∈ angleSide a b (w + s • ℓ) (Function.update 1 j (X s))
        (Function.update 0 j (Y s))) ∧ c 0 ≠ 0 ∧
      ((∀ z ∈ L 0, z ∈ angleSide a b w (Function.update 1 j 1) (Function.update 0 j 0) → z = 0) ∨
        ∀ X Y : ℝ, 0 ≤ X → Y ≤ 0 → X ≠ 0 ∨ Y ≠ 0 →
          c 0 ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) ∧
          ∀ z ∈ L 0, z ∈ angleSide a b w (Function.update 1 j X) (Function.update 0 j Y) →
            ∃ r : ℂ, z = r • c 0) := by
    have hχS (s : ℝ) (hs : s ∈ S) : (fun γ => (character (w + s • ℓ) γ : ℂ) ^ 2 - 1) ∈
        angleSide a b (w + s • ℓ) (Function.update 1 j (X s)) (Function.update 0 j (Y s)) := by
      refine sq_sub_one_mem_angleSide (fun i => ?_) fun i => ?_
      · rcases eq_or_ne i j with rfl | hi
        · simpa using hXY s
        · simp [hi, hwb i hi, hℓb i hi]
      · rcases eq_or_ne i j with rfl | hi
        · simpa using hs.ne_zero
        · simp [hi]
    have hχ (s : ℝ) (γ : F) : (character (w + s • ℓ) γ : ℂ) ^ 2 =
        (character w γ : ℂ) ^ 2 * exp ((2 * π * (s * ℓ (.ofMul γ)) : ℝ) * I) ^ 2 := by
      rw [character_add, MonoidHom.mul_apply, Circle.coe_mul, mul_pow]
      rw [← Circle.coe_exp]
      rfl
    by_cases hcent : ∀ γ, (character w γ : ℂ) ^ 2 = 1
    · obtain ⟨h4, h5⟩ := h₁ hcent
      have key (s : ℝ) (γ : F) : (character (w + s • ℓ) γ : ℂ) ^ 2 - 1 = (4 * π * s * I) *
          ((ℓ (.ofMul γ) * Real.sinc (2 * π * (s * ℓ (.ofMul γ))) : ℝ) *
            exp ((2 * π * (s * ℓ (.ofMul γ)) : ℝ) * I)) := by
        rw [hχ, hcent, one_mul]
        set θ := 2 * π * (s * ℓ (.ofMul γ)) with hθ
        have h6 : (Real.sin θ : ℂ) = 2 * π * (s * ℓ (.ofMul γ)) * Real.sinc θ := by
          rw [sin_eq_mul_sinc θ]
          push_cast
          rw [hθ]
          push_cast
          ring
        have h7 : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
          exact_mod_cast Real.sin_sq_add_cos_sq θ
        rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, ofReal_mul]
        linear_combination (2 * I * (Real.cos θ + Real.sin θ * I)) * h6 + h7 -
          (Real.sin θ : ℂ) ^ 2 * I_sq
      refine ⟨fun s γ => (ℓ (.ofMul γ) * Real.sinc (2 * π * (s * ℓ (.ofMul γ))) : ℝ) *
        exp ((2 * π * (s * ℓ (.ofMul γ)) : ℝ) * I), continuous_pi fun γ => by fun_prop,
        fun s => ?_, fun s hs => ?_, fun h6 => ?_, .inl h5⟩
      · rcases eq_or_ne s 0 with rfl | hs0
        · simpa using h4
        · have h6 : (4 * π * s * I : ℂ) ≠ 0 := by
            have := Real.pi_ne_zero
            simp [hs0, this]
          convert hLc s (4 * π * s * I)⁻¹ using 1
          funext γ
          rw [key, inv_mul_cancel_left₀ h6]
      · rcases eq_or_ne s 0 with rfl | hs0
        · simp only [zero_mul, mul_zero, Real.sinc_zero, mul_one, ofReal_zero, exp_zero, hv0, hX0,
            hY0]
          exact coe_mem_angleSide hw hwb hcent hℓb
        · have h6 : (4 * π * s * I : ℂ) ≠ 0 := by
            have := Real.pi_ne_zero
            simp [hs0, this]
          convert smul_mem_angleSide (hχS s hs) (4 * π * s * I)⁻¹ using 1
          funext γ
          rw [Pi.smul_apply, smul_eq_mul, key, inv_mul_cancel_left₀ h6]
      · have h7 := congrFun h6 (a j)
        simp [← hPdef, hP.ne'] at h7
    · push Not at hcent
      refine ⟨fun s γ => (character (w + s • ℓ) γ : ℂ) ^ 2 - 1, ?_, fun s => ?_, hχS, ?_, .inr ?_⟩
      · simp only [hχ]
        exact continuous_pi fun γ => by fun_prop
      · simpa using hLc s 1
      · obtain ⟨γ, hγ⟩ := hcent
        intro h6
        have h7 : (character (w + (0 : ℝ) • ℓ) γ : ℂ) ^ 2 - 1 = 0 := congrFun h6 γ
        rw [hv0] at h7
        exact hγ (sub_eq_zero.1 h7)
      · intro X Y hX hY hXY0
        simp only [hv0]
        refine ⟨sq_sub_one_mem_angleSide (fun i => ?_) (fun i => ?_), h₂ hcent X Y hX hY hXY0⟩
        · rcases eq_or_ne i j with rfl | hi
          · rw [hx, hy, mul_zero, mul_zero]
          · simp [hi, hwb i hi]
        · rcases eq_or_ne i j with rfl | hi
          · simpa using hXY0
          · simp [hi]
  have hclean' : ∀ z ∈ L 0, z ∈ angleSide a b w (Function.update 1 j P) (Function.update 0 j (-Q)) →
      ∃ r : ℂ, z = r • c 0 := by
    have h3 := hcS 0 h0
    have h4 := hV 0
    have h5 := hL 0
    rw [hv0] at h3 h4 h5
    rw [hX0, hY0] at h3
    rcases hclean with h6 | h6
    · exact fun z hz hz' => h4.exists_smul_eq ha hb h5 h6 hc₀ (hcL 0) h3 hz hz'
    · exact (h6 P (-Q) hP.le (by linarith) (.inl hP.ne')).2
  have hvc (γ : F) : Continuous fun s : S => (w + (s : ℝ) • ℓ) (.ofMul γ) := by
    simp only [AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul]
    fun_prop
  have key := eventually_lineIndex_eq (S := S) (v := fun s => w + (s : ℝ) • ℓ) (X := fun s => X s)
    (Y := fun s => Y s) ha hb (by fun_prop) (by fun_prop) (fun i => hvc _)
    (fun i hi s => by simp [hwb i hi, hℓb i hi]) (hvc _) (fun s => s.2) (L := fun s => L s)
    (V := V.comp ⟨Subtype.val, continuous_subtype_val⟩) (fun s => hV s) (A := fun s => A s)
    (hA.comp continuous_subtype_val (fun _ => rfl) fun _ => rfl) (fun s => hL s)
    (c := fun s => c s) (hc.comp continuous_subtype_val) (fun s => hcL s) (fun s => hcS s s.2)
    (p₀ := ⟨0, h0⟩) hc₀ (by simpa only [hv0, hX0, hY0] using hclean')
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at key
  have hXpos : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < X s :=
    hXc.continuousAt.eventually (lt_mem_nhds (by rwa [hX0]))
  have hYneg : ∀ᶠ s in 𝓝 (0 : ℝ), Y s < 0 :=
    hYc.continuousAt.eventually (gt_mem_nhds (by rw [hY0]; linarith))
  filter_upwards [key, hXpos, hYneg] with s h3 h4 h5 hs X' Y' h'
  have hsS : s ∈ S := ⟨h'.fst_le_half, h'.snd_le_half, h'.signs, h4.le, h5.le, .inl h4.ne', hXY s⟩
  obtain ⟨r, hr, rfl, rfl⟩ := IsSidePoint.exists_smul hsS h' (.inl (by
    rw [hsa]
    have := Real.pi_ne_zero
    rcases hx1 with h6 | h6 <;> rw [h6] <;> simp [hs, h4.ne', this]))
  have hV0 := hV 0
  have hL0 := hL 0
  have hcS0 := hcS 0 h0
  rw [hv0] at hV0 hL0 hcS0
  rw [lineIndex_smul hr, h3 ⟨s, hsS⟩ rfl]
  change 2 * lineIndex a b j (w + (0 : ℝ) • ℓ) (L 0) (A 0) (X 0) (Y 0) = _
  rw [hv0]
  exact two_mul_lineIndex_vertex hw hwb ha hb hV0 hL0 hc₀ (hcL 0) hclean (by rwa [hX0])
    (by rw [hY0]; linarith) hcS0

end Vertex

end ComparisonTheorems.Walker
