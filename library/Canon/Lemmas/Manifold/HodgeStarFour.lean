/-
The Hodge star of two-forms in dimension four.
-/
import Canon.Lemmas.Manifold.HodgeStarTopForms

/-!
# The Hodge star of two-forms of a four-manifold

In a positively oriented orthonormal basis `b 0, b 1, b 2, b 3` the Hodge star of a two-form `a`
takes on `(b 2, b 3)`, `(b 3, b 1)`, `(b 1, b 2)` the values of `a` on `(b 0, b 1)`, `(b 0, b 2)`,
`(b 0, b 3)`, and conversely.  In particular it is an involution, and a form equal to its star is
determined by three values.

## Main results

* `Manifold.hodgeStar_two_form_four_apply`: the values, for every even permutation of the basis.
* `Manifold.hodgeStar_hodgeStar_two_form_four`: the star is an involution on two-forms.
* `Manifold.hodgeStar_two_form_eq_self_iff`: the fixed forms in an oriented orthonormal basis.
-/

open Module
open scoped RealInnerProductSpace Manifold ContDiff Bundle

noncomputable section

namespace ContinuousAlternatingMap

variable {W : Type*} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A two-form changes sign when its arguments are exchanged. -/
theorem apply_pair_swap (a : W [⋀^Fin 2]→L[ℝ] V) (x y : W) : a ![y, x] = -a ![x, y] := by
  have h := a.toAlternatingMap.map_swap ![x, y] (show (0 : Fin 2) ≠ 1 by decide)
  rwa [show ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] from
    funext fun t => by fin_cases t <;> rfl] at h

/-- A two-form is determined by its values on the increasing pairs of vectors of a basis. -/
theorem ext_pair_of_basis {ι : Type*} [LinearOrder ι] (b : Basis ι ℝ W)
    {a a' : W [⋀^Fin 2]→L[ℝ] V} (h : ∀ i j, i < j → a ![b i, b j] = a' ![b i, b j]) :
    a = a' := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    (Basis.ext_alternating b fun v hv => ?_)
  rw [show (fun i => b (v i)) = ![b (v 0), b (v 1)] from funext fun t => by fin_cases t <;> rfl]
  change a ![b (v 0), b (v 1)] = a' ![b (v 0), b (v 1)]
  rcases lt_or_gt_of_ne fun hc : v 0 = v 1 => absurd (hv hc) (show (0 : Fin 2) ≠ 1 by decide)
    with hlt | hlt
  · exact h _ _ hlt
  · rw [a.apply_pair_swap, a'.apply_pair_swap, h _ _ hlt]

end ContinuousAlternatingMap

namespace Orientation

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  {n : ℕ} [Fact (finrank ℝ W = n)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- In dimension four the Hodge star of a two-form takes on the last two vectors of an
orthonormal basis of volume one the value of the form on the first two. -/
theorem hodgeStar_two_form_four_apply_of_orthonormal (o : Orientation ℝ W (Fin n))
    (h : 2 + 2 = n) (b : OrthonormalBasis (Fin 4) ℝ W) (hvol : o.volumeFormL h b = 1)
    (a : W [⋀^Fin 2]→L[ℝ] V) : o.hodgeStar 2 a ![b 2, b 3] = a ![b 0, b 1] := by
  have h1 : o.hodgeStar 2 a = ((2 : ℕ).factorial : ℝ)⁻¹ •
      ∑ f : Fin 2 → Fin (finrank ℝ W),
        ((o.volumeFormL h).iteratedCurryLeft (stdOrthonormalBasis ℝ W ∘ f)).smulRight
          (a (stdOrthonormalBasis ℝ W ∘ f)) := dif_pos h
  set s := stdOrthonormalBasis ℝ W with hs
  have h2 : ∀ x y, o.volumeFormL h ![x, y, b 2, b 3] =
      ⟪b 0, x⟫ * ⟪b 1, y⟫ - ⟪b 1, x⟫ * ⟪b 0, y⟫ := fun x y => by
    rw [volumeFormL_eq_det o h b hvol, Matrix.det_succ_row_zero]
    simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, b.inner_eq_ite]
    ring
  rw [h1, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.sum_apply,
    ← (finTwoArrowEquiv (Fin (finrank ℝ W))).symm.sum_comp, Fintype.sum_prod_type]
  have h3 : ∀ j k : Fin (finrank ℝ W),
      (((o.volumeFormL h).iteratedCurryLeft (s ∘ (finTwoArrowEquiv _).symm (j, k))).smulRight
        (a (s ∘ (finTwoArrowEquiv _).symm (j, k)))) ![b 2, b 3] =
      (⟪b 0, s j⟫ * ⟪b 1, s k⟫) • a ![s j, s k] -
        (⟪b 1, s j⟫ * ⟪b 0, s k⟫) • a ![s j, s k] := fun j k => by
    have hf : s ∘ (finTwoArrowEquiv _).symm (j, k) = ![s j, s k] := by
      funext t
      fin_cases t <;> rfl
    rw [ContinuousAlternatingMap.smulRight_apply, hf, ← sub_smul]
    exact congrArg (· • a ![s j, s k]) (h2 (s j) (s k))
  simp only [h3, Finset.sum_sub_distrib]
  rw [hs, sum_inner_mul_inner_smul_apply, sum_inner_mul_inner_smul_apply,
    a.apply_pair_swap (b 0) (b 1), Nat.factorial_two, Nat.cast_ofNat, sub_neg_eq_add,
    ← two_smul ℝ, smul_smul]
  norm_num

end Orientation

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (g : Bundle.ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x))
  (o : Orientation I M) (h4 : finrank ℝ E = 4)

/-- Every tangent space of an oriented Riemannian four-manifold has a positively oriented
orthonormal basis. -/
theorem exists_orthonormal_oriented_basis_four (x : M) :
    ∃ B : Basis (Fin 4) ℝ (TangentSpace I x),
      (∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0) ∧
        (B.reindex (finCongr h4.symm)).orientation = o.toFun x := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have : NeZero (finrank ℝ E) := ⟨by omega⟩
  let e : OrthonormalBasis (Fin (finrank ℝ E)) ℝ (TangentSpace I x) :=
    ((stdOrthonormalBasis ℝ (TangentSpace I x)).reindex
      (finCongr (show finrank ℝ (TangentSpace I x) = finrank ℝ E from rfl))).adjustToOrientation
        (o.toFun x)
  refine ⟨(e.reindex (finCongr h4)).toBasis, fun i j => ?_, ?_⟩
  · change ⟪(e.reindex (finCongr h4)).toBasis i, (e.reindex (finCongr h4)).toBasis j⟫ = _
    rw [OrthonormalBasis.coe_toBasis, OrthonormalBasis.inner_eq_ite]
  · have h : (e.reindex (finCongr h4)).toBasis.reindex (finCongr h4.symm) = e.toBasis :=
      Basis.eq_of_apply_eq fun i => by simp
    rw [h]
    exact OrthonormalBasis.orientation_adjustToOrientation _ _

variable {x : M} (B : Basis (Fin 4) ℝ (TangentSpace I x))
  (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then 1 else 0)
  (ho : (B.reindex (finCongr h4.symm)).orientation = o.toFun x)

include hB ho in
/-- The Hodge star of a two-form on an oriented Riemannian four-manifold: for an even permutation
`σ` of a positively oriented orthonormal basis its value on `(B (σ 2), B (σ 3))` is the value of
the form on `(B (σ 0), B (σ 1))`. -/
theorem hodgeStar_two_form_four_apply (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V)
    (σ : Equiv.Perm (Fin 4)) (hσ : Equiv.Perm.sign σ = 1) :
    hodgeStar g o 2 a x ![B (σ 2), B (σ 3)] = a x ![B (σ 0), B (σ 1)] := by
  let _ : Bundle.RiemannianBundle (fun x : M => TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  have : Fact (finrank ℝ (TangentSpace I x) = finrank ℝ E) := ⟨rfl⟩
  have : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  have hon : Orthonormal ℝ B := orthonormal_iff_ite.mpr hB
  have hon' : Orthonormal ℝ (B.reindex (finCongr h4.symm)) := by
    rw [Basis.coe_reindex]
    exact hon.comp _ (finCongr h4.symm).symm.injective
  have h : 2 + 2 = finrank ℝ E := h4.symm
  have hvol : (o.toFun x).volumeFormL h B = 1 := by
    change (o.toFun x).volumeForm (B ∘ Fin.cast h.symm) = 1
    rw [(o.toFun x).volumeForm_robust ((B.reindex (finCongr h4.symm)).toOrthonormalBasis hon')
      (by rw [Basis.toBasis_toOrthonormalBasis]; exact ho), Basis.toBasis_toOrthonormalBasis]
    have h1 : (B ∘ Fin.cast h.symm) = ⇑(B.reindex (finCongr h4.symm)) := by
      funext j
      rw [Basis.reindex_apply]
      rfl
    rw [h1, Basis.det_self]
  have hvolσ : (o.toFun x).volumeFormL h
      ((B.toOrthonormalBasis hon).reindex σ.symm) = 1 := by
    rw [OrthonormalBasis.coe_reindex, Equiv.symm_symm, Basis.coe_toOrthonormalBasis]
    refine (((o.toFun x).volumeFormL h).toAlternatingMap.map_perm B σ).trans ?_
    rw [hσ, one_smul]
    exact hvol
  have key := (o.toFun x).hodgeStar_two_form_four_apply_of_orthonormal h
    ((B.toOrthonormalBasis hon).reindex σ.symm) hvolσ (a x)
  simp only [OrthonormalBasis.coe_reindex, Equiv.symm_symm, Basis.coe_toOrthonormalBasis,
    Function.comp_apply] at key
  exact key

include hB ho in
/-- The six values of the Hodge star of a two-form in a positively oriented orthonormal basis of
a four-manifold: `⋆` exchanges the pairs `01 ↔ 23`, `02 ↔ 31`, `03 ↔ 12`. -/
theorem hodgeStar_two_form_four_values (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) :
    (hodgeStar g o 2 a x ![B 2, B 3] = a x ![B 0, B 1] ∧
      hodgeStar g o 2 a x ![B 0, B 1] = a x ![B 2, B 3]) ∧
    (hodgeStar g o 2 a x ![B 3, B 1] = a x ![B 0, B 2] ∧
      hodgeStar g o 2 a x ![B 0, B 2] = a x ![B 3, B 1]) ∧
    (hodgeStar g o 2 a x ![B 1, B 2] = a x ![B 0, B 3] ∧
      hodgeStar g o 2 a x ![B 0, B 3] = a x ![B 1, B 2]) := by
  have key : ∀ (σ : Equiv.Perm (Fin 4)) (p q r s : Fin 4),
      Equiv.Perm.sign σ = 1 ∧ σ 0 = p ∧ σ 1 = q ∧ σ 2 = r ∧ σ 3 = s →
        hodgeStar g o 2 a x ![B r, B s] = a x ![B p, B q] := by
    rintro σ p q r s ⟨hs, rfl, rfl, rfl, rfl⟩
    exact hodgeStar_two_form_four_apply g o h4 B hB ho a σ hs
  exact ⟨⟨key 1 0 1 2 3 (by decide),
      key (Equiv.swap 0 2 * Equiv.swap 1 3) 2 3 0 1 (by decide)⟩,
    ⟨key (Equiv.swap 1 3 * Equiv.swap 1 2) 0 2 3 1 (by decide),
      key (Equiv.swap 0 2 * Equiv.swap 0 3) 3 1 0 2 (by decide)⟩,
    ⟨key (Equiv.swap 1 2 * Equiv.swap 1 3) 0 3 1 2 (by decide),
      key (Equiv.swap 0 1 * Equiv.swap 1 2) 1 2 0 3 (by decide)⟩⟩

include h4 in
/-- On two-forms of an oriented Riemannian four-manifold the Hodge star is an involution. -/
theorem hodgeStar_hodgeStar_two_form_four
    (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) :
    hodgeStar g o 2 (hodgeStar g o (k := 2) 2 a) = a := by
  funext x
  obtain ⟨B, hB, ho⟩ := exists_orthonormal_oriented_basis_four g o h4 x
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := hodgeStar_two_form_four_values g o h4 B hB ho a
  obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩, ⟨c5, c6⟩⟩ :=
    hodgeStar_two_form_four_values g o h4 B hB ho (hodgeStar g o (k := 2) 2 a)
  refine ContinuousAlternatingMap.ext_pair_of_basis B fun i j hij => ?_
  fin_cases i <;> fin_cases j <;> first
    | exact absurd hij (by decide)
    | exact c1.trans a2
    | exact c2.trans a1
    | exact c4.trans a3
    | exact c5.trans a6
    | exact c6.trans a5
    | exact ((hodgeStar g o 2 (hodgeStar g o (k := 2) 2 a) x).apply_pair_swap (B 3) (B 1)).trans
        ((congrArg (-·) (c3.trans a4)).trans ((a x).apply_pair_swap (B 3) (B 1)).symm)

include hB ho in
/-- A two-form is equal at a point to its Hodge star exactly when, in a positively oriented
orthonormal basis there, its values on the pairs `01`, `02`, `03` are those on `23`, `31`,
`12`. -/
theorem hodgeStar_two_form_eq_self_iff (a : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] V) :
    hodgeStar g o 2 a x = a x ↔
      a x ![B 0, B 1] = a x ![B 2, B 3] ∧ a x ![B 0, B 2] = a x ![B 3, B 1] ∧
        a x ![B 0, B 3] = a x ![B 1, B 2] := by
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, ⟨a5, a6⟩⟩ := hodgeStar_two_form_four_values g o h4 B hB ho a
  constructor
  · intro h
    rw [h] at a2 a4 a6
    exact ⟨a2, a4, a6⟩
  · rintro ⟨h1, h2, h3⟩
    refine ContinuousAlternatingMap.ext_pair_of_basis B fun i j hij => ?_
    fin_cases i <;> fin_cases j <;> first
      | exact absurd hij (by decide)
      | exact a1.trans h1
      | exact a2.trans h1.symm
      | exact a4.trans h2.symm
      | exact a5.trans h3
      | exact a6.trans h3.symm
      | exact ((hodgeStar g o 2 a x).apply_pair_swap (B 3) (B 1)).trans
          ((congrArg (-·) (a3.trans h2)).trans ((a x).apply_pair_swap (B 3) (B 1)).symm)

end Manifold

end
