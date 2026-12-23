/-
Stokes' formula for the pull-backs of the area form of the sphere by a map and by its image under
a field of rotations or of matrices of positive determinant.
-/
import Canon.Lemmas.Manifold.AngularVelocity
import Canon.Lemmas.Manifold.SmoothGramSchmidt
import Canon.Lemmas.SeibergWitten.AreaPrimitive

/-!
# The area form of the sphere and a change of frame

Let `e` be a smooth frame of a compact Hausdorff three-manifold without boundary, `η` a closed
one-form with smooth components in the frame and `n` a smooth map to the unit sphere of `ℝ³`,
with the pull-back `n^* σ` of the area form `σ` of the sphere
(`SeibergWitten.areaComponent`).

* `SeibergWitten.integral_sum_mul_areaComponent_sub_rows_eq_zero`: for a smooth moving
  orthonormal triple `q` of determinant one and the rotated map `n'' = (q j · n) j`, the
  integral of `η ∧ (n^* σ - n''^* σ)` vanishes: the two-form is exact
  (`Manifold.dotProduct_cross_frameDeriv_rows`).
* `SeibergWitten.integral_sum_mul_areaComponent_sub_eq_zero_of_smul`: the same for a second
  smooth unit map `n'` such that `n` is a positive multiple of `∑ i, n' i • a i`, with smooth
  maps `a i` of positive determinant: the unit vectors of the coordinates of a vector in two
  bases of the same orientation.  Orthonormalising `a` reduces this to a rotation and to two
  maps which are nowhere antipodal.
-/

open scoped Manifold ContDiff Topology
open Set Matrix Manifold MeasureTheory

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- **Stokes' formula for a map to the sphere and its rotation.**  On a compact Hausdorff
three-manifold without boundary with a smooth frame, let `η` be a closed one-form with smooth
components, `n` a smooth map to the unit sphere of `ℝ³` and `q` a smooth moving orthonormal
triple of determinant one.  For the rotated map `n'' = (q j · n) j`, the integral of
`η ∧ (n^* σ - n''^* σ)`, evaluated on the frame, vanishes, `σ` the area form of the sphere: the
two-form is the exterior derivative of the one-form with the components `n · w l`, `w` the
angular velocity of the triple. -/
theorem integral_sum_mul_areaComponent_sub_rows_eq_zero (he : IsLocalFrameOn I E ∞ e univ)
    {η : Fin 3 → M → ℝ} (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l))
    (hηcl : ∀ k x, frameCurl he η k x = 0) {n : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn1 : ∀ x, n x ⬝ᵥ n x = 1)
    {q : Fin 3 → M → Fin 3 → ℝ} (hq : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (q i))
    (hqo : ∀ x i j, q i x ⬝ᵥ q j x = if i = j then 1 else 0)
    (hdet : ∀ x, (Matrix.of fun i => q i x).det = 1) :
    ∫ x, ∑ k, η k x * (areaComponent e n (k + 1) (k + 2) x
      - areaComponent e (fun y j => q j y ⬝ᵥ n y) (k + 1) (k + 2) x) ∂frameVolume e = 0 := by
  have hE : ∀ l, ContMDiff I I.tangent ∞ fun x => (⟨x, e l x⟩ : TangentBundle I M) :=
    fun l => contMDiff_totalSpace_of_isLocalFrameOn he l
  have hβ : ∀ l, ContMDiff I 𝓘(ℝ) ∞ fun y => n y ⬝ᵥ angularVelocity e q l y :=
    fun l => contMDiff_dotProduct hn (contMDiff_angularVelocity hE hq l)
  have hpt : ∀ (k : Fin 3) (x : M), areaComponent e n (k + 1) (k + 2) x
      - areaComponent e (fun y j => q j y ⬝ᵥ n y) (k + 1) (k + 2) x =
      frameCurl he (fun l y => n y ⬝ᵥ angularVelocity e q l y) k x := by
    intro k x
    have h := dotProduct_cross_frameDeriv_rows he hq hqo hdet hn hn1 (k + 1) (k + 2) x
    unfold areaComponent frameCurl
    rw [h]
    ring
  simp only [hpt]
  exact (integral_sum_mul_frameCurl he hη hβ hηcl).2

/-- **Stokes' formula for two maps to the sphere related by a field of matrices of positive
determinant.**  On a compact Hausdorff three-manifold without boundary with a smooth frame, let
`η` be a closed one-form with smooth components and `n`, `n'` smooth maps to the unit sphere of
`ℝ³` such that `n` is at every point a positive multiple of `∑ i, n' i • a i`, for smooth maps
`a 0, a 1, a 2` to `ℝ³` with positive determinant.  Then the integral of
`η ∧ (n^* σ - n'^* σ)`, evaluated on the frame, vanishes.  Orthonormalising `a` gives a moving
orthonormal triple `q`; the map of the coordinates of `n` in `q` is a rotation of `n`, and is
nowhere antipodal to `n'`, because the matrix of `a` in `q` is triangular with positive
diagonal. -/
theorem integral_sum_mul_areaComponent_sub_eq_zero_of_smul (he : IsLocalFrameOn I E ∞ e univ)
    {η : Fin 3 → M → ℝ} (hη : ∀ l, ContMDiff I 𝓘(ℝ) ∞ (η l))
    (hηcl : ∀ k x, frameCurl he η k x = 0) {n n' : M → Fin 3 → ℝ}
    (hn : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n) (hn' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n')
    (hn1 : ∀ x, n x ⬝ᵥ n x = 1) (hn'1 : ∀ x, n' x ⬝ᵥ n' x = 1)
    {a : Fin 3 → M → Fin 3 → ℝ} (ha : ∀ i, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (a i))
    (hdet : ∀ x, 0 < a 0 x ⬝ᵥ (a 1 x ⨯₃ a 2 x))
    (hrel : ∀ x, ∃ c : ℝ, 0 < c ∧ n x = c • ∑ i, n' x i • a i x) :
    ∫ x, ∑ k, η k x * (areaComponent e n (k + 1) (k + 2) x
      - areaComponent e n' (k + 1) (k + 2) x) ∂frameVolume e = 0 := by
  obtain ⟨q, hq, hqo, -, hqa, hpos, hq1⟩ := exists_contMDiff_orthonormal_triangular I ha hdet
  have hqdet : ∀ x, (Matrix.of fun i => q i x).det = 1 := by
    intro x
    rw [← hq1 x, triple_product_eq_det]
    congr 1
    ext i j
    fin_cases i <;> rfl
  set n'' : M → Fin 3 → ℝ := fun y j => q j y ⬝ᵥ n y with hn''def
  have hn'' : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ n'' :=
    contMDiff_pi_space.2 fun j => contMDiff_dotProduct (hq j) hn
  have hn''1 : ∀ x, n'' x ⬝ᵥ n'' x = 1 := fun x => by
    rw [← hn1 x]
    exact dotProduct_coord_self_of_orthonormal (hqo x) (n x)
  have hna : ∀ x, 1 + n'' x ⬝ᵥ n' x ≠ 0 := by
    intro x
    obtain ⟨c, hc, hx⟩ := hrel x
    exact one_add_dotProduct_coord_ne_zero_of_triangular (hqo x) (hqa x) (hpos x) (hn'1 x) hc hx
      (hn1 x)
  -- the rotation step and the step of two maps which are nowhere antipodal
  have h1 := integral_sum_mul_areaComponent_sub_rows_eq_zero he hη hηcl hn hn1 hq hqo hqdet
  have h2 := integral_sum_mul_areaComponent_sub_eq_zero he hη hηcl hn'' hn' hn''1 hn'1
    isOpen_univ isOpen_empty (union_empty univ) (f := fun _ => 0) (fun x hx => hx.elim)
    (fun l x hx => hx.elim) (m := 1) (p := fun i => if i = 0 then n'' else n')
    (fun i _ x _ => by
      by_cases hi : i = 0
      · simpa only [if_pos hi] using hn'' x
      · simpa only [if_neg hi] using hn' x)
    (fun i _ x _ => by
      by_cases hi : i = 0
      · simpa only [if_pos hi] using hn''1 x
      · simpa only [if_neg hi] using hn'1 x)
    (fun x _ => rfl) (fun x _ => rfl)
    (fun i hi x _ => by
      have hi0 : i = 0 := by omega
      subst hi0
      simpa using hna x)
  have hint : ∀ {N N' : M → Fin 3 → ℝ}, ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N →
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ N' →
      Integrable (fun x => ∑ k, η k x * (areaComponent e N (k + 1) (k + 2) x
        - areaComponent e N' (k + 1) (k + 2) x)) (frameVolume e) := by
    intro N N' hN hN'
    have := isLocallyFiniteMeasure_frameVolume he
    exact (continuous_finsetSum _ fun k _ => (hη k).continuous.mul
      ((contMDiff_areaComponent he hN _ _).continuous.sub
        (contMDiff_areaComponent he hN' _ _).continuous)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum : (fun x => ∑ k, η k x * (areaComponent e n (k + 1) (k + 2) x
      - areaComponent e n' (k + 1) (k + 2) x)) = fun x =>
      ∑ k, η k x * (areaComponent e n (k + 1) (k + 2) x
        - areaComponent e n'' (k + 1) (k + 2) x)
      + ∑ k, η k x * (areaComponent e n'' (k + 1) (k + 2) x
        - areaComponent e n' (k + 1) (k + 2) x) := by
    funext x
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum, integral_add (hint hn hn'') (hint hn'' hn'), h1, h2, add_zero]

end SeibergWitten
