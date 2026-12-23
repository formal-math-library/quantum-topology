/-
The surgery invariant of the 3-sphere for the graded lines of order three.
-/
import Canon.Lemmas.Braid.ClosureInertia
import Canon.Lemmas.CGP.EmptyLink
import Canon.Lemmas.Braid.ClosureSurgeryBasic
import Canon.Lemmas.GukovManolescu.PlumbedUnimodular
import Canon.Lemmas.ShortProofs.SurgeryInvariant.TernaryLines

/-!
# The 3-sphere and the lines of order three

* `ShortProofs.SurgeryTernary.isUnit_det_of_isXBraidSurgery`: a braid that presents the 3-sphere
  has a unimodular linking matrix.
* `ShortProofs.SurgeryTernary.isXSurgeryInvariant_sphere`: every presentation of the 3-sphere
  gives the value `(√3)⁻¹`, so this is its surgery invariant.
-/

noncomputable section

open CategoryTheory MonoidalCategory TensorCat groupCohomology
  groupCohomology.mulAbelianCocycles₃
open CategoryTheory.PivotalCategoryB (scalarTrace scalarDim)
open ReshetikhinTuraev (Component)
open scoped Manifold ContDiff

namespace ShortProofs.SurgeryTernary

variable {X : Type} [TopologicalSpace X] {x : X}

/-- A braid that presents the 3-sphere has a linking matrix of determinant `±1`. -/
theorem isUnit_det_of_isXBraidSurgery {G : Type} [Group G]
    {φ : FundamentalGroup.Concat X x ≃* G} {n : ℕ} {w : List (Fin (n - 1) × Bool)}
    {t : Fin n → G} {d : Component w → G}
    {o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)}
    (h : DefectTQFT.IsXBraidSurgery φ w t d o g) :
    IsUnit (ReshetikhinTuraev.linkingMatrix w).det := by
  obtain ⟨-, m, f, L, T, σ, hL, hT, hσ, -⟩ := h
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have hu := hσ.isUnit_det_linkingMatrix
  have hF : Braid.IsFramedClosure w
      (⟨L.toSphere, fun c => (T.corePair c).sphereLinkingNumber 0 1⟩ :
        Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
      (fun c => Component.mk w (f c)) :=
    ⟨f, L, hL, Knot.Link.IsotopicB.refl _, fun _ => rfl, hT⟩
  have he : L.toSphere.linkingMatrix (fun c => (T.corePair c).sphereLinkingNumber 0 1) =
      (ReshetikhinTuraev.linkingMatrix w).submatrix (Equiv.ofBijective _ hF.bijective)
        (Equiv.ofBijective _ hF.bijective) := by
    ext a b
    exact hF.linkingMatrix_apply a b
  rwa [he, Matrix.det_submatrix_equiv_self] at hu

/-- The identity `(-i√3)^(m - 2q) √3^(-(m - 2q) - m - 1) (i√3)^m (-1)^q = (√3)⁻¹`. -/
theorem normalise (m q : ℕ) :
    (-(Complex.I * root)) ^ ((m : ℤ) - 2 * q) * root ^ (-((m : ℤ) - 2 * q) - m - 1) *
      ((Complex.I * root) ^ m * (-1) ^ q) = root⁻¹ := by
  have hr := root_ne_zero
  have hI := Complex.I_ne_zero
  have hN : -(Complex.I * root) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hI hr)
  have h : ((m : ℤ) - 2 * q) = (m : ℤ) - ((2 * q : ℕ) : ℤ) := by push_cast; ring
  rw [h, zpow_sub₀ hN, zpow_natCast, zpow_natCast,
    show -((m : ℤ) - ((2 * q : ℕ) : ℤ)) - m - 1 = ((2 * q : ℕ) : ℤ) - ((2 * m + 1 : ℕ) : ℤ) by
      push_cast; ring,
    zpow_sub₀ hr, zpow_natCast, zpow_natCast]
  have e1 : (-(Complex.I * root)) ^ (2 * q) = (-1) ^ q * root ^ (2 * q) := by
    rw [pow_mul, neg_sq, mul_pow, Complex.I_sq, mul_pow, ← pow_mul]
  have e2 : (-(Complex.I * root)) ^ m * (Complex.I * root) ^ m = root ^ (2 * m) := by
    rw [← mul_pow, pow_mul]
    congr 1
    linear_combination -(root ^ 2) * Complex.I_sq
  rw [e1, pow_succ]
  field_simp
  linear_combination e2

variable (φ : FundamentalGroup.Concat X x ≃* Unit)
  (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
  (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X))

/-- Every presentation of the 3-sphere has the value `(√3)⁻¹`. -/
theorem xSurgeryValue_eq {n : ℕ} {w : List (Fin (n - 1) × Bool)} {t : Fin n → Unit}
    {d : Component w → Unit} (h : DefectTQFT.IsXBraidSurgery φ w t d o g)
    (N : Unit → ℕ) (R : ∀ a, Fin (N a) → Lines)
    (hR : ∀ a, ternary.grading.IsRepresentativeSimples ℂ a (R a)) :
    DefectTQFT.xSurgeryValue ℂ ternary root N R (fun a => (hR a).mem) w t d h.1 = root⁻¹ := by
  choose e he using fun a => exists_equiv_lines (hR a)
  have hA := ReshetikhinTuraev.linkingMatrix_isSymm w
  obtain ⟨hdet, hcard⟩ := det_eq_neg_one_pow_negInertia hA (isUnit_det_of_isXBraidSurgery h)
  set A := ReshetikhinTuraev.linkingMatrix w with hAdef
  set q := (A.map (Int.cast : ℤ → ℝ)).negInertia with hq
  set B := A.map (Int.cast : ℤ → ZMod 3) with hBdef
  have hBdet : B.det = (-1) ^ q := by
    rw [hBdef, ← Int.cast_det, hdet]
    push_cast
    rfl
  have hB0 : B.det ≠ 0 := hBdet ▸ pow_ne_zero _ (by decide)
  have hsum : ∑ l : ∀ c, Fin (N (d c)), (∏ c, scalarDim ℂ (R (d c) (l c))) *
      DefectTQFT.colouredBraidTrace ternary w t d (fun c => R (d c) (l c))
        (fun c => (hR (d c)).mem (l c)) h.1 =
      (Complex.I * root) ^ Fintype.card (Component w) * (-1) ^ q := by
    refine (Fintype.sum_equiv (Equiv.piCongrRight fun c => e (d c)) _
      (fun v => (char (v ⬝ᵥ B.mulVec v) : ℂ)) fun l => ?_).trans ?_
    · rw [Finset.prod_congr rfl fun c _ => scalarDim_of_isLine (he (d c) (l c)).1,
        Finset.prod_const_one, one_mul]
      exact colouredBraidTrace_ternary t d _ (fun c => e (d c) (l c))
        (fun c => he (d c) (l c)) _ _
    · rw [sum_char_dotProduct (hA.map _) hB0, hBdet]
      exact congrArg (_ * ·) ((map_pow signHom (-1) q).trans
        (congrArg (· ^ q) (by
          show (((-1 : ZMod 3).valMinAbs : ℤ) : ℂ) = -1
          rw [show (-1 : ZMod 3).valMinAbs = -1 from rfl, Int.cast_neg, Int.cast_one])))
  have hσ : ReshetikhinTuraev.braidClosureValue.signature w =
      (Fintype.card (Component w) : ℤ) - 2 * q := by
    unfold ReshetikhinTuraev.braidClosureValue.signature Matrix.signature
    rw [← hcard, ← hAdef, ← hq]
    push_cast
    ring
  unfold DefectTQFT.xSurgeryValue
  rw [hsum, hσ, (neutralGaussSum_ternary (hR 1)).2]
  exact normalise _ _

/-- The identity presents the 3-sphere, with any map, by the empty braid. -/
theorem exists_isXBraidSurgery (g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, X)) :
    ∃ (w : List (Fin (0 - 1) × Bool)) (t : Fin 0 → Unit) (d : Component w → Unit),
      DefectTQFT.IsXBraidSurgery φ w t d (Manifold.sphereOrientation 3) g := by
  let L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0 :=
    { toFun := fun i => i.elim0
      contMDiff' := fun i => i.elim0
      periodic' := fun i => i.elim0
      mfderiv_ne_zero' := fun i => i.elim0
      injective' := fun i => i.elim0 }
  have hL : Braid.IsClosedBraidFrom ([] : List (Fin (0 - 1) × Bool)) (fun i => i.elim0) L :=
    ⟨fun i => i.elim0, fun i => i.elim0⟩
  refine ⟨[], fun i => i.elim0, fun _ => (), rfl, 0, fun i => i.elim0, L, ?_⟩
  rw [show L.toSphere = CGP.emptyLink from Knot.Link.ext fun i => i.elim0]
  exact ⟨CGP.emptyTube, id, hL, fun i => i.elim0,
    CGP.isSurgeryMap_id_emptyTube, g, ContinuousMap.Homotopic.refl g, fun i => i.elim0⟩

/-- **The surgery invariant of the 3-sphere.**  For the lines of order three with the rank `√3`
it is `(√3)⁻¹`, whatever the map. -/
theorem isXSurgeryInvariant_sphere :
    DefectTQFT.IsXSurgeryInvariant ℂ ternary root φ (Manifold.sphereOrientation 3) g root⁻¹ := by
  intro z'
  constructor
  · rintro ⟨N, R, hR, n, w, t, d, h, -, -, -, rfl⟩
    exact xSurgeryValue_eq φ _ g h N R hR
  · rintro rfl
    choose N R hR using isGModular_ternary.1.exists_simples
    obtain ⟨w, t, d, h⟩ := exists_isXBraidSurgery φ g
    exact ⟨N, R, hR, 0, w, t, d, h, isGModular_ternary, isNeutralRank_root,
      Subtype.connectedSpace (isConnected_sphere (by simp [← Module.finrank_eq_rank]) _ zero_le_one),
      (xSurgeryValue_eq φ _ g h N R hR).symm⟩

end ShortProofs.SurgeryTernary

end
