/-
Towers in the “to” homology of manifolds with first Betti number one.
-/
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Flavours
import Canon.Lemmas.MonopoleFloer.BlownUp.GenericSection
import Canon.Lemmas.MonopoleFloer.BlownUp.Orientations
import Canon.Lemmas.MonopoleFloer.ChernClass
import Canon.Lemmas.MonopoleFloer.Complex.Towers
import Canon.Lemmas.MonopoleFloer.Degrees.Exists
import Canon.Lemmas.MonopoleFloer.Push.CheckComplex
import Canon.Lemmas.MonopoleFloer.Reducible.CosineData
import Canon.Lemmas.MonopoleFloer.Reducible.CosineZeros
import Canon.Lemmas.MonopoleFloer.Reducible.HarmonicLine
import Canon.Lemmas.MonopoleFloer.Reducible.HighDegrees
import Canon.Lemmas.MonopoleFloer.Reducible.UnitEntries
import Canon.Lemmas.MonopoleFloer.Unique
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology

/-!
# Towers in the “to” homology

Let the first Betti number of a closed three-manifold be one.  For a torsion class there are data
with two reducible connections up to gauge.  In high degrees the “to” complex is a tower above each
of them, and the differential has one entry at most from each degree, which is a unit.  So the
homology is free in high degrees, and the action is bijective there.  If it is zero in high degrees
the “to” homology is finitely generated, otherwise it has towers.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_forall_isUnit`: the differential in high degrees.
* `MonopoleFloer.not_hasNoTowers_of_isCheckHomology`: the “to” homology is finitely generated or has
  towers.
-/

open scoped Manifold ContDiff Real Polynomial
open Set Manifold MonopoleFloer Finsupp HeegaardFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {h : D.Slice → Fin 3 → ℝ}

/-- **The differential in high degrees** has one entry at most from each degree, and this is a
unit. -/
theorem exists_forall_isUnit (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)
    (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    {deg : D.BlownUpClass → ℤ}
    (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg) :
    ∃ M : ℤ, ∀ x y : D.CheckClass, M ≤ deg x → D.checkDifferential d (single x 1) y ≠ 0 →
      IsUnit (D.checkDifferential d (single x 1) y) ∧ ∀ x' y' : D.CheckClass, deg x' = deg x →
        D.checkDifferential d (single x' 1) y' ≠ 0 → x' = x ∧ y' = y := by
  obtain ⟨hn, -⟩ := isGradedCount hdeg d σ
  obtain ⟨Z, ℓ, t, -, hz, hg, ht, hγ⟩ := exists_stableTowers hf ha d σ hdeg
  obtain ⟨M, hM⟩ := exists_forall_notMem ha hdeg
  have hδ (x y : D.CheckClass) : D.checkDifferential d (single x 1) y = checkMatrix _ _
      (unstableClasses _ _ _) (integralRigid d) (integralRigidReducible d) x y :=
    matrixEndomorphism_single_apply ((finite_checkClass hdeg (deg x - 1)).subset fun y hy =>
      (hn.degree_of_checkMatrix_ne_zero hy).le) y
  -- the entries in high degrees
  have hv {x y : D.CheckClass} (hx : M + 1 ≤ deg x) (h : D.checkDifferential d (single x 1) y ≠ 0) :
      deg y = deg x - 1 ∧ D.checkDifferential d (single x 1) y = integralRigidReducible d x y ∧
        ∃ a b m n, (t (a, m) : D.BlownUpClass) = x ∧ (t (b, n) : D.BlownUpClass) = y ∧ a ≠ b ∧
          ℓ b < ℓ a := by
    rw [hδ] at h ⊢
    have hy := hn.degree_of_checkMatrix_ne_zero h
    have hxO := (hM x (by omega)).1
    have hxS := x.2.resolve_left hxO
    have hyS := y.2.resolve_left (hM y (by omega)).1
    have h1 : checkMatrix _ _ (unstableClasses _ _ _) (integralRigid d) (integralRigidReducible d)
        x y = integralRigidReducible d x y := by
      rw [checkMatrix, if_neg hxO, if_pos hyS, finsum_mem_of_eqOn_zero fun c hc => ?_, sub_zero]
      refine mul_eq_zero_of_left (not_not.1 fun h => ?_) _
      exact (hM c (by have := hn.unstable x c hxS hc h; omega)).2 hc
    rw [h1] at h
    obtain ⟨⟨a, m⟩, ha⟩ := t.surjective ⟨x, hxS⟩
    obtain ⟨⟨b, n⟩, hb⟩ := t.surjective ⟨y, hyS⟩
    replace ha : (t (a, m) : D.BlownUpClass) = x := congrArg Subtype.val ha
    replace hb : (t (b, n) : D.BlownUpClass) = y := congrArg Subtype.val hb
    obtain ⟨-, γ, h2, -⟩ := nonempty_of_integralRigidReducible_ne_zero d h
    have hne : b ≠ a := by
      rintro rfl
      have h3 := (ht b m).1
      have h4 := (ht b n).1
      rw [ha] at h3
      rw [hb] at h4
      have h5 : deg y = deg x - 1 := hy
      omega
    exact ⟨hy, h1, a, b, m, n, ha, hb, hne.symm,
      (hγ (a, m) (b, n) γ (by rwa [ha, hb])).resolve_right hne⟩
  -- there are two connections at most
  have hZ {a b : Z} (hab : a ≠ b) (c : Z) : c = a ∨ c = b := by
    let κ (a : Z) := Real.cos (2 * π * torusCoordinates D.frame ![h] a 0)
    have h1 (a : Z) : κ a = 1 ∨ κ a = -1 :=
      Real.sin_eq_zero_iff_cos_eq.1 (hh.sin_eq_zero hf (hz a)).2
    have h2 {a b : Z} (h : κ a = κ b) : a = b := by
      obtain ⟨g, hg', hgab⟩ := hh.exists_gaugeField_eq D.contMDiff_field D.field_ne_zero D.isTame hf
        (hz a) (hz b) h
      exact hg a b g hg' hgab
    have h3 : κ a ≠ κ b := fun h => hab (h2 h)
    refine (?_ : κ c = κ a ∨ κ c = κ b).imp h2 h2
    obtain h4 | h4 := h1 a <;> obtain h5 | h5 := h1 b <;> obtain h6 | h6 := h1 c <;>
      rw [h4, h5] at h3 ⊢ <;> rw [h6] <;>
        first | exact .inl rfl | exact .inr rfl | exact absurd rfl h3
  refine ⟨M + 1, fun x y hx hxy => ?_⟩
  obtain ⟨hy, h1, a, b, m, n, hxa, hyb, hab, hl⟩ := hv hx hxy
  refine ⟨?_, fun x' y' hx' hxy' => ?_⟩
  · rw [h1] at hxy ⊢
    exact (integralRigidReducible_eq_zero_or_isUnit ha hh (hxa ▸ (t (a, m)).2)
      (hyb ▸ (t (b, n)).2) hf d).resolve_left hxy
  · obtain ⟨hy', -, a', b', m', n', ha', hb', hab', hl'⟩ := hv (hx'.symm ▸ hx) hxy'
    obtain ⟨rfl, rfl⟩ : a' = a ∧ b' = b := by
      obtain rfl | rfl := hZ hab a' <;> obtain rfl | rfl := hZ hab b'
      · exact absurd rfl hab'
      · exact ⟨rfl, rfl⟩
      · exact absurd hl hl'.not_gt
      · exact absurd rfl hab'
    have h2 (c : Z) {k l : ℕ} {z w : D.CheckClass} (hz : (t (c, k) : D.BlownUpClass) = z)
        (hw : (t (c, l) : D.BlownUpClass) = w) (h : deg z = deg w) : z = w := by
      have h3 := (ht c k).1
      have h4 := (ht c l).1
      rw [hz] at h3
      rw [hw] at h4
      obtain rfl : k = l := by omega
      exact Subtype.ext (hz.symm.trans hw)
    exact ⟨h2 a' ha' hxa hx', h2 b' hb' hyb (by rw [hy', hx', hy])⟩

/-- **The homology is finitely generated** if it has no towers. -/
theorem finite_polynomialHomology_of_hasNoTowers
    (hh : IsCosineAt D.isLocalFrameOn D.perturbation h)
    (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    {deg : D.BlownUpClass → ℤ}
    (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg)
    (hC : IsGradedComplex (fun x : D.CheckClass => deg x) (D.checkDifferential d)
      (D.checkAction d σ))
    (h0 : HasNoTowers (polynomialHomology (D.checkAction d σ) (D.checkDifferential d))) :
    Module.Finite ℤ (polynomialHomology (D.checkAction d σ) (D.checkDifferential d)) := by
  obtain ⟨M₁, h1⟩ := exists_bijOn hf ha d σ hdeg
  obtain ⟨M₂, h2⟩ := exists_forall_isUnit hh hf ha d σ hdeg
  obtain ⟨N, m, h0⟩ := h0
  refine hC.finite_polynomialHomology (M := max M₁ M₂) (r := 2 ^ N) (m := m)
    (fun n hn => h1 n (by omega)) (fun n hn v hv hr =>
      hC.hasDegree_differential.mem_range_of_smul_mem (pow_ne_zero N two_ne_zero)
        (fun x y hx hxy => ?_) hv hr) fun c => by rw [map_pow]; exact h0 c
  obtain ⟨h3, h4⟩ := h2 x y (by omega) hxy
  exact ⟨h3, fun x' y' hx' => h4 x' y' (hx'.trans hx.symm)⟩

end FurtherProofs.MonopoleKnot.SliceDatum

namespace MonopoleFloer

/-- **The “to” homology has towers** if it is not finitely generated, for a manifold whose first
Betti number is one. -/
theorem not_hasNoTowers_of_isCheckHomology {Y : Type} [TopologicalSpace Y] [T2Space Y]
    [CompactSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
    (hb : AlgebraicTopology.bettiNumber 1 Y = 1) {V : ModuleCat.{0} ℤ[X]}
    (hV : IsCheckHomology o s V) (hfin : ¬ Module.Finite ℤ V) : ¬ HasNoTowers V := by
  intro h0
  have := hV.1
  by_cases hc : ∃ (θ : Y → ℂ) (k : ℤ), k ≠ 0 ∧ HasChernValue o s θ k
  · obtain ⟨θ, k, hk, hθ⟩ := hc
    obtain ⟨e, he, N, m, -, -, -, ⟨g⟩⟩ := exists_floerData hk hθ hV
    have := N.isRegular.finite_criticalClass
    have : Module.Finite ℤ (matrixModuleHomology N.count m) :=
      finite_polynomialHomology ⊤ fun v hv => ⟨v, trivial, hv, by simp⟩
    exact hfin (.equiv g.toAddEquiv.toIntLinearEquiv)
  borelize Y
  obtain ⟨-, e, he, u, -, ⟨ho, ⟨hu, hs⟩, hus, -⟩, -⟩ := id hV
  have hf := (hasFlatConnection_or_exists_hasChernValue he ho hu hs hus).resolve_right hc
  obtain ⟨q, h, hq, ha, hh⟩ := exists_isCosineAt hus hu.2.1 hf (finrank_harmonicForms_eq_one he hb)
  obtain ⟨d⟩ := nonempty_orientationData hus hu.2.1 hq ha.1
  obtain ⟨σ, hσ⟩ := exists_isGenericSection hus hu.2.1 hq ha (Classical.arbitrary Y)
  let D : SliceDatum := ⟨Y, e, he, u, hus, hu.2.1, q, hq, univ, fun _ _ _ _ => trivial⟩
  let V' := polynomialHomology (D.checkAction d ⟨σ, hσ⟩) (D.checkDifferential d)
  have hV' : IsCheckHomology o s V' :=
    ⟨this, e, he, u, q, ⟨ho, ⟨hu, hs⟩, hus, hq, ha⟩, d, _, ⟨σ, hσ⟩, ⟨LinearEquiv.refl _ _⟩⟩
  obtain ⟨φ⟩ := nonempty_linearEquiv_of_isCheckHomology hV hV'
  obtain ⟨deg, hdeg, -⟩ := SliceDatum.exists_isDegree_lifts (D := D) hf ha
  have hC := SliceDatum.isGradedComplex_of_hasFlatConnection (D := D) hf ha d ⟨σ, hσ⟩ hdeg
  have := D.finite_polynomialHomology_of_hasNoTowers hh hf ha d ⟨σ, hσ⟩ hdeg hC (h0.congr φ)
  exact hfin (.equiv φ.symm.toAddEquiv.toIntLinearEquiv)

end MonopoleFloer
