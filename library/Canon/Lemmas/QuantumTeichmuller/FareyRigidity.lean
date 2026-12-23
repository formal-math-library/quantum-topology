/-
Rigidity of the Farey triangulation, and the symmetries of the Farey set of the sphere with three
punctures: those that fix the Farey triangulation, and all of them.
-/
import Canon.Lemmas.QuantumTeichmuller.ModularCurve

/-!
# Rigidity of the Farey triangulation

Two cusps are joined by an edge of the Farey triangulation when their primitive homogeneous
coordinates have determinant `1` or `-1`.  An edge with ends of coordinates `u` and `v` is a
side of exactly two triangles, with third vertices of coordinates `u + v` and `u - v`.  Hence a
permutation of the cusps that maps edges to edges and fixes the three vertices of one triangle
fixes every cusp: passing from a basis `(u, v)` to `(u, u ± v)` or `(u ± v, v)`, Euclid's
algorithm reaches every vector with coprime coordinates.

On the sphere with three punctures, a symmetry of the Farey set that fixes the Farey
triangulation with its indexed edges is therefore the action of an element of the fundamental
group: the mapping classes act freely on this triangulation.

A pair of cusps whose coordinates have determinant at least `3` in absolute value crosses one
of its translates under the fundamental group, by a transvection along a neighbour of one of
its ends.  Hence the edges of a triangulation of the sphere have determinant at most `2`, a
symmetry of the Farey set maps the edges of the Farey triangulation to edges of the Farey
triangulation, and every symmetry is the action of a matrix of the modular group.

## Main results

* `FareySet.Modular.eq_ofVec_add_or_sub`: the common neighbours of the two ends of an edge.
* `FareySet.Modular.eq_self_of_abs_det`: a permutation of the cusps that maps edges to edges
  and fixes `∞`, `0` and `1` is the identity.
* `FareySet.Modular.exists_eq_smulPerm_of_smul_thricePuncturedSphere`: a symmetry that fixes
  the Farey triangulation of the sphere with three punctures is a deck transformation.
* `FareySet.Modular.exists_mem_sanov_crosses`: pairs of cusps of determinant at least `3` cross
  a translate.
* `FareySet.Modular.exists_smul_thricePuncturedSphere_eq_reindex_of_mem`: every symmetry carries
  the Farey triangulation to a re-indexing of itself.
* `FareySet.Modular.exists_forall_apply_eq_smul`: every symmetry of the Farey set of the sphere
  with three punctures is the action of a matrix of the modular group.
-/

namespace FareySet

namespace Modular

open scoped MatrixGroups

open IdealTriangulation

/-- Two vectors with determinant `1` or `-1` have coprime coordinates. -/
theorem isCoprime_of_abs_det_eq_one {u v : ℤ × ℤ} (h : |det u v| = 1) :
    IsCoprime u.1 u.2 ∧ IsCoprime v.1 v.2 := by
  rcases (abs_eq zero_le_one).mp h with h | h
  · exact isCoprime_of_det_eq_one h
  · exact isCoprime_of_det_eq_neg_one h

/-- The common neighbours of the two ends of an edge of the Farey triangulation: if `u` and `v`
have determinant `1` or `-1`, a cusp joined by edges to the cusps of `u` and of `v` is the cusp
of `u + v` or the cusp of `u - v`. -/
theorem eq_ofVec_add_or_sub {u v : ℤ × ℤ} (huv : |det u v| = 1) {y : Cusp}
    (hu : |det (vec (ofVec u)) (vec y)| = 1) (hv : |det (vec (ofVec v)) (vec y)| = 1) :
    y = ofVec (u + v) ∨ y = ofVec (u - v) := by
  obtain ⟨hcu, hcv⟩ := isCoprime_of_abs_det_eq_one huv
  have hu' : |det u (vec y)| = 1 := by
    rw [← abs_det_vec_ofVec hcu (isCoprime_vec y), ofVec_vec]
    exact hu
  have hv' : |det v (vec y)| = 1 := by
    rw [← abs_det_vec_ofVec hcv (isCoprime_vec y), ofVec_vec]
    exact hv
  have h1 : det u v * (vec y).1 = -det v (vec y) * u.1 + det u (vec y) * v.1 := by
    simp only [det]
    ring
  have h2 : det u v * (vec y).2 = -det v (vec y) * u.2 + det u (vec y) * v.2 := by
    simp only [det]
    ring
  have key : (vec y = u + v ∨ vec y = -(u + v)) ∨ (vec y = u - v ∨ vec y = -(u - v)) := by
    rcases (abs_eq zero_le_one).mp huv with hD | hD <;>
      rcases (abs_eq zero_le_one).mp hu' with hβ | hβ <;>
      rcases (abs_eq zero_le_one).mp hv' with hα | hα <;>
      rw [hD, hα, hβ] at h1 h2
    · exact Or.inr (Or.inr (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inl (Or.inl (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inl (Or.inr (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inr (Or.inl (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inr (Or.inl (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inl (Or.inr (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inl (Or.inl (Prod.ext (by simp; linarith) (by simp; linarith)))
    · exact Or.inr (Or.inr (Prod.ext (by simp; linarith) (by simp; linarith)))
  rw [← ofVec_vec y]
  rcases key with (h | h) | (h | h)
  · exact Or.inl (by rw [h])
  · exact Or.inl (by rw [h, ofVec_neg])
  · exact Or.inr (by rw [h])
  · exact Or.inr (by rw [h, ofVec_neg])

section Rigidity

variable {ψ : Equiv.Perm Cusp}

/-- A permutation of the cusps that maps edges of the Farey triangulation to edges and fixes the
two ends of an edge and the third vertex `u + v` of one of its two triangles fixes the third
vertex `u - v` of the other. -/
theorem apply_ofVec_sub (hψ : ∀ x y, |det (vec x) (vec y)| = 1 →
    |det (vec (ψ x)) (vec (ψ y))| = 1) {u v : ℤ × ℤ} (huv : |det u v| = 1)
    (hu : ψ (ofVec u) = ofVec u) (hv : ψ (ofVec v) = ofVec v)
    (hadd : ψ (ofVec (u + v)) = ofVec (u + v)) : ψ (ofVec (u - v)) = ofVec (u - v) := by
  obtain ⟨hcu, hcv⟩ := isCoprime_of_abs_det_eq_one huv
  have h1 : |det u (u - v)| = 1 := by
    have e : det u (u - v) = -det u v := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e, abs_neg, huv]
  have h2 : |det v (u - v)| = 1 := by
    have e : det v (u - v) = -det u v := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e, abs_neg, huv]
  have hcs := (isCoprime_of_abs_det_eq_one h1).2
  have h3 := hψ (ofVec u) (ofVec (u - v)) (by rw [abs_det_vec_ofVec hcu hcs, h1])
  have h4 := hψ (ofVec v) (ofVec (u - v)) (by rw [abs_det_vec_ofVec hcv hcs, h2])
  rw [hu] at h3
  rw [hv] at h4
  rcases eq_ofVec_add_or_sub huv h3 h4 with h | h
  · exfalso
    have h5 : ofVec (u - v) = ofVec (u + v) := ψ.injective (h.trans hadd.symm)
    have h6 : |det u (u + v)| = 1 := by
      have e : det u (u + v) = det u v := by
        simp only [det, Prod.fst_add, Prod.snd_add]
        ring
      rw [e, huv]
    have hca := (isCoprime_of_abs_det_eq_one h6).2
    have h7 := (ofVec_eq_ofVec_iff (ne_zero_of_isCoprime hcs) (ne_zero_of_isCoprime hca)).mp h5
    have e : det (u - v) (u + v) = 2 * det u v := by
      simp only [det, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub]
      ring
    rw [e] at h7
    have h8 : det u v = 0 := by omega
    rw [h8] at huv
    norm_num at huv
  · exact h

/-- The same with the two triangles exchanged: a permutation of the cusps that maps edges to
edges and fixes the two ends of an edge and the vertex `u - v` fixes the vertex `u + v`. -/
theorem apply_ofVec_add (hψ : ∀ x y, |det (vec x) (vec y)| = 1 →
    |det (vec (ψ x)) (vec (ψ y))| = 1) {u v : ℤ × ℤ} (huv : |det u v| = 1)
    (hu : ψ (ofVec u) = ofVec u) (hv : ψ (ofVec v) = ofVec v)
    (hsub : ψ (ofVec (u - v)) = ofVec (u - v)) : ψ (ofVec (u + v)) = ofVec (u + v) := by
  have h := apply_ofVec_sub hψ (u := u) (v := -v) (by rw [det_neg_right, abs_neg, huv]) hu
    (by rw [ofVec_neg, hv]) (by rw [← sub_eq_add_neg, hsub])
  rwa [sub_neg_eq_add] at h

/-- Euclid's algorithm on the Farey triangulation: a permutation of the cusps that maps edges to
edges and fixes the vertices `u`, `v`, `u + v`, `u - v` of the two triangles of an edge fixes
the cusp of every combination `a • u + b • v` with coprime coefficients. -/
theorem apply_ofVec_combination (hψ : ∀ x y, |det (vec x) (vec y)| = 1 →
    |det (vec (ψ x)) (vec (ψ y))| = 1) (n : ℕ) :
    ∀ u v : ℤ × ℤ, |det u v| = 1 → ψ (ofVec u) = ofVec u → ψ (ofVec v) = ofVec v →
      ψ (ofVec (u + v)) = ofVec (u + v) → ψ (ofVec (u - v)) = ofVec (u - v) →
      ∀ a b : ℤ, IsCoprime a b → a.natAbs + b.natAbs ≤ n →
        ψ (ofVec (a • u + b • v)) = ofVec (a • u + b • v) := by
  induction n with
  | zero =>
    intro u v _ _ _ _ _ a b hab hn
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    rw [ha, hb] at hab
    exact absurd hab not_isCoprime_zero_zero
  | succ n ih =>
    intro u v huv hu hv hadd hsub a b hab hn
    have e1 : det u (u + v) = det u v := by
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring
    have e2 : det (u + v) v = det u v := by
      simp only [det, Prod.fst_add, Prod.snd_add]
      ring
    have e3 : det u (u - v) = -det u v := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]
      ring
    have e4 : det (u - v) v = det u v := by
      simp only [det, Prod.fst_sub, Prod.snd_sub]
      ring
    rcases eq_or_ne b 0 with hb | hb
    · rw [hb, isCoprime_zero_right, Int.isUnit_iff] at hab
      rcases hab with rfl | rfl
      · rw [hb, one_smul, zero_smul, add_zero, hu]
      · rw [hb, neg_one_smul, zero_smul, add_zero, ofVec_neg, hu]
    rcases eq_or_ne a 0 with ha | ha
    · rw [ha, isCoprime_zero_left, Int.isUnit_iff] at hab
      rcases hab with rfl | rfl
      · rw [ha, one_smul, zero_smul, zero_add, hv]
      · rw [ha, neg_one_smul, zero_smul, zero_add, ofVec_neg, hv]
    rcases lt_or_gt_of_ne (mul_ne_zero ha hb) with hneg | hpos
    · -- opposite signs
      rcases le_or_gt b.natAbs a.natAbs with hle | hlt
      · -- basis `(u, u - v)`
        have h5 : ψ (ofVec (u + (u - v))) = ofVec (u + (u - v)) :=
          apply_ofVec_add hψ (by rw [e3, abs_neg, huv]) hu hsub
            (by rw [sub_sub_cancel, hv])
        have h6 := ih u (u - v) (by rw [e3, abs_neg, huv]) hu hsub h5
          (by rw [sub_sub_cancel, hv]) (a + b) (-b)
          (by simpa using (IsCoprime.add_mul_right_left hab 1).neg_right)
          (by rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        have e : (a + b) • u + -b • (u - v) = a • u + b • v := by
          ext <;> simp <;> ring
        rwa [e] at h6
      · -- basis `(u - v, v)`
        have h5 : ψ (ofVec (u - v - v)) = ofVec (u - v - v) :=
          apply_ofVec_sub hψ (by rw [e4, huv]) hsub hv (by rw [sub_add_cancel, hu])
        have h6 := ih (u - v) v (by rw [e4, huv]) hsub hv (by rw [sub_add_cancel, hu]) h5
          a (a + b) (by simpa [add_comm] using IsCoprime.add_mul_left_right hab 1)
          (by rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        have e : a • (u - v) + (a + b) • v = a • u + b • v := by
          ext <;> simp <;> ring
        rwa [e] at h6
    · -- same sign
      rcases le_or_gt b.natAbs a.natAbs with hle | hlt
      · -- basis `(u, u + v)`
        have h5 : ψ (ofVec (u + (u + v))) = ofVec (u + (u + v)) :=
          apply_ofVec_add hψ (by rw [e1, huv]) hu hadd
            (by rw [sub_add_cancel_left, ofVec_neg, hv])
        have h6 := ih u (u + v) (by rw [e1, huv]) hu hadd h5
          (by rw [sub_add_cancel_left, ofVec_neg, hv]) (a - b) b
          (by simpa [sub_eq_add_neg] using IsCoprime.add_mul_right_left hab (-1))
          (by rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        have e : (a - b) • u + b • (u + v) = a • u + b • v := by
          ext <;> simp <;> ring
        rwa [e] at h6
      · -- basis `(u + v, v)`
        have h5 : ψ (ofVec (u + v + v)) = ofVec (u + v + v) :=
          apply_ofVec_add hψ (by rw [e2, huv]) hadd hv (by rw [add_sub_cancel_right, hu])
        have h6 := ih (u + v) v (by rw [e2, huv]) hadd hv h5
          (by rw [add_sub_cancel_right, hu]) a (b - a)
          (by simpa [sub_eq_add_neg, add_comm] using IsCoprime.add_mul_left_right hab (-1))
          (by rcases mul_pos_iff.mp hpos with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega)
        have e : a • (u + v) + (b - a) • v = a • u + b • v := by
          ext <;> simp <;> ring
        rwa [e] at h6

/-- Rigidity of the Farey triangulation: a permutation of the cusps that maps edges of the Farey
triangulation to edges and fixes the cusps `∞`, `0` and `1`, the vertices of a triangle, fixes
every cusp. -/
theorem eq_self_of_abs_det (hψ : ∀ x y, |det (vec x) (vec y)| = 1 →
    |det (vec (ψ x)) (vec (ψ y))| = 1) (hinf : ψ infty = infty)
    (h0 : ψ (ofRat 0) = ofRat 0) (h1 : ψ (ofRat 1) = ofRat 1) (x : Cusp) : ψ x = x := by
  have einf : ofVec (1, 0) = infty := ofVec_of_eq_zero rfl
  have e0 : ofVec (0, 1) = ofRat 0 := by
    rw [ofVec_of_ne_zero (by norm_num)]
    norm_num
  have e1 : ofVec ((1, 0) + (0, 1)) = ofRat 1 := by
    rw [ofVec_of_ne_zero (by norm_num)]
    norm_num
  have hdet : |det (1, 0) (0, 1)| = 1 := by
    simp [det]
  have hsub := apply_ofVec_sub hψ hdet (by rw [einf, hinf]) (by rw [e0, h0]) (by rw [e1, h1])
  have h := apply_ofVec_combination hψ _ (1, 0) (0, 1) hdet (by rw [einf, hinf]) (by rw [e0, h0])
    (by rw [e1, h1]) hsub (vec x).1 (vec x).2 (isCoprime_vec x) le_rfl
  have e : (vec x).1 • ((1 : ℤ), (0 : ℤ)) + (vec x).2 • ((0 : ℤ), (1 : ℤ)) = vec x := by
    ext <;> simp
  rwa [e, ofVec_vec] at h

end Rigidity

section Stabiliser

/-- A symmetry of the Farey set that fixes the Farey triangulation of the sphere with three
punctures preserves the indices of the pairs of cusps. -/
theorem sphereLabel_apply_of_smul_eq {φ : orderNormalizer sanov Cusp}
    (h : φ • thricePuncturedSphere = thricePuncturedSphere) (x y : Cusp) :
    sphereLabel ((φ : Equiv.Perm Cusp) x) ((φ : Equiv.Perm Cusp) y) = sphereLabel x y := by
  have h1 := congrArg
    (fun T : ModelTriangulation sanov Cusp (Fin 3) =>
      T.label s((φ : Equiv.Perm Cusp) x, (φ : Equiv.Perm Cusp) y)) h
  simp only [smul_label, Sym2.map_mk, thricePuncturedSphere_label] at h1
  rw [← h1]
  simp

/-- A symmetry of the Farey set of the sphere with three punctures that fixes the Farey
triangulation, with its indexed edges, is the action of an element of the fundamental group:
the mapping classes of the sphere act freely on this triangulation. -/
theorem exists_eq_smulPerm_of_smul_thricePuncturedSphere (φ : orderNormalizer sanov Cusp)
    (h : φ • thricePuncturedSphere = thricePuncturedSphere) : ∃ g : sanov, φ = smulPerm g := by
  have hlab := sphereLabel_apply_of_smul_eq h
  have hab : sphereLabel ((φ : Equiv.Perm Cusp) infty) ((φ : Equiv.Perm Cusp) (ofRat 0)) =
      some 2 := (hlab _ _).trans sphereLabel_infty_zero
  have hac : sphereLabel ((φ : Equiv.Perm Cusp) infty) ((φ : Equiv.Perm Cusp) (ofRat 1)) =
      some 1 := (hlab _ _).trans sphereLabel_infty_one
  rw [sphereLabel_eq_some] at hab hac
  have hkinds : kind (vec ((φ : Equiv.Perm Cusp) infty)) = 0 ∧
      kind (vec ((φ : Equiv.Perm Cusp) (ofRat 0))) = 1 := by
    have key1 : ∀ ka kb : Fin 3, ka ≠ kb → -(ka + kb) = 2 →
        (ka = 0 ∧ kb = 1) ∨ (ka = 1 ∧ kb = 0) := by decide
    have key2 : ∀ ka kc : Fin 3, ka ≠ kc → -(ka + kc) = 1 → ka ≠ 1 := by decide
    rcases key1 _ _ (kind_ne_of_abs_det_eq_one hab.1) hab.2 with h1 | h1
    · exact h1
    · exact absurd h1.1 (key2 _ _ (kind_ne_of_abs_det_eq_one hac.1) hac.2)
  obtain ⟨g, hg, hg1, hg2⟩ := exists_mem_sanov_smul_eq (a := infty) (b := ofRat 0)
    (c := (φ : Equiv.Perm Cusp) infty) (d := (φ : Equiv.Perm Cusp) (ofRat 0))
    (by rw [vec_infty, vec_ofRat]; decide) hab.1 (by rw [hkinds.1, vec_infty]; decide)
    (by rw [hkinds.2, vec_ofRat]; decide)
  let ψ : Equiv.Perm Cusp := (MulAction.toPerm g)⁻¹ * (φ : Equiv.Perm Cusp)
  have hψ_apply : ∀ x, ψ x = g⁻¹ • (φ : Equiv.Perm Cusp) x := fun x => rfl
  have hψ : ∀ x y, |det (vec x) (vec y)| = 1 → |det (vec (ψ x)) (vec (ψ y))| = 1 := by
    intro x y hxy
    rw [hψ_apply, hψ_apply, abs_det_vec_smul]
    rw [← sphereLabel_isSome] at hxy ⊢
    rwa [hlab x y]
  have hinf : ψ infty = infty := by rw [hψ_apply, ← hg1, inv_smul_smul]
  have h0 : ψ (ofRat 0) = ofRat 0 := by rw [hψ_apply, ← hg2, inv_smul_smul]
  have einf : ofVec (1, 0) = infty := ofVec_of_eq_zero rfl
  have e0 : ofVec (0, 1) = ofRat 0 := by
    rw [ofVec_of_ne_zero (by norm_num)]
    norm_num
  have h1 : ψ (ofRat 1) = ofRat 1 := by
    have ha := hψ infty (ofRat 1) (by rw [vec_infty, vec_ofRat]; decide)
    have hb := hψ (ofRat 0) (ofRat 1) (by rw [vec_ofRat, vec_ofRat]; decide)
    rw [hinf, ← einf] at ha
    rw [h0, ← e0] at hb
    rcases eq_ofVec_add_or_sub (u := (1, 0)) (v := (0, 1)) (by simp [det]) ha hb with h | h
    · rw [h, ofVec_of_ne_zero (by norm_num)]
      norm_num
    · exfalso
      have hs : sbtw (ψ infty) (ψ (ofRat 0)) (ψ (ofRat 1)) := by
        rw [hψ_apply, hψ_apply, hψ_apply, sbtw_smul_iff, orderNormalizer.sbtw_apply_iff]
        exact sbtw_infty_ofRat zero_lt_one
      rw [hinf, h0, h, ← einf, ← e0, sbtw_ofVec_iff (by decide) (by decide) (by decide)] at hs
      simp [det] at hs
  refine ⟨⟨g, hg⟩, Subtype.ext (Equiv.ext fun x => ?_)⟩
  have h2 := eq_self_of_abs_det hψ hinf h0 h1 x
  rw [hψ_apply, inv_smul_eq_iff] at h2
  exact h2

end Stabiliser

section Symmetries

/-- For every vector `v`, an element of the fundamental group of the sphere with three punctures
acts on the cusps as the transvection `x ↦ x + 2 det(v, x) v`, which fixes the cusp of
coordinates `v`. -/
theorem exists_mem_sanov_smul_ofVec (v : ℤ × ℤ) :
    ∃ g ∈ sanov, ∀ x : ℤ × ℤ, x ≠ 0 →
      g • ofVec x = ofVec (x.1 + 2 * det v x * v.1, x.2 + 2 * det v x * v.2) := by
  let P : SL(2, ℤ) := mk (1 - 2 * (v.1 * v.2)) (2 * v.1 ^ 2) (-(2 * v.2 ^ 2))
    (1 + 2 * (v.1 * v.2)) (by ring)
  have hact : ∀ x : ℤ × ℤ,
      act P x = (x.1 + 2 * det v x * v.1, x.2 + 2 * det v x * v.2) := by
    intro x
    simp only [act, P, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero,
      mk_apply_one_one, det]
    ext <;> ring
  have hP : P ∈ sanov ∨ -P ∈ sanov := by
    rcases Int.even_or_odd' (v.1 * v.2) with ⟨k, hk | hk⟩
    · left
      rw [mem_sanov]
      simp only [P, mk_apply_zero_zero, mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      exact ⟨⟨-k, by rw [hk]; ring⟩, ⟨v.1 ^ 2, rfl⟩, ⟨-v.2 ^ 2, by ring⟩, ⟨k, by rw [hk]; ring⟩⟩
    · right
      rw [mem_sanov]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, P, mk_apply_zero_zero,
        mk_apply_zero_one, mk_apply_one_zero, mk_apply_one_one]
      exact ⟨⟨k, by rw [hk]; ring⟩, ⟨-v.1 ^ 2, by ring⟩, ⟨v.2 ^ 2, by ring⟩,
        ⟨-k - 1, by rw [hk]; ring⟩⟩
  rcases hP with h | h
  · exact ⟨P, h, fun x hx => by rw [smul_ofVec P hx, hact]⟩
  · exact ⟨-P, h, fun x hx => by rw [neg_smul_cusp, smul_ofVec P hx, hact]⟩

/-- A pair of cusps with coordinates `u` and `w` crosses its image under the transvection along
a vector `v` that completes `u` to a basis, when the coefficient `det(w, v)` of `w` on `u` is
not zero and less than half of `det(u, w)` in absolute value. -/
theorem exists_mem_sanov_crosses_of_det {u v w : ℤ × ℤ} (hu : u ≠ 0) (hw : w ≠ 0)
    (huv : det u v = 1) (hα : det w v ≠ 0) (h1 : -det u w < 2 * det w v)
    (h2 : 2 * det w v < det u w) :
    ∃ g ∈ sanov, Crosses s(ofVec u, ofVec w) s(g • ofVec u, g • ofVec w) := by
  obtain ⟨g, hg, hact⟩ := exists_mem_sanov_smul_ofVec v
  have hvu : det v u = -1 := by rw [det_swap, huv]
  have e1 : det u (u.1 + 2 * -1 * v.1, u.2 + 2 * -1 * v.2) = -2 := by
    simp only [det] at huv ⊢
    linear_combination (-2 : ℤ) * huv
  have e2 : det (u.1 + 2 * -1 * v.1, u.2 + 2 * -1 * v.2) w = det u w + 2 * det w v := by
    simp only [det]
    ring
  have e3 : det w (w.1 + 2 * det v w * v.1, w.2 + 2 * det v w * v.2) = -2 * det w v ^ 2 := by
    simp only [det]
    ring
  have e4 : det (w.1 + 2 * det v w * v.1, w.2 + 2 * det v w * v.2) u =
      -det u w + 2 * det w v := by
    simp only [det] at huv ⊢
    linear_combination (2 * (w.1 * v.2 - w.2 * v.1)) * huv
  have hx : (u.1 + 2 * -1 * v.1, u.2 + 2 * -1 * v.2) ≠ (0 : ℤ × ℤ) := by
    intro h0
    rw [h0] at e1
    simp [det] at e1
  have hα2 : 0 < det w v ^ 2 := by positivity
  have hy : (w.1 + 2 * det v w * v.1, w.2 + 2 * det v w * v.2) ≠ (0 : ℤ × ℤ) := by
    intro h0
    have e5 : det w (0 : ℤ × ℤ) = 0 := by simp [det]
    rw [h0, e5] at e3
    linarith
  refine ⟨g, hg, ofVec u, ofVec w, g • ofVec u, g • ofVec w, rfl, rfl, ?_, ?_⟩
  · rw [hact u hu, hvu, sbtw_ofVec_iff hu hx hw, e1, e2, det_swap u w]
    nlinarith
  · rw [hact w hw, sbtw_ofVec_iff hw hy hu, e3, e4]
    nlinarith [mul_pos hα2 (by linarith : (0 : ℤ) < det u w - 2 * det w v)]

/-- A pair of cusps whose coordinates have a determinant at least `3` in absolute value crosses
one of its translates under the fundamental group of the sphere with three punctures: the
geodesic that joins them is not simple on the sphere. -/
theorem exists_mem_sanov_crosses {a b : Cusp} (h : 3 ≤ |det (vec a) (vec b)|) :
    ∃ g ∈ sanov, Crosses s(a, b) s(g • a, g • b) := by
  obtain ⟨w, hw, hwb, hn⟩ :
      ∃ w : ℤ × ℤ, IsCoprime w.1 w.2 ∧ ofVec w = b ∧ 3 ≤ det (vec a) w := by
    rcases le_or_gt 0 (det (vec a) (vec b)) with hpos | hneg
    · exact ⟨vec b, isCoprime_vec b, ofVec_vec b, by rwa [abs_of_nonneg hpos] at h⟩
    · refine ⟨-vec b, by simpa using (isCoprime_vec b).neg_neg, by rw [ofVec_neg, ofVec_vec], ?_⟩
      rw [det_neg_right]
      rwa [abs_of_neg hneg] at h
  obtain ⟨r, s, hrs⟩ := isCoprime_vec a
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℤ, -det (vec a) w ≤ 2 * (det w (-s, r) - k * det (vec a) w) ∧
      2 * (det w (-s, r) - k * det (vec a) w) < det (vec a) w := by
    refine ⟨(2 * det w (-s, r) + det (vec a) w) / (2 * det (vec a) w), ?_, ?_⟩
    · have h3 := Int.emod_add_mul_ediv (2 * det w (-s, r) + det (vec a) w) (2 * det (vec a) w)
      have h4 := Int.emod_nonneg (2 * det w (-s, r) + det (vec a) w)
        (by omega : 2 * det (vec a) w ≠ 0)
      linarith
    · have h3 := Int.emod_add_mul_ediv (2 * det w (-s, r) + det (vec a) w) (2 * det (vec a) w)
      have h4 := Int.emod_lt_of_pos (2 * det w (-s, r) + det (vec a) w)
        (by omega : 0 < 2 * det (vec a) w)
      linarith
  have huv : det (vec a) (-s + k * (vec a).1, r + k * (vec a).2) = 1 := by
    simp only [det]
    linear_combination hrs
  have hα : det w (-s + k * (vec a).1, r + k * (vec a).2) =
      det w (-s, r) - k * det (vec a) w := by
    simp only [det]
    ring
  have hcop : IsCoprime (det w (-s + k * (vec a).1, r + k * (vec a).2)) (det (vec a) w) := by
    obtain ⟨x, y, hxy⟩ := hw
    refine ⟨x * (vec a).1 + y * (vec a).2,
      x * (-s + k * (vec a).1) + y * (r + k * (vec a).2), ?_⟩
    simp only [det] at huv ⊢
    linear_combination (x * w.1 + y * w.2) * huv + hxy
  rw [← hα] at hk1 hk2
  have hne : det w (-s + k * (vec a).1, r + k * (vec a).2) ≠ 0 := by
    intro h0
    rw [h0, isCoprime_zero_left, Int.isUnit_iff] at hcop
    omega
  have hlt : -det (vec a) w < 2 * det w (-s + k * (vec a).1, r + k * (vec a).2) := by
    refine lt_of_le_of_ne hk1 fun h0 => ?_
    obtain ⟨x, y, hxy⟩ := hcop
    have hdvd : det w (-s + k * (vec a).1, r + k * (vec a).2) ∣ 1 :=
      ⟨x - 2 * y, by linear_combination (-1 : ℤ) * hxy - y * h0⟩
    have hunit := Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    omega
  have hres := exists_mem_sanov_crosses_of_det (vec_ne_zero a) (ne_zero_of_isCoprime hw) huv hne
    hlt hk2
  rwa [ofVec_vec, hwb] at hres

/-- In a triangulation of the sphere with three punctures, the coordinates of the two ends of an
edge have determinant at most `2` in absolute value. -/
theorem abs_det_le_two_of_isEdge {S E : Type*} [TopologicalSpace S] [TopologicalSpace E]
    [MulAction sanov E] [SimplyConnectedSpace E] {p : E → S} {cusp : Cusp → Filter E}
    {ι : Type*} (T : IdealTriangulation sanov p cusp ι) {a b : Cusp}
    (h : T.IsEdge s(a, b)) : |det (vec a) (vec b)| ≤ 2 := by
  by_contra hn
  obtain ⟨g, hg, hc⟩ := exists_mem_sanov_crosses (a := a) (b := b) (by omega)
  have h2 : T.IsEdge s(g • a, g • b) :=
    (T.isEdge_map_smul_iff (⟨g, hg⟩ : sanov) (s := s(a, b))).mpr h
  exact h.not_crosses h2 hc

/-- Two vectors with coprime coordinates and an even determinant have the same kind. -/
theorem kind_eq_of_even_det {u v : ℤ × ℤ} (hu : IsCoprime u.1 u.2) (hv : IsCoprime v.1 v.2)
    (h : Even (det u v)) : kind u = kind v := by
  have h1 := not_even_of_isCoprime hu
  have h2 := not_even_of_isCoprime hv
  by_cases e1 : Even u.1 <;> by_cases e2 : Even u.2 <;> by_cases e3 : Even v.1 <;>
    by_cases e4 : Even v.2 <;>
    simp [kind, det, Int.even_sub, Int.even_mul, e1, e2, e3, e4] at h h1 h2 ⊢

/-- A symmetry of the Farey set of the sphere with three punctures maps cusps of different
kinds, lifts of different punctures, to cusps of different kinds. -/
theorem kind_apply_ne (φ : orderNormalizer sanov Cusp) {x y : Cusp}
    (h : kind (vec x) ≠ kind (vec y)) :
    kind (vec ((φ : Equiv.Perm Cusp) x)) ≠ kind (vec ((φ : Equiv.Perm Cusp) y)) := by
  intro he
  apply h
  have h2 := orderNormalizer.exists_smul_apply_eq φ⁻¹ ((exists_smul_eq_iff _ _).mpr he)
  have e : ∀ z : Cusp, ((φ⁻¹ : orderNormalizer sanov Cusp) : Equiv.Perm Cusp)
      ((φ : Equiv.Perm Cusp) z) = z := fun z => by simp
  rw [e, e] at h2
  exact (exists_smul_eq_iff _ _).mp h2

/-- A symmetry of the Farey set of the sphere with three punctures maps the edges of the Farey
triangulation to edges of the Farey triangulation: the image of an edge is an edge of a
triangulation, with ends of different kinds. -/
theorem abs_det_apply_eq_one (φ : orderNormalizer sanov Cusp) {x y : Cusp}
    (h : |det (vec x) (vec y)| = 1) :
    |det (vec ((φ : Equiv.Perm Cusp) x)) (vec ((φ : Equiv.Perm Cusp) y))| = 1 := by
  have hedge : (φ • thricePuncturedSphere).IsEdge
      s((φ : Equiv.Perm Cusp) x, (φ : Equiv.Perm Cusp) y) := by
    have h1 : thricePuncturedSphere.IsEdge s(x, y) := by
      change (thricePuncturedSphere.label s(x, y)).isSome
      rw [thricePuncturedSphere_label, sphereLabel_isSome]
      exact h
    exact (isEdge_smul_map_iff φ thricePuncturedSphere s(x, y)).mpr h1
  have h2 := abs_le.mp (abs_det_le_two_of_isEdge _ hedge)
  have hk := kind_apply_ne φ (kind_ne_of_abs_det_eq_one h)
  have hodd : ¬ Even (det (vec ((φ : Equiv.Perm Cusp) x)) (vec ((φ : Equiv.Perm Cusp) y))) :=
    fun he => hk (kind_eq_of_even_det (isCoprime_vec _) (isCoprime_vec _) he)
  rw [Int.not_even_iff_odd] at hodd
  obtain ⟨m, hm⟩ := hodd
  rw [hm] at h2 ⊢
  have hm' : m = 0 ∨ m = -1 := by omega
  rcases hm' with rfl | rfl <;> simp

/-- Every symmetry of the Farey set of the sphere with three punctures carries the Farey
triangulation to itself with its edges re-indexed. -/
theorem exists_smul_thricePuncturedSphere_eq_reindex_of_mem (φ : orderNormalizer sanov Cusp) :
    ∃ σ : Equiv.Perm (Fin 3), φ • thricePuncturedSphere = thricePuncturedSphere.reindex σ := by
  apply exists_reindex_of_isEdge_iff
  intro s
  induction s using Sym2.ind with
  | _ x y =>
    have e1 : (φ • thricePuncturedSphere).IsEdge s(x, y) ↔
        |det (vec (((φ⁻¹ : orderNormalizer sanov Cusp) : Equiv.Perm Cusp) x))
          (vec (((φ⁻¹ : orderNormalizer sanov Cusp) : Equiv.Perm Cusp) y))| = 1 := by
      change ((φ • thricePuncturedSphere).label s(x, y)).isSome ↔ _
      rw [smul_label, Sym2.map_mk, thricePuncturedSphere_label, sphereLabel_isSome]
    have e2 : thricePuncturedSphere.IsEdge s(x, y) ↔ |det (vec x) (vec y)| = 1 := by
      change (thricePuncturedSphere.label s(x, y)).isSome ↔ _
      rw [thricePuncturedSphere_label, sphereLabel_isSome]
    rw [e1, e2]
    constructor
    · intro h
      have h1 := abs_det_apply_eq_one φ h
      simpa using h1
    · intro h
      exact abs_det_apply_eq_one φ⁻¹ h

/-- The matrices of the modular group permute the three kinds of cusps in all ways. -/
theorem exists_kind_vec_smul_eq (σ : Equiv.Perm (Fin 3)) :
    ∃ g : SL(2, ℤ), ∀ x : Cusp, kind (vec (g • x)) = σ (kind (vec x)) := by
  have hmul : ∀ σ τ : Equiv.Perm (Fin 3),
      (∃ g : SL(2, ℤ), ∀ x : Cusp, kind (vec (g • x)) = σ (kind (vec x))) →
      (∃ g : SL(2, ℤ), ∀ x : Cusp, kind (vec (g • x)) = τ (kind (vec x))) →
      ∃ g : SL(2, ℤ), ∀ x : Cusp, kind (vec (g • x)) = (σ * τ) (kind (vec x)) := by
    rintro σ τ ⟨g, hg⟩ ⟨h, hh⟩
    exact ⟨g * h, fun x => by rw [mul_smul, hg, hh, Equiv.Perm.mul_apply]⟩
  have ha : ∃ g : SL(2, ℤ), ∀ x : Cusp, kind (vec (g • x)) = Equiv.swap 1 2 (kind (vec x)) :=
    ⟨shift, kind_vec_shift_smul⟩
  have hb : ∃ g : SL(2, ℤ), ∀ x : Cusp, kind (vec (g • x)) = Equiv.swap 0 1 (kind (vec x)) :=
    ⟨rotation, kind_vec_rotation_smul⟩
  have h1 : ∃ g : SL(2, ℤ), ∀ x : Cusp,
      kind (vec (g • x)) = (1 : Equiv.Perm (Fin 3)) (kind (vec x)) :=
    ⟨1, fun x => by rw [one_smul, Equiv.Perm.one_apply]⟩
  have key : ∀ σ : Equiv.Perm (Fin 3), σ = 1 ∨ σ = Equiv.swap 1 2 ∨ σ = Equiv.swap 0 1 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 ∨ σ = Equiv.swap 0 1 * Equiv.swap 1 2 ∨
      σ = Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 1 2 := by decide
  rcases key σ with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [h1, ha, hb, hmul _ _ ha hb, hmul _ _ hb ha, hmul _ _ (hmul _ _ ha hb) ha]

/-- Every symmetry of the Farey set of the sphere with three punctures is the action of a matrix
of the modular group on the cusps. -/
theorem exists_forall_apply_eq_smul (φ : orderNormalizer sanov Cusp) :
    ∃ g : SL(2, ℤ), ∀ x : Cusp, (φ : Equiv.Perm Cusp) x = g • x := by
  obtain ⟨σ, hσ⟩ := exists_smul_thricePuncturedSphere_eq_reindex_of_mem φ
  obtain ⟨g, hg⟩ := exists_kind_vec_smul_eq σ
  have hπ : ∀ (π : Equiv.Perm (Fin 3)) (k l : Fin 3), -(π k + π l) = π (-(k + l)) := by decide
  have hψ := smul_thricePuncturedSphere_of_kind hg (hπ σ) (toPerm_mem_orderNormalizer_sanov g)
  have h1 : ((⟨MulAction.toPerm g, toPerm_mem_orderNormalizer_sanov g⟩ :
      orderNormalizer sanov Cusp)⁻¹ * φ) • thricePuncturedSphere = thricePuncturedSphere := by
    rw [mul_smul, hσ, ← hψ, inv_smul_smul]
  obtain ⟨g₀, hg₀⟩ := exists_eq_smulPerm_of_smul_thricePuncturedSphere _ h1
  refine ⟨g * g₀, fun x => ?_⟩
  have h2 : φ = (⟨MulAction.toPerm g, toPerm_mem_orderNormalizer_sanov g⟩ :
      orderNormalizer sanov Cusp) * smulPerm g₀ := by
    rw [← hg₀, mul_inv_cancel_left]
  rw [h2, mul_smul]
  rfl

end Symmetries

end Modular

end FareySet
