/-
The kink triple in a ball.
-/
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.LoopReversal
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Knot.SkeinTriple.LinkSkein
import Canon.Lemmas.Knot.TrivialLink
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.SkeinInduction.Ball

/-!
# The kink triple in a ball

The trivial link with `n + 1` components has a diagram with one crossing, a curl on its first
component.  This crossing is the crossing of a skein triple in a ball whose members `L₊` and `L₋`
are trivial links with `n + 1` components, and whose smoothing `L₀`, which has a diagram without
crossings, is a trivial link.  The number of components of `L₀` is `n + 2`: it is read off from
the value of the HOMFLY-PT function of diagrams, which is `(3/2) ^ k` on the trivial link with
`k + 1` components for the parameters `a = 2`, `z = 1` in the rational numbers.

## Main results

* `Knot.exists_isSkeinTriple_unlink_ball`: the kink triple in a ball.
* `Knot.skein_unique_ball_toSphere`: two isotopy invariants of links of the 3-sphere with the same
  skein relation on the skein triples in balls and the same value on the unknot are equal.
-/

open scoped Manifold ContDiff

open Diagram

namespace Knot

/-- **The kink triple in a ball.**  For every `n` there is a skein triple `(L₊, L₋, L₀)` in a
ball of `ℝ³` in which `L₊` and `L₋` are isotopic to the trivial link with `n + 1` components and
`L₀` is isotopic to the trivial link with `n + 2` components. -/
theorem exists_isSkeinTriple_unlink_ball (n : ℕ) :
    ∃ (Kp Km : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 1))
      (K0 : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) (n + 2)),
      IsSkeinTriple (Manifold.Orientation.euclidean 3) Kp Km K0 ∧ Kp.IsotopicB (unlink (n + 1)) ∧
        Km.IsotopicB (unlink (n + 1)) ∧ K0.IsotopicB (unlink (n + 2)) := by
  -- the curl diagram, its crossing changed, and the skein triple at its crossing
  have hm := isMarking_kinkCode n
  have hD := kinkedUnlinkDiagram_isDiagramOf n
  obtain ⟨D', hc', hov', hm'⟩ := hm.exists_crossingChange 0
  obtain ⟨m, Kp, Km, K0, hT, hor, P0, o0, D0, comp0, par0, hm0, hD0, hlt⟩ :=
    exists_isSkeinTriple_of_isMarking hm hD 0 hc' hov'
  -- the diagram with the crossing changed is the mirror image, a diagram of the trivial link
  have hmir : (kinkedUnlinkDiagram n).mirror = D' :=
    hm'.eq_of_isOver_iff (fun i t => (hc' i t).symm) fun c =>
      ((isMarking_crossingChange_kinkCode n).oddOver_iff c).symm.trans (hm'.oddOver_iff c)
  have hD' : D'.IsDiagramOf (unlink (n + 1)) := hmir ▸ mirror_kinkedUnlinkDiagram_isDiagramOf n
  have hp : Kp.IsotopicB (unlink (n + 1)) := by
    rcases hor with ⟨h, -⟩ | ⟨-, h⟩
    · exact h.symm
    · exact h.isotopic hD'
  have hmm : Km.IsotopicB (unlink (n + 1)) := by
    rcases hor with ⟨-, h⟩ | ⟨h, -⟩
    · exact h.isotopic hD'
    · exact h.symm
  -- the smoothing has a diagram without crossings
  have hP0 : P0.numCrossings = 0 := by
    have h1 : (kinkCode n).numCrossings = 1 := rfl
    omega
  have hD0c : D0.crossings = ∅ := by
    have : IsEmpty P0.Crossing := by
      rw [PD.Crossing, hP0]
      infer_instance
    rw [Set.eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨c, -, -⟩ := hm0.bijOn.surjOn hp
    exact isEmptyElim c
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hT.pos.ne'
  have h0 : K0.IsotopicB (unlink (m + 1)) := hD0.isotopic_unlink_of_crossings_eq_empty hD0c
  -- the number of components of the smoothing, from a HOMFLY polynomial
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT (Units.mk0 (2 : ℚ) (by norm_num)) 1 (3 / 2)
    (by rw [Units.val_inv_eq_inv_val, Units.val_mk0]; norm_num)
  obtain ⟨P, hP⟩ := Homfly.exists_linkFunction_of_isHomflyPT hF
  have hval : ∀ k, P k (unlink (k + 1)).toSphere = (3 / 2 : ℚ) ^ k := by
    intro k
    rw [Homfly.apply_unlink_of_isHomflyPT hF hP k, Units.val_inv_eq_inv_val, Units.val_mk0]
    norm_num
  have e := Homfly.linkSkein_of_isHomflyPT hF hP hT.toSphere.isLinkSkeinTriple
  rw [Homfly.apply_eq_of_equivalent_of_forall_isDiagramOfSphere hP
      (Link.isotopic_toSphere_iff.2 hp).equivalent,
    Homfly.apply_eq_of_equivalent_of_forall_isDiagramOfSphere hP
      (Link.isotopic_toSphere_iff.2 hmm).equivalent,
    Homfly.apply_eq_of_equivalent_of_forall_isDiagramOfSphere hP
      (Link.isotopic_toSphere_iff.2 h0).equivalent, hval, hval,
    Units.val_inv_eq_inv_val, Units.val_mk0, one_mul] at e
  have hpow : (3 / 2 : ℚ) ^ (n + 1) = (3 / 2 : ℚ) ^ m := by
    rw [← e, pow_succ]
    ring
  have hmn : n + 1 = m := pow_right_injective₀ (by norm_num) (by norm_num) hpow
  subst hmn
  exact ⟨Kp, Km, K0, hT, hp, hmm, h0⟩

/-- **Uniqueness of skein invariants along skein triples in balls.**  Let `a`, `a'` be units and
`z` a regular element of a commutative ring.  Two isotopy invariants `F`, `G` of oriented links of
the 3-sphere with at least one component that both satisfy the skein relation
`a F(L₊) - a' F(L₋) = z F(L₀)` on the skein triples in balls of the 3-sphere and take the same
value on the unknot are equal: the kink triple gives their values on the trivial links, and skein
induction along triples in balls reduces every link to trivial links. -/
theorem skein_unique_ball_toSphere {R : Type*} [CommRing R] {a a' z : R} (ha : IsUnit a)
    (ha' : IsUnit a') (hz : IsLeftRegular z)
    {F G : (n : ℕ) → Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1) → R}
    (hF : ∀ n K K', K.IsotopicB K' → F n K = F n K')
    (hG : ∀ n K K', K.IsotopicB K' → G n K = G n K')
    (hFs : ∀ (n m : ℕ)
      (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        a * F n Kp - a' * F n Km = z * F m K0)
    (hGs : ∀ (n m : ℕ)
      (Kp Km : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1))
      (K0 : Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)),
      IsSkeinTriple (Manifold.sphereOrientation 3) Kp Km K0 →
        a * G n Kp - a' * G n Km = z * G m K0)
    (h1 : F 0 unknot.toSphere = G 0 unknot.toSphere) : ∀ n K, F n K = G n K := by
  obtain ⟨b, hb⟩ := ha.exists_left_inv
  obtain ⟨b', hb'⟩ := ha'.exists_left_inv
  refine skein_induction_ball_toSphere (Q := fun n K => F n K = G n K) ?_ ?_ ?_
  · intro n K K' hK
    show F n K = G n K ↔ F n K' = G n K'
    rw [hF n K K' hK, hG n K K' hK]
  · intro n
    induction n with
    | zero =>
      show F 0 (unlink 1).toSphere = G 0 (unlink 1).toSphere
      rw [unlink_one_eq_unknot]
      exact h1
    | succ n ih =>
      obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := exists_isSkeinTriple_unlink_ball n
      have e := hFs n (n + 1) Kp.toSphere Km.toSphere K0.toSphere hT.toSphere
      have e' := hGs n (n + 1) Kp.toSphere Km.toSphere K0.toSphere hT.toSphere
      rw [hF n _ _ (Link.isotopic_toSphere_iff.2 hp), hF n _ _ (Link.isotopic_toSphere_iff.2 hm),
        hF (n + 1) _ _ (Link.isotopic_toSphere_iff.2 h0)] at e
      rw [hG n _ _ (Link.isotopic_toSphere_iff.2 hp), hG n _ _ (Link.isotopic_toSphere_iff.2 hm),
        hG (n + 1) _ _ (Link.isotopic_toSphere_iff.2 h0)] at e'
      have ih' : F n (unlink (n + 1)).toSphere = G n (unlink (n + 1)).toSphere := ih
      refine hz ?_
      show z * F (n + 1) (unlink (n + 2)).toSphere = z * G (n + 1) (unlink (n + 2)).toSphere
      rw [← e, ← e', ih']
  · intro n m Kp Km K0 hT h0
    have e := hFs n m Kp Km K0 hT
    have e' := hGs n m Kp Km K0 hT
    have h0' : F m K0 = G m K0 := h0
    show F n Kp = G n Kp ↔ F n Km = G n Km
    constructor
    · intro hp
      have key : a' * F n Km = a' * G n Km := by linear_combination a * hp - e + e' - z * h0'
      calc F n Km = b' * (a' * F n Km) := by rw [← mul_assoc, hb', one_mul]
        _ = b' * (a' * G n Km) := by rw [key]
        _ = G n Km := by rw [← mul_assoc, hb', one_mul]
    · intro hm
      have key : a * F n Kp = a * G n Kp := by linear_combination a' * hm + e - e' + z * h0'
      calc F n Kp = b * (a * F n Kp) := by rw [← mul_assoc, hb, one_mul]
        _ = b * (a * G n Kp) := by rw [key]
        _ = G n Kp := by rw [← mul_assoc, hb, one_mul]

end Knot
