import Canon.Lemmas.Checks.CGPState.SurgeryFormula
import Canon.Lemmas.Checks.Proofs.WRT.SO3Colours
import Canon.Lemmas.Diagram.MarkingLinking
import Canon.Lemmas.WRT.SO3PairTools
import Canon.WRT.SO3Pair

/-!
# Two normalisations of the SO(3) invariant

At `A = exp(π i / r)`, `r` odd, the SO(3) invariant of a manifold with first Betti number `b` is
`η ^ (1 + b)` times the one that is normalised by the framed unknots, for the empty link.

## Main results

* `SharedLemmasB.isSO3Value_iff_isSO3PairValue`: the two invariants.
-/

open AlgebraicTopology Metric Module WRT
open scoped Manifold ContDiff

noncomputable section

namespace SharedLemmasB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {o : Manifold.Orientation I M}

/-- A framed diagram presents a manifold with the empty link in it exactly when all its components
are surgery components and it is a surgery diagram of the manifold. -/
theorem isPairDiagram_empty_iff [IsManifold I ∞ M] [T2Space M] {D : Diagram.PD}
    {o' : D.Orientation} {f : D.Component → ℤ} {c : D.Component → Bool} :
    IsPairDiagram D o' f c M o (∅ : Skein.FramedLink I M) ↔
      c = (fun _ => true) ∧ IsSurgeryDiagram D o' f M o := by
  constructor
  · rintro ⟨k, l, L, T, e, g, hfr, ⟨he, K, P, comp, par, h1, h2, h3, h4, h5⟩, hc,
      ⟨h, ha, hb, hcc⟩, hΛ⟩
    obtain rfl : l = 0 := by
      by_contra hl
      exact hΛ.symm.subset (Set.mem_image_of_mem g
        ⟨⟨0, Nat.pos_of_ne_zero hl⟩, 0, 0, by simp, rfl⟩)
    exact ⟨funext fun a => (hc a).2 ⟨e a, rfl⟩, k, L,
      ⟨K, P, comp, par, Equiv.ofBijective e he, h1, h2, h3, h4, h5⟩,
      inferInstance, T, hfr, h, g, ha, hb, hcc⟩
  · rintro ⟨rfl, n, L, ⟨K, P, comp, par, e, h1, h2, h3, h4, h5⟩, -, T, hfr, h, g, ha, hb, hc⟩
    refine ⟨n, 0, L, T, e, g, hfr, ⟨e.bijective, K, P, comp, par, h1, h2, h3, h4, h5⟩,
      fun a => ⟨fun _ => ⟨e a, rfl⟩, fun _ => rfl⟩, ⟨h, ha, hb, hc⟩, ?_⟩
    simp [Skein.bandSet]

variable {r : ℕ}

/-- The numbers that the two normalisations attach to a surgery diagram. -/
theorem diagramValue_eq_mul_so3PairDiagramValue (hr : Odd r) (h3 : 3 ≤ r) {D : Diagram.PD}
    {o' : D.Orientation} {f : D.Component → ℤ} (hD : IsSurgeryDiagram D o' f M o) :
    IsSO3Value.diagramValue r D o' f =
      ((2 * IsSO3Value.mu r : ℝ) : ℂ) ^ (1 + (bettiNumber 1 M).toNat) *
        so3PairDiagramValue r (IsSO3Value.root r) D o' f fun _ => true := by
  classical
  obtain ⟨n, L, hL, hM⟩ := hD
  set A := IsSO3Value.root r
  have hA : (A : ℂ) = Complex.exp (Real.pi * Complex.I / r) := rfl
  have hη : eta r A = ((2 * IsSO3Value.mu r : ℝ) : ℂ) := by
    rw [eta_of_coe_eq hr A hA, IsSO3Value.mu]
  have hs : ∀ ε, colouredStabilizer A (levelColours r) ε =
      colouredStabilizer A (Finset.range ((r - 1) / 2)) ε := fun ε => by
    have h1 := colouredStabilizer_range_eq_two_mul_half hr h3 A hA ε
    rw [colouredStabilizer_range_eq_two_mul_even hr h3 A hA ε, ← levelColours_of_odd hr] at h1
    exact mul_left_cancel₀ two_ne_zero h1
  have huv := eta_sq_mul_colouredStabilizer_one_mul_neg_one_of_coe_eq hr h3 A hA
  have hη0 := eta_ne_zero_of_coe_eq hr h3 A hA
  rw [Checks.SO3Colours.diagramValue_eq_pairDiagramValue hr h3 hL,
    Checks.SO3Colours.pairDiagramValue_true,
    Export.SO3Colours.colouredSum_levelColours hr h3 (IsSO3Value.isPrimitiveRoot_root h3) hL,
    kappa, ← hη]
  rw [hs, hs] at huv
  rw [hs]
  obtain ⟨K, P, comp, par, j, hiso, hP, hm, hj, hf⟩ := hL
  have hmat : ∀ a b, framedLinkingMatrix D o' f a b =
      L.toLink.linkingMatrix L.framing (j a) (j b) := fun a b => by
    simp only [framedLinkingMatrix, Knot.Link.linkingMatrix, Matrix.of_apply]
    by_cases hab : a = b
    · rw [if_pos hab, if_pos (congrArg j hab), hf]
    · rw [if_neg hab, if_neg (j.injective.ne hab), hm.linking_eq hP j hj hab,
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hiso]
  let ι : {a : D.Component // true = true} ≃ D.Component := Equiv.subtypeUnivEquiv fun _ => rfl
  obtain ⟨-, T, hT, e, -⟩ := hM
  have hb := Kirby.toNat_bettiNumber_add_inertia hT e rfl
  rw [← Matrix.posInertia_map_intCast_eq_of_equiv j _ _ hmat,
    ← Matrix.negInertia_map_intCast_eq_of_equiv j _ _ hmat] at hb
  have hn : Fintype.card D.Component = n := by rw [Fintype.card_congr j, Fintype.card_fin]
  have hval : so3PairDiagramValue r A D o' f (fun _ => true) =
      colouredSum A (Finset.range ((r - 1) / 2)) D o' f /
        (colouredStabilizer A (Finset.range ((r - 1) / 2)) 1 ^
            ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).posInertia *
          colouredStabilizer A (Finset.range ((r - 1) / 2)) (-1) ^
            ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).negInertia) := by
    unfold so3PairDiagramValue
    rw [Matrix.posInertia_map_intCast_eq_of_equiv ι
        ((framedLinkingMatrix D o' f).submatrix Subtype.val Subtype.val)
        (framedLinkingMatrix D o' f) fun a b => rfl,
      Matrix.negInertia_map_intCast_eq_of_equiv ι
        ((framedLinkingMatrix D o' f).submatrix Subtype.val Subtype.val)
        (framedLinkingMatrix D o' f) fun a b => rfl]
    simp only [if_true]
    rfl
  rw [hval, hn, Matrix.signature]
  generalize ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).posInertia = p at hb ⊢
  generalize ((framedLinkingMatrix D o' f).map (Int.cast : ℤ → ℝ)).negInertia = q at hb ⊢
  generalize colouredStabilizer A (Finset.range ((r - 1) / 2)) 1 = u at huv ⊢
  generalize colouredStabilizer A (Finset.range ((r - 1) / 2)) (-1) = v at huv ⊢
  generalize eta r A = η at huv hη0 ⊢
  have hu : u ≠ 0 := by
    rintro rfl
    simp at huv
  have hv : v ≠ 0 := by
    rintro rfl
    simp at huv
  have key : η ^ q * (η * u) ^ q * v ^ q = 1 := by
    rw [← mul_pow, ← mul_pow, show η * (η * u) * v = η ^ 2 * u * v by ring, huv, one_pow]
  rw [neg_sub, zpow_sub₀ (mul_ne_zero hη0 hu), zpow_natCast, zpow_natCast, ← hb,
    mul_pow η u p, ← add_assoc, ← add_assoc, pow_add, pow_add]
  field_simp
  linear_combination
    colouredSum A (Finset.range ((r - 1) / 2)) D o' f * key

/-- **The two SO(3) invariants** of a manifold, the empty link taken in it for the second, differ
by the factor `(2 sin(2π/r) / √r) ^ (1 + b)`, where `b` is the first Betti number. -/
theorem isSO3Value_iff_isSO3PairValue [IsManifold I ∞ M] [T2Space M] {z : ℂ} :
    IsSO3Value r M o z ↔
      ∃ w : ℂ, IsSO3PairValue r (IsSO3Value.root r) M o (∅ : Skein.FramedLink I M) w ∧
        z = ((2 * IsSO3Value.mu r : ℝ) : ℂ) ^ (1 + (bettiNumber 1 M).toNat) * w := by
  constructor
  · rintro ⟨hr, h3, D, o', f, hD, rfl⟩
    exact ⟨_, ⟨hr, h3, orderOf_eq_two_mul_of_coe_eq (by omega) rfl, D, o', f, _,
      isPairDiagram_empty_iff.2 ⟨rfl, hD⟩, rfl⟩, diagramValue_eq_mul_so3PairDiagramValue hr h3 hD⟩
  · rintro ⟨w, ⟨hr, h3, -, D, o', f, c, hc, rfl⟩, rfl⟩
    obtain ⟨rfl, hD⟩ := isPairDiagram_empty_iff.1 hc
    exact ⟨hr, h3, D, o', f, hD, (diagramValue_eq_mul_so3PairDiagramValue hr h3 hD).symm⟩

end SharedLemmasB
