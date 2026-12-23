/-
The boundary stable critical classes of a torsion class.
-/
import Canon.Lemmas.MonopoleFloer.GradedCounts
import Canon.Lemmas.MonopoleFloer.Height
import Canon.Lemmas.MonopoleFloer.Reducible.ClassList
import Canon.Lemmas.MonopoleFloer.Reducible.CutUnit

/-!
# Towers of boundary stable classes

The boundary stable classes of a torsion class lie above finitely many connections.  Above each of
them they are a tower: there is one in every second degree from a lowest one on, and the action has
a unit as entry from each to the next one below.  A trajectory stays above one connection, or it
goes to one where the functional is smaller.

## Main result

* `FurtherProofs.MonopoleKnot.SliceDatum.exists_stableTowers`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum}

/-- **The boundary stable classes** of a torsion class are towers above a finite set `Z` of
connections, no two of which are gauge equivalent. -/
theorem exists_stableTowers (hf : HasFlatConnection D.isLocalFrameOn D.field)
    (ha : IsAdmissiblePerturbation D.isLocalFrameOn D.field D.perturbation) (d : D.OrientationData)
    {p : D.Slice} (σ : {σ // IsGenericSection D.isLocalFrameOn D.field D.perturbation p σ})
    {deg : D.BlownUpClass → ℤ}
    (hdeg : MonopoleFloer.IsDegree D.isLocalFrameOn D.field D.perturbation deg) :
    ∃ (Z : Set (D.Slice → Fin 3 → ℝ)) (ℓ : Z → ℝ)
      (t : Z × ℕ ≃ stableClasses D.isLocalFrameOn D.field D.perturbation), Z.Finite ∧
      (∀ a : Z, IsReducibleZero D.isLocalFrameOn D.field D.perturbation a) ∧
      (∀ a b : Z, ∀ g ∈ gaugeGroup D.Slice,
        gaugeField D.isLocalFrameOn D.field g (b, 0) = (a.1, 0) → a = b) ∧
      (∀ a n, deg (t (a, n)) = deg (t (a, 0)) + 2 * n ∧
        IsUnit (integralCutReducible d σ (t (a, n + 1)) (t (a, n)))) ∧
      ∀ x y γ, IsTrajectory D.isLocalFrameOn D.field D.perturbation (t x) (t y) γ →
        ℓ y.1 < ℓ x.1 ∨ y.1 = x.1 := by
  obtain ⟨-, hm⟩ := isGradedCount hdeg d σ
  set S := stableClasses D.isLocalFrameOn D.field D.perturbation
  obtain ⟨L, hL, hL'⟩ := exists_height D.contMDiff_field D.field_ne_zero hf D.isTame
  obtain ⟨Z, φ, s, hZ, hs, hZs, hsZ⟩ :=
    exists_reducibleClasses D.contMDiff_field D.field_ne_zero D.isTame ha.1
  let μ (a : Z) (k : ℤ) : ℝ := rate D.isLocalFrameOn D.field D.perturbation ⟨a, 0, φ a k⟩
  have hμ (a : Z) : StrictMono (μ a) := (hs a).2.1
  have hrate {x : D.BlownUpClass} {c c' : BlownUp D.Slice} (h : x.IsRepresentedBy _ _ _ c)
      (h' : x.IsRepresentedBy _ _ _ c') :=
    h.rate_eq D.contMDiff_field D.field_ne_zero D.isTame h'
  have hstable (a : Z) (k : ℤ) : s a k ∈ S ↔ 0 < μ a k := by
    refine ⟨fun ⟨c, hc, hr, h⟩ => ?_, fun h => ⟨_, (hs a).1 k, rfl, h⟩⟩
    exact h.trans_eq (hrate hc ((hs a).1 k)).2.symm
  have hinj {a b : Z} {k l : ℤ} (h : s a k = s b l) : a = b ∧ k = l := by
    obtain rfl : a = b := hsZ a b k l _ _ ((hs a).1 k) (h ▸ (hs a).1 k) rfl
    exact ⟨rfl, (hμ a).injective (hrate (h ▸ (hs a).1 k) ((hs a).1 l)).2.symm⟩
  -- neighbours
  have hunit (a : Z) (k : ℤ) (h : 0 < μ a k) :
      IsUnit (integralCutReducible d σ (s a (k + 1)) (s a k)) := by
    refine isUnit_integralCutReducible D.contMDiff_field D.field_ne_zero D.isTame ha d σ
      ((hs a).1 (k + 1)) ((hs a).1 k) rfl rfl rfl h (hμ a (lt_add_one k)) fun c hc hr hca => ?_
    obtain ⟨b, r, ψ⟩ := c
    obtain rfl : r = 0 := hr
    obtain rfl : b = a := hca
    obtain ⟨l, hl⟩ := (hs a).2.2.2.2 ψ hc
    rw [(hrate ((hs a).1 l) hl).2]
    exact (le_or_gt l k).imp (fun h => (hμ a).monotone h) fun h => (hμ a).monotone h
  -- the lowest stable classes above the connections
  have hK (a : Z) : ∃ K, 0 < μ a K ∧ ∀ k, 0 < μ a k → K ≤ k := by
    obtain ⟨k₀, hk₀⟩ := ((hs a).2.2.2.1.eventually_le_atBot 0).exists
    exact Int.exists_least_of_bdd ⟨k₀, fun k hk => le_of_lt ((hμ a).lt_iff_lt.1 (hk₀.trans_lt hk))⟩
      ((hs a).2.2.1.eventually_gt_atTop 0).exists
  choose K hK hK' using hK
  have hpos (a : Z) (n : ℕ) : 0 < μ a (K a + n) := (hK a).trans_le ((hμ a).monotone (by omega))
  let t : Z × ℕ ≃ S := .ofBijective (fun x => ⟨s x.1 (K x.1 + x.2), (hstable _ _).2 (hpos _ _)⟩)
    ⟨fun x y hxy => by
      obtain ⟨h1, h2⟩ := hinj (congrArg Subtype.val hxy)
      rw [h1] at h2
      exact Prod.ext h1 (by omega), fun ⟨x, hx⟩ => by
      obtain ⟨c, hc, hr, -⟩ := id hx
      obtain ⟨a, k, rfl⟩ := hZs x c hc hr
      have h1 := hK' a k ((hstable a k).1 hx)
      exact ⟨(a, (k - K a).toNat), Subtype.ext (congrArg (s a)
        (show K a + (k - K a).toNat = k by omega))⟩⟩
  have hblow (a : Z) (k : ℤ) : BlownUp.blowDown ⟨a, 0, φ a k⟩ = (a.1, 0) :=
    Prod.ext rfl (zero_smul _ _)
  have htu (a : Z) (n : ℕ) : IsUnit (integralCutReducible d σ (t (a, n + 1)) (t (a, n))) := by
    have h := hunit a (K a + n) (hpos a n)
    rwa [add_assoc] at h
  refine ⟨Z, fun a => L (a, 0), t, hZ, fun a => ?_, fun a b g hg h => ?_,
    fun a n => ⟨?_, htu a n⟩, fun x y γ hγ => ?_⟩
  · have h := isStationary_blowDown D.contMDiff_field D.field_ne_zero D.isTame ((hs a).1 0).1
    rw [hblow] at h
    exact ⟨h.smooth.1, h.gradient_eq_zero⟩
  · exact hsZ a b 0 0 _ _ ((hs a).1 0)
      (((hs b).1 0).gauge D.contMDiff_field D.field_ne_zero D.isTame hg) (congrArg Prod.fst h).symm
  · induction n with
    | zero => simp
    | succ n ih =>
      have h := hm.stable _ _ (t (a, n + 1)).2 (t (a, n)).2 (htu a n).ne_zero
      push_cast
      omega
  · obtain ⟨c, hc, h3⟩ := hγ.2.2.2.1
    obtain ⟨c', hc', h4⟩ := hγ.2.2.2.2
    obtain ⟨h5, h6⟩ := hL' _ _ γ hγ _ _ ((hs x.1).1 (K x.1 + x.2)) ((hs y.1).1 (K y.1 + y.2))
    rw [hblow, hblow] at h5 h6
    refine h5.lt_or_eq.imp id fun h5 => ?_
    have h7 (t : ℝ) : (γ t).form = (γ 0).form := congrArg Prod.fst (h6 h5 t)
    have h8 {l : Filter ℝ} [l.NeBot] {c : BlownUp D.Slice} (h : TendsToPoint D.frame l γ c) :
        (γ 0).form = c.form := funext fun y => eq_of_forall_dist_le fun ε hε => by
      obtain ⟨t, ht⟩ := (h.1 [] ε hε).exists
      rw [dist_eq_norm, ← congrFun (h7 t) y]
      exact (ht y).le
    exact hsZ _ _ _ _ c' c hc' hc ((h8 h4).symm.trans (h8 h3))

end FurtherProofs.MonopoleKnot.SliceDatum
