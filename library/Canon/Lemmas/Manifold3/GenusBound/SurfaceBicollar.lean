/-
The bicollar of the common surface of a smooth Heegaard splitting.
-/
import Canon.Bordism.Reverse
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.UniformSign
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.QuantumRep.InfiniteImage.ThickeningRange
import Canon.Manifold3.HeegaardSplitting
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Manifold.Orientation.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The bicollar of a Heegaard surface

The gradient push of the standard surface is a collar of `ℝ × Σ` in space whose non-positive
heights are the points in the standard handlebody.  Carried by the map of an embedded handlebody
it is a bicollar of the common surface of a smooth Heegaard splitting.

## Main results

* `Manifold3.GenusBound.exists_standardCollar`: the collar in space.
* `Manifold3.GenusBound.exists_bicollar_of_splitting`: the bicollar of a splitting.
-/

open scoped Manifold ContDiff Topology Gradient
open Set Filter Module

noncomputable section

namespace Manifold3.GenusBound

open Surface.StandardModel

/-- Space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A function of the line which vanishes only at `0` and has positive derivative there is
positive exactly at the positive numbers. -/
theorem pos_iff_of_hasDerivAt {φ : ℝ → ℝ} (hc : Continuous φ) (hz : ∀ r, φ r = 0 ↔ r = 0) {c : ℝ}
    (hd : HasDerivAt φ c 0) (hpos : 0 < c) (r : ℝ) : φ r ≤ 0 ↔ r ≤ 0 := by
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < slope φ 0 u :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have hsl : ∀ u, slope φ 0 u = φ u / u := fun u => by
    rw [slope_def_field, (hz 0).2 rfl, sub_zero, sub_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hnear : ∀ u, u ≠ 0 → |u| < ε → 0 < φ u / u := fun u hu hue => by
    rw [← hsl u]
    exact hball ⟨by simpa using hue, hu⟩
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine iff_of_true ?_ hr.le
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hu'⟩ : ∃ u, r < u ∧ u < 0 ∧ -ε < u :=
      ⟨max (r / 2) (-ε / 2), lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith), lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    have h1 := hnear u hu'.1.ne (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h2 : φ u < 0 := by
      rcases div_pos_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · exact h
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.le hc.continuousOn ⟨h2.le, hcon.le⟩
    linarith [hv.2, (hz v).1 hv0, hu'.1]
  · exact iff_of_true ((hz 0).2 rfl).le le_rfl
  · refine iff_of_false (fun hcon => ?_) hr.not_ge
    obtain ⟨u, hu, hu'⟩ : ∃ u, u < r ∧ 0 < u ∧ u < ε :=
      ⟨min (r / 2) (ε / 2), lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have h1 := hnear u hu'.1.ne' (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h2 : 0 < φ u := (div_pos_iff_of_pos_right hu'.1).1 h1
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.le hc.continuousOn ⟨hcon, h2.le⟩
    linarith [hv.1, (hz v).1 hv0, hu'.1]

/-- **A collar of the standard surface in space**, inside a given neighbourhood: an injective
local diffeomorphism whose non-positive heights are its points in the standard handlebody. -/
theorem exists_standardCollar (g : ℕ) {U : Set E3} (hU : IsOpen U)
    (hSU : Surface.standard g ⊆ U) :
    ∃ b : ℝ × Surface.standard g → E3,
      (∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ b p) ∧ Function.Injective b ∧
      range b ⊆ U ∧ (∀ y, b (0, y) = y) ∧ ∀ p, b p ∈ smoothHandlebody g ↔ p.1 ≤ 0 := by
  obtain ⟨δ, hδ, hinj, hbij, hrange⟩ :=
    QuantumRep.exists_standardThickening_range_subset g hU hSU
  set b : ℝ × Surface.standard g → E3 := fun p => QuantumRep.standardThickening g δ p.swap
  have hbs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ b :=
    (QuantumRep.contMDiff_standardThickening g δ).comp (contMDiff_snd.prodMk contMDiff_fst)
  have hswap : ∀ p : ℝ × Surface.standard g,
      Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) b p) := fun p => by
    let sw := Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ (Surface.standard g) ∞
    have h1 := mfderiv_comp p
      ((QuantumRep.contMDiff_standardThickening g δ _).mdifferentiableAt (by simp))
      (sw.mdifferentiable (by simp) p)
    change Function.Bijective
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) (QuantumRep.standardThickening g δ ∘ sw) p)
    rw [h1]
    exact (hbij _).comp (sw.mfderivToContinuousLinearEquiv (by simp) p).bijective
  refine ⟨b, fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hbs.contMDiffAt) (hswap p),
    hinj.comp Prod.swap_injective, fun _ ⟨p, hp⟩ => hp ▸ hrange (mem_range_self _),
    fun y => QuantumRep.standardThickening_apply_zero g δ y, fun p => ?_⟩
  obtain ⟨r, y⟩ := p
  rw [smoothHandlebody_eq]
  change defect g (b (r, y)) ≤ 0 ↔ r ≤ 0
  have hline : HasDerivAt (fun t : ℝ => b (t, y))
      (δ • ∇ (defect g) (y : E3)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => δ * Real.arctan t) δ 0 := by
      simpa using (Real.hasDerivAt_arctan 0).const_mul δ
    have h2 : (fun t : ℝ => b (t, y)) =
        fun t : ℝ => (y : E3) + (δ * Real.arctan t) • ∇ (defect g) (y : E3) := rfl
    rw [h2]
    exact (h1.smul_const (∇ (defect g) (y : E3))).const_add (y : E3)
  have hG : HasFDerivAt (defect g) (fderiv ℝ (defect g) (y : E3)) (b (0, y)) := by
    rw [show b (0, y) = y from QuantumRep.standardThickening_apply_zero g δ y]
    exact ((Surface.contDiff_defect g).differentiable (by simp) _).hasFDerivAt
  have hd := hG.comp_hasDerivAt 0 hline
  refine pos_iff_of_hasDerivAt ((Surface.contDiff_defect g).continuous.comp
    (hbs.continuous.comp (Continuous.prodMk_left y))) (fun t => ?_) hd ?_ r
  · refine ⟨fun ht => ?_, fun ht => ?_⟩
    · have hmem : b (t, y) ∈ Surface.standard g :=
        ((Surface.isRegularLevelSet_standard g).mem_iff _).2 ht
      have h2 : QuantumRep.standardThickening g δ (y, t) =
          QuantumRep.standardThickening g δ (⟨b (t, y), hmem⟩, 0) :=
        (QuantumRep.standardThickening_apply_zero g δ ⟨b (t, y), hmem⟩).symm
      exact congrArg Prod.snd (hinj h2)
    · subst ht
      change defect g (b (0, y)) = 0
      rw [show b (0, y) = y from QuantumRep.standardThickening_apply_zero g δ y]
      exact ((Surface.isRegularLevelSet_standard g).mem_iff _).1 y.2
  · rw [map_smul, smul_eq_mul, ← Manifold.inner_gradient_left, real_inner_self_eq_norm_sq]
    have hne : ∇ (defect g) (y : E3) ≠ 0 := fun h0 => fderiv_defect_ne_zero y.2 (by
      rw [Manifold.fderiv_eq_innerSL_gradient, h0, map_zero])
    positivity

variable {M : BordismB.ClosedOrientedManifold 3} {g : ℕ} {H₁ H₂ : Set M.carrier}

/-- **The bicollar of a Heegaard surface**: the common surface of a smooth splitting has a
bicollar, oriented with `M`, whose non-positive heights lie in the first piece and the
non-negative ones in the second. -/
theorem exists_bicollar_of_splitting (h : IsSmoothHeegaardSplitting g H₁ H₂) :
    ∃ (L : BordismB.ClosedOrientedManifold 2) (β : ℝ × L.carrier → M.carrier),
      (∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β p) ∧ Function.Injective β ∧
      (∀ p, (Manifold.lineOrientation.prod L.orientation).PreservesAt M.orientation β p) ∧
      (∀ p, β p ∈ H₁ ↔ p.1 ≤ 0) ∧ (∀ p, β p ∈ H₂ ↔ 0 ≤ p.1) ∧
      H₁ ∩ H₂ ⊆ β '' {p | p.1 = 0} := by
  obtain ⟨f, hf, hinjW, hfH⟩ := h.isSmoothHandlebody_fst
  obtain ⟨T, hT, hinjT⟩ := hinjW.exists_mem_nhdsSet (isCompact_smoothHandlebody g)
    (fun x hx => (hf ⟨x, hx⟩).contMDiffAt.continuousAt) fun x hx => by
      obtain ⟨Φ, hxΦ, heq⟩ := hf ⟨x, hx⟩
      exact ⟨Φ.source, Φ.open_source.mem_nhds hxΦ, fun a ha c hc hac =>
        Φ.toPartialEquiv.injOn ha hc ((heq ha).symm.trans (hac.trans (heq hc)))⟩
  let V : Set E3 := {x | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x}
  have hV : IsOpen V := isOpen_iff_mem_nhds.2 fun x ⟨Φ, hxΦ, heq⟩ =>
    mem_of_superset (Φ.open_source.mem_nhds hxΦ) fun z hz => ⟨Φ, hz, heq⟩
  obtain ⟨O, hO, hWO, hOT⟩ := mem_nhdsSet_iff_exists.1 hT
  have hWU : smoothHandlebody g ⊆ O ∩ V := fun x hx => ⟨hWO hx, hf ⟨x, hx⟩⟩
  have hcar : Surface.standard g ⊆ smoothHandlebody g := fun q hq => le_of_eq hq
  obtain ⟨b, hbd, hbinj, hbU, hb0, hbW⟩ :=
    exists_standardCollar g (hO.inter hV) (hcar.trans hWU)
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : PreconnectedSpace (Surface.standard g) :=
    isPreconnected_iff_preconnectedSpace.1
      (isPathConnected_carrier g).isConnected.isPreconnected
  let L : BordismB.ClosedOrientedManifold 2 :=
    { carrier := Surface.standard g
      orientation := Surface.standardOrientation g }
  set β : ℝ × Surface.standard g → M.carrier := f ∘ b
  have hβd : ∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ β p := fun p =>
    IsLocalDiffeomorphAt.comp (𝓡 3) M.carrier (hbd p) (hbU (mem_range_self p)).2
  have hβinj : Function.Injective β := fun p q hpq =>
    hbinj (hinjT (hOT (hbU (mem_range_self p)).1) (hOT (hbU (mem_range_self q)).1) hpq)
  have hin : ∀ p, β p ∈ H₁ ↔ p.1 ≤ 0 := fun p => by
    rw [← hbW p, ← hfH]
    exact ⟨fun ⟨x, hx, hxp⟩ => hinjT (hOT (hWO hx)) (hOT (hbU (mem_range_self p)).1) hxp ▸ hx,
      mem_image_of_mem f⟩
  have hfr : frontier H₁ = β '' {p | p.1 = 0} := by
    rw [← hfH, IsSmoothHandlebody.frontier_eq hf hinjW]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(0, ⟨q, hq⟩), rfl, congrArg f (hb0 ⟨q, hq⟩)⟩
    · rintro ⟨⟨r, y⟩, hr : r = 0, rfl⟩
      subst hr
      exact ⟨y, y.2, congrArg f (hb0 y).symm⟩
  have hclosed : IsClosed H₁ := h.isSmoothHandlebody_fst.isCompact.isClosed
  have hout : ∀ p, β p ∈ H₂ ↔ 0 ≤ p.1 := by
    intro p
    rcases lt_trichotomy p.1 0 with hp | hp | hp
    · refine iff_of_false (fun hp2 => ?_) hp.not_ge
      have hmem : β p ∈ frontier H₁ := h.inter_eq_frontier_fst ▸ ⟨(hin p).2 hp.le, hp2⟩
      obtain ⟨q, hq, hqp⟩ := hfr ▸ hmem
      exact hp.ne (hβinj hqp ▸ hq)
    · refine iff_of_true ?_ hp.ge
      have hmem : β p ∈ H₁ ∩ H₂ :=
        h.inter_eq_frontier_fst ▸ hfr ▸ mem_image_of_mem β (show p ∈ {p | p.1 = 0} from hp)
      exact hmem.2
    · refine iff_of_true ?_ hp.le
      have hu : β p ∈ H₁ ∪ H₂ := h.union_eq_univ ▸ mem_univ _
      exact hu.resolve_left fun h1 => hp.not_ge ((hin p).1 h1)
  have hmeet : H₁ ∩ H₂ ⊆ β '' {p | p.1 = 0} := (h.inter_eq_frontier_fst.trans hfr).subset
  rcases Manifold.Orientation.forall_preservesAt_or_forall_neg
      (Manifold.lineOrientation.prod L.orientation) M.orientation (n := ∞) (by simp)
      isPreconnected_univ (fun p _ => hβd p) with hs | hs
  · exact ⟨L, β, hβd, hβinj, fun p => hs p trivial, hin, hout, hmeet⟩
  · refine ⟨L.reverse, β, hβd, hβinj, fun p => ?_, hin, hout, hmeet⟩
    have h1 := (hs p trivial).neg
    rw [Manifold.Orientation.neg_neg, ← Manifold.Orientation.prod_neg] at h1
    exact h1

end Manifold3.GenusBound
