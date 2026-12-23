import Canon.Other.Proofs.Lemmas.Manifold.Chartwise.EndLevel
import Canon.Other.Proofs.Lemmas.Manifold.LevelSurfaceEuler
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.CyclicStack.LevelSplit
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Differentials

/-!
# Pieces of a sheet cut along a transversal level

A compact transversal part of a level in a side either has no part of positive Euler
characteristic or has a component of Euler characteristic one whose edge is connected: a disc.
The pieces into which a function cuts a sheet are such parts, in a side whose height agrees with
the function on the sheet.

## Main definitions

* `Canon.Sutured.IsLevelPart`: the hypotheses on a part of a level in a side.

## Main results

* `Canon.Sutured.IsLevelPart.eulerNonpos_or_exists_disc`
* `Canon.Sutured.exists_regular_sub_mul`
* `Canon.Sutured.IsCircleSheet.exists_isLevelPart`
-/

noncomputable section

open Set Filter Function Topology Metric MeasureTheory
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The set is the part in a compact side of the regular level `F = 0` of an open set, compact
and transversal to the edge. -/
structure IsLevelPart (L O : Set N) (h F : N → ℝ) : Prop where
  isCompactSide : Chartwise.IsCompactSide h
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F
  isOpen : IsOpen O
  eq : L = {x | x ∈ O ∧ 0 ≤ h x ∧ F x = 0}
  isCompact : IsCompact L
  regular : ∀ x ∈ L, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0
  transverse : ∀ x ∈ L, h x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x)

namespace IsLevelPart

variable {L O : Set N} {h F : N → ℝ}

/-- A closed relatively open part is again one. -/
theorem restrict (hL : IsLevelPart L O h F) {S U : Set N} (hS : IsClosed S) (hU : IsOpen U)
    (hSU : S = L ∩ U) : IsLevelPart S (O ∩ U) h F where
  isCompactSide := hL.isCompactSide
  contMDiff := hL.contMDiff
  isOpen := hL.isOpen.inter hU
  eq := by
    ext x
    rw [hSU, hL.eq]
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  isCompact := hL.isCompact.of_isClosed_subset hS (hSU ▸ inter_subset_left)
  regular x hx := hL.regular x (hSU ▸ hx :).1
  transverse x hx := hL.transverse x (hSU ▸ hx :).1

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- Every component is closed and relatively open. -/
theorem exists_isOpen_component (hL : IsLevelPart L O h F) {x : N} (hx : x ∈ L) :
    IsClosed (connectedComponentIn L x) ∧
      ∃ U, IsOpen U ∧ connectedComponentIn L x = L ∩ U := by
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart hL.isCompactSide hL.contMDiff
    hL.isOpen hL.eq hL.isCompact hL.regular hL.transverse
  have : CompactSpace L := isCompact_iff_compactSpace.1 hL.isCompact
  have := hM.locallyPathConnectedSpace
  obtain ⟨U, hU, hUe⟩ := isOpen_induced_iff.1 (isOpen_connectedComponent (x := (⟨x, hx⟩ : L)))
  refine ⟨?_, U, hU, ?_⟩
  · rw [connectedComponentIn_eq_image hx]
    exact (isClosed_connectedComponent.isCompact.image continuous_subtype_val).isClosed
  · rw [connectedComponentIn_eq_image hx, ← hUe, Subtype.image_preimage_coe]

/-- Without spheres off the edge, either no closed relatively open part has positive Euler
characteristic or a component of Euler characteristic one has connected edge. -/
theorem eulerNonpos_or_exists_disc (hN : IsOrientableManifold 3 N) (hL : IsLevelPart L O h F)
    (hns : ∀ x ∈ L, (∀ y ∈ connectedComponentIn L x, h y ≠ 0) →
      IsEmpty (connectedComponentIn L x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    EulerNonpos L ∨ ∃ D U : Set N, IsOpen U ∧ D = L ∩ U ∧ IsCompact D ∧ IsConnected D ∧
      (D ∩ {x | h x = 0}).Nonempty ∧ IsPreconnected (D ∩ {x | h x = 0}) ∧ HasEulerChar D 1 := by
  refine or_iff_not_imp_left.2 fun hnot => ?_
  simp only [EulerNonpos, not_forall] at hnot
  obtain ⟨S, hSL, hS, ⟨U, hU, hSU⟩, hneg⟩ := hnot
  have hS' := hL.restrict hS hU hSU
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN hS'.isCompactSide hS'.contMDiff hS'.isOpen
    hS'.eq hS'.isCompact hS'.regular hS'.transverse
  obtain ⟨x, hpos⟩ : ∃ x : S, ¬ ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ 0 := by
    by_contra! hall
    obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) hall
    exact hneg ⟨χ, hχ, hle.trans_eq Finset.sum_const_zero⟩
  obtain ⟨a, ha, -, hon, hoff⟩ := exists_hasEulerChar_component_levelPart hN hS'.isCompactSide
    hS'.contMDiff hS'.isOpen hS'.eq hS'.isCompact hS'.regular hS'.transverse x
  have hxL : x.1 ∈ L := hSL x.2
  have hCS : connectedComponentIn L x.1 = connectedComponentIn S x.1 := by
    refine Subset.antisymm ?_ (connectedComponentIn_mono _ hSL)
    have hcl : IsClopen (Subtype.val ⁻¹' S : Set L) :=
      ⟨hS.preimage continuous_subtype_val, isOpen_induced_iff.2 ⟨U, hU, by
        ext y
        exact ⟨fun hy => hSU ▸ ⟨y.2, hy⟩, fun hy => (hSU ▸ hy :).2⟩⟩⟩
    refine isPreconnected_connectedComponentIn.subset_connectedComponentIn
      (mem_connectedComponentIn hxL) ?_
    rw [connectedComponentIn_eq_image hxL]
    rintro _ ⟨y, hy, rfl⟩
    exact hcl.connectedComponent_subset (x := ⟨x.1, hxL⟩) x.2 hy
  let e : connectedComponent x ≃ₜ connectedComponentIn L x.1 :=
    (Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans
      (Homeomorph.setCongr ((hCS.trans (connectedComponentIn_eq_image x.2)).symm))
  by_cases hy : ∀ y ∈ connectedComponent x, h y.1 ≠ 0
  · refine absurd ⟨a, ha, hoff hy ⟨fun s => (hns x.1 hxL ?_).false (e.symm.trans s)⟩⟩ hpos
    intro y hy'
    rw [hCS, connectedComponentIn_eq_image x.2] at hy'
    obtain ⟨z, hz, rfl⟩ := hy'
    exact hy z hz
  push Not at hy
  have ha1 : a = 1 := by
    have h1 := hon hy
    by_contra hne
    exact hpos ⟨a, ha, by omega⟩
  subst ha1
  obtain ⟨hclosed, V, hV, hDV⟩ := hL.exists_isOpen_component hxL
  have hD := hL.restrict hclosed hV hDV
  have hc : IsConnected (connectedComponentIn L x.1) :=
    ⟨⟨x.1, mem_connectedComponentIn hxL⟩, isPreconnected_connectedComponentIn⟩
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hD.isCompactSide hD.contMDiff
    hD.isOpen hD.eq hD.isCompact hD.regular hD.transverse
  have hor := isOrientableManifold_levelPart hN hD.isCompactSide hD.contMDiff hD.isOpen hD.eq
    hD.isCompact hD.regular hD.transverse hc.nonempty
  have := isCompact_iff_compactSpace.1 hD.isCompact
  have := Subtype.connectedSpace hc
  obtain ⟨g, b, hgb, -, -⟩ := hor.exists_isSurfaceOfType ⟨x.1, mem_connectedComponentIn hxL⟩
  obtain ⟨σ⟩ := hgb.boundaryComponents
  obtain ⟨z, hz, hz0⟩ := hy
  have hzD : z.1 ∈ connectedComponentIn L x.1 := by
    rw [hCS, connectedComponentIn_eq_image x.2]
    exact mem_image_of_mem _ hz
  have hzb : (⟨z.1, hzD⟩ : connectedComponentIn L x.1) ∈
      manifoldBoundary 2 (connectedComponentIn L x.1) := by rw [hB]; exact hz0
  have hb : 0 < b := Fin.pos (σ (ConnectedComponents.mk ⟨_, hzb⟩))
  have h1 := ha.of_homeomorph e
  have hχ : surfaceEulerChar g b = 1 :=
    (hgb.hasEulerChar hb).eulerCharacteristic_eq.symm.trans h1.eulerCharacteristic_eq
  have hb1 : b = 1 := by
    simp only [surfaceEulerChar] at hχ
    omega
  subst hb1
  refine ⟨_, V, hV, hDV, hD.isCompact, hc, ⟨z.1, hzD, hz0⟩, ?_, h1⟩
  have : Subsingleton (ConnectedComponents (manifoldBoundary 2 (connectedComponentIn L x.1))) :=
    σ.subsingleton
  have hpre : PreconnectedSpace (manifoldBoundary 2 (connectedComponentIn L x.1)) :=
    preconnectedSpace_iff_connectedComponent.2 fun y => eq_univ_of_forall fun z =>
      ConnectedComponents.coe_eq_coe'.1 (Subsingleton.elim _ _)
  have himg := isPreconnected_univ.image
    (fun y : manifoldBoundary 2 (connectedComponentIn L x.1) => (y : connectedComponentIn L x.1).1)
    (continuous_subtype_val.comp continuous_subtype_val).continuousOn
  convert himg using 1
  ext y
  constructor
  · rintro ⟨hyD, hy0⟩
    exact ⟨⟨⟨y, hyD⟩, by rw [hB]; exact hy0⟩, mem_univ _, rfl⟩
  · rintro ⟨⟨w, hw⟩, -, rfl⟩
    rw [hB] at hw
    exact ⟨w.2, hw⟩

end IsLevelPart

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N]

omit [T2Space N] in
/-- A function regular at its zeros where a non-negative one vanishes becomes regular at all its
zeros after a multiple of that one is taken off. -/
theorem exists_regular_sub_mul {s n : N → ℝ} (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ n) (hn0 : ∀ x, 0 ≤ n x)
    (hreg : ∀ x, n x = 0 → s x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x ≠ 0) :
    ∃ h : N → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h ∧
      (∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0) ∧
      ∀ x, n x = 0 → h x = s x ∧
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x := by
  set U : Set N := {x | n x ≠ 0}
  have hU : IsOpen U := isOpen_ne_fun hn.continuous continuous_const
  set ψ : N → ℝ := fun x => s x / n x
  have hψ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ U := hs.contMDiffOn.div₀ hn.contMDiffOn fun x hx => hx
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c ∉ ψ '' {x ∈ U | mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ψ x = 0} := by
    by_contra! hall
    have h0 := volume_image_critical_manifold_eq_zero hU hψ
    rw [eq_univ_of_forall hall, Real.volume_univ] at h0
    exact ENNReal.top_ne_zero h0
  set h : N → ℝ := fun x => s x - c * n x
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h := hs.sub (contMDiff_const.mul hn)
  have hzero : ∀ x, n x = 0 → h x = s x ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x := fun x hx => by
    refine ⟨by simp [h, hx], ?_⟩
    have hdn : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) n x = 0 := IsLocalMin.mfderiv_eq_zero
      (Eventually.of_forall fun y => hx.trans_le (hn0 y))
    have h1 := ((hs x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h2 := ((hn x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    rw [hdn] at h2
    refine ((h1.sub (((hasMFDerivAt_const c x)).mul h2)).congr_mfderiv ?_).mfderiv
    refine ContinuousLinearMap.ext fun (w : EuclideanSpace ℝ (Fin 3)) => ?_
    change (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x w) - (c * 0 + n x * 0) = _
    rw [mul_zero, mul_zero, add_zero]
    exact sub_zero _
  refine ⟨h, hh, fun x hx0 hd => ?_, hzero⟩
  by_cases hx : n x = 0
  · obtain ⟨h1, h2⟩ := hzero x hx
    exact hreg x hx (h1.symm.trans hx0) (h2.symm.trans hd)
  · have hψc : ψ x = c := by
      rw [show ψ x = s x / n x from rfl, div_eq_iff hx]
      linarith [show s x - c * n x = 0 from hx0]
    refine hc ⟨x, ⟨hx, ?_⟩, hψc⟩
    have heq : h =ᶠ[𝓝 x] n * (ψ - fun _ => c) := eventually_of_mem (hU.mem_nhds hx) fun y hy => by
      show s y - c * n y = n y * (s y / n y - c)
      field_simp [show n y ≠ 0 from hy]
    have h1 := (((hψ x hx).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h2 := ((hn x).mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)).hasMFDerivAt
    have h3 := (h2.mul (h1.sub (hasMFDerivAt_const c x))).congr_of_eventuallyEq heq
    rw [h3.mfderiv] at hd
    refine ContinuousLinearMap.ext fun (w : EuclideanSpace ℝ (Fin 3)) => ?_
    have h4 : n x * ((show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) ψ x w) - 0) +
        (ψ x - c) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) n x w) = 0 :=
      congrArg (fun f : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => f w) hd
    rw [hψc, sub_self, zero_mul, add_zero, sub_zero] at h4
    exact (mul_eq_zero.1 h4).resolve_left hx

omit [T2Space N] in
/-- Where a function crosses a sheet transversally, its non-negative part on the sheet is a part
of a level in a side whose height is the function on the sheet. -/
theorem IsCircleSheet.exists_isLevelPart {φ : N → ℂ} (hφ : IsCircleSheet φ) {s : N → ℝ}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ s)
    (htr : ∀ x, φ x = 1 → s x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, s y)) x)) :
    ∃ h, IsLevelPart ({x | φ x = 1} ∩ {x | 0 ≤ s x}) {x | 0 < (φ x).re} h (fun x => (φ x).im) ∧
      ∀ x, φ x = 1 → h x = s x := by
  have hre : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).re :=
    Complex.reCLM.contMDiff.comp hφ.contMDiff
  have him : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => (φ x).im :=
    Complex.imCLM.contMDiff.comp hφ.contMDiff
  set n : N → ℝ := fun x => Complex.normSq (φ x - 1)
  have hne : ∀ x, n x = 2 - 2 * (φ x).re := fun x => normSq_sub_one (hφ.norm_eq_one x)
  have hn : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ n := by
    rw [show n = fun x => 2 - 2 * (φ x).re from funext hne]
    exact contMDiff_const.sub (contMDiff_const.mul hre)
  have hn0 : ∀ x, n x = 0 → φ x = 1 := fun x hx => sub_eq_zero.1 (Complex.normSq_eq_zero.1 hx)
  obtain ⟨h, hh, hreg, hzero⟩ := exists_regular_sub_mul hs hn (fun x => Complex.normSq_nonneg _)
    fun x hx hsx h0 => by
      obtain ⟨v, hv⟩ := htr x (hn0 x hx) hsx ((0 : ℝ), (1 : ℝ))
      have h2 := (mfderiv_pair_apply (him.mdifferentiableAt (by simp))
        (hs.mdifferentiableAt (by simp)) v).symm.trans hv
      rw [h0] at h2
      exact zero_ne_one (α := ℝ) (congrArg Prod.snd h2)
  have hR0 : ∀ x, φ x = 1 → n x = 0 ∧ h x = s x ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = mfderiv (𝓡 3) 𝓘(ℝ, ℝ) s x := fun x hx => by
    have h0 : n x = 0 := by simp [n, hx]
    exact ⟨h0, hzero x h0⟩
  have htr' : ∀ x, φ x = 1 → h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, h y)) x) := fun x hx hx0 w => by
    obtain ⟨v, hv⟩ := htr x hx ((hR0 x hx).2.1 ▸ hx0) w
    refine ⟨v, Eq.trans ?_ hv⟩
    have hd1 := him.mdifferentiableAt (x := x) (by simp)
    refine (mfderiv_pair_apply hd1 (hh.mdifferentiableAt (by simp)) v).trans
      (Eq.trans ?_ (mfderiv_pair_apply hd1 (hs.mdifferentiableAt (by simp)) v).symm)
    rw [(hR0 x hx).2.2]
    rfl
  have hL : ({x | φ x = 1} ∩ {x | 0 ≤ s x}) =
      {x | x ∈ {x | 0 < (φ x).re} ∧ 0 ≤ h x ∧ (φ x).im = 0} := by
    ext x
    constructor
    · rintro ⟨hx : φ x = 1, hsx⟩
      exact ⟨by simp [hx], (hR0 x hx).2.1.symm ▸ hsx, by simp [hx]⟩
    · rintro ⟨hre' : 0 < (φ x).re, hsx, hi⟩
      have h1 : ‖φ x‖ = 1 := hφ.norm_eq_one x
      have hx : φ x = 1 := by
        have hsq := Complex.normSq_apply (φ x)
        rw [Complex.normSq_eq_norm_sq, h1, hi] at hsq
        exact Complex.ext (by simp; nlinarith) (by simpa using hi)
      exact ⟨hx, show 0 ≤ s x from (hR0 x hx).2.1 ▸ hsx⟩
  exact ⟨h, ⟨⟨hh, hreg, (isClosed_le continuous_const hh.continuous).isCompact⟩, him,
    isOpen_lt continuous_const hre.continuous, hL, ((isClosed_eq hφ.contMDiff.continuous
      continuous_const).inter (isClosed_le continuous_const hs.continuous)).isCompact,
    fun x hx => hφ.regular x hx.1, fun x hx => htr' x hx.1⟩, fun x hx => (hR0 x hx).2.1⟩

/-- A piece of a connected sheet that is no sphere has no sphere off its edge. -/
theorem IsCircleSheet.isEmpty_homeomorph_sphere_of_piece {φ : N → ℂ} {h F : N → ℝ} {O : Set N}
    {s : N → ℝ} (hL : IsLevelPart ({x | φ x = 1} ∩ {x | 0 ≤ s x}) O h F)
    (hs : Continuous s) (hc : IsConnected {x | φ x = 1})
    (hne : IsEmpty (↥{x | φ x = 1} ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) {x : N}
    (hx : x ∈ {x | φ x = 1} ∩ {x | 0 ≤ s x})
    (hoff : ∀ y ∈ connectedComponentIn ({x | φ x = 1} ∩ {x | 0 ≤ s x}) x, s y ≠ 0) :
    IsEmpty (connectedComponentIn ({x | φ x = 1} ∩ {x | 0 ≤ s x}) x ≃ₜ
      sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨hcl, U, hU, hCU⟩ := hL.exists_isOpen_component hx
  set C := connectedComponentIn ({x | φ x = 1} ∩ {x | 0 ≤ s x}) x
  have hCR : C ⊆ {x | φ x = 1} := (connectedComponentIn_subset _ _).trans inter_subset_left
  suffices hC : C = {x | φ x = 1} by
    rw [hC]
    exact hne
  have : PreconnectedSpace {x | φ x = 1} := Subtype.preconnectedSpace hc.isPreconnected
  have hclop : IsClopen (Subtype.val ⁻¹' C : Set {x | φ x = 1}) := by
    refine ⟨hcl.preimage continuous_subtype_val,
      isOpen_induced_iff.2 ⟨U ∩ {y | 0 < s y}, hU.inter (isOpen_lt continuous_const hs), ?_⟩⟩
    ext y
    refine ⟨fun hy => hCU.symm.subset ⟨⟨y.2, (show 0 < s y from hy.2).le⟩, hy.1⟩, fun hy => ?_⟩
    have hy' := hCU.subset hy
    exact ⟨hy'.2, lt_of_le_of_ne hy'.1.2 (Ne.symm (hoff y.1 hy))⟩
  have huniv := hclop.eq_univ ⟨⟨x, hx.1⟩, mem_connectedComponentIn hx⟩
  exact Subset.antisymm hCR fun y hy => (huniv.symm.subset (mem_univ (⟨y, hy⟩ : {x | φ x = 1})) :)

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- On the first sheet the second passes where the turn is an integer. -/
theorem turn_eq_one_iff {φ : N → ℂ} {u : N → ℝ} {x : N} (hx : φ x = 1) :
    turn φ u x = 1 ↔ ∃ n : ℤ, u x = n := by
  rw [show turn φ u x = φ x * (Circle.exp (2 * Real.pi * u x) : ℂ) from rfl, hx, one_mul]
  have h := exp_two_pi_eq_iff (s := u x) (t := 0)
  simp only [mul_zero, Circle.exp_zero, zero_add] at h
  rw [← h]
  exact Circle.coe_eq_one

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Composed with a function of non-zero derivative a function stays transversal. -/
theorem surjective_mfderiv_pair_comp {F u : N → ℝ} {x : N}
    (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F x) (hu : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) u x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, u y)) x)) {g : ℝ → ℝ} {d : ℝ}
    (hg : HasDerivAt g d (u x)) (hd : d ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, g (u y))) x) := by
  intro w
  obtain ⟨v, hv⟩ := h ((show ℝ × ℝ from w).1, (show ℝ × ℝ from w).2 / d)
  have h1 := (mfderiv_pair_apply hF hu v).symm.trans hv
  have hgu := hg.hasFDerivAt.hasMFDerivAt.comp x hu.hasMFDerivAt
  refine ⟨v, (mfderiv_pair_apply hF hgu.mdifferentiableAt v).trans ?_⟩
  rw [hgu.mfderiv]
  refine Prod.ext (congrArg Prod.fst h1 :) ?_
  show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v) * d = (show ℝ × ℝ from w).2
  rw [show (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v) = (show ℝ × ℝ from w).2 / d from
    congrArg Prod.snd h1, div_mul_cancel₀ _ hd]

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] in
/-- Where a sheet turned by a function crosses the sheet, the function is transversal to it. -/
theorem Crosses.surjective_angle {φ : N → ℂ} {u : N → ℝ}
    (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (h : Crosses φ (turn φ u)) {x : N} (hx : φ x = 1) {n : ℤ} (hn : u x = n) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, u y)) x) := by
  have h0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have him : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x :=
    ((Complex.imCLM.contMDiff.comp hφ) x).mdifferentiableAt h0
  have hre : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).re) x :=
    ((Complex.reCLM.contMDiff.comp hφ) x).mdifferentiableAt h0
  have hcu : 2 * Real.pi * u x = 0 + (n : ℝ) * (2 * Real.pi) := by rw [hn]; ring
  have hc : Real.cos (2 * Real.pi * u x) = 1 := by
    rw [hcu, Real.cos_add_int_mul_two_pi, Real.cos_zero]
  have hs : Real.sin (2 * Real.pi * u x) = 0 := by
    rw [hcu, Real.sin_add_int_mul_two_pi, Real.sin_zero]
  have hcos := ((hasDerivAt_id (u x)).const_mul (2 * Real.pi)).cos.hasFDerivAt.hasMFDerivAt.comp x
    (hu.mdifferentiableAt h0).hasMFDerivAt
  have hsin := ((hasDerivAt_id (u x)).const_mul (2 * Real.pi)).sin.hasFDerivAt.hasMFDerivAt.comp x
    (hu.mdifferentiableAt h0).hasMFDerivAt
  have hf := (him.hasMFDerivAt.mul hcos).add (hre.hasMFDerivAt.mul hsin)
  have heq : (fun y => (turn φ u y).im) = fun y => (φ y).im * Real.cos (2 * Real.pi * u y) +
      (φ y).re * Real.sin (2 * Real.pi * u y) := by
    funext y
    show (φ y * (Circle.exp (2 * Real.pi * u y) : ℂ)).im = _
    rw [Circle.coe_exp, Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
    ring
  intro w
  set a := (show ℝ × ℝ from w).1
  set b := (show ℝ × ℝ from w).2
  obtain ⟨v, hv⟩ := h x hx ((turn_eq_one_iff hx).2 ⟨n, hn⟩) ((a, a + 2 * Real.pi * b) : ℝ × ℝ)
  have h1 := (mfderiv_pair_apply him (by rw [heq]; exact hf.mdifferentiableAt) v).symm.trans hv
  refine ⟨v, (mfderiv_pair_apply him (hu.mdifferentiableAt h0) v).trans
    (Prod.ext (congrArg Prod.fst h1 :) ?_)⟩
  set A := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x v)
  set B := (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x v)
  have ha : A = a := congrArg Prod.fst h1
  have hb : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u y).im) x v) =
      a + 2 * Real.pi * b := congrArg Prod.snd h1
  have hf' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (turn φ u y).im) x _ :=
    hf.congr_of_eventuallyEq (Eventually.of_forall fun y => congrFun heq y)
  rw [hf'.mfderiv] at hb
  have hb' : ((φ x).im * (B * (-Real.sin (2 * Real.pi * u x) * (2 * Real.pi * 1))) +
      Real.cos (2 * Real.pi * u x) * A) +
      ((φ x).re * (B * (Real.cos (2 * Real.pi * u x) * (2 * Real.pi * 1))) +
      Real.sin (2 * Real.pi * u x) * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).re) x v)) =
      a + 2 * Real.pi * b := hb
  rw [hc, hs, hx] at hb'
  generalize (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).re) x v) = C at hb'
  simp only [Complex.one_re, Complex.one_im, neg_zero, zero_mul, mul_zero, one_mul, mul_one,
    zero_add, add_zero, ha] at hb'
  show B = b
  exact mul_right_cancel₀ Real.two_pi_pos.ne' (by linarith)

end Canon.Sutured

end
