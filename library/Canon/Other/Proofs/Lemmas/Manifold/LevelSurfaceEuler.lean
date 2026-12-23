import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Sum
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SideManifold
import Canon.Other.Proofs.Lemmas.Manifold.Open.Submanifold
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Lemmas.Manifold.ProductBox
import Canon.Other.Proofs.Lemmas.Manifold.ProductLineOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Regular.Pair
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BorderedEuler
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SimplyConnectedClassification
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EulerComponents

/-!
# The Euler characteristic of a level surface in a side

A compact part of a regular level of a function in a compact side, transversal to the edge, is an
orientable surface whose boundary is its part on the edge, as its product with an interval is open
in the side. So it has an Euler characteristic: each component at most two, at most one if it
meets the edge, and positive off the edge only for spheres.

## Main results

* `Canon.isTopologicalManifoldWithBoundary_levelPart`
* `Canon.isOrientableManifold_levelPart`
* `Canon.exists_hasEulerChar_component_levelPart`
* `Canon.exists_hasEulerChar_levelPart`
-/

noncomputable section

open Set Filter Topology Function Metric
open scoped Manifold ContDiff

namespace Canon

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] {h F : N → ℝ} {O L : Set N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- A function with non-zero differential has differential onto the line. -/
theorem surjective_mfderiv_of_ne_zero {x : N} (hx : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x) := by
  obtain ⟨v, hv⟩ : ∃ v, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x v ≠ (0 : ℝ) := by
    by_contra! hall
    exact hx (ContinuousLinearMap.ext hall)
  intro t
  refine ⟨((show ℝ from t) / (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x v)) • v, ?_⟩
  rw [map_smul]
  exact div_mul_cancel₀ (show ℝ from t) hv

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] in
/-- The order of two functions does not matter for their joint differential to be onto. -/
theorem surjective_mfderiv_swap_pair {x : N} (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) F x)
    (hh : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) h x)
    (hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, F y)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x) := by
  let σ := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  have hd := σ.hasFDerivAt.hasMFDerivAt.comp x (hh.prodMk_space hF).hasMFDerivAt
  rw [show (fun y => (F y, h y)) = σ ∘ fun y => (h y, F y) from rfl, hd.mfderiv]
  exact σ.surjective.comp hs

/-- A compact transversal part of a regular level in a side is a surface whose boundary is its
part on the edge. -/
theorem isTopologicalManifoldWithBoundary_levelPart [SigmaCompactSpace N]
    (hh : Chartwise.IsCompactSide h) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hO : IsOpen O)
    (hL : L = {x | x ∈ O ∧ 0 ≤ h x ∧ F x = 0}) (hc : IsCompact L)
    (hreg : ∀ x ∈ L, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (htr : ∀ x ∈ L, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x)) :
    IsTopologicalManifoldWithBoundary 2 L ∧ manifoldBoundary 2 L = {x : L | h x = 0} := by
  obtain ⟨X, K, V₁, -, -, -, hV₁, hLV, -, hX, -⟩ := exists_field_mfderiv_eq_tangent hO
    hF.contMDiffOn hh.contMDiff.contMDiffOn hc (fun x hx => (hL ▸ hx :).1)
    (fun x hx => surjective_mfderiv_of_ne_zero (hreg x hx)) htr (1 : ℝ)
  let U : TopologicalSpace.Opens N := ⟨O ∩ V₁, hO.inter hV₁⟩
  have hsub : ∀ x : U, (x : N) ∈ V₁ := fun x => x.2.2
  have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : U → N) := contMDiff_subtype_val
  have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] (g : N → V) (x : U),
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) g x →
      mfderiv (𝓡 3) 𝓘(ℝ, V) (fun y : U => g y) x = mfderiv (𝓡 3) 𝓘(ℝ, V) g x := by
    intro V _ _ g x hg
    rw [show (fun y : U => g y) = g ∘ Subtype.val from rfl,
      mfderiv_comp x hg (hval.mdifferentiableAt (by simp)), mfderiv_subtypeVal_opens]
    exact ContinuousLinearMap.comp_id _
  have hregU : ∀ x : U, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y : U => F y) x ≠ 0 := fun x h0 => by
    have h1 := hX x.1 (hsub x)
    rw [← hd F x (hF.mdifferentiableAt (by simp)), h0] at h1
    exact zero_ne_one (α := ℝ) h1
  have htrU : ∀ x : U, F x = 0 → h x = 0 → Surjective
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y : U => (F y, h y)) x) := fun x hFx hhx => by
    rw [hd (fun y => (F y, h y)) x ((hF.prodMk_space hh.contMDiff).mdifferentiableAt (by simp))]
    exact htr x (hL.superset ⟨x.2.1, hhx.ge, hFx⟩) hhx
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  have : LocallyCompactSpace U := hO.inter hV₁ |>.locallyCompactSpace
  have : SigmaCompactSpace U := inferInstance
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_halfLevel (hF.comp hval)
    (hh.contMDiff.comp hval) (fun x _ => hregU x) htrU
  have hmem : ∀ x : L, x.1 ∈ O ∧ 0 ≤ h x.1 ∧ F x.1 = 0 := fun x => hL.subset x.2
  let e : {x : U | F x = 0 ∧ 0 ≤ h x} ≃ₜ L :=
    { toFun := fun x => ⟨x.1.1, hL.superset ⟨x.1.2.1, x.2.2, x.2.1⟩⟩
      invFun := fun x => ⟨⟨x.1, (hmem x).1, hLV x.2⟩, (hmem x).2.2, (hmem x).2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  refine ⟨hM.of_homeomorph e, ?_⟩
  rw [← image_manifoldBoundary e]
  refine ext fun x => ⟨?_, fun hx => ⟨e.symm x, ?_, e.apply_symm_apply x⟩⟩
  · rintro ⟨y, hy, rfl⟩
    exact (hB.subset hy :)
  · exact hB.superset hx

/-- A compact transversal part of a regular level in a side of an orientable manifold is
orientable. -/
theorem isOrientableManifold_levelPart [SigmaCompactSpace N] (hN : IsOrientableManifold 3 N)
    (hh : Chartwise.IsCompactSide h) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hO : IsOpen O)
    (hL : L = {x | x ∈ O ∧ 0 ≤ h x ∧ F x = 0}) (hc : IsCompact L)
    (hreg : ∀ x ∈ L, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (htr : ∀ x ∈ L, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x))
    (hne : L.Nonempty) : IsOrientableManifold 2 L := by
  have : SecondCountableTopology N :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨O', hO', hLO', -, r, hr, hbox⟩ := exists_productBox hO hF.contMDiffOn
    hh.contMDiff.contMDiffOn hL hc (fun x hx => surjective_mfderiv_of_ne_zero (hreg x hx)) htr
  obtain ⟨e, -⟩ := hbox r ⟨hr, le_rfl⟩
  let B := OpenPartialHomeomorph.univBall (0 : ℝ) r
  let b : ℝ ≃ₜ ball (0 : ℝ) r :=
    ((Homeomorph.Set.univ ℝ).symm.trans (Homeomorph.setCongr
      (OpenPartialHomeomorph.univBall_source (0 : ℝ) r).symm)).trans
      (B.toHomeomorphSourceTarget.trans
        (Homeomorph.setCongr (OpenPartialHomeomorph.univBall_target (0 : ℝ) hr)))
  let T : Set {x // 0 ≤ h x} := {x | x.1 ∈ O' ∧ F x.1 ∈ ball (0 : ℝ) r}
  have hT : IsOpen T := (hO'.inter (isOpen_ball.preimage hF.continuous)).preimage
    continuous_subtype_val
  let t : {x | x ∈ O' ∧ 0 ≤ h x ∧ F x ∈ ball (0 : ℝ) r} ≃ₜ T :=
    { toFun := fun x => ⟨⟨x.1, x.2.2.1⟩, x.2.1, x.2.2.2⟩
      invFun := fun x => ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let q : L × ℝ ≃ₜ T := ((Homeomorph.refl L).prodCongr b).trans (e.symm.trans t)
  have : Nonempty L := hne.to_subtype
  exact isOrientableManifold_two_of_prod_real
    (isTopologicalManifoldWithBoundary_levelPart hh hF hO hL hc hreg htr).1
    ((hh.isOrientableManifold hN).of_isOpenEmbedding
      (hT.isOpenEmbedding_subtypeVal.comp q.isOpenEmbedding))

/-- A component of a compact transversal level part has an Euler characteristic at most two, at
most one when it meets the edge; off the edge it is not positive unless it is a sphere. -/
theorem exists_hasEulerChar_component_levelPart [SigmaCompactSpace N]
    (hN : IsOrientableManifold 3 N)
    (hh : Chartwise.IsCompactSide h) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hO : IsOpen O)
    (hL : L = {x | x ∈ O ∧ 0 ≤ h x ∧ F x = 0}) (hc : IsCompact L)
    (hreg : ∀ x ∈ L, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (htr : ∀ x ∈ L, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x)) (x : L) :
    ∃ χ, HasEulerChar (connectedComponent x) χ ∧ χ ≤ 2 ∧
      ((∃ y ∈ connectedComponent x, h y.1 = 0) → χ ≤ 1) ∧
      ((∀ y ∈ connectedComponent x, h y.1 ≠ 0) →
        IsEmpty (connectedComponent x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → χ ≤ 0) := by
  obtain ⟨hM, hB⟩ := isTopologicalManifoldWithBoundary_levelPart hh hF hO hL hc hreg htr
  have hor := isOrientableManifold_levelPart hN hh hF hO hL hc hreg htr ⟨x.1, x.2⟩
  have : CompactSpace L := isCompact_iff_compactSpace.1 hc
  have := hM.locallyPathConnectedSpace
  have hK : IsOpenEmbedding (Subtype.val : connectedComponent x → L) :=
    isOpen_connectedComponent.isOpenEmbedding_subtypeVal
  have : Nonempty (connectedComponent x) := ⟨⟨x, mem_connectedComponent⟩⟩
  have : CompactSpace (connectedComponent x) :=
    isCompact_iff_compactSpace.1 isClosed_connectedComponent.isCompact
  have : ConnectedSpace (connectedComponent x) :=
    Subtype.connectedSpace isConnected_connectedComponent
  have hKor := hor.of_isOpenEmbedding hK
  have hbd : ∀ y : connectedComponent x,
      y ∈ manifoldBoundary 2 (connectedComponent x) ↔ h y.1.1 = 0 := fun y => by
    rw [← mem_manifoldBoundary_iff_of_isOpenEmbedding hK, hB]; rfl
  obtain ⟨g, b, hgb, -, -⟩ := hKor.exists_isSurfaceOfType ⟨x, mem_connectedComponent⟩
  obtain ⟨σ⟩ := hgb.boundaryComponents
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · have hno : ∀ y : connectedComponent x, h y.1.1 ≠ 0 := fun y hy =>
      (σ (ConnectedComponents.mk ⟨y, (hbd y).2 hy⟩)).elim0
    have hint : manifoldInterior 2 (connectedComponent x) = univ :=
      manifoldBoundary_eq_empty_iff.1 (eq_empty_of_forall_notMem fun y hy => hno y ((hbd y).1 hy))
    obtain ⟨g', hχ, hπ⟩ := hKor.exists_surfaceGroup hint
    refine ⟨_, hχ, by omega, fun ⟨y, hy, h0⟩ => absurd h0 (hno ⟨y, hy⟩), fun _ hns => ?_⟩
    by_contra hpos
    obtain rfl : g' = 0 := by omega
    obtain ⟨π⟩ := hπ ⟨x, mem_connectedComponent⟩
    have hs : Subsingleton (PresentedGroup {SurfaceWord.orientableWord 0}) := by
      refine subsingleton_of_forall_eq 1 fun z => ?_
      induction z using QuotientGroup.induction_on with
      | H w => rw [Subsingleton.elim w 1]; rfl
    have : Subsingleton (FundamentalGroup (connectedComponent x) ⟨x, mem_connectedComponent⟩) :=
      π.toEquiv.subsingleton
    exact (hgb.nonempty_homeomorph_sphere this).elim fun d => hns.false d
  · refine ⟨_, hgb.hasEulerChar hb, by simp only [surfaceEulerChar]; omega,
      fun _ => by simp only [surfaceEulerChar]; omega, fun hno => ?_⟩
    obtain ⟨⟨y, hy⟩, -⟩ := ConnectedComponents.surjective_coe (σ.symm ⟨0, hb⟩)
    exact absurd ((hbd y).1 hy) (hno y.1 y.2)

/-- A compact transversal part of a regular level in a side of an orientable manifold has an
Euler characteristic, finitely many components, and bounds on theirs add up. -/
theorem exists_hasEulerChar_levelPart [SigmaCompactSpace N] (hN : IsOrientableManifold 3 N)
    (hh : Chartwise.IsCompactSide h) (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F) (hO : IsOpen O)
    (hL : L = {x | x ∈ O ∧ 0 ≤ h x ∧ F x = 0}) (hc : IsCompact L)
    (hreg : ∀ x ∈ L, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F x ≠ 0)
    (htr : ∀ x ∈ L, h x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (F y, h y)) x)) :
    ∃ hfin : (range (connectedComponent : L → Set L)).Finite, ∃ χ, HasEulerChar L χ ∧
      χ ≤ 2 * hfin.toFinset.card := by
  obtain ⟨hM, -⟩ := isTopologicalManifoldWithBoundary_levelPart hh hF hO hL hc hreg htr
  have : CompactSpace L := isCompact_iff_compactSpace.1 hc
  have := hM.locallyPathConnectedSpace
  have hfin : (range (connectedComponent : L → Set L)).Finite := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (connectedComponent : L → Set L)
      (fun _ => isOpen_connectedComponent) fun x _ => mem_iUnion.2 ⟨x, mem_connectedComponent⟩
    refine (s.finite_toSet.image connectedComponent).subset ?_
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hs (mem_univ x))
    exact ⟨y, hy, connectedComponent_eq hxy⟩
  obtain ⟨χ, hχ, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 2) fun x => by
    obtain ⟨a, ha, h2, -⟩ := exists_hasEulerChar_component_levelPart hN hh hF hO hL hc hreg htr x
    exact ⟨a, ha, h2⟩
  exact ⟨hfin, χ, hχ, hle.trans (by simp [mul_comm])⟩

end Canon

end
