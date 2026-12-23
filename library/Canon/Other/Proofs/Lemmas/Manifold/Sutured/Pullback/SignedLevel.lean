import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CutGenus
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.DiscPieces.DiscUnion
import Canon.Other.Proofs.Lemmas.Manifold.LevelCurves
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Bound.SheetEuler

/-!
# Levels with the signs of the sutures

A competitor that is allowed sphere components is a signed level. Its clopen parts in the piece
have Euler characteristics, not positive for those off the edge without spheres. A signed level
crossing a sheet transversally does so on the edge with the height as third coordinate, so it
meets the sheet in finitely many circles and arcs.

## Main definitions

* `Canon.Sutured.Piece.IsSignedLevel`

## Main results

* `Canon.Sutured.Piece.IsSignedLevel.exists_hasEulerChar`,
  `Canon.Sutured.Piece.IsSignedLevel.hasEulerChar_le_zero`
* `Canon.Sutured.Piece.IsSignedLevel.surjective_triple`,
  `Canon.Sutured.Piece.IsSignedLevel.finite_crossing`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

section Components

variable {X : Type*} [TopologicalSpace X] {A B S : Set X}

/-- The component of a point in a set is the component in the subspace. -/
theorem nonempty_homeomorph_connectedComponent (x : S) :
    Nonempty (connectedComponent x ≃ₜ connectedComponentIn S (x : X)) := by
  rw [connectedComponentIn_eq_image x.2]
  exact ⟨IsEmbedding.subtypeVal.homeomorphImage _⟩

/-- Finitely many components in the subspace are finitely many components in the space. -/
theorem finite_image_connectedComponentIn_of_range
    (h : (range (connectedComponent : S → Set S)).Finite) :
    (connectedComponentIn S '' S).Finite := by
  refine (h.image (Subtype.val '' ·)).subset ?_
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, mem_range_self ⟨x, hx⟩, (connectedComponentIn_eq_image hx).symm⟩

variable [T2Space X]

/-- An open trace on a set that is compact is a clopen part of the set. -/
theorem isClopenPart_inter {O : Set X} (hO : IsOpen O) (hc : IsCompact (S ∩ O)) :
    Chartwise.IsClopenPart (S ∩ O) S :=
  ⟨inter_subset_left, hc.isClosed, fun _ hx =>
    mem_of_superset (hO.mem_nhds hx.2) fun _ hy hyS => ⟨hyS, hy⟩⟩

/-- One of finitely many components of a compact set is cut out by an open set. -/
theorem exists_isOpen_inter_eq_connectedComponentIn (hS : IsCompact S)
    (hfin : (connectedComponentIn S '' S).Finite) (x : X) :
    ∃ O, IsOpen O ∧ S ∩ O = connectedComponentIn S x := by
  refine ⟨(⋃ C ∈ (connectedComponentIn S '' S) \ {connectedComponentIn S x}, C)ᶜ,
    (hfin.sdiff.isClosed_biUnion fun C hC => ?_).isOpen_compl, Subset.antisymm ?_ ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hC.1
    exact closure_subset_iff_isClosed.1 (isPreconnected_connectedComponentIn.closure
      |>.subset_connectedComponentIn (subset_closure (mem_connectedComponentIn hy))
        (closure_minimal (connectedComponentIn_subset _ _) hS.isClosed))
  · rintro y ⟨hy, hyO⟩
    by_contra hne
    refine hyO (mem_biUnion (x := connectedComponentIn S y) ⟨mem_image_of_mem _ hy, fun h => ?_⟩
      (mem_connectedComponentIn hy))
    exact hne (mem_singleton_iff.1 h ▸ mem_connectedComponentIn hy)
  · intro y hy
    refine ⟨connectedComponentIn_subset _ _ hy, fun hyU => ?_⟩
    obtain ⟨_, ⟨⟨z, -, rfl⟩, hne⟩, hyz⟩ := mem_iUnion₂.1 hyU
    exact hne ((connectedComponentIn_eq hyz).trans (connectedComponentIn_eq hy).symm)

omit [T2Space X] in
/-- A clopen part that misses a point has fewer components. -/
theorem ncard_connectedComponentIn_lt (h : Chartwise.IsClopenPart A B)
    (hfin : (connectedComponentIn B '' B).Finite) {x : X} (hx : x ∈ B) (hxA : x ∉ A) :
    (connectedComponentIn A '' A).ncard < (connectedComponentIn B '' B).ncard := by
  refine ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨?_, fun he => ?_⟩) hfin
  · rintro _ ⟨y, hy, rfl⟩
    exact ⟨y, h.subset hy, (h.connectedComponentIn_eq hy).symm⟩
  · obtain ⟨y, hy, hyx⟩ := he.superset (mem_image_of_mem _ hx)
    exact hxA (connectedComponentIn_subset A y (hyx.symm ▸ mem_connectedComponentIn hx))

end Components

namespace Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {P : Piece N} {φ : N → ℂ} {g : N → ℝ}

/-- The zero set in the piece of a function with the signs of the suture function on the edge,
regular in the piece and transversal to the edge. -/
structure IsSignedLevel (P : Piece N) (g : N → ℝ) : Prop where
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g
  regular : ∀ x, 0 ≤ P.height x → g x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0
  transverse : ∀ x, P.height x = 0 → g x = 0 →
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) x)
  zero_iff : ∀ x, P.height x = 0 → (g x = 0 ↔ P.sign x = 0)
  pos_iff : ∀ x, P.height x = 0 → (0 < g x ↔ 0 < P.sign x)

theorem IsCompetitor.isSignedLevel (hg : P.IsCompetitor g) : P.IsSignedLevel g :=
  ⟨hg.contMDiff, hg.regular, hg.transverse, hg.zero_iff, hg.pos_iff⟩

theorem IsCompetitor.sphereFree (hg : P.IsCompetitor g) : SphereFree (P.side ∩ g ⁻¹' {0}) :=
  hg.not_sphere

namespace IsSignedLevel

variable [IsManifold (𝓡 3) ∞ N] (hg : P.IsSignedLevel g)
include hg

omit [IsManifold (𝓡 3) ∞ N] in
theorem isCompetitor (hs : SphereFree (P.side ∩ g ⁻¹' {0})) : P.IsCompetitor g :=
  ⟨hg.contMDiff, hg.regular, hg.transverse, hg.zero_iff, hg.pos_iff, hs⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A signed level is compact. -/
theorem isCompact : IsCompact (P.side ∩ g ⁻¹' {0}) :=
  P.isCompact_side.inter_right (isClosed_singleton.preimage hg.contMDiff.continuous)

/-- Where a signed level meets the rim of a sheet the two equations and the height are
independent. -/
theorem surjective_triple (hφ : P.IsSheet φ) {x : N} (hx : P.height x = 0) (h0 : g x = 0)
    (h1 : φ x = 1) : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ)
      (fun y => (((φ y).im, g y), P.height y)) x) := by
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (φ y).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := fun hf => hf.mdifferentiableAt (by simp)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height x
  let S : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.sign x
  let B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x
  let I : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x
  have hh := hd P.isCompactSide.contMDiff
  have e1 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (P.height y, P.sign y, (φ y).im)) x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ) = A.prod (S.prod I) :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) _ x (A.prod (S.prod I)) from
      ⟨hh.hasMFDerivAt.1.prodMk
        ((hd P.contMDiff_sign).hasMFDerivAt.1.prodMk (hd hF).hasMFDerivAt.1),
        hh.hasMFDerivAt.2.prodMk ((hd P.contMDiff_sign).hasMFDerivAt.2.prodMk
          (hd hF).hasMFDerivAt.2)⟩).mfderiv
  have e2 : (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, g y)) x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) = A.prod B :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) _ x (A.prod B) from
      ⟨hh.hasMFDerivAt.1.prodMk (hd hg.contMDiff).hasMFDerivAt.1,
        hh.hasMFDerivAt.2.prodMk (hd hg.contMDiff).hasMFDerivAt.2⟩).mfderiv
  have e3 : (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) (fun y => (((φ y).im, g y), P.height y)) x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ) = (I.prod B).prod A :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) _ x ((I.prod B).prod A) from
      ⟨((hd hF).hasMFDerivAt.1.prodMk (hd hg.contMDiff).hasMFDerivAt.1).prodMk hh.hasMFDerivAt.1,
        ((hd hF).hasMFDerivAt.2.prodMk (hd hg.contMDiff).hasMFDerivAt.2).prodMk
          hh.hasMFDerivAt.2⟩).mfderiv
  have hsut := hφ.transverse_sutures x hx ((hg.zero_iff x hx).1 h0) h1
  -- a vector along the suture
  obtain ⟨v, hv⟩ := hsut ((0 : ℝ), (0 : ℝ), (1 : ℝ))
  rw [e1] at hv
  have hv' : ((A v, S v, I v) : ℝ × ℝ × ℝ) = (0, 0, 1) := hv
  simp only [Prod.mk.injEq] at hv'
  obtain ⟨hvA, hvS, hvI⟩ := hv' 
  -- along it the level vanishes
  set F : N → (ℝ × ℝ) × ℝ := fun y => ((P.height y, P.sign y), (φ y).im)
  have e4 : (mfderiv (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) F x :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] (ℝ × ℝ) × ℝ) = (A.prod S).prod I :=
    (show HasMFDerivAt (𝓡 3) 𝓘(ℝ, (ℝ × ℝ) × ℝ) F x ((A.prod S).prod I) from
      ⟨(hh.hasMFDerivAt.1.prodMk (hd P.contMDiff_sign).hasMFDerivAt.1).prodMk
        (hd hF).hasMFDerivAt.1,
        (hh.hasMFDerivAt.2.prodMk (hd P.contMDiff_sign).hasMFDerivAt.2).prodMk
          (hd hF).hasMFDerivAt.2⟩).mfderiv
  have hFs : Surjective ((A.prod S).prod I) := fun q => by
    obtain ⟨w, hw⟩ := hsut (q.1.1, q.1.2, q.2)
    rw [e1] at hw
    have hw' : ((A w, S w, I w) : ℝ × ℝ × ℝ) = (q.1.1, q.1.2, q.2) := hw
    simp only [Prod.mk.injEq] at hw'
    exact ⟨w, Prod.ext (Prod.ext hw'.1 hw'.2.1) hw'.2.2⟩
  obtain ⟨Φ, hxΦ, hΦ⟩ := isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    ((P.isCompactSide.contMDiff.prodMk_space P.contMDiff_sign).prodMk_space hF).contMDiffOn
    (mem_univ x) (g := F) (by
      rw [e4]
      exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((A.prod S).prod I).toLinearMap) (by simp)).2 hFs, hFs⟩)
  set Q : (ℝ × ℝ) × ℝ → ℝ := fun p => g (Φ.invFun p)
  have hFx : F x ∈ Φ.target := (hΦ hxΦ) ▸ Φ.map_source hxΦ
  have hQ : DifferentiableAt ℝ Q (F x) :=
    (contMDiffAt_iff_contDiffAt.1 ((hg.contMDiff (Φ.invFun (F x))).comp (F x)
      (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hFx)))).differentiableAt (by simp)
  have hgQ : g =ᶠ[𝓝 x] Q ∘ F := eventually_of_mem (Φ.open_source.mem_nhds hxΦ) fun y hy => by
    show g y = g (Φ.invFun (F y))
    rw [hΦ hy]
    exact congrArg g (Φ.left_inv hy).symm
  have e5 : B = (fderiv ℝ Q (F x)).comp ((A.prod S).prod I) := by
    have h := (hQ.hasFDerivAt.hasMFDerivAt.comp x
      ((hh.prodMk_space (hd P.contMDiff_sign)).prodMk_space (hd hF)).hasMFDerivAt
        ).congr_of_eventuallyEq hgQ
    rw [e4] at h
    exact h.mfderiv
  have hline : fderiv ℝ Q (F x) ((0, 0), 1) = 0 := by
    have hF0 : F x = ((0, 0), (φ x).im) := by simp [F, hx, (hg.zero_iff x hx).1 h0]
    have h2 : HasDerivAt (Q ∘ fun r => (((0 : ℝ), (0 : ℝ)), (φ x).im + r))
        (fderiv ℝ Q (F x) ((0, 0), 1)) 0 :=
      hQ.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) ((0 : ℝ), (0 : ℝ))).prodMk
          ((hasDerivAt_id' (0 : ℝ)).const_add _)) (by simp [hF0])
    refine h2.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq ?_)
    filter_upwards [(Continuous.tendsto' (by fun_prop) (0 : ℝ) (F x) (by simp [hF0]) :
        Tendsto (fun r => (((0 : ℝ), (0 : ℝ)), (φ x).im + r)) (𝓝 0) (𝓝 (F x))).eventually_mem
          (Φ.open_target.mem_nhds hFx)] with r hr
    have hs := Φ.map_target hr
    have h := (hΦ hs).trans (Φ.right_inv hr)
    simp only [F, Prod.mk.injEq] at h
    exact (hg.zero_iff _ h.1.1).2 h.1.2
  have hBv : B v = 0 := by
    rw [e5]
    show fderiv ℝ Q (F x) ((A v, S v), I v) = 0
    rw [hvA, hvS, hvI]
    exact hline
  rintro ⟨⟨a, b⟩, t⟩
  obtain ⟨w, hw⟩ := hg.transverse x hx h0 (t, b)
  rw [e2] at hw
  have hw' : ((A w, B w) : ℝ × ℝ) = (t, b) := hw
  simp only [Prod.mk.injEq] at hw'
  let w' : EuclideanSpace ℝ (Fin 3) := w
  let v' : EuclideanSpace ℝ (Fin 3) := v
  refine ⟨w' + (a - I w') • v', ?_⟩
  rw [e3]
  show ((I (w' + (a - I w') • v'), B (w' + (a - I w') • v')), A (w' + (a - I w') • v')) =
    ((a, b), t)
  simp only [map_add, map_smul, smul_eq_mul]
  rw [show A v' = 0 from hvA, show I v' = 1 from hvI, show B v' = 0 from hBv,
    show A w' = t from hw'.1, show B w' = b from hw'.2]
  ring_nf

variable {O : Set N}

omit [IsManifold (𝓡 3) ∞ N] in
private theorem levelPart_facts :
    P.side ∩ g ⁻¹' {0} ∩ O = {x | x ∈ O ∧ 0 ≤ P.height x ∧ g x = 0} ∧
      (∀ x ∈ P.side ∩ g ⁻¹' {0} ∩ O, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0) ∧
      ∀ x ∈ P.side ∩ g ⁻¹' {0} ∩ O, P.height x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y, P.height y)) x) :=
  ⟨Set.ext fun x => and_comm, fun x hx => hg.regular x hx.1.1 hx.1.2, fun x hx h0 =>
    surjective_mfderiv_swap_pair (hg.contMDiff.mdifferentiableAt (by simp))
      (P.isCompactSide.contMDiff.mdifferentiableAt (by simp)) (hg.transverse x h0 hx.1.2)⟩

variable [T2Space N]

/-- A signed level transversal to a sheet meets it in finitely many components. -/
theorem finite_crossing (hφ : P.IsSheet φ)
    (htr : ∀ x ∈ P.sheet φ, g x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, g y)) x)) :
    (connectedComponentIn (P.sheet φ ∩ g ⁻¹' {0}) '' (P.sheet φ ∩ g ⁻¹' {0})).Finite := by
  set C := P.sheet φ ∩ g ⁻¹' {0}
  have hC : C = {x | x ∈ {y | 0 < (φ y).re} ∧ (φ x).im = 0 ∧ g x = 0 ∧ 0 ≤ P.height x} := by
    ext x
    simp only [C, hφ.sheet_eq, mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_singleton_iff]
    tauto
  have hZ := oneManifoldBoundary_pairLevel (g₁ := fun y => (φ y).im) (g₂ := g) (f := P.height)
    (Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) hg.contMDiff P.isCompactSide.contMDiff
    (isOpen_lt continuous_const (Complex.continuous_re.comp hφ.contMDiff.continuous)) hC
    (fun x hx => htr x hx.1 hx.2) fun x hx h0 => hg.surjective_triple hφ h0 hx.2 hx.1.2
  have : CompactSpace C := isCompact_iff_compactSpace.1
    (hφ.isCompact_sheet.inter_right (isClosed_singleton.preimage hg.contMDiff.continuous))
  exact finite_image_connectedComponentIn_of_range hZ.finite_components

variable [SigmaCompactSpace N]

/-- A clopen part of a signed level has an Euler characteristic. -/
theorem exists_hasEulerChar (hN : IsOrientableManifold 3 N) (hO : IsOpen O)
    (hc : IsCompact (P.side ∩ g ⁻¹' {0} ∩ O)) :
    ∃ χ, HasEulerChar ↥(P.side ∩ g ⁻¹' {0} ∩ O) χ := by
  obtain ⟨hL, hreg, htr⟩ := hg.levelPart_facts (O := O)
  obtain ⟨-, χ, hχ, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hg.contMDiff hO hL hc
    hreg htr
  exact ⟨χ, hχ⟩

/-- A clopen part of a signed level off the edge without spheres has no positive Euler
characteristic. -/
theorem hasEulerChar_le_zero (hN : IsOrientableManifold 3 N) (hO : IsOpen O)
    (hc : IsCompact (P.side ∩ g ⁻¹' {0} ∩ O))
    (hoff : ∀ x ∈ P.side ∩ g ⁻¹' {0} ∩ O, P.height x ≠ 0)
    (hs : SphereFree (P.side ∩ g ⁻¹' {0} ∩ O)) {χ : ℤ}
    (h : HasEulerChar ↥(P.side ∩ g ⁻¹' {0} ∩ O) χ) : χ ≤ 0 := by
  obtain ⟨hL, hreg, htr⟩ := hg.levelPart_facts (O := O)
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hg.contMDiff hO hL hc
    hreg htr
  obtain ⟨a, ha, hle⟩ := exists_hasEulerChar_of_components hfin (fun _ => 0) fun x => by
    obtain ⟨a, ha, -, -, h0⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
      hg.contMDiff hO hL hc hreg htr x
    refine ⟨a, ha, h0 (fun y _ => hoff y y.2) ⟨fun e => ?_⟩⟩
    obtain ⟨ψ⟩ := nonempty_homeomorph_connectedComponent x
    exact (hs x x.2).false (ψ.symm.trans e)
  exact (h.unique ha).trans_le (hle.trans_eq (Finset.sum_const_zero))

/-- A signed level has finitely many components. -/
theorem finite_components (hN : IsOrientableManifold 3 N) :
    (connectedComponentIn (P.side ∩ g ⁻¹' {0}) '' (P.side ∩ g ⁻¹' {0})).Finite := by
  obtain ⟨hL, hreg, htr⟩ := hg.levelPart_facts (O := univ)
  simp only [inter_univ] at hL hreg htr
  obtain ⟨hfin, -⟩ := exists_hasEulerChar_levelPart hN P.isCompactSide hg.contMDiff isOpen_univ hL
    hg.isCompact hreg htr
  exact finite_image_connectedComponentIn_of_range hfin

/-- A sphere component of a signed level has Euler characteristic two and misses the edge. -/
theorem sphere_component (hN : IsOrientableManifold 3 N) {x : N}
    (hx : x ∈ P.side ∩ g ⁻¹' {0})
    (e : connectedComponentIn (P.side ∩ g ⁻¹' {0}) x ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    HasEulerChar ↥(connectedComponentIn (P.side ∩ g ⁻¹' {0}) x) 2 ∧
      ∀ y ∈ connectedComponentIn (P.side ∩ g ⁻¹' {0}) x, P.height y ≠ 0 := by
  have h2 := hasEulerChar_spaceSphere.of_homeomorph e.symm
  refine ⟨h2, fun y hy h0 => ?_⟩
  obtain ⟨hL, hreg, htr⟩ := hg.levelPart_facts (O := univ)
  simp only [inter_univ] at hL hreg htr
  set z : ↥(P.side ∩ g ⁻¹' {0}) := ⟨x, hx⟩
  obtain ⟨a, ha, -, h1, -⟩ := exists_hasEulerChar_component_levelPart hN P.isCompactSide
    hg.contMDiff isOpen_univ hL hg.isCompact hreg htr z
  obtain ⟨ψ⟩ := nonempty_homeomorph_connectedComponent z
  have hy' := hy
  rw [connectedComponentIn_eq_image hx] at hy'
  obtain ⟨w, hw, rfl⟩ := hy'
  have := (ha.unique (h2.of_homeomorph ψ.symm)) ▸ h1 ⟨w, hw, h0⟩
  norm_num at this

end IsSignedLevel

end Piece

end Canon.Sutured

end
