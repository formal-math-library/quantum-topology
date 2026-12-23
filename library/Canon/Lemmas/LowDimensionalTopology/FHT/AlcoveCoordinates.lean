/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.ThetaTorus
import Canon.Lemmas.KTheory.FHT.ThomTorusPush
import Canon.Lemmas.KTheory.FHT.TorusAlcove

/-!
# The open alcove through the classes of the coordinates

The alcove of the torus lies in any linear coordinates of the torus, and its frames are frames
over these coordinates.  A class of the open alcove, extended by zero to the coordinate space and
carried to the standard coordinates, goes to the torus as the extension by zero of its class in
the torus.

## Main definitions

* `LowDimensionalTopology.FHT.alcoveCoord`: the alcove in linear coordinates of the torus.
* `LowDimensionalTopology.FHT.alcoveFrame`: the frames over the alcove as frames over these coordinates.

## Main results

* `LowDimensionalTopology.FHT.toTorus_pushK_alcove`: the comparison of the extensions.
-/

open Topology Set Function LieAlgebra QuantumGroup LieStrata Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

-- the search for the actions on invariant parts passes through the instances of matrices
set_option synthInstance.maxHeartbeats 80000

noncomputable section

namespace LowDimensionalTopology.FHT

section General

variable {G X Y H P ι Q Q₁ R : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [T2Space X] [LocallyCompactSpace X] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [Nontrivial H] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace Q₁] [MulAction G Q₁]
  [TopologicalSpace R] [MulAction G R] [Fintype ι] [DecidableEq ι]
  {τ : CompactOperatorBundle G X H P}
  {σ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q}
  {σ₁ : CompactOperatorBundle G (WithTrivialAction G (ι → ℝ)) H Q₁}
  {ρ : CompactOperatorBundle G Y H R}
  {p : WithTrivialAction G (ι → ℝ) → X} {K : ι → SubMulAction G X} {Fπ : Q → P}
  (hπ : IsBundleMap σ τ p Fπ) (hp : IsLatticeQuotient p K)
  {T : ι → WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Ft : ι → Q → Q}
  (hT : ∀ c, IsBundleMap σ σ (T c) (Ft c))
  (hTc : ∀ c x i, (T c x).out i = x.out i + (Pi.single c (1 : ℝ) : ι → ℝ) i)
  (hTπ : ∀ c, Fπ ∘ Ft c = Fπ) (hσ : σ.HalfBoxesVanish)

include hT hTc hTπ in
/-- **A class carried through changed coordinates onto a bounded convex open set, on which the
quotient is an open embedding into an open part, goes to its extension by zero from that part.** -/
theorem toTorus_pushK_pushK
    (hinj : ∀ (C : Finset ι) (i : ι) (j : ℕ), i ∉ C → ∀ x,
      x - unitShift hT hTc ∅ j i x ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        x ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : ι → ℤ, ∃ f F, IsBundleMap σ σ f F ∧
      (∀ x i, (f x).out i = x.out i + (m i : ℝ)) ∧ Fπ ∘ F = Fπ)
    {j : ℕ} (hj : Fintype.card ι ≤ j)
    {l : WithTrivialAction G (ι → ℝ) → WithTrivialAction G (ι → ℝ)} {Fl : Q₁ → Q}
    (hl : IsBundleMap σ₁ σ l Fl)
    {f : Y → WithTrivialAction G (ι → ℝ)} {F : R → Q₁} (hf : IsBundleMap ρ σ₁ f F)
    {g : Y → X} {Fg : R → P} (hg : IsBundleMap ρ τ g Fg)
    (hgf : ∀ y, p (l (f y)) = g y) (hFF : ∀ q, Fπ (Fl (F q)) = Fg q)
    {U : Set (ι → ℝ)} (hUc : Convex ℝ U) (hUo : IsOpen U) (hUb : Bornology.IsBounded U)
    (hUn : U.Nonempty) {S : SubMulAction G (WithTrivialAction G (ι → ℝ))}
    (hS : ∀ x, x ∈ S ↔ x.out ∈ U) {D : SubMulAction G Y} (hfS : ∀ y ∈ D, l (f y) ∈ S)
    {V : SubMulAction G X} (hV : IsOpen (V : Set X))
    (hpV : MapsTo p (S : Set (WithTrivialAction G (ι → ℝ))) (V : Set X))
    (hpVo : IsOpenEmbedding (hpV.restrict p _ (V : Set X)))
    (hlm : MapsTo l (coordBox (G := G) (axisBox (∅ : Finset ι) univ) :
        Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ))))
    (hlmo : IsOpenEmbedding (hlm.restrict l
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ)))
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ)))))
    (hm : MapsTo f (D : Set Y)
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ))))
    (hmo : IsOpenEmbedding (hm.restrict f (D : Set Y)
      (coordBox (G := G) (axisBox (∅ : Finset ι) univ) : Set (WithTrivialAction G (ι → ℝ)))))
    (hgV : MapsTo g (D : Set Y) (V : Set X))
    (hgVo : IsOpenEmbedding (hgV.restrict g (D : Set Y) (V : Set X)))
    (x : ρ.PartK D j) :
    toTorus hπ hp hσ j (hl.pushK hlm hlmo j (hf.pushK hm hmo j x)) =
      τ.pushTop hV j (hg.pushK hgV hgVo j x) := by
  have hW : (S : Set (WithTrivialAction G (ι → ℝ))) ⊆
      coordBox (G := G) (axisBox (∅ : Finset ι) univ) := fun y _ i => by simp [axisBox]
  have hWo : IsOpenEmbedding (Set.inclusion hW) := IsOpenEmbedding.inclusion hW (by
    rw [show (S : Set (WithTrivialAction G (ι → ℝ))) = WithTrivialAction.out ⁻¹' U from
      Set.ext hS]
    exact (hUo.preimage continuous_id :).preimage continuous_subtype_val)
  have hmS : MapsTo (l ∘ f) (D : Set Y) (S : Set (WithTrivialAction G (ι → ℝ))) := hfS
  have ho₁ := hlmo.comp hmo
  have hoS : IsOpenEmbedding (hmS.restrict (l ∘ f) (D : Set Y) _) :=
    IsOpenEmbedding.of_comp _ hWo ho₁
  have hVT : (V : Set X) ⊆ (⊤ : SubMulAction G X) := fun _ _ => trivial
  have hto : IsOpenEmbedding (Set.inclusion hVT) :=
    IsOpenEmbedding.inclusion hVT (hV.preimage continuous_subtype_val)
  have hmT : MapsTo p (S : Set (WithTrivialAction G (ι → ℝ)))
      ((⊤ : SubMulAction G X) : Set X) := fun _ _ => trivial
  have hmTo : IsOpenEmbedding (hmT.restrict p _ ((⊤ : SubMulAction G X) : Set X)) :=
    hto.comp hpVo
  have e₁ := (hl.pushK_pushK hf hlm hlmo hm hmo ho₁ j x).trans
    ((σ.isBundleMap_id.pushK_pushK (hl.comp hf) hW hWo hmS hoS ho₁ j x).trans
      (IsBundleMap.pushK_congr _ (hl.comp hf) rfl rfl _ _ _ _ j x)).symm
  rw [e₁, toTorus_pushK hπ hp hT hTc hTπ hσ hinj hex hj hUc hUo hUb hUn hS hW hWo hmT hmTo]
  refine (hπ.pushK_pushK (hl.comp hf) hmT hmTo hmS hoS (hmTo.comp hoS) j _).trans
    (Eq.trans ?_ (τ.isBundleMap_id.pushK_pushK hg hVT hto hgV hgVo (hto.comp hgVo) j x).symm)
  exact IsBundleMap.pushK_congr _ _ (funext hgf) (funext hFF) _ _ _ _ j x

end General

attribute [local instance high] KTheory.CompactOperatorBundle.pullbackFramesAction

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)

include h

/-- The alcove in the coordinates of the torus changed by `A`. -/
def alcoveCoord (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ))
    (y : WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) :
    WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ) :=
  WithTrivialAction.mk (A.symm (y.out : (Σ j, I j) → ℝ))

omit [CompactSpace G] in
/-- In these coordinates it is the point of the torus. -/
theorem torusCoord_alcoveCoord (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ))
    (y : WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) :
    (h.toIsCompactFrame.torusCoord A).1 (alcoveCoord h A y) =
      h.toIsCompactFrame.torusMap (y.out : (Σ j, I j) → ℝ) :=
  congrArg h.toIsCompactFrame.torusMap (A.apply_symm_apply _)

include hb

/-- The frames over the alcove as frames over the changed coordinates. -/
def alcoveFrame (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ)) (q : P') :
    (h.toIsCompactFrame.torusTwisting τ).PullbackFrames (h.toIsCompactFrame.torusCoord A) :=
  ⟨(alcoveCoord h A (τ'.proj q), h.torusFrame hb q),
    ((h.isBundleMap_torusFrame hb).proj_map q).trans (torusCoord_alcoveCoord h A _).symm |>.symm⟩

omit [CompactSpace G] in
/-- The alcove goes to the changed coordinates as a map of twistings. -/
theorem isBundleMap_alcoveFrame (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ)) :
    IsBundleMap τ' ((h.toIsCompactFrame.torusTwisting τ).pullback
      (h.toIsCompactFrame.torusCoord A)) (alcoveCoord h A) (alcoveFrame h hb A) := by
  have hb' := h.isBundleMap_torusFrame hb
  refine ⟨?_, fun _ => rfl, fun q u => Subtype.ext (Prod.ext ?_ (hb'.map_act q u)),
    fun k q => Subtype.ext (Prod.ext ?_ (hb'.map_smul k q))⟩
  · exact ((A.symm.continuous.comp (continuous_subtype_val.comp τ'.continuous_proj)).prodMk
      hb'.continuous_map).subtype_mk _
  · exact congrArg (alcoveCoord h A) (τ'.proj_act q u)
  · exact (congrArg (alcoveCoord h A) (τ'.proj_smul k q)).trans rfl

-- the parts of the group and of the torus are compared by unfolding
omit [CompactSpace G] in
set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 200000 in
/-- **A class of the open alcove, extended by zero to changed coordinates and carried to the
standard ones, goes to the torus as its extension by zero from the open alcove in the torus.** -/
theorem toTorus_pushK_alcove (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ))
    {Kp : (Σ j, I j) → SubMulAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.torusPart}
    (hp : IsLatticeQuotient
      (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))).1 Kp)
    {T : (Σ j, I j) → WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ) →
      WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)}
    {Ft : (Σ j, I j) → (h.toIsCompactFrame.torusTwisting τ).PullbackFrames
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))) →
      (h.toIsCompactFrame.torusTwisting τ).PullbackFrames
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))}
    (hT : ∀ c, IsBundleMap
      ((h.toIsCompactFrame.torusTwisting τ).pullback
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))))
      ((h.toIsCompactFrame.torusTwisting τ).pullback
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))))
      (T c) (Ft c))
    (hTc : ∀ c y i, (T c y).out i = y.out i + (Pi.single c (1 : ℝ) : (Σ j, I j) → ℝ) i)
    (hTπ : ∀ c q, (Ft c q).1.2 = q.1.2)
    (hσ : ((h.toIsCompactFrame.torusTwisting τ).pullback
      (h.toIsCompactFrame.torusCoord
        (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))).HalfBoxesVanish)
    (hinjT : ∀ (C : Finset (Σ j, I j)) (i : Σ j, I j) (j : ℕ), i ∉ C → ∀ y,
      y - unitShift hT hTc ∅ j i y ∈ shiftRelations (unitShift hT hTc ∅ j) C →
        y ∈ shiftRelations (unitShift hT hTc ∅ j) C)
    (hex : ∀ m : (Σ j, I j) → ℤ, ∃ f F, IsBundleMap
      ((h.toIsCompactFrame.torusTwisting τ).pullback
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))))
      ((h.toIsCompactFrame.torusTwisting τ).pullback
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))) f F ∧
      (∀ y i, (f y).out i = y.out i + (m i : ℝ)) ∧ ∀ q, (F q).1.2 = q.1.2)
    {d : ℕ} (hd : Fintype.card (Σ j, I j) ≤ d)
    (hlm : MapsTo (h.toIsCompactFrame.coordChange A).1
      (coordBox (G := h.toIsCompactFrame.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))
      (coordBox (G := h.toIsCompactFrame.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ))))
    (hlmo : IsOpenEmbedding (hlm.restrict (h.toIsCompactFrame.coordChange A).1
      (coordBox (G := h.toIsCompactFrame.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))
      (coordBox (G := h.toIsCompactFrame.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))))
    (hm : MapsTo (alcoveCoord h A) (h.toIsCompactFrame.alcovePart (h.cellSet ∅))
      (coordBox (G := h.toIsCompactFrame.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ))))
    (hmo : IsOpenEmbedding (hm.restrict (alcoveCoord h A)
      (h.toIsCompactFrame.alcovePart (h.cellSet ∅) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup
          h.toIsCompactFrame.alcoveSystem.alcove))
      (coordBox (G := h.toIsCompactFrame.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))))
    (x : τ'.PartK (h.toIsCompactFrame.alcovePart (h.cellSet ∅)) d) :
    toTorus ((h.toIsCompactFrame.torusTwisting τ).isBundleMap_pullback
        (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))) hp hσ d
      (((h.toIsCompactFrame.torusTwisting τ).isBundleMap_frameMap
          (h.toIsCompactFrame.torusCoord A)
          (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))
          (h.toIsCompactFrame.coordChange A) fun _ => rfl).pushK hlm hlmo d
        ((isBundleMap_alcoveFrame h hb A).pushK hm hmo d x)) =
      (h.toIsCompactFrame.torusTwisting τ).pushTop
        (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
        (h.alcoveClass hb d x) := by
  classical
  exact toTorus_pushK_pushK
    ((h.toIsCompactFrame.torusTwisting τ).isBundleMap_pullback _) hp hT hTc
    (fun c => funext (hTπ c)) hσ hinjT
    (fun m => (hex m).elim fun f hf => hf.elim fun F hF' =>
      ⟨f, F, hF'.1, hF'.2.1, funext hF'.2.2⟩) hd
    ((h.toIsCompactFrame.torusTwisting τ).isBundleMap_frameMap (h.toIsCompactFrame.torusCoord A)
      (h.toIsCompactFrame.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))
      (h.toIsCompactFrame.coordChange A) fun _ => rfl)
    (isBundleMap_alcoveFrame h hb A) (h.isBundleMap_torusFrame hb)
    (fun y => torusCoord_alcoveCoord h A y) (fun _ => rfl) h.convex_cellSet_empty
    h.isOpen_cellSet_empty
    (h.toIsCompactFrame.alcoveSystem.isCompact_alcove.isBounded.subset fun _ hx => hx.1)
    h.nonempty_cellSet_empty (S := invariantPart WithTrivialAction.out (fun _ _ => rfl)
      (h.cellSet ∅)) (fun _ => Iff.rfl)
    (fun y hy => show A (A.symm (y.out : (Σ j, I j) → ℝ)) ∈ h.cellSet ∅ from
      (A.apply_symm_apply _).symm ▸ hy)
    (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty)
    (fun y hy => ⟨y.out, hy, rfl⟩)
    (h.isOpenEmbedding_restrict_torusMap (fun _ => Iff.rfl) (fun y hy => ⟨y.out, hy, rfl⟩))
    hlm hlmo hm hmo h.mapsTo_alcoveTorus h.isOpenEmbedding_alcoveTorus.1 x

end LowDimensionalTopology.FHT

end
