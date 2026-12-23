import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.LevelTime
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Slices
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.SumDefs

/-!
# Levels presented piece by piece

A level is presented when it is the disjoint union of finitely many connected slices of the
gradient-like field, each with a presentation of its restricted spin structure by a sublink of
known residue. Sliding slices along the flow to another level, every orbit through them meeting it
once, gives a presentation of that level with the same residues.

## Main definitions

* `Canon.PresentedSlice`, `Canon.IsPresentedLevel`.

## Main results

* `Canon.IsPresentedLevel.of_orbits`: slices meeting every orbit of a level once present it;
* `Canon.IsPresentedLevel.of_regular`: across an interval of regular values.
-/

noncomputable section

open Module Set Function Bundle
open scoped Manifold ContDiff Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X]
  [IsManifold (𝓡 4) ∞ X] {oX : ManifoldOrientation (𝓡 4) X}
  {v : X → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → X → X} {f : X → ℝ}
  {hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X)}
  {τ : ManifoldSpinStructure oX 4} {fl : Prop} {c c' : ℝ} {m : ZMod 16}

/-- A connected slice with a presentation of its restricted spin structure by a sublink of known
residue, flat if `fl` holds. -/
structure PresentedSlice
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    (τ : ManifoldSpinStructure oX 4) (fl : Prop) where
  /-- The manifold. -/
  space : ClosedOrientedManifold 3
  /-- Its map to the four-manifold. -/
  map : space.carrier → X
  /-- The map is a slice. -/
  isFlowSlice : IsFlowSlice oX v space.orientation map
  /-- The manifold is connected. -/
  connected : ConnectedSpace space.carrier
  /-- The presenting link. -/
  link : SpatialFramedLink
  /-- The sublink of the restricted spin structure. -/
  sublink : Finset (Fin link.numComponents)
  /-- The residue. -/
  residue : ZMod 16
  /-- The link presents the restricted spin structure. -/
  presents : link.PresentsSpin sublink (isFlowSlice.restrictSpin hv τ)
  /-- The residue is that of the link and the sublink. -/
  hasResidue : link.HasRokhlinResidue sublink residue
  /-- The link is flat where asked. -/
  flat : fl → link.IsFlat

/-- The level `c` of `f` is the disjoint union of finitely many presented slices with residues
adding up to `m`. -/
def IsPresentedLevel
    (hv : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 4) X))
    (τ : ManifoldSpinStructure oX 4) (f : X → ℝ) (c : ℝ) (m : ZMod 16) (fl : Prop) : Prop :=
  ∃ (n : ℕ) (P : Fin n → PresentedSlice hv τ fl),
    Injective (fun p : Σ i, (P i).space.carrier => (P p.1).map p.2) ∧
      (⋃ i, range (P i).map) = f ⁻¹' {c} ∧ ∑ i, (P i).residue = m

namespace IsFlowSlice

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : ManifoldOrientation (𝓡 3) Y} {κ : Y → X}

/-- Sliding along the flow keeps the restricted spin structure. -/
theorem restrictSpin_retime (h : IsFlowSlice oX v o κ) (hφ : IsFlowOf φ v) {T : Y → ℝ}
    (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T) (τ : ManifoldSpinStructure oX 4) :
    (h.retime hv hφ hT).restrictSpin hv τ = h.restrictSpin hv τ := by
  refine ManifoldSpinStructure.ext (addMonoidHom_ext_closedCurveClass fun γ => ?_)
  refine h.monodromy_eq_of_retime hv (h.retime hv hφ hT) hφ isOpen_univ hT.contMDiffOn
    contMDiffOn_id (j := id) (fun y _ => rfl) τ γ γ (fun _ => mem_univ _) fun z i => ?_
  rw [tangentMap_id]
  rfl

end IsFlowSlice

namespace PresentedSlice

/-- A presented slice slid along the flow by a smooth time. -/
def retime (P : PresentedSlice hv τ fl) (hφ : IsFlowOf φ v) {T : P.space.carrier → ℝ}
    (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T) : PresentedSlice hv τ fl where
  space := P.space
  map y := φ (T y) (P.map y)
  isFlowSlice := P.isFlowSlice.retime hv hφ hT
  connected := P.connected
  link := P.link
  sublink := P.sublink
  residue := P.residue
  presents := (P.isFlowSlice.restrictSpin_retime hφ hT τ).symm ▸ P.presents
  hasResidue := P.hasResidue
  flat := P.flat

end PresentedSlice

namespace IsPresentedLevel

variable [T2Space X]

/-- Presented slices reaching a regular level whose every orbit meets them exactly once give a
presentation of that level. -/
theorem of_orbits (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
    {ι : Type} [Fintype ι] (P : ι → PresentedSlice hv τ fl)
    (hreach : ∀ i y, (P i).map y ∈ levelReach f φ c)
    (honce : ∀ (p q : Σ i, (P i).space.carrier) (t : ℝ),
      φ t ((P p.1).map p.2) = (P q.1).map q.2 → p = q)
    (hall : ∀ x, f x = c → ∃ i y t, φ t ((P i).map y) = x)
    (hm : ∑ i, (P i).residue = m) : IsPresentedLevel hv τ f c m fl := by
  have hT : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => levelTime f φ c ((P i).map y) := fun i =>
    (h.contMDiffOn_levelTime hφ hf hc).comp_contMDiff (P i).isFlowSlice.contMDiff (hreach i)
  let e := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k => (P (e.symm k)).retime hφ (hT (e.symm k)), ?_, ?_, ?_⟩
  · rintro ⟨k, y⟩ ⟨l, z⟩ hyz
    set a := levelTime f φ c ((P (e.symm k)).map y)
    set b := levelTime f φ c ((P (e.symm l)).map z)
    have hyz' : φ a ((P (e.symm k)).map y) = φ b ((P (e.symm l)).map z) := hyz
    have e' := honce ⟨e.symm k, y⟩ ⟨e.symm l, z⟩ (-b + a) (by
      rw [hφ.map_add, hyz', ← hφ.map_add, neg_add_cancel, hφ.map_zero])
    obtain rfl : k = l := e.symm.injective (congrArg Sigma.fst e')
    exact congrArg _ (eq_of_heq (Sigma.mk.inj e').2)
  · ext x
    simp only [mem_iUnion, mem_preimage, mem_singleton_iff]
    constructor
    · rintro ⟨k, y, rfl⟩
      exact apply_levelTime (hreach _ y)
    · intro hx
      obtain ⟨i, y, t, rfl⟩ := hall x hx
      obtain ⟨k, rfl⟩ := e.symm.surjective i
      exact ⟨k, y, congrArg (φ · _) (h.levelTime_eq hφ hf hc hx)⟩
  · exact (e.symm.sum_comp fun i => (P i).residue).trans hm

/-- Presentations pass between regular levels every orbit of each of which meets the other. -/
theorem of_reach (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hc : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c)
    (hc' : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ≠ c')
    (hP : IsPresentedLevel hv τ f c m fl) (hto : ∀ x, f x = c → x ∈ levelReach f φ c')
    (hfrom : ∀ x, f x = c' → x ∈ levelReach f φ c) : IsPresentedLevel hv τ f c' m fl := by
  obtain ⟨n, P, hinj, hrange, hm⟩ := hP
  have hmem : ∀ i y, f ((P i).map y) = c := fun i y =>
    hrange.subset (mem_iUnion_of_mem i (mem_range_self y))
  refine of_orbits h hφ hf hc' P (fun i y => hto _ (hmem i y)) (fun p q t hpq => hinj ?_)
    (fun x hx => ?_) hm
  · have h0 : f (φ t ((P p.1).map p.2)) = c := hpq ▸ hmem q.1 q.2
    have ht := h.levelTime_eq hφ hf hc h0
    rw [h.levelTime_eq hφ hf hc (t := 0) (by rw [hφ.map_zero]; exact hmem p.1 p.2)] at ht
    simpa [← ht, hφ.map_zero] using hpq
  · obtain ⟨t, ht⟩ := hfrom x hx
    obtain ⟨i, y, hy⟩ := mem_iUnion.1 (hrange.superset ht)
    exact ⟨i, y, -t, by rw [hy, ← hφ.map_add, neg_add_cancel, hφ.map_zero]⟩

/-- Presentations pass along an interval of regular values with a compact band. -/
theorem of_regular (h : IsGradientLike f v) (hφ : IsFlowOf φ v)
    (hf : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ f) (hP : IsPresentedLevel hv τ f c m fl)
    (hinj : InjOn f {p | IsCriticalPoint (𝓡 4) f p})
    (hreg : ∀ p, IsCriticalPoint (𝓡 4) f p → f p ∉ uIcc c c')
    (hK : IsCompact (f ⁻¹' uIcc c c')) : IsPresentedLevel hv τ f c' m fl := by
  have key : ∀ a b : ℝ, uIcc a b = uIcc c c' → ∀ x, f x = a → x ∈ levelReach f φ b := by
    intro a b hab x hx
    rcases le_total a b with hle | hle
    · rcases h.mem_levelReach_or_tendsto_atTop hφ hf hinj (hx.trans_le hle)
        (by rw [hx, ← uIcc_of_le hle, hab]; exact hK) with h' | ⟨p, hp, hpI, -⟩
      · exact h'
      · exact absurd (hab ▸ uIcc_of_le hle ▸ hx ▸ hpI) (hreg p hp)
    · rcases h.mem_levelReach_or_tendsto_atBot hφ hf hinj (hle.trans_eq hx.symm)
        (by rw [hx, ← uIcc_of_ge hle, hab]; exact hK) with h' | ⟨p, hp, hpI, -⟩
      · exact h'
      · exact absurd (hab ▸ uIcc_of_ge hle ▸ hx ▸ hpI) (hreg p hp)
  exact of_reach h hφ hf (fun p hp e => hreg p hp (e ▸ left_mem_uIcc))
    (fun p hp e => hreg p hp (e ▸ right_mem_uIcc)) hP (key c c' rfl) (key c' c (uIcc_comm _ _))

end IsPresentedLevel

end Canon

end
