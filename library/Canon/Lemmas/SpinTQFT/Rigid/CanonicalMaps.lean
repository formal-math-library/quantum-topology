/-
Spin structures of disjoint unions and the canonical diffeomorphisms between them.
-/
import Canon.Bordism.SpinBordism
import Canon.Bordism.SumDiffeomorph
import Canon.Lemmas.SpinTQFT.Rigid.CylinderEnds
import Canon.Lemmas.SpinTQFT.Rigid.Relative
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Canonical diffeomorphisms of disjoint unions of spin surfaces

The disjoint union of two spin structures is unique, so the associativity, unit and symmetry
diffeomorphisms carry sums to sums; a diffeomorphism that carries one structure to the other has
a mapping cylinder.

## Main results

* `BordismB.SpinSurface.IsSum.unique`
* `BordismB.ExtendedSpinBordism.exists_isMappingCylinder_of_isPullback`
* `BordismB.SpinSurface.IsSum.isPullback_sumAssoc`, `isPullback_emptySum`, `isPullback_sumEmpty`,
  `isPullback_sumComm`
-/

open scoped Manifold ContDiff
open Manifold Manifold.OrientedFrameBundle

noncomputable section

universe u

namespace Manifold.RigidSpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E H'} {I'' : ModelWithCorners ℝ E H''}
  {M M' M'' : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  [TopologicalSpace M''] [ChartedSpace H'' M''] [IsManifold I'' 1 M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}
  {o'' : Manifold.Orientation I'' M''} {f : M → M'} {g : M' → M''}

/-- An exact pull-back is the pulled back structure. -/
theorem IsPullback.comap_eq (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} (h : q.IsPullback f q' Set.univ) :
    comap hf hc q' = q := by
  obtain ⟨k, hk, e⟩ := (isPullback_iff hf hc).1 h
  refine transport_injective ?_
  rw [e, show k = fun _ => 1 from funext fun p => hk p trivial, transport_comap]
  exact (PathTransport.gauge_one _).symm

/-- On a manifold without points there is one structure. -/
theorem eq_of_isEmpty [IsEmpty M] (q q' : RigidSpinStructure o) : q = q' := by
  cases q
  cases q'
  congr
  funext a b γ
  exact isEmptyElim a.1.1

/-- A structure is pulled back to itself by the identity. -/
theorem isPullback_refl (q : RigidSpinStructure o) : q.IsPullback id q Set.univ :=
  ⟨fun _ => 1, fun _ _ => rfl, fun a b γ =>
    ⟨a, b, γ, fun _ => ⟨rfl, fun _ => by rw [tangentMap_id]; rfl⟩, by simp⟩⟩

end Manifold.RigidSpinStructure

namespace Manifold.RigidSpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M M' M'' : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  [TopologicalSpace M''] [ChartedSpace H M''] [IsManifold I 1 M'']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I M'}
  {o'' : Manifold.Orientation I M''} {f : M → M'} {g : M' → M''}
  {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {q'' : RigidSpinStructure o''}

/-- Exact pull-backs compose. -/
theorem IsPullback.comp_univ (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 g) (h : q.IsPullback f q' Set.univ)
    (h' : q'.IsPullback g q'' Set.univ) : q.IsPullback (g ∘ f) q'' Set.univ :=
  h.comp hf hg (hg.comp hf (hd.mdifferentiable one_ne_zero) (hc.mdifferentiable one_ne_zero))
    hc hd h' fun _ _ => trivial

/-- Exact pull-backs cancel on the left. -/
theorem IsPullback.of_comp (hf : o.Preserves o' f) (hg : o'.Preserves o'' g)
    (hc : ContMDiff I I 1 f) (hd : ContMDiff I I 1 g) (h : q.IsPullback (g ∘ f) q'' Set.univ)
    (h' : q'.IsPullback g q'' Set.univ) : q.IsPullback f q' Set.univ := by
  have hgf := hg.comp hf (hd.mdifferentiable one_ne_zero) (hc.mdifferentiable one_ne_zero)
  have h₀ := (isPullback_comap hf hc q').comp_univ hf hg hc hd h'
  rw [← h.comap_eq hgf (hd.comp hc), h₀.comap_eq hgf (hd.comp hc)]
  exact isPullback_comap hf hc q'

end Manifold.RigidSpinStructure

namespace BordismB

open ClosedOrientedManifold

namespace SpinSurface.IsSum

variable {S S' S'' : ExtendedSpinSurface}

/-- The two restrictions of a sum. -/
theorem comap_inl_inr {σ} (h : SpinSurface.IsSum S S' σ) :
    RigidSpinStructure.comap
        (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
          S'.toExtendedSurface.surface.orientation) ContMDiff.inl σ = S.spin ∧
      RigidSpinStructure.comap
        (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
          S'.toExtendedSurface.surface.orientation) ContMDiff.inr σ = S'.spin :=
  ⟨h.1.comap_eq _ _, h.2.comap_eq _ _⟩

/-- There is a sum of two spin structures. -/
theorem exists_isSum (S S' : ExtendedSpinSurface) : ∃ σ, SpinSurface.IsSum S S' σ := by
  obtain ⟨σ, ⟨h₁, h₂⟩, -⟩ := existsUnique_comap_of_disjoint
    (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
      S'.toExtendedSurface.surface.orientation)
    (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
      S'.toExtendedSurface.surface.orientation)
    ContMDiff.inl ContMDiff.inr Topology.IsClosedEmbedding.inl Topology.IsClosedEmbedding.inr
    Set.range_inl_union_range_inr Set.range_inl_inter_range_inr S.spin S'.spin
  exact ⟨σ, h₁ ▸ RigidSpinStructure.isPullback_comap _ _ _,
    h₂ ▸ RigidSpinStructure.isPullback_comap _ _ _⟩

/-- A structure with the two restrictions of a sum is that sum. -/
theorem eq_of_comap {σ} (h : SpinSurface.IsSum S S' σ)
    {τ : RigidSpinStructure (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation}
    (h₁ : RigidSpinStructure.comap
      (Manifold.Orientation.preserves_inl S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inl τ = S.spin)
    (h₂ : RigidSpinStructure.comap
      (Manifold.Orientation.preserves_inr S.toExtendedSurface.surface.orientation
        S'.toExtendedSurface.surface.orientation) ContMDiff.inr τ = S'.spin) : σ = τ :=
  (existsUnique_comap_of_disjoint _ _ ContMDiff.inl ContMDiff.inr
    Topology.IsClosedEmbedding.inl Topology.IsClosedEmbedding.inr Set.range_inl_union_range_inr
    Set.range_inl_inter_range_inr S.spin S'.spin).unique h.comap_inl_inr ⟨h₁, h₂⟩

/-- There is one sum. -/
theorem unique {σ τ} (h : SpinSurface.IsSum S S' σ) (h' : SpinSurface.IsSum S S' τ) : σ = τ :=
  h.eq_of_comap h'.comap_inl_inr.1 h'.comap_inl_inr.2

/-- A structure that pulls back to the two is their sum. -/
theorem eq_of_isPullback {σ} (h : SpinSurface.IsSum S S' σ)
    {τ : RigidSpinStructure (S.toExtendedSurface.sum S'.toExtendedSurface).surface.orientation}
    (h₁ : S.spin.IsPullback
      (M' := (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier) Sum.inl τ Set.univ)
    (h₂ : S'.spin.IsPullback
      (M' := (S.toExtendedSurface.sum S'.toExtendedSurface).surface.carrier) Sum.inr τ Set.univ) :
    σ = τ :=
  h.unique ⟨h₁, h₂⟩

/-- The associativity diffeomorphism carries the sum on the left to that on the right. -/
theorem isPullback_sumAssoc {σ σ' ρ ρ'} (h : SpinSurface.IsSum S S' σ) (h' : SpinSurface.IsSum S' S'' σ')
    (k : SpinSurface.IsSum ⟨S.toExtendedSurface.sum S'.toExtendedSurface, σ⟩ S'' ρ)
    (k' : SpinSurface.IsSum S ⟨S'.toExtendedSurface.sum S''.toExtendedSurface, σ'⟩ ρ') :
    RigidSpinStructure.IsPullback ρ
      (M' := (S.toExtendedSurface.sum
        (S'.toExtendedSurface.sum S''.toExtendedSurface)).surface.carrier)
      (sumAssoc S.toExtendedSurface.surface S'.toExtendedSurface.surface
        S''.toExtendedSurface.surface) ρ' Set.univ := by
  set f := sumAssoc S.toExtendedSurface.surface S'.toExtendedSurface.surface
    S''.toExtendedSurface.surface
  have hf := preserves_sumAssoc S.toExtendedSurface.surface S'.toExtendedSurface.surface
    S''.toExtendedSurface.surface
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  set a := S.toExtendedSurface.surface.orientation
  set b := S'.toExtendedSurface.surface.orientation
  set c := S''.toExtendedSurface.surface.orientation
  have l := Manifold.Orientation.preserves_inl (a.sum b) c
  have r := Manifold.Orientation.preserves_inr (a.sum b) c
  have hl := hf.comp l (hc.mdifferentiable one_ne_zero)
    (ContMDiff.inl.mdifferentiable one_ne_zero)
  have hτ := RigidSpinStructure.isPullback_comap hf hc ρ'
  have i₁ := h'.1.comp_univ (Manifold.Orientation.preserves_inl b c)
    (Manifold.Orientation.preserves_inr a (b.sum c)) ContMDiff.inl ContMDiff.inr k'.2
  have i₂ := h'.2.comp_univ (Manifold.Orientation.preserves_inr b c)
    (Manifold.Orientation.preserves_inr a (b.sum c)) ContMDiff.inr ContMDiff.inr k'.2
  have eσ := h.eq_of_isPullback
    (RigidSpinStructure.IsPullback.of_comp (Manifold.Orientation.preserves_inl a b) hl
      ContMDiff.inl (hc.comp ContMDiff.inl) k'.1
      (RigidSpinStructure.isPullback_comap hl (hc.comp ContMDiff.inl) ρ'))
    (RigidSpinStructure.IsPullback.of_comp (Manifold.Orientation.preserves_inr a b) hl
      ContMDiff.inr (hc.comp ContMDiff.inl) i₁
      (RigidSpinStructure.isPullback_comap hl (hc.comp ContMDiff.inl) ρ'))
  refine (k.eq_of_isPullback ?_
    (RigidSpinStructure.IsPullback.of_comp r hf ContMDiff.inr hc i₂ hτ)).symm ▸ hτ
  refine RigidSpinStructure.IsPullback.of_comp l hf ContMDiff.inl hc ?_ hτ
  exact eσ ▸ RigidSpinStructure.isPullback_comap hl (hc.comp ContMDiff.inl) ρ'

/-- The left unit diffeomorphism forgets the empty part. -/
theorem isPullback_emptySum {σ} (h : SpinSurface.IsSum ExtendedSpinSurface.empty S σ) :
    RigidSpinStructure.IsPullback σ (emptySum S.toExtendedSurface.surface) S.spin Set.univ := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  have hf := preserves_emptySum S.toExtendedSurface.surface
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 (emptySum S.toExtendedSurface.surface) :=
    (emptySum S.toExtendedSurface.surface).contMDiff.of_le (by simp)
  have hτ := RigidSpinStructure.isPullback_comap hf hc S.spin
  refine (h.eq_of_isPullback ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩
    (RigidSpinStructure.IsPullback.of_comp (Manifold.Orientation.preserves_inr _ _) hf
      ContMDiff.inr hc (RigidSpinStructure.isPullback_refl S.spin) hτ)).symm ▸ hτ

/-- The right unit diffeomorphism forgets the empty part. -/
theorem isPullback_sumEmpty {σ} (h : SpinSurface.IsSum S ExtendedSpinSurface.empty σ) :
    RigidSpinStructure.IsPullback σ (sumEmpty S.toExtendedSurface.surface) S.spin Set.univ := by
  have : IsEmpty ExtendedSpinSurface.empty.toExtendedSurface.surface.carrier :=
    ExtendedSurface.isEmpty_surface_empty
  have hf := preserves_sumEmpty S.toExtendedSurface.surface
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 (sumEmpty S.toExtendedSurface.surface) :=
    (sumEmpty S.toExtendedSurface.surface).contMDiff.of_le (by simp)
  have hτ := RigidSpinStructure.isPullback_comap hf hc S.spin
  refine (h.eq_of_isPullback
    (RigidSpinStructure.IsPullback.of_comp (Manifold.Orientation.preserves_inl _ _) hf
      ContMDiff.inl hc (RigidSpinStructure.isPullback_refl S.spin) hτ)
    ⟨fun _ => 1, fun _ _ => rfl, fun p _ _ => isEmptyElim p.1.1⟩).symm ▸ hτ

/-- The symmetry carries a sum to the sum in the other order. -/
theorem isPullback_sumComm {σ σ'} (h : SpinSurface.IsSum S S' σ) (h' : SpinSurface.IsSum S' S σ') :
    RigidSpinStructure.IsPullback σ
      (M' := (S'.toExtendedSurface.sum S.toExtendedSurface).surface.carrier)
      (sumComm S.toExtendedSurface.surface S'.toExtendedSurface.surface) σ' Set.univ := by
  have hf := preserves_sumComm S.toExtendedSurface.surface S'.toExtendedSurface.surface
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1
      (sumComm S.toExtendedSurface.surface S'.toExtendedSurface.surface) :=
    (sumComm S.toExtendedSurface.surface S'.toExtendedSurface.surface).contMDiff.of_le (by simp)
  have hτ := RigidSpinStructure.isPullback_comap hf hc σ'
  exact (h.eq_of_isPullback
    (RigidSpinStructure.IsPullback.of_comp (Manifold.Orientation.preserves_inl _ _) hf
      ContMDiff.inl hc h'.2 hτ)
    (RigidSpinStructure.IsPullback.of_comp (Manifold.Orientation.preserves_inr _ _) hf
      ContMDiff.inr hc h'.1 hτ)).symm ▸ hτ

end SpinSurface.IsSum

namespace ExtendedSpinBordism

/-- A diffeomorphism that carries the one structure to the other has a mapping cylinder. -/
theorem exists_isMappingCylinder_of_isPullback {S T : ExtendedSpinSurface}
    (f : S.toExtendedSurface.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.toExtendedSurface.surface.carrier)
    (hf : S.toExtendedSurface.surface.orientation.Preserves T.toExtendedSurface.surface.orientation
      f)
    (hS : S.spin.IsPullback f T.spin Set.univ) : ∃ W : ExtendedSpinBordism S T, W.IsMappingCylinder f hf := by
  have hc : ContMDiff (𝓡 2) (𝓡 2) 1 f := f.contMDiff.of_le (by simp)
  obtain ⟨q, hq⟩ := exists_isProductSpin T.spin
  have key : ∀ p, (ExtendedBordismB.mappingCylinder f hf).toBordismB.IsEndFrame
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.inCollar 1 p
      (cylinderFrame _ (⟨0, by simp⟩, push hf hc p)) := by
    intro p
    obtain ⟨h₁, h₂, h₃⟩ := isEndFrame_cylinderFrame_zero (push hf hc p)
    refine ⟨h₁, h₂, fun i => (h₃ i).trans ?_⟩
    show tangentMap (𝓡 2) (𝓡∂ (2 + 1)) _ (tangentMap (𝓡 2) (𝓡 2) f (p.1.2 _)) =
      tangentMap (𝓡 2) (𝓡∂ (2 + 1))
        ((fun x => (cylinder T.toExtendedSurface.surface).inCollar (halfLineMk 0, x)) ∘ f) _
    exact (tangentMap_comp_at _
      (((cylinder T.toExtendedSurface.surface).isLocalDiffeomorph_inCollar.contMDiff.mdifferentiable
        (by simp) _).comp _ (mdifferentiableAt_const.prodMk mdifferentiableAt_id))
      (hc.mdifferentiable (by simp) _)).symm
  suffices h₀ : (ExtendedBordismB.mappingCylinder f hf).toBordismB.IsSpinRestriction
      (ExtendedBordismB.mappingCylinder f hf).toBordismB.inCollar 1 q S.spin from
    ⟨⟨ExtendedBordismB.mappingCylinder f hf, q, h₀, hq.isSpinRestriction_outCollar⟩,
      q, h₀, hq.isSpinRestriction_outCollar, hq, rfl⟩
  intro p₁ p₂ γ
  refine ⟨_, _, ((Path.refl _).prod (γ.map (push hf hc).continuous)).map
    (cylinderFrame _).continuous, fun t => key _, ?_⟩
  rw [← hS.comap_eq hf hc]
  exact hq.toFun_cylinderFrame _ _

end ExtendedSpinBordism

end BordismB

end
