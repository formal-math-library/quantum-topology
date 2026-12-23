import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.DiscSystem
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.MiddleSide
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDisc
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SideDiscs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.SphereSideExtension

/-!
# Slabs in a side of the three-sphere

If the curves of a maximal cut system of a surface in the three-sphere are null-homotopic in a
closed side of it, slabs over them cut that side into one ball: a diffeomorphism of the surfaces
extends over the side to that of a standard setting, whose slabs are carried back.

## Main results

* `IsSideCollar.exists_slabs_sphere`.
-/

noncomputable section

open Set Function Metric
open scoped Manifold ContDiff

namespace Canon.IsSideCollar

variable {S : ClosedOrientedManifold 2} {C : S.carrier × ℝ → SphereThree} {V : Set SphereThree}
  {g : ℕ}

/-- The level zero of a collar stays connected off the curves of a cut system. -/
theorem isPreconnected_level_sdiff (h : IsSideCollar C V) (x : CutVertex g S.carrier) :
    IsPreconnected ((range fun p => C (p, 0)) \ ⋃ i, (fun p => C (p, 0)) '' (x.curve i).range) := by
  rw [← image_iUnion, ← image_univ, ← image_sdiff (fun p q e => congrArg Prod.fst (h.injective e)),
    ← compl_eq_univ_sdiff]
  exact x.isCutSystem.2.isPreconnected.image _ (h.isLocalDiffeomorph.contMDiff.continuous.comp
    (continuous_id.prodMk continuous_const)).continuousOn

/-- Slabs over a maximal cut system of curves null-homotopic in a closed side of the three-sphere,
which cut the side into one ball. -/
theorem exists_slabs_sphere [ConnectedSpace S.carrier] (h : IsSideCollar C V)
    (x : CutVertex g S.carrier)
    (hd : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure V) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) = C (x.curve i t, 0)) :
    ∃ e : Fin g → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 × Icc (-1 : ℝ) 1 → SphereThree,
      SlabsInBody e (closure V) (range fun p => C (p, 0)) ∧
      (∀ i, e i '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
        (fun p => C (p, 0)) '' (x.curve i).range) ∧
      IsPreconnected (slabComplement e (closure V)) ∧
      ∀ z ∈ slabComplement e (closure V),
        Nonempty (connectedComponentIn (slabComplement e (closure V)) z ≃ₜ
          closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  obtain ⟨T⟩ := exists_standardSetting g
  have := T.middle.connectedSpace
  obtain ⟨α, -, hαx⟩ := CutVertex.exists_diffeomorph_image_eq x T.lowVertex
  have hd' : ∀ i, ∃ D : ℂ → SphereThree, ContinuousOn D (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, D z ∈ closure T.middle.lowSide) ∧
      ∀ t : ℝ, D (Complex.exp (2 * Real.pi * Complex.I * t)) =
        T.middle.collar (α (x.curve i t), 0) := fun i => by
    obtain ⟨d, hd1, hd2, hd3, hd4, hd5⟩ := T.lowBands.boundsSmoothDiscIn_unstable (T.lowIndex i)
    refine T.middle.isSideCollar.exists_coreDisc T.middle.surface.orientation
      ((x.curve i).mapDiffeomorph α) ⟨d, hd1, hd2, hd3, ?_, hd5.trans inter_subset_left⟩
    rw [hd4, SimpleClosedCurve.range_mapDiffeomorph, hαx]
    rfl
  obtain ⟨Ψ, δ, hδ, hsrc, himg, heq⟩ :=
    h.exists_extension_sphere (S' := T.middle.surface) T.middle.isSideCollar α x hd hd'
  obtain ⟨s, hs, hrim, hball⟩ := T.middle.exists_slabs_sideBelow_zero T.lowIndex
  have hside : T.middle.sideBelow 0 = closure T.middle.lowSide := by
    rw [T.middle.sideBelow_eq, neg_zero, show T.flow.flow 0 = id from
      funext fun y => by rw [T.flow.isFlow.map_zero]; rfl, preimage_id]
  rw [hside] at hs hball
  have hsub : closure T.middle.lowSide ⊆ Ψ.target := himg ▸ image_subset_iff.2 fun y hy =>
    Ψ.map_source (hsrc hy)
  have hf : ContinuousOn Ψ.symm (closure T.middle.lowSide) :=
    Ψ.symm.contMDiffOn.continuousOn.mono hsub
  have hinj : InjOn Ψ.symm (closure T.middle.lowSide) := Ψ.symm.toPartialEquiv.injOn.mono hsub
  have hlev : ∀ p, Ψ.symm (T.middle.collar (α p, 0)) = C (p, 0) := fun p => by
    obtain ⟨h1, h2⟩ := heq p 0 (by simpa using hδ)
    rw [← h2]
    exact Ψ.left_inv h1
  have hU : Ψ.symm '' closure T.middle.lowSide = closure V := by
    rw [← himg, image_image]
    exact (image_congr fun y hy => Ψ.left_inv (hsrc hy)).trans (image_id' _)
  have hF : Ψ.symm '' (T.middle.collar '' (univ ×ˢ {0})) = range fun p => C (p, 0) := by
    ext y
    constructor
    · rintro ⟨_, ⟨⟨q, t⟩, ⟨-, rfl : t = 0⟩, rfl⟩, rfl⟩
      exact ⟨α.symm q, by simpa using (hlev (α.symm q)).symm⟩
    · rintro ⟨p, rfl⟩
      exact ⟨_, ⟨(α p, 0), ⟨mem_univ _, rfl⟩, rfl⟩, hlev p⟩
  have hs' := hU ▸ hF ▸ hs.transport hf hinj
  have hball' : ∀ z ∈ slabComplement (fun i => Ψ.symm ∘ s i) (closure V),
      Nonempty (connectedComponentIn (slabComplement (fun i => Ψ.symm ∘ s i) (closure V)) z ≃ₜ
        closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) := fun z hz =>
    hU ▸ hs.nonempty_homeomorph_component_transport hf hinj hball (z := z) (hU.symm ▸ hz)
  have hrim' : ∀ i, (Ψ.symm ∘ s i) '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧
      (w.2 : ℝ) = 0} = (fun p => C (p, 0)) '' (x.curve i).range := fun i => by
    have hcore : T.middle.comingFrom (T.lowIndex i).1 = α '' (x.curve i).range :=
      (T.lowBands.range_core _).symm.trans (hαx i).symm
    have he : (Ψ.symm ∘ s i) '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
        Ψ.symm '' ((fun q => T.middle.collar (q, 0)) '' (α '' (x.curve i).range)) :=
      (image_comp _ _ _).trans (congrArg (Ψ.symm '' ·) ((hrim i).trans (congrArg _ hcore)))
    refine he.trans ?_
    ext y
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      exact ⟨p, hp, (hlev p).symm⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, hlev p⟩
  refine ⟨_, hs', hrim', ?_, hball'⟩
  obtain ⟨p⟩ : Nonempty S.carrier := inferInstance
  obtain ⟨x₀, hx₀, -⟩ := hs'.nonempty_homeomorph_slabComplement
    ⟨C (p, 0), hs'.subset (mem_range_self p)⟩ hball'
    (c := fun i => (fun p => C (p, 0)) '' (x.curve i).range) (h.isPreconnected_level_sdiff x) hrim'
  exact hx₀ ▸ isPreconnected_connectedComponentIn

end Canon.IsSideCollar
