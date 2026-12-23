/-
Isomorphisms of spin structures in rigid form relative to sets of frames.
-/
import Canon.Lemmas.SpinTQFT.Rigid.Gluing
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# Isomorphisms relative to sets of frames

Pull-back along the identity relative to a set of frames is an equivalence relation, pull-backs
along diffeomorphisms invert, and structures on two disjoint closed pieces that cover a manifold
come from exactly one structure.

## Main results

* `Manifold.RigidSpinStructure.isPullback_id_iff`
* `Manifold.RigidSpinStructure.IsPullback.symm`
* `Manifold.RigidSpinStructure.IsPullback.gauge_right`
* `Manifold.existsUnique_comap_of_disjoint`
-/

open Set Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

universe u v

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type u} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {M' : Type v} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']
  {o : Orientation I M} {o' : Orientation I' M'}

namespace OrientedFrameBundle

/-- The identity carries every frame to itself. -/
theorem push_id (hf : o.Preserves o id) (hc : ContMDiff I I 1 (id : M → M))
    (p : OrientedFrameBundle o) : push hf hc p = p :=
  (isImageFrame_push hf hc p).eq ⟨rfl, fun i => by rw [tangentMap_id]; rfl⟩

end OrientedFrameBundle

namespace RigidSpinStructure

open OrientedFrameBundle

/-- Pull-backs along the identity are the changes of marks that fix the set. -/
theorem isPullback_id_iff {q q' : RigidSpinStructure o} {A : Set (OrientedFrameBundle o)} :
    q.IsPullback id q' A ↔
      ∃ k : OrientedFrameBundle o → ℤˣ, (∀ p ∈ A, k p = 1) ∧ q = q'.gauge k := by
  rw [isPullback_iff (Orientation.Preserves.id o) contMDiff_id]
  have h : push (Orientation.Preserves.id o) contMDiff_id =
      ContinuousMap.id (OrientedFrameBundle o) :=
    ContinuousMap.ext fun p => push_id _ _ p
  rw [h]
  exact exists_congr fun k => and_congr_right fun _ =>
    ⟨fun e => transport_injective e, fun e => congrArg transport e⟩

/-- A structure is its own pull-back along the identity, relative to any frames. -/
theorem isPullback_id (q : RigidSpinStructure o) (A : Set (OrientedFrameBundle o)) :
    q.IsPullback id q A :=
  isPullback_id_iff.2
    ⟨fun _ => 1, fun _ _ => rfl, transport_injective (PathTransport.gauge_one _).symm⟩

/-- A pull-back relative to a set is one relative to a smaller set. -/
theorem IsPullback.mono {f : M → M'} {q : RigidSpinStructure o} {q' : RigidSpinStructure o'}
    {A B : Set (OrientedFrameBundle o)} (h : q.IsPullback f q' A) (hBA : B ⊆ A) :
    q.IsPullback f q' B :=
  let ⟨k, hk, hq⟩ := h
  ⟨k, fun p hp => hk p (hBA hp), hq⟩

/-- Marks may be changed upstairs away from the images of the prescribed frames. -/
theorem IsPullback.gauge_right {f : M → M'} (hf : o.Preserves o' f) (hc : ContMDiff I I' 1 f)
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {A : Set (OrientedFrameBundle o)}
    (h : q.IsPullback f q' A) {k : OrientedFrameBundle o' → ℤˣ}
    (hk : ∀ p ∈ A, k (push hf hc p) = 1) : q.IsPullback f (q'.gauge k) A := by
  obtain ⟨g, hg, e⟩ := (isPullback_iff hf hc).1 h
  refine (isPullback_iff hf hc).2
    ⟨fun p => k (push hf hc p) * g p, fun p hp => by simp only [hk p hp, hg p hp, mul_one], ?_⟩
  rw [e, transport_gauge, PathTransport.comap_gauge, PathTransport.gauge_gauge]
  refine congrArg₂ PathTransport.gauge rfl (funext fun p => ?_)
  simp only [comp_apply, ← mul_assoc, Int.units_mul_self, one_mul]

/-- **Pull-backs along diffeomorphisms invert.** -/
theorem IsPullback.symm {f : M → M'} {g : M' → M} (hf : o.Preserves o' f) (hg : o'.Preserves o g)
    (hc : ContMDiff I I' 1 f) (hd : ContMDiff I' I 1 g) (hfg : ∀ y, f (g y) = y)
    (hgf : ∀ x, g (f x) = x)
    {q : RigidSpinStructure o} {q' : RigidSpinStructure o'} {A : Set (OrientedFrameBundle o)}
    (h : q.IsPullback f q' A) : q'.IsPullback g q (push hf hc '' A) := by
  obtain ⟨k, hk, e⟩ := (isPullback_iff hf hc).1 h
  have hi : ∀ p, push hf hc (push hg hd p) = p := fun p => by
    refine (push_push hg hf ?_ hd hc p).trans ((isImageFrame_push _ _ p).eq ⟨?_, fun i => ?_⟩)
    · rw [show f ∘ g = id from funext hfg]
      exact Orientation.Preserves.id o'
    · exact (hfg _).symm
    · rw [show f ∘ g = id from funext hfg, tangentMap_id]
      rfl
  have hi' : ∀ p, push hg hd (push hf hc p) = p := fun p => by
    refine (push_push hf hg ?_ hc hd p).trans ((isImageFrame_push _ _ p).eq ⟨?_, fun i => ?_⟩)
    · rw [show g ∘ f = id from funext hgf]
      exact Orientation.Preserves.id o
    · exact (hgf _).symm
    · rw [show g ∘ f = id from funext hgf, tangentMap_id]
      rfl
  refine (isPullback_iff hg hd).2 ⟨fun p => k (push hg hd p), ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    simp only [hi', hk p hp]
  · rw [e, PathTransport.comap_gauge, PathTransport.gauge_gauge, ← PathTransport.comap_comp,
      show (push hf hc).comp (push hg hd) = ContinuousMap.id _ from ContinuousMap.ext hi]
    simp only [comp_apply, Int.units_mul_self]
    exact (PathTransport.gauge_one _).symm

end RigidSpinStructure

/-- **Structures on two disjoint closed pieces come from exactly one.** -/
theorem existsUnique_comap_of_disjoint [FiniteDimensional ℝ E] [T2Space M]
    {M₁ : Type v} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
    {M₂ : Type v} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
    {o₁ : Orientation I M₁} {o₂ : Orientation I M₂} {e₁ : M₁ → M} {e₂ : M₂ → M}
    (hf₁ : o₁.Preserves o e₁) (hf₂ : o₂.Preserves o e₂) (hc₁ : ContMDiff I I 1 e₁)
    (hc₂ : ContMDiff I I 1 e₂) (he₁ : IsClosedEmbedding e₁) (he₂ : IsClosedEmbedding e₂)
    (hcov : range e₁ ∪ range e₂ = univ) (hdis : range e₁ ∩ range e₂ = ∅)
    (q₁ : RigidSpinStructure o₁) (q₂ : RigidSpinStructure o₂) :
    ∃! q : RigidSpinStructure o, RigidSpinStructure.comap hf₁ hc₁ q = q₁ ∧
      RigidSpinStructure.comap hf₂ hc₂ q = q₂ := by
  let N : TopologicalSpace.Opens M := ⊥
  have : IsEmpty N := ⟨fun y => y.2.elim⟩
  let oT : Orientation (𝓘(ℝ, ℝ).prod I) (ℝ × N) := ⟨isEmptyElim, fun z => isEmptyElim z⟩
  have hS : IsSeamCover o o₁ o₂ oT e₁ e₂ (isEmptyElim : ℝ × N → M) :=
    ⟨hf₁, hf₂, hc₁, hc₂, he₁, he₂, hcov, hdis.trans (range_eq_empty _).symm,
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_iff_continuousAt.2 fun z => isEmptyElim z) (fun z => isEmptyElim z)
        (fun s _ => by rw [eq_empty_of_isEmpty s, image_empty]; exact isOpen_empty),
      fun z => isEmptyElim z, fun z => isEmptyElim z, fun _ y => isEmptyElim y,
      fun _ y => isEmptyElim y⟩
  refine hS.existsUnique_comap q₁ q₂ fun {a a' b b'} γ δ e => ?_
  have : (e₁ (γ 0).1.1) ∈ range e₁ ∩ range e₂ :=
    ⟨⟨_, rfl⟩, ⟨(δ 0).1.1, (congrArg OrientedFrameBundle.proj (e 0)).symm⟩⟩
  rw [hdis] at this
  exact this.elim

end Manifold

end
