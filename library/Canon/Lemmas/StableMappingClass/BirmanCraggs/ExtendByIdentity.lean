/-
Extending homeomorphisms of an embedded surface by the identity.
-/
import Canon.Lemmas.TopManifold.Boundary
import Canon.TopManifold.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Extending by the identity across an embedded surface

An embedded compact surface with boundary in a surface without boundary has its interior open
there, so a homeomorphism fixing the boundary extends by the identity, and so does a continuous
family of them.

## Main definitions

* `StableMappingClass.BirmanCraggs.extendFun e f`: the map `f` carried over by `e`, and the
  identity off the image.

## Main results

* `StableMappingClass.BirmanCraggs.isOpen_image_compl_boundary`: the interior is open.
* `StableMappingClass.BirmanCraggs.continuous_extendFun`: continuous families extend.
* `StableMappingClass.BirmanCraggs.exists_extend`: homeomorphisms extend.
-/

open Set Topology Function

namespace StableMappingClass.BirmanCraggs

variable {S X T : Type*}

/-- The map `f` carried over by `e`, and the identity off the image of `e`. -/
noncomputable def extendFun (e : S → X) (f : S → S) : X → X :=
  Function.extend e (e ∘ f) id

/-- The extension carries `e s` to `e (f s)`. -/
theorem extendFun_apply {e : S → X} (he : Injective e) (f : S → S) (s : S) :
    extendFun e f (e s) = e (f s) :=
  he.extend_apply _ _ s

/-- The extension is the identity off the image. -/
theorem extendFun_of_notMem {e : S → X} (f : S → S) {x : X} (hx : x ∉ range e) :
    extendFun e f x = x :=
  Function.extend_apply' _ _ _ hx

variable [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace T]

/-- The interior of a surface with boundary is open in every surface without boundary into which
it is embedded. -/
theorem isOpen_image_compl_boundary {n : ℕ} [NeZero n] (hS : TopManifold.IsTopologicalManifold n S)
    (hX : ∀ x : X, ∃ φ : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin n)), x ∈ φ.source)
    {e : S → X} (he : IsEmbedding e) : IsOpen (e '' (TopManifold.boundary n S)ᶜ) := by
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨s, hs, rfl⟩
  obtain ⟨Φ, hΦ⟩ | ⟨_, Φ, hΦ, h0⟩ := hS.2.2 s
  · have hsub : Φ.source ⊆ (TopManifold.boundary n S)ᶜ := fun t ht =>
      TopManifold.notMem_boundary_of_mem_source Φ ht
    have hopen : IsOpenMap fun t : Φ.source => e t :=
      Brouwer.isOpenMap_of_continuous_of_injective rfl (ι := id) continuous_id injective_id
        (fun t => ⟨Φ.subtypeRestr (s := ⟨Φ.source, Φ.open_source⟩) ⟨⟨s, hΦ⟩⟩,
          by simp⟩) hX
        (he.continuous.comp continuous_subtype_val) (he.injective.comp Subtype.val_injective)
    refine ⟨e '' Φ.source, image_mono hsub, ?_, mem_image_of_mem e hΦ⟩
    rw [← Subtype.range_coe (s := Φ.source), ← range_comp]
    exact hopen.isOpen_range
  · exact absurd ⟨Φ, hΦ, h0⟩ hs

variable [CompactSpace S] [T2Space X] {e : S → X} {B : Set S}

/-- A continuous family of maps of the surface which fix `B` gives a continuous family of
extensions, if the image of the complement of `B` is open. -/
theorem continuous_extendFun (he : IsEmbedding e) (hopen : IsOpen (e '' Bᶜ)) {F : T → S → S}
    (hF : Continuous fun p : T × S => F p.1 p.2) (hfix : ∀ t, ∀ s ∈ B, F t s = s) :
    Continuous fun p : T × X => extendFun e (F p.1) p.2 := by
  have hcl : IsClosed (range e) := (isCompact_range he.continuous).isClosed
  have hcover : (univ : Set (T × X)) = univ ×ˢ range e ∪ univ ×ˢ (e '' Bᶜ)ᶜ := by
    refine (eq_univ_of_forall fun p => ?_).symm
    by_cases hp : p.2 ∈ range e
    · exact Or.inl ⟨trivial, hp⟩
    · exact Or.inr ⟨trivial, fun ⟨s, _, hs⟩ => hp ⟨s, hs⟩⟩
  rw [← continuousOn_univ, hcover]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_univ.prod hcl)
    (isClosed_univ.prod hopen.isClosed_compl)
  · have himg : (univ : Set T) ×ˢ range e = Prod.map id e '' univ := by
      rw [image_univ, range_prodMap, range_id]
    rw [himg, (IsInducing.id.prodMap he.isInducing).continuousOn_image_iff, continuousOn_univ]
    exact (he.continuous.comp hF).congr fun p => (extendFun_apply he.injective (F p.1) p.2).symm
  · refine continuous_snd.continuousOn.congr ?_
    rintro ⟨t, x⟩ ⟨-, hx⟩
    by_cases hr : x ∈ range e
    · obtain ⟨s, rfl⟩ := hr
      have hs : s ∈ B := by_contra fun hs => hx ⟨s, hs, rfl⟩
      simp [extendFun_apply he.injective, hfix t s hs]
    · exact extendFun_of_notMem _ hr

/-- A homeomorphism of the surface which fixes `B` extends by the identity. -/
theorem exists_extend (he : IsEmbedding e) (hopen : IsOpen (e '' Bᶜ)) (f : S ≃ₜ S)
    (hfix : ∀ s ∈ B, f s = s) : ∃ ψ : X ≃ₜ X, ⇑ψ = extendFun e f := by
  have hc : ∀ g : S ≃ₜ S, (∀ s ∈ B, g s = s) → Continuous (extendFun e g) := fun g hg =>
    (continuous_extendFun (T := Unit) (F := fun _ => g) he hopen
      (g.continuous.comp continuous_snd) fun _ => hg).comp
        (continuous_const (y := ()) |>.prodMk continuous_id)
  have hinv : ∀ g : S ≃ₜ S, ∀ x, extendFun e g.symm (extendFun e g x) = x := fun g x => by
    by_cases hx : x ∈ range e
    · obtain ⟨s, rfl⟩ := hx
      simp [extendFun_apply he.injective]
    · rw [extendFun_of_notMem _ hx, extendFun_of_notMem _ hx]
  have hfix' : ∀ s ∈ B, f.symm s = s := fun s hs => by
    rw [Homeomorph.symm_apply_eq, hfix s hs]
  exact ⟨{
    toFun := extendFun e f
    invFun := extendFun e f.symm
    left_inv := hinv f
    right_inv := fun x => by simpa using hinv f.symm x
    continuous_toFun := hc f hfix
    continuous_invFun := hc f.symm hfix' }, rfl⟩

end StableMappingClass.BirmanCraggs
