import Canon.Other.Proofs.Lemmas.Manifold.Pi1Injective
import Canon.Other.Proofs.Lemmas.Topology.InjectiveUnion

/-!
# Injectivity on fundamental groups of an embedded space

The range of an embedding is π₁-injective exactly when paths are homotopic in the space as soon as
they are homotopic in the whole.

## Main results

* `Canon.isPi1Injective_range`
* `Canon.homotopic_of_isPi1Injective_range`
-/

noncomputable section

open Set Topology

namespace Canon

/-- A part is injective on fundamental groups when its loops that are trivial in the whole are
trivial in it. -/
theorem isPi1Injective_range {A M : Type*} [TopologicalSpace A] [TopologicalSpace M] {ι : A → M}
    (hι : IsEmbedding ι)
    (h : ∀ (a : A) (l : Path a a), (l.map hι.continuous).Homotopic (Path.refl (ι a)) →
      l.Homotopic (Path.refl a)) : IsPi1Injective (range ι) := by
  intro x
  obtain ⟨a, rfl⟩ := hι.toHomeomorph.surjective x
  refine (fundamentalGroup_map_injective_iff _ _).2 fun l hl => ?_
  induction l using Path.Homotopic.Quotient.ind with | mk l => ?_
  have e := hι.toHomeomorph.symm_apply_apply a
  obtain ⟨F⟩ : (l.map continuous_subtype_val).Homotopic (Path.refl (ι a)) :=
    Path.Homotopic.Quotient.eq.1 hl
  obtain ⟨F'⟩ := (h a ((l.map hι.toHomeomorph.symm.continuous).cast e.symm e.symm)
    ⟨F.cast (Path.ext (funext fun t =>
      (congrArg Subtype.val (hι.toHomeomorph.apply_symm_apply (l t))).symm)) rfl⟩).map
        (hι.toHomeomorph : C(A, range ι))
  rw [← Path.Homotopic.Quotient.mk_refl]
  exact Path.Homotopic.Quotient.eq.2 ⟨F'.cast
    (Path.ext (funext fun t => hι.toHomeomorph.apply_symm_apply (l t))) (Path.ext rfl)⟩

/-- Paths in a part that is injective on fundamental groups are homotopic there as soon as they
are homotopic in the whole. -/
theorem homotopic_of_isPi1Injective_range {A M : Type*} [TopologicalSpace A] [TopologicalSpace M]
    {ι : A → M} (hι : IsEmbedding ι) (h : IsPi1Injective (range ι)) {a b : A} (γ δ : Path a b)
    (hγδ : (γ.map hι.continuous).Homotopic (δ.map hι.continuous)) : γ.Homotopic δ := by
  let e : A ≃ₜ range ι := hι.toHomeomorph
  let i : C(range ι, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hloop := (fundamentalGroup_map_injective_iff i (e a)).1 (h _)
    (.mk ((γ.trans δ.symm).map e.continuous)) (Path.Homotopic.Quotient.eq.2 (by
      show ((((γ.trans δ.symm).map e.continuous).map i.continuous)).Homotopic (Path.refl _)
      have e' : ((γ.trans δ.symm).map e.continuous).map i.continuous =
          (γ.map hι.continuous).trans (δ.map hι.continuous).symm := by
        rw [Path.map_symm, ← Path.map_trans]
        rfl
      rw [e']
      exact (hγδ.hcomp (.refl _)).trans ⟨(Path.Homotopy.reflTransSymm _).symm⟩))
  have hnull : (γ.trans δ.symm).Homotopic (Path.refl a) := by
    have := (Path.Homotopic.Quotient.eq.1 hloop).map (e.symm : C(range ι, A))
    convert (this.pathCast (e.symm_apply_apply a).symm (e.symm_apply_apply a).symm) using 1 <;>
      ext t <;> exact (e.symm_apply_apply _).symm
  exact Path.Homotopic.Quotient.eq.1 (by
    have h1 := Path.Homotopic.Quotient.eq.2 hnull
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at h1
    rw [← Path.Homotopic.Quotient.trans_refl (.mk γ),
      ← Path.Homotopic.Quotient.symm_trans (.mk δ), ← Path.Homotopic.Quotient.trans_assoc, h1,
      Path.Homotopic.Quotient.refl_trans])

end Canon

end
