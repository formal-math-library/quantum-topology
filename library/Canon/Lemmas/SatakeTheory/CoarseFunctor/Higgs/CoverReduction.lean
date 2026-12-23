/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.InducedExists
import Canon.Lemmas.ClassicalLanglands.SchemeTorsor.PointsHom
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MapsAlong
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.Regluing

/-!
# Reductions on a cover by an open and a disc

Let a scheme be covered by an open and a disc with gluing charts, and let a bundle on it have a
reduction to a subgroup on the open.  If frames of the reduction and of the bundle are given on the
punctured disc and on the disc, and every loop of the group is a product of an arc and a loop of the
subgroup, then the reduction extends to the whole scheme.

## Main definitions

* `SatakeTheory.CoarseFunctor.DiscCover.restrict`: the restriction to an open that contains the disc.

## Main results

* `SatakeTheory.CoarseFunctor.DiscCover.exists_reduction`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor HopfAlgebra ClassicalLanglands LanglandsStatement
open LanglandsSpectral (TorsorMapAlong)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open scoped MonObj

namespace SatakeTheory.CoarseFunctor.DiscCover

variable {k : Type u} [Field k] {Y : Over (Spec (CommRingCat.of k))} (C : DiscCover Y)

section Restrict

variable {W : Over (Spec (CommRingCat.of k))} (j : W ⟶ Y) [IsOpenImmersion j.left] {δ : C.disc ⟶ W}
  (hδ : δ ≫ j = C.discι)

/-- The restriction of a cover to an open that contains the disc. -/
def restrict : DiscCover W where
  off := Limits.pullback C.offι j
  disc := C.disc
  punctured := C.punctured
  offι := pullback.snd _ _
  discι := δ
  toOff := (IsPullback.of_hasPullback C.offι j).lift C.toOff (C.toDisc ≫ δ)
    (by rw [Category.assoc, hδ, C.isPullback.w])
  toDisc := C.toDisc
  isPullback := .of_right' (hδ ▸ C.isPullback) (.of_hasPullback C.offι j)
  hasGlueCharts := by
    have : Mono j := Over.mono_of_mono_left _
    refine C.hasGlueCharts.of_isPullback (.of_hasPullback C.offι j) (pD := 𝟙 _) ?_
    have h := (IsPullback.of_horiz_isIso (fst := 𝟙 C.disc) (snd := δ) (f := δ) (g := 𝟙 W)
      ⟨by simp⟩).paste_vert (IsKernelPair.id_of_mono j)
    rwa [Category.comp_id, hδ] at h

/-- The restriction of the open. -/
theorem mem_range_restrict_offι (p : Y.left) : p ∈ Set.range ((C.restrict j hδ).offι ≫ j).left ↔
    p ∈ Set.range C.offι.left ∧ p ∈ Set.range j.left := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, rfl⟩
    exact ⟨⟨(pullback.fst C.offι j).left q, congrArg (fun f ↦ f.left q)
      (pullback.condition (f := C.offι) (g := j))⟩, (C.restrict j hδ).offι.left q, rfl⟩
  · rintro ⟨⟨a, ha⟩, b, rfl⟩
    obtain ⟨q, -, hq⟩ := Scheme.exists_preimage_of_isPullback
      ((IsPullback.of_hasPullback C.offι j).map (Over.forget _)) a b ha
    exact ⟨q, congrArg j.left hq⟩

end Restrict

variable {C} {H H' : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H']
  [HopfAlgebra k H'] {π : H →ₐc[k] H'} [Algebra.FinitePresentation k H]
  [Algebra.FinitePresentation k H']

/-- A reduction on the open extends to the disc if a frame of it on the punctured disc extends to a
frame of the bundle on the disc. -/
theorem exists_reduction_of_frame [CompactSpace Y.left]
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {E₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off}
    {Z₀ : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) C.off} (w₀ : TorsorMapAlong π Z₀ E₀)
    (e : MapOver C.offι E₀ E) {τ : C.punctured ⟶ Z₀.tot} (hτ : τ ≫ Z₀.proj = C.toOff)
    {σ : C.disc ⟶ E.tot} (hσ : σ ≫ E.proj = C.discι) (h : τ ≫ w₀.hom ≫ e.hom = C.toDisc ≫ σ) :
    ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y) (m : MapOver C.offι Z₀ Z)
      (w : TorsorMapAlong π Z E), m.hom ≫ w.hom = w₀.hom ≫ e.hom := by
  obtain ⟨Z⟩ := nonempty_glued (C := C) hτ
  have := flat_hopfGroup (k := k) (H := H)
  have := locallyOfFinitePresentation_hopfGroup (k := k) (H := H)
  have : IsAffineHom ((Spec (.of H)).asOver (Spec (.of k))).hom :=
    inferInstanceAs (IsAffineHom (Spec.map _))
  have := BorelTorus.isMonHom_algHomEquivSpec π
  obtain ⟨N, t, ht, ht'⟩ :=
    Z.torsor.exists_induced_of_monHom (algHomEquivSpec (π : H →ₐ[k] H'))
  obtain ⟨n, hn⟩ := exists_mapOver_along w₀ ⟨t, ht, ht'⟩ Z.off
  have hτ' : (τ ≫ w₀.hom) ≫ E₀.proj = C.toOff := by rw [Category.assoc, w₀.hom_proj, hτ]
  obtain ⟨a, ha⟩ : ∃ a : MapOver (𝟙 Y) N E, n.hom ≫ a.hom = e.hom := by
    obtain ⟨a, ha, -⟩ := Glued.exists_map (f := 𝟙 Y) (C := C) (C' := C) (τ := τ ≫ w₀.hom)
      ⟨𝟙 _, 𝟙 _, 𝟙 _, by simp, by simp, by simp, by simp⟩ ⟨E, e, σ, hσ, by rw [Category.assoc, h]⟩
      ⟨N, n, Z.frame ≫ t, by rw [Category.assoc, ht, Z.frame_proj], by
        rw [Category.assoc, hn, ← Category.assoc, Z.comp_off, Category.assoc]⟩
      (MapOver.idMap E₀ rfl) 1 (by
        rw [MonObj.comp_one, E₀.action.act_one_point]
        simp) hτ'
    exact ⟨a, ha.trans (Category.id_comp _)⟩
  refine ⟨Z.torsor, Z.off, ⟨t ≫ a.hom, ?_, ?_⟩, ?_⟩
  · rw [Category.assoc, a.isPullback.w, Category.comp_id, ht]
  · rw [reassoc_of% ht', a.act_hom, comp_lift_assoc]
    simp
  · rw [← ha, ← Category.assoc, ← Category.assoc, hn]

/-- **A reduction on the open extends to the disc** if the bundle has a frame there, the reduction
has one on the punctured disc, and every loop is a product of an arc and a loop of the subgroup. -/
theorem exists_reduction [CompactSpace Y.left]
    {E : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) Y}
    {E₀ : SchemeTorsor ((Spec (.of H)).asOver (Spec (.of k))) C.off}
    {Z₀ : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) C.off} (w₀ : TorsorMapAlong π Z₀ E₀)
    (e : MapOver C.offι E₀ E) {τ : C.punctured ⟶ Z₀.tot} (hτ : τ ≫ Z₀.proj = C.toOff)
    {σ : C.disc ⟶ E.tot} (hσ : σ ≫ E.proj = C.discι)
    (hπ : ∀ γ : C.punctured ⟶ (Spec (.of H)).asOver (Spec (.of k)),
      ∃ (b : C.punctured ⟶ (Spec (.of H')).asOver (Spec (.of k)))
        (a : C.disc ⟶ (Spec (.of H)).asOver (Spec (.of k))),
        γ * (b ≫ algHomEquivSpec (π : H →ₐ[k] H')) = C.toDisc ≫ a) :
    ∃ (Z : SchemeTorsor ((Spec (.of H')).asOver (Spec (.of k))) Y) (m : MapOver C.offι Z₀ Z)
      (w : TorsorMapAlong π Z E), m.hom ≫ w.hom = w₀.hom ≫ e.hom := by
  obtain ⟨γ, hγ, -⟩ := E.existsUnique_translation (C.toDisc ≫ σ) (τ ≫ w₀.hom ≫ e.hom) (by
    rw [Category.assoc, hσ, ← C.isPullback.w, Category.assoc, Category.assoc, e.isPullback.w,
      ← Category.assoc w₀.hom, w₀.hom_proj, ← Category.assoc, hτ])
  obtain ⟨b, a, hab⟩ := hπ γ
  refine exists_reduction_of_frame w₀ e (τ := lift τ b ≫ Z₀.act) (σ := lift σ a ≫ E.act)
    (by rw [act_lift_proj, hτ]) (by rw [act_lift_proj, hσ]) ?_
  have h := E.action.act_mul (C.toDisc ≫ σ) γ (b ≫ algHomEquivSpec (π : H →ₐ[k] H'))
  rw [← Category.assoc, act_lift_along, act_lift_mapOver, Category.assoc, ← hγ, comp_lift_assoc,
    ← hab]
  exact h.symm

end SatakeTheory.CoarseFunctor.DiscCover
