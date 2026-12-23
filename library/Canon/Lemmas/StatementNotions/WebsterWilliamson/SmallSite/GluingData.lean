import Canon.AlgebraicGeometry.EtaleCohomology.DirectImage
import Mathlib.AlgebraicGeometry.Sites.AffineEtale
import Mathlib.CategoryTheory.Functor.Flat

/-!
# Étale neighbourhoods along a morphism of schemes

Let `π : Y ⟶ X` be a morphism of schemes and `W` an étale scheme over `Y`. The étale schemes over
`X` with a map from `W` over `π` are a large category. But every such map factors through an open
subscheme that is a union of affine open subschemes, one for each point of `W`, and up to
isomorphism there is only a set of such unions. So the inverse image of an étale presheaf of abelian
groups exists.

## Main definitions

* `WebsterWilliamson.SmallSite.Gluing X V`: gluing data for an étale scheme over `X` with a map from
  `V`.

## Main results

* `WebsterWilliamson.SmallSite.initiallySmall_structuredArrow`: a set of neighbourhoods suffices.
-/

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry Scheme

noncomputable section

namespace WebsterWilliamson.SmallSite

variable {X V : Scheme.{u}}

/-- The affine étale schemes over `X`, up to isomorphism. -/
abbrev chart (a : SmallModel.{u} X.AffineEtale) : X.Etale :=
  (AffineEtale.Spec X).obj ((equivSmallModel.{u} X.AffineEtale).inverse.obj a)

/-- Every point of an étale scheme has an affine open neighbourhood. -/
theorem exists_chart (U : X.Etale) (x : U.left) : ∃ (a : SmallModel.{u} X.AffineEtale)
    (c : chart a ⟶ U), IsOpenImmersion c.left ∧ x ∈ Set.range c.left := by
  obtain ⟨R, f, hf, ⟨y, rfl⟩, -⟩ :=
    exists_affine_mem_range_and_range_subset (TopologicalSpace.Opens.mem_top x)
  let b : X.AffineEtale := .mk (f ≫ U.hom)
  let e : (chart ((equivSmallModel.{u} X.AffineEtale).functor.obj b)).left ≅ Spec R :=
    (AffineEtale.Spec X ⋙ Etale.forget X ⋙ Over.forget X).mapIso
      ((equivSmallModel.{u} X.AffineEtale).unitIso.app b).symm
  let g : (AffineEtale.Spec X).obj b ⟶ U := MorphismProperty.Over.homMk f rfl
  refine ⟨_, (AffineEtale.Spec X).map ((equivSmallModel.{u} X.AffineEtale).unitIso.inv.app b) ≫ g,
    inferInstanceAs (IsOpenImmersion (e.hom ≫ f)), e.inv y, ?_⟩
  exact congr(f ($e.inv_hom_id y))

/-- Gluing data for an étale scheme over `X` with a map from `V`: an affine étale scheme for each
point of `V`, the intersections of these schemes, and the map on neighbourhoods of the points. -/
abbrev Gluing (X V : Scheme.{u}) : Type u :=
  Σ a : V → SmallModel.{u} X.AffineEtale,
    (∀ v w, Σ O : (chart (a v)).left.Opens, O.toScheme ⟶ (chart (a w)).left) ×
      ∀ v, Σ O : V.Opens, O.toScheme ⟶ (chart (a v)).left

/-- The gluing data belong to the étale scheme `U` and the map `f` from `V` to it. -/
def Gluing.Covers (d : Gluing X V) (U : X.Etale) (f : V ⟶ U.left) : Prop :=
  ∃ (c : ∀ v, chart (d.1 v) ⟶ U) (_ : ∀ v, IsOpenImmersion (c v).left),
    (∀ x, ∃ v, x ∈ Set.range (c v).left) ∧
    (∀ v w, (d.2.1 v w).1 = (c v).left ⁻¹ᵁ (c w).left.opensRange ∧
      (d.2.1 v w).2 ≫ (c w).left = (d.2.1 v w).1.ι ≫ (c v).left) ∧
    ∀ v, v ∈ (d.2.2 v).1 ∧ (d.2.2 v).2 ≫ (c v).left = (d.2.2 v).1.ι ≫ f

/-- The gluing data determine the étale scheme and the map. -/
theorem Gluing.Covers.exists_comp_eq {d : Gluing X V} {U U' : X.Etale} {f : V ⟶ U.left}
    {f' : V ⟶ U'.left} (h : d.Covers U f) (h' : d.Covers U' f') :
    ∃ g : U ⟶ U', f ≫ g.left = f' := by
  obtain ⟨c, _, hc, hd, hf⟩ := h
  obtain ⟨c', _, -, hd', hf'⟩ := h'
  let 𝒰 : U.left.OpenCover := Cover.mkOfCovers V (fun v ↦ (chart (d.1 v)).left)
    (fun v ↦ (c v).left) hc inferInstance
  have h (v w) : pullback.fst (c v).left (c w).left ≫ (c' v).left =
      pullback.snd (c v).left (c w).left ≫ (c' w).left := by
    have hr : Set.range (pullback.fst (c v).left (c w).left) ⊆ Set.range (d.2.1 v w).1.ι := by
      rintro _ ⟨x, rfl⟩
      rw [Opens.range_ι, (hd v w).1]
      exact ⟨pullback.snd (c v).left (c w).left x,
        congr($(pullback.condition (f := (c v).left) (g := (c w).left)) x).symm⟩
    let l := IsOpenImmersion.lift (d.2.1 v w).1.ι (pullback.fst (c v).left (c w).left) hr
    have hl : l ≫ (d.2.1 v w).1.ι = pullback.fst (c v).left (c w).left :=
      IsOpenImmersion.lift_fac _ _ hr
    have hl' : l ≫ (d.2.1 v w).2 = pullback.snd (c v).left (c w).left := by
      rw [← cancel_mono (c w).left, Category.assoc, (hd v w).2, reassoc_of% hl, pullback.condition]
    rw [← hl, ← hl', Category.assoc, Category.assoc, (hd' v w).2]
  let g : U.left ⟶ U'.left := 𝒰.glueMorphisms (fun v ↦ (c' v).left) h
  have hg (v) : (c v).left ≫ g = (c' v).left := 𝒰.ι_glueMorphisms _ h v
  refine ⟨MorphismProperty.Over.homMk g (𝒰.hom_ext _ _ fun v ↦ ?_), ?_⟩
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U'.hom) (hg v)).trans ?_)
    exact (MorphismProperty.Over.w (c' v)).trans (MorphismProperty.Over.w (c v)).symm
  · refine hom_ext_of_forall _ _ fun v ↦ ⟨(d.2.2 v).1, (hf v).1, ?_⟩
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g) (hf v).2.symm).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hg v)).trans (hf' v).2)

/-- Every map to an étale scheme factors through an open subscheme with gluing data. -/
theorem exists_covers {U : X.Etale} (f : V ⟶ U.left) : ∃ (d : Gluing X V) (U' : X.Etale)
    (f' : V ⟶ U'.left) (i : U' ⟶ U), d.Covers U' f' ∧ f' ≫ i.left = f := by
  choose a c _ hc using fun v ↦ exists_chart U (f v)
  let O : U.left.Opens := ⨆ v, (c v).left.opensRange
  have hO {T : Scheme.{u}} (g : T ⟶ U.left) (hg : ∀ t, g t ∈ O) :
      ∃ g' : T ⟶ O.toScheme, g' ≫ O.ι = g := by
    have hr : Set.range g ⊆ Set.range O.ι := by
      rintro _ ⟨t, rfl⟩
      rw [Opens.range_ι]
      exact hg t
    exact ⟨IsOpenImmersion.lift O.ι g hr, IsOpenImmersion.lift_fac _ _ hr⟩
  have hcO (v) (x) : (c v).left x ∈ O := TopologicalSpace.Opens.mem_iSup.2 ⟨v, x, rfl⟩
  choose c' hc' using fun v ↦ hO (c v).left (hcO v)
  obtain ⟨f', hf'⟩ := hO f fun v ↦ TopologicalSpace.Opens.mem_iSup.2 ⟨v, hc v⟩
  have _ (v) : IsOpenImmersion (c' v) := by
    have : IsOpenImmersion (c' v ≫ O.ι) := (hc' v) ▸ inferInstance
    exact .of_comp _ O.ι
  have hcr (v) (x : O.toScheme) (hx : O.ι x ∈ Set.range (c v).left) : x ∈ Set.range (c' v) := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, O.ι.isOpenEmbedding.injective (congr($(hc' v) y).trans hy)⟩
  have key {T : Scheme.{u}} (g : T ⟶ O.toScheme) (v) :
      ∃ g' : (g ⁻¹ᵁ (c' v).opensRange).toScheme ⟶ (chart (a v)).left,
        g' ≫ c' v = (g ⁻¹ᵁ (c' v).opensRange).ι ≫ g := by
    have hr : Set.range ((g ⁻¹ᵁ (c' v).opensRange).ι ≫ g) ⊆ Set.range (c' v) := by
      rintro _ ⟨t, rfl⟩
      exact t.2
    exact ⟨IsOpenImmersion.lift (c' v) _ hr, IsOpenImmersion.lift_fac _ _ hr⟩
  choose g hg using fun v w ↦ key (c' v) w
  choose h hh using fun v ↦ key f' v
  refine ⟨⟨a, fun v w ↦ ⟨_, g v w⟩, fun v ↦ ⟨_, h v⟩⟩, Etale.mk (O.ι ≫ U.hom), f',
    MorphismProperty.Over.homMk O.ι rfl, ⟨fun v ↦ MorphismProperty.Over.homMk (c' v) ?_, ‹_›,
      fun x ↦ ?_, fun v w ↦ ⟨rfl, hg v w⟩, fun v ↦ ⟨?_, hh v⟩⟩, hf'⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ U.hom) (hc' v)).trans
      (MorphismProperty.Over.w (c v)))
  · obtain ⟨v, y, hy⟩ := TopologicalSpace.Opens.mem_iSup.1 x.2
    exact ⟨v, hcr v x ⟨y, hy⟩⟩
  · exact hcr v (f' v) (congr($hf' v).symm ▸ hc v)

variable {Y : Scheme.{u}} (π : Y ⟶ X)

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change of étale schemes preserves finite limits. -/
instance : PreservesFiniteLimits π.etaleBaseChange :=
  inferInstanceAs (PreservesFiniteLimits
    (MorphismProperty.Over.pullback @AlgebraicGeometry.Etale ⊤ π))

/-- Base change of étale schemes is flat. -/
instance : RepresentablyFlat π.etaleBaseChange := flat_of_preservesFiniteLimits _

/-- A set of étale schemes over `X` suffices for the maps from `W` over `π`. -/
instance initiallySmall_structuredArrow (W : Y.Etale) :
    InitiallySmall.{u} (StructuredArrow W π.etaleBaseChange) := by
  have : IsCofiltered (StructuredArrow W π.etaleBaseChange) := RepresentablyFlat.cofiltered _
  let D := {d : Gluing X W.left // ∃ (U : X.Etale) (f : W.left ⟶ U.left),
    f ≫ U.hom = W.hom ≫ π ∧ d.Covers U f}
  choose U f hU hf using fun d : D ↦ d.2
  let j (d : D) : StructuredArrow W π.etaleBaseChange :=
    StructuredArrow.mk (Y := U d) (MorphismProperty.Over.homMk (pullback.lift (f d) W.hom (hU d))
      (pullback.lift_snd _ _ _))
  refine initiallySmall_of_small_weakly_initial_set (Set.range j) fun i ↦ ?_
  obtain ⟨d, U', f', a, hd, ha⟩ := exists_covers (i.hom.left ≫ pullback.fst i.right.hom π)
  have hU' : f' ≫ U'.hom = W.hom ≫ π := by
    refine (congrArg (f' ≫ ·) (MorphismProperty.Over.w a).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ i.right.hom) ha).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (i.hom.left ≫ ·) pullback.condition).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ π) (MorphismProperty.Over.w i.hom))
  let d' : D := ⟨d, U', f', hU', hd⟩
  obtain ⟨g, hg⟩ := (hf d').exists_comp_eq hd
  refine ⟨_, ⟨d', rfl⟩, ⟨StructuredArrow.homMk (g ≫ a) ?_⟩⟩
  let l : W.left ⟶ pullback (U d').hom π := pullback.lift (f d') W.hom (hU d')
  let F := (π.etaleBaseChange.map (g ≫ a)).left
  have h₁ : F ≫ pullback.fst i.right.hom π = pullback.fst (U d').hom π ≫ g.left ≫ a.left :=
    pullback.lift_fst _ _ _
  have h₂ : F ≫ pullback.snd i.right.hom π = pullback.snd (U d').hom π := pullback.lift_snd _ _ _
  refine MorphismProperty.Over.Hom.ext (pullback.hom_ext ?_ ?_)
  · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) h₁).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ g.left ≫ a.left)
      (pullback.lift_fst _ _ _)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ a.left) hg).trans ha)
  · refine (Category.assoc _ _ _).trans ((congrArg (l ≫ ·) h₂).trans ?_)
    exact (pullback.lift_snd _ _ _).trans (MorphismProperty.Over.w i.hom).symm

end WebsterWilliamson.SmallSite
