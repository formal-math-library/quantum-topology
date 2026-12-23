/-
Local diffeomorphisms of the strata are isomorphisms.
-/
import Canon.Lemmas.OrientedStratified.Isotopy
import Canon.Lemmas.OrientedStratified.SignRigidity
import Canon.Lemmas.OrientedStratified.SmoothStructure
import Canon.Lemmas.OrientedStratified.Topological

/-!
# Local diffeomorphisms and signed charts

In signed charts an isomorphism of smooth manifolds near a point is a local diffeomorphism that
preserves the orientation.  A manifold with boundary all points of which are interior comes from one
without boundary.

## Main results

* `MaximalAtlas.IsIsoAt.isLocalDiffeomorphAt`, `MaximalAtlas.isIsoAt_of_isLocalDiffeomorphAt`:
  isomorphisms are the local diffeomorphisms that preserve the orientation.
* `MaximalAtlas.exists_push_interiorChange_eq`: manifolds that have only interior points.
* `MaximalAtlas.isIsoAt_topological_isotopy`: isotopies preserve the orientation.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped ContDiff Manifold

noncomputable section

namespace MaximalAtlas

section Smooth

variable {j : ℕ} {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  {a : MaximalAtlas (smoothGroupoid (fullSpace j)) M}
  {b : MaximalAtlas (smoothGroupoid (fullSpace j)) N} {f : M → N} {x : M}

/-- Isomorphisms are local diffeomorphisms. -/
theorem IsIsoAt.isLocalDiffeomorphAt (h : a.IsIsoAt b f x) :
    letI := a.chartedSpace
    letI := b.chartedSpace
    IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ f x := by
  let _ := a.chartedSpace
  let _ := b.chartedSpace
  have _ := a.isManifold
  have _ := b.isManifold
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  let E := e ≫ₕ sheet j (e x).1
  let E' := e' ≫ₕ sheet j (e x).1
  have hE : E ∈ IsManifold.maximalAtlas (𝓡 j) ∞ M := IsManifold.subset_maximalAtlas ⟨e, he, _, rfl⟩
  have hE' : E' ∈ IsManifold.maximalAtlas (𝓡 j) ∞ N :=
    IsManifold.subset_maximalAtlas ⟨e', he', _, rfl⟩
  refine ⟨(Manifold.partialDiffeomorphOfChartSymm E hE).symm.trans
    (Manifold.partialDiffeomorphOfChartSymm E' hE'), ⟨⟨hx, rfl⟩, trivial, ?_⟩, fun y hy => ?_⟩
  · show e x ∈ e'.target
    exact heq hx ▸ e'.map_source (hm hx)
  · have hy' : y ∈ e.source ∧ (e y).1 = (e x).1 := hy.1
    show f y = e'.symm ((e x).1, (e y).2)
    rw [← hy'.2, ← show e' (f y) = e y from heq hy'.1]
    exact (e'.left_inv (hm hy'.1)).symm

/-- A local diffeomorphism that preserves the orientation is an isomorphism. -/
theorem isIsoAt_of_isLocalDiffeomorphAt (h : letI := a.chartedSpace
    letI := b.chartedSpace
    IsLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ f x) (ht : a.topological.IsIsoAt b.topological f x) :
    a.IsIsoAt b f x := by
  let _ := a.chartedSpace
  let _ := b.chartedSpace
  have _ := b.isManifold
  obtain ⟨c', hc', hx'⟩ := b.exists_mem_source (f x)
  let E' := c' ≫ₕ sheet j (c' (f x)).1
  have hE' : E' ∈ IsManifold.maximalAtlas (𝓡 j) ∞ N :=
    IsManifold.subset_maximalAtlas ⟨c', hc', _, rfl⟩
  obtain ⟨c, hc, hx, hq⟩ := a.exists_chart_of_isLocalDiffeomorphAt (x := x)
    (q := fun y => (c' (f y)).2) (h.comp (𝓡 j) _ ((Manifold.partialDiffeomorphOfChartSymm E'
      hE').symm.isLocalDiffeomorphAt (𝓡 j) (𝓡 j) ∞ (show f x ∈ E'.source from ⟨hx', rfl⟩)))
  have hfx : ContinuousAt f x := h.contMDiffAt.continuousAt
  have hs : ∀ᶠ y in 𝓝 x, f y ∈ c'.source ∧ (c' (f y)).1 = (c' (f x)).1 :=
    (hfx.eventually (c'.open_source.mem_nhds hx')).and
      ((continuous_fst.continuousAt.comp ((c'.continuousAt hx').comp hfx)).preimage_mem_nhds
        ((isOpen_discrete {(c' (f x)).1}).mem_nhds rfl))
  have hsign : (c' (f x)).1 = (c x).1 := by
    obtain ⟨e, he, e', he', hxe, hm, heq⟩ := ht
    have hd := a.topological.trans_mem he
      (b.topological.compatible e' he' c' (b.subset_topological hc'))
    have hy : ∀ y ∈ e.source, e'.symm (e y) = f y := fun y hy => by
      rw [← show e' (f y) = e y from heq hy, e'.left_inv (hm hy)]
    have h1 := a.topological.sign_eq_of_coordinates_eq (a.subset_topological hc) hd hx
      ⟨hxe, show e x ∈ e'.target from heq hxe ▸ e'.map_source (hm hxe), by
        show e'.symm (e x) ∈ c'.source
        rwa [hy x hxe]⟩ (by simp [fullSpace]) (by
        filter_upwards [e.open_source.mem_nhds hxe, hq] with y hye hyq
        refine Subtype.ext ?_
        show ((c' (e'.symm (e y))).2 : Fin j → ℝ) = (c y).2
        rw [hy y hye, hyq.2])
    rw [← h1]
    exact congrArg (fun z => (c' z).1) (hy x hxe).symm
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 (hq.and hs)
  refine ⟨c.restr O, a.restr_mem hc hOo, c', hc', ?_⟩
  rw [c.restr_source' _ hOo]
  exact ⟨⟨hx, hxO⟩, fun y hy => (hO y hy.2).2.1, fun y hy => Prod.ext
    ((hO y hy.2).2.2.trans (hsign.trans (hO y hy.2).1.1.symm)) (Subtype.ext (hO y hy.2).1.2.symm)⟩

end Smooth

section Push

variable {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H'] {G : StructureGroupoid H}
  {G' : StructureGroupoid H'} [ClosedUnderRestriction G] [ClosedUnderRestriction G']
  {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {l : OpenPartialHomeomorph H H'}
  (hl : l.source = univ) (hG : ∀ τ ∈ G, l.symm ≫ₕ (τ ≫ₕ l) ∈ G')
  (hG' : ∀ τ ∈ G', l ≫ₕ (τ ≫ₕ l.symm) ∈ G)

include hG' in
/-- A manifold all points of which are interior comes from a manifold without boundary. -/
theorem exists_push_eq (a : MaximalAtlas G' X)
    (ha : ∀ c ∈ a.charts, ∀ x ∈ c.source, c x ∈ l.target) :
    ∃ b : MaximalAtlas G X, b.push l hl hG = a := by
  let b : MaximalAtlas G X := generate ((fun c => c ≫ₕ l.symm) '' a.charts)
    (fun x => by
      obtain ⟨c, hc, hx⟩ := a.exists_mem_source x
      exact ⟨_, mem_image_of_mem _ hc, hx, ha c hc x hx⟩)
    (by
      rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.trans_assoc,
        ← OpenPartialHomeomorph.trans_assoc c.symm d l.symm, OpenPartialHomeomorph.symm_symm]
      exact hG' _ (a.compatible c hc d hd))
  refine ⟨b, ext_of_isIsoAt fun x => ?_⟩
  obtain ⟨c, hc, hx⟩ := a.exists_mem_source x
  exact ⟨_, b.trans_mem_push l hl hG (subset_generate _ _ (mem_image_of_mem _ hc)), c, hc,
    ⟨⟨hx, ha c hc x hx⟩, by simp [hl]⟩, fun y hy => hy.1.1, fun y hy =>
      (l.right_inv (ha c hc y hy.1.1)).symm⟩

include hG' in
/-- Isomorphisms of manifolds without boundary may be read in the model of manifolds with
boundary. -/
theorem IsIsoAt.of_push {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {f : X → Y} {x : X}
    (h : (a.push l hl hG).IsIsoAt (b.push l hl hG) f x) : a.IsIsoAt b f x := by
  have hfx := h.continuousAt
  obtain ⟨e, he, e', he', hx, hm, heq⟩ := h
  obtain ⟨c, hc, hxc⟩ := a.exists_mem_source x
  obtain ⟨c', hc', hxc'⟩ := b.exists_mem_source (f x)
  have hls : ∀ v, v ∈ l.source := fun v => hl ▸ trivial
  let τ := ((c ≫ₕ l).symm ≫ₕ e) ≫ₕ (e'.symm ≫ₕ (c' ≫ₕ l))
  have hτ : τ ∈ G' := G'.trans ((a.push l hl hG).compatible _ (a.trans_mem_push l hl hG hc) e he)
    ((b.push l hl hG).compatible e' he' _ (b.trans_mem_push l hl hG hc'))
  have hy : ∀ y ∈ e.source, e'.symm (e y) = f y := fun y hy => by
    rw [← show e' (f y) = e y from heq hy, e'.left_inv (hm hy)]
  have hcl : ∀ y ∈ c.source, c.symm (l.symm (l (c y))) = y := fun y hy => by
    rw [l.left_inv (hls _), c.left_inv hy]
  have hsrc : ∀ y ∈ c.source, y ∈ e.source → f y ∈ c'.source →
      y ∈ (c ≫ₕ (l ≫ₕ (τ ≫ₕ l.symm))).source := fun y h1 h2 h3 => by
    have h4 : l (c y) ∈ (c ≫ₕ l).symm.source := (c ≫ₕ l).map_source ⟨h1, hls _⟩
    have h5 : e y ∈ e'.target := heq h2 ▸ e'.map_source (hm h2)
    have h6 : l (c y) ∈ τ.source := by
      refine ⟨⟨h4, ?_⟩, ?_⟩
      · show c.symm (l.symm (l (c y))) ∈ e.source
        rwa [hcl y h1]
      · show e (c.symm (l.symm (l (c y)))) ∈ (e'.symm ≫ₕ (c' ≫ₕ l)).source
        rw [hcl y h1]
        exact ⟨h5, by
          show e'.symm (e y) ∈ (c' ≫ₕ l).source
          rw [hy y h2]
          exact ⟨h3, hls _⟩⟩
    refine ⟨h1, hls _, h6, ?_⟩
    show l (c' _) ∈ l.target
    exact l.map_source (hls _)
  have hval : ∀ y ∈ c.source, y ∈ e.source → l.symm (τ (l (c y))) = c' (f y) := fun y h1 h2 => by
    show l.symm (l (c' (e'.symm (e (c.symm (l.symm (l (c y)))))))) = _
    rw [hcl y h1, hy y h2, l.left_inv (hls _)]
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 ((e.open_source.eventually_mem hx).and
    (hfx.eventually (c'.open_source.eventually_mem hxc')))
  refine ⟨(c ≫ₕ (l ≫ₕ (τ ≫ₕ l.symm))).restr O, a.restr_mem (a.trans_mem hc (hG' τ hτ)) hOo, c', hc',
    ?_⟩
  rw [OpenPartialHomeomorph.restr_source' _ _ hOo]
  exact ⟨⟨hsrc x hxc hx hxc', hxO⟩, fun y hy => (hO y hy.2).2, fun y hy =>
    (hval y hy.1.1 (hO y hy.2).1).symm⟩

end Push

section HalfSpace

variable {j : ℕ} {X : Type*} [TopologicalSpace X]

/-- The signed points over the interior of the half space are those that have a logarithm. -/
theorem mem_interiorChange_target : ∀ {j : ℕ} {p : SignedModel (halfSpace j)},
    (p.2 : Fin j → ℝ) ∈ interior (halfSpace j) → p ∈ (interiorChange j).target
  | 0, _, _ => trivial
  | j + 1, p, h => by
    have h' : (p.2 : Fin (j + 1) → ℝ) ∈ interior (lastIn j (Ici 0)) := h
    rw [interior_lastIn, interior_Ici] at h'
    exact h'

/-- Smooth changes of coordinates of the half space give such changes of its interior. -/
theorem interior_mem_smoothGroupoid (j : ℕ) (τ : OpenPartialHomeomorph (SignedModel (halfSpace j))
    (SignedModel (halfSpace j))) (hτ : τ ∈ smoothGroupoid (halfSpace j)) :
    interiorChange j ≫ₕ (τ ≫ₕ (interiorChange j).symm) ∈ smoothGroupoid (fullSpace j) :=
  conj_mem_smoothGroupoid (σ := 1) (l := (interiorChange j).symm)
    (isSmoothChangeAt_interiorChange_symm j) (fun p _ => isSmoothChangeAt_interiorChange j p) hτ

/-- Continuous changes of coordinates of the half space give such changes of its interior. -/
theorem interior_mem_degreeGroupoid (j : ℕ) (τ : OpenPartialHomeomorph (SignedModel (halfSpace j))
    (SignedModel (halfSpace j))) (hτ : τ ∈ degreeGroupoid (halfSpace j)) :
    interiorChange j ≫ₕ (τ ≫ₕ (interiorChange j).symm) ∈ degreeGroupoid (fullSpace j) :=
  conj_mem_degreeGroupoid (σ := 1) (l := (interiorChange j).symm)
    (isSmoothChangeAt_interiorChange_symm j) (fun p _ => isSmoothChangeAt_interiorChange j p) hτ

/-- An oriented smooth manifold with boundary that has only interior points comes from one without
boundary. -/
theorem exists_push_interiorChange_eq (a : MaximalAtlas (smoothGroupoid (halfSpace j)) X)
    (ha : ∀ x, x ∈ interiorPoints a) :
    ∃ b : MaximalAtlas (smoothGroupoid (fullSpace j)) X, b.push (interiorChange j)
      (interiorChange_source j) (Stratification.toHalf_mem_smoothGroupoid j) = a :=
  exists_push_eq _ _ (interior_mem_smoothGroupoid j) a fun _ hc x hx =>
    mem_interiorChange_target ((mem_interiorPoints_iff keepsInterior_smoothGroupoid hc hx).1 (ha x))

/-- Reading a manifold without boundary as one with boundary commutes with forgetting the smooth
structure. -/
theorem topological_push (a : MaximalAtlas (smoothGroupoid (fullSpace j)) X) :
    (a.push (interiorChange j) (interiorChange_source j)
      (Stratification.toHalf_mem_smoothGroupoid j)).topological =
    a.topological.push (interiorChange j) (interiorChange_source j)
      (Stratification.toHalf_mem_degreeGroupoid j) := ext_of_isIsoAt fun x => by
  obtain ⟨c, hc, hx⟩ := a.exists_mem_source x
  exact ⟨_, subset_topological _ (a.trans_mem_push _ _ _ hc), _,
    a.topological.trans_mem_push _ _ _ (a.subset_topological hc),
    ⟨hx, by rw [interiorChange_source]; trivial⟩, fun _ h => h, fun _ _ => rfl⟩

/-- Isotopies preserve the orientation. -/
theorem isIsoAt_topological_isotopy {M : Type*} [TopologicalSpace M] {C : Set (Fin j → ℝ)}
    (hC : C = fullSpace j ∨ C = halfSpace j) {a : MaximalAtlas (smoothGroupoid C) M}
    (ha : ∀ x, x ∈ interiorPoints a) {T : unitInterval → M → M}
    (hT : Continuous fun p : unitInterval × M => T p.1 p.2)
    (hi : ∀ s, Function.Injective (T s)) (h0 : ∀ x, T 0 x = x) (s : unitInterval) (x : M) :
    a.topological.IsIsoAt a.topological (T s) x := by
  obtain rfl | rfl := hC
  · exact a.topological.isIsoAt_isotopy hT hi h0 s x
  · obtain ⟨a, rfl⟩ := exists_push_interiorChange_eq a ha
    rw [topological_push]
    exact (a.topological.isIsoAt_isotopy hT hi h0 s x).push _ _ _

end HalfSpace

section Parts

variable {H : Type*} [TopologicalSpace H] {G : StructureGroupoid H} [ClosedUnderRestriction G]
  {X Y M N : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace M]
  [TopologicalSpace N] {a : MaximalAtlas G X} {b : MaximalAtlas G Y} {a' : MaximalAtlas G M}
  {b' : MaximalAtlas G N} {i : M → X} {k : N → Y} {f : X → Y} {g : M → N} {x : M}

/-- A map is an isomorphism exactly when its restriction to open parts is one. -/
theorem isIsoAt_iff_of_parts (hi : a'.IsIsoAt a i x) (hk : b'.IsIsoAt b k (g x))
    (hg : ContinuousAt g x) (h : ∀ᶠ y in 𝓝 x, f (i y) = k (g y)) :
    a.IsIsoAt b f (i x) ↔ a'.IsIsoAt b' g x :=
  ⟨fun hf => hk.of_comp_left ((hi.comp hf).congr (h.mono fun _ h => h.symm)) hg,
    fun hg' => hi.of_comp_right ((hg'.comp hk).congr h)⟩

end Parts

end MaximalAtlas
