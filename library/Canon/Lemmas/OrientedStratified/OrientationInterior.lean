/-
Isomorphisms of the strata that keep the orientation of the manifold.
-/
import Canon.Lemmas.OrientedStratified.LocalDiffeomorphism
import Canon.Lemmas.OrientedStratified.OrientationClosed
import Canon.Lemmas.OrientedStratified.TopOriented

/-!
# The orientation of the manifold and that of the top strata

The interior points at which an embedding keeps the orientation form a closed set, also for
manifolds with boundary.  So when the top strata carry the orientation of the manifold, a
homeomorphism that is an isomorphism on the strata keeps the orientation of the manifold.

## Main results

* `MaximalAtlas.isIsoAt_of_frequently_interior`
* `OrientedStratified.Stratification.isOrientedIsoAt_of_isIsoAt`
-/

open Set Filter Topology SignedModel OrientedStratified

namespace MaximalAtlas

variable {j : ℕ} {C : Set (Fin j → ℝ)} {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {a : MaximalAtlas (degreeGroupoid C) X} {b : MaximalAtlas (degreeGroupoid C) Y} {f : X → Y}
  {x : X}

/-- An oriented topological manifold with boundary that has only interior points comes from one
without boundary. -/
theorem exists_push_interiorChange_eq_of_degree (a : MaximalAtlas (degreeGroupoid (halfSpace j)) X)
    (ha : ∀ x, x ∈ interiorPoints a) :
    ∃ b : MaximalAtlas (degreeGroupoid (fullSpace j)) X, b.push (interiorChange j)
      (interiorChange_source j) (Stratification.toHalf_mem_degreeGroupoid j) = a :=
  exists_push_eq _ _ (interior_mem_degreeGroupoid j) a fun _ hc x hx =>
    mem_interiorChange_target ((mem_interiorPoints_iff keepsInterior_degreeGroupoid hc hx).1 (ha x))

private theorem isIsoAt_of_frequently_aux (hC : C = fullSpace j ∨ C = halfSpace j)
    (ha : ∀ x, x ∈ interiorPoints a) (hb : ∀ y, y ∈ interiorPoints b) (hf : Continuous f)
    (hi : f.Injective) (h : ∃ᶠ y in 𝓝 x, a.IsIsoAt b f y) : a.IsIsoAt b f x := by
  obtain rfl | rfl := hC
  · exact isIsoAt_of_frequently hf hi h
  · obtain ⟨a, rfl⟩ := exists_push_interiorChange_eq_of_degree a ha
    obtain ⟨b, rfl⟩ := exists_push_interiorChange_eq_of_degree b hb
    exact (isIsoAt_of_frequently hf hi (h.mono fun y hy =>
      hy.of_push _ _ (interior_mem_degreeGroupoid j))).push _ _ _

/-- The interior points at which an embedding keeps the orientation form a closed set. -/
theorem isIsoAt_of_frequently_interior (hC : C = fullSpace j ∨ C = halfSpace j) (hf : Continuous f)
    (hi : f.Injective) (hm : MapsTo f (interiorPoints a) (interiorPoints b))
    (hx : x ∈ interiorPoints a) (h : ∃ᶠ y in 𝓝 x, a.IsIsoAt b f y) : a.IsIsoAt b f x := by
  have ha : IsOpenEmbedding (Subtype.val : interiorPoints a → X) :=
    isOpen_interiorPoints.isOpenEmbedding_subtypeVal
  have hb : IsOpenEmbedding (Subtype.val : interiorPoints b → Y) :=
    isOpen_interiorPoints.isOpenEmbedding_subtypeVal
  let g : interiorPoints a → interiorPoints b := hm.restrict _ _ _
  have hg : Continuous g := hf.restrict hm
  have key : ∀ z : interiorPoints a, a.IsIsoAt b f z ↔
      (a.comap Subtype.val ha.isLocalHomeomorph).IsIsoAt
        (b.comap Subtype.val hb.isLocalHomeomorph) g z := fun z =>
    isIsoAt_iff_of_parts (isIsoAt_comap _ _ _ z) (isIsoAt_comap _ _ _ _) hg.continuousAt
      (Eventually.of_forall fun _ => rfl)
  refine (key ⟨x, hx⟩).2 (isIsoAt_of_frequently_aux hC (fun z => ?_) (fun z => ?_) hg
    (fun y z h => Subtype.ext (hi (congrArg Subtype.val h))) ?_)
  · exact (mem_interiorPoints_iff_of_isIsoAt keepsInterior_degreeGroupoid
      (isIsoAt_comap _ _ _ z)).1 z.2
  · exact (mem_interiorPoints_iff_of_isIsoAt keepsInterior_degreeGroupoid
      (isIsoAt_comap _ _ _ z)).1 z.2
  · rw [← ha.map_nhds_eq ⟨x, hx⟩] at h
    exact (Filter.frequently_map.1 h).mono fun z hz => (key z).1 hz

end MaximalAtlas

namespace OrientedStratified.Stratification

variable {C : ∀ j, Set (Fin j → ℝ)} {n : ℕ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {S : Stratification C n X} {S' : Stratification C n Y} {f : X → Y} {x : X}

/-- An isomorphism of the top strata keeps the orientation of the manifold. -/
theorem IsIsoAt.orientation (h : S.IsIsoAt S' f x) (hS : S.IsTopOriented) (hS' : S'.IsTopOriented)
    (hx : S.stratum n ∈ 𝓝 x) : S.orientation.IsIsoAt S'.orientation f x := by
  obtain ⟨φ, hφ, hφi⟩ := h.2 n (mem_of_mem_nhds hx)
  have hφc := hφi.continuousAt
  obtain ⟨c, hc, c', hc', hxc, hm, heq⟩ := hφi
  obtain ⟨d, hd, hxd, hdc⟩ := hS c hc _ hxc
  obtain ⟨d', hd', hxd', hdc'⟩ := hS' c' hc' _ (hm hxc)
  have h1 : ∀ᶠ y : S.stratum n in 𝓝 ⟨x, mem_of_mem_nhds hx⟩, f y ∈ d'.source ∧ d' (f y) = d y := by
    filter_upwards [hφ, hdc, hφc.eventually hdc', c.open_source.mem_nhds hxc,
      (continuous_subtype_val.continuousAt.comp hφc).eventually (d'.open_source.mem_nhds hxd')]
      with y h1 h2 h3 h4 h5
    rw [← h1, h2, h3]
    exact ⟨h5, heq h4⟩
  have h2 := (eventually_nhds_subtype_iff _ ⟨x, mem_of_mem_nhds hx⟩ fun y =>
    f y ∈ d'.source ∧ d' (f y) = d y).1 h1
  rw [nhdsWithin_eq_nhds.2 hx] at h2
  obtain ⟨O, hO, hOo, hxO⟩ := _root_.eventually_nhds_iff.1 h2
  refine ⟨d.restr O, S.orientation.restr_mem hd hOo, d', hd', ?_⟩
  rw [d.restr_source' _ hOo]
  exact ⟨⟨hxd, hxO⟩, fun y hy => (hO y hy.2).1, fun y hy => (hO y hy.2).2⟩

/-- An isomorphism of the strata keeps the orientation of the manifold at the interior points near
which there are points of top strata. -/
theorem isOrientedIsoAt_of_isIsoAt (hS : S.IsTopOriented) (hS' : S'.IsTopOriented)
    (hf : Continuous f) (hi : f.Injective) (h : ∀ x, S.IsIsoAt S' f x)
    (hm : MapsTo f S.interior S'.interior)
    (ho : ∀ x ∈ S.interior, x ∈ S.stratum n → S.stratum n ∈ 𝓝 x)
    (hx : x ∈ S.interior) (hd : x ∈ closure (S.stratum n)) : S.IsOrientedIsoAt S' f x :=
  ⟨MaximalAtlas.isIsoAt_of_frequently_interior (S.isModel.imp (congrFun · n) (congrFun · n)) hf hi
    hm hx (((mem_closure_iff_frequently.1 hd).and_eventually
      (isOpen_interiorPoints.mem_nhds hx)).mono fun y hy =>
        (h y).orientation hS hS' (ho y hy.2 hy.1)), h x⟩

end OrientedStratified.Stratification
