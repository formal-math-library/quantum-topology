/-
Piecewise linear approximations of homeomorphisms of triangulated surfaces.
-/
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Arcs
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Discs
import Canon.Lemmas.PL.Proofs.SurfaceApproximation.Sides

/-!
# Piecewise linear approximation on a surface

A homeomorphism of triangulated surfaces, perhaps with boundary, becomes piecewise linear after a
homeomorphism that moves the points of each face a little and fixes the vertices; it keeps the edges
that have polygonal images, and the points of those on which the map is affine.  The images of the
edges are replaced by polygonal arcs near them, and small discs between these arcs replace the
images of the triangles.

## Main results

* `PL.exists_surface_approximation`
-/

open Set Metric Topology Geometry Canon
open Jordan (IsArc IsJordanCurve)
open NormalSurfaces.Conjugacy

namespace PL

/-- An injective continuous map of a compact surface to itself that keeps a closed set, which
contains the boundary, and a point of each component of the complement is onto. -/
theorem surjective_of_injective {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {g : X → X} (hg : Continuous g) (hi : Function.Injective g) {N : Set X} (hN : IsClosed N)
    (hgN : g '' N = N)
    (hch : ∀ x ∉ N, ∃ φ : OpenPartialHomeomorph X ℂ, x ∈ φ.source)
    (hv : ∀ x ∉ N, ∃ S ⊆ Nᶜ, IsPreconnected S ∧ x ∈ S ∧ ∃ v ∈ S, g v = v) :
    Function.Surjective g := by
  have hout : ∀ x, g x ∈ N ↔ x ∈ N := fun x =>
    ⟨fun h => by
      obtain ⟨y, hy, hyx⟩ := hgN.superset h
      exact hi hyx ▸ hy, fun h => hgN.subset (mem_image_of_mem g h)⟩
  let O : TopologicalSpace.Opens X := ⟨Nᶜ, hN.isOpen_compl⟩
  let G : O → O := fun x => ⟨g x, mt (hout x).1 x.2⟩
  have hch' : ∀ x : O, ∃ φ : OpenPartialHomeomorph O ℂ, x ∈ φ.source := fun x => by
    obtain ⟨φ, hφ⟩ := hch x x.2
    exact ⟨φ.subtypeRestr ⟨x⟩, by simpa using hφ⟩
  have hG := Brouwer.isOpenMap_of_continuous_of_injective rfl continuous_id Function.injective_id
    hch' hch' (g := G) ((hg.comp continuous_subtype_val).subtype_mk _)
    fun x y h => Subtype.ext (hi (congrArg Subtype.val h))
  have hr : range G = Subtype.val ⁻¹' range g := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro ⟨x, hx⟩
      exact ⟨⟨x, fun h => y.2 (hx ▸ (hout x).2 h)⟩, Subtype.ext hx⟩
  have hcl : IsClopen (range G) := ⟨hr ▸ (isCompact_range hg).isClosed.preimage
    continuous_subtype_val, hG.isOpen_range⟩
  intro x
  by_cases hx : x ∈ N
  · exact image_subset_range g N (hgN.superset hx)
  obtain ⟨S, hSN, hS, hxS, v, hvS, hgv⟩ := hv x hx
  have hS' : IsPreconnected (Subtype.val ⁻¹' S : Set O) := hS.preimage_of_isOpenMap
    Subtype.val_injective O.2.isOpenMap_subtype_val fun y hy => ⟨⟨y, hSN hy⟩, rfl⟩
  exact hr.subset (hS'.subset_isClopen hcl
    ⟨⟨v, hSN hvS⟩, hvS, ⟨v, hSN hvS⟩, Subtype.ext hgv⟩ (show (⟨x, hx⟩ : O) ∈ _ from hxS))

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : SimplicialComplex ℝ E} {L : SimplicialComplex ℝ F}

/-- The image of a triangle in a chart has small neighbourhoods that hold no further vertex and in
which Jordan curves bound discs. -/
theorem exists_chart_of_triangle (hK : K.faces.Finite) (f : K.space ≃ₜ L.space) {t : Finset E}
    (ht : t ∈ topFaces hK 2) {H : Set ℂ} (hH : Convex ℝ H) {ψ : H → K.space}
    (hψ : IsOpenEmbedding ψ)
    (htψ : ∀ x : K.space, (x : E) ∈ convexHull ℝ (t : Set E) → x ∈ range ψ) {U : Set K.space}
    (hU : IsOpen U) (htU : ∀ x : K.space, (x : E) ∈ convexHull ℝ (t : Set E) → x ∈ U) :
    ∃ V : Set F, IsOpen V ∧ (∀ x : K.space, (x : E) ∈ convexHull ℝ (t : Set E) → (f x : F) ∈ V) ∧
      (∀ x : K.space, (f x : F) ∈ V → x ∈ U) ∧
      (∀ x : K.space, {(x : E)} ∈ K.faces → (f x : F) ∈ V → (x : E) ∈ t) ∧
      ∀ J ⊆ L.space ∩ V, IsJordanCurve J → ∃ D : C((closedBall (0 : ℂ) 1), L.space),
        Function.Injective D ∧ (∀ z, (D z : F) ∈ V) ∧
        (fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ = 1} = J := by
  obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
  obtain ⟨δ, hδ, hδr, -⟩ := exists_triangle_disc (K.indep htK) h3 (K.convexHull_subset_space htK)
  let Q : Set K.space := {x | {(x : E)} ∈ K.faces ∧ (x : E) ∉ t}
  have hQ : Q.Finite := Finite.of_finite_image (f := fun x => {(x : E)})
    (hK.subset (image_subset_iff.2 fun x hx => hx.1)) fun x _ y _ h =>
      Subtype.ext (Finset.singleton_injective h)
  obtain ⟨V, hVU, hV, hδV, hVJ⟩ := exists_disc_neighbourhood hH (f.isOpenEmbedding.comp hψ)
    (δ := (f : C(K.space, L.space)).comp δ) (f.injective.comp hδ)
    (range_subset_iff.2 fun z => by
      obtain ⟨w, hw⟩ := htψ (δ z) (hδr.subset ⟨z, rfl⟩)
      exact ⟨w, congrArg f hw⟩)
    ((f.isOpenMap _ hU).inter (hQ.image f).isClosed.isOpen_compl) <| by
      refine range_subset_iff.2 fun z => ⟨mem_image_of_mem f (htU _ (hδr.subset ⟨z, rfl⟩)), ?_⟩
      rintro ⟨x, ⟨hxK, hxt⟩, hx⟩
      obtain rfl : x = δ z := f.injective hx
      exact hxt (face_subset_of_mem hxK htK (by rw [openFace_singleton]; rfl)
        (hδr.subset ⟨z, rfl⟩) (Finset.mem_singleton_self _))
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.1 hV
  refine ⟨V, hVo, fun x hx => ?_, fun x hx => ?_, fun x hx hxV => ?_, fun J hJ hJc => ?_⟩
  · obtain ⟨z, hz⟩ := hδr.superset hx
    exact hδV ⟨z, congrArg f (Subtype.ext hz)⟩
  · obtain ⟨y, hy, hyx⟩ := (hVU hx).1
    exact f.injective hyx ▸ hy
  · by_contra hxt
    exact (hVU hxV).2 ⟨x, ⟨hx, hxt⟩, rfl⟩
  · obtain ⟨γ, hγ, hi, rfl⟩ := hJc
    obtain ⟨D, hD, hDV, hDr⟩ := hVJ
      (range fun ζ => (⟨γ ζ, (hJ (mem_range_self ζ)).1⟩ : L.space))
      (range_subset_iff.2 fun ζ => (hJ (mem_range_self ζ)).2)
      ⟨_, hγ.subtype_mk _, fun a b h => hi (congrArg Subtype.val h), rfl⟩
    refine ⟨D, hD, fun z => hDV (mem_range_self z), ?_⟩
    rw [← image_image Subtype.val D, hDr, ← range_comp]
    rfl

variable [FiniteDimensional ℝ F]

/-- **Piecewise linear approximation on a surface.**  Let the triangles of a triangulated surface be
small and let the boundary lie in the edges and vertices `B`, which do not contain all vertices of a
triangle and have polygonal images under a homeomorphism `f`.  After a small homeomorphism `u` that
keeps the vertices, the edges with polygonal images and the points of the edges on which `f` is
affine, the homeomorphism `f` is piecewise linear. -/
theorem exists_surface_approximation (hK : K.faces.Finite) (hL : L.faces.Finite)
    (hM : TopManifold.IsTopologicalManifold 2 K.space) (f : K.space ≃ₜ L.space)
    (hch : ∀ t ∈ topFaces hK 2, ∃ (H : Set ℂ) (ψ : H → K.space), Convex ℝ H ∧ IsOpenEmbedding ψ ∧
      ∀ x : K.space, (x : E) ∈ convexHull ℝ (t : Set E) → x ∈ range ψ) {B : Set (Finset E)}
    (hB : ∀ e ∈ B, e ∈ K.faces ∧ e.card ≤ 2 ∧
      InSegments L ((fun x => (f x : F)) '' {x | (x : E) ∈ convexHull ℝ (e : Set E)}))
    (hBch : ∀ x : K.space, (∀ e ∈ B, (x : E) ∉ convexHull ℝ (e : Set E)) →
      ∃ φ : OpenPartialHomeomorph K.space ℂ, x ∈ φ.source)
    (hBv : ∀ t ∈ topFaces hK 2, ∃ v ∈ t, ∀ e ∈ B, v ∉ e)
    {U : Finset E → Set K.space} (hU : ∀ s ∈ K.faces, IsOpen (U s) ∧
      ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → x ∈ U s) :
    ∃ (u : K.space ≃ₜ K.space) (τ : E → F) (τ' : F → E), IsPiecewiseAffineOn τ K.space ∧
      IsPiecewiseAffineOn τ' L.space ∧ (∀ x : K.space, τ x = f (u x) ∧ τ' (f (u x)) = x) ∧
      (∀ v : K.space, {(v : E)} ∈ K.faces → u v = v) ∧
      (∀ e ∈ topFaces hK 1,
        InSegments L ((fun x => (f x : F)) '' {x | (x : E) ∈ convexHull ℝ (e : Set E)}) →
        ∀ x : K.space, (u x : E) ∈ convexHull ℝ (e : Set E) ↔ (x : E) ∈ convexHull ℝ (e : Set E)) ∧
      (∀ e ∈ topFaces hK 1, ∀ a : E →ᴬ[ℝ] F,
        (∀ x : K.space, (x : E) ∈ convexHull ℝ (e : Set E) → (f x : F) = a x) →
        ∀ x : K.space, (x : E) ∈ convexHull ℝ (e : Set E) → u x = x) ∧
      ∀ s ∈ K.faces, ∀ x : K.space, (x : E) ∈ convexHull ℝ (s : Set E) → u x ∈ U s := by
  classical
  have hN := hM.of_homeomorph f
  have htri : ∀ s ∈ K.faces, ∃ t ∈ topFaces hK 2, s ⊆ t := fun s => exists_triangle_superset hK hM
  -- the homeomorphism as a map of the surrounding space
  let f' : E → F := fun x => if h : x ∈ K.space then f ⟨x, h⟩ else 0
  have hf' : ∀ x : K.space, f' x = f x := fun x => dif_pos x.2
  have hfc : ContinuousOn f' K.space := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp f.continuous).congr fun x => (hf' x).symm)
  have hfL : MapsTo f' K.space L.space := fun x hx => by
    rw [hf' ⟨x, hx⟩]
    exact (f _).2
  have hfi : InjOn f' K.space := fun x hx y hy h => by
    rw [hf' ⟨x, hx⟩, hf' ⟨y, hy⟩] at h
    exact congrArg Subtype.val (f.injective (Subtype.ext h))
  -- small plane parts for the triangles and small open sets for the edges
  have hV : ∀ t : topFaces hK 2, ∃ V : Set F, IsOpen V ∧
      (∀ x : K.space, (x : E) ∈ convexHull ℝ (t.1 : Set E) → (f x : F) ∈ V) ∧
      (∀ x : K.space, (f x : F) ∈ V → x ∈ U t) ∧
      (∀ x : K.space, {(x : E)} ∈ K.faces → (f x : F) ∈ V → (x : E) ∈ t.1) ∧
      ∀ J ⊆ L.space ∩ V, IsJordanCurve J → ∃ D : C((closedBall (0 : ℂ) 1), L.space),
        Function.Injective D ∧ (∀ z, (D z : F) ∈ V) ∧
        (fun z => (D z : F)) '' {z | ‖(z : ℂ)‖ = 1} = J := fun t => by
    obtain ⟨H, ψ, hH, hψ, htψ⟩ := hch t t.2
    exact exists_chart_of_triangle hK f t.2 hH hψ htψ (hU t ((mem_topFaces hK).1 t.2).1).1
      (hU t ((mem_topFaces hK).1 t.2).1).2
  choose V hV htV hVU hVv hVJ using hV
  have hO : ∀ e : topFaces hK 1, ∃ O : Set F, IsOpen O ∧
      (∀ x : K.space, (x : E) ∈ convexHull ℝ (e.1 : Set E) → (f x : F) ∈ O) ∧
      (∀ x : K.space, (f x : F) ∈ O → x ∈ U e) ∧ ∀ t : topFaces hK 2, e.1 ⊆ t.1 → O ⊆ V t := by
    rintro ⟨e, he⟩
    obtain ⟨hUo, heU⟩ := hU e ((mem_topFaces hK).1 he).1
    obtain ⟨O, hO, hOe⟩ := isOpen_induced_iff.1 (f.isOpenMap _ hUo)
    refine ⟨O ∩ ⋂ t : {t : topFaces hK 2 // e ⊆ t.1}, V t.1, hO.inter
      (isOpen_iInter_of_finite fun t => hV t.1), fun x hx => ⟨?_, mem_iInter.2 fun t => ?_⟩,
      fun x hx => ?_, fun t het => inter_subset_right.trans (iInter_subset _ (⟨t, het⟩ : {t :
        topFaces hK 2 // e ⊆ t.1}))⟩
    · exact hOe.superset (mem_image_of_mem f (heU x hx))
    · exact htV t.1 x (convexHull_mono (Finset.coe_subset.2 t.2) hx)
    · obtain ⟨y, hy, hyx⟩ := hOe.subset hx.1
      exact f.injective hyx ▸ hy
  choose O hO heO hOU hOV using hO
  -- polygonal arcs for the edges
  choose a b hab heab using fun e : topFaces hK 1 =>
    Finset.card_eq_two.1 ((mem_topFaces hK).1 e.2).2
  have hcoe : ∀ e : topFaces hK 1, (e.1 : Set E) = {a e, b e} := fun e => by
    conv_lhs => rw [heab e]
    exact Finset.coe_pair
  have hseg : ∀ e : topFaces hK 1, convexHull ℝ (e.1 : Set E) = segment ℝ (a e) (b e) := fun e => by
    rw [hcoe, convexHull_pair]
  let p : topFaces hK 1 → Bool → F := fun e i => cond i (f' (b e)) (f' (a e))
  have hp : ∀ e, range (p e) = f' '' e.1 := fun e => by
    rw [hcoe, image_pair, Bool.range_eq]
    rfl
  have heK : ∀ e : topFaces hK 1, convexHull ℝ (e.1 : Set E) ⊆ K.space := fun e =>
    K.convexHull_subset_space ((mem_topFaces hK).1 e.2).1
  have hfe : ∀ e : topFaces hK 1, f' '' convexHull ℝ (e.1 : Set E) =
      (fun x => (f x : F)) '' {x | (x : E) ∈ convexHull ℝ (e.1 : Set E)} := fun e => by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, heK e hx⟩, hx, (hf' _).symm⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x, hx, hf' x⟩
  obtain ⟨A, hA, hAA⟩ := exists_polygonal_arcs hL
    (Γ := fun e : topFaces hK 1 => f' '' convexHull ℝ (e.1 : Set E)) (p := p) (O := O)
    (fun e => by
      have hs := hseg e ▸ heK e
      rw [hseg]
      exact (Jordan.isArc_segment (hab e)).image (hfc.mono hs) (hfi.mono hs))
    (fun e => image_subset_iff.2 fun x hx => hfL (heK e hx))
    (fun e e' hne => by
      rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hxy⟩
      rw [hfi (heK e' hy) (heK e hx) hxy] at hy
      exact ⟨(hp e).superset (mem_image_of_mem f' (mem_of_mem_edges hne hx hy)),
        (hp e').superset (mem_image_of_mem f' (mem_of_mem_edges hne.symm hy hx))⟩)
    hO (fun e => image_subset_iff.2 fun x hx => by
      rw [mem_preimage, hf' ⟨x, heK e hx⟩]
      exact heO e _ hx)
  let A' : Finset E → Set F := fun e => if h : e ∈ topFaces hK 1 then A ⟨e, h⟩ else ∅
  have hA' : ∀ e : topFaces hK 1, A' e = A e := fun e => dif_pos e.2
  have harc : ∀ v w, v ≠ w → {v, w} ∈ K.faces → IsArc (A' {v, w}) (f' v) (f' w) :=
    fun v w hvw h => by
    have hm : {v, w} ∈ topFaces hK 1 := (mem_topFaces hK).2 ⟨h, Finset.card_pair hvw⟩
    have h₁ := hcoe ⟨_, hm⟩
    rw [Finset.coe_pair, pair_eq_pair_iff] at h₁
    rw [hA' ⟨_, hm⟩]
    rcases h₁ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · rw [show f' v = p ⟨_, hm⟩ false from congrArg f' h₁,
        show f' w = p ⟨_, hm⟩ true from congrArg f' h₂]
      exact (hA _).1
    · rw [show f' v = p ⟨_, hm⟩ true from congrArg f' h₁,
        show f' w = p ⟨_, hm⟩ false from congrArg f' h₂]
      exact (hA _).1.symm
  have hAA' : ∀ e ∈ topFaces hK 1, ∀ e' ∈ topFaces hK 1, e ≠ e' →
      A' e ∩ A' e' ⊆ f' '' (e ∩ e') := fun e he e' he' hne => by
    rw [hA' ⟨e, he⟩, hA' ⟨e', he'⟩, hfi.image_inter ((subset_convexHull ℝ _).trans (heK ⟨e, he⟩))
      ((subset_convexHull ℝ _).trans (heK ⟨e', he'⟩)), ← hp ⟨e, he⟩, ← hp ⟨e', he'⟩]
    exact hAA _ _ fun h => hne (congrArg Subtype.val h)
  -- discs for the triangles
  have hAV : ∀ t : topFaces hK 2,
      {x | ∃ e ∈ topFaces hK 1, e ⊆ t.1 ∧ x ∈ A' e} ⊆ L.space ∩ V t := by
    rintro t x ⟨e, he, het, hx⟩
    rw [hA' ⟨e, he⟩] at hx
    have := (hA ⟨e, he⟩).2.1 hx
    exact ⟨this.1, hOV ⟨e, he⟩ t het this.2⟩
  choose D hD hDV hDr using fun t => hVJ t _ (hAV t) (isJordanCurve_sides harc hAA' t.2)
  have hAL : ∀ e ∈ topFaces hK 1, A' e ⊆ L.space := fun e he x hx => by
    rw [hA' ⟨e, he⟩] at hx
    exact ((hA ⟨e, he⟩).2.1 hx).1
  have hv : ∀ t v, {v} ∈ K.faces → f' v ∈ (range fun z => (D t z : F)) → v ∈ t.1 := by
    rintro t v hv ⟨z, hz⟩
    have hvK : v ∈ K.space := K.convexHull_subset_space hv (by simp)
    refine hVv t ⟨v, hvK⟩ hv ?_
    rw [← hf' ⟨v, hvK⟩, ← hz]
    exact hDV t z
  -- the maps of the edges
  have hφ : ∀ e : topFaces hK 1, ∃ φ : E → F,
      IsPiecewiseAffineBijOn φ (convexHull ℝ (e.1 : Set E)) (A' e) ∧ (∀ v ∈ e.1, φ v = f' v) ∧
      ∀ α : E →ᴬ[ℝ] F, EqOn f' α (convexHull ℝ (e.1 : Set E)) →
        EqOn φ f' (convexHull ℝ (e.1 : Set E)) := fun e => by
    by_cases h : ∃ α : E →ᴬ[ℝ] F, EqOn f' α (convexHull ℝ (e.1 : Set E))
    · obtain ⟨α, hα⟩ := h
      have himg : α '' convexHull ℝ (e.1 : Set E) = A' e := by
        rw [hA', ← hα.image_eq]
        refine ((hA e).2.2.2 ?_).symm
        have hs : f' '' convexHull ℝ (e.1 : Set E) = segment ℝ (α (a e)) (α (b e)) := by
          rw [hα.image_eq, hseg]
          exact image_segment ℝ (α : E →ᵃ[ℝ] F) _ _
        exact hs ▸ inSegments_segment (hs ▸ image_subset_iff.2 fun x hx => hfL (heK e hx))
      exact ⟨α, .of_affine α ⟨himg ▸ mapsTo_image _ _, fun x hx y hy hxy =>
        hfi (heK e hx) (heK e hy) (by rw [hα hx, hα hy, hxy]), himg.superset⟩,
        fun v hv => (hα (subset_convexHull ℝ _ hv)).symm, fun _ _ => hα.symm⟩
    · obtain ⟨φ, hφ, ha, hb⟩ := exists_bijOn_segment hL (hab e) (hA e).1 (hA e).2.2.1
      refine ⟨φ, by rwa [hseg, hA'], fun v hv => ?_, fun α hα => (h ⟨α, hα⟩).elim⟩
      rcases (hcoe e).subset hv with rfl | rfl
      exacts [ha, hb]
  choose φ hφ hφv hφα using hφ
  obtain ⟨τ, hτ, hτL, hτi, hτe, hτt⟩ := exists_glued_map hM hK hN hL (p := f') (A := A') (D := D)
    (fun e he => by
      rw [hA' ⟨e, he⟩]
      exact (hA _).2.2.1)
    hφ hφv hAA' (fun t => ⟨hD t, hDr t⟩)
    (fun t e he z hz =>
      notMem_arc_of_disc harc hAA' t.2 hN hAL (hD t) (hDr t) (hv t) he hz)
    (fun t s z w hz hw h => Subtype.ext (eq_of_disc_inter harc hAA' t.2 hN hAL (hD t) (hDr t) (hv t)
      s.2 (hD s) (hDr s) (hv s) hz hw h))
  have hτf : ∀ e ∈ topFaces hK 1, InSegments L ((fun x => (f x : F)) ''
      {x | (x : E) ∈ convexHull ℝ (e : Set E)}) →
      τ '' convexHull ℝ (e : Set E) = f' '' convexHull ℝ (e : Set E) := fun e he h => by
    rw [(hτe ⟨e, he⟩).image_eq, (hφ ⟨e, he⟩).bijOn.image_eq, hA' ⟨e, he⟩]
    exact (hA _).2.2.2 (hfe ⟨e, he⟩ ▸ h)
  have hτv : ∀ v, {v} ∈ K.faces → τ v = f' v := fun v hv => by
    obtain ⟨t, ht, hvt⟩ := htri _ hv
    obtain ⟨htK, h3⟩ := (mem_topFaces hK).1 ht
    obtain ⟨w, hw, hwv⟩ := Finset.exists_mem_ne (by omega : 1 < t.card) v
    have he : {v, w} ∈ topFaces hK 1 := (mem_topFaces hK).2 ⟨K.down_closed htK
      (Finset.insert_subset (Finset.singleton_subset_iff.1 hvt) (Finset.singleton_subset_iff.2 hw))
      (by simp), Finset.card_pair hwv.symm⟩
    have hv' : v ∈ ({v, w} : Finset E) := Finset.mem_insert_self v _
    rw [hτe ⟨_, he⟩ (subset_convexHull ℝ _ hv'), hφv ⟨_, he⟩ v hv']
  -- the small homeomorphism
  have : CompactSpace K.space := isCompact_iff_compactSpace.1
    (hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ)
  let u₀ : K.space → K.space := fun x => f.symm ⟨τ x, hτL x.2⟩
  have hu₀ : ∀ x, (f (u₀ x) : F) = τ x := fun x => congrArg Subtype.val (f.apply_symm_apply _)
  have hu₀c : Continuous u₀ := f.symm.continuous.comp
    ((hτ.1.comp_continuous continuous_subtype_val fun x => x.2).subtype_mk _)
  have hu₀i : Function.Injective u₀ := fun x y h => Subtype.ext
    (hτi x.2 y.2 (congrArg Subtype.val (f.symm.injective h)))
  have hu₀S : ∀ S ⊆ K.space, τ '' S = f' '' S → ∀ x : K.space, (u₀ x : E) ∈ S ↔ (x : E) ∈ S :=
    fun S hS h x => by
    constructor <;> intro hx
    · obtain ⟨y, hy, hyx⟩ := h.superset (mem_image_of_mem f' hx)
      rw [hf', hu₀] at hyx
      exact hτi (hS hy) x.2 hyx ▸ hy
    · obtain ⟨y, hy, hyx⟩ := h.subset (mem_image_of_mem τ hx)
      rw [← hu₀, ← hf'] at hyx
      exact hfi (hS hy) (u₀ x).2 hyx ▸ hy
  have hu₀v : ∀ v : K.space, {(v : E)} ∈ K.faces → u₀ v = v := fun v hv =>
    f.injective (Subtype.ext ((hu₀ v).trans ((hτv v hv).trans (hf' v))))
  have hτB : ∀ e ∈ B, τ '' convexHull ℝ (e : Set E) = f' '' convexHull ℝ (e : Set E) :=
    fun e he => by
    obtain ⟨heK, he2, hs⟩ := hB e he
    have := (K.nonempty_of_mem_faces heK).card_pos
    rcases (by omega : e.card = 1 ∨ e.card = 2) with h | h
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
      simp [hτv v heK]
    · exact hτf e ((mem_topFaces hK).2 ⟨heK, h⟩) hs
  have hBK : ∀ e ∈ B, convexHull ℝ (e : Set E) ⊆ K.space := fun e he =>
    K.convexHull_subset_space (hB e he).1
  have hsurj : Function.Surjective u₀ := by
    refine surjective_of_injective hu₀c hu₀i
      (N := {x | ∃ e ∈ B, (x : E) ∈ convexHull ℝ (e : Set E)}) ?_ ?_
      (fun x hx => hBch x fun e he h => hx ⟨e, he, h⟩) fun x hx => ?_
    · have : {x : K.space | ∃ e ∈ B, (x : E) ∈ convexHull ℝ (e : Set E)} =
          ⋃ e ∈ B, {x : K.space | (x : E) ∈ convexHull ℝ (e : Set E)} := by
        ext
        simp
      rw [this]
      exact (hK.subset fun e he => (hB e he).1).isClosed_biUnion fun e _ =>
        (e.finite_toSet.isClosed_convexHull ℝ).preimage continuous_subtype_val
    · ext y
      constructor
      · rintro ⟨x, ⟨e, he, hx⟩, rfl⟩
        exact ⟨e, he, (hu₀S _ (hBK e he) (hτB e he) x).2 hx⟩
      · rintro ⟨e, he, hy⟩
        obtain ⟨x, hx, hxy⟩ := (hτB e he).superset (mem_image_of_mem f' hy)
        refine ⟨⟨x, hBK e he hx⟩, ⟨e, he, hx⟩, f.injective (Subtype.ext ?_)⟩
        rw [hu₀, ← hf', hxy]
    · obtain ⟨s, hs, hxs⟩ := SimplicialComplex.mem_space_iff.1 x.2
      obtain ⟨t, ht, hst⟩ := htri s hs
      replace hxs := convexHull_mono (Finset.coe_subset.2 hst) hxs
      obtain ⟨v, hvt, hvB⟩ := hBv t ht
      have htK := ((mem_topFaces hK).1 ht).1
      have hvs := subset_convexHull ℝ (t : Set E) hvt
      have hvK := K.down_closed htK (Finset.singleton_subset_iff.2 hvt)
        (Finset.singleton_nonempty v)
      have hseg' := (convex_convexHull ℝ (t : Set E)).segment_subset hxs hvs
      refine ⟨Subtype.val ⁻¹' segment ℝ (x : E) v, fun y hy hyN => ?_, ?_, left_mem_segment ℝ _ _,
        ⟨v, K.convexHull_subset_space htK hvs⟩, right_mem_segment ℝ _ _, hu₀v _ hvK⟩
      · obtain ⟨e, he, hye⟩ := hyN
        have heK' := (hB e he).1
        obtain ⟨s', hs', hne, hys'⟩ := exists_mem_openFace (hseg' hy)
        have hse := face_subset_of_mem (K.down_closed htK hs' hne) heK' hys' hye
        rw [mem_preimage, ← insert_endpoints_openSegment] at hy
        rcases hy with h | h | h
        · exact hx ⟨e, he, h ▸ hye⟩
        · exact hvB e he (face_subset_of_mem hvK heK' (by rw [openFace_singleton]; rfl)
            (h ▸ hye) (Finset.mem_singleton_self v))
        · exact hx ⟨e, he, convexHull_mono (Finset.coe_subset.2 hse)
            ((isExtreme_convexHull_face (K.indep htK) hs').2 hxs hvs
              (openFace_subset_convexHull s' hys') h)⟩
      · rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
          inter_eq_right.2 (hseg'.trans (K.convexHull_subset_space htK))]
        exact (convex_segment _ _).isPreconnected
  let u : K.space ≃ₜ K.space :=
    hu₀c.homeoOfEquivCompactToT2 (f := Equiv.ofBijective u₀ ⟨hu₀i, hsurj⟩)
  have hu : ∀ x, (f (u x) : F) = τ x := hu₀
  -- the inverse
  have := hK.to_subtype
  obtain ⟨τ', hτ', hinv⟩ := Ends.exists_symm (ι := K.faces)
    (C := fun s => convexHull ℝ ((s : Finset E) : Set E)) (fun s => convex_convexHull ℝ _)
    (fun s => s.1.finite_toSet.isCompact_convexHull (𝕜 := ℝ)) (biUnion_eq_iUnion _ _)
    (⟨hτ, hτL, hτi, fun y hy => ⟨u.symm (f.symm ⟨y, hy⟩), (u.symm _).2, by
      rw [← hu, u.apply_symm_apply, f.apply_symm_apply]⟩⟩ :
        IsPiecewiseAffineBijOn τ K.space L.space)
  refine ⟨u, τ, τ', hτ, hτ'.isPiecewiseAffineOn,
    fun x => ⟨(hu x).symm, (congrArg τ' (hu x)).trans (hinv.1 x.2)⟩, hu₀v,
    fun e he h => hu₀S _ (heK ⟨e, he⟩) (hτf e he h), fun e he α hα x hx => ?_, fun s hs x hx => ?_⟩
  · refine f.injective (Subtype.ext ((hu x).trans ?_))
    rw [hτe ⟨e, he⟩ hx, hφα ⟨e, he⟩ α
      (fun y hy => (hf' ⟨y, heK ⟨e, he⟩ hy⟩).trans (hα _ hy)) hx, hf']
  · have := card_le_three hM hs
    have := (K.nonempty_of_mem_faces hs).card_pos
    rcases (by omega : s.card = 1 ∨ s.card = 2 ∨ s.card = 3) with h | h | h
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 h
      obtain rfl : (x : E) = v := by simpa using hx
      rw [show u x = x from hu₀v x hs]
      exact (hU _ hs).2 x hx
    · have hs' : s ∈ topFaces hK 1 := (mem_topFaces hK).2 ⟨hs, h⟩
      refine hOU ⟨s, hs'⟩ _ ?_
      rw [hu, hτe ⟨s, hs'⟩ hx]
      have := (hφ ⟨s, hs'⟩).bijOn.mapsTo hx
      rw [hA' ⟨s, hs'⟩] at this
      exact ((hA _).2.1 this).2
    · refine hVU ⟨s, (mem_topFaces hK).2 ⟨hs, h⟩⟩ _ ?_
      rw [hu]
      obtain ⟨z, hz⟩ := (hτt ⟨s, (mem_topFaces hK).2 ⟨hs, h⟩⟩).subset (mem_image_of_mem τ hx)
      exact hz ▸ hDV _ z

end PL
