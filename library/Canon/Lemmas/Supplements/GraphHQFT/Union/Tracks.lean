/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.Supplements.GraphHQFT.Unique.Colours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Components.Ends
import Canon.Lemmas.FurtherNotions.LensSkein.GlueAlong

/-!
# Tracks on components

Let a coloured `G`-graph be a part of another one on some components, and let a surface be a part of
an end of the larger one.  Tracks of its marked points are carried to tracks of the arcs there, with
isomorphisms of their colours.

## Main definitions

* `Supplements.GraphHQFT.embeddingOfPart`: a part on some components is embedded.
* `Supplements.GraphHQFT.endIso`: the isomorphism of the colours of a marked point and of the arc
  there.

## Main results

* `Supplements.GraphHQFT.exists_arrival`: tracks of a marked point are images of tracks.
* `Supplements.GraphHQFT.endIso_comp`: these isomorphisms agree with those for loops.
-/

open Set Function Filter Topology HQFT RibbonGraphB CategoryTheory MonoidalCategory TensorCat
open scoped Manifold ContDiff unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT
open FieldTheoryResults.SurgeryHQFT (box)

/-- A path that meets some components is the image of a path in them. -/
theorem exists_lift {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {f : Y → Z}
    (hf : IsEmbedding f) (hr : IsClopen (range f)) (γ : C(I, Z)) {t : I} (h : γ t ∈ range f) :
    ∃ δ : C(I, Y), ∀ s, f (δ s) = γ s := by
  have hγ : ∀ s, γ s ∈ range f := fun s =>
    (isPreconnected_range γ.continuous).subset_isClopen hr ⟨γ t, ⟨t, rfl⟩, h⟩ ⟨s, rfl⟩
  choose δ hδ using hγ
  exact ⟨⟨δ, hf.continuous_iff.2 ((funext hδ : f ∘ δ = γ) ▸ γ.continuous)⟩, hδ⟩

variable {X : Type v'} [TopologicalSpace X] {x : X}

section Surface

variable {M N : MarkedSurface X x} {U : Set N.M} (f : M.IsoOnto N U)

/-- Points approach a marked point if their images do so. -/
theorem tendsto_approach_of_comp {a : M.marks} {β : Type*} {l : Filter β} {u : β → M.M}
    (h : Tendsto (f.toFun ∘ u) l (approach (f.mark a : N.M) (N.direction (f.mark a)))) :
    Tendsto u l (approach (a : M.M) (M.direction a)) := by
  have : Nonempty M.M := ⟨a⟩
  have hi := leftInverse_invFun f.injective
  have hd : MDifferentiableAt (𝓡 2) (𝓡 2) (invFun f.toFun) (f.toFun a) :=
    (FurtherNotions.contMDiffAt_invFun_of_isLocalDiffeomorphAt f.injective
      (f.isLocalDiffeomorph a)).mdifferentiableAt (by simp)
  let v : EuclideanSpace ℝ (Fin 2) := (M.direction a).someVector
  let A : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) f.toFun (a : M.M)
  let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    mfderiv (𝓡 2) (𝓡 2) (invFun f.toFun) (f.toFun a)
  have hBA : B (A v) = v := by
    have h := mfderiv_comp (a : M.M) hd (f.isLocalDiffeomorph.mdifferentiable (by simp) (a : M.M))
    rw [invFun_comp f.injective, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  obtain ⟨r, hr, e⟩ := (f.direction_eq a).exists_pos_left (f.mfderiv_ne_zero a)
    (N.direction (f.mark a)).someVector_ne_zero
  have hB : r • v = B (N.direction (f.mark a)).someVector := by
    rw [← hBA, ← map_smul]
    exact congrArg B e
  have key : ∀ b, b = (a : M.M) → Tendsto (invFun f.toFun)
      (approach (f.toFun a) (N.direction (f.mark a)))
      (approach b (show Module.Ray ℝ (EuclideanSpace ℝ (Fin 2)) from M.direction a)) →
        Tendsto u l (approach (a : M.M) (M.direction a)) := by
    rintro _ rfl h'
    exact (h'.comp h).congr fun b => hi (u b)
  refine key _ (hi a) (tendsto_approach hd ?_ ?_)
  · exact fun h₀ => (smul_ne_zero hr.ne' (M.direction a).someVector_ne_zero) (hB.trans h₀)
  · exact .inr (.inr ⟨1, r, one_pos, hr, (one_smul ℝ _).trans hB.symm⟩)

/-- A path that arrives in a marked point of a part is the image of such a path. -/
theorem exists_arrival {a : M.marks} {p : N.Point} (γ : N.Arrival p (f.mark a)) :
    ∃ (q : M.Point) (δ : M.Arrival q a), ∀ t, f.toFun (δ.1 t) = γ.1 t := by
  have hf : IsOpenEmbedding f.toFun := .of_continuous_injective_isOpenMap
    f.isLocalDiffeomorph.contMDiff.continuous f.injective f.isLocalDiffeomorph.isOpenMap
  obtain ⟨δ, hδ⟩ := exists_lift hf.isEmbedding ⟨(isCompact_range hf.continuous).isClosed,
    hf.isOpen_range⟩ (γ.1 : C(I, N.M)) (t := 1) ⟨a, γ.1.target.symm⟩
  have h₀ : f.toFun (δ 0) = p.1 := (hδ 0).trans γ.1.source
  let q : M.Point := ⟨⟨δ 0, fun h => p.1.2 (h₀ ▸ (f.mem_marks _).2 h)⟩,
    (f.mem_basepoints _).1 (mem_of_eq_of_mem h₀ p.2)⟩
  exact ⟨q, ⟨⟨δ, rfl, f.injective ((hδ 1).trans γ.1.target)⟩,
    fun t ht h => γ.2.1 t ht (hδ t ▸ (f.mem_marks _).2 h),
    tendsto_approach_of_comp f (γ.2.2.congr fun t => (hδ t).symm)⟩, hδ⟩

end Surface

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

section Part

variable {P Q : ColouredXGraph S φ} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  (F : P.Part Q h j) (hj : IsInclusion j)

/-- A part on some components is embedded: no arc is shortened. -/
def embeddingOfPart : (P.withMap F.map).Embedding (Q.withMap h) j where
  isClosedEmbedding := F.isClosedEmbedding
  contMDiff := F.contMDiff
  isPreserving := F.isPreserving
  arc := F.arc
  coupon := F.coupon
  legs_eq := F.isPart.legs_eq
  arc_eq r p hp := by
    obtain ⟨t, -, e, rfl | ⟨e', h, h', -⟩⟩ := F.isPart.2.2.1 r p hp
    exacts [e, ((𝓡∂ (2 + 1)).disjoint_interior_boundary.ne_of_mem h'
      ((hj.mem_boundary_iff _).2 h) rfl).elim]
  coupon_eq c p hp := F.isPart.2.1 c hp
  map_eq := F.isPart.2.2.2
  iso := F.colourIso
  iso_left := F.colourIso_detour
  iso_right := F.colourIso_detour'
  hom_natural := F.hom_eq

variable {M N : ColouredSurface S φ} {U : Set N.M} (e : M.IsoOnto N U) {o : Bool}
  (r : M.EndIso P o) {s : N.M → Q.space.W} (hs : ∀ m, s (e.toFun m) = j (r.toFun m))

include hj hs in
/-- A track of a marked point in a part of an end determines a track of the arc that differs from
those of the part as the tracks of the marked point do. -/
theorem differsBy_of_partTrack {p : N.Point} {a : M.marks} {γ : N.Track p (e.mark a)} {q : Q.Point}
    {b : Fin Q.graph.arcs} (hb : b = F.arc (r.tip a).1) {τ : Q.Track q (.inl b)}
    (H : MarkedSurface.MapsTrack s γ τ) {p₀ : M.Point} (t : M.Track p₀ a) :
    GGraph.DiffersBy φ h F.map τ (r.track t) (MarkedSurface.elem φ ((e.track t).quot γ)) := by
  subst hb
  obtain ⟨δ, δ', T, hT, rfl, rfl, h₁, h₂⟩ := H
  obtain ⟨p₁, δ₀, hδ₀⟩ := exists_arrival e.toMarkedIso δ
  obtain rfl := t.point_eq δ₀.track
  obtain rfl : p = e.point p₀ := Subtype.ext (Subtype.ext
    (δ.1.source.symm.trans ((hδ₀ 0).symm.trans (congrArg e.toFun δ₀.1.source))))
  obtain rfl : e.arrival δ₀ = δ := Subtype.ext (Path.ext (funext hδ₀))
  let E := embeddingOfPart F hj
  have h₀ : (δ' 0 : Q.space.W) = j (r.toFun p₀.1) := (h₁ 0 bot_le).trans
    ((hs _).trans (congrArg (fun m => j (r.toFun m)) δ₀.1.source))
  obtain ⟨ε, hε⟩ := exists_lift hj.isOpenEmbedding.isEmbedding hj.isClopen_range
    ⟨fun u => (δ' u : Q.space.W), by fun_prop⟩ (t := 0) ⟨_, h₀.symm⟩
  have hn : ∀ u, ε u ∈ P.graph.supportᶜ := fun u hu =>
    (δ' u).2 (mem_of_eq_of_mem (hε u).symm (E.mem_support hu))
  let ε' : Path (r.point p₀).1 (P.graph.copy (.inl (r.tip a).1)) :=
    ⟨⟨fun u => ⟨ε u, hn u⟩, by fun_prop⟩, Subtype.ext (hj.injective ((hε 0).trans h₀)),
      Subtype.ext (hj.injective ((hε 1).trans ((congrArg Subtype.val δ'.target).trans
        (E.copyPoint_eq (.inl _) _))))⟩
  have ha : ∀ w, j w ∈ Q.graph.above (.inl (F.arc (r.tip a).1)) →
      w ∈ P.graph.above (.inl (r.tip a).1) := fun w ⟨p, hp, h⟩ =>
    ⟨p, hp, hj.injective ((E.arc_eq _ _ hp.1).symm.trans h)⟩
  have h₃ : r.track δ₀.track = .mk ε' := r.mapsTrack_iff.1 ⟨δ₀, ε', T, hT, rfl, rfl,
    fun u hu => hj.injective ((hε u).trans ((h₁ u hu).trans (hs _))), fun u hu =>
      ⟨ha _ (mem_of_eq_of_mem (hε u) (h₂ u hu).1),
        fun hu' => ha _ (mem_of_eq_of_mem (hs _).symm ((h₂ u hu).2 hu'))⟩⟩
  have h₄ : GGraph.DiffersBy φ h F.map (.mk δ') (r.track δ₀.track) 1 :=
    h₃ ▸ GGraph.differsBy_one fun u => F.isPart.2.2.2 _ _ (hε u).symm
  have h₅ := differsBy_mul_elem h₄ (r.loop (t.quot δ₀.track))
    (by rw [← r.track_comp, MarkedSurface.Track.comp_quot])
  rwa [one_mul, r.elem_loop, ← e.elem_quot_track] at h₅

variable {p : N.Point} {a : M.marks} {γ γ' : N.Track p (e.mark a)} {q : Q.Point}
  {b : Fin Q.graph.arcs} (hb : b = F.arc (r.tip a).1) {τ τ' : Q.Track q (.inl b)}
  (H : MarkedSurface.MapsTrack s γ τ) (H' : MarkedSurface.MapsTrack s γ' τ') {p₀ : M.Point}
  (t : M.Track p₀ a)

/-- The isomorphism of the colours of a marked point in a part of an end and of the arc there that
is given by those along a track of the part. -/
def endIso : N.colour γ ≅ Q.colouring.colour τ :=
  N.frame (e.track t) γ _ rfl ≪≫ (S.action.F _).mapIso ((e.colourIso t _ rfl).symm ≪≫
    r.colourIso t (r.track t) (r.mapsTrack_iff.2 rfl)) ≪≫
      (F.colourIso τ (r.track t) hb _ (differsBy_of_partTrack F hj e r hs hb H t)).symm

/-- These isomorphisms agree with those for loops. -/
theorem endIso_comp (β : N.Loop p) (β' : Q.Detour q q) (hγ : γ.comp β = γ')
    (hτ : β'.trans τ = τ') (c : G) (hc : MarkedSurface.elem φ β = c) (hc' : GGraph.elem φ β' = c) :
    endIso F hj e r hs hb H' t ≪≫ Q.colouring.iso β' τ τ' hτ c hc' =
      N.iso β γ γ' hγ c hc ≪≫ (S.action.F c).mapIso (endIso F hj e r hs hb H t) := by
  have hd : c * MarkedSurface.elem φ ((e.track t).quot γ) =
      MarkedSurface.elem φ ((e.track t).quot γ') := by
    rw [← hc, ← MarkedSurface.elem_trans, ← MarkedSurface.Track.quot_comp, hγ]
  ext
  refine S.action.comp_hom_eq hd (g := N.frame (e.track t) γ _ rfl)
    (g' := F.colourIso τ (r.track t) hb _ (differsBy_of_partTrack F hj e r hs hb H t))
    (m := ((e.colourIso t _ rfl).symm ≪≫ r.colourIso t (r.track t) (r.mapsTrack_iff.2 rfl)).hom)
    (by simp [endIso]) ?_
  have h : S.action.compIso hd (Q.colouring.iso β' τ τ' hτ c hc')
      (F.colourIso τ (r.track t) hb _ (differsBy_of_partTrack F hj e r hs hb H t)) =
        F.colourIso τ' (r.track t) hb _ (differsBy_of_partTrack F hj e r hs hb H' t) :=
    (embeddingOfPart F hj).compIso_iso_left β' τ τ' hτ (r.track t) hb hd hc' _ _
  rw [N.compIso_frame _ _ _ _ hγ _ _ _ hc rfl rfl hd, h]
  simp [endIso]

/-- They are given by those of the part. -/
theorem colourIso_endIso {m : M.Point} (γ₀ : M.Track m a)
    (H : MarkedSurface.MapsTrack s (e.track γ₀) τ)
    (h₁ : GGraph.DiffersBy φ h F.map τ (r.track γ₀) 1) :
    e.colourIso γ₀ _ rfl ≪≫ endIso F hj e r hs hb H t =
      r.colourIso γ₀ (r.track γ₀) (r.mapsTrack_iff.2 rfl) ≪≫
        (F.colourIso τ (r.track γ₀) hb 1 h₁ ≪≫ S.action.unitIso.app _).symm := by
  obtain rfl := t.point_eq γ₀
  have hl : (r.loop (t.quot γ₀)).trans (r.track t) = r.track γ₀ := by
    rw [← r.track_comp, MarkedSurface.Track.comp_quot]
  have key : ∀ c (hc : MarkedSurface.elem φ (t.quot γ₀) = c)
      (hc' : MarkedSurface.elem φ ((e.track t).quot (e.track γ₀)) = c) (h₂),
      e.colourIso γ₀ _ rfl ≪≫ N.frame (e.track t) (e.track γ₀) c hc' ≪≫ (S.action.F c).mapIso
        ((e.colourIso t _ rfl).symm ≪≫ r.colourIso t (r.track t) (r.mapsTrack_iff.2 rfl)) ≪≫
          (F.colourIso τ (r.track t) hb c h₂).symm =
      r.colourIso γ₀ (r.track γ₀) (r.mapsTrack_iff.2 rfl) ≪≫
        (F.colourIso τ (r.track γ₀) hb 1 h₁ ≪≫ S.action.unitIso.app _).symm := by
    rintro _ rfl hc' h₂
    have h₃ := r.colourIso_comp (t.quot γ₀) (r.loop (t.quot γ₀)) (r.mapsLoop_iff.2 rfl) t γ₀
      (r.track t) (r.track γ₀) (t.comp_quot γ₀) hl (r.mapsTrack_iff.2 rfl) (r.mapsTrack_iff.2 rfl) _
      rfl (r.elem_loop _)
    have h₄ : S.action.compIso (one_mul _) (F.colourIso τ (r.track γ₀) hb 1 h₁)
        (P.colouring.iso (r.loop (t.quot γ₀)) (r.track t) (r.track γ₀) hl _ (r.elem_loop _)) =
          F.colourIso τ (r.track t) hb _ h₂ :=
      (embeddingOfPart F hj).compIso_iso_right τ (r.loop (t.quot γ₀)) (r.track t) (r.track γ₀) hl hb
        (one_mul _) _ _ _
    rw [S.action.one_compIso] at h₄
    have h₅ : (M.frame t γ₀ _ rfl).hom ≫ (S.action.F _).map (r.colourIso t _ _).hom =
        (r.colourIso γ₀ _ _).hom ≫ (P.colouring.iso _ _ _ hl _ _).hom := (congrArg Iso.hom h₃).symm
    rw [e.colourIso_eq t γ₀ _ rfl, ← h₄]
    ext
    simp [reassoc_of% h₅]
  exact key _ (e.elem_quot_track φ t γ₀).symm rfl _

end Part

end Supplements.GraphHQFT

end
