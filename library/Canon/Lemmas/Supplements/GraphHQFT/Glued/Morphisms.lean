/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Isomorphism
import Canon.Lemmas.FurtherTheory.GraphHQFT.MarkedSurface.Colours
import Canon.Lemmas.Supplements.GraphHQFT.Glued.Colours

/-!
# The colouring of a glued graph

A `G`-graph consists of two coloured ones, that end in the same coloured surface, and of a coupon
at every marked point of this surface.  It has a colouring that restricts to both, where the
inserted coupons have the morphisms that the surface gives.

## Main definitions

* `Supplements.GraphHQFT.markIso`: the isomorphism of the colours of two arcs that a marked point
  gives.
* `Supplements.GraphHQFT.joinIso`: the isomorphism of the bases of an inserted coupon.

## Main results

* `Supplements.GraphHQFT.exists_colouring`: the colouring.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G} {k : Type w} [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C]
  {S : BraidedGCrossed k G C}

section Natural

variable {Q : GGraph X x} (v : Precolouring S φ Q) {c : Fin Q.graph.coupons}

/-- The isomorphisms of the bases of a coupon for composite detours. -/
theorem compIso_baseIso {q q' q'' : Q.Point} {β : Q.Detour q q'} {δ : Q.Detour q' q''}
    {η : Q.Detour q q''} {γ : Q.Track q'' (.inr c)} {γ' : Q.Track q' (.inr c)}
    {γ'' : Q.Track q (.inr c)} {a b d : G} (h : a * b = d) (hβ hδ hη ha hb hd) (top : Bool) :
    S.action.compIso h (v.baseIso β γ' γ'' hβ a ha top) (v.baseIso δ γ γ' hδ b hb top) =
      v.baseIso η γ γ'' hη d hd top := by
  refine (tensorIso_transIso (S.action.mulIso h) rfl rfl rfl _ _).symm.trans
    (congrArg (tensorIso _ rfl) (funext fun i => ?_))
  exact (signedIso_transIso (S.action.mulIso h) _ _ rfl rfl rfl).symm.trans
    (congrArg (signedIso _ · rfl) (v.compIso_iso h _ _ _ _ _ _))

/-- Morphisms of a coupon for all its tracks that agree along detours. -/
def IsNatural (m : ∀ {q : Q.Point} (ρ : Q.Track q (.inr c)), v.base ρ false ⟶ v.base ρ true) :
    Prop :=
  ∀ {q q' : Q.Point} (β : Q.Detour q' q) (ρ : Q.Track q (.inr c)) (ρ' : Q.Track q' (.inr c))
    (hρ : β.trans ρ = ρ') (b : G) (hb : GGraph.elem φ β = b),
    m ρ' ≫ (v.baseIso β ρ ρ' hρ b hb true).hom =
      (v.baseIso β ρ ρ' hρ b hb false).hom ≫ (S.action.F b).map (m ρ)

/-- Morphisms of a coupon for some of its tracks that agree along detours extend to all tracks. -/
theorem exists_isNatural
    (V : ∀ {q : Q.Point} (ρ : Q.Track q (.inr c)), (v.base ρ false ⟶ v.base ρ true) → Prop)
    (hV : ∀ {q q' : Q.Point} (β : Q.Detour q' q) (ρ : Q.Track q (.inr c))
      (ρ' : Q.Track q' (.inr c)) (hρ : β.trans ρ = ρ') (b : G) (hb : GGraph.elem φ β = b) {f f'},
      V ρ f → V ρ' f' → f' ≫ (v.baseIso β ρ ρ' hρ b hb true).hom =
        (v.baseIso β ρ ρ' hρ b hb false).hom ≫ (S.action.F b).map f) :
    ∃ m : ∀ {q : Q.Point} (ρ : Q.Track q (.inr c)), v.base ρ false ⟶ v.base ρ true,
      IsNatural v m ∧ ∀ {q : Q.Point} (ρ : Q.Track q (.inr c)) f, V ρ f → m ρ = f := by
  obtain ⟨Q, rfl⟩ := Q.exists_mappedGraph
  by_cases hE : ∃ (q₀ : Q.Point) (ρ₀ : Q.Track q₀ (.inr c)) (f₀ : _), V ρ₀ f₀
  · obtain ⟨q₀, ρ₀, f₀, h₀⟩ := hE
    let E {q : Q.Point} (ρ : Q.Track q (.inr c)) :=
      v.baseIso (ρ.trans ρ₀.symm : Q.Detour q q₀) ρ₀ ρ (MappedGraph.trans_symm_trans _ _) _ rfl
    let m {q : Q.Point} (ρ : Q.Track q (.inr c)) : v.base ρ false ⟶ v.base ρ true :=
      (E ρ false).hom ≫ (S.action.F _).map f₀ ≫ (E ρ true).inv
    have hm {q : Q.Point} (ρ : Q.Track q (.inr c)) :
        m ρ ≫ (E ρ true).hom = (E ρ false).hom ≫ (S.action.F _).map f₀ := by
      simp [m]
    refine ⟨m, fun β ρ ρ' hρ b hb => ?_, fun ρ f hf => ?_⟩
    · have h : b * GGraph.elem φ (P := Q.toGGraph) (ρ.trans ρ₀.symm) =
          GGraph.elem φ (P := Q.toGGraph) (ρ'.trans ρ₀.symm) := by
        rw [MappedGraph.elem_trans_symm, MappedGraph.elem_trans_symm, ← hb,
          MappedGraph.elem_mul_quot, hρ]
      refine S.action.comp_hom_eq h (hm ρ) ?_
      rw [compIso_baseIso, compIso_baseIso]
      exact hm ρ'
    · rw [← cancel_mono (E ρ true).hom, hm]
      exact (hV _ _ _ _ _ _ h₀ hf).symm
  · refine ⟨fun _ => 0, fun β ρ ρ' hρ b hb => ?_, fun ρ f hf => (hE ⟨_, _, _, hf⟩).elim⟩
    have h := S.map_smul b (0 : k) (0 : v.base ρ false ⟶ v.base ρ true)
    rw [zero_smul, zero_smul] at h
    rw [h, Limits.zero_comp, Limits.comp_zero]

end Natural

section Part

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  (F : GGraph.IsPart g h j arc coupon) {v : Precolouring S φ Q}

section

variable {u : Precolouring S φ P} (E : Restricts v u h g arc)

/-- The isomorphism of the objects of a base of a coupon and of its image. -/
def Restricts.baseIso {q : Q.Point} {c : Fin P.graph.coupons} (γ' : Q.Track q (.inr (coupon c)))
    {p : P.Point} (γ : P.Track p (.inr c)) (a : G) (ha : GGraph.DiffersBy φ h g γ' γ a)
    (top : Bool) : v.base γ' top ≅ (S.action.F a).obj (u.base γ top) :=
  tensorIso _ (RibbonGraph.length_of_eq_map (F.legs_eq c top)) fun i => signedIso _
    (E.iso _ _ (congrArg Prod.fst (RibbonGraph.get_of_eq_map (F.legs_eq c top) i)) a
      (F.differsBy_leg ha top i))
    (by rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]; rfl)

theorem compIso_baseIso_left {q q' : Q.Point} {c : Fin P.graph.coupons} (β : Q.Detour q' q)
    (γ' : Q.Track q (.inr (coupon c))) (γ'' : Q.Track q' (.inr (coupon c))) (hγ : β.trans γ' = γ'')
    {p : P.Point} (γ : P.Track p (.inr c)) {a b d : G} (hb : GGraph.elem φ β = b) (ha hd)
    (h : b * a = d) (top : Bool) :
    S.action.compIso h (v.baseIso β γ' γ'' hγ b hb top) (E.baseIso F γ' γ a ha top) =
      E.baseIso F γ'' γ d hd top := by
  have hn := RibbonGraph.length_of_eq_map (F.legs_eq c top)
  refine (tensorIso_transIso (S.action.mulIso h) rfl hn hn _ _).symm.trans
    (congrArg (tensorIso _ hn) (funext fun i => ?_))
  have hs : (((Q.graph.legs (coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast hn)).2 != top) := by
    rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]; rfl
  exact (signedIso_transIso (S.action.mulIso h) _ _ rfl hs hs).symm.trans
    (congrArg (signedIso _ · hs) (E.iso_left _ _ _ _ _ _ _ _ _ h))

theorem compIso_baseIso_right {q : Q.Point} {c : Fin P.graph.coupons}
    (γ' : Q.Track q (.inr (coupon c))) {p p' : P.Point} (β : P.Detour p' p)
    (γ : P.Track p (.inr c)) (γ'' : P.Track p' (.inr c)) (hγ : β.trans γ = γ'') {a b d : G}
    (hb : GGraph.elem φ β = b) (ha hd) (h : a * b = d) (top : Bool) :
    S.action.compIso h (E.baseIso F γ' γ'' a ha top) (u.baseIso β γ γ'' hγ b hb top) =
      E.baseIso F γ' γ d hd top := by
  have hn := RibbonGraph.length_of_eq_map (F.legs_eq c top)
  refine (tensorIso_transIso (S.action.mulIso h) hn rfl hn _ _).symm.trans
    (congrArg (tensorIso _ hn) (funext fun i => ?_))
  have hs : (((Q.graph.legs (coupon c) top).get i).2 != top) =
      (((P.graph.legs c top).get (i.cast hn)).2 != top) := by
    rw [RibbonGraph.get_of_eq_map (F.legs_eq c top) i]; rfl
  exact (signedIso_transIso (S.action.mulIso h) _ _ hs rfl hs).symm.trans
    (congrArg (signedIso _ · hs) (E.iso_right _ _ _ _ _ _ _ _ _ h))

end

/-- **The morphism of the image of a coupon.** -/
theorem exists_isNatural_part {u : Colouring S φ P} (E : Restricts v u.toPrecolouring h g arc)
    (c : Fin P.graph.coupons) :
    ∃ m : ∀ {q : Q.Point} (ρ : Q.Track q (.inr (coupon c))), v.base ρ false ⟶ v.base ρ true,
      IsNatural v m ∧ ∀ {q : Q.Point} (γ' : Q.Track q (.inr (coupon c))) {p : P.Point}
        (γ : P.Track p (.inr c)) (a : G) (ha : GGraph.DiffersBy φ h g γ' γ a),
        m γ' ≫ (E.baseIso F γ' γ a ha true).hom =
          (E.baseIso F γ' γ a ha false).hom ≫ (S.action.F a).map (u.hom γ) := by
  refine (exists_isNatural v (c := coupon c) (fun {q} ρ f => ∃ (p : P.Point)
    (γ : P.Track p (.inr c)) (a : G) (ha : GGraph.DiffersBy φ h g ρ γ a),
      f ≫ (E.baseIso F ρ γ a ha true).hom =
        (E.baseIso F ρ γ a ha false).hom ≫ (S.action.F a).map (u.hom γ)) ?_).imp
    fun m hm => ⟨hm.1, fun γ' p γ a ha => ?_⟩
  · rintro q q' β ρ ρ' hρ b hb f f' ⟨p, γ, a, ha, hf⟩ ⟨p', γ', a', ha', hf'⟩
    have hδ : (γ'.trans γ.symm : P.Detour p' p).trans γ = γ' := by
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.trans_refl]
    have h₁ := differsBy_elem_mul ha β
    have h₂ := differsBy_mul_elem ha' _ hδ
    rw [hρ, hb] at h₁
    refine S.action.comp_hom_eq rfl hf ?_
    have h := u.hom_natural _ γ γ' hδ _ rfl
    rw [compIso_baseIso_left F E β ρ ρ' hρ γ hb ha h₁ rfl,
      compIso_baseIso_left F E β ρ ρ' hρ γ hb ha h₁ rfl,
      ← compIso_baseIso_right F E ρ' _ γ γ' hδ rfl ha' h₁ (differsBy_unique h₂ h₁),
      ← compIso_baseIso_right F E ρ' _ γ γ' hδ rfl ha' h₁ (differsBy_unique h₂ h₁)]
    exact comp_transIso_hom _ hf' h
  · rw [hm.2 γ' ((E.baseIso F γ' γ a ha false).hom ≫ (S.action.F a).map (u.hom γ) ≫
      (E.baseIso F γ' γ a ha true).inv) ⟨p, γ, a, ha, by simp⟩]
    simp

end Part

section Join

variable {M : ColouredSurface S φ} {P R : ColouredXGraph S φ} (r : M.EndIso P true)
  (s : M.EndIso R false) {a : M.marks}

/-- The isomorphism of the colours of two arcs that the marked point `a` gives. -/
def markIso {m : M.Point} (γ : M.Track m a) {p : P.Point} (γ₀ : P.Track p (.inl (r.tip a).1))
    (h₀ : MarkedSurface.MapsTrack r.toFun γ γ₀) {q : R.Point}
    (γ₁ : R.Track q (.inl (s.tip a).1)) (h₁ : MarkedSurface.MapsTrack s.toFun γ γ₁) :
    P.colouring.colour γ₀ ≅ R.colouring.colour γ₁ :=
  (r.colourIso γ γ₀ h₀).symm ≪≫ s.colourIso γ γ₁ h₁

/-- The tracks of both arcs that two tracks of the marked point give differ by detours with the same
element, and their colours are compared in the same way. -/
theorem exists_markIso_comp {m m' : M.Point} (γ : M.Track m a) (γ' : M.Track m' a) {p p' : P.Point}
    {γ₀ : P.Track p (.inl (r.tip a).1)} (h₀ : MarkedSurface.MapsTrack r.toFun γ γ₀)
    {γ₀' : P.Track p' (.inl (r.tip a).1)} (h₀' : MarkedSurface.MapsTrack r.toFun γ' γ₀')
    {q q' : R.Point} {γ₁ : R.Track q (.inl (s.tip a).1)}
    (h₁ : MarkedSurface.MapsTrack s.toFun γ γ₁) {γ₁' : R.Track q' (.inl (s.tip a).1)}
    (h₁' : MarkedSurface.MapsTrack s.toFun γ' γ₁') :
    ∃ (δ₀ : P.Detour p' p) (δ₁ : R.Detour q' q) (hδ₀ : δ₀.trans γ₀ = γ₀')
      (hδ₁ : δ₁.trans γ₁ = γ₁') (d : G) (hd₀ : GGraph.elem φ δ₀ = d) (hd₁ : GGraph.elem φ δ₁ = d),
      markIso r s γ' γ₀' h₀' γ₁' h₁' ≪≫ R.colouring.iso δ₁ γ₁ γ₁' hδ₁ d hd₁ =
        P.colouring.iso δ₀ γ₀ γ₀' hδ₀ d hd₀ ≪≫
          (S.action.F d).mapIso (markIso r s γ γ₀ h₀ γ₁ h₁) := by
  obtain rfl := γ.point_eq γ'
  obtain rfl := r.eq_point h₀
  obtain rfl := r.eq_point h₀'
  obtain rfl := s.eq_point h₁
  obtain rfl := s.eq_point h₁'
  obtain rfl := r.mapsTrack_iff.1 h₀
  obtain rfl := r.mapsTrack_iff.1 h₀'
  obtain rfl := s.mapsTrack_iff.1 h₁
  obtain rfl := s.mapsTrack_iff.1 h₁'
  have hβ := γ.comp_quot γ'
  have hδ₀ : (r.loop (γ.quot γ')).trans (r.track γ) = r.track γ' := by rw [← r.track_comp, hβ]
  have hδ₁ : (s.loop (γ.quot γ')).trans (s.track γ) = s.track γ' := by rw [← s.track_comp, hβ]
  refine ⟨_, _, hδ₀, hδ₁, _, r.elem_loop _, s.elem_loop _, ?_⟩
  have H₀ := congrArg Iso.hom (r.colourIso_comp _ _ (r.mapsLoop_iff.2 rfl) γ γ' _ _ hβ hδ₀ h₀ h₀' _
    rfl (r.elem_loop _))
  have H₁ := congrArg Iso.hom (s.colourIso_comp _ _ (s.mapsLoop_iff.2 rfl) γ γ' _ _ hβ hδ₁ h₁ h₁' _
    rfl (s.elem_loop _))
  ext
  simp only [markIso, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, Functor.map_comp,
    Category.assoc] at H₀ H₁ ⊢
  rw [H₁, Iso.inv_comp_eq, reassoc_of% H₀, ← Functor.map_comp_assoc, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

variable {Q : GGraph X x} {h : Q.mapClass.Rep} {v : Precolouring S φ Q} {g₀ : P.mapClass.Rep}
  {g₁ : R.mapClass.Rep} {arc₀ : Fin P.graph.arcs → Fin Q.graph.arcs}
  {arc₁ : Fin R.graph.arcs → Fin Q.graph.arcs}
  (E₀ : Restricts v P.colouring.toPrecolouring h g₀ arc₀)
  (E₁ : Restricts v R.colouring.toPrecolouring h g₁ arc₁)

/-- The isomorphism of the colours of two arcs of `Q` that an isomorphism of the colours of the arcs
of both parts gives. -/
def linkIso {q : Q.Point} {i₀ i₁ : Fin Q.graph.arcs} (σ₀ : Q.Track q (.inl i₀))
    (σ₁ : Q.Track q (.inl i₁)) {p : P.Point} {r₀ : Fin P.graph.arcs} (γ₀ : P.Track p (.inl r₀))
    {t : R.Point} {r₁ : Fin R.graph.arcs} (γ₁ : R.Track t (.inl r₁)) (hr₀ : i₀ = arc₀ r₀)
    (hr₁ : i₁ = arc₁ r₁) (f : P.colouring.colour γ₀ ≅ R.colouring.colour γ₁) (b : G)
    (hb₀ : GGraph.DiffersBy φ h g₀ σ₀ γ₀ b) (hb₁ : GGraph.DiffersBy φ h g₁ σ₁ γ₁ b) :
    v.colour σ₀ ≅ v.colour σ₁ :=
  E₀.iso σ₀ γ₀ hr₀ b hb₀ ≪≫ (S.action.F b).mapIso f ≪≫ (E₁.iso σ₁ γ₁ hr₁ b hb₁).symm

theorem linkIso_trans {q : Q.Point} {i₀ i₁ : Fin Q.graph.arcs} (σ₀ : Q.Track q (.inl i₀))
    (σ₁ : Q.Track q (.inl i₁)) {p : P.Point} {r₀ : Fin P.graph.arcs} (γ₀ : P.Track p (.inl r₀))
    {t : R.Point} {r₁ : Fin R.graph.arcs} (γ₁ : R.Track t (.inl r₁)) (hr₀ : i₀ = arc₀ r₀)
    (hr₁ : i₁ = arc₁ r₁) (f : P.colouring.colour γ₀ ≅ R.colouring.colour γ₁) (b : G) (hb₀ hb₁) :
    linkIso E₀ E₁ σ₀ σ₁ γ₀ γ₁ hr₀ hr₁ f b hb₀ hb₁ ≪≫ E₁.iso σ₁ γ₁ hr₁ b hb₁ =
      transIso (Functor.leftUnitor _) (F' := 𝟭 C) (E₀.iso σ₀ γ₀ hr₀ b hb₀) f := by
  rw [transIso_leftUnitor]
  ext
  simp [linkIso]

/-- These isomorphisms agree along detours. -/
theorem linkIso_comp {q q' : Q.Point} {i₀ i₁ : Fin Q.graph.arcs} (β : Q.Detour q' q)
    {σ₀ : Q.Track q (.inl i₀)} {σ₀' : Q.Track q' (.inl i₀)} (hσ₀ : β.trans σ₀ = σ₀')
    {σ₁ : Q.Track q (.inl i₁)} {σ₁' : Q.Track q' (.inl i₁)} (hσ₁ : β.trans σ₁ = σ₁') {e : G}
    (he : GGraph.elem φ β = e) {p p' : P.Point} {r₀ : Fin P.graph.arcs} {δ₀ : P.Detour p' p}
    {γ₀ : P.Track p (.inl r₀)} {γ₀' : P.Track p' (.inl r₀)} (hδ₀ : δ₀.trans γ₀ = γ₀')
    {t t' : R.Point} {r₁ : Fin R.graph.arcs} {δ₁ : R.Detour t' t} {γ₁ : R.Track t (.inl r₁)}
    {γ₁' : R.Track t' (.inl r₁)} (hδ₁ : δ₁.trans γ₁ = γ₁') {d : G} (hd₀ : GGraph.elem φ δ₀ = d)
    (hd₁ : GGraph.elem φ δ₁ = d) (hr₀ : i₀ = arc₀ r₀) (hr₁ : i₁ = arc₁ r₁)
    {f : P.colouring.colour γ₀ ≅ R.colouring.colour γ₁}
    {f' : P.colouring.colour γ₀' ≅ R.colouring.colour γ₁'}
    (hf : f' ≪≫ R.colouring.iso δ₁ γ₁ γ₁' hδ₁ d hd₁ =
      P.colouring.iso δ₀ γ₀ γ₀' hδ₀ d hd₀ ≪≫ (S.action.F d).mapIso f) {b b' : G}
    (hb₀ : GGraph.DiffersBy φ h g₀ σ₀ γ₀ b) (hb₁ : GGraph.DiffersBy φ h g₁ σ₁ γ₁ b)
    (hb₀' : GGraph.DiffersBy φ h g₀ σ₀' γ₀' b') (hb₁' : GGraph.DiffersBy φ h g₁ σ₁' γ₁' b') :
    linkIso E₀ E₁ σ₀' σ₁' γ₀' γ₁' hr₀ hr₁ f' b' hb₀' hb₁' ≪≫ v.iso β σ₁ σ₁' hσ₁ e he =
      v.iso β σ₀ σ₀' hσ₀ e he ≪≫
        (S.action.F e).mapIso (linkIso E₀ E₁ σ₀ σ₁ γ₀ γ₁ hr₀ hr₁ f b hb₀ hb₁) := by
  have h₀ : GGraph.DiffersBy φ h g₀ σ₀' γ₀ (e * b) := hσ₀ ▸ he ▸ differsBy_elem_mul hb₀ β
  have h₁ : GGraph.DiffersBy φ h g₁ σ₁' γ₁ (e * b) := hσ₁ ▸ he ▸ differsBy_elem_mul hb₁ β
  have h : b' * d = e * b := hd₀ ▸ differsBy_unique (differsBy_mul_elem hb₀' δ₀ hδ₀) h₀
  have aux {a c g : G} {Y Y' Z W : C} (h : a * c = g) (k : Y ≅ Y') (l : Y' ≅ (S.action.F a).obj Z)
      (n : Z ≅ (S.action.F c).obj W) :
      S.action.compIso h (k ≪≫ l) n = k ≪≫ S.action.compIso h l n := by
    ext
    simp [TensorCat.GroupAction.compIso, transIso]
  refine S.action.compIso_left_inj rfl (E₁.iso σ₁ γ₁ hr₁ b hb₁) ?_
  rw [aux, E₁.iso_left β σ₁ σ₁' hσ₁ γ₁ hr₁ he hb₁ h₁ rfl,
    ← E₁.iso_right σ₁' δ₁ γ₁ γ₁' hδ₁ hr₁ hd₁ hb₁' h₁ h, ← aux, linkIso_trans,
    S.action.transIso_compIso, hf, ← transIso_leftUnitor, S.action.compIso_transIso,
    E₀.iso_right σ₀' δ₀ γ₀ γ₀' hδ₀ hr₀ hd₀ hb₀' h₀ h, ← transIso_leftUnitor,
    S.action.transIso_compIso, linkIso_trans, S.action.compIso_transIso,
    E₀.iso_left β σ₀ σ₀' hσ₀ γ₀ hr₀ he hb₀ h₀ rfl]

variable {c : Fin Q.graph.coupons} (hl₀ : Q.graph.legs c false = [(arc₀ (r.tip a).1, (r.tip a).2)])
  (hl₁ : Q.graph.legs c true = [(arc₁ (s.tip a).1, (s.tip a).2)])

/-- The isomorphism of the bases of the coupon `c` that is inserted at the marked point `a`. -/
def joinIso {q : Q.Point} (ρ : Q.Track q (.inr c)) {m : M.Point} (γ : M.Track m a) {p : P.Point}
    (γ₀ : P.Track p (.inl (r.tip a).1)) (h₀ : MarkedSurface.MapsTrack r.toFun γ γ₀) {t : R.Point}
    (γ₁ : R.Track t (.inl (s.tip a).1)) (h₁ : MarkedSurface.MapsTrack s.toFun γ γ₁) (b : G)
    (hb₀ : ∀ l, GGraph.DiffersBy φ h g₀ (GGraph.leg ρ false l) γ₀ b)
    (hb₁ : ∀ l, GGraph.DiffersBy φ h g₁ (GGraph.leg ρ true l) γ₁ b) :
    v.base ρ false ≅ v.base ρ true :=
  tensorIso (𝟭 C) (by rw [hl₀, hl₁]; rfl) fun l => signedIso (𝟭 C)
    (linkIso E₀ E₁ (GGraph.leg ρ false l) (GGraph.leg ρ true _) γ₀ γ₁ (by simp [hl₀])
      (by simp [hl₁]) (markIso r s γ γ₀ h₀ γ₁ h₁) b (hb₀ l) (hb₁ _))
    (by
      have h := (r.sign_eq a).symm.trans (s.sign_eq a)
      simpa [hl₀, hl₁] using h)

/-- **The morphism of an inserted coupon.** -/
theorem exists_isNatural_join :
    ∃ f : ∀ {q : Q.Point} (ρ : Q.Track q (.inr c)), v.base ρ false ⟶ v.base ρ true,
      IsNatural v f ∧ ∀ {q : Q.Point} (ρ : Q.Track q (.inr c)) {m : M.Point} (γ : M.Track m a)
        {p : P.Point} (γ₀ : P.Track p (.inl (r.tip a).1)) h₀ {t : R.Point}
        (γ₁ : R.Track t (.inl (s.tip a).1)) h₁ (b : G) hb₀ hb₁,
        f ρ = (joinIso r s E₀ E₁ hl₀ hl₁ ρ γ γ₀ h₀ γ₁ h₁ b hb₀ hb₁).hom := by
  refine (exists_isNatural v (c := c) (fun {q} ρ f => ∃ (m : M.Point) (γ : M.Track m a)
    (p : P.Point) (γ₀ : P.Track p (.inl (r.tip a).1)) (h₀ : _) (t : R.Point)
    (γ₁ : R.Track t (.inl (s.tip a).1)) (h₁ : _) (b : G) (hb₀ : _) (hb₁ : _),
      f = (joinIso r s E₀ E₁ hl₀ hl₁ ρ γ γ₀ h₀ γ₁ h₁ b hb₀ hb₁).hom) ?_).imp
    fun f hf => ⟨hf.1, fun ρ m γ p γ₀ h₀ t γ₁ h₁ b hb₀ hb₁ =>
      hf.2 ρ _ ⟨m, γ, p, γ₀, h₀, t, γ₁, h₁, b, hb₀, hb₁, rfl⟩⟩
  rintro q q' β ρ ρ' hρ e he f f' ⟨m, γ, p, γ₀, h₀, t, γ₁, h₁, b, hb₀, hb₁, rfl⟩
    ⟨m', γ', p', γ₀', h₀', t', γ₁', h₁', b', hb₀', hb₁', rfl⟩
  obtain ⟨δ₀, δ₁, hδ₀, hδ₁, d, hd₀, hd₁, H⟩ := exists_markIso_comp r s γ γ' h₀ h₀' h₁ h₁'
  have hl : ∀ top i, β.trans (GGraph.leg ρ top i) = GGraph.leg ρ' top i := fun top i => by
    rw [← hρ, GGraph.trans_leg]
  have key : joinIso r s E₀ E₁ hl₀ hl₁ ρ' γ' γ₀' h₀' γ₁' h₁' b' hb₀' hb₁' ≪≫
      v.baseIso β ρ ρ' hρ e he true = v.baseIso β ρ ρ' hρ e he false ≪≫
        (S.action.F e).mapIso (joinIso r s E₀ E₁ hl₀ hl₁ ρ γ γ₀ h₀ γ₁ h₁ b hb₀ hb₁) := by
    refine (tensorIso_trans _ _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _)
      (funext fun l => ?_)) (tensorIso_map _ _ _ _ _).symm)
    refine (signedIso_trans _ _ _ _ _).trans (Eq.trans (congrArg (signedIso _ · _) ?_)
      (signedIso_map _ _ _ _ _).symm)
    exact linkIso_comp E₀ E₁ β (hl _ _) (hl _ _) he hδ₀ hδ₁ hd₀ hd₁ _ _ H (hb₀ _) (hb₁ _)
      (hb₀' _) (hb₁' _)
  exact congrArg Iso.hom key

end Join

section Iso

variable {P Q : GGraph X x} {g : P.mapClass.Rep} {h : Q.mapClass.Rep} {j : P.space.W → Q.space.W}
  {arc : Fin P.graph.arcs → Fin Q.graph.arcs} {coupon : Fin P.graph.coupons → Fin Q.graph.coupons}
  {u : Colouring S φ P} {v : Colouring S φ Q}

/-- An isomorphism of colourings is one of the colours of the arcs. -/
def ofColouringIso {F : GGraph.IsPart g h j arc coupon} (E : F.ColouringIso u v) :
    Restricts v.toPrecolouring u.toPrecolouring h g arc where
  iso := E.iso
  iso_left β γ' γ'' hγ p r γ hr a b c hb ha hc h := by
    subst h
    rw [S.action.compIso_rfl]
    exact (E.iso_detour β γ' γ'' hγ γ hr a b hb ha hc).symm
  iso_right γ' p p' r β γ γ'' hγ hr a b c hb ha hc h := by
    subst h
    rw [S.action.compIso_rfl]
    exact (E.iso_detour' γ' β γ γ'' hγ hr a b hb ha hc).symm

/-- An isomorphism of the colours of the arcs that carries the morphisms of the coupons to those of
their images is one of colourings. -/
def Restricts.colouringIso (E : Restricts v.toPrecolouring u.toPrecolouring h g arc)
    (F : GGraph.IsPart g h j arc coupon) (H : ∀ {q : Q.Point} {c : Fin P.graph.coupons}
      (γ' : Q.Track q (.inr (coupon c))) {p : P.Point} (γ : P.Track p (.inr c)) (a : G)
      (ha : GGraph.DiffersBy φ h g γ' γ a), v.hom γ' ≫ (E.baseIso F γ' γ a ha true).hom =
        (E.baseIso F γ' γ a ha false).hom ≫ (S.action.F a).map (u.hom γ)) :
    F.ColouringIso u v where
  iso := E.iso
  iso_detour β γ' γ'' hγ p r γ hr a b hb ha hba := by
    rw [← S.action.compIso_rfl]
    exact (E.iso_left β γ' γ'' hγ γ hr hb ha hba rfl).symm
  iso_detour' γ' p p' r β γ γ'' hγ hr a b hb ha hab := by
    rw [← S.action.compIso_rfl]
    exact (E.iso_right γ' β γ γ'' hγ hr hb ha hab rfl).symm
  hom_comp γ' γ a ha := H γ' γ a ha

end Iso

/-- **The colouring of a glued graph.**  A `G`-graph `Q` consists of two coloured ones, `P` and `R`,
that both end in the coloured surface `M`, and of a coupon at every marked point of `M`.  It has a
colouring that restricts to those of `P` and `R`, in which the coupon at a marked point has the
morphism that `M` gives. -/
theorem exists_colouring {M : ColouredSurface S φ} {P R : ColouredXGraph S φ} (r : M.EndIso P true)
    (s : M.EndIso R false) {Q : GGraph X x} {h : Q.mapClass.Rep} {g₀ : P.mapClass.Rep}
    {g₁ : R.mapClass.Rep} {j₀ : P.space.W → Q.space.W} {j₁ : R.space.W → Q.space.W}
    {arc₀ : Fin P.graph.arcs → Fin Q.graph.arcs} {arc₁ : Fin R.graph.arcs → Fin Q.graph.arcs}
    {coupon₀ : Fin P.graph.coupons → Fin Q.graph.coupons}
    {coupon₁ : Fin R.graph.coupons → Fin Q.graph.coupons} {join : M.marks → Fin Q.graph.coupons}
    (F₀ : GGraph.IsPart g₀ h j₀ arc₀ coupon₀) (F₁ : GGraph.IsPart g₁ h j₁ arc₁ coupon₁)
    (hl₀ : ∀ a, Q.graph.legs (join a) false = [(arc₀ (r.tip a).1, (r.tip a).2)])
    (hl₁ : ∀ a, Q.graph.legs (join a) true = [(arc₁ (s.tip a).1, (s.tip a).2)])
    (ha : Function.Bijective (Sum.elim arc₀ arc₁))
    (hc : Function.Bijective (Sum.elim join (Sum.elim coupon₀ coupon₁))) :
    ∃ (u : Colouring S φ Q) (E₀ : F₀.ColouringIso P.colouring u)
      (E₁ : F₁.ColouringIso R.colouring u), ∀ (a : M.marks) {q : Q.Point}
        (ρ : Q.Track q (.inr (join a))) {m : M.Point} (γ : M.Track m a) {p : P.Point}
        (γ₀ : P.Track p (.inl (r.tip a).1)) h₀ {t : R.Point} (γ₁ : R.Track t (.inl (s.tip a).1)) h₁
        (b : G) hb₀ hb₁, u.hom ρ = (joinIso r s (ofColouringIso E₀) (ofColouringIso E₁) (hl₀ a)
          (hl₁ a) ρ γ γ₀ h₀ γ₁ h₁ b hb₀ hb₁).hom := by
  obtain ⟨v, ⟨E₀⟩, ⟨E₁⟩⟩ := exists_restricts (P := (P.withMap g₀).toMappedGraph)
    (R := (R.withMap g₁).toMappedGraph) (Q := ⟨Q, h.1.1, h.1.2, h.2⟩) F₀ F₁ ha
    P.colouring.toPrecolouring R.colouring.toPrecolouring
  choose f hf hf' using fun a => exists_isNatural_join r s E₀ E₁ (hl₀ a) (hl₁ a)
  choose f₀ hf₀ hf₀' using exists_isNatural_part F₀ E₀
  choose f₁ hf₁ hf₁' using exists_isNatural_part F₁ E₁
  let B (c : Fin Q.graph.coupons) : Type _ := {m : ∀ (q : Q.Point) (ρ : Q.Track q (.inr c)),
    v.base ρ false ⟶ v.base ρ true // IsNatural v (m _)}
  let e := Equiv.ofBijective _ hc
  let D : ∀ c, B c := Equiv.piCongrLeft B e fun
    | .inl a => ⟨fun _ => f a, hf a⟩
    | .inr (.inl c) => ⟨fun _ => f₀ c, hf₀ c⟩
    | .inr (.inr c) => ⟨fun _ => f₁ c, hf₁ c⟩
  have hD (a) : D (join a) = ⟨fun _ => f a, hf a⟩ :=
    Equiv.piCongrLeft_apply_apply B e _ (.inl a)
  have hD₀ (c) : D (coupon₀ c) = ⟨fun _ => f₀ c, hf₀ c⟩ :=
    Equiv.piCongrLeft_apply_apply B e _ (.inr (.inl c))
  have hD₁ (c) : D (coupon₁ c) = ⟨fun _ => f₁ c, hf₁ c⟩ :=
    Equiv.piCongrLeft_apply_apply B e _ (.inr (.inr c))
  let u : Colouring S φ Q := {
    toPrecolouring := v
    hom := (D _).1 _
    hom_natural := (D _).2 }
  refine ⟨u, E₀.colouringIso F₀ fun {q c} γ' p γ a ha => ?_,
    E₁.colouringIso F₁ fun {q c} γ' p γ a ha => ?_,
    fun a q ρ m γ p γ₀ h₀ t γ₁ h₁ b hb₀ hb₁ => ?_⟩
  · change (D (coupon₀ c)).1 _ γ' ≫ _ = _
    rw [hD₀]
    exact hf₀' c γ' γ a ha
  · change (D (coupon₁ c)).1 _ γ' ≫ _ = _
    rw [hD₁]
    exact hf₁' c γ' γ a ha
  · change (D (join a)).1 _ ρ = _
    rw [hD]
    exact hf' a ρ γ γ₀ h₀ γ₁ h₁ b hb₀ hb₁

end Supplements.GraphHQFT
