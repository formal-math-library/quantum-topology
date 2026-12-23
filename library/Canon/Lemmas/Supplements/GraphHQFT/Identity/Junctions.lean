/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.InsertedPlace
import Canon.Lemmas.Supplements.GraphHQFT.Identity.CylinderPart
import Canon.Lemmas.FurtherTheorems.GraphHQFT.SignedIso

/-!
# Coupons between the parts of a coloured cobordism

Two parts of a coloured `G`-cobordism with inserted coupons meet in a coloured surface.  The coupon
that is inserted at a marked point has the identity as its morphism, so that it is the coupon
between the two parts.

## Main definitions

* `FurtherTheory.GraphHQFT.Precolouring.Over.Matches`: an end of a part is one of the cobordism.
* `FurtherTheory.GraphHQFT.ColouredCobordism.Refined.junction`: the coupon between two parts.

## Main results

* `FurtherTheory.GraphHQFT.Precolouring.Over.Matches.exists_eq`: the colours at a coupon agree.
* `FurtherTheory.GraphHQFT.Precolouring.Over.Matches.carries`: the other ends are carried along.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT RibbonGraphB
open scoped Manifold ContDiff

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}

/-- Tracks that pairwise are the same have the same isomorphisms of their colours. -/
theorem Precolouring.exists_betweenTracks_eq_eqToIso {P : GGraph X x} (u : Precolouring S φ P)
    (g : P.mapClass.Rep) {q p p' : P.Point} {r₁ r₂ r r' : Fin P.graph.arcs}
    {δ : P.Track q (.inl r₁)} {δ' : P.Track q (.inl r₂)} {τ : P.Track p (.inl r)}
    {τ' : P.Track p' (.inl r')} (hr : r₁ = r₂) (hδ : δ ≍ δ') (hr' : r = r') (hp : p = p')
    (hτ : τ ≍ τ') (h₁ : r₁ = r) (h₂ : r₂ = r') {b : G} (hb hb') (e) : ∃ e',
      u.betweenTracks g δ τ h₁ b hb ≪≫ (S.action.F b).mapIso (eqToIso e) ≪≫
        (u.betweenTracks g δ' τ' h₂ b hb').symm = eqToIso e' := by
  subst hr hr' hp
  obtain rfl := eq_of_heq hδ
  obtain rfl := eq_of_heq hτ
  refine ⟨rfl, ?_⟩
  ext
  simp

variable [RightRigidCategory C]

theorem trans_mapIso_trans {C : Type u} [Category.{v} C] {F : C ⥤ C} {U V A A' B B' D : C}
    (α : U ≅ F.obj A) (β : V ≅ F.obj A') (θ : B ≅ A) (θ' : B' ≅ A') {s : D ≅ B} {s' : D ≅ B'}
    {E : C} (e : A = E) (e' : A' = E) (h : s ≪≫ θ ≪≫ eqToIso e = s' ≪≫ θ' ≪≫ eqToIso e') :
    (α ≪≫ F.mapIso θ.symm) ≪≫ F.mapIso (s.symm ≪≫ s') ≪≫ (β ≪≫ F.mapIso θ'.symm).symm =
      α ≪≫ F.mapIso (eqToIso (e.trans e'.symm)) ≪≫ β.symm := by
  subst e e'
  replace h : s ≪≫ θ = s' ≪≫ θ' := by simpa using h
  obtain rfl : s' = s ≪≫ θ ≪≫ θ'.symm := by
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, Iso.self_symm_id, Iso.trans_refl]
  ext
  simp

namespace Precolouring.Over

variable {M : ColouredSurface S φ} {P R R' : ColouredXGraph S φ}
  {E : GGraph.TrackMap φ R.toXGraph P.toXGraph} {E' : GGraph.TrackMap φ R'.toXGraph P.toXGraph}
  (Θ : R.colouring.toPrecolouring.Over P.colouring.toPrecolouring E)
  (Θ' : R'.colouring.toPrecolouring.Over P.colouring.toPrecolouring E') {o o' : Bool}

/-- The isomorphism of the colours that the element `1` gives. -/
theorem exists_partIso_one {Q : GGraph X x} {D : GGraph.TrackMap φ Q P.toXGraph}
    (g : P.mapClass.Rep) {q : Q.Point} {b' : Fin Q.graph.arcs} {γ' : Q.Track q (.inl b')}
    {p : R.Point} {b : Fin R.graph.arcs} {γ : R.Track p (.inl b)} (hb : D.arc b' = E.arc b)
    (hp : D.point q = E.point p) (hγ : D.track γ' ≍ E.track γ) (ha) :
    ∃ e, Θ.partIso (D := D) g γ' γ hb 1 ha ≪≫ S.action.unitIso.app _ =
      eqToIso e ≪≫ (Θ.iso γ).symm := by
  have key : ∀ {q₀ p₀ : P.Point} {r₁ r₂ : Fin P.graph.arcs} {δ : P.Track q₀ (.inl r₁)}
      {δ' : P.Track p₀ (.inl r₂)} (hr : r₁ = r₂) (_ : q₀ = p₀) (_ : δ ≍ δ') {A : C}
      (θ : A ≅ P.colouring.colour δ') (ha), ∃ e, (P.colouring.betweenTracks g δ δ' hr 1 ha ≪≫
        (S.action.F 1).mapIso θ.symm) ≪≫ S.action.unitIso.app A = eqToIso e ≪≫ θ.symm := by
    rintro q₀ _ r₁ _ δ _ rfl rfl h A θ ha
    obtain rfl := eq_of_heq h
    obtain ⟨h₁, h₂⟩ := P.colouring.exists_betweenTracks_eq g ha (β := .refl q₀.1)
      (Path.Homotopic.Quotient.refl_trans δ)
    refine ⟨rfl, ?_⟩
    rw [h₂, P.colouring.iso_refl]
    ext
    simp
  exact key hb hp hγ (Θ.iso γ) ha

/-- The isomorphisms of the coloured surface `M` onto an end of `R` and onto one of `P` are the
same, up to the map of the tracks. -/
def Matches (s : M.EndIso R o') (f : M.EndIso P o) : Prop :=
  ∀ {m : M.Point} {a : M.marks} (γ : M.Track m a) {p : R.Point} (τ : R.Track p (.inl (s.tip a).1))
    (h : MarkedSurface.MapsTrack s.toFun γ τ), E.point p = f.point m ∧
      E.arc (s.tip a).1 = (f.tip a).1 ∧ E.track τ ≍ f.track γ ∧
        ∃ e, s.colourIso γ τ h ≪≫ Θ.iso τ ≪≫ eqToIso e = f.colourIso γ _ (f.mapsTrack_iff.2 rfl)

/-- A coloured graph matches itself. -/
theorem matches_refl (f : M.EndIso P o) : (refl P.colouring.toPrecolouring).Matches f f := by
  intro m a γ p τ h
  obtain rfl := f.eq_point h
  obtain rfl := f.mapsTrack_iff.1 h
  exact ⟨rfl, rfl, .rfl, rfl, (congrArg (f.colourIso γ _ h ≪≫ ·) (Iso.trans_refl _)).trans
    (Iso.trans_refl _)⟩

/-- The cylinder over a surface matches the coloured graph with this surface. -/
theorem matches_cylinder (f : M.EndIso P o) {r : M.marks → ℝ} (hr : M.AreSizes r)
    (hf : f.EndsIn fun a => M.tile a (r a)) {n : ℕ} (e : M.marks ≃ Fin n) :
    (f.cylinderOver hr hf e).Matches (M.cylinderEnd hr e o') f := by
  intro m a γ p τ h
  obtain ⟨h₁, h₂, e₁, e₂, h₃⟩ := f.cylinderOver_iso hr hf e (e.symm_apply_apply a)
    (ColouredSurface.projects_of_mapsTrack h) (f.mapsTrack_iff.2 (rfl : f.track γ = f.track γ))
  refine ⟨h₁, congrArg (fun a => (f.tip a).1) (e.symm_apply_apply a), h₂, e₁, ?_⟩
  have key : ∀ {A B D : C} (h : A = B) (h' : B = A) (i : A ≅ D),
      eqToIso h ≪≫ eqToIso h' ≪≫ i = i := by
    rintro _ _ _ rfl _ i
    exact (Iso.refl_trans _).trans (Iso.refl_trans _)
  exact (congrArg ((M.cylinderEnd hr e o').colourIso γ τ h ≪≫ ·) h₃).trans (key _ _ _)

variable {Θ Θ'}

/-- **The colours of the arcs that meet in a marked point agree**, for tracks that have the same
image in `P`. -/
theorem Matches.exists_eq {s : M.EndIso R o'} {o'' : Bool} {s' : M.EndIso R' o''} {f : M.EndIso P o}
    (hs : Θ.Matches s f) (hs' : Θ'.Matches s' f) {Q : GGraph X x}
    {D : GGraph.TrackMap φ Q P.toXGraph} (g : P.mapClass.Rep) {q : Q.Point}
    {b b' : Fin Q.graph.arcs} {γ₀' : Q.Track q (.inl b)} {γ₁' : Q.Track q (.inl b')}
    (hγ : D.track γ₀' ≍ D.track γ₁') {m : M.Point} {a : M.marks} (γ : M.Track m a) {p : R.Point}
    (γ₀ : R.Track p (.inl (s.tip a).1)) (h₀ : MarkedSurface.MapsTrack s.toFun γ γ₀) {p' : R'.Point}
    (γ₁ : R'.Track p' (.inl (s'.tip a).1)) (h₁ : MarkedSurface.MapsTrack s'.toFun γ γ₁) (h₂ h₃)
    {c : G} (hc hc') : ∃ e', Θ.partIso (D := D) g γ₀' γ₀ h₂ c hc ≪≫ (S.action.F c).mapIso
      ((s.colourIso γ γ₀ h₀).symm ≪≫ s'.colourIso γ γ₁ h₁) ≪≫
        (Θ'.partIso (D := D) g γ₁' γ₁ h₃ c hc').symm = eqToIso e' := by
  obtain ⟨h₄, h₅, h₆, e, h⟩ := hs γ γ₀ h₀
  obtain ⟨h₄', h₅', h₆', e', h'⟩ := hs' γ γ₁ h₁
  obtain ⟨e'', H⟩ := P.colouring.exists_betweenTracks_eq_eqToIso g
    (h₂.trans (h₅.trans (h₅'.symm.trans h₃.symm))) hγ (h₅.trans h₅'.symm) (h₄.trans h₄'.symm)
    (h₆.trans h₆'.symm) h₂ h₃ hc hc' (e.trans e'.symm)
  exact ⟨e'', (trans_mapIso_trans _ _ _ _ e e' (h.trans h'.symm)).trans H⟩

/-- **The ends of the surface are carried along.** -/
theorem Matches.carries {s : M.EndIso R o} {f : M.EndIso P o} (hs : Θ.Matches s f) {Q : GGraph X x}
    {D : GGraph.TrackMap φ Q P.toXGraph} {hD} {v : (P.colouring.toPrecolouring.pull D hD).Homs}
    {t : M.EndIso v.colour o} {i} (ht : f.IsPulled t i) {g : P.mapClass.Rep} {h : Q.mapClass.Rep}
    {H : GGraph.Slide D g h} {g' : R.mapClass.Rep} {arc : Fin R.graph.arcs → Fin Q.graph.arcs}
    (F : H.Follows E g' arc) {j : R.space.W → Q.space.W} (hj hj' hj'' hb hp)
    {coupon : Fin R.graph.coupons → Fin Q.graph.coupons} (K : GGraph.IsPart g' h j arc coupon)
    (hom_eq) (hst : ∀ m, t.toFun m = j (s.toFun m)) :
    s.Carries t (.refl M rfl) j
      (ColouredXGraph.Part.ofSlide v Θ F hj hj' hj'' hb hp K hom_eq).Keeps := by
  refine ⟨hst, fun {m a} γ p q τ hτ τ' hτ' f' hk => ?_⟩
  obtain ⟨hr, ha, hk⟩ := hk
  induction γ using Quot.ind with | mk γ =>
  obtain ⟨hb, h', e⟩ := ht.2 (Quot.mk _ γ) τ' hτ'
  obtain ⟨h₁, h₂, h₃, e₁, h₄⟩ := hs (Quot.mk _ γ) τ hτ
  have key : ∀ {r : Fin P.graph.arcs} (hb : (f.tip a).1 = r) {p' : P.Point}
      (τ₁ : P.Track p' (.inl r)) (h' : MarkedSurface.MapsTrack f.toFun (Quot.mk _ γ) τ₁),
      p' = f.point m ∧ τ₁ ≍ f.track (Quot.mk _ γ) ∧ ∃ e, f.arcIso hb (Quot.mk _ γ) τ₁ h' =
          f.colourIso (Quot.mk _ γ) _ (f.mapsTrack_iff.2 rfl) ≪≫ eqToIso e := by
    rintro _ rfl p' τ₁ h'
    obtain rfl := f.eq_point h'
    obtain rfl := f.mapsTrack_iff.1 h'
    exact ⟨rfl, .rfl, rfl, (Iso.trans_refl _).symm⟩
  obtain ⟨h₅, h₆, e₂, h₇⟩ := key hb _ h'
  obtain ⟨e₃, h₈⟩ := Θ.exists_partIso_one (D := D) g (hb.symm.trans h₂.symm) (h₅.trans h₁.symm)
    (h₆.trans h₃.symm) (F.differsBy hr ha)
  have key' : ∀ {A B A' B' E : C} (α : A ≅ B) (θ : B ≅ A') (e₁ : A' = E) (e₂ : E = B')
      (e₃ : A' = B'), (α ≪≫ θ ≪≫ eqToIso e₁) ≪≫ eqToIso e₂ = α ≪≫ θ ≪≫ eqToIso e₃ := by
    rintro _ _ _ _ _ α θ rfl rfl _
    simp
  have h₉ : f' = Θ.iso τ ≪≫ eqToIso e₃.symm := congrArg Iso.symm (hk.symm.trans h₈)
  refine (Iso.refl_trans _).trans (e.trans (h₇.trans ?_))
  rw [← h₄, h₉]
  exact key' _ _ _ _ _

end Precolouring.Over

namespace ColouredCobordism.Refined

variable {L L' M N N' : ColouredSurface S φ} {P : ColouredCobordism N N'} {Γ : RibbonGraph P.space}
  (F : P.Refined Γ) {P₀ : ColouredCobordism L M} {P₁ : ColouredCobordism M L'} {o : Bool}
  {f : M.EndIso P.toColouredXGraph o} {E₀ : GGraph.TrackMap φ P₀.toXGraph P.toXGraph}
  {E₁ : GGraph.TrackMap φ P₁.toXGraph P.toXGraph}
  {Θ₀ : P₀.colouring.toPrecolouring.Over P.colouring.toPrecolouring E₀}
  {Θ₁ : P₁.colouring.toPrecolouring.Over P.colouring.toPrecolouring E₁}
  (hΘ₀ : Θ₀.Matches P₀.target f) (hΘ₁ : Θ₁.Matches P₁.source f)
  {g : P.mapClass.Rep} {h : F.toFiner.graph.mapClass.Rep} {H : GGraph.Slide F.map g h}
  {g₀ : P₀.mapClass.Rep} {arc₀ : Fin P₀.graph.arcs → Fin Γ.arcs} (K₀ : H.Follows E₀ g₀ arc₀)
  {g₁ : P₁.mapClass.Rep} {arc₁ : Fin P₁.graph.arcs → Fin Γ.arcs} (K₁ : H.Follows E₁ g₁ arc₁)
  (g' : XCobordism.Gluing P₀.bare P₁.bare F.toCobordism.bare _)
  {coupon₀ : Fin P₀.graph.coupons → Fin Γ.coupons} {coupon₁ : Fin P₁.graph.coupons → Fin Γ.coupons}
  (hj₀ hj₀' hj₀'' hb₀ hp₀) (I₀ : GGraph.IsPart (Q := F.toFiner.graph) g₀ h g'.j₀ arc₀ coupon₀)
  (hom_eq₀) (hj₁ hj₁' hj₁'' hb₁ hp₁)
  (I₁ : GGraph.IsPart (Q := F.toFiner.graph) g₁ h g'.j₁ arc₁ coupon₁) (hom_eq₁)

/-- A new coupon is inserted between two parts. -/
def junction (a : M.marks) {d : Fin Γ.coupons} (hd : d ∉ range F.old)
    (hl₀ : Γ.legs d false = [(arc₀ (P₀.target.tip a).1, (P₀.target.tip a).2)])
    (hl₁ : Γ.legs d true = [(arc₁ (P₁.source.tip a).1, (P₁.source.tip a).2)])
    (hb : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ∃ t' ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.coupon d (1 / 2, t, z) = g'.j₀ (P₀.graph.arc (P₀.target.tip a).1 (1 / 2, t', z)))
    (ht : ∀ t ∈ Icc (1 / 2 : ℝ) 1, ∃ t' ∈ Icc (0 : ℝ) 1, ∀ z ∈ Icc (-1 : ℝ) 1,
      Γ.coupon d (1 / 2, t, z) = g'.j₁ (P₁.graph.arc (P₁.source.tip a).1 (1 / 2, t', z))) :
    P₀.Junction P₁ (Q := F.toCobordism.toColouredXGraph) g'
      (.ofSlide F.homs Θ₀ K₀ hj₀ hj₀' hj₀'' hb₀ hp₀ I₀ hom_eq₀)
      (.ofSlide F.homs Θ₁ K₁ hj₁ hj₁' hj₁'' hb₁ hp₁ I₁ hom_eq₁) a where
  coupon := d
  coupon_mid := coupon_mid_of_gluing g' (.ofSlide F.homs Θ₀ K₀ hj₀ hj₀' hj₀'' hb₀ hp₀ I₀ hom_eq₀)
    hl₀ (fun t h => (hb t h).imp fun t' ⟨ht', H⟩ => ⟨ht', H 0 (by norm_num)⟩)
      (let ⟨_, _, H⟩ := ht (1 / 2) (by norm_num); ⟨_, (H 0 (by norm_num)).symm⟩)
  legs_bottom := hl₀
  legs_top := hl₁
  bottom_eq t h := (hb t h).imp fun t' ⟨ht', H⟩ => ⟨ht', H 0 (by norm_num),
    (congrArg (SameRay ℝ · _) (velocity_congr H)).mpr (.refl _)⟩
  top_eq t h := (ht t h).imp fun t' ⟨ht', H⟩ => ⟨ht', H 0 (by norm_num),
    (congrArg (SameRay ℝ · _) (velocity_congr H)).mpr (.refl _)⟩
  hom_eq γ p γ₀ h₀ r γ₁ h₁ q ρ b hb₀ hb₁ := by
    intro Φ E
    obtain ⟨e₁, he₁⟩ := F.hom_new hd ρ
    have hE : ∃ e, E = eqToIso e := exists_tensorIso_signedIso_eq _ _ _ fun l =>
      hΘ₀.exists_eq hΘ₁ g (F.track_new hd ρ false true l _) γ γ₀ h₀ γ₁ h₁ _ _ _ _
    obtain ⟨e₂, he₂⟩ := hE
    exact he₁.trans (congrArg Iso.hom he₂).symm

end ColouredCobordism.Refined

end FurtherTheory.GraphHQFT

end
