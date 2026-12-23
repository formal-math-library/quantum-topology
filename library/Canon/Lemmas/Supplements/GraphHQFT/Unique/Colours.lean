/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Complement
import Canon.Lemmas.FurtherTheory.GraphHQFT.EmbeddingComp
import Canon.Lemmas.Supplements.GraphHQFT.Unique.EndTracks
import Canon.Lemmas.Supplements.GraphHQFT.Unique.JunctionTracks

/-!
# The colours of two composites

Let `Q` and `Q'` be composed of the same coloured cobordisms `P` and `R`, and let an isomorphism of
their `G`-graphs carry the images of both parts in `Q` to those in `Q'`.  If the tracks of the parts
differ from those of `Q` by the same elements as from their images in `Q'`, then it is one of
coloured cobordisms: a colour of `Q` and that of the image in `Q'` are compared with the same colour
of a part, and it does not matter with which.

## Main definitions

* `Supplements.GraphHQFT.IsBridge`: an isomorphism of colours agrees with those of a part.
* `Supplements.GraphHQFT.KeepsElements`: an isomorphism keeps the elements of a part.
* `Supplements.GraphHQFT.isoOfParts`: the isomorphism of the coloured graphs.

## Main results

* `Supplements.GraphHQFT.sameMorphism_of_keepsElements`: both represent the same morphism.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB
open HQFT hiding tensorIso
open scoped unitInterval

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

open FurtherTheory.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {G : Type w'} [Group G]
  {φ : FundamentalGroup.Concat X x ≃* G}

section Elements

variable {P Q : GGraph X x} {h : Q.mapClass.Rep} {g : P.mapClass.Rep} {q : Q.Point}
  {w' : ↥Q.graph.supportᶜ} {γ' : Path.Homotopic.Quotient q.1 w'} {p : P.Point}
  {w : ↥P.graph.supportᶜ} {γ : Path.Homotopic.Quotient p.1 w} {a b : G}

/-- Two tracks differ by one element only. -/
theorem differsBy_unique (ha : GGraph.DiffersBy φ h g γ' γ a) (hb : GGraph.DiffersBy φ h g γ' γ b) :
    a = b :=
  ha.choose_spec.symm.trans hb.choose_spec

/-- The element for a track without a detour in the part. -/
theorem differsBy_mul_elem {p' : P.Point} {γ'' : Path.Homotopic.Quotient p'.1 w}
    (ha : GGraph.DiffersBy φ h g γ' γ'' a) (β : P.Detour p' p) (hβ : β.trans γ = γ'') :
    GGraph.DiffersBy φ h g γ' γ (a * GGraph.elem φ β) :=
  MappedGraph.DiffersBy.mul_elem (P := ⟨P, g.1.1, g.1.2, g.2⟩) (Q := ⟨Q, h.1.1, h.1.2, h.2⟩) ha β hβ

/-- The element for a track with a detour in the larger graph. -/
theorem differsBy_elem_mul {q' : Q.Point} (ha : GGraph.DiffersBy φ h g γ' γ a) (β : Q.Detour q' q) :
    GGraph.DiffersBy φ h g (β.trans γ') γ (GGraph.elem φ β * a) := by
  obtain ⟨e, rfl⟩ := ha
  induction γ using Path.Homotopic.Quotient.ind with | mk γ =>
  exact ⟨e, (MappedGraph.elem_mul_quot φ (P := ⟨Q, h.1.1, h.1.2, h.2⟩) β γ'
    ((GGraph.image g (.mk γ)).cast rfl e.symm)).symm⟩

end Elements

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] {S : BraidedGCrossed k G C}

section Bridge

variable {P Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
  {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W} (F : P.Part Q h j)
  (F' : P.Part Q' h' j')

/-- The tracks of a stratum and of its image differ by some element. -/
theorem exists_differsBy (e : P.graph.Stratum) {q : Q.Point}
    (γ : Q.Track q (e.map F.arc F.coupon)) {p : P.Point} (δ : P.Track p e) :
    ∃ a, GGraph.DiffersBy φ h F.map γ δ a :=
  ⟨_, (F.isPart.2.2.2 _ _ (F.isPart.rise_mid e (z := 1) (by norm_num))).symm, rfl⟩

/-- The colours of the tracks `γ` and `γ'` of the images of an arc in two graphs are compared by the
isomorphism `e`, as with the colours of the arc itself. -/
def IsBridge {q : Q.Point} {q' : Q'.Point} {i : Fin Q.graph.arcs} {i' : Fin Q'.graph.arcs}
    {γ : Q.Track q (.inl i)} {γ' : Q'.Track q' (.inl i')}
    (e : Q.colouring.colour γ ≅ Q'.colouring.colour γ') : Prop :=
  ∀ {p : P.Point} {r : Fin P.graph.arcs} (δ : P.Track p (.inl r)) (hr : i = F.arc r)
    (hr' : i' = F'.arc r) (a : G) (ha ha'),
      F.colourIso γ δ hr a ha = e ≪≫ F'.colourIso γ' δ hr' a ha'

/-- Two tracks of images of an arc have such an isomorphism, if they differ from the tracks of the
arc by the same elements. -/
theorem exists_isBridge (hF : Function.Injective F.arc) {q : Q.Point} {q' : Q'.Point}
    {i : Fin Q.graph.arcs} {i' : Fin Q'.graph.arcs} (γ : Q.Track q (.inl i))
    (γ' : Q'.Track q' (.inl i')) {r : Fin P.graph.arcs} (hr : i = F.arc r) (hr' : i' = F'.arc r)
    (H : ∀ {p : P.Point} (δ : P.Track p (.inl r)) a, GGraph.DiffersBy φ h F.map γ δ a →
      GGraph.DiffersBy φ h' F'.map γ' δ a) :
    ∃ e : Q.colouring.colour γ ≅ Q'.colouring.colour γ', IsBridge F F' e := by
  subst hr hr'
  obtain ⟨p, ⟨δ⟩⟩ := P.exists_track (.inl r)
  obtain ⟨a, ha⟩ := exists_differsBy F (.inl r) γ δ
  refine ⟨F.colourIso γ δ rfl a ha ≪≫ (F'.colourIso γ' δ rfl a (H δ a ha)).symm,
    fun {p' r'} δ' hr hr' a' ha' ha'' => ?_⟩
  obtain rfl := hF hr
  let β : P.Detour p' p := Path.Homotopic.Quotient.trans δ' (.symm δ)
  have hβ : β.trans δ = δ' := by
    rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.trans_refl]
  obtain rfl := differsBy_unique ha (differsBy_mul_elem ha' β hβ)
  rw [F.colourIso_detour' γ β δ δ' hβ rfl a' _ rfl ha' ha,
    F'.colourIso_detour' γ' β δ δ' hβ rfl a' _ rfl ha'' (H δ _ ha)]
  ext
  simp

variable {F F'}

/-- These isomorphisms agree along detours. -/
theorem IsBridge.detour {q q₁ : Q.Point} {q' q₁' : Q'.Point} {i : Fin Q.graph.arcs}
    {i' : Fin Q'.graph.arcs} {γ : Q.Track q (.inl i)} {γ' : Q'.Track q' (.inl i')}
    {ρ : Q.Track q₁ (.inl i)} {ρ' : Q'.Track q₁' (.inl i')}
    {e : Q.colouring.colour γ ≅ Q'.colouring.colour γ'} (he : IsBridge F F' e)
    {e₁ : Q.colouring.colour ρ ≅ Q'.colouring.colour ρ'} (he₁ : IsBridge F F' e₁)
    {r : Fin P.graph.arcs} (hr : i = F.arc r) (hr' : i' = F'.arc r)
    (H : ∀ {p : P.Point} (δ : P.Track p (.inl r)) a, GGraph.DiffersBy φ h F.map γ δ a →
      GGraph.DiffersBy φ h' F'.map γ' δ a)
    (β : Q.Detour q₁ q) (hρ : β.trans γ = ρ) (β' : Q'.Detour q₁' q') (hρ' : β'.trans γ' = ρ')
    (b : G) (hb : GGraph.elem φ β = b) (hb' : GGraph.elem φ β' = b) :
    e₁ ≪≫ Q'.colouring.iso β' γ' ρ' hρ' b hb' =
      Q.colouring.iso β γ ρ hρ b hb ≪≫ (S.action.F b).mapIso e := by
  obtain ⟨p, ⟨δ⟩⟩ := P.exists_track (.inl r)
  subst hr
  obtain ⟨a, ha⟩ := exists_differsBy F (.inl r) γ δ
  have ha' := H δ a ha
  have hba : GGraph.DiffersBy φ h F.map ρ δ (b * a) := by
    rw [← hρ, ← hb]
    exact differsBy_elem_mul ha β
  have hba' : GGraph.DiffersBy φ h' F'.map ρ' δ (b * a) := by
    rw [← hρ', ← hb']
    exact differsBy_elem_mul ha' β'
  have h₁ := he₁ δ rfl hr' (b * a) hba hba'
  rw [F.colourIso_detour β γ ρ hρ δ rfl a b hb ha hba,
    F'.colourIso_detour β' γ' ρ' hρ' δ hr' a b hb' ha' hba', he δ rfl hr' a ha ha'] at h₁
  ext
  have h₂ := congrArg Iso.hom h₁
  simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp] at h₂ ⊢
  simpa only [← Category.assoc, cancel_mono] using h₂.symm

end Bridge

section Bases

variable {P Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep} {h' : Q'.mapClass.Rep}
  {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W} {F : P.Part Q h j}
  {F' : P.Part Q' h' j'} {q : Q.Point} {q' : Q'.Point} {c : Fin Q.graph.coupons}
  {c' : Fin Q'.graph.coupons} {γ : Q.Track q (.inr c)} {γ' : Q'.Track q' (.inr c')}
  (hl : ∀ top, (Q'.graph.legs c' top).length = (Q.graph.legs c top).length)
  (hs : ∀ top i, (((Q'.graph.legs c' top).get i).2 != top) =
    (((Q.graph.legs c top).get (i.cast (hl top))).2 != top))
  (e : ∀ top i, Q.colouring.colour (GGraph.leg γ top (i.cast (hl top))) ≅
    Q'.colouring.colour (GGraph.leg γ' top i))

/-- The morphisms of the images of a coupon of a part. -/
theorem hom_comp_of_isBridge (he : ∀ top i, IsBridge F F' (e top i)) {d : Fin P.graph.coupons}
    (hc : c = F.coupon d) (hc' : c' = F'.coupon d)
    (H : ∀ {p : P.Point} (δ : P.Track p (.inr d)) a, GGraph.DiffersBy φ h F.map γ δ a →
      GGraph.DiffersBy φ h' F'.map γ' δ a) :
    let E (top : Bool) : Q'.colouring.base γ' top ≅ Q.colouring.base γ top :=
      tensorIso (𝟭 C) (hl top) fun i => signedIso (𝟭 C) (e top i).symm (hs top i)
    (E false).hom ≫ Q.colouring.hom γ = Q'.colouring.hom γ' ≫ (E true).hom := by
  subst hc hc'
  intro E
  obtain ⟨p, ⟨δ⟩⟩ := P.exists_track (.inr d)
  obtain ⟨a, ha⟩ := exists_differsBy F (.inr d) γ δ
  have h₀ := F.hom_eq γ δ a ha
  have h₁ := F'.hom_eq γ' δ a (H δ a ha)
  extract_lets E₀ at h₀
  extract_lets E₁ at h₁
  have key (top : Bool) : E top ≪≫ E₀ top = E₁ top := by
    refine (tensorIso_trans _ _ _ _ _).trans (congrArg (tensorIso _ _) (funext fun l => ?_))
    refine (signedIso_trans _ _ _ _ _).trans (congrArg (signedIso _ · _) ?_)
    rw [he]
    exact Iso.symm_self_id_assoc _ _
  rw [← cancel_mono (E₀ true).hom, Category.assoc, Category.assoc, h₀, ← Iso.trans_hom, key, h₁,
    ← Category.assoc, ← Iso.trans_hom, key]

end Bases

omit [Preadditive C] [MonoidalCategory C] [RightRigidCategory C] in
theorem symm_trans_eq {A A' B B' U V : C} {e : A ≅ A'} {f : A ≅ U} {f' : A' ≅ U} (g : U ≅ V)
    (hf : f = e ≪≫ f') {d : B ≅ B'} {h : B ≅ V} {h' : B' ≅ V} (hh : h = d ≪≫ h') :
    e.symm ≪≫ f ≪≫ g ≪≫ h.symm = (f' ≪≫ g ≪≫ h'.symm) ≪≫ d.symm := by
  subst hf hh
  ext
  simp

/-- The colours of a surface that is an end of both larger graphs. -/
theorem colourIso_of_isBridge {P Q Q' : ColouredXGraph S φ} {h : Q.mapClass.Rep}
    {h' : Q'.mapClass.Rep} {j : P.space.W → Q.space.W} {j' : P.space.W → Q'.space.W}
    {F : P.Part Q h j} {F' : P.Part Q' h' j'} {M : ColouredSurface S φ} {o : Bool}
    {r : M.EndIso P o} {s : M.EndIso Q o} {s' : M.EndIso Q' o}
    (hs : r.Carries s (.refl M rfl) j F.Keeps) (hs' : r.Carries s' (.refl M rfl) j' F'.Keeps)
    {p : M.Point} {a : M.marks} (γ : M.Track p a)
    {e : Q.colouring.colour (s.track γ) ≅ Q'.colouring.colour (s'.track γ)}
    (he : IsBridge F F' e) :
    s'.colourIso γ (s'.track γ) (s'.mapsTrack_iff.2 rfl) =
      s.colourIso γ (s.track γ) (s.mapsTrack_iff.2 rfl) ≪≫ e := by
  have hr := congrArg Prod.fst (tip_eq_of_end F hs.1 a)
  have hr' := congrArg Prod.fst (tip_eq_of_end F' hs'.1 a)
  have ha := differsBy_track F hs.1 hr (s.mapsTrack_iff.2 (rfl : s.track γ = _))
  have ha' := differsBy_track F' hs'.1 hr' (s'.mapsTrack_iff.2 (rfl : s'.track γ = _))
  have h₁ := (ColouredSurface.EndIso.carries_refl_iff.1 hs).2 γ
    (F.colourIso (s.track γ) (r.track γ) hr 1 ha ≪≫ S.action.unitIso.app _).symm ⟨hr, ha, rfl⟩
  have h₂ := (ColouredSurface.EndIso.carries_refl_iff.1 hs').2 γ
    (F'.colourIso (s'.track γ) (r.track γ) hr' 1 ha' ≪≫ S.action.unitIso.app _).symm ⟨hr', ha', rfl⟩
  rw [h₁, h₂, he _ hr hr' 1 ha ha']
  ext
  simp

section Junctions

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N} (K : P.Composite R Q) (K' : P.Composite R Q') {q : Q.Point}
  {q' : Q'.Point} {c : Fin Q.graph.coupons} {c' : Fin Q'.graph.coupons} {γ : Q.Track q (.inr c)}
  {γ' : Q'.Track q' (.inr c')}
  (hl : ∀ top, (Q'.graph.legs c' top).length = (Q.graph.legs c top).length)
  (hs : ∀ top i, (((Q'.graph.legs c' top).get i).2 != top) =
    (((Q.graph.legs c top).get (i.cast (hl top))).2 != top))
  (e : ∀ top i, Q.colouring.colour (GGraph.leg γ top (i.cast (hl top))) ≅
    Q'.colouring.colour (GGraph.leg γ' top i))

/-- The morphisms of two coupons inserted at a marked point. -/
theorem hom_comp_of_junction (h₀ : ∀ top i, IsBridge K.part₀ K'.part₀ (e top i))
    (h₁ : ∀ top i, IsBridge K.part₁ K'.part₁ (e top i)) {a : M.marks}
    (hc : c = (K.junction a).coupon) (hc' : c' = (K'.junction a).coupon)
    (H₀ : ∀ i {p : P.Point} (δ : P.Track p (.inl (P.target.tip a).1)) b,
      GGraph.DiffersBy φ K.gluedMap K.part₀.map (GGraph.leg γ false (i.cast (hl false))) δ b →
        GGraph.DiffersBy φ K'.gluedMap K'.part₀.map (GGraph.leg γ' false i) δ b)
    (H₁ : ∀ i {p : R.Point} (δ : R.Track p (.inl (R.source.tip a).1)) b,
      GGraph.DiffersBy φ K.gluedMap K.part₁.map (GGraph.leg γ true (i.cast (hl true))) δ b →
        GGraph.DiffersBy φ K'.gluedMap K'.part₁.map (GGraph.leg γ' true i) δ b) :
    let E (top : Bool) : Q'.colouring.base γ' top ≅ Q.colouring.base γ top :=
      tensorIso (𝟭 C) (hl top) fun i => signedIso (𝟭 C) (e top i).symm (hs top i)
    (E false).hom ≫ Q.colouring.hom γ = Q'.colouring.hom γ' ≫ (E true).hom := by
  subst hc hc'
  intro E
  obtain ⟨m, ζ, b, hb₀, hb₁⟩ := exists_differsBy_leg K a γ
  have h := (K.junction a).hom_eq ζ _ (P.target.mapsTrack_iff.2 rfl) _
    (R.source.mapsTrack_iff.2 rfl) γ b hb₀ hb₁
  have h' := (K'.junction a).hom_eq ζ _ (P.target.mapsTrack_iff.2 rfl) _
    (R.source.mapsTrack_iff.2 rfl) γ' b (fun i => H₀ i _ b (hb₀ _)) fun i => H₁ i _ b (hb₁ _)
  extract_lets Φ E₀ at h
  extract_lets E₁ at h'
  have key : E false ≪≫ E₀ = E₁ ≪≫ E true := by
    refine (tensorIso_trans (𝟭 C) _ _ _ _).trans (Eq.trans (congrArg (tensorIso _ _)
      (funext fun l => ?_)) (tensorIso_trans (𝟭 C) _ _ _ _).symm)
    refine (signedIso_trans (𝟭 C) _ _ _ _).trans (Eq.trans (congrArg (signedIso _ · _) ?_)
      (signedIso_trans (𝟭 C) _ _ _ _).symm)
    have hn : (Q'.graph.legs (K'.junction a).coupon false).length =
        (Q'.graph.legs (K'.junction a).coupon true).length := by
      rw [(K'.junction a).legs_bottom, (K'.junction a).legs_top]
      rfl
    exact symm_trans_eq _ (h₀ false l (P.target.track ζ) (by simp [(K.junction a).legs_bottom])
      (by simp [(K'.junction a).legs_bottom]) b (hb₀ _) (H₀ l _ b (hb₀ _)))
      (h₁ true (l.cast hn) (R.source.track ζ) (by simp [(K.junction a).legs_top])
        (by simp [(K'.junction a).legs_top]) b (hb₁ _) (H₁ _ _ b (hb₁ _)))
  rw [h, h']
  exact congrArg Iso.hom key

end Junctions

/-- The tracks of `P` differ from those of `Q` by the same elements as from their images in `Q'`
under the isomorphism `f`. -/
def KeepsElements {P Q Q' : GGraph X x} (φ : FundamentalGroup.Concat X x ≃* G)
    (f : Q.Iso Q') (g : P.mapClass.Rep) (h : Q.mapClass.Rep)
    (g' : P.mapClass.Rep) (h' : Q'.mapClass.Rep) (e : P.graph.Stratum → Q.graph.Stratum)
    (e' : P.graph.Stratum → Q'.graph.Stratum) : Prop :=
  ∀ {p : P.Point} {q : Q.Point} {q' : Q'.Point} (s : P.graph.Stratum) (δ : P.Track p s)
    (γ : Q.Track q (e s)) (γ' : Q'.Track q' (e' s)), f.MapsTrack γ γ' → ∀ a,
      GGraph.DiffersBy φ h g γ δ a → GGraph.DiffersBy φ h' g' γ' δ a

/-- The same for strata that are equal to the images of a stratum of `P`. -/
theorem KeepsElements.differsBy {P Q Q' : GGraph X x} {f : Q.Iso Q'} {g : P.mapClass.Rep}
    {h : Q.mapClass.Rep} {g' : P.mapClass.Rep} {h' : Q'.mapClass.Rep}
    {e : P.graph.Stratum → Q.graph.Stratum} {e' : P.graph.Stratum → Q'.graph.Stratum}
    (H : KeepsElements φ f g h g' h' e e') {s : P.graph.Stratum} {t : Q.graph.Stratum}
    {t' : Q'.graph.Stratum} (ht : t = e s) (ht' : t' = e' s) {p : P.Point} {q : Q.Point}
    {q' : Q'.Point} {γ : Q.Track q t} {γ' : Q'.Track q' t'} (hγ : f.MapsTrack γ γ')
    (δ : P.Track p s) (a : G) (ha : GGraph.DiffersBy φ h g γ δ a) :
    GGraph.DiffersBy φ h' g' γ' δ a := by
  subst ht ht'
  exact H s δ γ γ' hγ a ha

section Main

variable {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N} (K : P.Composite R Q) (K' : P.Composite R Q')
  {f : Q.toXGraph.Iso Q'.toXGraph} (hr₀ : ∀ r, f.arc (K.part₀.arc r) = K'.part₀.arc r)
  (hr₁ : ∀ r, f.arc (K.part₁.arc r) = K'.part₁.arc r)
  (h₀ : KeepsElements φ f K.part₀.map K.gluedMap K'.part₀.map K'.gluedMap
    (Sum.map K.part₀.arc K.part₀.coupon) (Sum.map K'.part₀.arc K'.part₀.coupon))
  (h₁ : KeepsElements φ f K.part₁.map K.gluedMap K'.part₁.map K'.gluedMap
    (Sum.map K.part₁.arc K.part₁.coupon) (Sum.map K'.part₁.arc K'.part₁.coupon))

include hr₀ hr₁ h₀ h₁

/-- The colours of a track and of its image are compared as in both parts. -/
theorem exists_isBridges {q : Q.Point} {q' : Q'.Point} {r : Fin Q.graph.arcs}
    {r' : Fin Q'.graph.arcs} (hr : r' = f.arc r) (γ : Q.Track q (.inl r))
    (γ' : Q'.Track q' (.inl r')) (h : f.MapsTrack γ γ') :
    ∃ e : Q.colouring.colour γ ≅ Q'.colouring.colour γ',
      IsBridge K.part₀ K'.part₀ e ∧ IsBridge K.part₁ K'.part₁ e := by
  obtain ⟨r | r, rfl⟩ := K.bijective_arc.2 r
  · obtain rfl := hr.trans (hr₀ r)
    obtain ⟨e, he⟩ := exists_isBridge K.part₀ K'.part₀ (K.bijective_arc.1.comp Sum.inl_injective)
      γ γ' rfl rfl fun δ a => h₀ (.inl r) δ γ γ' h a
    exact ⟨e, he, fun {p d} δ hd => (Sum.inl_ne_inr (K.bijective_arc.1 hd)).elim⟩
  · obtain rfl := hr.trans (hr₁ r)
    obtain ⟨e, he⟩ := exists_isBridge K.part₁ K'.part₁ (K.bijective_arc.1.comp Sum.inr_injective)
      γ γ' rfl rfl fun δ a => h₁ (.inl r) δ γ γ' h a
    exact ⟨e, fun {p d} δ hd => (Sum.inr_ne_inl (K.bijective_arc.1 hd)).elim, he⟩

variable (hc₀ : ∀ c, f.coupon (K.part₀.coupon c) = K'.part₀.coupon c)
  (hc₁ : ∀ c, f.coupon (K.part₁.coupon c) = K'.part₁.coupon c)
  (hc : ∀ a, f.coupon (K.junction a).coupon = (K'.junction a).coupon)

/-- **The isomorphism of the coloured graphs** that those of both parts give. -/
def isoOfParts : Q.toColouredXGraph.Iso Q'.toColouredXGraph where
  toGraphIso := f
  colourIso hr γ γ' h := (exists_isBridges K K' hr₀ hr₁ h₀ h₁ hr γ γ' h).choose
  colourIso_detour {p p' q q' r r'} hr β β' hβ γ γ' h ρ ρ' hρ hρ' h' b hb hb' := by
    have H := (exists_isBridges K K' hr₀ hr₁ h₀ h₁ hr γ γ' h).choose_spec
    have H' := (exists_isBridges K K' hr₀ hr₁ h₀ h₁ hr ρ ρ' h').choose_spec
    obtain ⟨r | r, rfl⟩ := K.bijective_arc.2 r
    · exact IsBridge.detour H.1 H'.1 rfl (hr.trans (hr₀ r)) (h₀.differsBy rfl
        (congrArg Sum.inl (hr.trans (hr₀ r))) h) β hρ β' hρ' b hb hb'
    · exact IsBridge.detour H.2 H'.2 rfl (hr.trans (hr₁ r)) (h₁.differsBy rfl
        (congrArg Sum.inl (hr.trans (hr₁ r))) h) β hρ β' hρ' b hb hb'
  hom_comp {p q c} γ γ' hγ h := by
    have H := fun top i => (exists_isBridges K K' hr₀ hr₁ h₀ h₁ (congrArg Prod.fst
      (RibbonGraph.get_of_eq_map (f.legs_eq c top) i)) _ _ (h top i)).choose_spec
    have hl := fun top => RibbonGraph.length_of_eq_map (f.legs_eq c top)
    have hs : ∀ top i, (((Q'.graph.legs (f.coupon c) top).get i).2 != top) =
        (((Q.graph.legs c top).get (i.cast (hl top))).2 != top) := fun top i => by
      rw [RibbonGraph.get_of_eq_map (f.legs_eq c top) i]
      rfl
    obtain ⟨a | d | d, hd⟩ := K.bijective_coupon.2 c
    · have hd' : f.coupon c = (K'.junction a).coupon := hd ▸ hc a
      obtain rfl : (K.junction a).coupon = c := hd
      exact hom_comp_of_junction K K' hl hs _ (fun top i => (H top i).1) (fun top i => (H top i).2)
        rfl hd' (fun i => h₀.differsBy (by simp [(K.junction a).legs_bottom])
          (by simp [hd', (K'.junction a).legs_bottom]) (h false i)) fun i => h₁.differsBy
            (by simp [(K.junction a).legs_top]) (by simp [hd', (K'.junction a).legs_top]) (h true i)
    · exact hom_comp_of_isBridge hl hs _ (fun top i => (H top i).1) hd.symm (hd ▸ hc₀ d)
        (h₀.differsBy (congrArg Sum.inr hd.symm) (congrArg Sum.inr (hd ▸ hc₀ d)) hγ)
    · exact hom_comp_of_isBridge hl hs _ (fun top i => (H top i).2) hd.symm (hd ▸ hc₁ d)
        (h₁.differsBy (congrArg Sum.inr hd.symm) (congrArg Sum.inr (hd ▸ hc₁ d)) hγ)

end Main

/-- **Composites of the same coloured cobordisms** represent the same morphism, if an isomorphism of
their `G`-graphs carries the parts, the inserted coupons and the ends to each other and keeps the
elements of the parts. -/
theorem sameMorphism_of_keepsElements {L M N : ColouredSurface S φ} {P : ColouredCobordism L M}
    {R : ColouredCobordism M N} {Q Q' : ColouredCobordism L N} (K : P.Composite R Q)
    (K' : P.Composite R Q') (f : Q.toXGraph.Iso Q'.toXGraph)
    (hr₀ : ∀ r, f.arc (K.part₀.arc r) = K'.part₀.arc r)
    (hr₁ : ∀ r, f.arc (K.part₁.arc r) = K'.part₁.arc r)
    (hc₀ : ∀ c, f.coupon (K.part₀.coupon c) = K'.part₀.coupon c)
    (hc₁ : ∀ c, f.coupon (K.part₁.coupon c) = K'.part₁.coupon c)
    (hc : ∀ a, f.coupon (K.junction a).coupon = (K'.junction a).coupon)
    (hs : ∀ m, Q'.source.toFun m = f.toDiffeomorph (Q.source.toFun m))
    (ht : ∀ m, Q'.target.toFun m = f.toDiffeomorph (Q.target.toFun m))
    (h₀ : KeepsElements φ f K.part₀.map K.gluedMap K'.part₀.map K'.gluedMap
      (Sum.map K.part₀.arc K.part₀.coupon) (Sum.map K'.part₀.arc K'.part₀.coupon))
    (h₁ : KeepsElements φ f K.part₁.map K.gluedMap K'.part₁.map K'.gluedMap
      (Sum.map K.part₁.arc K.part₁.coupon) (Sum.map K'.part₁.arc K'.part₁.coupon)) :
    Q.SameMorphism Q' := by
  refine .isomorphism (isoOfParts K K' hr₀ hr₁ h₀ h₁ hc₀ hc₁ hc)
    ⟨ColouredSurface.EndIso.carries_iff.2 ⟨hs, fun γ hr h => ?_⟩,
      ColouredSurface.EndIso.carries_iff.2 ⟨ht, fun γ hr h => ?_⟩⟩
  · exact colourIso_of_isBridge K.source_eq K'.source_eq γ
      (exists_isBridges K K' hr₀ hr₁ h₀ h₁ hr _ _ h).choose_spec.1
  · exact colourIso_of_isBridge K.target_eq K'.target_eq γ
      (exists_isBridges K K' hr₀ hr₁ h₀ h₁ hr _ _ h).choose_spec.2

end Supplements.GraphHQFT
