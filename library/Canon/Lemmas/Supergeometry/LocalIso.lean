import Canon.Lemmas.Supergeometry.LineCharts
import Canon.Lemmas.Supergeometry.Quotient

/-!
# Open embeddings of open sets of supermanifolds

## Main definitions

* `Supermanifold.Hom.IsOpenEmbeddingOn f U`: the morphism `f` identifies the open set `U` with an
  open set of its target.

## Main results

* `Supermanifold.Hom.IsOpenEmbeddingOn.exists_section`: the inverse on the image.
* `Supermanifold.LineChart.IsometricAt.descend`: coordinates that are isometric after pullback along
  such morphisms are isometric.
-/

open TopologicalSpace Set Topology

noncomputable section

universe u

namespace Supermanifold

open SuperCommAlgebra (LinePoint LineIsometry)

variable {L M N P S S' T : Supermanifold.{u}}

/-- The morphism `f` identifies the open set `U` with an open set of its target: it is an open
embedding of the points of `U`, and morphisms to the image come from exactly one morphism to `U`. -/
def Hom.IsOpenEmbeddingOn (f : Hom M N) (U : Opens M.space) : Prop :=
  IsOpenEmbedding (fun x : U => f x) ∧ ∀ (T : Supermanifold.{u}) (h : Hom T N),
    (∀ t, h t ∈ f '' (U : Set M.space)) → ∃! g : Hom T M, (∀ t, g t ∈ U) ∧ f.comp g = h

theorem Covering.isOpenEmbeddingOn {G X : Type u} [Group G] [TopologicalSpace X] [T2Space X]
    (c : Covering P G X) {B : Opens P.space} (hB : c.IsSmall B) :
    c.toQuotient.IsOpenEmbeddingOn B :=
  ⟨c.isOpenEmbedding_proj hB, fun _ => c.existsUnique_lift hB⟩

theorem isOpenEmbeddingOn_id (U : Opens M.space) : (Hom.id M).IsOpenEmbeddingOn U :=
  ⟨U.2.isOpenEmbedding_subtypeVal, fun _ h hU => ⟨h, ⟨fun t => by
    obtain ⟨x, hx, e⟩ := hU t
    exact e ▸ hx, rfl⟩, fun _ hg => hg.2⟩⟩

namespace Hom.IsOpenEmbeddingOn

variable {f : Hom M N} {U V : Opens M.space}

theorem injOn (h : f.IsOpenEmbeddingOn U) {x y : M.space} (hx : x ∈ U) (hy : y ∈ U)
    (e : f x = f y) : x = y :=
  congrArg Subtype.val (h.1.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) e)

theorem mono (h : f.IsOpenEmbeddingOn U) (hV : V ≤ U) : f.IsOpenEmbeddingOn V := by
  refine ⟨h.1.comp (Opens.isOpenEmbedding_of_le hV), fun T k hk => ?_⟩
  obtain ⟨g, ⟨hg, e⟩, hu⟩ := h.2 T k fun t => image_mono hV (hk t)
  refine ⟨g, ⟨fun t => ?_, e⟩, fun g' hg' => hu g' ⟨fun t => hV (hg'.1 t), hg'.2⟩⟩
  obtain ⟨x, hx, hxt⟩ := hk t
  exact h.injOn (hV hx) (hg t) (hxt.trans (congrArg (fun k : Hom T N => k t) e).symm) ▸ hx

theorem isOpen_image (h : f.IsOpenEmbeddingOn U) : IsOpen (f '' (U : Set M.space)) :=
  (congrArg IsOpen (image_eq_range f (U : Set M.space))).mpr h.1.isOpen_range

/-- Morphisms to `U` with the same composite are equal. -/
theorem hom_ext (h : f.IsOpenEmbeddingOn U) {g g' : Hom T M} (hg : ∀ t, g t ∈ U)
    (hg' : ∀ t, g' t ∈ U) (e : f.comp g = f.comp g') : g = g' :=
  (h.2 T (f.comp g) fun t => ⟨g t, hg t, rfl⟩).unique ⟨hg, rfl⟩ ⟨hg', e.symm⟩

/-- The inverse on the image. -/
theorem exists_section (h : f.IsOpenEmbeddingOn U) :
    ∃ σ : Hom (N.sub ⟨f '' U, h.isOpen_image⟩) M, (∀ t, σ t ∈ U) ∧ f.comp σ = N.incl _ :=
  (h.2 _ (N.incl _) fun t => t.2).exists

end Hom.IsOpenEmbeddingOn

namespace LineChart

/-- Coordinates that agree near a point are isometric there. -/
theorem isometricAt_of_eq {p : Hom M S} {c c' : LineChart M} {y : M.space} {W : Opens M.space}
    (h : W ≤ c.domain) (h' : W ≤ c'.domain) (hy : y ∈ W)
    (e : c'.coords.map (M.restrict h') = c.coords.map (M.restrict h)) : c.IsometricAt p c' y :=
  ⟨⊤, 1, W, h, h', le_top, hy, e.trans ((congrArg (LineIsometry.apply · _)
    (LineIsometry.mapHom _).map_one).trans (LineIsometry.apply_one _)).symm⟩

/-- Coordinates on an open subset of an open subset. -/
def extend {O : Opens M.space} (c : LineChart (M.sub O)) : LineChart M :=
  ⟨subImage c.domain, c.coords⟩

theorem isometricAt_extend {p : Hom M S} {c : LineChart M} {O : Opens M.space} {y : M.space}
    (hy : y ∈ O) (hyc : y ∈ c.domain) : c.IsometricAt p (c.pullback (M.incl O)).extend y := by
  have h : (c.pullback (M.incl O)).extend.domain ≤ c.domain := by
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  refine isometricAt_of_eq h le_rfl ⟨⟨y, hy⟩, hyc, rfl⟩ (LinePoint.ext ?_ ?_)
  exacts [M.restrict_restrict _ _ _, M.restrict_restrict _ _ _]

theorem IsometricAt.extend {p : Hom M S} {O : Opens M.space} {V : Opens S.space}
    {q : Hom (M.sub O) (S.sub V)} (hq : (S.incl V).comp q = p.comp (M.incl O))
    {c c' : LineChart (M.sub O)} {y : O} (h : c.IsometricAt q c' y) :
    c.extend.IsometricAt p c'.extend y.1 := by
  obtain ⟨V', g, W, h, h', hV, hy, e⟩ := h
  have hp : subImage W ≤ Opens.comap p.toContinuousMap (subImage V') := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨q x, hV hx, congrArg (fun k : Hom (M.sub O) S => k x) hq⟩
  refine ⟨subImage V', g, subImage W, subImage_mono h, subImage_mono h', hp, ⟨y, hy, rfl⟩,
    e.trans ?_⟩
  refine congrArg (fun k => LineIsometry.apply (LineIsometry.map k g) _) ?_
  refine SuperCommAlgebra.Hom.ext (funext fun a => (q.pullback_sub a hV).trans ?_)
  have h₁ : W ≤ Opens.comap (p.comp (M.incl O)).toContinuousMap (subImage V') := fun x hx =>
    hp ⟨x, hx, rfl⟩
  refine (congrArg (fun k : SuperCommAlgebra.Hom _ _ => k a) (Hom.pullTo_congr hq _ h₁)).trans ?_
  exact M.restrict_restrict _ _ _

theorem IsometricAt.mem {p : Hom M S} {c c' : LineChart M} {y : M.space}
    (h : c.IsometricAt p c' y) : y ∈ c.domain ∧ y ∈ c'.domain := by
  obtain ⟨-, -, W, h, h', -, hy, -⟩ := h
  exact ⟨h hy, h' hy⟩

/-- Coordinates that are isometric after pullback along open embeddings are isometric. -/
theorem IsometricAt.descend {π : Hom P M} {r : Hom S' S} {p' : Hom P S'} {p : Hom M S}
    (e : p.comp π = r.comp p') {B : Opens P.space} (hB : π.IsOpenEmbeddingOn B)
    {V : Opens S'.space} (hV : r.IsOpenEmbeddingOn V) {x : P.space} (hx : x ∈ B) (hxV : p' x ∈ V)
    {c c' : LineChart M} (h : (c.pullback π).IsometricAt p' (c'.pullback π) x) :
    c.IsometricAt p c' (π x) := by
  have hB' := hB.mono (inf_le_left : B ⊓ Opens.comap p'.toContinuousMap V ≤ B)
  obtain ⟨σ, hσ, hπσ⟩ := hB'.exists_section
  obtain ⟨τ, hτ, hrτ⟩ := hV.exists_section
  have he (t : P.space) : p (π t) = r (p' t) := congrArg (fun k : Hom P S => k t) e
  let O : Opens M.space := ⟨_, hB'.isOpen_image⟩
  let q : Hom (M.sub O) (S.sub ⟨_, hV.isOpen_image⟩) := (p.comp (M.incl O)).lift fun t => by
    obtain ⟨b, hb, hbt⟩ := t.2
    exact ⟨p' b, hb.2, (he b).symm.trans (congrArg p hbt)⟩
  have hq : (S.incl _).comp q = p.comp (M.incl O) := incl_comp_lift _ _
  have hφ : p'.comp σ = τ.comp q := hV.hom_ext (fun t => (hσ t).2) (fun t => hτ _)
    (((congrArg (Hom.comp · σ) e.symm).trans (congrArg p.comp hπσ)).trans
      (hq.symm.trans (congrArg (Hom.comp · q) hrτ.symm)))
  let y : O := ⟨π x, x, ⟨hx, hxV⟩, rfl⟩
  have hy : σ y = x := hB'.injOn (hσ y) ⟨hx, hxV⟩ (congrArg (fun k : Hom (M.sub O) M => k y) hπσ)
  have h₁ := (hy ▸ h : (c.pullback π).IsometricAt p' (c'.pullback π) (σ y)).map hφ
  have h₂ (d : LineChart M) : (d.pullback π).pullback σ = d.pullback (M.incl O) :=
    congrArg d.pullback hπσ
  rw [h₂, h₂] at h₁
  exact ((isometricAt_extend y.2 h.mem.1).trans (h₁.extend hq)).trans
    (isometricAt_extend y.2 h.mem.2).symm

/-- The coordinates of a morphism to the domain of a chart, on all of its source. -/
theorem coords_pullback_eq_iff {c : LineChart M} {g : Hom T M} (hg : ∀ t, g t ∈ c.domain)
    {m : LinePoint (T.functions ⊤)} : (c.pullback g).coords = m.map (T.restrict le_top) ↔
      c.coords.map (g.pullTo (W := ⊤) fun t _ => hg t) = m := by
  have h : ⊤ ≤ (c.pullback g).domain := fun t _ => hg t
  constructor
  · intro e
    refine (congrArg (LinePoint.map (T.restrict h)) e).trans (LinePoint.ext ?_ ?_)
    exacts [(T.restrict_restrict _ _ _).trans (T.restrict_refl _ _),
      (T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)]
  · rintro rfl
    refine LinePoint.ext ?_ ?_
    exacts [((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)).symm,
      ((T.restrict_restrict _ _ _).trans (T.restrict_refl _ _)).symm]

/-- A chart on the domain of an open embedding gives one on its image with the same coordinates. -/
theorem IsOpenEmbedding.exists_descend_eq {π : Hom P M} {r : Hom S' S} {p' : Hom P S'}
    {p : Hom M S} (e : p.comp π = r.comp p') {B : Opens P.space} (hB : π.IsOpenEmbeddingOn B)
    {V : Opens S'.space} (hV : r.IsOpenEmbeddingOn V) (hBV : B ≤ Opens.comap p'.toContinuousMap V)
    {c' : LineChart P} (hc' : c'.IsOpenEmbedding p') (hBc : B ≤ c'.domain) :
    ∃ c : LineChart M, c.IsOpenEmbedding p ∧ (c.domain : Set M.space) = π '' (B : Set P.space) ∧
      ∃ h : B ≤ (c.pullback π).domain,
        (c.pullback π).coords.map (P.restrict h) = c'.coords.map (P.restrict hBc) := by
  obtain ⟨σ, hσ, hπσ⟩ := hB.exists_section
  let c : LineChart M := (c'.pullback σ).extend
  have hd : (c.domain : Set M.space) = π '' (B : Set P.space) := by
    refine Subset.antisymm ?_ fun y hy => ⟨⟨y, hy⟩, hBc (hσ _), rfl⟩
    rintro _ ⟨y, -, rfl⟩
    exact y.2
  have hBd : B ≤ (c.pullback π).domain := fun x hx =>
    show π x ∈ (c.domain : Set M.space) from hd ▸ mem_image_of_mem π hx
  -- the charts agree on `B`
  have hcB : (c.pullback π).coords.map (P.restrict hBd) = c'.coords.map (P.restrict hBc) := by
    let k := (π.comp (P.incl B)).lift (U := ⟨_, hB.isOpen_image⟩) fun t => ⟨t.1, t.2, rfl⟩
    have h₁ : (M.incl _).comp k = π.comp (P.incl B) := incl_comp_lift _ _
    have h₂ : σ.comp k = P.incl B := hB.hom_ext (fun t => hσ _) (fun t => t.2)
      ((congrArg (Hom.comp · k) hπσ).trans h₁)
    have key (a : P.functions c'.domain) : P.restrict hBd (π.pullback c.domain
        (σ.pullback c'.domain a)) = P.restrict hBc a := by
      let b : M.functions c.domain := σ.pullback c'.domain a
      have e₀ := congrArg (fun f : SuperCommAlgebra.Hom _ _ => f b) (Hom.pullTo_congr h₁.symm
        (V := c.domain) (W := ⊤) (fun t _ => hBd t.2) fun t _ => ⟨k t, hBc (hσ (k t)), rfl⟩)
      have e₁ := k.pullback_sub (W := ⊤) b fun t _ => hBc (hσ (k t))
      have e₂ := congrArg (fun f : SuperCommAlgebra.Hom _ _ => f a) (Hom.pullTo_congr h₂
        (V := c'.domain) (W := ⊤) (fun t _ => hBc (hσ (k t))) fun t _ => hBc t.2)
      have hB' : B ≤ subImage (⊤ : Opens B) := fun x hx => ⟨⟨x, hx⟩, trivial, rfl⟩
      have e₃ := congrArg (P.restrict hB') (e₀.trans (e₁.symm.trans e₂))
      refine Eq.trans ?_ (e₃.trans ?_)
      · exact ((congrArg (P.restrict hB') (P.restrict_restrict _ _ _)).trans
          (P.restrict_restrict _ _ _)).symm
      · exact (congrArg (P.restrict hB') (P.restrict_restrict _ _ _)).trans
          (P.restrict_restrict _ _ _)
    exact LinePoint.ext (key _) (key _)
  -- coordinates of morphisms to `B`
  have hA {T : Supermanifold.{u}} {h : Hom T P} (hh : ∀ t, h t ∈ B) :
      c.coords.map ((π.comp h).pullTo (W := ⊤) fun t _ => hBd (hh t)) =
        c'.coords.map (h.pullTo (W := ⊤) fun t _ => hBc (hh t)) := by
    have e₂ := h.pullTo_comp_restrict (V := B) (W := ⊤) (fun t _ => hh t) hBd
    have e₃ := h.pullTo_comp_restrict (V := B) (W := ⊤) (fun t _ => hh t) hBc
    refine Eq.trans ?_ ((congrArg (LinePoint.map (h.pullTo (V := B) (W := ⊤) fun t _ => hh t))
      hcB).trans (congrArg (LinePoint.map · c'.coords) e₃))
    exact congrArg (LinePoint.map · (c.pullback π).coords) e₂.symm
  have hpos (b : B) : c.position p ⟨π b, hBd b.2⟩ =
      (r (p' b), (c'.position p' ⟨b.1, hBc b.2⟩).2) :=
    Prod.ext (congrArg (fun k : Hom P S => k b) e) ((evalAt_pullback π c.coords.time
      ⟨b.1, hBd b.2⟩).symm.trans ((evalAt_restrict hBd b _).symm.trans
        ((congrArg (fun m => P.evalAt b (LinePoint.time m)) hcB).trans (evalAt_restrict hBc b _))))
  have hsurj (y : c.domain) : ∃ b : B, ⟨π b, hBd b.2⟩ = y := by
    obtain ⟨b, hb, e⟩ := (hd ▸ y.2 : y.1 ∈ π '' (B : Set P.space))
    exact ⟨⟨b, hb⟩, Subtype.ext e⟩
  refine ⟨c, ⟨?_, fun T f m hm => ?_⟩, hd, hBd, hcB⟩
  · have hG : Topology.IsOpenEmbedding fun b : B =>
        ((⟨p' b, hBV b.2⟩ : V), (c'.position p' ⟨b.1, hBc b.2⟩).2) :=
      .of_comp _ (V.2.isOpenEmbedding_subtypeVal.prodMap .id)
        (hc'.1.comp (Opens.isOpenEmbedding_of_le hBc))
    have hε : IsHomeomorph fun b : B => (⟨π b, hBd b.2⟩ : c.domain) :=
      isHomeomorph_iff_isEmbedding_surjective.2 ⟨(Topology.IsOpenEmbedding.of_comp _
        c.domain.2.isOpenEmbedding_subtypeVal hB.1).isEmbedding, hsurj⟩
    refine (congrArg Topology.IsOpenEmbedding (funext fun y => ?_)).mp
      (((hV.1.prodMap .id).comp hG).comp hε.homeomorph.symm.isOpenEmbedding)
    obtain ⟨b, rfl⟩ := hsurj y
    refine Eq.trans ?_ (hpos b).symm
    exact congrArg (fun b : B => (r (p' b), (c'.position p' ⟨b.1, hBc b.2⟩).2))
      (hε.homeomorph.symm_apply_apply b)
  · have hm' (t : T.space) : ∃ b : B, f t = r (p' b) ∧ T.evalAt (⟨t, trivial⟩ : (⊤ : Opens T.space))
        m.time = (c'.position p' ⟨b.1, hBc b.2⟩).2 := by
      obtain ⟨y, hy⟩ := hm ⟨t, trivial⟩
      obtain ⟨b, rfl⟩ := hsurj y
      rw [hpos] at hy
      exact ⟨b, (congrArg Prod.fst hy).symm, (congrArg Prod.snd hy).symm⟩
    obtain ⟨f', ⟨hf', hrf⟩, -⟩ := hV.2 T f fun t => by
      obtain ⟨b, hb, -⟩ := hm' t
      exact ⟨p' b, hBV b.2, hb.symm⟩
    have hb (t : T.space) : ∃ b : B, c'.position p' ⟨b.1, hBc b.2⟩ =
        (f' t, T.evalAt (⟨t, trivial⟩ : (⊤ : Opens T.space)) m.time) := by
      obtain ⟨b, hb, hb'⟩ := hm' t
      refine ⟨b, Prod.ext (hV.injOn (hBV b.2) (hf' t) (hb.symm.trans ?_)) hb'.symm⟩
      exact (congrArg (fun k : Hom T S => k t) hrf).symm
    obtain ⟨g, ⟨hg, hpg, hgm⟩, hu⟩ := hc'.2 T f' m fun t => by
      obtain ⟨b, hb⟩ := hb t.1
      exact ⟨_, hb⟩
    have hgB (t : T.space) : g t ∈ B := by
      obtain ⟨b, hb⟩ := hb t
      have h : b.1 = g t := congrArg Subtype.val
        (hc'.1.injective (hb.trans (position_of_coords_eq hg hpg hgm t).symm))
      exact h ▸ b.2
    refine ⟨π.comp g, ⟨fun t => hBd (hgB t), ?_, ?_⟩, fun k ⟨hk, hpk, hkm⟩ => ?_⟩
    · exact (congrArg (Hom.comp · g) e).trans ((congrArg r.comp hpg).trans hrf)
    · exact (coords_pullback_eq_iff fun t => hBd (hgB t)).2
        ((hA hgB).trans ((coords_pullback_eq_iff hg).1 hgm))
    · obtain ⟨k', ⟨hk', rfl⟩, -⟩ := hB.2 T k fun t => hd ▸ hk t
      refine congrArg π.comp (hu k' ⟨fun t => hBc (hk' t), ?_, ?_⟩)
      · exact hV.hom_ext (fun t => hBV (hk' t)) hf'
          ((congrArg (Hom.comp · k') e.symm).trans (hpk.trans hrf.symm))
      · exact (coords_pullback_eq_iff fun t => hBc (hk' t)).2
          ((hA hk').symm.trans ((coords_pullback_eq_iff hk).1 hkm))

/-- A chart on the domain of an open embedding gives an isometric one on its image. -/
theorem IsOpenEmbedding.exists_descend {π : Hom P M} {r : Hom S' S} {p' : Hom P S'} {p : Hom M S}
    (e : p.comp π = r.comp p') {B : Opens P.space} (hB : π.IsOpenEmbeddingOn B)
    {V : Opens S'.space} (hV : r.IsOpenEmbeddingOn V) (hBV : B ≤ Opens.comap p'.toContinuousMap V)
    {c' : LineChart P} (hc' : c'.IsOpenEmbedding p') (hBc : B ≤ c'.domain) :
    ∃ c : LineChart M, c.IsOpenEmbedding p ∧ (c.domain : Set M.space) = π '' (B : Set P.space) ∧
      ∀ x ∈ B, c'.IsometricAt p' (c.pullback π) x := by
  obtain ⟨c, hc, hd, h, e⟩ := hc'.exists_descend_eq e hB hV hBV hBc
  exact ⟨c, hc, hd, fun x hx => isometricAt_of_eq hBc h hx e⟩

end LineChart

end Supermanifold

end
