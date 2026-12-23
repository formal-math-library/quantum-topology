import Canon.Lemmas.StatementNotions.PLFields.GluedBoundary
import Canon.Lemmas.StatementNotions.PLFields.Homeomorphisms
import Canon.Lemmas.StatementNotions.PLFields.Operations

/-!
# Gluing fields with corners

Let `W` be the manifold `X`, glued to itself along two disjoint copies of a manifold `Y` in its
boundary, and let `R` be the rest of the boundary of `X`.  Then the boundary of `W` is obtained from
`R` by gluing two copies of the boundary of `Y`; this gluing has no corners.  Let `c'` be a field on
the boundary of `W` that is glued from a field `c` on `R`.  The fields on `X` that restrict to `c`
have two restrictions to `Y`.  Those with equal restrictions embed in the fields on `W` with the
boundary value `c'`, and up to extended isotopy these are all.

## Main definitions

* `PLBlob.SystemOfFields.CornerField S g r c`: the fields on `X` that restrict to `c` on `R`.

## Main results

* `PLBlob.SystemOfFields.exists_extendedIsotopic_glueEquiv`: gluing without corners.
* `PLBlob.SystemOfFields.exists_gluing_corners`: gluing with corners.
* `PLBlob.SystemOfFields.exists_cornerField_iff`: the restriction to `R` comes from gluing without
  corners.
* `PLBlob.SystemOfFields.restricts_proj_map`, `PLBlob.SystemOfFields.restricts_proj_iff_of_isSum`:
  gluing is compatible with homeomorphisms and with disjoint unions.
-/

open Set Function PLTopology

noncomputable section

namespace PLBlob.SystemOfFields

variable {n k : ℕ} (S : SystemOfFields n)

/-- The fields on `X` whose boundary value restricts to `c` on the part `R` of the boundary, and to
some fields on the two copies of the seam. -/
structure CornerField {X W : Manifold (k + 1)} (g : Gluing X W) {R : Manifold k}
    (r : R → X.boundary) (c : S.Field R) where
  /-- The field on `X`. -/
  toField : S.Field X
  /-- The restriction to the first copy of the seam. -/
  fst : S.Field g.seam
  /-- The restriction to the second copy of the seam. -/
  snd : S.Field g.seam
  restricts_rest : S.Restricts r (S.bd toField) c
  restricts_fst : S.Restricts g.fst (S.bd toField) fst
  restricts_snd : S.Restricts g.snd (S.bd toField) snd

variable {S}

section Corners

variable {X W : Manifold (k + 1)} {g : Gluing X W} {R : Manifold k} {r : R → X.boundary}

theorem CornerField.ext {c : S.Field R} {x y : S.CornerField g r c} (h : x.toField = y.toField) :
    x = y := by
  obtain ⟨x, a, b, hx, ha, hb⟩ := x
  obtain ⟨y, a', b', hy, ha', hb'⟩ := y
  obtain rfl : x = y := h
  obtain rfl := S.restricts_unique ha ha'
  obtain rfl := S.restricts_unique hb hb'
  rfl

/-- **Gluing with corners.**  Let `c'` be a field on the boundary of the glued manifold that is
glued from the field `c` on the rest `R` of the boundary.  The fields on `X` that restrict to `c`,
with equal restrictions to the two copies of the seam, embed in the fields on `W` with the boundary
value `c'`.  The image consists of the fields that split, and up to extended isotopy these are all
fields. -/
theorem exists_glue_corners (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range g.fst ∪ range g.snd)ᶜ) {s : R → W.boundary}
    (hs : ∀ q, W.incl (s q) = g.proj (X.incl (r q))) {c' : S.Field W.boundary} {c : S.Field R}
    (hc : S.Restricts s c' c) :
    ∃ G : {x : S.CornerField g r c // x.fst = x.snd} → {w : S.Field W // S.bd w = c'},
      Injective G ∧ (∀ x w, G x = w ↔ S.Restricts g.proj w.1 x.1.toField) ∧
        (∀ w : {w // S.bd w = c'}, w ∈ range G ↔ ∃ x, S.Restricts g.proj w.1 x) ∧
          ∀ w : {w // S.bd w = c'}, ∃ x, ExtendedIsotopic S w.1 (G x).1 := by
  have hsW : g.proj ∘ X.incl ∘ r = W.incl ∘ s := funext fun q => (hs q).symm
  have hsPL : IsPL s := (isPL_iff_val fun q => congrArg Subtype.val (congrFun hsW q)).1
    (g.isPL_proj.comp (X.isPL_incl.comp hr))
  have hsurj : Surjective s := fun w => by
    obtain ⟨q, hq⟩ := g.exists_rest_eq h (mem_range_self w)
    exact ⟨q, W.incl_injective ((hs q).trans hq)⟩
  have hcW {w : S.Field W} (hw : S.bd w = c') : S.Restricts (g.proj ∘ X.incl ∘ r) w c :=
    hsW ▸ S.restricts_comp (S.restricts_bd w) (hw ▸ hc)
  have key {w : S.Field W} {x : S.Field X} (hw : S.Restricts g.proj w x) :
      S.bd w = c' ↔ S.Restricts r (S.bd x) c := by
    refine ⟨fun h => S.restricts_of_comp hr (S.restricts_bd x)
      (S.restricts_of_comp (X.isPL_incl.comp hr) hw (hcW h)), fun h => ?_⟩
    have h' := S.restricts_comp hw (S.restricts_comp (S.restricts_bd x) h)
    rw [hsW] at h'
    exact S.eq_of_restricts_surjective hsurj (S.restricts_of_comp hsPL (S.restricts_bd w) h') hc
  have hglue (x : {x : S.CornerField g r c // x.fst = x.snd}) :
      ∃ w : {w : S.Field W // S.bd w = c'}, S.Restricts g.proj w.1 x.1.toField := by
    obtain ⟨w, hw⟩ := S.exists_glue g x.1.toField x.1.fst
      (S.restricts_comp (S.restricts_bd _) x.1.restricts_fst)
      (x.2 ▸ S.restricts_comp (S.restricts_bd _) x.1.restricts_snd)
    exact ⟨⟨w, (key hw).2 x.1.restricts_rest⟩, hw⟩
  choose G hG using hglue
  have hG' (x w) : G x = w ↔ S.Restricts g.proj w.1 x.1.toField := ⟨fun h => h ▸ hG x, fun h =>
    Subtype.ext (S.eq_of_restricts_surjective g.proj_surjective (hG x) h)⟩
  have hrange (w : {w // S.bd w = c'}) {x} (hx : S.Restricts g.proj w.1 x) : ∃ y, G y = w := by
    obtain ⟨y, hy, hy'⟩ := (S.exists_restricts_proj_iff g x).1 ⟨w, hx⟩
    exact ⟨⟨⟨x, y, y, (key hx).1 w.2, S.restricts_of_comp g.isPL_fst (S.restricts_bd x) hy,
      S.restricts_of_comp g.isPL_snd (S.restricts_bd x) hy'⟩, rfl⟩, (hG' _ _).2 hx⟩
  refine ⟨G, fun x y hxy => Subtype.ext (CornerField.ext (S.restricts_unique (hG x) (hxy ▸ hG y))),
    hG', fun w => ⟨?_, fun ⟨x, hx⟩ => hrange w hx⟩, fun w => ?_⟩
  · rintro ⟨x, rfl⟩
    exact ⟨_, hG x⟩
  · obtain ⟨w', x, hx, hw⟩ := S.exists_eqvGen_glue g w.1 R r hr hr' h ⟨c, hcW w.2⟩
    have hw : ExtendedIsotopic S w.1 w' := hw
    obtain ⟨y, hy⟩ := hrange ⟨w', (bd_eq_of_extendedIsotopic hw).symm.trans w.2⟩ hx
    exact ⟨y, hy ▸ hw⟩

end Corners

/-- **Gluing without corners.**  If the seam has no boundary, then every field on the glued manifold
is glued from a field on `X`, up to extended isotopy. -/
theorem exists_extendedIsotopic_glueEquiv {X W : Manifold (k + 1)} (g : Gluing X W)
    (hg : g.seam.rim = ∅) (w : S.Field W) : ∃ x, ExtendedIsotopic S w (S.glueEquiv g x).1 := by
  have ho {f : g.seam → X.boundary} (hf : IsPL f) (hfi : Injective f) : IsClopen (range f) := by
    refine ⟨(isCompact_range hf.continuous).isClosed, isOpen_iff_mem_nhds.2 ?_⟩
    rintro _ ⟨p, rfl⟩
    exact (Manifold.range_mem_nhds_iff hf hfi).2 (hg ▸ notMem_empty p)
  have hA := ((ho g.isPL_fst g.fst_injective).union (ho g.isPL_snd g.snd_injective)).compl
  obtain ⟨R, r, hr⟩ := exists_isPiece_of_isClopen X.boundary hA
  have h : range r = closure (range g.fst ∪ range g.snd)ᶜ :=
    hr.range_eq.trans hA.isClosed.closure_eq.symm
  obtain ⟨s, hs, hsr⟩ := exists_lift W.isPL_incl W.incl_injective
    (g.isPL_proj.comp (X.isPL_incl.comp hr.isPL)) (g.proj_rest_mem_rim h)
  have hsi : Bijective s := by
    refine ⟨fun p q hpq => hr.injective ?_, fun b => ?_⟩
    · have hp := hr.range_eq.subset (mem_range_self p)
      rcases (g.proj_eq_iff _ _).1 ((hsr p).symm.trans ((congrArg W.incl hpq).trans (hsr q))) with
        h | ⟨y, ⟨h, -⟩ | ⟨h, -⟩⟩
      exacts [X.incl_injective h, (hp (.inl ⟨y, (X.incl_injective h).symm⟩)).elim,
        (hp (.inr ⟨y, (X.incl_injective h).symm⟩)).elim]
    · obtain ⟨q, hq⟩ := g.exists_rest_eq h (mem_range_self b)
      exact ⟨q, W.incl_injective ((hsr q).trans hq)⟩
  obtain ⟨e, rfl⟩ := exists_homeo_of_bijective hs hsi
  obtain ⟨c, hc⟩ := S.exists_restricts_homeo e (S.bd w)
  have hW : W.incl ∘ e = g.proj ∘ X.incl ∘ r := funext hsr
  obtain ⟨w', x, hx, hw⟩ := S.exists_eqvGen_glue g w R r hr.isPL hr.injective h
    ⟨c, hW ▸ S.restricts_comp (S.restricts_bd w) hc⟩
  refine ⟨⟨x, (S.exists_restricts_proj_iff g x).1 ⟨w', hx⟩⟩, ?_⟩
  rw [← S.eq_of_restricts_surjective g.proj_surjective hx (S.restricts_glueEquiv g ⟨x, _⟩)]
  exact hw

/-- **The restriction to `R` comes from gluing without corners.**  The boundary of `X` is glued,
without corners, from `R` and from two copies of the seam.  The fields on `X` that restrict to `c`
are those whose boundary value is glued from `c` and from some field on the copies of the seam. -/
theorem exists_cornerField_iff {X W : Manifold (k + 2)} (g : Gluing X W) {R : Manifold (k + 1)}
    {r : R → X.boundary} (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range g.fst ∪ range g.snd)ᶜ) :
    ∃ (T Z : Manifold (k + 1)) (i j : g.seam → T) (a : R → Z) (b : T → Z)
      (G : Gluing Z X.boundary), Manifold.IsSum i j ∧ Manifold.IsSum a b ∧ G.proj ∘ a = r ∧
        G.proj ∘ b ∘ i = g.fst ∧ G.proj ∘ b ∘ j = g.snd ∧ ∀ (c : S.Field R) (x : S.Field X),
          (∃ f : S.CornerField g r c, f.toField = x) ↔
            ∃ z, S.Restricts G.proj (S.bd x) z ∧ S.Restricts a z c := by
  obtain ⟨T, i, j, hij⟩ := exists_isSum g.seam g.seam
  obtain ⟨Z, a, b, hab⟩ := exists_isSum R T
  obtain ⟨u, e, e', hui, huj, hcov⟩ := g.exists_isCover_rest hr hr' h hij
  obtain ⟨G, rfl, rfl⟩ : ∃ G : Gluing Z X.boundary, G.proj ∘ a = r ∧ G.proj ∘ b = u :=
    ⟨gluingOfCover hab hcov, funext (gluingOfCover_proj_left hab hcov),
      funext (gluingOfCover_proj_right hab hcov)⟩
  refine ⟨T, Z, i, j, a, b, G, hij, hab, rfl, hui, huj, fun c x => ⟨?_, ?_⟩⟩
  · rintro ⟨f, rfl⟩
    obtain ⟨y, hy, hy'⟩ := S.exists_sum hij f.fst f.snd
    obtain ⟨z, hz, hz'⟩ := S.exists_sum hab c y
    exact ⟨z, S.restricts_sum hab hz hz' f.restricts_rest (S.restricts_sum hij hy hy'
      (hui ▸ f.restricts_fst) (huj ▸ f.restricts_snd)), hz⟩
  · rintro ⟨z, hz, hc⟩
    obtain ⟨t, ht⟩ := S.exists_restricts_summand (IsSum.symm hab) z
    obtain ⟨y, hy⟩ := S.exists_restricts_summand hij t
    obtain ⟨y', hy'⟩ := S.exists_restricts_summand (IsSum.symm hij) t
    have hu := S.restricts_comp hz ht
    exact ⟨⟨x, y, y', S.restricts_comp hz hc, hui ▸ S.restricts_comp hu hy,
      huj ▸ S.restricts_comp hu hy'⟩, rfl⟩

/-- **Gluing with corners**, in full.  The boundary of the glued manifold `W` is obtained from the
rest `R` of the boundary of `X` by gluing two copies of the boundary of the seam, without corners.
For every field `c'` on it that is glued from a field `c` on `R`, the fields on `X` that restrict
to `c` and have equal restrictions to the two copies of the seam embed in the fields on `W` with the
boundary value `c'`, and up to extended isotopy these are all fields. -/
theorem exists_gluing_corners (S : SystemOfFields n) {X W : Manifold (k + 2)} (g : Gluing X W)
    {R : Manifold (k + 1)} {r : R → X.boundary} (hr : IsPL r) (hr' : Injective r)
    (h : range r = closure (range g.fst ∪ range g.snd)ᶜ) :
    ∃ (g' : Gluing R W.boundary) (e : g'.seam.Homeo g.seam.boundary),
      (∀ q, W.incl (g'.proj q) = g.proj (X.incl (r q))) ∧
      (∀ p, r (R.incl (g'.fst p)) = g.fst (g.seam.incl (e p))) ∧
      (∀ p, r (R.incl (g'.snd p)) = g.snd (g.seam.incl (e p))) ∧
      ∀ (c' : S.Field W.boundary) (c : S.Field R), S.Restricts g'.proj c' c →
        ∃ G : {x : S.CornerField g r c // x.fst = x.snd} → {w : S.Field W // S.bd w = c'},
          Injective G ∧ (∀ x w, G x = w ↔ S.Restricts g.proj w.1 x.1.toField) ∧
            (∀ w : {w // S.bd w = c'}, w ∈ range G ↔ ∃ x, S.Restricts g.proj w.1 x) ∧
              ∀ w : {w // S.bd w = c'}, ∃ x, ExtendedIsotopic S w.1 (G x).1 :=
  let ⟨g', e, hs, h₁, h₂⟩ := g.exists_gluing_boundary hr hr' h
  ⟨g', e, hs, h₁, h₂, fun _ _ hc => exists_glue_corners hr hr' h hs hc⟩

section Naturality

variable {X X' Y W W' V : Manifold (k + 1)} {g : Gluing X W} {g' : Gluing X' W'}

/-- Gluing is compatible with **homeomorphisms**. -/
theorem restricts_proj_map {e : X.Homeo X'} {f : W.Homeo W'}
    (h : ∀ x, g'.proj (e x) = f (g.proj x)) {w : S.Field W} {x : S.Field X} :
    S.Restricts g'.proj (S.map f w) (S.map e x) ↔ S.Restricts g.proj w x := by
  have hef : g'.proj ∘ e = f ∘ g.proj := funext h
  constructor
  · intro hw
    exact S.restricts_of_comp g.isPL_proj (S.restricts_map f w)
      (hef ▸ S.restricts_comp hw (S.restricts_map e x))
  · intro hw
    have h' := S.restricts_comp (S.restricts_comp (S.restricts_map f w) hw)
      (S.restricts_map_symm e x)
    rwa [← hef, comp_assoc, show e ∘ e.symm = id from funext fun p => e.apply_symm_apply p,
      comp_id] at h'

/-- Gluing is compatible with **disjoint unions**. -/
theorem restricts_proj_iff_of_isSum {a : X → Y} {a' : X' → Y} (ha : Manifold.IsSum a a')
    {b : W → V} {b' : W' → V} (hb : Manifold.IsSum b b') {G : Gluing Y V}
    (h : ∀ x, G.proj (a x) = b (g.proj x)) (h' : ∀ x, G.proj (a' x) = b' (g'.proj x))
    {y : S.Field Y} {v : S.Field V} :
    S.Restricts G.proj v y ↔ S.Restricts g.proj (S.sumEquiv hb v).1 (S.sumEquiv ha y).1 ∧
      S.Restricts g'.proj (S.sumEquiv hb v).2 (S.sumEquiv ha y).2 := by
  have hG : G.proj ∘ a = b ∘ g.proj := funext h
  have hG' : G.proj ∘ a' = b' ∘ g'.proj := funext h'
  refine ⟨fun hv => ⟨S.restricts_of_comp g.isPL_proj (S.restricts_left hb v)
    (hG ▸ S.restricts_comp hv (S.restricts_left ha y)), S.restricts_of_comp g'.isPL_proj
    (S.restricts_right hb v) (hG' ▸ S.restricts_comp hv (S.restricts_right ha y))⟩, fun hv => ?_⟩
  exact S.restricts_sum ha (S.restricts_left ha y) (S.restricts_right ha y)
    (hG ▸ S.restricts_comp (S.restricts_left hb v) hv.1)
    (hG' ▸ S.restricts_comp (S.restricts_right hb v) hv.2)

end Naturality

end PLBlob.SystemOfFields

end
