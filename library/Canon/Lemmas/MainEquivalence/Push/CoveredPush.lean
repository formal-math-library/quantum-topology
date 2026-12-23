import Canon.Lemmas.MainEquivalence.Push.Cocycle
import Canon.Lemmas.MainEquivalence.Push.InducedFrom
import Canon.Lemmas.MainEquivalence.Push.PartPoints
import Canon.Lemmas.MainEquivalence.Torsors.CoveredFrames

/-!
# Reductions with a push, from frames on a cover

Let `P` be a closed subgroup of `G`, with a contraction, and `F` a torsor under `P`. Where a section
`s` of a line is invertible, let the torsor `E` under `G` be the one induced from `F`. If on a flat
cover there are frames of `E`, of `F` and of the line that correspond up to `λ (s)`, then `E` comes
from a torsor under `P` with the push `F` along `s`.

## Main results

* `MainEquivalence.exists_pushMap_of_cover`
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P G Y Y₀ U : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj G] [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom] (j : P ⟶ G)
  [IsMonHom j] {c : Contraction P} {L : SchemeTorsor (lineUnits k) Y} {s : SectionOfLine L}
  {E : SchemeTorsor G Y} {F : SchemeTorsor P Y₀} {q : Y ⟶ Y₀} {v : U ⟶ Y}

variable (F) in
/-- The map to the induced torsor at points. -/
theorem lift_act_toInducedAlong {T : Over (Spec (CommRingCat.of k))} (f : T ⟶ F.tot) (p : T ⟶ P) :
    (lift f p ≫ F.act) ≫ toInducedAlong j F =
      lift (f ≫ toInducedAlong j F) (p ≫ j) ≫ (inducedAlong j F).act := by
  rw [Category.assoc, act_toInducedAlong, comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]

section

variable
    (hv : ∀ {T : Over (Spec (CommRingCat.of k))} (l : T ⟶ L.tot) (u : T ⟶ lineUnits k),
      l ≫ s.toFun = u ≫ lineUnitsInclusion k → ∃ a, a ≫ v = l ≫ L.proj)
    (hs : HasRegularEquations ((lineZero k).comap s.toFun.left))
    (θ : MapOver (v ≫ q) (E.pullback v) (inducedAlong j F)) {W : Over (Spec (CommRingCat.of k))}
    {w : W ⟶ Y} {x : W ⟶ E.tot} (hx : x ≫ E.proj = w) {y : W ⟶ F.tot} (hy : y ≫ F.proj = w ≫ q)
    {l : W ⟶ L.tot} (hl : l ≫ L.proj = w)
    (h : ∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ W) (u : T ⟶ lineUnits k)
      (z : T ⟶ (E.pullback v).tot), a ≫ l ≫ s.toFun = u ≫ lineUnitsInclusion k →
        z ≫ E.pullbackFst v = a ≫ x →
          z ≫ θ.hom = (lift (a ≫ y) (u ≫ c.cocharacter) ≫ F.act) ≫ toInducedAlong j F)

include hv hx hl h

/-- The changes of the frames at points where the section is invertible. -/
theorem cocharacter_mul_eq {T : Over (Spec (CommRingCat.of k))} {a b : T ⟶ W} {g : T ⟶ G}
    (hg : lift (a ≫ x) g ≫ E.act = b ≫ x) {p : T ⟶ P} (hp : lift (a ≫ y) p ≫ F.act = b ≫ y)
    {e : T ⟶ lineUnits k} (he : lift (a ≫ l) e ≫ L.act = b ≫ l) {u : T ⟶ lineUnits k}
    (hu : a ≫ l ≫ s.toFun = u ≫ lineUnitsInclusion k) :
    (u ≫ c.cocharacter ≫ j) * g = (p * ((u * e⁻¹) ≫ c.cocharacter)) ≫ j := by
  obtain ⟨r, hr⟩ := hv (a ≫ l) u ((Category.assoc _ _ _).trans hu)
  let z : T ⟶ (E.pullback v).tot := (E.isPullback_pullbackFst v).lift (a ≫ x) r (by
    rw [Category.assoc, hx, hr, Category.assoc, hl])
  have hz : z ≫ E.pullbackFst v = a ≫ x := IsPullback.lift_fst ..
  have hz' : (lift z g ≫ (E.pullback v).act) ≫ E.pullbackFst v = b ≫ x := by
    rw [Category.assoc, E.act_pullbackFst, comp_lift_assoc, lift_fst_assoc, lift_snd, hz, hg]
  have hu' : b ≫ l ≫ s.toFun = (u * e⁻¹) ≫ lineUnitsInclusion k := by
    refine eq_of_mul_lineUnitsInclusion e ?_
    rw [← mul_comp_lineUnitsInclusion, inv_mul_cancel_right, ← hu, ← Category.assoc b, ← he,
      ← Category.assoc a, ← s.lift_act_mul (a ≫ l) e, Category.assoc]
  have h₁ := h b _ _ hu' hz'
  rw [Category.assoc, θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, h a u z hu hz] at h₁
  refine (inducedAlong j F).eq_of_lift_comp_act_eq (r := (a ≫ y) ≫ toInducedAlong j F) ?_
  rw [SchemeTorsor.lift_mul_act, ← Category.assoc u, ← lift_act_toInducedAlong, h₁,
    ← lift_act_toInducedAlong, SchemeTorsor.lift_mul_act, hp]

include hs hy in
/-- **The changes of the frames** are those of a torsor under `P` and of its push. -/
theorem exists_mul_cocharacter_eq [IsAffineHom P.hom] [IsClosedImmersion j.left] [Flat w.left]
    [Flat l.left] {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ W) (hab : a ≫ w = b ≫ w) :
    ∃ p : T ⟶ P, lift (a ≫ x) (p ≫ j) ≫ E.act = b ≫ x ∧ ∀ e : T ⟶ lineUnits k,
      lift (a ≫ l) e ≫ L.act = b ≫ l → lift (a ≫ y)
        ((lift (a ≫ l ≫ s.toFun) p ≫ c.act) * (e ≫ c.cocharacter)) ≫ F.act = b ≫ y := by
  have := c.isMonHom
  have : Mono j.left := inferInstance
  have : Mono j := Over.mono_of_mono_left j
  -- the overlap
  let V := Limits.pullback w w
  let a₀ : V ⟶ W := Limits.pullback.fst w w
  let b₀ : V ⟶ W := Limits.pullback.snd w w
  have h₀ : a₀ ≫ w = b₀ ≫ w := Limits.pullback.condition
  have : Flat a₀.left := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback w w).map (Over.forget _)).flip ‹Flat w.left›
  have hV : HasRegularEquations ((lineZero k).comap (a₀ ≫ l ≫ s.toFun).left) := by
    have h₁ := hs.comap (a₀.left ≫ l.left)
    rwa [← Scheme.IdealSheafData.comap_comp] at h₁
  obtain ⟨g, hg⟩ := E.exists_lift_comp_act_eq (r := a₀ ≫ x) (s := b₀ ≫ x) (by
    rw [Category.assoc, Category.assoc, hx, h₀])
  obtain ⟨p, hp⟩ := F.exists_lift_comp_act_eq (r := a₀ ≫ y) (s := b₀ ≫ y) (by
    rw [Category.assoc, Category.assoc, hy, reassoc_of% h₀])
  obtain ⟨e, he⟩ := L.exists_lift_comp_act_eq (r := a₀ ≫ l) (s := b₀ ≫ l) (by
    rw [Category.assoc, Category.assoc, hl, h₀])
  have key {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ V) (u : T ⟶ lineUnits k)
      (hu : t ≫ a₀ ≫ l ≫ s.toFun = u ≫ lineUnitsInclusion k) := cocharacter_mul_eq j hv θ hx hl h
    (a := t ≫ a₀) (b := t ≫ b₀) (g := t ≫ g) (p := t ≫ p) (e := t ≫ e) (u := u)
      (by simpa [comp_lift_assoc] using t ≫= hg) (by simpa [comp_lift_assoc] using t ≫= hp)
      (by simpa [comp_lift_assoc] using t ≫= he) (by simpa using hu)
  obtain ⟨p', hp'⟩ := hV.exists_lift (i := j) (f := g) fun t u hu =>
    ⟨(u ≫ c.cocharacter)⁻¹ * ((t ≫ p) * ((u * (t ≫ e)⁻¹) ≫ c.cocharacter)),
      mul_left_cancel (a := (u ≫ c.cocharacter) ≫ j) (by
        rw [← MonObj.mul_comp, mul_inv_cancel_left, ← key t u hu, Category.assoc])⟩
  have hy' : lift (a₀ ≫ y) ((lift (a₀ ≫ l ≫ s.toFun) p' ≫ c.act) * (e ≫ c.cocharacter)) ≫ F.act =
      b₀ ≫ y := by
    refine hV.torsor_hom_ext ?_ fun t u hu => ?_
    · rw [Category.assoc, F.act_proj, lift_fst_assoc, Category.assoc, Category.assoc, hy,
        reassoc_of% h₀]
    · have h₁ : (u ≫ c.cocharacter) * (t ≫ p') =
          (t ≫ p) * ((u * (t ≫ e)⁻¹) ≫ c.cocharacter) := by
        rw [← cancel_mono j, ← key t u hu, MonObj.mul_comp, Category.assoc, Category.assoc, hp']
      have h₂ : (t ≫ e ≫ c.cocharacter) * ((u * (t ≫ e)⁻¹) ≫ c.cocharacter) =
          u ≫ c.cocharacter := by
        rw [← Category.assoc, ← MonObj.mul_comp, mul_comm, inv_mul_cancel_right]
      rw [← hp, comp_lift_assoc, comp_lift_assoc]
      congr 2
      rw [MonObj.comp_mul, comp_lift_assoc, hu, c.units_act, h₁, ← h₂]
      group
  let t : T ⟶ V := Limits.pullback.lift a b hab
  have ha : t ≫ a₀ = a := Limits.pullback.lift_fst _ _ _
  have hb : t ≫ b₀ = b := Limits.pullback.lift_snd _ _ _
  refine ⟨t ≫ p', ?_, fun e' he' => ?_⟩
  · have h₁ := t ≫= hg
    rwa [comp_lift_assoc, reassoc_of% ha, reassoc_of% hb, ← hp', ← Category.assoc t] at h₁
  · obtain rfl : t ≫ e = e' := L.eq_of_lift_comp_act_eq (r := a ≫ l) (by
      rw [he', ← hb, Category.assoc, ← he, comp_lift_assoc, reassoc_of% ha])
    have h₁ := t ≫= hy'
    rwa [comp_lift_assoc, MonObj.comp_mul, comp_lift_assoc, reassoc_of% ha, reassoc_of% ha,
      reassoc_of% hb, ← Category.assoc t e] at h₁

include hs hy in
/-- The claim for a flat frame of the line. -/
theorem exists_pushMap_of_flat [Mono v] [IsAffineHom P.hom] [Flat P.hom]
    [LocallyOfFinitePresentation P.hom] [IsClosedImmersion j.left] [Flat w.left]
    [Surjective w.left] [LocallyOfFinitePresentation w.left] [Flat l.left] :
    ∃ (Q : SchemeTorsor P Y) (m : MapOver (𝟙 Y) (inducedAlong j Q) E) (p : PushMap c s Q q F),
      p.IsInducedFrom j m θ := by
  have : Mono j.left := inferInstance
  have : Mono j := Over.mono_of_mono_left j
  have hK {T : Over (Spec (CommRingCat.of k))} (a b : T ⟶ W) (hab : a ≫ w = b ≫ w) :=
    exists_mul_cocharacter_eq j hv hs θ hx hy hl h a b hab
  obtain ⟨Q, n, t, hn, hn', ht⟩ := SchemeTorsor.exists_reduction_of_cover w j x hx
    fun a b hab => (hK a b hab).imp fun p hp => hp.1
  have hn₀ {T : Over (Spec (CommRingCat.of k))} (f : T ⟶ Q.tot) (g : T ⟶ P) :
      (lift f g ≫ Q.act) ≫ n = lift (f ≫ n) (g ≫ j) ≫ E.act := by
    rw [Category.assoc, hn', comp_lift_assoc, lift_fst_assoc, lift_snd_assoc]
  have htw : t ≫ Q.proj = w := by rw [← hn, reassoc_of% ht, hx]
  let r : W ⟶ (Q.prod L).tot := (Q.isPullback_prodFst L).lift t l (htw.trans hl.symm)
  have hr₁ : r ≫ Q.prodFst L = t := IsPullback.lift_fst ..
  have hr₂ : r ≫ Q.prodSnd L = l := IsPullback.lift_snd ..
  have hr : r ≫ (Q.prod L).proj = w := by rw [Q.prod_proj, reassoc_of% hr₁, htw]
  obtain ⟨p, hp⟩ := SchemeTorsor.exists_cocycleMap_of_cover w (isCocycle_pushCocycle c s Q) r hr y
    hy fun {T} a b g hg => by
      obtain ⟨g, e, rfl⟩ : ∃ g' e, lift g' e = g := ⟨g ≫ fst _ _, g ≫ snd _ _, by simp⟩
      have h₁ : lift (a ≫ t) g ≫ Q.act = b ≫ t := by
        simpa [comp_lift_assoc, SchemeTorsor.act_prodFst, hr₁] using congrArg (· ≫ Q.prodFst L) hg
      have h₂ : lift (a ≫ l) e ≫ L.act = b ≫ l := by
        simpa [comp_lift_assoc, SchemeTorsor.act_prodSnd, hr₂] using congrArg (· ≫ Q.prodSnd L) hg
      obtain ⟨g', h₃, h₄⟩ := hK a b (by
        rw [← htw, ← Category.assoc b, ← h₁, Category.assoc (lift _ _), Q.lift_act_proj,
          Category.assoc])
      obtain rfl : g' = g := (cancel_mono j).1 (E.eq_of_lift_comp_act_eq (r := a ≫ x) (by
        rw [h₃, ← ht, ← Category.assoc a, ← hn₀, h₁, Category.assoc]))
      rw [lift_pushCocycle, Category.assoc, reassoc_of% hr₂]
      exact h₄ e h₂
  obtain ⟨m, hm, -⟩ := SchemeTorsor.existsUnique_mapOver_of_equivariant (E := Q) (F := E)
    (q := 𝟙 Y) (toInducedAlong_proj j Q) (act_toInducedAlong j Q) (h := n)
    (hn.trans (Category.comp_id _).symm) hn'
  refine ⟨Q, m, p, fun {T} x' u z hu hz => ?_⟩
  refine hom_ext_of_cover w (x' ≫ (Q.prod L).proj) fun {T'} b a hab => ?_
  obtain ⟨g, hg⟩ := (Q.prod L).exists_lift_comp_act_eq (r := a ≫ r) (s := b ≫ x') (by
    rw [Category.assoc, hr, ← hab, Category.assoc])
  obtain ⟨g, e, rfl⟩ : ∃ g' e, lift g' e = g := ⟨g ≫ fst _ _, g ≫ snd _ _, by simp⟩
  have h₁ : lift (a ≫ t) g ≫ Q.act = b ≫ x' ≫ Q.prodFst L := by
    simpa [comp_lift_assoc, SchemeTorsor.act_prodFst, hr₁] using congrArg (· ≫ Q.prodFst L) hg
  have h₂ : lift (a ≫ l) e ≫ L.act = b ≫ x' ≫ Q.prodSnd L := by
    simpa [comp_lift_assoc, SchemeTorsor.act_prodSnd, hr₂] using congrArg (· ≫ Q.prodSnd L) hg
  have hσ : a ≫ l ≫ s.toFun = ((b ≫ u) * e) ≫ lineUnitsInclusion k := by
    rw [mul_comp_lineUnitsInclusion, Category.assoc, ← hu, ← Category.assoc a, ← s.lift_act_mul,
      reassoc_of% h₂]
  have h₃ := PushMap.act_units p hg (u := (b ≫ u) * e) (u' := b ≫ u)
    (by rw [Category.assoc, reassoc_of% hr₂, hσ]) (by rw [Category.assoc, hu, Category.assoc])
  obtain ⟨y', hy'⟩ := hv (a ≫ l) _ ((Category.assoc _ _ _).trans hσ)
  let z' : T' ⟶ (E.pullback v).tot := (E.isPullback_pullbackFst v).lift (a ≫ x) y' (by
    rw [Category.assoc, hx, hy', Category.assoc, hl])
  have hz' : z' ≫ E.pullbackFst v = a ≫ x := IsPullback.lift_fst ..
  have hz'' : b ≫ z = lift z' (g ≫ j) ≫ (E.pullback v).act := by
    have : Mono (E.pullbackFst v) := ⟨fun f f' e => (E.isPullback_pullbackFst v).hom_ext e (by
      rw [← cancel_mono v, Category.assoc, Category.assoc, ← E.pullbackFst_proj, reassoc_of% e])⟩
    rw [← cancel_mono (E.pullbackFst v), Category.assoc, hz, hm, Category.assoc, E.act_pullbackFst,
      comp_lift_assoc, lift_fst_assoc, lift_snd, hz', ← ht, ← Category.assoc a, ← hn₀, h₁]
    simp only [Category.assoc]
  rw [reassoc_of% hz'', θ.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, h a _ z' hσ hz',
    ← lift_act_toInducedAlong]
  have h₄ : b ≫ lift (x' ≫ p.hom) (u ≫ c.cocharacter) ≫ F.act =
      lift (lift (a ≫ y) (((b ≫ u) * e) ≫ c.cocharacter) ≫ F.act) g ≫ F.act := by
    rw [comp_lift_assoc, ← Category.assoc b, ← Category.assoc b, h₃, Category.assoc a, hp]
  rw [← h₄, Category.assoc]

end

/-- **Reductions with a push, from frames on a cover.** -/
theorem exists_pushMap_of_cover [IsAffineHom P.hom] [Flat P.hom] [LocallyOfFinitePresentation P.hom]
    [IsClosedImmersion j.left] [Mono v]
    (hv : ∀ {T : Over (Spec (CommRingCat.of k))} (l : T ⟶ L.tot) (u : T ⟶ lineUnits k),
      l ≫ s.toFun = u ≫ lineUnitsInclusion k → ∃ a, a ≫ v = l ≫ L.proj)
    (hs : HasRegularEquations ((lineZero k).comap s.toFun.left))
    (θ : MapOver (v ≫ q) (E.pullback v) (inducedAlong j F)) {W : Over (Spec (CommRingCat.of k))}
    (w : W ⟶ Y) [Flat w.left] [Surjective w.left] [LocallyOfFinitePresentation w.left]
    (x : W ⟶ E.tot) (hx : x ≫ E.proj = w) (y : W ⟶ F.tot) (hy : y ≫ F.proj = w ≫ q)
    (l : W ⟶ L.tot) (hl : l ≫ L.proj = w)
    (h : ∀ {T : Over (Spec (CommRingCat.of k))} (a : T ⟶ W) (u : T ⟶ lineUnits k)
      (z : T ⟶ (E.pullback v).tot), a ≫ l ≫ s.toFun = u ≫ lineUnitsInclusion k →
        z ≫ E.pullbackFst v = a ≫ x →
          z ≫ θ.hom = (lift (a ≫ y) (u ≫ c.cocharacter) ≫ F.act) ≫ toInducedAlong j F) :
    ∃ (Q : SchemeTorsor P Y) (m : MapOver (𝟙 Y) (inducedAlong j Q) E) (p : PushMap c s Q q F),
      p.IsInducedFrom j m θ := by
  have := c.isMonHom
  have := L.flat
  have := L.surjective
  have := L.locallyOfFinitePresentation
  -- the cover by all frames of the line
  let a₀ : Limits.pullback w L.proj ⟶ W := Limits.pullback.fst _ _
  let l' : Limits.pullback w L.proj ⟶ L.tot := Limits.pullback.snd _ _
  have h₀ : a₀ ≫ w = l' ≫ L.proj := Limits.pullback.condition
  have hp := (IsPullback.of_hasPullback w L.proj).map (Over.forget _)
  have : Flat l'.left := MorphismProperty.of_isPullback hp ‹Flat w.left›
  have : Flat a₀.left := MorphismProperty.of_isPullback hp.flip ‹Flat L.proj.left›
  have : Surjective a₀.left := MorphismProperty.of_isPullback hp.flip ‹Surjective L.proj.left›
  have : LocallyOfFinitePresentation a₀.left :=
    MorphismProperty.of_isPullback hp.flip ‹LocallyOfFinitePresentation L.proj.left›
  have : Flat (a₀ ≫ w).left := inferInstanceAs (Flat (a₀.left ≫ w.left))
  have : Surjective (a₀ ≫ w).left := inferInstanceAs (Surjective (a₀.left ≫ w.left))
  have : LocallyOfFinitePresentation (a₀ ≫ w).left :=
    inferInstanceAs (LocallyOfFinitePresentation (a₀.left ≫ w.left))
  obtain ⟨e, he⟩ := L.exists_lift_comp_act_eq (r := a₀ ≫ l) (s := l') (by
    rw [Category.assoc, hl, h₀])
  refine exists_pushMap_of_flat j hv hs θ (w := a₀ ≫ w) (x := a₀ ≫ x) (by rw [Category.assoc, hx])
    (y := lift (a₀ ≫ y) (e ≫ c.cocharacter) ≫ F.act)
    (by rw [Category.assoc, F.lift_act_proj, Category.assoc, hy, Category.assoc]) (l := l') h₀.symm
    fun {T} a u z hu hz => ?_
  have h₁ : (a ≫ a₀) ≫ l ≫ s.toFun = (u * (a ≫ e)) ≫ lineUnitsInclusion k := by
    rw [mul_comp_lineUnitsInclusion, ← hu]
    have h₂ := a ≫= s.lift_act_mul (a₀ ≫ l) e
    rw [reassoc_of% he] at h₂
    simpa [MonObj.comp_mul] using h₂.symm
  rw [h (a ≫ a₀) _ z h₁ (hz.trans (Category.assoc _ _ _).symm), mul_comm, MonObj.mul_comp,
    SchemeTorsor.lift_mul_act, comp_lift_assoc, Category.assoc a, Category.assoc a]

end MainEquivalence

end
