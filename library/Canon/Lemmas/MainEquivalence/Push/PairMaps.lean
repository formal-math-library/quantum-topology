import Canon.Lemmas.MainEquivalence.Push.Cocycle
import Canon.Lemmas.MainEquivalence.Push.CocycleMap

/-!
# Maps of pushes

A push of a torsor along a section of a line is a map from the pairs of a point of the torsor and a
frame of the line. Homomorphisms of groups with contractions and base changes map such pairs and
respect the pushes.

## Main definitions

* `MainEquivalence.pairs`: maps of pairs.
* `MainEquivalence.pushPairs`: pushes from the pairs for another torsor.
* `MainEquivalence.pushBaseChange`: the push of a base change.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver CocycleMap)
open scoped MonObj

namespace AlgebraicGeometry.SchemeTorsor.CocycleMap

variable {B : Scheme.{u}} {G G' G'' : Over B} [GrpObj G] [GrpObj G'] [GrpObj G'']
  {Y Y' Y'' : Over B} {E : SchemeTorsor G Y'} {κ : E.tot ⊗ G ⟶ G'} {q : Y' ⟶ Y}
  {F : SchemeTorsor G' Y}

/-- The composite with the map to an induced torsor. -/
def induced [IsAffineHom G''.hom] [Flat G''.hom] [LocallyOfFinitePresentation G''.hom]
    (t : E.CocycleMap κ q F) (π : G' ⟶ G'') [IsMonHom π] :
    E.CocycleMap (κ ≫ π) q (inducedAlong π F) where
  hom := t.hom ≫ toInducedAlong π F
  hom_proj := by rw [Category.assoc, toInducedAlong_proj, t.hom_proj]
  act_hom := by
    rw [← Category.assoc, t.act_hom, Category.assoc, act_toInducedAlong, comp_lift_assoc]
    simp

/-- The composite with a map of torsors along a homomorphism. -/
def precomp (t : E.CocycleMap κ q F) {E' : SchemeTorsor G'' Y''} {ρ : G'' ⟶ G} {f : Y'' ⟶ Y'}
    (m : E'.tot ⟶ E.tot) (hm : m ≫ E.proj = E'.proj ≫ f)
    (hact : E'.act ≫ m = lift (fst _ _ ≫ m) (snd _ _ ≫ ρ) ≫ E.act) {q' : Y'' ⟶ Y}
    (hq : f ≫ q = q') : E'.CocycleMap ((m ⊗ₘ ρ) ≫ κ) q' F where
  hom := m ≫ t.hom
  hom_proj := by rw [Category.assoc, t.hom_proj, reassoc_of% hm, hq]
  act_hom := by
    rw [← Category.assoc, hact, Category.assoc, t.act_hom, comp_lift_assoc]
    simp [← lift_fst_comp_snd_comp]

/-- The composite with a map of torsors. -/
def comp (t : E.CocycleMap κ q F) {Y₁ : Over B} {f : Y ⟶ Y₁} {F₁ : SchemeTorsor G' Y₁}
    (m : MapOver f F F₁) : E.CocycleMap κ (q ≫ f) F₁ where
  hom := t.hom ≫ m.hom
  hom_proj := by rw [Category.assoc, m.isPullback.w, reassoc_of% t.hom_proj]
  act_hom := by
    rw [← Category.assoc, t.act_hom, Category.assoc, m.act_hom, comp_lift_assoc]
    simp

/-- Maps out of the torsor induced along a cocycle are determined by their composites. -/
theorem hom_ext {T : SchemeTorsor G' Y'} (t : E.CocycleMap κ (𝟙 Y') T) {q' : Y' ⟶ Y} (hq : q = q')
    {m : MapOver q T F} {m' : MapOver q' T F} (h : t.hom ≫ m.hom = t.hom ≫ m'.hom) :
    m.hom = m'.hom := by
  subst hq
  exact congrArg MapOver.hom ((t.existsUnique_mapOver { t.comp m' with
    hom_proj := (t.comp m').hom_proj.trans (by rw [Category.id_comp]) }).unique h rfl)

/-- The map out of an induced torsor is natural. -/
theorem inducedMapOver_comp [IsAffineHom G''.hom] [Flat G''.hom]
    [LocallyOfFinitePresentation G''.hom] {T : SchemeTorsor G' Y'} (t : E.CocycleMap κ (𝟙 Y') T)
    {π : G' ⟶ G''} [IsMonHom π] {Y₀ : Over B} {F₀ : SchemeTorsor G'' Y₀} (m₀ : MapOver q T F)
    {q₀ : Y ⟶ Y₀} (n₀ : MapOver q₀ (inducedAlong π F) F₀) {q₁ : Y' ⟶ Y₀} (hq : q ≫ q₀ = q₁)
    (m : MapOver q₁ (inducedAlong π T) F₀) (h : (t.hom ≫ m₀.hom) ≫ toInducedAlong π F ≫ n₀.hom =
      (t.hom ≫ toInducedAlong π T) ≫ m.hom) : (inducedMapOver π m₀).hom ≫ n₀.hom = m.hom :=
  (t.induced π).hom_ext (m := (inducedMapOver π m₀).compOver n₀ hq) rfl <| by
    refine Eq.trans ?_ h
    change (t.hom ≫ toInducedAlong π T) ≫ (inducedMapOver π m₀).hom ≫ n₀.hom = _
    rw [Category.assoc, toInducedAlong_inducedMapOver_assoc, Category.assoc]

end AlgebraicGeometry.SchemeTorsor.CocycleMap

namespace AlgebraicGeometry.SchemeTorsor

variable {B : Scheme.{u}} {G G' : Over B} [GrpObj G] [GrpObj G'] {π : G ⟶ G'} [IsMonHom π]
  [IsAffineHom G'.hom] [Flat G'.hom] [LocallyOfFinitePresentation G'.hom] {Y Y' : Over B}

/-- A map out of an induced torsor is equivariant along the homomorphism. -/
theorem act_toInducedAlong_comp (Q : SchemeTorsor G Y') {F : SchemeTorsor G' Y} {f : Y' ⟶ Y}
    (m : MapOver f (inducedAlong π Q) F) : Q.act ≫ toInducedAlong π Q ≫ m.hom =
      lift (fst _ _ ≫ toInducedAlong π Q ≫ m.hom) (snd _ _ ≫ π) ≫ F.act := by
  rw [← Category.assoc, act_toInducedAlong, Category.assoc, m.act_hom, comp_lift_assoc]
  simp

/-- The map to an induced torsor is natural. -/
theorem comp_toInducedAlong_comp {Y₀ : Over B} {E : SchemeTorsor G Y} {E' : SchemeTorsor G Y'}
    {F : SchemeTorsor G' Y₀} {f : Y' ⟶ Y} (m : MapOver f E' E) {q : Y ⟶ Y₀}
    (h : MapOver q (inducedAlong π E) F) {q' : Y' ⟶ Y₀} (w : f ≫ q = q') :
    m.hom ≫ toInducedAlong π E ≫ h.hom =
      toInducedAlong π E' ≫ ((inducedMapOver π m).compOver h w).hom :=
  (toInducedAlong_inducedMapOver_assoc m _).symm

end AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

variable {k : Type u} [CommRing k] {P M Y Y' Y₀ : Over (Spec (CommRingCat.of k))} [GrpObj P]
  [GrpObj M] {π : P ⟶ M} {c : Contraction P} {c' : Contraction M} {E : SchemeTorsor P Y'}
  {F : SchemeTorsor M Y} {f : Y' ⟶ Y} {e : E.tot ⟶ F.tot} {L : SchemeTorsor (lineUnits k) Y}
  {L' : SchemeTorsor (lineUnits k) Y'}

/-- The map of the pairs of a point of a torsor and a frame of a line. -/
def pairs (he : e ≫ F.proj = E.proj ≫ f) (l : MapOver f L' L) :
    (E.prod L').tot ⟶ (F.prod L).tot :=
  (F.isPullback_prodFst L).lift (E.prodFst _ ≫ e) (E.prodSnd _ ≫ l.hom) (by
    rw [Category.assoc, he, Category.assoc, l.isPullback.w, ← Category.assoc,
      (E.isPullback_prodFst _).w, Category.assoc])

variable (he : e ≫ F.proj = E.proj ≫ f) (l : MapOver f L' L)

@[reassoc]
theorem pairs_fst : pairs he l ≫ F.prodFst L = E.prodFst _ ≫ e :=
  (F.isPullback_prodFst L).lift_fst _ _ _

@[reassoc]
theorem pairs_snd : pairs he l ≫ F.prodSnd L = E.prodSnd _ ≫ l.hom :=
  (F.isPullback_prodFst L).lift_snd _ _ _

theorem pairs_proj : pairs he l ≫ (F.prod L).proj = (E.prod L').proj ≫ f := by
  rw [SchemeTorsor.prod_proj, pairs_fst_assoc, he, SchemeTorsor.prod_proj, Category.assoc]

/-- Maps of pairs compose. -/
theorem pairs_comp {N Y₁ : Over (Spec (CommRingCat.of k))} [GrpObj N] {F₁ : SchemeTorsor N Y₁}
    {L₁ : SchemeTorsor (lineUnits k) Y₁} {f₁ : Y ⟶ Y₁} {e₁ : F.tot ⟶ F₁.tot}
    (he₁ : e₁ ≫ F₁.proj = F.proj ≫ f₁) (l₁ : MapOver f₁ L L₁) {f₂ : Y' ⟶ Y₁} {e₂ : E.tot ⟶ F₁.tot}
    (he₂ : e₂ ≫ F₁.proj = E.proj ≫ f₂) (l₂ : MapOver f₂ L' L₁) (h : e ≫ e₁ = e₂)
    (h' : l.hom ≫ l₁.hom = l₂.hom) : pairs he l ≫ pairs he₁ l₁ = pairs he₂ l₂ := by
  apply (F₁.isPullback_prodFst L₁).hom_ext
  · rw [Category.assoc, pairs_fst, pairs_fst_assoc, h, pairs_fst]
  · rw [Category.assoc, pairs_snd, pairs_snd_assoc, h', pairs_snd]

/-- Composites with the map of pairs are determined by both parts. -/
theorem pairs_comp_eq {N Z : Over (Spec (CommRingCat.of k))} [GrpObj N] {T : SchemeTorsor N Z}
    {K : SchemeTorsor (lineUnits k) Z} {r : (F.prod L).tot ⟶ (T.prod K).tot}
    {r' : (E.prod L').tot ⟶ (T.prod K).tot} {e₁ : F.tot ⟶ T.tot} {e₂ : E.tot ⟶ T.tot}
    {l₁ : L.tot ⟶ K.tot} {l₂ : L'.tot ⟶ K.tot} (hr₁ : r ≫ T.prodFst K = F.prodFst L ≫ e₁)
    (hr₂ : r ≫ T.prodSnd K = F.prodSnd L ≫ l₁) (hr₁' : r' ≫ T.prodFst K = E.prodFst L' ≫ e₂)
    (hr₂' : r' ≫ T.prodSnd K = E.prodSnd L' ≫ l₂) (h₁ : e ≫ e₁ = e₂) (h₂ : l.hom ≫ l₁ = l₂) :
    pairs he l ≫ r = r' := by
  apply (T.isPullback_prodFst K).hom_ext
  · rw [Category.assoc, hr₁, pairs_fst_assoc, h₁, hr₁']
  · rw [Category.assoc, hr₂, pairs_snd_assoc, h₂, hr₂']

/-- A map out of the pairs that factors through `T` factors through it after base change. -/
theorem comp_eq_of_pairs_comp {N Z S S₀ : Over (Spec (CommRingCat.of k))} [GrpObj N]
    {T : SchemeTorsor N Z} {K : SchemeTorsor (lineUnits k) Z} {r : (F.prod L).tot ⟶ (T.prod K).tot}
    {r' : (E.prod L').tot ⟶ (T.prod K).tot} {e₁ : F.tot ⟶ T.tot} {e₂ : E.tot ⟶ T.tot}
    {l₁ : L.tot ⟶ K.tot} {l₂ : L'.tot ⟶ K.tot} {p : (F.prod L).tot ⟶ S} {p' : (E.prod L').tot ⟶ S}
    {e₀ : S ⟶ S₀} {w : (T.prod K).tot ⟶ S₀} (hp : p ≫ e₀ = r ≫ w) (hp' : pairs he l ≫ p = p')
    (hr₁ : r ≫ T.prodFst K = F.prodFst L ≫ e₁) (hr₂ : r ≫ T.prodSnd K = F.prodSnd L ≫ l₁)
    (hr₁' : r' ≫ T.prodFst K = E.prodFst L' ≫ e₂) (hr₂' : r' ≫ T.prodSnd K = E.prodSnd L' ≫ l₂)
    (h₁ : e ≫ e₁ = e₂) (h₂ : l.hom ≫ l₁ = l₂) : p' ≫ e₀ = r' ≫ w := by
  rw [← hp', Category.assoc, hp, ← Category.assoc, pairs_comp_eq he l hr₁ hr₂ hr₁' hr₂' h₁ h₂]

/-- The map of pairs is equivariant. -/
theorem act_pairs (he' : E.act ≫ e = lift (fst _ _ ≫ e) (snd _ _ ≫ π) ≫ F.act) :
    (E.prod L').act ≫ pairs he l =
      lift (fst _ _ ≫ pairs he l) (snd _ _ ≫ π ▷ lineUnits k) ≫ (F.prod L).act := by
  apply (F.isPullback_prodFst L).hom_ext
  · rw [Category.assoc, pairs_fst, SchemeTorsor.act_prodFst_assoc, he', Category.assoc,
      SchemeTorsor.act_prodFst, comp_lift_assoc, comp_lift_assoc]
    simp [pairs_fst]
  · rw [Category.assoc, pairs_snd, SchemeTorsor.act_prodSnd_assoc, Category.assoc,
      SchemeTorsor.act_prodSnd, l.act_hom, comp_lift_assoc, comp_lift_assoc]
    simp [pairs_snd]

variable [IsMonHom π] {s : SectionOfLine L} {s' : SectionOfLine L'}

/-- The cocycle of the push respects homomorphisms of groups with contractions. -/
theorem pushCocycle_comp (hc : c.IsCompatible c' π) (hs : l.hom ≫ s.toFun = s'.toFun) :
    pushCocycle c s' E ≫ π = (pairs he l ⊗ₘ π ▷ lineUnits k) ≫ pushCocycle c' s F := by
  refine (MonObj.mul_comp _ _ _).trans ((congrArg₂ (· * ·) ?_ ?_).trans
    (MonObj.comp_mul _ _ _).symm)
  · rw [Category.assoc, hc.act_comp, lift_whiskerLeft_assoc, comp_lift_assoc]
    refine congrArg (· ≫ c'.act) (congrArg₂ lift ?_ ?_)
    · rw [tensorHom_fst_assoc, pairs_snd_assoc, hs]
    · simp
  · simp [hc.cocharacter_comp]

/-- A push from the pairs for another torsor. -/
def pushPairs {q : Y ⟶ Y₀} {F₀ : SchemeTorsor M Y₀} (h : PushMap c' s F q F₀)
    (he' : E.act ≫ e = lift (fst _ _ ≫ e) (snd _ _ ≫ π) ≫ F.act) (hc : c.IsCompatible c' π)
    (hs : l.hom ≫ s.toFun = s'.toFun) {q' : Y' ⟶ Y₀} (hq : f ≫ q = q') :
    (E.prod L').CocycleMap (pushCocycle c s' E ≫ π) q' F₀ where
  hom := pairs he l ≫ h.hom
  hom_proj := (CocycleMap.precomp h _ (pairs_proj he l) (act_pairs he l he') hq).hom_proj
  act_hom := by
    rw [pushCocycle_comp he l hc hs]
    exact (CocycleMap.precomp h _ (pairs_proj he l) (act_pairs he l he') hq).act_hom

/-- The trivial homomorphism of contractions. -/
theorem Contraction.isCompatible_id (c : Contraction P) : c.IsCompatible c (𝟙 P) where
  cocharacter_comp := Category.comp_id _
  act_comp := by simp

/-- The push of a base change. -/
def pushBaseChange {E F : SchemeTorsor P _} {s : SectionOfLine L} {s' : SectionOfLine L'}
    {q : Y ⟶ Y₀} {F₀ : SchemeTorsor P Y₀} (h : PushMap c s F q F₀) (e : MapOver f E F)
    (l : MapOver f L' L) (hs : l.hom ≫ s.toFun = s'.toFun) {q' : Y' ⟶ Y₀} (hq : f ≫ q = q') :
    PushMap c s' E q' F₀ :=
  let p := pushPairs e.isPullback.w l h (π := 𝟙 P) (by simpa using e.act_hom) c.isCompatible_id
    hs hq
  { hom := p.hom
    hom_proj := p.hom_proj
    act_hom := p.act_hom.trans (congrArg (fun κ ↦ lift (fst _ _ ≫ p.hom) κ ≫ F₀.act)
      (Category.comp_id _)) }

end MainEquivalence

end
