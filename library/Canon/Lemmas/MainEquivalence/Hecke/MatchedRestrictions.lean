import Canon.LanglandsStatement.Hecke.Restriction
import Canon.Lemmas.SatakeTheory.HeckeKernel.CommonRestriction

/-!
# Maps to two torsors that agree where these are identified

Let `P`, `Q` be torsors on `Y` with an isomorphism `β` of their restrictions to `U`.  Maps of one
torsor to `P` and to `Q` match when `β` carries one to the other.  This is kept by maps of
restrictions, for instance of bundles on a curve to the disc around points.

## Main definitions

* `SatakeTheory.MainEquivalence.Matches`: matching maps.
* `SatakeTheory.MainEquivalence.viaDisc`: a map from a disc to a bundle on the curve, followed by a
  map of the restrictions of bundles to a disc.

## Main results

* `SatakeTheory.MainEquivalence.matches_commonIso_iff`: maps to two torsors under a common one match
  when they come from the latter.
* `SatakeTheory.MainEquivalence.Matches.viaDisc`: maps of restrictions to discs keep matching maps.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)
open SatakeTheory.HeckeKernel

namespace SatakeTheory.MainEquivalence

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y Y' U U' V W : Over B}
  {P Q : SchemeTorsor G Y} {P' Q' : SchemeTorsor G Y'} {R : SchemeTorsor G V}
  {T : SchemeTorsor G W}

/-- Maps of one torsor to two torsors match along an isomorphism of restrictions of the latter. -/
def Matches {j : U ⟶ Y} (β : P.pullback j ≅ Q.pullback j) {f : W ⟶ Y} (u : MapOver f T P)
    (v : MapOver f T Q) (b : W ⟶ U) (hb : b ≫ j = f) : Prop :=
  ((MapOver.ofPullback P j).lift u b hb).compOver (isoMap β) hb = v

/-- The underlying map of an isomorphism of inverse images. -/
theorem isoMap_hom {j : U ⟶ Y} (β : P.pullback j ≅ Q.pullback j) :
    (isoMap β).hom = β.hom.hom ≫ Q.pullbackFst j :=
  rfl

/-- The factorisation of a map through an inverse image is natural. -/
theorem lift_compOver_restrict {f : Y' ⟶ Y} (e : MapOver f P' P) {j : U ⟶ Y} {j' : U' ⟶ Y'}
    {fU : U' ⟶ U} (w : fU ≫ j = j' ≫ f) {g : W ⟶ Y'} (u : MapOver g T P') {b : W ⟶ U'}
    (hb : b ≫ j' = g) {g' : W ⟶ Y} (hg : g ≫ f = g') {b' : W ⟶ U} (h : b ≫ fU = b')
    (hb' : b' ≫ j = g') :
    ((MapOver.ofPullback P' j').lift u b hb).compOver (e.restrict fU w) h =
      (MapOver.ofPullback P j).lift (u.compOver e hg) b' hb' := by
  refine (MapOver.ofPullback P j).hom_ext_of_comp ?_
  rw [MapOver.lift_hom_fst]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (MapOver.restrict_hom_fst e fU w)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom)
      (MapOver.lift_hom_fst (MapOver.ofPullback P' j') u b hb))))

/-- Maps match along the inverse image of an isomorphism when their images do. -/
theorem matches_pullIso_iff {f : Y' ⟶ Y} (e : MapOver f P' P) (e₁ : MapOver f Q' Q) {j : U ⟶ Y}
    {j' : U' ⟶ Y'} {fU : U' ⟶ U} (w : fU ≫ j = j' ≫ f) (α : P.pullback j ≅ Q.pullback j)
    {g : W ⟶ Y'} {u : MapOver g T P'} {v : MapOver g T Q'} {b : W ⟶ U'} (hb : b ≫ j' = g)
    {g' : W ⟶ Y} (hg : g ≫ f = g') {b' : W ⟶ U} (h : b ≫ fU = b') (hb' : b' ≫ j = g') :
    Matches (e.pullIso e₁ fU w α) u v b hb ↔
      Matches α (u.compOver e hg) (v.compOver e₁ hg) b' hb' := by
  have h₁ : (isoMap (e.pullIso e₁ fU w α)).hom ≫ e₁.hom =
      (e.restrict fU w).hom ≫ (isoMap α).hom := by
    rw [isoMap_hom, isoMap_hom, Category.assoc]
    exact MapOver.pullIso_hom_fst e e₁ fU w α
  have h₂ : (((MapOver.ofPullback P' j').lift u b hb).compOver
      (isoMap (e.pullIso e₁ fU w α)) hb).hom ≫ e₁.hom =
        (((MapOver.ofPullback P j).lift (u.compOver e hg) b' hb').compOver (isoMap α) hb').hom := by
    rw [← lift_compOver_restrict e w u hb hg h hb']
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans (Category.assoc _ _ _).symm)
  unfold Matches
  refine ⟨fun hm => MapOver.ext ?_, fun hm => e₁.hom_ext_of_comp ?_⟩
  · rw [← h₂, hm]
    rfl
  · rw [h₂, hm]
    rfl

/-- **Maps match along the isomorphism of torsors under a common one** when they come from a map to
the latter. -/
theorem matches_commonIso_iff {p q : V ⟶ Y} {s : MapOver p R P} {t : MapOver q R Q} {z : U ⟶ V}
    {j : U ⟶ Y} {hs : z ≫ p = j} {ht : z ≫ q = j} {f : W ⟶ Y} {u : MapOver f T P}
    {v : MapOver f T Q} {b : W ⟶ U} {hb : b ≫ j = f} :
    Matches (commonIso s t hs ht) u v b hb ↔
      ∃ w : MapOver (b ≫ z) T R, w.hom ≫ s.hom = u.hom ∧ w.hom ≫ t.hom = v.hom := by
  let w := ((MapOver.ofPullback P j).lift u b hb).comp (toCommon s hs)
  have h₁ : w.hom ≫ s.hom = u.hom :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toCommon_hom s hs)).trans
      (MapOver.lift_hom_fst (MapOver.ofPullback P j) u b hb))
  have h₂ : (((MapOver.ofPullback P j).lift u b hb).compOver
      (isoMap (commonIso s t hs ht)) hb).hom = w.hom ≫ t.hom :=
    (congrArg (_ ≫ ·) (commonIso_hom s t hs ht)).trans (Category.assoc _ _ _).symm
  unfold Matches
  refine ⟨fun h => ⟨w, h₁, by rw [← h₂, h]⟩, fun ⟨w', h, h'⟩ => MapOver.ext ?_⟩
  rw [h₂, ← h', s.hom_ext_of_comp (m := w) (m' := w') (h₁.trans h.symm)]

section Restrictions

variable {D D' Z Z' : Over B} {i : D ⟶ Y} {i' : D' ⟶ Y'} {δ : D' ⟶ D}

/-- A map to a torsor followed by one between restrictions. -/
def viaRestriction (e : MapOver δ (P'.pullback i') (P.pullback i)) {f : W ⟶ Y'}
    (u : MapOver f T P') {d : W ⟶ D'} (hd : d ≫ i' = f) {g : W ⟶ Y} (hg : (d ≫ δ) ≫ i = g) :
    MapOver g T P :=
  (((MapOver.ofPullback P' i').lift u d hd).comp e).compOver (.ofPullback P i) hg

/-- The underlying map. -/
theorem viaRestriction_hom (e : MapOver δ (P'.pullback i') (P.pullback i)) {f : W ⟶ Y'}
    (u : MapOver f T P') {d : W ⟶ D'} (hd : d ≫ i' = f) {g : W ⟶ Y} (hg : (d ≫ δ) ≫ i = g) :
    (viaRestriction e u hd hg).hom =
      (((MapOver.ofPullback P' i').lift u d hd).hom ≫ e.hom) ≫ P.pullbackFst i :=
  rfl

/-- It is natural in the torsor that maps. -/
theorem comp_viaRestriction (e : MapOver δ (P'.pullback i') (P.pullback i)) {V : Over B}
    {S : SchemeTorsor G V} {r₀ : V ⟶ W} (r : MapOver r₀ S T) {f : W ⟶ Y'} {f' : V ⟶ Y'}
    {u : MapOver f T P'} {u' : MapOver f' S P'} (h : r.hom ≫ u.hom = u'.hom) {d : W ⟶ D'}
    {d' : V ⟶ D'} (hr : r₀ ≫ d = d') (hd : d ≫ i' = f) (hd' : d' ≫ i' = f') {g : W ⟶ Y}
    {g' : V ⟶ Y} (hg : (d ≫ δ) ≫ i = g) (hg' : (d' ≫ δ) ≫ i = g') :
    r.hom ≫ (viaRestriction e u hd hg).hom = (viaRestriction e u' hd' hg').hom := by
  have key : r.compOver ((MapOver.ofPullback P' i').lift u d hd) hr =
      (MapOver.ofPullback P' i').lift u' d' hd' := by
    refine (MapOver.ofPullback P' i').hom_ext_of_comp ?_
    rw [MapOver.lift_hom_fst]
    exact (Category.assoc _ _ _).trans
      ((congrArg (r.hom ≫ ·) (MapOver.lift_hom_fst _ u d hd)).trans h)
  rw [viaRestriction_hom, viaRestriction_hom, ← key, ← Category.assoc, ← Category.assoc]
  rfl

/-- **Maps of restrictions keep matching maps** when they carry one isomorphism to the other. -/
theorem Matches.viaRestriction {e : MapOver δ (P'.pullback i') (P.pullback i)}
    {e₁ : MapOver δ (Q'.pullback i') (Q.pullback i)} {j : U ⟶ Y} {j' : U' ⟶ Y'}
    {β : P.pullback j ≅ Q.pullback j} {β' : P'.pullback j' ≅ Q'.pullback j'} {p : Z ⟶ D}
    {p' : Z' ⟶ D'} {z : Z ⟶ U} {z' : Z' ⟶ U'} {hz : z ≫ j = p ≫ i} {hz' : z' ≫ j' = p' ≫ i'}
    {ε : Z' ⟶ Z} {hε : ε ≫ p = p' ≫ δ}
    (h : (MapOver.ofPullback P' i').pullIso (.ofPullback Q' i') z' hz' β' =
      e.pullIso e₁ ε hε ((MapOver.ofPullback P i).pullIso (.ofPullback Q i) z hz β))
    {f : W ⟶ Y'} {u : MapOver f T P'} {v : MapOver f T Q'} {b : W ⟶ Z'} {b' : W ⟶ U'}
    (hb : b ≫ z' = b') {hb' : b' ≫ j' = f} (hm : Matches β' u v b' hb') {d : W ⟶ D'}
    (hd : d ≫ i' = f) (hd' : b ≫ p' = d) {g : W ⟶ Y} (hg : (d ≫ δ) ≫ i = g) {c : W ⟶ U}
    (hc : (b ≫ ε) ≫ z = c) (hc' : c ≫ j = g) :
    Matches β (viaRestriction e u hd hg) (viaRestriction e₁ v hd hg) c hc' := by
  have hu : ∀ {P' : SchemeTorsor G Y'} (u : MapOver f T P'),
      ((MapOver.ofPullback P' i').lift u d hd).compOver (.ofPullback P' i') hd = u := fun u =>
    MapOver.ext (MapOver.lift_hom_fst _ _ _ _)
  have h₁ := (matches_pullIso_iff (MapOver.ofPullback P' i') (.ofPullback Q' i') hz' β'
    (u := (MapOver.ofPullback P' i').lift u d hd) (v := (MapOver.ofPullback Q' i').lift v d hd)
    hd' hd hb hb').2 (by rwa [hu, hu])
  rw [h] at h₁
  have hbd : (b ≫ ε) ≫ p = d ≫ δ := by rw [Category.assoc, hε, ← Category.assoc, hd']
  exact (matches_pullIso_iff _ _ hz β hbd hg hc hc').1 ((matches_pullIso_iff e e₁ hε _ hd' rfl rfl
    hbd).1 h₁)

end Restrictions

end Torsors

section Discs

variable {k : Type u} [Field k] [IsAlgClosed k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  [IsSmoothProjectiveCurve X.hom] {ι : Type} [Fintype ι] {R R' : CommAlgCat.{u} k}
  {x : ULift.{u} ι → (testScheme R ⟶ X)} {x' : ULift.{u} ι → (testScheme R' ⟶ X)}

/-- The map to the curve of a disc around points of a tuple, through another tuple. -/
def discVia {φ : R ⟶ R'} (hx : ∀ i : ι, x' ⟨i⟩ = testHom φ ≫ x ⟨i⟩) {D : PuncturedDiscData X}
    (g : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D) :
    testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R :=
  (functionsTestHom X g ≫ tupleDiscMap (x := x ∘ ULift.up) φ hx ∅) ≫ tupleDiscToCurve x

variable {φ : R ⟶ R'} {hx : ∀ i : ι, x' ⟨i⟩ = testHom φ ≫ x ⟨i⟩}

/-- It is the map to the curve of a disc around points of the second tuple. -/
theorem isDiscToCurve_discVia {D : PuncturedDiscData X} (g : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D) :
    IsDiscToCurve D (φ ≫ g.map) (discVia hx g) := by
  let r : tupleDisc (x ∘ ULift.up) ∅ ⟶ tupleDisc (x' ∘ ULift.up) ∅ := tupleDiscHom φ hx subset_rfl
  have h := (isDiscToCurve_tupleDiscToCurve x).functionsTestHom_comp (r ≫ g)
  rw [Category.id_comp] at h
  have e := congrArg (· ≫ tupleDiscToCurve x) (ChainPoint.functionsTestHom_comp r g (r ≫ g) rfl)
  exact Eq.mpr (congrArg (IsDiscToCurve D (φ ≫ g.map)) e) h

variable {P Q : SchemeTorsor G (X ⊗ testScheme R)} {P' Q' : SchemeTorsor G (X ⊗ testScheme R')}
  (p : MapOver (tupleDiscMap (x := x ∘ ULift.up) (x' := x' ∘ ULift.up) φ hx ∅)
    (P'.pullback (tupleDiscToCurve x')) (P.pullback (tupleDiscToCurve x)))
  {q : MapOver (tupleDiscMap (x := x ∘ ULift.up) (x' := x' ∘ ULift.up) φ hx ∅)
    (Q'.pullback (tupleDiscToCurve x')) (Q.pullback (tupleDiscToCurve x))}

/-- A map from a disc to a bundle on the curve, followed by a map of its restriction to a disc. -/
def viaDisc {D : PuncturedDiscData X} (g : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D)
    {T : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {f : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R'}
    (a : MapOver f T P') (hf : functionsTestHom X g ≫ tupleDiscToCurve x' = f) :
    MapOver (discVia hx g) T P :=
  viaRestriction p a hf rfl

/-- The underlying map. -/
theorem viaDisc_hom {D : PuncturedDiscData X} (g : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D)
    {T : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {f : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R'}
    (a : MapOver f T P') (hf : functionsTestHom X g ≫ tupleDiscToCurve x' = f) :
    (viaDisc p g a hf).hom = (viaRestriction p a hf rfl).hom :=
  rfl

/-- It is natural in the disc. -/
theorem comp_viaDisc {D D' : PuncturedDiscData X} {r : D ⟶ D'}
    {g : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D} {g' : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D'}
    (hg : g.map ≫ r.map = g'.map)
    {T : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {T' : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D'))}
    (t : MapOver (functionsTestHom X r) T' T)
    {f : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R'}
    {f' : testScheme (PuncturedDiscData.functionsFunctor.obj D') ⟶ X ⊗ testScheme R'}
    (hf : functionsTestHom X g ≫ tupleDiscToCurve x' = f)
    (hf' : functionsTestHom X g' ≫ tupleDiscToCurve x' = f') {a : MapOver f T P'}
    {a' : MapOver f' T' P'} (h : t.hom ≫ a.hom = a'.hom) :
    t.hom ≫ (viaDisc p g a hf).hom = (viaDisc p g' a' hf').hom := by
  rw [viaDisc_hom, viaDisc_hom]
  exact comp_viaRestriction p t h (ChainPoint.functionsTestHom_comp g r g' hg) hf hf' rfl rfl

variable {p}

/-- **Matching maps from a disc** stay so when the maps of the restrictions to the discs keep the
modifications. -/
theorem Matches.viaDisc {β : P.pullback (graphsComplementι x) ≅ Q.pullback (graphsComplementι x)}
    {β' : P'.pullback (graphsComplementι x') ≅ Q'.pullback (graphsComplementι x')}
    (hβ : (MapOver.ofPullback P' _).pullIso (.ofPullback Q' _) (tuplePuncturedToCurve x')
        (tuplePuncturedToCurve_ι x') β' = p.pullIso q
      (tupleDiscMap (x := x ∘ ULift.up) (x' := x' ∘ ULift.up) φ hx Set.univ)
      (tupleDiscMap_puncture φ hx) ((MapOver.ofPullback P _).pullIso (.ofPullback Q _)
        (tuplePuncturedToCurve x) (tuplePuncturedToCurve_ι x) β))
    {D : PuncturedDiscData X} {g : tupleDisc (x' ∘ ULift.up) ∅ ⟶ D}
    {g' : tupleDisc (x' ∘ ULift.up) Set.univ ⟶ D} (hg : g'.map = g.map)
    {T : SchemeTorsor G (testScheme (PuncturedDiscData.functionsFunctor.obj D))}
    {f : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ X ⊗ testScheme R'}
    {a : MapOver f T P'} {b : MapOver f T Q'}
    {hf : functionsTestHom X g ≫ tupleDiscToCurve x' = f}
    {hf' : (functionsTestHom X g' ≫ tuplePuncturedToCurve x') ≫ graphsComplementι x' = f}
    (hm : Matches β' a b (functionsTestHom X g' ≫ tuplePuncturedToCurve x') hf') :
    ∃ (c : testScheme (PuncturedDiscData.functionsFunctor.obj D) ⟶ graphsComplement x)
      (hc : c ≫ graphsComplementι x = discVia hx g),
      Matches β (MainEquivalence.viaDisc p g a hf) (MainEquivalence.viaDisc q g b hf) c hc := by
  have hp : functionsTestHom X g' ≫ tuplePuncture (x' ∘ ULift.up) = functionsTestHom X g :=
    ChainPoint.functionsTestHom_comp _ g' g ((Category.id_comp _).trans hg)
  have hc : ((functionsTestHom X g' ≫ tupleDiscMap (x := x ∘ ULift.up) φ hx Set.univ) ≫
      tuplePuncturedToCurve x) ≫ graphsComplementι x = discVia hx g := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tuplePuncturedToCurve_ι x)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ tupleDiscToCurve x) ?_)))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (tupleDiscMap_puncture φ hx)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hp)))
  exact ⟨_, hc, hm.viaRestriction hβ rfl hf hp rfl rfl hc⟩

end Discs

end SatakeTheory.MainEquivalence

end
