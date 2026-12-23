import Canon.Lemmas.MainEquivalence.Push.OffZeros
import Canon.Lemmas.MainEquivalence.Push.PushedMaps
import Canon.Lemmas.MainEquivalence.Torsors.InducedRestriction
import Canon.MainEquivalence.PartialBundles

/-!
# Bundles and their pushes on the part where a section has no zeros

Let `s` be a section of a line over a family `S`. A bundle whose type is pushed along a base change
of `s` is isomorphic to its push on the part where `s` has no zeros. If all the pushes are base
changes of one bundle, this is an arrow between bundles on the part, also for the bundles that are
induced along a homomorphism of groups.

## Main definitions

* `MainEquivalence.SectionOfLine.partBundle`: a bundle on the part.
* `MainEquivalence.TypePush.SectionMap`: base changes of the section.
* `MainEquivalence.TypePush.Push.inducedArrow`: the arrow.

## Main result

* `MainEquivalence.TypePush.Push.inducedArrow_comp`: the arrow is natural.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Limits
open ClassicalLanglands LanglandsTheory.BunPicard
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

/-- Restriction respects composites with identities. -/
theorem PartialBundle.restrictionMap_comm {k : CommRingCat.{u}} {X G U : Over (Spec k)} [GrpObj G]
    {S : CommAlgCat.{u} k} {p : U ⟶ (algSpec k).obj (op S)} {v : U ⟶ X} {b b' : BunPoint X G}
    (n : b ⟶ b') {f : S ⟶ b.algebra} {f' : S ⟶ b'.algebra} (h : f ≫ n.map = f') :
    PartialBundle.restrictionMap (p := p) v (𝟙 b) (Category.comp_id f) ≫
        PartialBundle.restrictionMap v n h =
      PartialBundle.restrictionMap v n h ≫
        PartialBundle.restrictionMap v (𝟙 b') (Category.comp_id f') := by
  have h₁ : f ≫ (𝟙 b ≫ n).map = f' := h
  have h₂ : f ≫ (n ≫ 𝟙 b').map = f' := h
  have key {m m' : b ⟶ b'} (e : m = m') (hm : f ≫ m.map = f') (hm' : f ≫ m'.map = f') :
      PartialBundle.restrictionMap (p := p) v m hm = PartialBundle.restrictionMap v m' hm' := by
    subst e
    rfl
  exact (PartialBundle.restrictionMap_comp v (𝟙 b) n _ h h₁).symm.trans
    ((key ((Category.id_comp n).trans (Category.comp_id n).symm) h₁ h₂).trans
      (PartialBundle.restrictionMap_comp v n (𝟙 b') h _ h₂))

variable {k : Type u} [CommRing k]

section Units

variable {Y V : Over (Spec (CommRingCat.of k))} {L : SchemeTorsor (lineUnits k) Y}

/-- A section of a line is invertible where it has a frame with value one. -/
theorem SectionOfLine.exists_units_of_one (s : SectionOfLine L) {v : V ⟶ Y} {l : V ⟶ L.tot}
    (hl : l ≫ L.proj = v) (h : l ≫ s.toFun = 1) :
    ∃ u, L.pullbackFst v ≫ s.toFun = u ≫ lineUnitsInclusion k := by
  obtain ⟨u, hu⟩ : ∃ u, lift (L.pullbackFst v) u ≫ L.act = (L.pullback v).proj ≫ l := by
    have h' : ((L.pullback v).proj ≫ l) ≫ L.proj = L.pullbackFst v ≫ L.proj := by
      rw [Category.assoc, hl, L.pullbackFst_proj]
    refine ⟨L.isPullback.lift _ _ h' ≫ snd _ _, ?_⟩
    have e : lift (L.pullbackFst v) (L.isPullback.lift _ _ h' ≫ snd _ _) =
        L.isPullback.lift _ _ h' := by
      ext1
      · exact (lift_fst _ _).trans (L.isPullback.lift_snd _ _ h').symm
      · exact lift_snd _ _
    rw [e]
    exact L.isPullback.lift_fst _ _ h'
  refine ⟨u, ?_⟩
  have h₁ := lift (L.pullbackFst v) u ≫= s.act_mul
  rw [MonObj.comp_mul, lift_snd_assoc, lift_fst_assoc, ← Category.assoc, hu, Category.assoc, h,
    MonObj.comp_one, one_mul] at h₁
  exact h₁.symm

end Units

variable {X P : Over (Spec (CommRingCat.of k))} [GrpObj P]
  {S : CommAlgCat.{u} k} {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))}
  (s : SectionOfLine ℓ)

/-- The map of the part where the section has no zeros, after a base change. -/
abbrev SectionOfLine.partMap {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    familyPullback s.partToBase f ⟶ X ⊗ (algSpec (.of k)).obj (op A) :=
  familyPullbackToCurve s.partToCurve f

theorem SectionOfLine.partMap_whiskerLeft {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    s.partMap f ≫ X ◁ (algSpec (.of k)).map f.op =
      pullback.fst _ _ ≫ pullback.fst _ _ ≫ ℓ.proj := by
  ext
  · simp [familyPullbackToCurve]
  · simp [familyPullbackToCurve, ← pullback.condition]

variable {s}

/-- **The section is invertible on the part where it has no zeros**, also after a base change. -/
theorem SectionOfLine.exists_units_partMap {A : CommAlgCat.{u} k} {f : S ⟶ A}
    {L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A))} {s' : SectionOfLine L}
    (m : MapOver (X ◁ (algSpec (.of k)).map f.op) L ℓ) (hm : m.hom ≫ s.toFun = s'.toFun) :
    ∃ u, L.pullbackFst (s.partMap f) ≫ s'.toFun = u ≫ lineUnitsInclusion k := by
  have h := (s.partMap_whiskerLeft f).symm
  rw [← Category.assoc] at h
  refine s'.exists_units_of_one (m.isPullback.lift_snd _ _ h) ?_
  rw [← hm, m.isPullback.lift_fst_assoc, Category.assoc, pullback.condition]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ η) (toUnit_unique _ _))

section Bundle

variable (s) (E : BunPoint X P) (g : E.algebra ⟶ S)

/-- A bundle after a base change to `S`, on the part where the section has no zeros. -/
abbrev SectionOfLine.partBundle : PartialBundle s.partToBase P :=
  .restriction s.partToCurve ⟨S, E.torsor.pullback (X ◁ (algSpec (.of k)).map g.op)⟩ (𝟙 S)

/-- The map to the bundle. -/
def SectionOfLine.partBundleFst : MapOver
    (s.partMap (𝟙 S) ≫ X ◁ (algSpec (.of k)).map g.op) (s.partBundle E g).torsor E.torsor :=
  (MapOver.ofPullback _ _).comp (.ofPullback E.torsor _)

variable {E g} {A : CommAlgCat.{u} k} {f : S ⟶ A}
  {T : SchemeTorsor P (familyPullback s.partToBase f)}

theorem SectionOfLine.familyPullbackMap_partMap (h : 𝟙 S ≫ f = f) :
    familyPullbackMap s.partToBase f h ≫ s.partMap (𝟙 S) ≫ X ◁ (algSpec (.of k)).map g.op =
      s.partMap f ≫ X ◁ (algSpec (.of k)).map (g ≫ f).op := by
  rw [← Category.assoc, familyPullbackMap_toCurve, Category.assoc]
  exact congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X g f)

/-- Maps of bundles over the part where the section has no zeros. -/
def SectionOfLine.partBundleHom {φ : E.algebra ⟶ A} (hφ : g ≫ f = φ)
    (m : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map φ.op) T E.torsor) :
    s.partBundle E g ⟶ ⟨A, f, T⟩ :=
  ⟨f, Category.id_comp f, (s.partBundleFst E g).lift m _
    ((s.familyPullbackMap_partMap _).trans (by rw [hφ]))⟩

theorem SectionOfLine.partBundleHom_fst {φ : E.algebra ⟶ A} (hφ : g ≫ f = φ)
    (m : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map φ.op) T E.torsor) :
    (s.partBundleHom hφ m).torsor.hom ≫ (s.partBundleFst E g).hom = m.hom :=
  (s.partBundleFst E g).isPullback.lift_fst _ _ _

/-- Maps out of the bundle on the part are determined by their composites. -/
theorem SectionOfLine.partBundle_hom_ext {Q : PartialBundle s.partToBase P}
    {m m' : s.partBundle E g ⟶ Q} (h : m.torsor.hom ≫ (s.partBundleFst E g).hom =
      m'.torsor.hom ≫ (s.partBundleFst E g).hom) : m = m' := by
  have e : m.map = m'.map := by
    rw [← Category.id_comp m.map, ← Category.id_comp m'.map]
    exact m.base_map.trans m'.base_map.symm
  obtain ⟨a, ha, b⟩ := m
  obtain ⟨a', ha', b'⟩ := m'
  obtain rfl : a = a' := e
  obtain rfl : b = b' := MapOver.hom_ext_of_comp _ h
  rfl

/-- Maps out of the bundle on the part, composed with restrictions of maps of bundles. -/
theorem SectionOfLine.partBundleHom_comp {b b' : BunPoint X P} {f : S ⟶ b.algebra}
    {f' : S ⟶ b'.algebra} {φ : E.algebra ⟶ b.algebra} {φ' : E.algebra ⟶ b'.algebra}
    (hφ : g ≫ f = φ) (hφ' : g ≫ f' = φ') (n : b ⟶ b') (hn : f ≫ n.map = f')
    {m : MapOver (s.partMap f ≫ X ◁ (algSpec (.of k)).map φ.op)
      (b.torsor.pullback (s.partMap f)) E.torsor}
    {m' : MapOver (s.partMap f' ≫ X ◁ (algSpec (.of k)).map φ'.op)
      (b'.torsor.pullback (s.partMap f')) E.torsor}
    (hq : familyPullbackMap s.partToBase n.map hn ≫ s.partMap f ≫ X ◁ (algSpec (.of k)).map φ.op =
      s.partMap f' ≫ X ◁ (algSpec (.of k)).map φ'.op)
    (h : (n.torsor.restrict _ (familyPullbackMap_toCurve s.partToCurve n.map hn)).compOver m hq =
      m') :
    s.partBundleHom hφ m ≫ PartialBundle.restrictionMap s.partToCurve n hn =
      s.partBundleHom hφ' m' := by
  refine s.partBundle_hom_ext (g := g) ?_
  let R := n.torsor.restrict (familyPullbackMap s.partToBase n.map hn)
    (familyPullbackMap_toCurve s.partToCurve n.map hn)
  exact (Category.assoc R.hom _ _).trans ((congrArg (R.hom ≫ ·) (s.partBundleHom_fst hφ m)).trans
    ((congrArg MapOver.hom h).trans (s.partBundleHom_fst hφ' m').symm))

end Bundle

namespace TypePush

variable {M : Over (Spec (CommRingCat.of k))} [GrpObj M] {π : P ⟶ M} [IsMonHom π]
  [IsAffineHom M.hom] [Flat M.hom] [LocallyOfFinitePresentation M.hom] {c : Contraction P}
  {c' : Contraction M} {V V₀ : BunPoint X M} {t : TypePush c' V V₀}

variable (t s) in
/-- The section along which a type is pushed is a base change of a given one. -/
structure SectionMap where
  /-- The map of algebras. -/
  base : S ⟶ V.algebra
  /-- The map of lines. -/
  line : MapOver (X ◁ (algSpec (.of k)).map base.op) t.line ℓ
  comp_toFun : line.hom ≫ s.toFun = t.sec.toFun

variable (r : t.SectionMap s) {E : BundlesOfType X π V} {E₀ : BundlesOfType X π V₀}
  (p : t.Push c E E₀)

include r in
theorem Push.existsUnique_offMap :
    ∃! a : MapOver (s.partMap (r.base ≫ E.hom.map)) (E₀.right.torsor.pullback
      (s.partMap (r.base ≫ E.hom.map) ≫ X ◁ (algSpec (.of k)).map p.base.op)) E.right.torsor,
      p.map.IsOffMap _ a :=
  p.map.existsUnique_isOffMap (SectionOfLine.exists_units_partMap
    ((MapOver.ofPullback t.line _).compOver r.line (whiskerLeft_algSpec_comp X _ _))
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) r.comp_toFun)))

/-- The isomorphism of a bundle with its push, where the section has no zeros. -/
def Push.offMap : MapOver (s.partMap (r.base ≫ E.hom.map)) (E₀.right.torsor.pullback
    (s.partMap (r.base ≫ E.hom.map) ≫ X ◁ (algSpec (.of k)).map p.base.op)) E.right.torsor :=
  (p.existsUnique_offMap r).choose

theorem Push.isOffMap_offMap : p.map.IsOffMap _ (p.offMap r) :=
  (p.existsUnique_offMap r).choose_spec.1

/-- The isomorphism as a map to the push. -/
def Push.toPushed :
    MapOver (s.partMap (r.base ≫ E.hom.map) ≫ X ◁ (algSpec (.of k)).map p.base.op)
      (E.right.torsor.pullback (s.partMap (r.base ≫ E.hom.map))) E₀.right.torsor :=
  ((p.offMap r).lift (.ofPullback _ _) (𝟙 _) (Category.id_comp _)).compOver (.ofPullback _ _)
    (Category.id_comp _)

theorem familyPullbackMap_partMap_comp {E' : BundlesOfType X π V} (n : E ⟶ E')
    (h : (r.base ≫ E.hom.map) ≫ n.right.map = r.base ≫ E'.hom.map) :
    familyPullbackMap s.partToBase n.right.map h ≫ s.partMap (r.base ≫ E.hom.map) ≫
      X ◁ (algSpec (.of k)).map p.base.op = s.partMap (r.base ≫ E'.hom.map) ≫
        X ◁ (algSpec (.of k)).map (p.baseChange n).base.op :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (familyPullbackMap_toCurve _ _ _)).trans
    ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (whiskerLeft_algSpec_comp X _ _))))

/-- **The isomorphism is natural.** -/
theorem Push.restrict_toPushed {E' : BundlesOfType X π V} (n : E ⟶ E')
    (h : (r.base ≫ E.hom.map) ≫ n.right.map = r.base ≫ E'.hom.map) :
    (n.right.torsor.restrict (familyPullbackMap s.partToBase n.right.map h)
      (familyPullbackMap_toCurve s.partToCurve n.right.map h)).compOver (p.toPushed r)
        (familyPullbackMap_partMap_comp r p n h) = (p.baseChange n).toPushed r := by
  have hq := familyPullbackMap_partMap_comp r p n h
  have hg := familyPullbackMap_toCurve (p := s.partToBase) s.partToCurve n.right.map h
  have ho := MapOver.lift_hom_fst (.ofPullback E₀.right.torsor _) (.ofPullback _ _) _ hq
  exact restrict_compOver_lift hg hq ho (PushMap.choose_hom_comp (p.existsUnique_offMap r)
    ((p.baseChange n).existsUnique_offMap r) (lineMap_hom_toFun t n) rfl hg ho)

section Induced

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (j : P ⟶ G) [IsMonHom j]
  [IsAffineHom G.hom] [Flat G.hom] [LocallyOfFinitePresentation G.hom]
  {g : E₀.right.algebra ⟶ S}

/-- The map from the induced bundle of the push to that of the bundle, where the section has no
zeros. -/
def Push.inducedArrow (h : g ≫ r.base ≫ E.hom.map = p.base) :
    s.partBundle ((inducedFunctor X j).obj E₀.right) g ⟶
      .restriction s.partToCurve ((inducedFunctor X j).obj E.right) (r.base ≫ E.hom.map) :=
  s.partBundleHom h (inducedRestriction j (p.toPushed r))

theorem Push.inducedArrow_comp {E' : BundlesOfType X π V} (n : E ⟶ E')
    (h : g ≫ r.base ≫ E.hom.map = p.base) (h' : g ≫ r.base ≫ E'.hom.map = (p.baseChange n).base)
    (hn : (r.base ≫ E.hom.map) ≫ n.right.map = r.base ≫ E'.hom.map) :
    p.inducedArrow r j h ≫
        PartialBundle.restrictionMap s.partToCurve ((inducedFunctor X j).map n.right) hn =
      (p.baseChange n).inducedArrow r j h' := by
  exact s.partBundleHom_comp (E := (inducedFunctor X j).obj E₀.right) (g := g)
    (b := (inducedFunctor X j).obj E.right) (b' := (inducedFunctor X j).obj E'.right) h h'
    ((inducedFunctor X j).map n.right) hn (familyPullbackMap_partMap_comp r p n hn)
    (restrict_compOver_inducedRestriction j (p.restrict_toPushed r n hn))

end Induced

end TypePush

end MainEquivalence

end
