import Canon.MainEquivalence.LinePush

/-!
# Bundles on a part of a curve

Let `U` be a part of the product of a curve `X` with an affine scheme `S`, for instance the part
where a section of a line has no zeros. Bundles on `X` over `S`-algebras restrict to bundles on `U`.
Two of them with the same restriction are modifications of each other.

## Main definitions

* `MainEquivalence.partialBundles`: the bundles on a family over `S`.
* `MainEquivalence.restrictBundles`: the restriction of bundles on `X`.
* `MainEquivalence.SectionOfLine.part`: the part where a section of a line has no zeros.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite Limits
open ClassicalLanglands DerivedGeometry
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

section Families

variable {k : CommRingCat.{u}} {S : CommAlgCat.{u} k} {U : Over (Spec k)}
  (p : U ⟶ (algSpec k).obj (op S)) (G : Over (Spec k)) [GrpObj G]

/-- The inverse image of a family over `S` along a map of algebras. -/
abbrev familyPullback {A : CommAlgCat.{u} k} (f : S ⟶ A) : Over (Spec k) :=
  pullback p ((algSpec k).map f.op)

/-- Its maps. -/
def familyPullbackMap {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} (m : A ⟶ B)
    (h : f ≫ m = g) : familyPullback p g ⟶ familyPullback p f :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ (algSpec k).map m.op) (by
    rw [pullback.condition, Category.assoc, ← Functor.map_comp, ← op_comp, h])

@[reassoc (attr := simp)]
theorem familyPullbackMap_fst {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} (m : A ⟶ B)
    (h : f ≫ m = g) : familyPullbackMap p m h ≫ pullback.fst _ _ = pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem familyPullbackMap_snd {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} (m : A ⟶ B)
    (h : f ≫ m = g) : familyPullbackMap p m h ≫ pullback.snd _ _ =
      pullback.snd _ _ ≫ (algSpec k).map m.op :=
  pullback.lift_snd _ _ _

variable {p} in
theorem familyPullback_hom_ext {A : CommAlgCat.{u} k} {f : S ⟶ A} {W : Over (Spec k)}
    {a b : W ⟶ familyPullback p f} (h : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _)
    (h' : a ≫ pullback.snd _ _ = b ≫ pullback.snd _ _) : a = b :=
  pullback.hom_ext h h'

@[simp]
theorem familyPullbackMap_id {A : CommAlgCat.{u} k} {f : S ⟶ A} (h : f ≫ 𝟙 A = f) :
    familyPullbackMap p (𝟙 A) h = 𝟙 _ := by
  apply familyPullback_hom_ext <;> simp

theorem familyPullbackMap_comp {A B C : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} {i : S ⟶ C}
    {m : A ⟶ B} {n : B ⟶ C} {l : A ⟶ C} (hm : f ≫ m = g) (hn : g ≫ n = i) (hl : f ≫ l = i)
    (h : m ≫ n = l) : familyPullbackMap p n hn ≫ familyPullbackMap p m hm =
      familyPullbackMap p l hl := by
  subst h
  apply familyPullback_hom_ext <;> simp

/-- A bundle on the inverse image of a family. -/
structure PartialBundle : Type (u + 1) where
  /-- The algebra over which it is defined. -/
  algebra : CommAlgCat.{u} k
  /-- The structure of an `S`-algebra. -/
  base : S ⟶ algebra
  /-- The bundle. -/
  torsor : SchemeTorsor G (familyPullback p base)

namespace PartialBundle

variable {p G}

/-- A morphism over a map of algebras: a cartesian map of the bundles. -/
structure Hom (A B : PartialBundle p G) where
  /-- The map of algebras. -/
  map : A.algebra ⟶ B.algebra
  base_map : A.base ≫ map = B.base
  /-- The map of bundles. -/
  torsor : MapOver (familyPullbackMap p map base_map) B.torsor A.torsor

/-- A morphism is determined by its two maps. -/
theorem Hom.ext {A B : PartialBundle p G} {m n : Hom A B} (h : m.map = n.map)
    (ht : m.torsor.hom = n.torsor.hom) : m = n := by
  obtain ⟨f, _, T⟩ := m
  obtain ⟨f', _, T'⟩ := n
  obtain rfl : f = f' := h
  obtain rfl : T = T' := MapOver.ext ht
  rfl

instance category : Category.{u} (PartialBundle p G) where
  Hom := Hom
  id A := ⟨𝟙 A.algebra, Category.comp_id _, .idMap A.torsor (familyPullbackMap_id p _)⟩
  comp {A B C} m n := ⟨m.map ≫ n.map, by rw [← Category.assoc, m.base_map, n.base_map],
    n.torsor.compOver m.torsor (familyPullbackMap_comp p _ _ _ rfl)⟩
  id_comp _ := Hom.ext (Category.id_comp _) (Category.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (Category.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (Category.assoc _ _ _).symm

variable (p G) in
/-- The algebra under a bundle. -/
def toAlgebra : PartialBundle p G ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map m := m.map
  map_id _ := rfl
  map_comp _ _ := rfl

theorem exists_lift (A : PartialBundle p G) {R : CommAlgCat.{u} k} (f : A.algebra ⟶ R) :
    ∃ (B : PartialBundle p G) (m : A ⟶ B), (toAlgebra p G).IsHomLift f m :=
  let m : A ⟶ ⟨R, A.base ≫ f, A.torsor.pullback (familyPullbackMap p f rfl)⟩ :=
    ⟨f, rfl, .ofPullback _ _⟩
  ⟨_, m, IsHomLift.map (toAlgebra p G) m⟩

theorem isStronglyCocartesian {A B : PartialBundle p G} (m : A ⟶ B) :
    (toAlgebra p G).IsStronglyCocartesian ((toAlgebra p G).map m) m :=
  ClassicalPrestack.isStronglyCocartesian_of_unique _ m
    fun {C} (g : B.algebra ⟶ C.algebra) n h => by
    replace h : n.map = m.map ≫ g := h
    have hg : B.base ≫ g = C.base := by
      rw [← m.base_map, Category.assoc, ← h, n.base_map]
    have hw : familyPullbackMap p g hg ≫ familyPullbackMap p m.map m.base_map =
        familyPullbackMap p n.map n.base_map := familyPullbackMap_comp p _ _ _ h.symm
    refine ⟨⟨g, hg, m.torsor.lift n.torsor _ hw⟩, ⟨rfl,
      Hom.ext h.symm (MapOver.lift_hom_fst _ _ _ hw)⟩, ?_⟩
    rintro χ ⟨hχ, hc⟩
    replace hχ : χ.map = g := hχ
    refine Hom.ext hχ (m.torsor.isPullback.hom_ext ?_ ?_)
    · exact (congrArg (fun z => z.torsor.hom) hc).trans (MapOver.lift_hom_fst _ _ _ hw).symm
    · rw [χ.torsor.isPullback.w, (m.torsor.lift n.torsor _ hw).isPullback.w]
      simp only [hχ]

end PartialBundle

/-- **Bundles on a family** over `S`, as a prestack in groupoids. -/
def partialBundles : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (PartialBundle.toAlgebra p G)
  exists_lift A _ f := PartialBundle.exists_lift A f
  isStronglyCocartesian m := PartialBundle.isStronglyCocartesian m

variable {p G} {X : Over (Spec k)} (v : U ⟶ X)

/-- The map to the product with the curve. -/
def familyPullbackToCurve {A : CommAlgCat.{u} k} (f : S ⟶ A) :
    familyPullback p f ⟶ X ⊗ (algSpec k).obj (op A) :=
  lift (pullback.fst _ _ ≫ v) (pullback.snd _ _)

theorem familyPullbackMap_toCurve {A B : CommAlgCat.{u} k} {f : S ⟶ A} {g : S ⟶ B} (m : A ⟶ B)
    (h : f ≫ m = g) : familyPullbackMap p m h ≫ familyPullbackToCurve v f =
      familyPullbackToCurve v g ≫ X ◁ (algSpec k).map m.op := by
  simp [familyPullbackToCurve, comp_lift]

namespace PartialBundle

/-- The restriction of a bundle. -/
def restriction (b : BunPoint X G) (f : S ⟶ b.algebra) : PartialBundle p G :=
  ⟨b.algebra, f, b.torsor.pullback (familyPullbackToCurve v f)⟩

/-- Maps of bundles restrict. -/
def restrictionMap {b b' : BunPoint X G} (m : b ⟶ b') {f : S ⟶ b.algebra} {f' : S ⟶ b'.algebra}
    (h : f ≫ m.map = f') : restriction (p := p) v b f ⟶ restriction v b' f' :=
  ⟨m.map, h, m.torsor.restrict _ (familyPullbackMap_toCurve v m.map h)⟩

/-- The identity restricts to the identity. -/
theorem restrictionMap_id_hom (b : BunPoint X G) {f : S ⟶ b.algebra} (h : f ≫ 𝟙 b.algebra = f) :
    (restrictionMap (p := p) v (𝟙 b) h).torsor.hom = 𝟙 _ := by
  refine (b.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_
  · exact (MapOver.restrict_hom_fst _ _ (familyPullbackMap_toCurve v _ h)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (MapOver.restrict_hom_proj _ _ (familyPullbackMap_toCurve v _ h)).trans ?_
    exact (congrArg (_ ≫ ·) (familyPullbackMap_id p h)).trans
      ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The restriction of a map commutes with the inclusions. -/
theorem restrictionMap_hom_fst {b b' : BunPoint X G} (m : b ⟶ b') {f : S ⟶ b.algebra}
    {f' : S ⟶ b'.algebra} (h : f ≫ m.map = f') :
    (restrictionMap (p := p) v m h).torsor.hom ≫ b.torsor.pullbackFst _ =
      b'.torsor.pullbackFst _ ≫ m.torsor.hom :=
  MapOver.restrict_hom_fst _ _ (familyPullbackMap_toCurve v m.map h)

/-- Restriction commutes with composition. -/
theorem restrictionMap_comp {b b' b'' : BunPoint X G} (m : b ⟶ b') (n : b' ⟶ b'')
    {f : S ⟶ b.algebra} {f' : S ⟶ b'.algebra} {f'' : S ⟶ b''.algebra} (h : f ≫ m.map = f')
    (h' : f' ≫ n.map = f'') (h'' : f ≫ (m ≫ n).map = f'') :
    restrictionMap (p := p) v (m ≫ n) h'' = restrictionMap v m h ≫ restrictionMap v n h' := by
  refine Hom.ext rfl ((b.torsor.isPullback_pullbackFst _).hom_ext ?_ ?_)
  · refine (restrictionMap_hom_fst v (m ≫ n) h'').trans (Eq.symm ?_)
    refine (Category.assoc (restrictionMap v n h').torsor.hom
      (restrictionMap v m h).torsor.hom _).trans
      ((congrArg (_ ≫ ·) (restrictionMap_hom_fst v m h)).trans ?_)
    refine (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) (restrictionMap_hom_fst v n h')).trans ?_)
    exact Category.assoc _ _ _
  · refine (restrictionMap (p := p) v (m ≫ n) h'').torsor.isPullback.w.trans (Eq.symm ?_)
    exact (restrictionMap (p := p) v m h ≫ restrictionMap v n h').torsor.isPullback.w

end PartialBundle

variable (p G) in
/-- **Restriction of bundles** to a family over `S`. -/
def restrictBundles : ((bunStack X G).prod (.ofFunctor (coyoneda.obj (op S)))).toBasedCategory ⥤ᵇ
    (partialBundles p G).toBasedCategory where
  obj P := PartialBundle.restriction v P.fst (P.snd.2 ≫ P.iso.inv)
  map {P Q} m := PartialBundle.restrictionMap v m.fst (by
    have h : P.snd.2 ≫ m.snd.1 = Q.snd.2 := m.snd.2
    have h' : P.iso.inv ≫ m.fst.map = m.snd.1 ≫ Q.iso.inv :=
      (Iso.inv_comp_eq _).2 (((Iso.eq_comp_inv _).2 m.w).trans (Category.assoc _ _ _))
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h))))
  map_id _ := PartialBundle.Hom.ext rfl (PartialBundle.restrictionMap_id_hom _ _ _)
  map_comp m n := PartialBundle.restrictionMap_comp v m.fst n.fst _ _ _
  w := rfl

end Families

namespace SectionOfLine

variable {k : Type u} [CommRing k] {X S : Over (Spec (CommRingCat.of k))}
  {L : SchemeTorsor (lineUnits k) (X ⊗ S)} (s : SectionOfLine L)

/-- **The part where a section of a line has no zeros**: the frames of the line in which the section
is one. -/
abbrev part : Over (Spec (CommRingCat.of k)) :=
  Limits.pullback s.toFun (η : 𝟙_ _ ⟶ lineMonoid k)

/-- The map of this part to the base. -/
abbrev partToBase : s.part ⟶ S :=
  Limits.pullback.fst _ _ ≫ L.proj ≫ snd _ _

/-- The map of this part to the curve. -/
abbrev partToCurve : s.part ⟶ X :=
  Limits.pullback.fst _ _ ≫ L.proj ≫ fst _ _

end SectionOfLine

end MainEquivalence

end
