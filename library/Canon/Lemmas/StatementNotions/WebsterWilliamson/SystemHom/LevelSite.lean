import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Sites.CoverPreserving

/-!
# Systems of sheaves are sheaves on a site

Let `I` be a category of indices, and `C` a site. The pairs of an index and an object of `C` form a
site, where the coverings do not change the index. A presheaf on it is a sheaf, if it is a sheaf for
every index.

## Main definitions and results

* `WebsterWilliamson.levelTopology I J`: the topology on the pairs.
* `WebsterWilliamson.isSheaf_levelTopology`: the sheaves for this topology.
-/

open CategoryTheory Opposite

namespace WebsterWilliamson

variable (I : Type*) [Category* I] {C : Type*} [Category* C] (J : GrothendieckTopology C)

/-- The topology on the pairs of an index and an object of a site. The maps that do not change the
index form a covering of the object. -/
def levelTopology : GrothendieckTopology (I × C) where
  sieves X := {T | Sieve.functorPullback (Prod.sectR X.1 C) T ∈ J X.2}
  top_mem' _ := J.top_mem _
  pullback_stable' X Y T f hT := by
    refine J.superset_covering (fun Z g hg ↦ ?_) (J.pullback_stable f.2 hT)
    have h : (Prod.sectR Y.1 C).map g ≫ f =
        Prod.mkHom f.1 (𝟙 Z) ≫ (Prod.sectR X.1 C).map (g ≫ f.2) :=
      Prod.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _).symm
    exact (congrArg (fun a ↦ T a) h).mpr (T.downward_closed hg _)
  transitive' X T hT T' h := by
    refine J.transitive hT _ fun Y f hf ↦ J.superset_covering (fun Z g hg ↦ ?_) (h hf)
    exact (congrArg (fun a ↦ T' a) ((Prod.sectR X.1 C).map_comp g f)).mpr hg

variable {J}

theorem mem_levelTopology {X : I × C} {T : Sieve X} :
    T ∈ levelTopology I J X ↔ Sieve.functorPullback (Prod.sectR X.1 C) T ∈ J X.2 :=
  Iff.rfl

/-- A presheaf of sets on the pairs is a sheaf, if it is a sheaf for every index. -/
theorem isSheaf_levelTopology {P : (I × C)ᵒᵖ ⥤ Type*}
    (h : ∀ i, Presieve.IsSheaf J ((Prod.sectR i C).op ⋙ P)) :
    Presieve.IsSheaf (levelTopology I J) P := by
  intro X T hT x hx
  let Q := (Prod.sectR X.1 C).op ⋙ P
  let T' : Sieve X.2 := Sieve.functorPullback (Prod.sectR X.1 C) T
  let y : Presieve.FamilyOfElements Q T'.arrows := fun Y f hf ↦ x ((Prod.sectR X.1 C).map f) hf
  have hy : y.Compatible := fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ e ↦
    hx _ _ h₁ h₂ (((Prod.sectR X.1 C).map_comp _ _).symm.trans
      ((congrArg (Prod.sectR X.1 C).map e).trans ((Prod.sectR X.1 C).map_comp _ _)))
  obtain ⟨s, hs, hs'⟩ := h X.1 T' hT y hy
  refine ⟨s, fun Y f hf ↦ ?_, fun t ht ↦ hs' t fun Y f hf ↦ ht _ hf⟩
  refine ((h Y.1).isSeparated _ (J.pullback_stable f.2 hT)).ext fun Z g hg ↦ ?_
  have e : (Prod.sectR Y.1 C).map g ≫ f =
      Prod.mkHom f.1 (𝟙 Z) ≫ (Prod.sectR X.1 C).map (g ≫ f.2) :=
    Prod.hom_ext ((Category.id_comp _).trans (Category.comp_id _).symm) (Category.id_comp _).symm
  refine Eq.trans ?_ (hx ((Prod.sectR Y.1 C).map g) (Prod.mkHom f.1 (𝟙 Z)) hf hg e).symm
  refine Eq.trans ?_ (congrArg (P.map (Prod.mkHom f.1 (𝟙 Z)).op) (hs (g ≫ f.2) hg))
  exact congr($((P.map_comp f.op ((Prod.sectR Y.1 C).map g).op).symm.trans
    ((congrArg (fun a ↦ P.map a.op) e).trans (P.map_comp _ _))) s)

instance (i : I) : (Prod.sectR i C).IsContinuous J (levelTopology I J) :=
  Functor.isContinuous_of_coverPreserving
    { compatible G _ _ x hx _ _ X f₁ f₂ _ _ hg₁ hg₂ h := by
        let u (a : X.1 ⟶ i) : X ⟶ (Prod.sectR i C).obj X.2 := (a, 𝟙 X.2)
        have e {Y : C} (f : X ⟶ (Prod.sectR i C).obj Y) (y) : G.obj.map f.op y =
            G.obj.map (u f.1).op (G.obj.map ((Prod.sectR i C).map f.2).op y) := by
          have h : f = u f.1 ≫ (Prod.sectR i C).map f.2 :=
            Prod.hom_ext (Category.comp_id _).symm (Category.id_comp _).symm
          exact congr($((congrArg (fun f ↦ G.obj.map f.op) h).trans (G.obj.map_comp _ _)) y)
        have h₁ : f₁.1 = f₂.1 := (Category.comp_id _).symm.trans
          ((congrArg Prod.fst h).trans (Category.comp_id _))
        refine (e f₁ _).trans (Eq.trans ?_ (e f₂ _).symm)
        exact congr(G.obj.map (u $h₁).op $(hx f₁.2 f₂.2 hg₁ hg₂ (congrArg Prod.snd h))) }
    { cover_preserve {_ T} hT := J.superset_covering
        (fun Y f hf ↦ ⟨Y, f, 𝟙 _, hf, (Category.id_comp _).symm⟩) hT }

theorem isContinuous_prod {D : Type*} [Category* D] {T : GrothendieckTopology D} (u : C ⥤ D)
    [u.IsContinuous J T] : ((𝟭 I).prod u).IsContinuous (levelTopology I J) (levelTopology I T) where
  op_comp_isSheaf_of_types G := isSheaf_levelTopology I fun i ↦
    u.op_comp_isSheaf_of_isSheaf_type _ ((Prod.sectR i D).op_comp_isSheaf_of_isSheaf_type T
      ((isSheaf_iff_isSheaf_of_type _ _).1 G.property))

variable (J) (A : Type*) [Category* A]

/-- The presheaf on the pairs that belongs to a system of sheaves. -/
def systemPresheaf : (Iᵒᵖ ⥤ Sheaf J A) ⥤ (I × C)ᵒᵖ ⥤ A :=
  (Functor.whiskeringRight _ _ _).obj (sheafToPresheaf J A) ⋙ Functor.uncurry ⋙
    (Functor.whiskeringLeft _ _ _).obj (prodOpEquiv I).functor

variable {I J A} in
/-- The sections of this presheaf for one index. -/
def levelIso (V : Iᵒᵖ ⥤ Sheaf J A) (i : I) :
    (Prod.sectR i C).op ⋙ (systemPresheaf I J A).obj V ≅ (V.obj (op i)).obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun {X Y} f ↦ by
    have h : (V.map (𝟙 (op i))).hom.app X = 𝟙 _ := by
      rw [V.map_id]
      rfl
    exact (Category.comp_id _).trans ((congrArg (· ≫ (V.obj (op i)).obj.map f) h))

/-- The sheaf on the pairs that belongs to a system of sheaves. -/
def systemSheaf : (Iᵒᵖ ⥤ Sheaf J A) ⥤ Sheaf (levelTopology I J) A :=
  ObjectProperty.lift _ (systemPresheaf I J A) fun V E ↦ isSheaf_levelTopology I fun i ↦
    Presieve.isSheaf_iso J (Functor.isoWhiskerRight (levelIso V i).symm (coyoneda.obj (op E)))
      ((V.obj (op i)).property E)

variable {I J A} in
theorem map_mkHom_comm (P : (I × C)ᵒᵖ ⥤ A) {i j : I} (f : i ⟶ j) {X Y : C} (g : X ⟶ Y) :
    P.map (Prod.mkHom (𝟙 j) g).op ≫ P.map (Prod.mkHom f (𝟙 X)).op =
      P.map (Prod.mkHom f (𝟙 Y)).op ≫ P.map (Prod.mkHom (𝟙 i) g).op := by
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp]
  simp

variable {I J A} in
theorem map_mkHom_comp (P : (I × C)ᵒᵖ ⥤ A) {i j l : I} (f : i ⟶ j) (g : j ⟶ l) (X : C) :
    P.map (Prod.mkHom (f ≫ g) (𝟙 X)).op =
      P.map (Prod.mkHom g (𝟙 X)).op ≫ P.map (Prod.mkHom f (𝟙 X)).op := by
  rw [← P.map_comp, ← op_comp]
  simp

/-- The system of sheaves that belongs to a sheaf on the pairs. -/
def sheafSystem : Sheaf (levelTopology I J) A ⥤ Iᵒᵖ ⥤ Sheaf J A where
  obj M :=
    { obj i := ((Prod.sectR i.unop C).sheafPushforwardContinuous A J (levelTopology I J)).obj M
      map f := ⟨{ app X := M.obj.map (Prod.mkHom f.unop (𝟙 X.unop)).op
                  naturality _ _ g := map_mkHom_comm M.obj f.unop g.unop }⟩
      map_id i := Sheaf.hom_ext (NatTrans.ext (funext fun X ↦ M.obj.map_id _))
      map_comp f g := Sheaf.hom_ext (NatTrans.ext (funext fun X ↦
        map_mkHom_comp M.obj g.unop f.unop X.unop)) }
  map f := { app i := ((Prod.sectR i.unop C).sheafPushforwardContinuous A J _).map f
             naturality _ _ g := Sheaf.hom_ext (NatTrans.ext (funext fun X ↦
               f.hom.naturality _)) }

/-- The system of the sheaf of a system. -/
def systemUnitIso : 𝟭 _ ≅ systemSheaf I J A ⋙ sheafSystem I J A :=
  NatIso.ofComponents (fun V ↦ NatIso.ofComponents (fun i ↦
      (fullyFaithfulSheafToPresheaf _ _).preimageIso (levelIso V i.unop).symm) fun {i j} f ↦
        Sheaf.hom_ext (NatTrans.ext (funext fun X ↦ by
          have h : (V.obj j).obj.map (𝟙 X) = 𝟙 _ := (V.obj j).obj.map_id X
          exact (Category.comp_id _).trans (((congrArg ((V.map f).hom.app X ≫ ·) h).trans
            (Category.comp_id _)).symm.trans (Category.id_comp _).symm)))) fun {V W} f ↦
    NatTrans.ext (funext fun i ↦ Sheaf.hom_ext (NatTrans.ext (funext fun X ↦
      (Category.comp_id _).trans (Category.id_comp _).symm)))

variable {I J A} in
theorem map_mkHom_eq (P : (I × C)ᵒᵖ ⥤ A) {X Y : I × C} (f : X ⟶ Y) :
    P.map (Prod.mkHom f.1 (𝟙 Y.2)).op ≫ P.map (Prod.mkHom (𝟙 X.1) f.2).op = P.map f.op := by
  rw [← P.map_comp, ← op_comp]
  simp

/-- The sheaf of the system of a sheaf. -/
def systemCounitIso : sheafSystem I J A ⋙ systemSheaf I J A ≅ 𝟭 _ :=
  NatIso.ofComponents (fun M ↦ (fullyFaithfulSheafToPresheaf _ _).preimageIso
    (NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
      (Category.comp_id _).trans ((map_mkHom_eq M.obj f.unop).trans (Category.id_comp _).symm)))
    fun _ ↦ Sheaf.hom_ext (NatTrans.ext (funext fun _ ↦
      (Category.comp_id _).trans (Category.id_comp _).symm))

section InverseImage

variable {D : Type*} [Category* D] (T : GrothendieckTopology D) (u : C ⥤ D) [u.IsContinuous J T]
  [((𝟭 I).prod u).IsContinuous (levelTopology I J) (levelTopology I T)]

/-- The inverse image of a system of sheaves, as a sheaf on the pairs. -/
def systemInverseImageIso :
    (Functor.whiskeringRight _ _ _).obj (u.sheafPushforwardContinuous A J T) ⋙ systemSheaf I J A ≅
      systemSheaf I T A ⋙ ((𝟭 I).prod u).sheafPushforwardContinuous A _ _ :=
  Iso.refl _

/-- The inverse image of a sheaf on the pairs, as a system of sheaves. -/
def sheafInverseImageIso : ((𝟭 I).prod u).sheafPushforwardContinuous A _ _ ⋙ sheafSystem I J A ≅
    sheafSystem I T A ⋙ (Functor.whiskeringRight _ _ _).obj (u.sheafPushforwardContinuous A J T) :=
  NatIso.ofComponents (fun M ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦
    Sheaf.hom_ext (NatTrans.ext (funext fun X ↦ (Category.comp_id _).trans (Eq.trans
      (congrArg (fun a ↦ M.obj.map (Prod.mkHom f.unop a).op) (u.map_id X.unop))
        (Category.id_comp _).symm))))
    fun _ ↦ NatTrans.ext (funext fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

end InverseImage

end WebsterWilliamson
