import Canon.Lemmas.LanglandsSatake.Convolution.ClassCategoryAssociated
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Duality.DualAssociativity

/-!
# Restrictions of classes to parts of spaces

Let maps of spaces be given to the two factors of a product and to the target of a multiplication,
compatible with a second multiplication.  A class from an inverse image along the multiplication to
an external product restricts to a class of the inverse images.  The restriction is the composite in
the category of modules with classes: what follows it are the classes followed by the restrictions
of the factors.  It is natural, bijective when inverse images are bijective on classes, and keeps
associativity, since restrictions along subobjects are epimorphisms.

## Main definitions

* `LanglandsSatake.PullbackSystem.restriction`: the restriction of a module as a map of classes.
* `LanglandsSatake.ExternalSystem.restrictClass`: the restriction of a class.
* `LanglandsSatake.IsUniversalInDegree`: families of classes that are maps, in one degree.

## Main results

* `LanglandsSatake.PullbackSystem.epi_restriction`: restrictions to subobjects are epimorphisms.
* `LanglandsSatake.ExternalSystem.restriction_comp_restrictClass`
* `LanglandsSatake.ExternalSystem.isUniversalInDegree_restrictClass`
* `LanglandsSatake.AssociatorSystem.areAssociated_of_comp_eq`
-/

noncomputable section

universe w v v' u u'

open CategoryTheory Limits Abelian

namespace LanglandsSatake

variable {V : Type u'} [Category.{v'} V] {M : V → Type u} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] [∀ P, HasExt.{w} (M P)]

open PullbackSystem PullbackSystem.Classes

/-- The product of two families of classes of which the second has one degree. -/
theorem gradedComp_apply {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {A B D : C}
    (x : ∀ n, Ext A B n) {y : ∀ n, Ext B D n} {m n l : ℕ} (hy : ∀ j, j ≠ n → y j = 0)
    (h : m + n = l) : gradedComp x y l = (x m).comp (y n) h := by
  rw [gradedComp_eq, Finset.sum_eq_single (m, n)]
  · exact dif_pos h
  · rintro ⟨i, j⟩ hp hne
    have hij : i + j = l := Finset.mem_antidiagonal.1 hp
    have hj : j ≠ n := fun e => hne (by subst e; exact Prod.ext (by dsimp only; omega) rfl)
    simp only [compIn, dif_pos hij, hy j hj, Ext.comp_zero]
  · exact fun hp => (hp (Finset.mem_antidiagonal.2 h)).elim

/-- Composites with maps at the first two places. -/
theorem mk₀_comp_comp_mk₀_comp {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C] {A B D F G : C}
    {n m l : ℕ} (f : A ⟶ B) (y : Ext B D n) (g : D ⟶ F) (x : Ext F G m) (h : n + m = l) :
    ((Ext.mk₀ f).comp (y.comp (Ext.mk₀ g) (add_zero n)) (zero_add n)).comp x h =
      (Ext.mk₀ f).comp (y.comp ((Ext.mk₀ g).comp x (zero_add m)) h) (zero_add l) := by
  rw [Ext.comp_assoc _ _ _ (zero_add n) h (by omega), Ext.comp_assoc_of_second_deg_zero]

/-- Composites with isomorphisms on both sides. -/
theorem bijective_mk₀_comp_comp_mk₀ {C : Type*} [Category* C] [Abelian C] [HasExt.{w} C]
    {A A' B B' : C} (f : A' ⟶ A) [IsIso f] (g : B ⟶ B') [IsIso g] (n : ℕ) :
    Function.Bijective fun x : Ext A B n =>
      (Ext.mk₀ f).comp (x.comp (Ext.mk₀ g) (add_zero n)) (zero_add n) :=
  Function.bijective_iff_has_inverse.2 ⟨fun y => (Ext.mk₀ (inv f)).comp
    (y.comp (Ext.mk₀ (inv g)) (add_zero n)) (zero_add n), fun x => by simp, fun x => by simp⟩

/-- A family of classes `F T ⟶ N` is universal in the degree `d` if it lives there and the maps
`S ⟶ T` from the objects with a property are the classes `F S ⟶ N` of this degree. -/
structure IsUniversalInDegree {C D : Type*} [Category* C] [Abelian C] [HasExt.{w} C] [Category* D]
    (F : D ⥤ C) {T : D} {N : C} (z : ∀ n, Ext (F.obj T) N n) (d : ℕ) (p : D → Prop) : Prop where
  /-- The classes of other degrees vanish. -/
  eq_zero : ∀ i, i ≠ d → z i = 0
  /-- The maps are the classes. -/
  bijective : ∀ S, p S → Function.Bijective fun g : S ⟶ T =>
    (Ext.mk₀ (F.map g)).comp (z d) (zero_add d)

namespace PullbackSystem

variable [∀ P, EnoughInjectives (M P)] (Φ : PullbackSystem M) {P W : V} (f : P ⟶ W) (Z : M W)

/-- The restriction of a module along a map of spaces, as a map of graded classes. -/
def restriction : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨P, (Φ.pull f).obj Z⟩ :=
  classHom f (gradedOf (𝟙 _)) (isEven_gradedOf _)

variable {Φ f Z}

omit [∀ P, EnoughInjectives (M P)] in
/-- Classes composed with that of a restriction. -/
theorem cls_restriction_comp {Q : V} (g : Q ⟶ P) {K : M Q}
    (x : ∀ n, Ext ((Φ.pull g).obj ((Φ.pull f).obj Z)) K n) :
    gradedComp (gradedPre ((Φ.compMap g f _ rfl).app Z)
      (gradedMap (Φ.pull g) (gradedOf (𝟙 ((Φ.pull f).obj Z))))) x =
        gradedPre ((Φ.compMap g f _ rfl).app Z) x := by
  rw [gradedMap_gradedOf, gradedPre_gradedOf, gradedOf_gradedComp, CategoryTheory.Functor.map_id]
  exact congrArg (gradedPre · x) (Category.comp_id _)

/-- Classes after a restriction. -/
theorem restriction_comp_classHom {Q : V} {g : Q ⟶ P} {K : M Q}
    {x : ∀ n, Ext ((Φ.pull g).obj ((Φ.pull f).obj Z)) K n} (hx : IsEven x) {h : Q ⟶ W}
    (e : g ≫ f = h) : Φ.restriction f Z ≫ classHom g x hx =
      classHom h (gradedPre ((Φ.compMap g f h e).app Z) x) (hx.gradedPre _) := by
  subst e
  exact Hom.ext' rfl ((cls_restriction_comp g x).trans (gradedPre_id _).symm)

/-- **Restrictions along subobjects are epimorphisms**: the comparisons of composites are
invertible. -/
theorem epi_restriction [Mono f] (h : ∀ {Q : V} (g : Q ⟶ P), IsIso ((Φ.compMap g f _ rfl).app Z)) :
    Epi (Φ.restriction f Z) where
  left_cancellation {Y} p q e := by
    obtain ⟨g, x, hx⟩ := p
    obtain ⟨g', x', hx'⟩ := q
    have e' := (restriction_comp_classHom hx rfl).symm.trans
      (e.trans (restriction_comp_classHom hx' rfl))
    obtain rfl : g = g' := (cancel_mono f).1 (congrArg Hom.base e')
    have := h g
    have e'' := congrArg (gradedPre (inv ((Φ.compMap g f _ rfl).app Z))) (classHom_inj e')
    rw [gradedPre_gradedPre, gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id,
      gradedPre_id] at e''
    subst e''
    rfl

/-- Restrictions are natural. -/
theorem restriction_comp_moduleMap {Z' : M W} (a : Z ⟶ Z') :
    Φ.restriction f Z ≫ (Φ.moduleMap P).map ((Φ.pull f).map a) =
      (Φ.moduleMap W).map a ≫ Φ.restriction f Z' := by
  refine (classHom_comp_moduleMap f _ _).trans
    (Eq.trans ?_ (moduleMap_comp_classHom f a (isEven_gradedOf _)).symm)
  refine Hom.ext' rfl (Eq.trans ?_ (gradedPre_id _).symm)
  change gradedPost (gradedOf (𝟙 _)) _ = gradedPre _ (gradedOf (𝟙 _))
  rw [← gradedComp_gradedOf, gradedOf_gradedComp, gradedPre_gradedOf, gradedPre_gradedOf,
    Category.id_comp, Category.comp_id]

end PullbackSystem

/-- Naturality of a comparison with an inverse. -/
theorem map_comp_inv_comp {C : Type*} [Category* C] {S T R S' T' R' : C} {c : S ⟶ T} {c' : S' ⟶ T'}
    [IsIso c] [IsIso c'] {d : S ⟶ R} {d' : S' ⟶ R'} {s : S ⟶ S'} {t : T ⟶ T'} {r : R ⟶ R'}
    (e : s ≫ c' = c ≫ t) (e' : s ≫ d' = d ≫ r) : t ≫ inv c' ≫ d' = (inv c ≫ d) ≫ r := by
  rw [Category.assoc, ← e', IsIso.eq_inv_comp, ← reassoc_of% e, IsIso.hom_inv_id_assoc]

namespace ExternalSystem

variable {Φ : PullbackSystem M} (E : ExternalSystem Φ) {P Q U P' Q' U' : V} {p : P' ⟶ P}
  {q : Q' ⟶ Q} {u : U' ⟶ U} {μ : (E.tensor.obj P).obj Q ⟶ U} {μ' : (E.tensor.obj P').obj Q' ⟶ U'}
  (h : μ' ≫ u = E.tmap p q ≫ μ) {A : M P} {B : M Q} {Z : M U}

section

variable [IsIso ((Φ.compMap μ' u _ rfl).app Z)]

/-- The restriction of a class `μ^*Z ⟶ A ⊠ B` to parts of the three spaces. -/
def restrictClass {n : ℕ} (x : Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n) :
    Ext ((Φ.pull μ').obj ((Φ.pull u).obj Z))
      (((E.ext P' Q').obj ((Φ.pull p).obj A)).obj ((Φ.pull q).obj B)) n :=
  (Ext.mk₀ (inv ((Φ.compMap μ' u _ rfl).app Z) ≫ (Φ.compMap (E.tmap p q) μ _ h.symm).app Z)).comp
    ((x.mapExactFunctor (Φ.pull (E.tmap p q))).comp (Ext.mk₀ (E.theta p q A B)) (add_zero n))
      (zero_add n)

/-- **Restrictions of classes are natural.** -/
theorem mk₀_comp_restrictClass {A' : M P} {B' : M Q} {Z' : M U}
    [IsIso ((Φ.compMap μ' u _ rfl).app Z')] {z : Z ⟶ Z'}
    {w : ((E.ext P Q).obj A).obj B ⟶ ((E.ext P Q).obj A').obj B'}
    {w' : ((E.ext P' Q').obj ((Φ.pull p).obj A)).obj ((Φ.pull q).obj B) ⟶
      ((E.ext P' Q').obj ((Φ.pull p).obj A')).obj ((Φ.pull q).obj B')}
    (hw : (Φ.pull (E.tmap p q)).map w ≫ E.theta p q A' B' = E.theta p q A B ≫ w') {n : ℕ}
    {x : Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n}
    {x' : Ext ((Φ.pull μ).obj Z') (((E.ext P Q).obj A').obj B') n}
    (e : (Ext.mk₀ ((Φ.pull μ).map z)).comp x' (zero_add n) = x.comp (Ext.mk₀ w) (add_zero n)) :
    (Ext.mk₀ ((Φ.pull μ').map ((Φ.pull u).map z))).comp (E.restrictClass h x') (zero_add n) =
      (E.restrictClass h x).comp (Ext.mk₀ w') (add_zero n) := by
  have e₁ := (Φ.compMap μ' u _ rfl).naturality z
  have e₂ := (Φ.compMap (E.tmap p q) μ _ h.symm).naturality z
  dsimp only [Functor.comp_map] at e₁ e₂
  have e₃ : (Φ.pull μ').map ((Φ.pull u).map z) ≫ inv ((Φ.compMap μ' u _ rfl).app Z') ≫
      (Φ.compMap (E.tmap p q) μ _ h.symm).app Z' = (inv ((Φ.compMap μ' u _ rfl).app Z) ≫
        (Φ.compMap (E.tmap p q) μ _ h.symm).app Z) ≫ (Φ.pull (E.tmap p q)).map
          ((Φ.pull μ).map z) := by
    exact map_comp_inv_comp e₁ e₂
  have e₄ := congrArg (fun t => t.mapExactFunctor (Φ.pull (E.tmap p q))) e
  simp only [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀] at e₄
  unfold restrictClass
  rw [Ext.mk₀_comp_mk₀_assoc, e₃, ← Ext.mk₀_comp_mk₀_assoc, Ext.comp_assoc_of_third_deg_zero]
  refine congrArg ((Ext.mk₀ _).comp · (zero_add n)) ?_
  rw [← Ext.comp_assoc_of_third_deg_zero, e₄, Ext.comp_assoc_of_third_deg_zero,
    Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀, hw]

omit [∀ P, HasExt.{w} (M P)] [IsIso ((Φ.compMap μ' u _ rfl).app Z)] in
/-- The comparison for a product of maps is natural. -/
theorem map_emap_comp_theta {A' : M P} {B' : M Q} (a : A ⟶ A') (b : B ⟶ B') :
    (Φ.pull (E.tmap p q)).map (E.emap a b) ≫ E.theta p q A' B' =
      E.theta p q A B ≫ E.emap ((Φ.pull p).map a) ((Φ.pull q).map b) := by
  rw [emap, Functor.map_comp, Category.assoc, E.theta_naturality_right, ← Category.assoc,
    E.theta_naturality_left, Category.assoc]

/-- Restrictions of classes preceded by maps. -/
theorem mk₀_map_comp_restrictClass {Z' : M U} [IsIso ((Φ.compMap μ' u _ rfl).app Z')] (z : Z ⟶ Z')
    {n : ℕ} (x : Ext ((Φ.pull μ).obj Z') (((E.ext P Q).obj A).obj B) n) :
    (Ext.mk₀ ((Φ.pull μ').map ((Φ.pull u).map z))).comp (E.restrictClass h x) (zero_add n) =
      E.restrictClass h ((Ext.mk₀ ((Φ.pull μ).map z)).comp x (zero_add n)) :=
  (E.mk₀_comp_restrictClass h (w := 𝟙 _) (w' := 𝟙 _) (by simp)
    (Ext.comp_mk₀_id _).symm).trans (Ext.comp_mk₀_id _)

/-- Classes whose inverse images are bijective have bijective restrictions. -/
theorem bijective_restrictClass [IsIso ((Φ.compMap (E.tmap p q) μ _ h.symm).app Z)]
    [IsIso (E.theta p q A B)] {n : ℕ} (hb : Function.Bijective
      fun x : Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n =>
        x.mapExactFunctor (Φ.pull (E.tmap p q))) :
    Function.Bijective fun x : Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n =>
      E.restrictClass h x :=
  (bijective_mk₀_comp_comp_mk₀ _ _ n).comp hb

omit [IsIso ((Φ.compMap μ' u _ rfl).app Z)] in
/-- Restrictions of universal families are universal when the restriction of classes is
bijective. -/
theorem isUniversalInDegree_restrictClass
    [∀ {Q P W : V} (g : Q ⟶ P) (f : P ⟶ W) (h : Q ⟶ W) (e : g ≫ f = h) (K : M W),
      IsIso ((Φ.compMap g f h e).app K)] [IsIso (E.theta p q A B)] {D : Type*} [Category* D]
    {L : D ⥤ M U} {T : D}
    {z : ∀ n, Ext ((Φ.pull μ).obj (L.obj T)) (((E.ext P Q).obj A).obj B) n} {d : ℕ} {r : D → Prop}
    (hz : IsUniversalInDegree (L ⋙ Φ.pull μ) z d r) (hb : ∀ Z : M U, Function.Bijective
      fun x : Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) d =>
        x.mapExactFunctor (Φ.pull (E.tmap p q))) :
    IsUniversalInDegree ((L ⋙ Φ.pull u) ⋙ Φ.pull μ') (fun n => E.restrictClass h (z n)) d r where
  eq_zero i hi := by simp [hz.eq_zero i hi, ExternalSystem.restrictClass]
  bijective S hS := by
    refine (congrArg Function.Bijective (funext fun g => ?_)).mpr
      ((E.bijective_restrictClass h (hb (L.obj S))).comp (hz.bijective S hS))
    exact E.mk₀_map_comp_restrictClass h (L.map g) (z d)

/-- Restrictions of even families are even. -/
theorem isEven_restrictClass {x : ∀ n, Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n}
    (hx : IsEven x) : IsEven fun n => E.restrictClass h (x n) :=
  ((hx.gradedMap (Φ.pull (E.tmap p q))).gradedPost (E.theta p q A B)).gradedPre _

end

variable [∀ P, EnoughInjectives (M P)]

omit [∀ P, EnoughInjectives (M P)] in
/-- Classes composed with that of a product of restrictions. -/
theorem cls_comp_prodHom_restriction
    (x : ∀ n, Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n) :
    gradedComp (gradedPre ((Φ.compMap (E.tmap p q) μ _ rfl).app Z)
        (gradedMap (Φ.pull (E.tmap p q)) x))
      (gradedPre (E.theta p q A B) (E.extClasses (gradedOf (𝟙 ((Φ.pull p).obj A)))
        (gradedOf (𝟙 ((Φ.pull q).obj B))))) =
      gradedPre ((Φ.compMap (E.tmap p q) μ _ rfl).app Z)
        (gradedPost (gradedMap (Φ.pull (E.tmap p q)) x) (E.theta p q A B)) := by
  rw [E.extClasses_gradedOf, gradedPre_gradedOf, gradedComp_gradedOf, gradedPre_gradedPost]
  refine congrArg (fun f => gradedPre _ (gradedPost _ f)) ?_
  simp [emap]

/-- **The restriction of a family to parts**: classes of the parts that follow the restriction are
those that restrictions of the factors follow. -/
theorem restriction_comp_restrictClass
    {x : ∀ n, Ext ((Φ.pull μ).obj Z) (((E.ext P Q).obj A).obj B) n} (hx : IsEven x)
    [IsIso ((Φ.compMap μ' u _ rfl).app Z)] :
    Φ.restriction u Z ≫
        classHom μ' (fun n => E.restrictClass h (x n)) (E.isEven_restrictClass h hx) =
      (classHom μ x hx : (⟨U, Z⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (Φ.restriction p A) (Φ.restriction q B) := by
  refine (restriction_comp_classHom _ rfl).trans (Hom.ext' h ?_)
  refine Eq.trans ?_ (congrArg (gradedPre _) (E.cls_comp_prodHom_restriction x).symm)
  refine (gradedPre_gradedPre _ _ _).trans (Eq.trans ?_ (gradedPre_gradedPre _ _ _).symm)
  refine congrArg (gradedPre · _) ((IsIso.hom_inv_id_assoc _ _).trans ?_)
  exact Φ.compMap_congr (E.tmap p q) μ h.symm rfl Z

end ExternalSystem

namespace AssociatorSystem

variable [∀ P, EnoughInjectives (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  (N : AssociatorSystem E)

/-- Equal composites of the two bracketings pass to the targets of maps of which the first is an
epimorphism. -/
theorem comp_eq_of_epi {X Y Z XY YZ S S' X₁ Y₁ Z₁ XY₁ YZ₁ S₁ S₁' : Φ.Classes} {f : X ⟶ X₁}
    {g : Y ⟶ Y₁} {h : Z ⟶ Z₁} {i : XY ⟶ XY₁} {j : YZ ⟶ YZ₁} {r : S ⟶ S₁} {r' : S' ⟶ S₁'} [Epi r]
    {a : S ⟶ S'} {a₁ : S₁ ⟶ S₁'} {x : XY ⟶ E.prodObj X Y} {x₁ : XY₁ ⟶ E.prodObj X₁ Y₁}
    {y : S ⟶ E.prodObj XY Z} {y₁ : S₁ ⟶ E.prodObj XY₁ Z₁} {x' : YZ ⟶ E.prodObj Y Z}
    {x₁' : YZ₁ ⟶ E.prodObj Y₁ Z₁} {y' : S' ⟶ E.prodObj X YZ} {y₁' : S₁' ⟶ E.prodObj X₁ YZ₁}
    (ha : r ≫ a₁ = a ≫ r') (hx : i ≫ x₁ = x ≫ E.prodHom f g) (hy : r ≫ y₁ = y ≫ E.prodHom i h)
    (hx' : j ≫ x₁' = x' ≫ E.prodHom g h) (hy' : r' ≫ y₁' = y' ≫ E.prodHom f j)
    (e : y ≫ E.prodHom x (𝟙 Z) = a ≫ y' ≫ E.prodHom (𝟙 X) x' ≫ N.assoc X Y Z) :
    y₁ ≫ E.prodHom x₁ (𝟙 Z₁) = a₁ ≫ y₁' ≫ E.prodHom (𝟙 X₁) x₁' ≫ N.assoc X₁ Y₁ Z₁ := by
  have e₁ : E.prodHom i h ≫ E.prodHom x₁ (𝟙 Z₁) =
      E.prodHom x (𝟙 Z) ≫ E.prodHom (E.prodHom f g) h := by
    rw [← E.prodHom_comp, ← E.prodHom_comp, hx, Category.comp_id, Category.id_comp]
  have e₂ : E.prodHom f j ≫ E.prodHom (𝟙 X₁) x₁' =
      E.prodHom (𝟙 X) x' ≫ E.prodHom f (E.prodHom g h) := by
    rw [← E.prodHom_comp, ← E.prodHom_comp, hx', Category.comp_id, Category.id_comp]
  rw [← cancel_epi r, reassoc_of% hy, e₁, reassoc_of% e, reassoc_of% ha, reassoc_of% hy',
    reassoc_of% e₂, N.assoc_naturality]

variable {P Q R U T W : V} {μPQ : (E.tensor.obj P).obj Q ⟶ U}
  {μUR : (E.tensor.obj U).obj R ⟶ W} {μQR : (E.tensor.obj Q).obj R ⟶ T}
  {μPT : (E.tensor.obj P).obj T ⟶ W}
  (hμ : N.assocV P Q R ≫ E.tmap (𝟙 P) μQR ≫ μPT = E.tmap μPQ (𝟙 R) ≫ μUR)
  {A : M P} {B : M Q} {C : M R} {AB : M U} {BC : M T} {Z Z' : M W}
  {x : ∀ i, Ext ((Φ.pull μPQ).obj AB) (((E.ext P Q).obj A).obj B) i} (hx : IsEven x)
  {y : ∀ i, Ext ((Φ.pull μUR).obj Z) (((E.ext U R).obj AB).obj C) i} (hy : IsEven y)
  {x' : ∀ i, Ext ((Φ.pull μQR).obj BC) (((E.ext Q R).obj B).obj C) i} (hx' : IsEven x')
  {y' : ∀ i, Ext ((Φ.pull μPT).obj Z') (((E.ext P T).obj A).obj BC) i} (hy' : IsEven y')
  {a : Z ⟶ Z'}

/-- **Equal products of families give equal composites of classes.** -/
theorem comp_eq_of_gradedComp_eq
    (h : gradedComp (gradedPre ((Φ.compMap (E.tmap μPQ (𝟙 R)) μUR _ rfl).app Z)
          (gradedMap (Φ.pull (E.tmap μPQ (𝟙 R))) y))
        (gradedPre (E.theta μPQ (𝟙 R) AB C) (E.extClasses x (gradedOf ((Φ.idMap R).app C)))) =
      gradedPre ((Φ.pull (E.tmap μPQ (𝟙 R) ≫ μUR)).map a ≫
          (Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app Z')
        (gradedPost (gradedMap (Φ.pull (N.assocV P Q R))
          (gradedComp (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app Z')
            (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y'))
            (gradedPre (E.theta (𝟙 P) μQR A BC)
              (E.extClasses (gradedOf ((Φ.idMap P).app A)) x')))) (N.assocM A B C))) :
    (classHom μUR y hy : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (classHom μPQ x hx : (⟨U, AB⟩ : Φ.Classes) ⟶ ⟨_, _⟩) (𝟙 (⟨R, C⟩ : Φ.Classes)) =
      (Φ.moduleMap W).map a ≫ (classHom μPT y' hy' : (⟨W, Z'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (𝟙 (⟨P, A⟩ : Φ.Classes)) (classHom μQR x' hx' : (⟨T, BC⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
          N.assoc ⟨P, A⟩ ⟨Q, B⟩ ⟨R, C⟩ := by
  let q := (classHom μPT y' hy' : (⟨W, Z'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
    E.prodHom (𝟙 (⟨P, A⟩ : Φ.Classes)) (classHom μQR x' hx' : (⟨T, BC⟩ : Φ.Classes) ⟶ ⟨_, _⟩)
  have e : q ≫ N.assoc ⟨P, A⟩ ⟨Q, B⟩ ⟨R, C⟩ =
      classHom (E.tmap μPQ (𝟙 R) ≫ μUR)
        (gradedPre ((Φ.compMap (N.assocV P Q R) (E.tmap (𝟙 P) μQR ≫ μPT) _ hμ).app Z')
          (gradedPost (gradedMap (Φ.pull (N.assocV P Q R)) (Hom.cls q)) (N.assocM A B C)))
        (((Hom.even q).gradedMap _).gradedPost _ |>.gradedPre _) := by
    refine Hom.ext' hμ ?_
    change gradedComp (gradedPre _ (gradedMap _ (Hom.cls q))) (gradedOf _) = gradedPre _ _
    refine (gradedComp_gradedOf _ _).trans ((gradedPre_gradedPost _ _ _).trans ?_)
    refine Eq.trans ?_ (gradedPre_gradedPre _ _ _).symm
    exact congrArg (gradedPre · _) (Φ.compMap_congr _ _ rfl hμ Z')
  refine Eq.trans ?_ (congrArg (fun z => (Φ.moduleMap W).map a ≫ z)
    (e.symm.trans (Category.assoc _ _ _)))
  refine Eq.trans ?_ (moduleMap_comp_classHom _ a _).symm
  exact Hom.ext' rfl (h.trans ((gradedPre_gradedPre _ _ _).symm.trans (gradedPre_id _).symm))

omit [∀ P, EnoughInjectives (M P)] in
/-- Restriction of the second class of a composite over `1 × μ`. -/
theorem lastComp_comp {m n l : ℕ} (h : n + m = l)
    (z : Ext ((Φ.pull μQR).obj BC) (((E.ext Q R).obj B).obj C) m)
    (t : Ext ((Φ.pull μPT).obj Z') (((E.ext P T).obj A).obj BC) n) (a : Z ⟶ Z') :
    lastComp h z ((Ext.mk₀ ((Φ.pull μPT).map a)).comp t (zero_add n)) =
      (Ext.mk₀ ((Φ.pull (E.tmap (𝟙 P) μQR)).map ((Φ.pull μPT).map a))).comp (lastComp h z t)
        (zero_add l) := by
  simp only [lastComp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
  exact Ext.comp_assoc _ _ _ _ _ (by omega)

/-- **Associated classes of one degree** from equal composites of graded classes. -/
theorem areAssociated_of_comp_eq
    (h : (classHom μUR y hy : (⟨W, Z⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (classHom μPQ x hx : (⟨U, AB⟩ : Φ.Classes) ⟶ ⟨_, _⟩) (𝟙 (⟨R, C⟩ : Φ.Classes)) =
      (Φ.moduleMap W).map a ≫ (classHom μPT y' hy' : (⟨W, Z'⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫
        E.prodHom (𝟙 (⟨P, A⟩ : Φ.Classes))
          (classHom μQR x' hx' : (⟨T, BC⟩ : Φ.Classes) ⟶ ⟨_, _⟩) ≫ N.assoc ⟨P, A⟩ ⟨Q, B⟩ ⟨R, C⟩)
    {m n m' n' l : ℕ} (hm : ∀ i, i ≠ m → x i = 0) (hm' : ∀ i, i ≠ m' → x' i = 0) (e : n + m = l)
    (e' : n' + m' = l) : N.AreAssociated hμ (firstComp e (x m) (y n))
      (lastComp e' (x' m') ((Ext.mk₀ ((Φ.pull μPT).map a)).comp (y' n') (zero_add n'))) := by
  have k := congrFun (N.gradedComp_eq_of_comp_eq hμ hx hy hx' hy' a h) l
  rw [gradedComp_apply _ (n := m) (fun i hi => by
    rw [gradedMap, hm i hi, Ext.mapExactFunctor_zero]) e] at k
  have k' := gradedComp_apply (gradedPre ((Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).app Z')
    (gradedPost (gradedMap (Φ.pull (E.tmap (𝟙 P) μQR)) y') ((E.thetaRight μQR A).app BC)))
      (y := gradedMap ((E.ext P _).obj A) x') (n := m') (fun i hi => by
        rw [gradedMap, hm' i hi, Ext.mapExactFunctor_zero]) e'
  unfold gradedPre gradedPost gradedMap at k k'
  rw [k', mk₀_comp_comp_mk₀_comp, mk₀_comp_comp_mk₀_comp] at k
  refine k.trans ?_
  change (Ext.mk₀ _).comp ((((Ext.mk₀ _).comp (lastComp e' (x' m') (y' n'))
    (zero_add l)).mapExactFunctor (Φ.pull (N.assocV P Q R))).comp _ _) (zero_add l) = _
  rw [lastComp_comp]
  have e₂ := (Φ.compMap (N.assocV P Q R) _ _ hμ).naturality a
  have e₃ := (Φ.compMap (E.tmap (𝟙 P) μQR) μPT _ rfl).naturality a
  dsimp only [Functor.comp_map] at e₂ e₃
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
    Ext.mapExactFunctor_mk₀, Ext.comp_assoc_of_third_deg_zero, Ext.comp_assoc_of_third_deg_zero,
    Ext.mk₀_comp_mk₀_assoc, Ext.mk₀_comp_mk₀_assoc, e₂]
  refine congrArg (fun t => (Ext.mk₀ t).comp _ (zero_add l)) ((Category.assoc _ _ _).trans
    (Eq.trans (congrArg _ ?_) (Category.assoc _ _ _).symm))
  exact (Functor.map_comp _ _ _).symm.trans ((congrArg _ e₃).trans (Functor.map_comp _ _ _))

end AssociatorSystem

end LanglandsSatake
