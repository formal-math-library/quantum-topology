/-
The tensor product of components of an extension is their relative tensor product.
-/
import Canon.Lemmas.TensorCat.GradedExtension.TensorBalanced
import Canon.Lemmas.TensorCat.TensorFactorScalar
import Canon.TensorCat.TC.Composite
import Mathlib.CategoryTheory.Idempotents.FunctorCategories

/-!
# The universal property of the tensor product of components

A nonzero object `x` of degree `g` has an object `z` of degree `g⁻¹` with the unit a direct summand
of `x ⊗ z`. Thus every `y` of degree `g * h` is naturally a direct summand of `x ⊗ (z ⊗ y)`, with
`z ⊗ y` of degree `h`, and `z ⊗ a` comes from `C` for `a` of degree `g`. So a balanced functor on
the components of degree `g`, `h` factors uniquely through the tensor product.

* `TensorCat.GradedExtension.isRelativeDeligneProduct_tensorBalanced`: the universal property.
* `TensorCat.GradedExtension.tensorComposite`: the component of degree `g * h` as the composite.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w t

/-- A retract of a right exact linear functor is right exact linear. -/
theorem IsRightExactLinear.of_retract {k : Type w} [Field k] {A B : Type (w + 1)} [Category.{w} A]
    [Preadditive A] [Linear k A] [Category.{w} B] [Preadditive B] [Linear k B] {F F' : A ⥤ B}
    (σ : F ⟶ F') (π : F' ⟶ F) (hσπ : σ ≫ π = 𝟙 F) (hF : IsRightExactLinear k F') :
    IsRightExactLinear k F := by
  obtain ⟨hadd, hlin, hcol⟩ := hF
  have hid : ∀ X, σ.app X ≫ π.app X = 𝟙 (F.obj X) := fun X => by
    rw [← NatTrans.comp_app, hσπ, NatTrans.id_app]
  have hmap : ∀ {X Y : A} (f : X ⟶ Y), F.map f = σ.app X ≫ F'.map f ≫ π.app Y := fun f => by
    rw [← σ.naturality_assoc, hid, Category.comp_id]
  refine ⟨⟨fun {X Y f f'} => by
      rw [hmap (f + f'), hmap f, hmap f', F'.map_add, Preadditive.add_comp, Preadditive.comp_add]⟩,
    ⟨fun f r => by
      rw [hmap (r • f), hmap f, F'.map_smul, Linear.smul_comp, Linear.comp_smul]⟩,
    ⟨fun J _ _ => ?_⟩⟩
  refine ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩
  let t : Cocone (K ⋙ F) → Cocone (K ⋙ F') := fun s =>
    { pt := s.pt
      ι :=
        { app := fun j => π.app (K.obj j) ≫ s.ι.app j
          naturality := fun j j' f => by
            have h : F.map (K.map f) ≫ s.ι.app j' = s.ι.app j := s.w f
            simp [h] } }
  have hG := isColimitOfPreserves F' hc
  exact
    { desc := fun s => σ.app c.pt ≫ hG.desc (t s)
      fac := fun s j => by
        have h : F'.map (c.ι.app j) ≫ hG.desc (t s) = π.app (K.obj j) ≫ s.ι.app j :=
          hG.fac (t s) j
        simp only [Functor.mapCocone_ι_app]
        rw [σ.naturality_assoc, h, reassoc_of% (hid (K.obj j))]
      uniq := fun s φ hφ => by
        have h : π.app c.pt ≫ φ = hG.desc (t s) := hG.uniq (t s) _ fun j => by
          simp only [Functor.mapCocone_ι_app]
          rw [π.naturality_assoc]
          exact congrArg _ (hφ j)
        rw [← h, reassoc_of% (hid c.pt)] }

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : GradedExtension C G)

/-- Each component has an object with the unit a direct summand of its product with an object
of the inverse degree. -/
theorem exists_unit_retract (g : G) :
    ∃ (x : (E.component g).carrier) (z : E.total.carrier) (i : 𝟙_ E.total.carrier ⟶ x.obj ⊗ z)
      (r : x.obj ⊗ z ⟶ 𝟙_ E.total.carrier), E.grading.component g⁻¹ z ∧ i ≫ r = 𝟙 _ := by
  have := E.isFusion
  obtain ⟨x, hx, hx0⟩ := E.isFaithful g
  obtain ⟨hR⟩ := E.total.rigid
  have : Simple (𝟙_ E.total.carrier) := IsFusion.simple_unit k E.total.carrier
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := E.grading.exists_decomposition xᘁ
  let co : 𝟙_ E.total.carrier ⟶ x ⊗ b.pt := η_ x xᘁ ≫ x ◁ e.hom
  have hco : η_ x xᘁ ≠ 0 := fun h0 => hx0 ((IsZero.iff_id_eq_zero x).2 (by
    calc 𝟙 x = (λ_ x).inv ≫ η_ x xᘁ ▷ x ≫ (α_ _ _ _).hom ≫ x ◁ ε_ x xᘁ ≫ (ρ_ x).hom := by
          simp [ExactPairing.evaluation_coevaluation_assoc]
      _ = 0 := by simp [h0]))
  obtain ⟨j, hj⟩ : ∃ j, co ≫ x ◁ b.π j ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    apply hco
    have h : co = 0 := by
      rw [← Category.comp_id co, ← whiskerLeft_id, ← IsBilimit.total hb, whiskerLeft_sum,
        Preadditive.comp_sum]
      exact Finset.sum_eq_zero fun j _ => by
        rw [whiskerLeft_comp, ← Category.assoc, hne j, zero_comp]
    rw [← cancel_mono (x ◁ e.hom), zero_comp]
    exact h
  have hdeg : d j = g⁻¹ := by
    by_contra hne
    exact hj (E.grading.eq_zero_of_ne (fun h => hne (eq_inv_of_mul_eq_one_right h.symm))
      E.grading.unit_mem (E.grading.tensor_mem hx (hY j)) _)
  have := IsLocallyFinite.hasKernels k E.total.carrier
  obtain ⟨r, hr⟩ := IsSemisimpleObject.exists_retraction
    (IsSemisimple.isSemisimpleObject (x ⊗ Y j)) hj
  exact ⟨⟨x, hx⟩, Y j, co ≫ x ◁ b.π j, r, hdeg ▸ hY j, hr⟩

section Universal

variable {g h m : G} (p : g * h = m) (x : (E.component g).carrier) (z : E.total.carrier)
  (hz : E.grading.component g⁻¹ z)

/-- Tensoring with `z` sends degree `m` to degree `h`. -/
def divide : (E.component m).carrier ⥤ (E.component h).carrier :=
  ObjectProperty.lift _ ((E.grading.component m).ι ⋙ tensorLeft z) fun y =>
    (inv_mul_eq_iff_eq_mul.mpr p.symm) ▸ E.grading.tensor_mem hz y.property

theorem divide_isRightExactLinear : IsRightExactLinear k (E.divide p z hz) :=
  E.isRightExactLinear_of_comp_component_ι
    ((E.component_ι_isRightExactLinear m).comp (E.total.tensor_bilinear.1 z))

include hz in
/-- For `a` of degree `g` the object `z ⊗ a` comes from `C`. -/
theorem exists_inclIso (a : (E.component g).carrier) :
    ∃ c, Nonempty (E.incl.obj c ≅ z ⊗ a.obj) := by
  have := E.ι_isEquivalence
  let y : (E.grading.component 1).FullSubcategory :=
    ⟨z ⊗ a.obj, by simpa using E.grading.tensor_mem hz a.property⟩
  exact ⟨E.ι.objPreimage y, ⟨(E.grading.component 1).ι.mapIso (E.ι.objObjPreimageIso y)⟩⟩

variable (i : 𝟙_ E.total.carrier ⟶ x.obj ⊗ z) (r : x.obj ⊗ z ⟶ 𝟙_ E.total.carrier)

/-- `y ⟶ x ⊗ (z ⊗ y)`. -/
def retractI : 𝟭 (E.component m).carrier ⟶ E.divide p z hz ⋙ (E.tensorFunctor p).obj x where
  app y := ObjectProperty.homMk ((λ_ y.obj).inv ≫ i ▷ y.obj ≫ (α_ x.obj z y.obj).hom)
  naturality y y' f := by
    apply ObjectProperty.hom_ext
    change f.hom ≫ (λ_ y'.obj).inv ≫ i ▷ y'.obj ≫ (α_ x.obj z y'.obj).hom =
      ((λ_ y.obj).inv ≫ i ▷ y.obj ≫ (α_ x.obj z y.obj).hom) ≫ x.obj ◁ z ◁ f.hom
    simp only [Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]

/-- `x ⊗ (z ⊗ y) ⟶ y`. -/
def retractR : E.divide p z hz ⋙ (E.tensorFunctor p).obj x ⟶ 𝟭 (E.component m).carrier where
  app y := ObjectProperty.homMk ((α_ x.obj z y.obj).inv ≫ r ▷ y.obj ≫ (λ_ y.obj).hom)
  naturality y y' f := by
    apply ObjectProperty.hom_ext
    change x.obj ◁ z ◁ f.hom ≫ (α_ x.obj z y'.obj).inv ≫ r ▷ y'.obj ≫ (λ_ y'.obj).hom =
      ((α_ x.obj z y.obj).inv ≫ r ▷ y.obj ≫ (λ_ y.obj).hom) ≫ f.hom
    simp only [Category.assoc]
    rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]

theorem retractI_retractR (hir : i ≫ r = 𝟙 _) (y : (E.component m).carrier) :
    (E.retractI p x z hz i).app y ≫ (E.retractR p x z hz r).app y = 𝟙 y := by
  apply ObjectProperty.hom_ext
  change ((λ_ y.obj).inv ≫ i ▷ y.obj ≫ (α_ x.obj z y.obj).hom) ≫
    (α_ x.obj z y.obj).inv ≫ r ▷ y.obj ≫ (λ_ y.obj).hom = 𝟙 y.obj
  simp [← comp_whiskerRight_assoc, hir]

variable {a a' : (E.component g).carrier} {c c' : C.carrier} (e : E.incl.obj c ≅ z ⊗ a.obj)
  (e' : E.incl.obj c' ≅ z ⊗ a'.obj)

/-- The balancing of the tensor product of components. -/
abbrev tensorBal (a : (E.component g).carrier) (d : C.carrier) (b : (E.component h).carrier) :
    ((E.tensorFunctor p).obj (a ⊙ᵣ d)).obj b ≅ ((E.tensorFunctor p).obj a).obj (d ⊙ₗ b) :=
  (E.tensorBalanced p).balancing a d b

/-- `c ⊙ b ≅ z ⊗ (a ⊗ b)`. -/
def moveIso (b : (E.component h).carrier) :
    c ⊙ₗ b ≅ (E.divide p z hz).obj (((E.tensorFunctor p).obj a).obj b) :=
  ObjectProperty.isoMk _ (whiskerRightIso e b.obj ≪≫ α_ z a.obj b.obj)

/-- `a ⟶ x ⊙ c`. -/
def moveI : a ⟶ x ⊙ᵣ c :=
  ObjectProperty.homMk
    ((λ_ a.obj).inv ≫ i ▷ a.obj ≫ (α_ x.obj z a.obj).hom ≫ x.obj ◁ e.inv)

/-- `x ⊙ c ⟶ a`. -/
def moveR : x ⊙ᵣ c ⟶ a :=
  ObjectProperty.homMk
    (x.obj ◁ e.hom ≫ (α_ x.obj z a.obj).inv ≫ r ▷ a.obj ≫ (λ_ a.obj).hom)

theorem moveI_moveR (hir : i ≫ r = 𝟙 _) : E.moveI x z i e ≫ E.moveR x z r e = 𝟙 a := by
  apply ObjectProperty.hom_ext
  change ((λ_ a.obj).inv ≫ i ▷ a.obj ≫ (α_ x.obj z a.obj).hom ≫ x.obj ◁ e.inv) ≫
    x.obj ◁ e.hom ≫ (α_ x.obj z a.obj).inv ≫ r ▷ a.obj ≫ (λ_ a.obj).hom = 𝟙 a.obj
  simp [← comp_whiskerRight_assoc, hir]

theorem retractI_tensor (b : (E.component h).carrier) :
    (E.retractI p x z hz i).app (((E.tensorFunctor p).obj a).obj b) =
      ((E.tensorFunctor p).map (E.moveI x z i e)).app b ≫
        (E.tensorBal p x c b).hom ≫
          ((E.tensorFunctor p).obj x).map (E.moveIso p z hz e b).hom := by
  apply ObjectProperty.hom_ext
  change (λ_ (a.obj ⊗ b.obj)).inv ≫ i ▷ (a.obj ⊗ b.obj) ≫ (α_ x.obj z (a.obj ⊗ b.obj)).hom =
    ((λ_ a.obj).inv ≫ i ▷ a.obj ≫ (α_ x.obj z a.obj).hom ≫ x.obj ◁ e.inv) ▷ b.obj ≫
      (α_ x.obj (E.incl.obj c) b.obj).hom ≫
        x.obj ◁ (e.hom ▷ b.obj ≫ (α_ z a.obj b.obj).hom)
  trans ((λ_ a.obj).inv ≫ i ▷ a.obj) ▷ b.obj ⊗≫ x.obj ◁ ((e.inv ≫ e.hom) ▷ b.obj) ⊗≫ 𝟙 _
  · rw [e.inv_hom_id]
    monoidal
  · monoidal

theorem retractR_tensor (b : (E.component h).carrier) :
    (E.tensorBal p x c b).hom ≫
        ((E.tensorFunctor p).obj x).map (E.moveIso p z hz e b).hom ≫
          (E.retractR p x z hz r).app (((E.tensorFunctor p).obj a).obj b) =
      ((E.tensorFunctor p).map (E.moveR x z r e)).app b := by
  apply ObjectProperty.hom_ext
  change (α_ x.obj (E.incl.obj c) b.obj).hom ≫
      x.obj ◁ (e.hom ▷ b.obj ≫ (α_ z a.obj b.obj).hom) ≫
        (α_ x.obj z (a.obj ⊗ b.obj)).inv ≫ r ▷ (a.obj ⊗ b.obj) ≫ (λ_ (a.obj ⊗ b.obj)).hom =
    (x.obj ◁ e.hom ≫ (α_ x.obj z a.obj).inv ≫ r ▷ a.obj ≫ (λ_ a.obj).hom) ▷ b.obj
  monoidal

theorem exists_inclMap (f : a ⟶ a') :
    ∃ φ : c ⟶ c', E.incl.map φ ≫ e'.hom = e.hom ≫ z ◁ f.hom := by
  have := E.ι_isEquivalence
  refine ⟨E.ι.preimage (ObjectProperty.homMk (e.hom ≫ z ◁ f.hom ≫ e'.inv)), ?_⟩
  simp

theorem moveI_naturality {f : a ⟶ a'} {φ : c ⟶ c'}
    (hφ : E.incl.map φ ≫ e'.hom = e.hom ≫ z ◁ f.hom) :
    E.moveI x z i e ≫ x ⊴ᵣ φ = f ≫ E.moveI x z i e' := by
  apply ObjectProperty.hom_ext
  have h' : e.inv ≫ E.incl.map φ = z ◁ f.hom ≫ e'.inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hφ]
  change ((λ_ a.obj).inv ≫ i ▷ a.obj ≫ (α_ x.obj z a.obj).hom ≫ x.obj ◁ e.inv) ≫
      x.obj ◁ E.incl.map φ =
    f.hom ≫ (λ_ a'.obj).inv ≫ i ▷ a'.obj ≫ (α_ x.obj z a'.obj).hom ≫ x.obj ◁ e'.inv
  simp only [Category.assoc, ← whiskerLeft_comp, h']
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    associator_naturality_right_assoc, whiskerLeft_comp]

theorem moveIso_naturality {f : a ⟶ a'} {φ : c ⟶ c'}
    (hφ : E.incl.map φ ≫ e'.hom = e.hom ≫ z ◁ f.hom) {b b' : (E.component h).carrier}
    (v : b ⟶ b') :
    (φ ⊙ₗₘ v) ≫ (E.moveIso p z hz e' b').hom = (E.moveIso p z hz e b).hom ≫
      (E.divide p z hz).map (((E.tensorFunctor p).map f).app b ≫
        ((E.tensorFunctor p).obj a').map v) := by
  apply ObjectProperty.hom_ext
  change (E.incl.map φ ▷ b.obj ≫ E.incl.obj c' ◁ v.hom) ≫
      e'.hom ▷ b'.obj ≫ (α_ z a'.obj b'.obj).hom =
    (e.hom ▷ b.obj ≫ (α_ z a.obj b.obj).hom) ≫
      z ◁ (f.hom ▷ b.obj ≫ a'.obj ◁ v.hom)
  simp only [Category.assoc]
  rw [whisker_exchange_assoc, ← comp_whiskerRight_assoc, hφ]
  simp

/-- The identification for `a ⊙ c'` obtained from one for `a`. -/
def moveAct (d : C.carrier) : E.incl.obj (c ⊗ d) ≅ z ⊗ (a ⊙ᵣ d).obj :=
  (Functor.Monoidal.μIso E.incl c d).symm ≪≫ whiskerRightIso e (E.incl.obj d) ≪≫
    α_ z a.obj (E.incl.obj d)

theorem moveI_act (d : C.carrier) :
    E.moveI x z i (E.moveAct z e d) ≫ (αᵣ x c d).hom = E.moveI x z i e ⊵ᵣ d := by
  apply ObjectProperty.hom_ext
  change ((λ_ (a.obj ⊗ E.incl.obj d)).inv ≫ i ▷ (a.obj ⊗ E.incl.obj d) ≫
      (α_ x.obj z (a.obj ⊗ E.incl.obj d)).hom ≫
        x.obj ◁ (((α_ z a.obj (E.incl.obj d)).inv ≫ e.inv ▷ E.incl.obj d) ≫ μ E.incl c d)) ≫
      x.obj ◁ δ E.incl c d ≫ (α_ x.obj (E.incl.obj c) (E.incl.obj d)).inv =
    ((λ_ a.obj).inv ≫ i ▷ a.obj ≫ (α_ x.obj z a.obj).hom ≫ x.obj ◁ e.inv) ▷ E.incl.obj d
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  monoidal

theorem moveIso_act (d : C.carrier) (b : (E.component h).carrier) :
    (αₗ c d b).hom ≫ (E.moveIso p z hz e (d ⊙ₗ b)).hom =
      (E.moveIso p z hz (E.moveAct z e d) b).hom ≫
        (E.divide p z hz).map (E.tensorBal p a d b).hom := by
  apply ObjectProperty.hom_ext
  change (δ E.incl c d ▷ b.obj ≫ (α_ (E.incl.obj c) (E.incl.obj d) b.obj).hom) ≫
      e.hom ▷ (E.incl.obj d ⊗ b.obj) ≫ (α_ z a.obj (E.incl.obj d ⊗ b.obj)).hom =
    ((δ E.incl c d ≫ e.hom ▷ E.incl.obj d ≫ (α_ z a.obj (E.incl.obj d)).hom) ▷ b.obj ≫
      (α_ z (a.obj ⊗ E.incl.obj d) b.obj).hom) ≫
        z ◁ (α_ a.obj (E.incl.obj d) b.obj).hom
  monoidal

variable {L : Type (w + 1)} [Category.{w} L] [Preadditive L] [Linear k L]
  (B : BalancedFunctor k C.carrier (E.component g).carrier (E.component h).carrier L)

/-- Moving a value of a balanced functor to the pair `(x, z ⊗ (a ⊗ b))`. -/
def push (b : (E.component h).carrier) :
    (B.functor.obj a).obj b ⟶
      (B.functor.obj x).obj ((E.divide p z hz).obj (((E.tensorFunctor p).obj a).obj b)) :=
  (B.functor.map (E.moveI x z i e)).app b ≫ (B.balancing x c b).hom ≫
    (B.functor.obj x).map (E.moveIso p z hz e b).hom

theorem push_naturality (f : a ⟶ a') {b b' : (E.component h).carrier} (v : b ⟶ b') :
    (B.functor.map f).app b ≫ (B.functor.obj a').map v ≫ E.push p x z hz i e' B b' =
      E.push p x z hz i e B b ≫ (B.functor.obj x).map ((E.divide p z hz).map
        (((E.tensorFunctor p).map f).app b ≫ ((E.tensorFunctor p).obj a').map v)) := by
  obtain ⟨φ, hφ⟩ := E.exists_inclMap z e e' f
  have hB := B.balancing_naturality (𝟙 x) φ v
  simp only [MonoidalRightAction.id_actionHom, CategoryTheory.Functor.map_id, NatTrans.id_app,
    Category.id_comp] at hB
  have h1 : (B.functor.map f).app b ≫ (B.functor.map (E.moveI x z i e')).app b =
      (B.functor.map (E.moveI x z i e)).app b ≫ (B.functor.map (x ⊴ᵣ φ)).app b := by
    rw [← NatTrans.comp_app, ← NatTrans.comp_app, ← Functor.map_comp, ← Functor.map_comp,
      E.moveI_naturality x z i e e' hφ]
  simp only [push, Category.assoc]
  rw [(B.functor.map (E.moveI x z i e')).naturality_assoc, reassoc_of% h1, reassoc_of% hB,
    ← Functor.map_comp, E.moveIso_naturality p z hz e e' hφ v, Functor.map_comp]

theorem push_balancing (d : C.carrier) (b : (E.component h).carrier) :
    (B.balancing a d b).hom ≫ E.push p x z hz i e B (d ⊙ₗ b) =
      E.push p x z hz i (E.moveAct z e d) B b ≫ (B.functor.obj x).map ((E.divide p z hz).map
        (E.tensorBal p a d b).hom) := by
  have hB := B.balancing_naturality (E.moveI x z i e) (𝟙 d) (𝟙 b)
  simp only [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom,
    MonoidalLeftAction.actionHomRight_id, CategoryTheory.Functor.map_id, Category.id_comp,
    Category.comp_id] at hB
  simp only [push, Category.assoc]
  rw [← Functor.map_comp, ← E.moveIso_act p z hz e d b, Functor.map_comp,
    ← reassoc_of% (B.pentagon x c d b), ← NatTrans.comp_app_assoc, ← Functor.map_comp,
    E.moveI_act x z i e d, reassoc_of% hB]

/-- A chosen preimage in `C` of `z ⊗ a`. -/
def preimageObj (a : (E.component g).carrier) : C.carrier :=
  (E.exists_inclIso z hz a).choose

/-- The chosen identification. -/
def preimageIso (a : (E.component g).carrier) : E.incl.obj (E.preimageObj z hz a) ≅ z ⊗ a.obj :=
  (E.exists_inclIso z hz a).choose_spec.some

theorem push_eq_preimage (b : (E.component h).carrier) :
    E.push p x z hz i e B b = E.push p x z hz i (E.preimageIso z hz a) B b := by
  simpa using (E.push_naturality p x z hz i e (E.preimageIso z hz a) B (𝟙 a) (𝟙 b)).symm

/-- The idempotent that cuts out the factorisation of a balanced functor. -/
def splitter : E.divide p z hz ⋙ B.functor.obj x ⟶ E.divide p z hz ⋙ B.functor.obj x where
  app y := E.push p x z hz i (E.preimageIso z hz x) B ((E.divide p z hz).obj y) ≫
    (B.functor.obj x).map ((E.divide p z hz).map ((E.retractR p x z hz r).app y))
  naturality y y' f := by
    have h1 := E.push_naturality p x z hz i (E.preimageIso z hz x) (E.preimageIso z hz x) B
      (𝟙 x) ((E.divide p z hz).map f)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h1
    have h2 := (E.retractR p x z hz r).naturality f
    simp only [Functor.comp_map, Functor.id_map] at h2
    rw [Functor.comp_map, reassoc_of% h1, Category.assoc, ← Functor.map_comp, ← Functor.map_comp,
      h2]
    simp

theorem moveSlot_splitter (b : (E.component h).carrier) :
    (B.balancing x c b).hom ≫ (B.functor.obj x).map (E.moveIso p z hz e b).hom ≫
        (E.splitter p x z hz i r B).app (((E.tensorFunctor p).obj a).obj b) =
      (B.functor.map (E.moveR x z r e)).app b ≫ E.push p x z hz i e B b := by
  have h1 := E.push_naturality p x z hz i (E.preimageIso z hz x) (E.preimageIso z hz x) B
    (𝟙 x) (E.moveIso p z hz e b).hom
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at h1
  have h2 := E.push_balancing p x z hz i (E.preimageIso z hz x) B c b
  have h3 := E.push_naturality p x z hz i (E.moveAct z (E.preimageIso z hz x) c) e B
    (E.moveR x z r e) (𝟙 b)
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id] at h3
  rw [h3, splitter, reassoc_of% h1, reassoc_of% h2, ← Functor.map_comp, ← Functor.map_comp,
    ← Functor.map_comp, ← Functor.map_comp, E.retractR_tensor p x z hz r e b]

theorem push_splitter (hir : i ≫ r = 𝟙 _) (b : (E.component h).carrier) :
    E.push p x z hz i e B b ≫
        (E.splitter p x z hz i r B).app (((E.tensorFunctor p).obj a).obj b) =
      E.push p x z hz i e B b := by
  conv_lhs => rw [push, Category.assoc, Category.assoc, E.moveSlot_splitter p x z hz i r e B b]
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, E.moveI_moveR x z i r e hir]
  simp

theorem splitter_idem (hir : i ≫ r = 𝟙 _) :
    E.splitter p x z hz i r B ≫ E.splitter p x z hz i r B = E.splitter p x z hz i r B := by
  ext y
  rw [NatTrans.comp_app]
  conv_lhs => arg 1; unfold splitter
  rw [Category.assoc]
  erw [(E.splitter p x z hz i r B).naturality ((E.retractR p x z hz r).app y)]
  rw [← Category.assoc]
  erw [E.push_splitter p x z hz i r (E.preimageIso z hz x) B hir]
  rfl

/-- Moving a value back from the pair `(x, z ⊗ (a ⊗ b))`. -/
def pull (b : (E.component h).carrier) :
    (B.functor.obj x).obj ((E.divide p z hz).obj (((E.tensorFunctor p).obj a).obj b)) ⟶
      (B.functor.obj a).obj b :=
  (B.functor.obj x).map (E.moveIso p z hz e b).inv ≫ (B.balancing x c b).inv ≫
    (B.functor.map (E.moveR x z r e)).app b

theorem pull_push (b : (E.component h).carrier) :
    E.pull p x z hz r e B b ≫ E.push p x z hz i e B b =
      (E.splitter p x z hz i r B).app (((E.tensorFunctor p).obj a).obj b) := by
  rw [pull, Category.assoc, Category.assoc, ← E.moveSlot_splitter p x z hz i r e B b,
    Iso.inv_hom_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
    Category.id_comp]

theorem push_pull (hir : i ≫ r = 𝟙 _) (b : (E.component h).carrier) :
    E.push p x z hz i e B b ≫ E.pull p x z hz r e B b = 𝟙 _ := by
  simp only [push, pull, Category.assoc, Iso.map_hom_inv_id_assoc, Iso.hom_inv_id_assoc]
  rw [← NatTrans.comp_app, ← Functor.map_comp, E.moveI_moveR x z i r e hir]
  simp

include hz in
/-- Postcomposition with the tensor product of components is essentially surjective. -/
theorem exists_factorisation [IsIdempotentComplete L] (hir : i ≫ r = 𝟙 _) :
    ∃ F : (rightExactLinear k (E.component m).carrier L).FullSubcategory,
      Nonempty (((E.tensorBalanced p).postcompFunctor L).obj F ≅ B) := by
  obtain ⟨F, σ, π, hσπ, hπσ⟩ := IsIdempotentComplete.idempotents_split
    (E.divide p z hz ⋙ B.functor.obj x) _ (E.splitter_idem p x z hz i r B hir)
  have hF : IsRightExactLinear k F := IsRightExactLinear.of_retract σ π hσπ
    ((E.divide_isRightExactLinear p z hz).comp (B.isRightExactBilinear.1 x))
  have hid : ∀ y, σ.app y ≫ π.app y = 𝟙 (F.obj y) := fun y => by
    rw [← NatTrans.comp_app, hσπ, NatTrans.id_app]
  have hsp : ∀ y, π.app y ≫ σ.app y = (E.splitter p x z hz i r B).app y := fun y => by
    rw [← NatTrans.comp_app, hπσ]
  let η : ∀ (a : (E.component g).carrier) (b : (E.component h).carrier),
      (B.functor.obj a).obj b ≅ F.obj (((E.tensorFunctor p).obj a).obj b) := fun a b =>
    { hom := E.push p x z hz i (E.preimageIso z hz a) B b ≫ π.app _
      inv := σ.app _ ≫ E.pull p x z hz r (E.preimageIso z hz a) B b
      hom_inv_id := by
        rw [Category.assoc, reassoc_of% hsp, ← Category.assoc,
          E.push_splitter p x z hz i r _ B hir, E.push_pull p x z hz i r _ B hir]
      inv_hom_id := by
        rw [Category.assoc, reassoc_of% (E.pull_push p x z hz i r (E.preimageIso z hz a) B b),
          ← hsp, Category.assoc, hid, Category.comp_id, hid] }
  have hη : ∀ {a a' : (E.component g).carrier} {b b' : (E.component h).carrier} (f : a ⟶ a')
      (v : b ⟶ b'), (B.functor.map f).app b ≫ (B.functor.obj a').map v ≫ (η a' b').hom =
        (η a b).hom ≫ F.map (((E.tensorFunctor p).map f).app b ≫
          ((E.tensorFunctor p).obj a').map v) := by
    intro a a' b b' f v
    simp only [η, Category.assoc]
    rw [reassoc_of% (E.push_naturality p x z hz i (E.preimageIso z hz a)
      (E.preimageIso z hz a') B f v), ← π.naturality]
    rfl
  let e₂ : B.functor ≅ E.tensorFunctor p ⋙ (Functor.whiskeringRight _ _ L).obj F :=
    NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => η a b) fun {b b'} v => by
        simpa using hη (𝟙 a) v)
      fun {a a'} f => by
        ext b
        simpa using hη f (𝟙 b)
  refine ⟨⟨F, hF⟩, ⟨(BalancedFunctor.isoMk e₂ fun a d b => ?_).symm⟩⟩
  change (B.balancing a d b).hom ≫ (η a (d ⊙ₗ b)).hom =
    (η (a ⊙ᵣ d) b).hom ≫ F.map (E.tensorBal p a d b).hom
  simp only [η, Category.assoc]
  rw [reassoc_of% (E.push_balancing p x z hz i (E.preimageIso z hz a) B d b),
    E.push_eq_preimage p x z hz i (E.moveAct z (E.preimageIso z hz a) d) B b, ← π.naturality]
  rfl

/-- Postcomposition with the tensor product of components is fully faithful. -/
theorem faithful_postcompFunctor (hz : E.grading.component g⁻¹ z) (hir : i ≫ r = 𝟙 _) :
    ((E.tensorBalanced p).postcompFunctor L).Faithful where
  map_injective {F F'} θ θ' hθ := by
    apply ObjectProperty.hom_ext
    ext y
    have h1 := congrArg (fun t => (t.natTrans.app x).app ((E.divide p z hz).obj y)) hθ
    have h2 : ∀ u : F ⟶ F', u.hom.app y = F.obj.map ((E.retractI p x z hz i).app y) ≫
        u.hom.app _ ≫ F'.obj.map ((E.retractR p x z hz r).app y) := fun u => by
      rw [← u.hom.naturality, ← Functor.map_comp_assoc, E.retractI_retractR p x z hz i r hir]
      exact ((congrArg (· ≫ _) (F.obj.map_id y)).trans (Category.id_comp _)).symm
    rw [h2, h2]
    exact congrArg (fun t => _ ≫ t ≫ _) h1

theorem full_postcompFunctor (hz : E.grading.component g⁻¹ z) (hir : i ≫ r = 𝟙 _) :
    ((E.tensorBalanced p).postcompFunctor L).Full where
  map_surjective {F F'} τ := by
    let τc : ∀ (a : (E.component g).carrier) (b : (E.component h).carrier),
        F.obj.obj (((E.tensorFunctor p).obj a).obj b) ⟶
          F'.obj.obj (((E.tensorFunctor p).obj a).obj b) := fun a b => (τ.natTrans.app a).app b
    have hb : ∀ (a : (E.component g).carrier) {b b' : (E.component h).carrier} (v : b ⟶ b'),
        F.obj.map (((E.tensorFunctor p).obj a).map v) ≫ τc a b' =
          τc a b ≫ F'.obj.map (((E.tensorFunctor p).obj a).map v) := fun a {_ _} v =>
      (τ.natTrans.app a).naturality v
    have ha : ∀ {a a' : (E.component g).carrier} (f : a ⟶ a') (b : (E.component h).carrier),
        F.obj.map (((E.tensorFunctor p).map f).app b) ≫ τc a' b =
          τc a b ≫ F'.obj.map (((E.tensorFunctor p).map f).app b) := fun {_ _} f b =>
      congrArg (fun t => t.app b) (τ.natTrans.naturality f)
    have hc : ∀ (a : (E.component g).carrier) (d : C.carrier) (b : (E.component h).carrier),
        F.obj.map (E.tensorBal p a d b).hom ≫ τc a (d ⊙ₗ b) =
          τc (a ⊙ᵣ d) b ≫ F'.obj.map (E.tensorBal p a d b).hom := τ.comm
    let θ : F.obj ⟶ F'.obj :=
      { app := fun y => F.obj.map ((E.retractI p x z hz i).app y) ≫
          τc x ((E.divide p z hz).obj y) ≫ F'.obj.map ((E.retractR p x z hz r).app y)
        naturality := fun y y' f => by
          have n1 := (E.retractI p x z hz i).naturality f
          have n2 := (E.retractR p x z hz r).naturality f
          simp only [Functor.comp_map, Functor.id_map] at n1 n2
          rw [← Functor.map_comp_assoc, n1, Functor.map_comp_assoc, reassoc_of% (hb x),
            Category.assoc, Category.assoc, ← Functor.map_comp, n2, Functor.map_comp] }
    refine ⟨ObjectProperty.homMk θ, BalancedFunctor.Hom.ext ?_⟩
    ext a b
    change F.obj.map ((E.retractI p x z hz i).app (((E.tensorFunctor p).obj a).obj b)) ≫
      τc x _ ≫ F'.obj.map ((E.retractR p x z hz r).app _) = τc a b
    let e := E.preimageIso z hz a
    have h2 := E.retractI_retractR p x z hz i r hir (((E.tensorFunctor p).obj a).obj b)
    rw [E.retractI_tensor p x z hz i e b] at h2
    rw [E.retractI_tensor p x z hz i e b, Functor.map_comp_assoc, Functor.map_comp_assoc,
      reassoc_of% (hb x), reassoc_of% (hc x), reassoc_of% ha, ← Functor.map_comp,
      ← Functor.map_comp, ← Functor.map_comp]
    simp only [Category.assoc] at h2
    rw [h2]
    simp

end Universal

variable {g h m : G} (p : g * h = m)

/-- The tensor product exhibits the component of degree `g * h` as the relative tensor product
of the components of degree `g` and `h`. -/
theorem isRelativeDeligneProduct_tensorBalanced :
    IsRelativeDeligneProduct k (E.tensorBalanced p) where
  abelian := (E.component m).isFiniteAbelian.abelian
  isEquivalence L _ _ _ := by
    obtain ⟨x, z, i, r, hz, hir⟩ := E.exists_unit_retract g
    exact
      { faithful := E.faithful_postcompFunctor p x z i r hz hir
        full := E.full_postcompFunctor p x z i r hz hir
        essSurj := ⟨fun B => E.exists_factorisation p x z hz i r B hir⟩ }

/-- The component of degree `g * h` as the composite of the components of degree `g` and `h`. -/
def tensorComposite : FinBimodCat.Composite (E.component g) (E.component h) (E.component m) where
  functor := E.tensorBalanced p
  isRelativeDeligneProduct := E.isRelativeDeligneProduct_tensorBalanced p
  leftLinear := (E.tensorLineators p).leftLinear
  rightLinear := (E.tensorLineators p).rightLinear
  isBimoduleBalanced := (E.tensorLineators p).isBimoduleBalanced

end GradedExtension

end TensorCat

end
