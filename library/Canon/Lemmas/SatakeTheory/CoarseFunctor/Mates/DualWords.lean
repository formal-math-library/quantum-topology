import Canon.Lemmas.SatakeTheory.Tori.Mates.TwistedWords
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Words of dual objects

Let the objects of a monoidal category give words, such that the word of a tensor product is the
product of the words, naturally and associatively.  If the word of the unit acts by an equivalence,
then the words of dual objects act by adjoint functors, compatibly with the functors that commute
with the action of words.  So the word of an object with a dual keeps couniversal arrows.

See more: Lurie, *Higher algebra*, Sections 4.2.1 and 4.6.1.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.MonoidalWords`: words of the objects of a monoidal category.
* `SatakeTheory.CoarseFunctor.MonoidalWords.bijective_transpose`: words of dual objects.
* `SatakeTheory.CoarseFunctor.MonoidalWords.dualAdjunction`: they act by adjoint functors.
* `SatakeTheory.CoarseFunctor.MonoidalWords.bijective_actHom`: they keep couniversal arrows.
-/

universe v₀ v₁ v₂ v₃ v₄ u₀ u₁ u₂ u₃ u₄

open CategoryTheory Functor Category MonoidalCategory SegalAction

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {𝒟 : Type u₁} [Category.{v₁} 𝒟] {𝒜 : Type u₂} [Category.{v₂} 𝒜]
  {𝒳 : Type u₃} [Category.{v₃} 𝒳] {𝒩 : Type u₄} [Category.{v₄} 𝒩]
  {q : 𝒜 ⥤ 𝒟} {r : 𝒳 ⥤ 𝒜} {r' : 𝒩 ⥤ 𝒜} {o : 𝒟} {T : ∀ ⦃d : 𝒟⦄, (d ⟶ o) → Prop}

/-- Isomorphic words have isomorphic actions. -/
def actIso (hr : IsTensored q r o T) {A B : Word q o T} (i : A ≅ B) : act hr A ≅ act hr B where
  hom := actMap hr i.hom
  inv := actMap hr i.inv
  hom_inv_id := by rw [actMap_comp, i.hom_inv_id, actMap_id]
  inv_hom_id := by rw [actMap_comp, i.inv_hom_id, actMap_id]

/-- A word keeps a couniversal arrow if an isomorphic one does so. -/
theorem bijective_actHom_of_iso (F : LinearHom q r r') (hr : IsTensored q r o T)
    (hr' : IsTensored q r' o T) {A B : Word q o T} (i : A ≅ B) {Z U : (r ⋙ q).Fiber o}
    {n : (r' ⋙ q).Fiber o} {c : F.fibreFunctor.obj U ⟶ n}
    (h : Function.Bijective fun d : Z ⟶ hr.valueFiber A U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' A c) :
    Function.Bijective fun d : Z ⟶ hr.valueFiber B U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' B c := by
  refine (Function.Bijective.of_comp_iff _ ((actIso hr i).app U).homToEquiv.bijective).1
    ((congrArg Function.Bijective (funext fun d => ?_)).mp
      (((actIso hr' i).app n).homToEquiv.bijective.comp h))
  exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (map_word_comp_actHom F hr hr' i.hom c).symm).trans
    ((assoc _ _ _).symm.trans (congrArg (· ≫ _) (F.fibreFunctor.map_comp _ _).symm)))

variable (C : Type u₀) [Category.{v₀} C] [MonoidalCategory C]

variable (q o T) in
/-- Words of the objects of a monoidal category: the word of a tensor product is that of its second
factor after that of its first one, naturally and associatively. -/
structure MonoidalWords where
  /-- The word of an object. -/
  word : C ⥤ Word q o T
  /-- The word of a tensor product. -/
  product (V W : C) : WordProduct (word.obj (V ⊗ W)) (word.obj W) (word.obj V)
  exists_pairMap {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') :
    ∃ h : (product V W).pair ⟶ (product V' W').pair,
      (product V W).toProduct ≫ word.map (f ⊗ₘ g) = h ≫ (product V' W').toProduct ∧
      (product V W).cut.left ≫ (word.map g).hom = h.hom ≫ (product V' W').cut.left ∧
      (product V W).cut.right ≫ (word.map f).hom = h.hom ≫ (product V' W').cut.right
  exists_triple (U V W : C) : ∃ (Z : Word q o T) (c : Cut Z (product V W).pair (word.obj U))
    (c' : Cut Z (word.obj W) (product U V).pair) (l : Z ⟶ (product U (V ⊗ W)).pair)
    (r : Z ⟶ (product (U ⊗ V) W).pair),
    (c.left ≫ (product V W).cut.left = c'.left ∧
      c.left ≫ (product V W).cut.right = c'.right ≫ (product U V).cut.left ∧
      c.right = c'.right ≫ (product U V).cut.right) ∧
    (c.left ≫ (product V W).toProduct.hom = l.hom ≫ (product U (V ⊗ W)).cut.left ∧
      c.right = l.hom ≫ (product U (V ⊗ W)).cut.right) ∧
    (c'.left = r.hom ≫ (product (U ⊗ V) W).cut.left ∧
      c'.right ≫ (product U V).toProduct.hom = r.hom ≫ (product (U ⊗ V) W).cut.right) ∧
    r ≫ (product (U ⊗ V) W).toProduct ≫ word.map (α_ U V W).hom =
      l ≫ (product U (V ⊗ W)).toProduct ∧
    q.IsStronglyCocartesian (q.map r.hom) r.hom

namespace MonoidalWords

variable {C} (M : MonoidalWords q o T C) (hr : IsTensored q r o T)

/-- The word of a tensor product acts as both words in turn. -/
def mulIso (V W : C) (m : (r ⋙ q).Fiber o) : hr.valueFiber (M.word.obj (V ⊗ W)) m ≅
    hr.valueFiber (M.word.obj W) (hr.valueFiber (M.word.obj V) m) :=
  (M.product V W).iso hr m

/-- The comparison is natural. -/
@[reassoc]
theorem mulIso_naturality {V V' W W' : C} (f : V ⟶ V') (g : W ⟶ W') {m n : (r ⋙ q).Fiber o}
    (x : m ⟶ n) : valueMap hr (M.word.map (f ⊗ₘ g)) x ≫ (M.mulIso hr V' W' n).hom =
      (M.mulIso hr V W m).hom ≫ valueMap hr (M.word.map g) (valueMap hr (M.word.map f) x) := by
  obtain ⟨h, h₁, h₂, h₃⟩ := M.exists_pairMap f g
  have := isIso_valueMap hr (M.product V W).toProduct (M.product V W).cocartesian m
  have key : valueMap hr (M.product V W).toProduct (𝟙 m) ≫ valueMap hr (M.word.map (f ⊗ₘ g)) x =
      valueMap hr h x ≫ valueMap hr (M.product V' W').toProduct (𝟙 n) := by
    rw [valueMap_comp, valueMap_comp, h₁, id_comp, comp_id]
  rw [← cancel_epi (valueMap hr (M.product V W).toProduct (𝟙 m)), reassoc_of% key]
  exact (congrArg (_ ≫ ·) ((M.product V' W').valueMap_comp_iso hr n)).trans
    ((valueMap_comp_split hr _ _ h _ _ h₂ h₃ x).trans
      ((M.product V W).valueMap_comp_iso_assoc hr m _).symm)

/-- The comparison is associative. -/
@[reassoc]
theorem mulIso_assoc (U V W : C) (m : (r ⋙ q).Fiber o) :
    valueMap hr (M.word.map (α_ U V W).hom) (𝟙 m) ≫ (M.mulIso hr U (V ⊗ W) m).hom ≫
        (M.mulIso hr V W (hr.valueFiber (M.word.obj U) m)).hom =
      (M.mulIso hr (U ⊗ V) W m).hom ≫ valueMap hr (𝟙 (M.word.obj W)) (M.mulIso hr U V m).hom := by
  obtain ⟨Z, c, c', l, k, ⟨e₁, e₂, e₃⟩, ⟨l₁, l₂⟩, ⟨r₁, r₂⟩, h, hk⟩ := M.exists_triple U V W
  have := isIso_valueMap hr k hk m
  have := isIso_valueMap hr (M.product (U ⊗ V) W).toProduct (M.product (U ⊗ V) W).cocartesian m
  have h₁ := valueMap_comp_split hr c (M.product U (V ⊗ W)).cut l (M.product V W).toProduct
    (𝟙 (M.word.obj U)) l₁ ((comp_id _).trans l₂) (𝟙 m)
  have h₂ := valueMap_comp_split hr c' (M.product (U ⊗ V) W).cut k (𝟙 (M.word.obj W))
    (M.product U V).toProduct ((comp_id _).trans r₁) r₂ (𝟙 m)
  have h₃ := split_assoc hr c (M.product V W).cut c' (M.product U V).cut e₁ e₂ e₃ m
  have h₄ : valueMap hr k (𝟙 m) ≫ valueMap hr (M.product (U ⊗ V) W).toProduct (𝟙 m) ≫
      valueMap hr (M.word.map (α_ U V W).hom) (𝟙 m) =
        valueMap hr l (𝟙 m) ≫ valueMap hr (M.product U (V ⊗ W)).toProduct (𝟙 m) := by
    simp only [valueMap_comp, comp_id, h]
  have e (V W : C) (m : (r ⋙ q).Fiber o) :
      valueMap hr (M.product V W).toProduct (𝟙 m) ≫ (M.mulIso hr V W m).hom =
        split hr (M.product V W).cut m := (M.product V W).valueMap_comp_iso hr m
  rw [← cancel_epi (valueMap hr k (𝟙 m) ≫ valueMap hr (M.product (U ⊗ V) W).toProduct (𝟙 m)),
    assoc, assoc, reassoc_of% h₄, reassoc_of% e, reassoc_of% h₁, valueMap_id, e, h₃, reassoc_of% e,
    reassoc_of% h₂, ← valueMap_map_comp, e]

/-- The comparison is associative, the other way round. -/
@[reassoc]
theorem mulIso_assoc_inv (U V W : C) (m : (r ⋙ q).Fiber o) :
    valueMap hr (M.word.map (α_ U V W).inv) (𝟙 m) ≫ (M.mulIso hr (U ⊗ V) W m).hom ≫
        valueMap hr (𝟙 _) (M.mulIso hr U V m).hom =
      (M.mulIso hr U (V ⊗ W) m).hom ≫ (M.mulIso hr V W _).hom := by
  rw [← mulIso_assoc, ← assoc, valueMap_comp, ← M.word.map_comp, Iso.inv_hom_id, M.word.map_id,
    comp_id, valueMap_id, id_comp]

/-- The comparison is natural in the first object. -/
@[reassoc]
theorem whiskerRight_mulIso {V V' : C} (f : V ⟶ V') (W : C) (m : (r ⋙ q).Fiber o) :
    valueMap hr (M.word.map (f ▷ W)) (𝟙 m) ≫ (M.mulIso hr V' W m).hom =
      (M.mulIso hr V W m).hom ≫ valueMap hr (𝟙 _) (valueMap hr (M.word.map f) (𝟙 m)) := by
  have h := M.mulIso_naturality hr f (𝟙 W) (𝟙 m)
  rwa [tensorHom_id, M.word.map_id] at h

/-- The comparison is natural in the second object. -/
@[reassoc]
theorem whiskerLeft_mulIso (V : C) {W W' : C} (g : W ⟶ W') (m : (r ⋙ q).Fiber o) :
    valueMap hr (M.word.map (V ◁ g)) (𝟙 m) ≫ (M.mulIso hr V W' m).hom =
      (M.mulIso hr V W m).hom ≫ valueMap hr (M.word.map g) (𝟙 _) := by
  have h := M.mulIso_naturality hr (𝟙 V) g (𝟙 m)
  rwa [id_tensorHom, M.word.map_id, valueMap_id] at h

/-- The comparison is natural in the object acted on. -/
@[reassoc]
theorem valueMap_mulIso (V W : C) {m n : (r ⋙ q).Fiber o} (x : m ⟶ n) :
    valueMap hr (𝟙 _) x ≫ (M.mulIso hr V W n).hom =
      (M.mulIso hr V W m).hom ≫ valueMap hr (𝟙 _) (valueMap hr (𝟙 _) x) := by
  have h := M.mulIso_naturality hr (𝟙 V) (𝟙 W) x
  rwa [id_tensorHom_id, M.word.map_id, M.word.map_id, M.word.map_id] at h

section Dual

variable (V W : C) [ExactPairing W V] (m : (r ⋙ q).Fiber o)

/-- The first triangle identity, for actions. -/
theorem mulIso_coevaluation_evaluation : (M.mulIso hr V (𝟙_ C) m).hom ≫
      valueMap hr (M.word.map (η_ W V)) (𝟙 _) ≫ (M.mulIso hr W V _).hom ≫
        valueMap hr (𝟙 _) ((M.mulIso hr V W m).inv ≫ valueMap hr (M.word.map (ε_ W V)) (𝟙 m)) =
    valueMap hr (M.word.map ((ρ_ V).hom ≫ (λ_ V).inv)) (𝟙 m) ≫ (M.mulIso hr (𝟙_ C) V m).hom := by
  rw [← ExactPairing.coevaluation_evaluation W V, ← whiskerLeft_mulIso_assoc,
    ← mulIso_assoc_inv_assoc, ← valueMap_map_comp, Iso.hom_inv_id_assoc, ← whiskerRight_mulIso]
  simp only [← assoc, valueMap_comp, comp_id, M.word.map_comp]

/-- The second triangle identity, for actions. -/
theorem mulIso_evaluation_coevaluation : (M.mulIso hr (𝟙_ C) W m).hom ≫
      valueMap hr (𝟙 _) (valueMap hr (M.word.map (η_ W V)) (𝟙 m) ≫ (M.mulIso hr W V m).hom) ≫
        (M.mulIso hr V W _).inv ≫ valueMap hr (M.word.map (ε_ W V)) (𝟙 _) =
    valueMap hr (M.word.map ((λ_ W).hom ≫ (ρ_ W).inv)) (𝟙 m) ≫ (M.mulIso hr W (𝟙_ C) m).hom := by
  rw [← ExactPairing.evaluation_coevaluation W V, valueMap_map_comp, assoc,
    ← whiskerRight_mulIso_assoc, ← mulIso_assoc_assoc, Iso.hom_inv_id_assoc, ← whiskerLeft_mulIso]
  simp only [← assoc, valueMap_comp, comp_id, M.word.map_comp]

variable {W} {Z U : (r ⋙ q).Fiber o}

/-- An arrow to the value of an object gives an arrow out of the value of a dual. -/
def transpose (d : Z ⟶ hr.valueFiber (M.word.obj V) U) :
    hr.valueFiber (M.word.obj W) Z ⟶ hr.valueFiber (M.word.obj (𝟙_ C)) U :=
  valueMap hr (𝟙 _) d ≫ (M.mulIso hr V W U).inv ≫ valueMap hr (M.word.map (ε_ W V)) (𝟙 U)

/-- **Words of dual objects act by adjoint functors**, up to the word of the unit. -/
theorem bijective_transpose [h₀ : (act hr (M.word.obj (𝟙_ C))).Full]
    [h₀' : (act hr (M.word.obj (𝟙_ C))).Faithful] :
    Function.Bijective (M.transpose hr V : (Z ⟶ hr.valueFiber (M.word.obj V) U) →
      (hr.valueFiber (M.word.obj W) Z ⟶ _)) := by
  let β {Z U : (r ⋙ q).Fiber o} (g : hr.valueFiber (M.word.obj W) Z ⟶ U) :
      hr.valueFiber (M.word.obj (𝟙_ C)) Z ⟶ hr.valueFiber (M.word.obj V) U :=
    valueMap hr (M.word.map (η_ W V)) (𝟙 Z) ≫ (M.mulIso hr W V Z).hom ≫ valueMap hr (𝟙 _) g
  have e {A B : C} (f : A ⟶ B) {m n : (r ⋙ q).Fiber o} (x : m ⟶ n) :
      valueMap hr (M.word.map f) (𝟙 m) ≫ valueMap hr (𝟙 _) x =
        valueMap hr (𝟙 _) x ≫ valueMap hr (M.word.map f) (𝟙 n) := by
    simp only [valueMap_comp, comp_id, id_comp]
  let i {A B : C} (f : A ≅ B) (m : (r ⋙ q).Fiber o) :
      hr.valueFiber (M.word.obj A) m ≅ hr.valueFiber (M.word.obj B) m :=
    (actIso hr (M.word.mapIso f)).app m
  let τ := (M.mulIso hr V (𝟙_ C) U).symm ≪≫ i (ρ_ V ≪≫ (λ_ V).symm) U ≪≫ M.mulIso hr (𝟙_ C) V U
  have h₁ (d : Z ⟶ hr.valueFiber (M.word.obj V) U) :
      β (M.transpose hr V d) = valueMap hr (𝟙 _) d ≫ τ.hom := by
    change valueMap hr _ _ ≫ _ ≫ valueMap hr _ (valueMap hr _ d ≫ _) = _ ≫ (_ ≫ valueMap hr
      (M.word.map ((ρ_ V).hom ≫ (λ_ V).inv)) (𝟙 U) ≫ _)
    rw [← M.mulIso_coevaluation_evaluation hr V W U, Iso.symm_hom, Iso.inv_hom_id_assoc,
      valueMap_map_comp, ← valueMap_mulIso_assoc, reassoc_of% e]
  have h₂ (g : hr.valueFiber (M.word.obj W) Z ⟶ hr.valueFiber (M.word.obj (𝟙_ C)) U) :
      (M.mulIso hr (𝟙_ C) W Z).hom ≫ M.transpose hr V (β g) =
        (i (λ_ W ≪≫ (ρ_ W).symm) Z).hom ≫ (M.mulIso hr W (𝟙_ C) Z).hom ≫
          valueMap hr (𝟙 _) g := by
    change _ ≫ valueMap hr _ (valueMap hr _ _ ≫ _ ≫ valueMap hr _ g) ≫ _ = valueMap hr
      (M.word.map ((λ_ W).hom ≫ (ρ_ W).inv)) (𝟙 Z) ≫ _
    have h : valueMap hr (𝟙 _) (valueMap hr (𝟙 _) g) ≫ (M.mulIso hr V W _).inv =
        (M.mulIso hr V W _).inv ≫ valueMap hr (𝟙 _) g := by
      rw [Iso.comp_inv_eq, assoc, valueMap_mulIso, Iso.inv_hom_id_assoc]
    rw [← reassoc_of% M.mulIso_evaluation_coevaluation hr V W Z, e]
    simp only [valueMap_map_comp, assoc, reassoc_of% h]
  have hβ : Function.Injective (β : (hr.valueFiber (M.word.obj W) Z ⟶ hr.valueFiber _ U) → _) :=
    fun g g' h => by
      have key := (h₂ g).symm.trans ((congrArg (fun x => _ ≫ M.transpose hr V x) h).trans (h₂ g'))
      rw [cancel_epi, cancel_epi] at key
      exact (act hr (M.word.obj (𝟙_ C))).map_injective key
  refine ⟨fun d d' h => (act hr (M.word.obj (𝟙_ C))).map_injective ?_, fun g => ?_⟩
  · exact (cancel_mono τ.hom).1 ((h₁ d).symm.trans ((congrArg β h).trans (h₁ d')))
  · obtain ⟨d, hd⟩ := (act hr (M.word.obj (𝟙_ C))).map_surjective (β g ≫ τ.inv)
    exact ⟨d, hβ ((h₁ d).trans ((Iso.comp_inv_eq _).1 hd.symm).symm)⟩

/-- The transposes are natural in the source. -/
theorem transpose_comp {Z' : (r ⋙ q).Fiber o} (x : Z' ⟶ Z)
    (d : Z ⟶ hr.valueFiber (M.word.obj V) U) :
    M.transpose hr V (W := W) (x ≫ d) = valueMap hr (𝟙 _) x ≫ M.transpose hr V d := by
  simp only [transpose, valueMap_map_comp, assoc]

/-- The transposes are natural in the target. -/
theorem transpose_comp_valueMap {U' : (r ⋙ q).Fiber o} (d : Z ⟶ hr.valueFiber (M.word.obj V) U)
    (x : U ⟶ U') : M.transpose hr V (W := W) (d ≫ valueMap hr (𝟙 _) x) =
      M.transpose hr V d ≫ valueMap hr (𝟙 _) x := by
  have h := M.valueMap_mulIso hr V W x
  rw [← Iso.eq_comp_inv, assoc, ← Iso.inv_comp_eq] at h
  simp only [transpose, valueMap_map_comp, assoc, ← reassoc_of% h]
  rw [valueMap_comp, valueMap_comp]
  simp only [comp_id, id_comp]

variable (W) in
/-- **The word of a dual object acts by a left adjoint**: its right adjoint is the word of the
object, up to the word of the unit. -/
def dualAdjunction [(act hr (M.word.obj (𝟙_ C))).IsEquivalence] :
    act hr (M.word.obj W) ⊣ (act hr (M.word.obj (𝟙_ C))).inv ⋙ act hr (M.word.obj V) :=
  let E := (act hr (M.word.obj (𝟙_ C))).asEquivalence
  let h (Z Y) : (Z ⟶ hr.valueFiber (M.word.obj V) (E.inverse.obj Y)) ≃
      (hr.valueFiber (M.word.obj W) Z ⟶ Y) :=
    (Equiv.ofBijective _ (M.bijective_transpose hr V (W := W) (Z := Z))).trans
      (E.counitIso.app Y).homToEquiv
  Adjunction.mkOfHomEquiv {
    homEquiv Z Y := (h Z Y).symm
    homEquiv_naturality_left_symm f d :=
      (congrArg (· ≫ _) (M.transpose_comp hr V f d)).trans (assoc _ _ _)
    homEquiv_naturality_right f g := by
      obtain ⟨d, rfl⟩ := (h _ _).surjective f
      refine ((h _ _).symm_apply_eq.2 ?_).trans
        (congrArg (· ≫ valueMap hr (𝟙 _) (E.inverse.map g)) ((h _ _).symm_apply_apply d).symm)
      refine Eq.trans ?_ (congrArg (· ≫ _)
        (M.transpose_comp_valueMap hr V d (E.inverse.map g))).symm
      exact (assoc _ _ _).trans ((congrArg (_ ≫ ·) (E.counitIso.hom.naturality g).symm).trans
        (assoc _ _ _).symm) }

variable (F : LinearHom q r r') (hr' : IsTensored q r' o T) {n : (r' ⋙ q).Fiber o}

/-- The transposes are compatible with functors that commute with the action of words. -/
theorem comp_transpose_actHom (c : F.fibreFunctor.obj U ⟶ n)
    (d : Z ⟶ hr.valueFiber (M.word.obj V) U) : F.comp hr hr' (M.word.obj W) Z ≫
      M.transpose hr' V (F.fibreFunctor.map d ≫ actHom F hr hr' (M.word.obj V) c) =
        F.fibreFunctor.map (M.transpose hr V d) ≫ actHom F hr hr' (M.word.obj (𝟙_ C)) c := by
  have h₁ : actHom F hr hr' (M.word.obj W) (actHom F hr hr' (M.word.obj V) c) ≫
      (M.mulIso hr' V W n).inv =
        F.fibreFunctor.map (M.mulIso hr V W U).inv ≫ actHom F hr hr' (M.word.obj (V ⊗ W)) c := by
    have h := (M.product V W).map_iso_comp F hr hr' c
    rw [Iso.comp_inv_eq, assoc, ← F.fibreFunctor.mapIso_inv, Iso.eq_inv_comp]
    exact h
  have h₂ := (map_valueMap_comp_actHom F hr hr' (M.word.obj W) d
    (actHom F hr hr' (M.word.obj V) c)).symm
  rw [transpose, transpose, F.fibreFunctor.map_comp, F.fibreFunctor.map_comp, assoc, assoc,
    map_word_comp_actHom, ← reassoc_of% h₁, ← reassoc_of% h₂]
  exact (assoc _ _ _).symm

/-- **The word of an object with a dual keeps couniversal arrows**, if the word of the unit acts by
equivalences. -/
theorem bijective_actHom (W : C) [ExactPairing W V] [(act hr (M.word.obj (𝟙_ C))).IsEquivalence]
    [(act hr' (M.word.obj (𝟙_ C))).Full] [(act hr' (M.word.obj (𝟙_ C))).Faithful]
    {c : F.fibreFunctor.obj U ⟶ n}
    (hc : ∀ Z, Function.Bijective fun d : Z ⟶ U => F.fibreFunctor.map d ≫ c)
    (Z : (r ⋙ q).Fiber o) : Function.Bijective fun d : Z ⟶ hr.valueFiber (M.word.obj V) U =>
      F.fibreFunctor.map d ≫ actHom F hr hr' (M.word.obj V) c := by
  have := F.isIso_comp hr hr' (M.word.obj W) Z
  let i := (asIso (F.comp hr hr' (M.word.obj W) Z)).symm
  refine (Function.Bijective.of_comp_iff' ((i.homFromEquiv.bijective).comp
    (M.bijective_transpose hr' V (W := W))) _).1 ((congrArg Function.Bijective
      (funext fun d => (M.comp_transpose_actHom hr V F hr' c d).symm)).mp
        ((bijective_actHom_of_isEquivalence F hr hr' (M.word.obj (𝟙_ C)) hc _).comp
          (M.bijective_transpose hr V (W := W))))

end Dual

end MonoidalWords

end SatakeTheory.CoarseFunctor
