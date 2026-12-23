/-
The Segal form of a Gray category.
-/
import Canon.CategoryTheory.Tricategory.Gray
import Canon.Lemmas.StatementNotions.SegalTricategory.Pairing

/-!
# The Segal form of a Gray category

Composition in a Gray category is strictly associative and unital. So the strings of composable
1-morphisms, with their composites as faces, are a tricategory in Segal form.

* `StatementNotions.GrayNerve.diagram G`: the Segal form of a Gray category `G`.
* `StatementNotions.GrayNerve.isSegal_diagram`: it satisfies the Segal condition.
* `StatementNotions.GrayNerve.diagram_edge₀₂`: the long edge of a triangle is the composite.
-/

universe w v u u₀ w₁ v₁ u₁ w₂ v₂ u₂ w₃ v₃ u₃

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions.GrayNerve

open SegalTricategory

/-- The product of a family of bicategories. -/
@[instance_reducible]
def piBicategory {ι : Type} (B : ι → Type u) [∀ i, Bicategory.{w, v} (B i)] :
    Bicategory.{w, v} (∀ i, B i) where
  Hom x y := ∀ i, x i ⟶ y i
  id x i := 𝟙 (x i)
  comp f g i := f i ≫ g i
  homCategory x y := CategoryTheory.pi fun i => x i ⟶ y i
  whiskerLeft f _ _ η i := f i ◁ η i
  whiskerRight η h i := η i ▷ h i
  associator f g h := Pi.isoMk fun i => α_ (f i) (g i) (h i)
  leftUnitor f := Pi.isoMk fun i => λ_ (f i)
  rightUnitor f := Pi.isoMk fun i => ρ_ (f i)
  whiskerLeft_id _ _ := funext fun _ => whiskerLeft_id _ _
  whiskerLeft_comp _ _ _ _ _ _ := funext fun _ => whiskerLeft_comp _ _ _
  id_whiskerLeft _ := funext fun _ => id_whiskerLeft _
  comp_whiskerLeft _ _ _ _ _ := funext fun _ => comp_whiskerLeft _ _ _
  id_whiskerRight _ _ := funext fun _ => id_whiskerRight _ _
  comp_whiskerRight _ _ _ := funext fun _ => comp_whiskerRight _ _ _
  whiskerRight_id _ := funext fun _ => whiskerRight_id _
  whiskerRight_comp _ _ _ := funext fun _ => whiskerRight_comp _ _ _
  whisker_assoc _ _ _ _ _ := funext fun _ => whisker_assoc _ _ _
  whisker_exchange _ _ := funext fun _ => whisker_exchange _ _
  pentagon _ _ _ _ := funext fun _ => pentagon _ _ _ _
  triangle _ _ := funext fun _ => triangle _ _

attribute [local instance] piBicategory

section Families

variable {ι : Type} {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : ι → Type u}
  [∀ i, Bicategory.{w, v} (B i)]

variable (B) in
/-- The projection of a product of bicategories to a factor. -/
def proj (i : ι) : (∀ i, B i) ⥤ᵖ B i where
  obj x := x i
  map f := f i
  map₂ η := η i
  mapId x := Iso.refl (𝟙 (x i))
  mapComp f g := Iso.refl (f i ≫ g i)
  map₂_whisker_left _ _ _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_whisker_right _ _ := ((Category.id_comp _).trans (Category.comp_id _)).symm
  map₂_associator f g h := by
    have e : (α_ (f i) (g i) (h i)).hom = 𝟙 _ ≫ 𝟙 (f i ≫ g i) ▷ h i ≫ (α_ (f i) (g i) (h i)).hom ≫
      f i ◁ 𝟙 (g i ≫ h i) ≫ 𝟙 _ := by simp
    exact e
  map₂_left_unitor {x _} f := by
    have e : (λ_ (f i)).hom = 𝟙 _ ≫ 𝟙 (𝟙 (x i)) ▷ f i ≫ (λ_ (f i)).hom := by simp
    exact e
  map₂_right_unitor {_ y} f := by
    have e : (ρ_ (f i)).hom = 𝟙 _ ≫ f i ◁ 𝟙 (𝟙 (y i)) ≫ (ρ_ (f i)).hom := by simp
    exact e

/-- The pseudofunctor to a product with given components. -/
def lift (F : ∀ i, A ⥤ᵖ B i) : A ⥤ᵖ ∀ i, B i where
  obj x i := (F i).obj x
  map f i := (F i).map f
  map₂ η i := (F i).map₂ η
  map₂_id f := funext fun i => (F i).map₂_id f
  map₂_comp η θ := funext fun i => (F i).map₂_comp η θ
  mapId x := Pi.isoMk fun i => (F i).mapId x
  mapComp f g := Pi.isoMk fun i => (F i).mapComp f g
  map₂_whisker_left f _ _ η := funext fun i => (F i).map₂_whisker_left f η
  map₂_whisker_right η h := funext fun i => (F i).map₂_whisker_right η h
  map₂_associator f g h := funext fun i => (F i).map₂_associator f g h
  map₂_left_unitor f := funext fun i => (F i).map₂_left_unitor f
  map₂_right_unitor f := funext fun i => (F i).map₂_right_unitor f

theorem lift_comp_proj (F : ∀ i, A ⥤ᵖ B i) (i : ι) : (lift F).comp (proj B i) = F i :=
  Pseudofunctor.ext_of_heq rfl (fun _ => heq_of_eq (Iso.ext (Category.comp_id _)))
    fun _ _ => heq_of_eq (Iso.ext (Category.comp_id _))

/-- Pseudofunctors to a product are equal if their components are. -/
theorem ext_proj {F F' : A ⥤ᵖ ∀ i, B i} (h : ∀ i, F.comp (proj B i) = F'.comp (proj B i)) :
    F = F' := by
  have e (F : A ⥤ᵖ ∀ i, B i) : lift (fun i => F.comp (proj B i)) = F :=
    Pseudofunctor.ext_of_heq rfl
      (fun _ => heq_of_eq (Iso.ext (funext fun _ => Category.comp_id _)))
      fun _ _ => heq_of_eq (Iso.ext (funext fun _ => Category.comp_id _))
  rw [← e F, ← e F', funext h]

/-- The pseudofunctor to a product with one factor. -/
def single {B : Fin 1 → Type u} [∀ t, Bicategory.{w, v} (B t)] (F : A ⥤ᵖ B 0) : A ⥤ᵖ ∀ t, B t :=
  lift fun t => match t with
    | 0 => F

theorem single_comp_proj {B : Fin 1 → Type u} [∀ t, Bicategory.{w, v} (B t)] (F : A ⥤ᵖ B 0) :
    (single F).comp (proj B 0) = F :=
  lift_comp_proj _ 0

end Families

section Pairs

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]
  {C : Type u} [Bicategory.{w, v} C] {D : Type u₃} [Bicategory.{w₃, v₃} D]

variable (A) in
/-- The constant pseudofunctor with the value `c`. -/
def const (c : C) : A ⥤ᵖ C where
  obj _ := c
  map _ := 𝟙 c
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := (λ_ (𝟙 c)).symm

theorem comp_const (F : A ⥤ᵖ B) (c : C) : F.comp (const B c) = const A c :=
  Pseudofunctor.ext_of_heq rfl (fun _ => heq_of_eq (Iso.ext (Category.id_comp _)))
    fun _ _ => heq_of_eq (Iso.ext (Category.id_comp _))

theorem comp_pairing (R : D ⥤ᵖ A) (F : A ⥤ᵖ B) (F' : A ⥤ᵖ C) :
    R.comp (pairing F F') = pairing (R.comp F) (R.comp F') :=
  Pseudofunctor.ext_of_heq rfl
    (fun x => heq_of_eq <| (congrArg (fun e => (pairing F F').map₂Iso (R.mapId x) ≪≫ e)
      (pairing_mapId F F' _)).trans (pairing_mapId (R.comp F) (R.comp F') x).symm)
    fun f g => heq_of_eq <| (congrArg (fun e => (pairing F F').map₂Iso (R.mapComp f g) ≪≫ e)
      (pairing_mapComp F F' _ _)).trans (pairing_mapComp (R.comp F) (R.comp F') f g).symm

theorem pairing_const_left (F : A ⥤ᵖ B) (c : C) :
    pairing (const A c) F = F.comp (Prod.sectR c B).toPseudofunctor :=
  Pseudofunctor.ext_of_heq rfl
    (fun x => heq_of_eq <| (pairing_mapId _ F x).trans
      (Iso.ext (Prod.ext (Category.comp_id _).symm (Category.comp_id _).symm)))
    fun f g => heq_of_eq <| (pairing_mapComp _ F f g).trans
      (Iso.ext (Prod.ext (unitors_inv_equal.trans (Category.id_comp _).symm)
        (Category.comp_id _).symm))

theorem pairing_const_right (F : A ⥤ᵖ B) (c : C) :
    pairing F (const A c) = F.comp (Prod.sectL B c).toPseudofunctor :=
  Pseudofunctor.ext_of_heq rfl
    (fun x => heq_of_eq <| (pairing_mapId F _ x).trans
      (Iso.ext (Prod.ext (Category.comp_id _).symm (Category.comp_id _).symm)))
    fun f g => heq_of_eq <| (pairing_mapComp F _ f g).trans
      (Iso.ext (Prod.ext (Category.comp_id _).symm (Category.id_comp _).symm))

end Pairs

variable {G : GrayCategory.{w, v, u, u₀}} {m n : ℕ}

section Laws

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {a b c d : G.Obj}

/-- The composite `x ↦ F x ≫ F' x` of two pseudofunctors to a Gray category. -/
def mul (F : A ⥤ᵖ G.Hom a b) (F' : A ⥤ᵖ G.Hom b c) : A ⥤ᵖ G.Hom a c :=
  (pairing F F').comp (G.comp a b c)

theorem const_mul (F : A ⥤ᵖ G.Hom a b) : mul (const A (G.id a)) F = F := by
  rw [mul, pairing_const_left, Pseudofunctor.comp_assoc, G.id_comp, Pseudofunctor.comp_id]

theorem mul_const (F : A ⥤ᵖ G.Hom a b) : mul F (const A (G.id b)) = F := by
  rw [mul, pairing_const_right, Pseudofunctor.comp_assoc, G.comp_id, Pseudofunctor.comp_id]

theorem mul_assoc (F : A ⥤ᵖ G.Hom a b) (F' : A ⥤ᵖ G.Hom b c) (F'' : A ⥤ᵖ G.Hom c d) :
    mul (mul F F') F'' = mul F (mul F' F'') := by
  have h := congrArg (pairing (pairing F F') F'').comp (G.assoc a b c d)
  rw [← Pseudofunctor.comp_assoc, ← Pseudofunctor.comp_assoc, ← Pseudofunctor.comp_assoc] at h
  have h₁ := pairing_comp_prodMap (pairing F F') F'' (G.comp a b c) (Pseudofunctor.id (G.Hom c d))
  have h₂ := pairing_comp_prodAssoc F F' F''
  have h₃ := pairing_comp_prodMap F (pairing F' F'') (Pseudofunctor.id (G.Hom a b)) (G.comp b c d)
  rw [Pseudofunctor.comp_id] at h₁ h₃
  exact (congrArg (fun R => R.comp (G.comp a c d)) h₁).symm.trans (h.trans
    ((congrArg (fun R => (R.comp ((Pseudofunctor.id (G.Hom a b)).prod (G.comp b c d))).comp
      (G.comp a b d)) h₂).trans (congrArg (fun R => R.comp (G.comp a b d)) h₃)))

theorem comp_mul {A' : Type u₂} [Bicategory.{w₂, v₂} A'] (R : A' ⥤ᵖ A) (F : A ⥤ᵖ G.Hom a b)
    (F' : A ⥤ᵖ G.Hom b c) : R.comp (mul F F') = mul (R.comp F) (R.comp F') := by
  rw [mul, ← Pseudofunctor.comp_assoc, comp_pairing, mul]

end Laws

/-- The strings of composable 1-morphisms through the objects `o 0`, …, `o n`. -/
abbrev Strings (o : Fin (n + 1) → G.Obj) : Type u :=
  ∀ t : Fin n, G.Hom (o t.castSucc) (o t.succ)

variable {o : Fin (n + 1) → G.Obj}

/-- The composite of no 1-morphisms. -/
def empty {i j : Fin (n + 1)} (h : i = j) : Strings o ⥤ᵖ G.Hom (o i) (o j) := by
  subst h
  exact const _ (G.id (o i))

/-- The composite of the 1-morphisms of a string between `o i` and `o j`. -/
def segment (j : Fin (n + 1)) :
    ∀ {i : Fin (n + 1)} (_ : i ≤ j), Strings o ⥤ᵖ G.Hom (o i) (o j) :=
  Fin.induction
    (motive := fun j => ∀ {i : Fin (n + 1)} (_ : i ≤ j), Strings o ⥤ᵖ G.Hom (o i) (o j))
    (fun ij => empty (Fin.le_zero_iff.1 ij))
    (fun t ih i ij => if h : i ≤ t.castSucc then mul (ih h) (proj _ t)
      else empty (le_antisymm ij (Fin.castSucc_lt_iff_succ_le.1 (not_le.1 h)))) j

theorem segment_self (i : Fin (n + 1)) :
    segment (o := o) i (le_refl i) = const _ (G.id (o i)) := by
  induction i using Fin.cases with
  | zero => rfl
  | succ t => exact dif_neg (not_le.2 t.castSucc_lt_succ)

theorem segment_succ {i : Fin (n + 1)} (t : Fin n) (h : i ≤ t.castSucc) :
    segment (o := o) t.succ (h.trans (Fin.castSucc_le_succ t)) =
      mul (segment t.castSucc h) (proj _ t) :=
  dif_pos h

theorem segment_castSucc_succ (t : Fin n) :
    segment (o := o) t.succ (Fin.castSucc_le_succ t) = proj _ t := by
  refine (segment_succ t (le_refl _)).trans ?_
  rw [segment_self, const_mul]

theorem segment_mul_segment (k : Fin (n + 1)) {i j : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    mul (segment j ij) (segment k jk) = segment (o := o) k (ij.trans jk) := by
  induction k using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 jk
    rw [segment_self, mul_const]
  | succ t ih =>
    rcases jk.eq_or_lt with rfl | h
    · rw [segment_self, mul_const]
    · have h : j ≤ t.castSucc := Fin.le_castSucc_iff.2 h
      rw [segment_succ t h, segment_succ t (ij.trans h), ← mul_assoc, ih h]

/-- The string of the composites between `o (θ 0)`, …, `o (θ m)`. -/
def face (θ : Fin (m + 1) →o Fin (n + 1)) : Strings o ⥤ᵖ Strings (o ∘ θ) :=
  lift fun t => segment (θ t.succ) (θ.monotone (Fin.castSucc_le_succ t))

theorem face_comp_proj (θ : Fin (m + 1) →o Fin (n + 1)) (t : Fin m) : (face (o := o) θ).comp
    (proj (fun t : Fin m => G.Hom ((o ∘ θ) t.castSucc) ((o ∘ θ) t.succ)) t) =
      segment (θ t.succ) (θ.monotone (Fin.castSucc_le_succ t)) :=
  lift_comp_proj _ t

theorem face_comp_segment (θ : Fin (m + 1) →o Fin (n + 1)) (j : Fin (m + 1)) {i : Fin (m + 1)}
    (ij : i ≤ j) : (face (o := o) θ).comp (segment j ij) = segment (θ j) (θ.monotone ij) := by
  induction j using Fin.induction with
  | zero =>
    obtain rfl := Fin.le_zero_iff.1 ij
    rw [segment_self, comp_const]
    exact (segment_self _).symm
  | succ t ih =>
    rcases ij.eq_or_lt with rfl | h
    · rw [segment_self, comp_const]
      exact (segment_self _).symm
    · have h : i ≤ t.castSucc := Fin.le_castSucc_iff.2 h
      rw [segment_succ t h, comp_mul, ih h]
      exact (congrArg (mul _) (face_comp_proj θ t)).trans
        (segment_mul_segment _ (θ.monotone h) (θ.monotone (Fin.castSucc_le_succ t)))

/-- The restriction of strings along a map of vertices. -/
def restriction (θ : Fin (m + 1) →o Fin (n + 1)) {o' : Fin (m + 1) → G.Obj} (h : o ∘ θ = o') :
    Strings o ⥤ᵖ Strings o' :=
  h ▸ face θ

theorem restriction_id : restriction (o := o) OrderHom.id rfl = Pseudofunctor.id _ :=
  ext_proj fun t => (lift_comp_proj _ t).trans
    ((segment_castSucc_succ t).trans (Pseudofunctor.id_comp _).symm)

theorem restriction_comp {k : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) {o' : Fin (m + 1) → G.Obj}
    (h : o ∘ θ = o') (θ' : Fin (k + 1) →o Fin (m + 1)) {o'' : Fin (k + 1) → G.Obj}
    (h' : o' ∘ θ' = o'') (h'' : o ∘ θ.comp θ' = o'') :
    restriction (θ.comp θ') h'' = (restriction θ h).comp (restriction θ' h') := by
  subst h
  subst h'
  refine ext_proj fun t => (face_comp_proj (θ.comp θ') t).trans ?_
  rw [Pseudofunctor.comp_assoc]
  exact (face_comp_segment θ _ _).symm.trans (congrArg (face θ).comp (face_comp_proj θ' t).symm)

variable (G) in
/-- The Segal form of a Gray category. -/
def diagram : (LabelledSimplex G.Obj)ᵒᵖ ⥤ Bicat.{w, v, u} where
  obj s := Bicat.of (Strings s.unop.vert)
  map f := restriction f.unop.1.toOrderHom (funext f.unop.2)
  map_id _ := restriction_id
  map_comp _ _ := restriction_comp _ _ _ _ _

theorem restriction_comp_proj (θ : Fin (m + 1) →o Fin (n + 1)) {o' : Fin (m + 1) → G.Obj}
    (h : o ∘ θ = o') (t : Fin m) :
    (restriction θ h).comp (proj (fun t : Fin m => G.Hom (o' t.castSucc) (o' t.succ)) t) ≍
      segment (o := o) (θ t.succ) (θ.monotone (Fin.castSucc_le_succ t)) := by
  subst h
  exact heq_of_eq (face_comp_proj θ t)

variable (G) in
/-- The long edge of a triangle is the composite of the two short ones. -/
theorem diagram_edge₀₂ (a b c : G.Obj) : ((diagram G).map (edge₀₂ a b c).op :
      Strings ![a, b, c] ⥤ᵖ Strings ![a, c]).comp (proj _ 0) =
    (pairing (proj (fun t : Fin 2 => G.Hom (![a, b, c] t.castSucc) (![a, b, c] t.succ)) 0)
      (proj (fun t : Fin 2 => G.Hom (![a, b, c] t.castSucc) (![a, b, c] t.succ)) 1)).comp
        (G.comp a b c) := by
  refine (eq_of_heq (restriction_comp_proj _ _ 0)).trans ?_
  refine (segment_mul_segment (o := ![a, b, c]) 2 (i := 0) (j := 1)
    (by decide) (by decide)).symm.trans ?_
  exact congrArg₂ mul (segment_castSucc_succ (o := ![a, b, c]) 0)
    (segment_castSucc_succ (o := ![a, b, c]) 1)

theorem face_mkOfSucc (o : Fin (n + 1) → G.Obj) (i : Fin n) :
    face (o := o) (SimplexCategory.mkOfSucc i).toOrderHom =
      single (proj (fun t => G.Hom (o t.castSucc) (o t.succ)) i) := by
  refine ext_proj fun t => ?_
  match t with
  | 0 =>
    refine (face_comp_proj _ 0).trans ((segment_castSucc_succ i).trans ?_)
    let B (t : Fin 1) := G.Hom ((o ∘ (SimplexCategory.mkOfSucc i).toOrderHom) t.castSucc)
      ((o ∘ (SimplexCategory.mkOfSucc i).toOrderHom) t.succ)
    let P : Strings o ⥤ᵖ B 0 := proj (fun t => G.Hom (o t.castSucc) (o t.succ)) i
    exact (single_comp_proj P).symm

theorem equivalent_of_eq {C : Type u} [Bicategory.{w, v} C] {x y : C} (h : x = y) :
    Equivalent C x y := by
  subst h
  exact ⟨𝟙 _, 𝟙 _, ⟨(λ_ _).symm⟩, ⟨λ_ _⟩⟩

/-- The Segal form of a Gray category satisfies the Segal condition. -/
theorem isSegal_diagram : Trifunctor.IsSegal (diagram G) := by
  intro s
  have h : (fun i : Fin s.len => Trifunctor.restrict (diagram G) s
      (SimplexCategory.mkOfSucc i).toOrderHom) = fun i => single (proj _ i) :=
    funext (face_mkOfSucc s.vert)
  rw [h]
  refine ⟨fun a b => ?_, fun b => ⟨fun i => b i 0, fun i => equivalent_of_eq (funext fun t =>
    match t with
      | 0 => rfl)⟩⟩
  exact
    { faithful := ⟨fun {f g η θ} e => funext fun i => congrFun (congrFun e i) 0⟩
      full := ⟨fun {f g} η => ⟨fun i => η i 0, funext fun i => funext fun t => match t with
        | 0 => rfl⟩⟩
      essSurj := ⟨fun f => ⟨fun i => f i 0, ⟨
        { hom i t := match t with
            | 0 => 𝟙 (f i 0)
          inv i t := match t with
            | 0 => 𝟙 (f i 0)
          hom_inv_id := funext fun i => funext fun t => match t with
            | 0 => Category.id_comp (𝟙 (f i 0))
          inv_hom_id := funext fun i => funext fun t => match t with
            | 0 => Category.id_comp (𝟙 (f i 0)) }⟩⟩⟩ }

end StatementNotions.GrayNerve
