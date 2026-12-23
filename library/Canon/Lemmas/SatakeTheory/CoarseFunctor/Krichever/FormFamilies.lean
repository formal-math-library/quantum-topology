import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorForms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.FormValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PureProducts

/-!
# Values of sums of products of forms

Let the forms on the factors of an exterior product be determined by their values on given vectors.
If all maps from the exterior product to an object that comes from the point are sums of products of
forms and sections, then they are determined by their values on products of the vectors, which are
the families spanned by products.

## Main definitions

* `SatakeTheory.CoarseFunctor.pullScalar`: the pullback of an endomorphism of the unit.

## Main results

* `SatakeTheory.CoarseFunctor.exteriorForm_update_add`,
  `SatakeTheory.CoarseFunctor.exteriorForm_update_comp`: products of forms are linear in each factor.
* `SatakeTheory.CoarseFunctor.injective_and_range_of_forms`: the values of sums of products.
-/

universe v₁ v₂ u₁ u₂

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal
open Function (update)

section Exterior

variable {I : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {D : Type*} [Category* D]
  [MonoidalCategory D] {F : ∀ i, 𝒜 i ⥤ D} {C : ∀ i, 𝒜 i}

/-- Scalars in the first factor. -/
theorem tensorHom_comp_leftUnitor_left {A B : D} (a : A ⟶ 𝟙_ D) (b : B ⟶ 𝟙_ D) (e : End (𝟙_ D)) :
    ((a ≫ e) ⊗ₘ b) ≫ (λ_ (𝟙_ D)).hom = ((a ⊗ₘ b) ≫ (λ_ (𝟙_ D)).hom) ≫ e := by
  have h : (e ▷ 𝟙_ D) ≫ (λ_ (𝟙_ D)).hom = (λ_ (𝟙_ D)).hom ≫ e := by
    rw [unitors_equal, rightUnitor_naturality]
  rw [tensorHom_def', tensorHom_def', comp_whiskerRight]
  simp only [Category.assoc]
  rw [h]

/-- Scalars in the second factor. -/
theorem tensorHom_comp_leftUnitor_right {A B : D} (a : A ⟶ 𝟙_ D) (b : B ⟶ 𝟙_ D) (e : End (𝟙_ D)) :
    (a ⊗ₘ (b ≫ e)) ≫ (λ_ (𝟙_ D)).hom = ((a ⊗ₘ b) ≫ (λ_ (𝟙_ D)).hom) ≫ e := by
  simp [tensorHom_def]

/-- The product of forms depends on the factors in the list. -/
theorem exteriorForm_congr {s s' : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D} {l : List I}
    (h : ∀ i ∈ l, s i = s' i) : exteriorForm s l = exteriorForm s' l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    exact congrArg₂ (fun a b => (a ⊗ₘ b) ≫ (λ_ _).hom) (h i List.mem_cons_self)
      (ih fun j hj => h j (List.mem_cons_of_mem i hj))

variable [DecidableEq I]

/-- The product of forms in one factor. -/
theorem exteriorForm_update_cons (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) {i : I} {l : List I}
    (hi : i ∉ l) (a : (F i).obj (C i) ⟶ 𝟙_ D) :
    exteriorForm (update s i a) (i :: l) = (a ⊗ₘ exteriorForm s l) ≫ (λ_ _).hom :=
  congrArg₂ (fun a b => (a ⊗ₘ b) ≫ (λ_ (𝟙_ D)).hom) (Function.update_self i a s)
    (exteriorForm_congr fun _ hj => Function.update_of_ne (ne_of_mem_of_not_mem hj hi) _ _)

/-- The product of forms in another factor. -/
theorem exteriorForm_update_cons_of_ne (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) {i j : I} {l : List I}
    (hi : i ≠ j) (a : (F j).obj (C j) ⟶ 𝟙_ D) :
    exteriorForm (update s j a) (i :: l) =
      (s i ⊗ₘ exteriorForm (update s j a) l) ≫ (λ_ _).hom :=
  congrArg (fun a => (a ⊗ₘ exteriorForm _ l) ≫ (λ_ (𝟙_ D)).hom) (Function.update_of_ne hi _ _)

/-- Scalars in one factor. -/
theorem exteriorForm_update_comp (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) {i : I} {l : List I}
    (hl : l.Nodup) (hi : i ∈ l) (a : (F i).obj (C i) ⟶ 𝟙_ D) (e : End (𝟙_ D)) :
    exteriorForm (update s i (a ≫ e)) l = exteriorForm (update s i a) l ≫ e := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    by_cases hij : j = i
    · subst hij
      rw [exteriorForm_update_cons s hj, exteriorForm_update_cons s hj]
      exact tensorHom_comp_leftUnitor_left _ _ _
    · have hi' : i ∈ l := (List.mem_cons.1 hi).resolve_left fun h => hij h.symm
      rw [exteriorForm_update_cons_of_ne s hij, exteriorForm_update_cons_of_ne s hij, ih hl hi']
      exact tensorHom_comp_leftUnitor_right _ _ _

variable [Preadditive D] [MonoidalPreadditive D]

/-- Sums in one factor. -/
theorem exteriorForm_update_add (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) {i : I} {l : List I}
    (hl : l.Nodup) (hi : i ∈ l) (a b : (F i).obj (C i) ⟶ 𝟙_ D) :
    exteriorForm (update s i (a + b)) l =
      exteriorForm (update s i a) l + exteriorForm (update s i b) l := by
  induction l with
  | nil => cases hi
  | cons j l ih =>
    obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
    by_cases hij : j = i
    · subst hij
      rw [exteriorForm_update_cons s hj, exteriorForm_update_cons s hj,
        exteriorForm_update_cons s hj, MonoidalPreadditive.add_tensor, Preadditive.add_comp]
      rfl
    · have hi' : i ∈ l := (List.mem_cons.1 hi).resolve_left fun h => hij h.symm
      rw [exteriorForm_update_cons_of_ne s hij, exteriorForm_update_cons_of_ne s hij,
        exteriorForm_update_cons_of_ne s hij, ih hl hi', MonoidalPreadditive.tensor_add,
        Preadditive.add_comp]
      rfl

end Exterior

section Scalars

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜) {A B C : 𝒮}

/-- The pullback of a scalar. -/
def pullScalar (f : A ⟶ B) (e : End (𝟙_ (𝒜 B))) : End (𝟙_ (𝒜 A)) :=
  ε (F.map f) ≫ (F.map f).map e ≫ η (F.map f)

/-- Scalars after a form. -/
theorem map_comp_pullScalar (f : A ⟶ B) {M : 𝒜 B} (φ : M ⟶ 𝟙_ _) (e : End (𝟙_ (𝒜 B))) :
    (F.map f).map (φ ≫ e) ≫ η (F.map f) = ((F.map f).map φ ≫ η (F.map f)) ≫ pullScalar F f e := by
  simp [pullScalar]

/-- Scalars before a section. -/
theorem pullScalar_comp_map (f : A ⟶ B) {N : 𝒜 B} (e : End (𝟙_ (𝒜 B))) (x : 𝟙_ _ ⟶ N) :
    pullScalar F f e ≫ ε (F.map f) ≫ (F.map f).map x = ε (F.map f) ≫ (F.map f).map (e ≫ x) := by
  simp [pullScalar]

/-- Pullbacks of scalars compose. -/
theorem pullScalar_pullScalar {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h)
    (e : End (𝟙_ (𝒜 C))) : pullScalar F f (pullScalar F g e) = pullScalar F h e := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := (F.comp w).hom)
  have h₂ := (F.comp w).hom.naturality e
  have h₃ : η (F.map g ⋙ F.map f) = (F.comp w).hom.app _ ≫ η (F.map h) := by
    rw [← cancel_epi (ε (F.map g ⋙ F.map f)), ε_η, reassoc_of% h₁, ε_η]
  rw [pullScalar, pullScalar, pullScalar]
  rw [comp_ε] at h₁
  rw [comp_η] at h₃
  simp only [Functor.map_comp, Category.assoc]
  rw [h₃, ← h₁]
  simp only [Category.assoc]
  dsimp at h₂
  rw [reassoc_of% h₂]

/-- Scalars come back along a section. -/
theorem pullScalar_section {o : A ⟶ B} {r : B ⟶ A} (ι : F.map r ⋙ F.map o ≅ 𝟭 (𝒜 A))
    [NatTrans.IsMonoidal ι.hom] (e : End (𝟙_ (𝒜 A))) : pullScalar F o (pullScalar F r e) = e := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := ι.hom)
  have h₂ := ι.hom.naturality e
  have h₃ : η (F.map r ⋙ F.map o) = ι.hom.app _ := by
    rw [← cancel_epi (ε (F.map r ⋙ F.map o)), ε_η, h₁]
    rfl
  rw [pullScalar, pullScalar]
  rw [comp_ε] at h₁
  rw [comp_η] at h₃
  simp only [Functor.map_comp, Category.assoc]
  rw [h₃]
  dsimp at h₂ h₁
  rw [h₂, reassoc_of% h₁]

/-- Sections come back along a section. -/
theorem map_section {o : A ⟶ B} {r : B ⟶ A} (ι : F.map r ⋙ F.map o ≅ 𝟭 (𝒜 A))
    [NatTrans.IsMonoidal ι.hom] {N : 𝒜 A} (x : 𝟙_ _ ⟶ N) :
    ε (F.map o) ≫ (F.map o).map (ε (F.map r) ≫ (F.map r).map x) ≫ ι.hom.app N = x := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := ι.hom)
  have h₂ := ι.hom.naturality x
  rw [comp_ε] at h₁
  dsimp at h₂ h₁
  rw [Functor.map_comp, Category.assoc, h₂]
  simpa using congrArg (· ≫ x) h₁

variable {T Z X Y V : 𝒮} {a : T ⟶ A} {o : T ⟶ Z} {q : Z ⟶ V} {g : A ⟶ X} {t : V ⟶ X} {z : A ⟶ Y}
  {s : V ⟶ Y} (hg : a ≫ g = (o ≫ q) ≫ t) (hz : a ≫ z = (o ≫ q) ≫ s) {O : 𝒜 X} {P : 𝒜 Y}

/-- The value of a form, in two steps. -/
theorem formVector_map (v : 𝟙_ _ ⟶ (F.map g).obj O) (c : 𝟙_ _ ⟶ (F.map z).obj P)
    (φ : (F.map t).obj O ⊗ (F.map s).obj P ⟶ 𝟙_ _) :
    formVector F hg hz v c ≫ (F.map o).map ((F.map q).map φ ≫ η _) ≫ η _ =
      formValue F hg hz v c φ := by
  have h₁ := NatTrans.IsMonoidal.unit (τ := (F.comp (rfl : o ≫ q = _)).hom)
  have h₂ := (F.comp (rfl : o ≫ q = _)).inv.naturality φ
  have h₃ : η (F.map (o ≫ q)) = (F.comp rfl).inv.app _ ≫ η (F.map q ⋙ F.map o) := by
    rw [← cancel_epi (ε (F.map (o ≫ q))), ε_η, ← h₁]
    simp
  rw [comp_η] at h₃
  rw [formVector, formValue, h₃]
  dsimp at h₂
  simp only [Functor.map_comp, Category.assoc]
  rw [← reassoc_of% h₂]

end Scalars

variable {𝒮 : Type u₁} [Category.{v₁} 𝒮] {𝒜 : 𝒮 → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] (F : TensorPullback 𝒜)
  {n : ℕ} {T A Z B X : 𝒮} {V : Fin n → 𝒮} {a : T ⟶ A}
  {o : T ⟶ Z} {r : Z ⟶ T} (ι : F.map r ⋙ F.map o ≅ 𝟭 (𝒜 T)) [NatTrans.IsMonoidal ι.hom]
  {q : ∀ i, Z ⟶ V i} {r' : ∀ i, V i ⟶ T} (hr : ∀ i, q i ≫ r' i = r) {g : A ⟶ B} {t : ∀ i, V i ⟶ B}
  {z : A ⟶ X} {s : ∀ i, V i ⟶ X} (hg : ∀ i, a ≫ g = (o ≫ q i) ≫ t i)
  (hz : ∀ i, a ≫ z = (o ≫ q i) ≫ s i) {O : 𝒜 B} {P : 𝒜 X}

include ι hr in
/-- The values of a form times a scalar. -/
theorem formValue_comp_pullScalar (i : Fin n) (v : 𝟙_ _ ⟶ (F.map g).obj O)
    (c : 𝟙_ _ ⟶ (F.map z).obj P) (φ : (F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _)
    (e : End (𝟙_ (𝒜 T))) : formValue F (hg i) (hz i) v c (φ ≫ pullScalar F (r' i) e) =
      formValue F (hg i) (hz i) v c φ ≫ e := by
  have h : pullScalar F (o ≫ q i) (pullScalar F (r' i) e) = e := by
    rw [pullScalar_pullScalar F (h := o ≫ r) (by rw [Category.assoc, hr]),
      ← pullScalar_pullScalar F rfl, pullScalar_section F ι]
  rw [formValue, map_comp_pullScalar, h, formValue]
  simp only [Category.assoc]

variable [∀ A, Preadditive (𝒜 A)] [∀ A, MonoidalPreadditive (𝒜 A)]
  [∀ {A B : 𝒮} (f : A ⟶ B), (F.map f).Additive] {κ ν R : Type*} [CommRing R]
  (ρ : R ≃+* End (𝟙_ (𝒜 T))) {v : ν → (𝟙_ _ ⟶ (F.map g).obj O)} {c : κ → (𝟙_ _ ⟶ (F.map z).obj P)}
  {E : Fin n → Submodule R (ν × κ → R)}
  (hE : ∀ i, HasFormValues F (hg i) (hz i) v c ρ (E i : Set (ν × κ → R)))
  (hE' : ∀ i (M : Type v₂) [AddCommGroup M] [Module R M],
    Function.Injective (tensorFamily M (E i).subtype)) {N : 𝒜 T}
  (hN : ∀ ψ : (exteriorProduct (fun i => F.map (q i)) (List.finRange n)).obj
      (fun i => (F.map (t i)).obj O ⊗ (F.map (s i)).obj P) ⟶ (F.map r).obj N,
    ∃ (m : ℕ) (φ : Fin m → ∀ i, (F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _)
      (x : Fin m → (𝟙_ _ ⟶ N)), ψ = ∑ j, exteriorForm (fun i => (F.map (q i)).map (φ j i) ≫ η _)
        (List.finRange n) ≫ ε (F.map r) ≫ (F.map r).map (x j))
  {M : Type v₂} [AddCommGroup M] [Module R M] (b : M ≃+ (𝟙_ (𝒜 T) ⟶ N))
  (hb : ∀ r x, b (r • x) = ρ r ≫ b x) {C : Type*} [AddCommGroup C]
  (Ψ : C ≃+ ((exteriorProduct (fun i => F.map (q i)) (List.finRange n)).obj
    (fun i => (F.map (t i)).obj O ⊗ (F.map (s i)).obj P) ⟶ (F.map r).obj N))
  {w : C → (Fin n → ν × κ) → M}
  (hw : ∀ x p, b (w x p) = exteriorVector (F.map o)
    (fun i => formVector F (hg i) (hz i) (v (p i).1) (c (p i).2)) (List.finRange n) ≫
      (F.map o).map (Ψ x) ≫ ι.hom.app N)

include hr hE hE' hN hb hw

/-- **Maps that are sums of products of forms and sections** are determined by their values, which
are the families spanned by products. -/
theorem injective_and_range_of_forms :
    Function.Injective w ∧ Set.range w = tupleSpan M E := by
  have hadd (i : Fin n) (p : ν × κ) (φ φ' : (F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) :
      formValue F (hg i) (hz i) (v p.1) (c p.2) (φ + φ') =
        formValue F (hg i) (hz i) (v p.1) (c p.2) φ +
          formValue F (hg i) (hz i) (v p.1) (c p.2) φ' := by
    simp [formValue, Functor.map_add]
  let γ₀ (i : Fin n) : ((F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) →+ (ν × κ → R) :=
    AddMonoidHom.mk' (fun φ p => ρ.symm (formValue F (hg i) (hz i) (v p.1) (c p.2) φ))
      fun φ φ' => funext fun p => by
        rw [hadd]
        exact map_add ρ.symm _ _
  have hγ₀ (i) : Function.Injective (γ₀ i) := fun φ φ' h => (hE i).1 (funext fun p =>
    ρ.symm.injective (congrFun h p))
  let _ (i : Fin n) : SMul R ((F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) :=
    ⟨fun r φ => φ ≫ pullScalar F (r' i) (ρ r)⟩
  have hsmul (i) (r : R) (φ : (F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) :
      γ₀ i (r • φ) = r • γ₀ i φ := funext fun p => by
    refine (congrArg ρ.symm (formValue_comp_pullScalar F ι hr hg hz i _ _ φ (ρ r))).trans ?_
    exact (map_mul ρ.symm (ρ r) _).trans (congrArg (· * _) (ρ.symm_apply_apply r))
  let _ (i : Fin n) : Module R ((F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) :=
    Function.Injective.module R (γ₀ i) (hγ₀ i) (hsmul i)
  let γ (i : Fin n) : ((F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) →ₗ[R] (ν × κ → R) :=
    { γ₀ i with map_smul' := hsmul i }
  have hγE (i) : LinearMap.range (γ i) = E i := by
    have h₁ : ⇑(γ i) = (ρ.symm ∘ ·) ∘ fun φ (p : ν × κ) =>
      formValue F (hg i) (hz i) (v p.1) (c p.2) φ := rfl
    refine SetLike.coe_injective ?_
    rw [LinearMap.coe_range, h₁, Set.range_comp, (hE i).2, ← Set.image_comp]
    refine (Set.image_congr fun e _ => ?_).trans (Set.image_id _)
    exact funext fun p => ρ.symm_apply_apply (e p)
  have hγ (i) (M' : Type v₂) [AddCommGroup M'] [Module R M'] :
      Function.Injective (tensorFamily M' (γ i)) :=
    injective_tensorFamily_of_range_eq (hγ₀ i) Subtype.val_injective
      ((hγE i).trans (Submodule.range_subtype _).symm) (hE' i M')
  let m (φ : ∀ i, (F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) (x : M) : C :=
    Ψ.symm (exteriorForm (fun i => (F.map (q i)).map (φ i) ≫ η _) (List.finRange n) ≫
      ε (F.map r) ≫ (F.map r).map (b x))
  let v' : C →+ (Fin n → ν × κ) → M := AddMonoidHom.mk' w fun x y => funext fun p => by
    refine b.injective ?_
    rw [Pi.add_apply, map_add, hw, hw, hw, map_add, Functor.map_add]
    simp only [Preadditive.add_comp, Preadditive.comp_add]
  have hu (φ : ∀ i, (F.map (t i)).obj O ⊗ (F.map (s i)).obj P ⟶ 𝟙_ _) (i) (ψ) :
      (fun j => (F.map (q j)).map (update φ i ψ j) ≫ η _) =
        update (fun j => (F.map (q j)).map (φ j) ≫ η _) i ((F.map (q i)).map ψ ≫ η _) :=
    funext fun j => Function.apply_update (fun j ψ => (F.map (q j)).map ψ ≫ η _) φ i ψ j
  have hl := List.nodup_finRange n
  have key := injective_and_range_of_products γ hγ m (fun φ x y => ?_) (fun φ i α β x => ?_)
    (fun φ i d α x => ?_) ?_ v' fun φ x p => ?_
  · simp only [hγE] at key
    exact key
  · simp only [m, map_add, Functor.map_add, Preadditive.comp_add]
  · simp only [m]
    rw [hu, hu, hu, Functor.map_add, Preadditive.add_comp,
      exteriorForm_update_add _ hl (List.mem_finRange i), Preadditive.add_comp, map_add]
  · have h : (F.map (q i)).map (d • α) ≫ η _ =
        ((F.map (q i)).map α ≫ η _) ≫ pullScalar F r (ρ d) :=
      (map_comp_pullScalar F (q i) α _).trans
        (congrArg (_ ≫ ·) (pullScalar_pullScalar F (hr i) _))
    simp only [m]
    rw [hu, hu, h, exteriorForm_update_comp _ hl (List.mem_finRange i), Category.assoc,
      pullScalar_comp_map, hb]
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨k, φ, x, h⟩ := hN (Ψ y)
    have h' : y = ∑ j, m (φ j) (b.symm (x j)) := Ψ.injective (by rw [h, map_sum]; simp [m])
    rw [h']
    exact sum_mem fun j _ => AddSubgroup.subset_closure ⟨_, _, rfl⟩
  · refine b.injective ((hw _ _).trans ?_)
    have h := exteriorVector_map_exteriorForm (F.map o)
      (fun i => (F.map (q i)).map (φ i) ≫ η _)
      (fun i => formVector F (hg i) (hz i) (v (p i).1) (c (p i).2)) (ρ : R →* End (𝟙_ (𝒜 T)))
      (e := fun i => γ i (φ i) (p i)) (l := List.finRange n) fun i _ =>
        (formVector_map F _ _ _ _ _).trans (ρ.apply_symm_apply _).symm
    rw [hb, Fin.prod_univ_def]
    refine Eq.trans ?_ (congrArg₂ (· ≫ ·) h (map_section F ι (b x)))
    simp only [m, AddEquiv.apply_symm_apply, Functor.map_comp, Category.assoc, η_ε_assoc]

end SatakeTheory.CoarseFunctor

end
