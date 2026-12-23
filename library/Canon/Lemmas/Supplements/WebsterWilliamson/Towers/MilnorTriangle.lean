import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Triangulated.Functor

/-!
# The triangle of a tower

Let `M : T ⥤ P` be a functor with a right adjoint `G`, let `s` be an endofunctor of `P`, and let `θ`
be a transformation from `M` to `M ⋙ s`. The example to keep in mind is the functor that takes a
projective system to the family of its members: `s` moves every member one step up, `θ` consists of
the transition maps, and the `n`-th member of `G W` is the sum of the first members of the family
`W`. The objects of `T` are then given by their members and transition maps, up to the maps that are
zero on all members. This file has the triangle that shows this for triangulated categories.

## Main definitions

* `Supplements.Towers.defect θ u f`: the failure of `f` to commute with the transition maps.
* `Supplements.Towers.difference θ adj u`: the second map of the triangle.

## Main results

* `Supplements.Towers.exists_distTriang`: every map `u : W ⟶ s.obj W` is the transition map of an
  object of `T`.
* `Supplements.Towers.exists_map_eq`: the maps that commute with the transition maps come from
  `T`.
* `Supplements.Towers.exists_addMonoidHom`: the maps in `T` that `M` takes to zero.
-/

open CategoryTheory Limits Pretriangulated

noncomputable section

namespace Supplements.Towers

section Sums

variable {A B : Type*} [Category* A] [Category* B] [Preadditive B] [HasBinaryBiproducts B]

theorem isIso_biprod_lift_comp {W X Y Y' Z Z' : B} (e : W ⟶ X) {f : X ⟶ Y} (k : Y ⟶ Y')
    {g : X ⟶ Z} (l : Z ⟶ Z') [IsIso e] [IsIso k] [IsIso l] (h : IsIso (biprod.lift f g)) :
    IsIso (biprod.lift (e ≫ f ≫ k) (e ≫ g ≫ l)) := by
  have : biprod.lift (e ≫ f ≫ k) (e ≫ g ≫ l) =
      e ≫ biprod.lift f g ≫ (biprod.mapIso (asIso k) (asIso l)).hom := by ext <;> simp
  rw [this]
  infer_instance

theorem isIso_biprod_lift_app {F F₁ F₂ : A ⥤ B} (α : F ⟶ F₁) (β : F ⟶ F₂) {X Y : A} (e : X ≅ Y)
    (h : IsIso (biprod.lift (α.app X) (β.app X))) : IsIso (biprod.lift (α.app Y) (β.app Y)) := by
  have h := isIso_biprod_lift_comp (F.map e.inv) (F₁.map e.hom) (F₂.map e.hom) h
  rwa [← α.naturality, ← β.naturality, ← F.map_comp_assoc, ← F.map_comp_assoc, e.inv_hom_id,
    F.map_id, Category.id_comp, Category.id_comp] at h

variable [Preadditive A] [HasBinaryBiproducts A] (F : A ⥤ B) [F.Additive]

theorem isIso_map_biprod_lift_iff {X Y Z : A} {f : X ⟶ Y} {g : X ⟶ Z} :
    IsIso (F.map (biprod.lift f g)) ↔ IsIso (biprod.lift (F.map f) (F.map g)) := by
  have := preservesBinaryBiproducts_of_preservesBiproducts F
  rw [← biprod.map_lift_mapBiprod, isIso_comp_right_iff]

omit [HasBinaryBiproducts B] in
/-- An additive functor inverts a diagonal map of sums, if it inverts its second component. -/
theorem isIso_map_biprod_map (X : A) {Y Z : A} (g : Y ⟶ Z) [IsIso (F.map g)] :
    IsIso (F.map (biprod.map (𝟙 X) g)) := by
  refine ⟨F.map (biprod.fst ≫ biprod.inl) + F.map biprod.snd ≫ inv (F.map g) ≫ F.map biprod.inr,
    ?_, ?_⟩
  · rw [Preadditive.comp_add, ← F.map_comp, ← F.map_comp_assoc, biprod.map_snd, F.map_comp_assoc,
      IsIso.hom_inv_id_assoc, ← F.map_comp, biprod.map_fst_assoc, Category.id_comp, ← F.map_add,
      biprod.total, F.map_id]
  · rw [Preadditive.add_comp, ← F.map_comp, Category.assoc, Category.assoc, Category.assoc,
      ← F.map_comp, biprod.inl_map, biprod.inr_map, F.map_comp g, IsIso.inv_hom_id_assoc,
      Category.id_comp, ← F.map_comp, ← F.map_add, biprod.total, F.map_id]

end Sums

section Defect

variable {T P : Type*} [Category* T] [Category* P] [Preadditive P]
  {M : T ⥤ P} {G : P ⥤ T} {s : P ⥤ P} (θ : M ⟶ M ⋙ s)

/-- The failure of a map to commute with the transitions. -/
def defect {K : T} {W : P} (u : W ⟶ s.obj W) (f : M.obj K ⟶ W) : M.obj K ⟶ s.obj W :=
  θ.app K ≫ s.map f - f ≫ u

theorem defect_comp {K L : T} {W : P} (u : W ⟶ s.obj W) (g : K ⟶ L) (f : M.obj L ⟶ W) :
    defect θ u (M.map g ≫ f) = M.map g ≫ defect θ u f := by
  rw [defect, defect, Preadditive.comp_sub, Category.assoc, s.map_comp]
  congr 1
  exact (θ.naturality_assoc g (s.map f)).symm

variable (adj : M ⊣ G)

/-- The difference of the two maps. -/
def difference {W : P} (u : W ⟶ s.obj W) : G.obj W ⟶ G.obj (s.obj W) :=
  adj.homEquiv _ _ (defect θ u (adj.counit.app W))

theorem map_difference_comp_counit {W : P} (u : W ⟶ s.obj W) :
    M.map (difference θ adj u) ≫ adj.counit.app _ = defect θ u (adj.counit.app W) :=
  (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)

theorem homEquiv_comp_difference {K : T} {W : P} (u : W ⟶ s.obj W) (f : M.obj K ⟶ W) :
    adj.homEquiv _ _ f ≫ difference θ adj u = adj.homEquiv _ _ (defect θ u f) := by
  have h : M.map (adj.homEquiv _ _ f) ≫ adj.counit.app W = f :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  rw [difference, ← adj.homEquiv_naturality_left, ← defect_comp]
  exact congrArg (fun f ↦ adj.homEquiv _ _ (defect θ u f)) h

end Defect

section Split

variable {T P : Type*} [Category* T] [Category* P] [Preadditive P] [HasBinaryBiproducts P]
  {M : T ⥤ P} {G : P ⥤ T} {s : P ⥤ P} [s.Additive] (θ : M ⟶ M ⋙ s) (adj : M ⊣ G)
  (hG : ∀ W, IsIso (biprod.lift (adj.counit.app W) (θ.app (G.obj W))))
  {Q : ℕ → Type*} [∀ n, Category* (Q n)] [∀ n, Preadditive (Q n)] (E : ∀ n, P ⥤ Q n)
  [∀ n, (E n).Additive]
  (hE : ∀ {X Y : P} (f : X ⟶ Y), (∀ n, IsIso ((E n).map f)) → IsIso f)
  (hE₀ : ∀ {X Y : P} (f : X ⟶ Y), IsIso ((E 0).map (s.map f)))
  (hE₁ : ∀ {X Y : P} (f : X ⟶ Y) (n), IsIso ((E n).map f) → IsIso ((E (n + 1)).map (s.map f)))

include hG hE hE₀ hE₁

/-- Splitting. -/
theorem isIso_lift_difference {W : P} (u : W ⟶ s.obj W) :
    IsIso (biprod.lift (adj.counit.app W) (M.map (difference θ adj u))) := by
  let φ : M.obj (G.obj W) ⟶ W ⊞ M.obj (G.obj (s.obj W)) :=
    biprod.lift (adj.counit.app W) (M.map (difference θ adj u))
  let a (W : P) : M.obj (G.obj W) ⟶ W ⊞ s.obj (M.obj (G.obj W)) :=
    biprod.lift (adj.counit.app W) (θ.app (G.obj W))
  have ha (W : P) : IsIso (a W) := hG W
  -- the map that `s φ` gives
  have := preservesBinaryBiproducts_of_preservesBiproducts s
  let b := s.mapBiprod W (M.obj (G.obj (s.obj W)))
  have key : φ ≫ biprod.map (𝟙 W) (a (s.obj W)) = a W ≫ biprod.map (𝟙 W) (s.map φ ≫ b.hom) ≫
      (Biprod.unipotentUpper (biprod.lift (-u) 0)).hom := by
    have hφ : s.map φ ≫ b.hom = biprod.lift _ _ := biprod.map_lift_mapBiprod s _ _ _ _
    have h := map_difference_comp_counit θ adj u
    have h' := θ.naturality (difference θ adj u)
    rw [hφ]
    ext
    · simp [φ, a]
    · simp [φ, a, h, defect, sub_eq_neg_add]
    · simp [φ, a, h']
  have h (n : ℕ) (hn : IsIso ((E n).map (s.map φ))) : IsIso ((E n).map φ) := by
    have : IsIso ((E n).map (s.map φ ≫ b.hom)) := by
      rw [Functor.map_comp]
      infer_instance
    have := isIso_map_biprod_map (E n) W (s.map φ ≫ b.hom)
    have := isIso_map_biprod_map (E n) W (a (s.obj W))
    have h := congrArg (E n).map key
    rw [Functor.map_comp, Functor.map_comp, Functor.map_comp] at h
    exact IsIso.of_isIso_fac_right h
  refine hE φ fun n ↦ ?_
  induction n with
  | zero => exact h 0 (hE₀ φ)
  | succ n ih => exact h (n + 1) (hE₁ φ n ih)

end Split

section Triangles

/-- If the second object of a distinguished triangle is the sum of an object `W` and of the third
object, then the first object is isomorphic to `W`. -/
theorem isIso_comp_of_isIso_lift {P : Type*} [Category* P] [Preadditive P] [HasZeroObject P]
    [HasShift P ℤ] [∀ n : ℤ, (shiftFunctor P n).Additive] [Pretriangulated P]
    [HasBinaryBiproducts P] {X Y Z W : P} {f : X ⟶ Y} {g : Y ⟶ Z} {δ : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g δ ∈ distTriang P) (e : Y ⟶ W) (h : IsIso (biprod.lift e g)) :
    IsIso (f ≫ e) := by
  have h₁ : inv (biprod.lift e g) ≫ e = biprod.fst := by simp
  have h₂ : inv (biprod.lift e g) ≫ g = biprod.snd := by simp
  have hfg : f ≫ g = 0 := comp_distTriang_mor_zero₁₂ _ hT
  have hg : Epi g := epi_of_epi_fac h₂
  have hf : Mono f := Triangle.mono₁ _ hT (Triangle.mor₃_eq_zero_of_epi₂ _ hT hg)
  obtain ⟨i, hi⟩ : ∃ i : W ⟶ X, biprod.inl ≫ inv (biprod.lift e g) = i ≫ f :=
    Triangle.coyoneda_exact₂ _ hT _ ((Category.assoc _ _ _).trans
      ((congrArg (biprod.inl ≫ ·) h₂).trans biprod.inl_snd))
  have hfe : f ≫ biprod.lift e g = (f ≫ e) ≫ biprod.inl := by
    ext <;> simp [hfg]
  refine ⟨i, ?_, ?_⟩
  · rw [← cancel_mono f, Category.assoc, ← hi, ← Category.assoc, ← hfe, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id, Category.id_comp]
  · rw [← Category.assoc, ← hi, Category.assoc, h₁, biprod.inl_fst]

variable {T P : Type*} [Category* T] [Category* P] [Preadditive T] [Preadditive P]
  [HasZeroObject T] [HasZeroObject P] [HasShift T ℤ] [HasShift P ℤ]
  [∀ n : ℤ, (shiftFunctor T n).Additive] [∀ n : ℤ, (shiftFunctor P n).Additive]
  [Pretriangulated T] [Pretriangulated P] [HasBinaryBiproducts P]
  {M : T ⥤ P} [M.Additive] [M.CommShift ℤ] [M.IsTriangulated] {G : P ⥤ T}
  {s : P ⥤ P} (θ : M ⟶ M ⋙ s) (adj : M ⊣ G)

/-- The tower of a map. -/
theorem exists_distTriang {W : P} (u : W ⟶ s.obj W)
    (h : IsIso (biprod.lift (adj.counit.app W) (M.map (difference θ adj u)))) :
    ∃ (K : T) (f : M.obj K ⟶ W) (δ : _), IsIso f ∧ defect θ u f = 0 ∧
      Triangle.mk (adj.homEquiv _ _ f) (difference θ adj u) δ ∈ distTriang T := by
  obtain ⟨K, i, δ, hT⟩ := distinguished_cocone_triangle₁ (difference θ adj u)
  obtain ⟨f, rfl⟩ := (adj.homEquiv _ _).surjective i
  have hf : M.map (adj.homEquiv _ _ f) ≫ adj.counit.app W = f :=
    (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
  refine ⟨K, f, δ, ?_, ?_, hT⟩
  · rw [← hf]
    exact isIso_comp_of_isIso_lift (M.map_distinguished _ hT) _ h
  · have h₀ : adj.homEquiv _ _ f ≫ difference θ adj u = 0 := comp_distTriang_mor_zero₁₂ _ hT
    rw [homEquiv_comp_difference] at h₀
    exact (adj.homEquiv _ _).injective (h₀.trans (adj.homAddEquiv_zero _ _).symm)

/-- An object is the tower of its transitions. -/
theorem homEquiv_id_distTriang [M.ReflectsIsomorphisms] (L : T) (h : IsIso
    (biprod.lift (adj.counit.app (M.obj L)) (M.map (difference θ adj (θ.app L))))) :
    ∃ δ, Triangle.mk (adj.homEquiv L _ (𝟙 _)) (difference θ adj (θ.app L)) δ ∈ distTriang T := by
  obtain ⟨K, f, δ, hf, -, hT⟩ := exists_distTriang θ adj (θ.app L) h
  have h₀ : adj.homEquiv L _ (𝟙 _) ≫ difference θ adj (θ.app L) = 0 := by
    have : defect θ (θ.app L) (𝟙 (M.obj L)) = 0 := by simp [defect]
    rw [homEquiv_comp_difference, this]
    exact adj.homAddEquiv_zero _ _
  obtain ⟨g, hg⟩ : ∃ g : L ⟶ K, adj.homEquiv L _ (𝟙 _) = g ≫ adj.homEquiv _ _ f :=
    Triangle.coyoneda_exact₂ _ hT _ h₀
  have hg' : M.map g ≫ f = 𝟙 _ := (adj.homEquiv _ _).injective (by
    rw [adj.homEquiv_naturality_left, ← hg])
  have : IsIso (M.map g) := IsIso.of_isIso_fac_right hg'
  have : IsIso g := isIso_of_reflects_iso g M
  let e : L ≅ K := asIso g
  have he : (shiftFunctor T (1 : ℤ)).map e.inv ≫ e.hom⟦1⟧' = 𝟙 _ := by
    simp [← Functor.map_comp]
  exact ⟨δ ≫ (shiftFunctor T (1 : ℤ)).map e.inv, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e (Iso.refl _) (Iso.refl _) ((Category.comp_id _).trans hg)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
        ((Category.assoc _ _ _).trans ((congrArg (δ ≫ ·) he).trans
          ((Category.comp_id _).trans (Category.id_comp _).symm))))⟩

section Maps

variable [M.ReflectsIsomorphisms] {K L : T} (h : IsIso
  (biprod.lift (adj.counit.app (M.obj L)) (M.map (difference θ adj (θ.app L)))))

include adj h

/-- A map that commutes with the transitions comes from a map of towers. -/
theorem exists_map_eq {f : M.obj K ⟶ M.obj L} (hf : defect θ (θ.app L) f = 0) :
    ∃ g, M.map g = f := by
  obtain ⟨δ, hT⟩ := homEquiv_id_distTriang θ adj L h
  obtain ⟨g, hg⟩ : ∃ g : K ⟶ L, adj.homEquiv _ _ f = g ≫ adj.homEquiv L _ (𝟙 _) :=
    Triangle.coyoneda_exact₂ _ hT (adj.homEquiv _ _ f)
      ((homEquiv_comp_difference θ adj _ f).trans (by rw [hf]; exact adj.homAddEquiv_zero _ _))
  exact ⟨g, (adj.homEquiv _ _).injective (by
    rw [hg, ← adj.homEquiv_naturality_left, Category.comp_id])⟩

/-- The maps of towers that vanish. -/
theorem exists_addMonoidHom : ∃ d : (M.obj (K⟦(1 : ℤ)⟧) ⟶ s.obj (M.obj L)) →+ (K ⟶ L),
    (∀ y, d y = 0 ↔ ∃ x, defect θ (θ.app L) x = y) ∧ ∀ g, M.map g = 0 ↔ ∃ y, d y = g := by
  obtain ⟨δ, hT⟩ := homEquiv_id_distTriang θ adj L h
  let d (y : M.obj (K⟦(1 : ℤ)⟧) ⟶ s.obj (M.obj L)) : K ⟶ L :=
    (shiftFunctor T (1 : ℤ)).preimage (adj.homEquiv _ _ y ≫ δ)
  have hd (y) : (d y)⟦(1 : ℤ)⟧' = adj.homEquiv _ _ y ≫ δ := Functor.map_preimage _ _
  refine ⟨AddMonoidHom.mk' d fun x y ↦ (shiftFunctor T (1 : ℤ)).map_injective ?_, fun y ↦ ?_,
    fun g ↦ ?_⟩
  · rw [Functor.map_add, hd, hd, hd, ← Preadditive.add_comp]
    exact congrArg (· ≫ δ) (adj.homAddEquiv_add _ _ _ _)
  · rw [AddMonoidHom.mk'_apply, ← (shiftFunctor T (1 : ℤ)).map_eq_zero_iff, hd]
    refine ⟨fun h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₃ _ hT _ h
      obtain ⟨x, rfl⟩ := (adj.homEquiv _ _).surjective x
      exact ⟨x, (adj.homEquiv _ _).injective ((homEquiv_comp_difference θ adj _ x).symm.trans
        hx.symm)⟩
    · rw [← hx, ← homEquiv_comp_difference, Category.assoc]
      exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₂₃ _ hT)).trans comp_zero
  · have h₀ : M.map g = 0 ↔ g ≫ adj.homEquiv L _ (𝟙 _) = 0 := by
      rw [← adj.homEquiv_naturality_left, Category.comp_id]
      exact ((adj.homAddEquiv _ _).map_eq_zero_iff).symm
    refine h₀.trans ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₁ _ hT ((shiftFunctor T (1 : ℤ)).map g)
        ((Functor.map_comp _ _ _).symm.trans ((congrArg _ h).trans (Functor.map_zero _ _ _)))
      obtain ⟨y, rfl⟩ := (adj.homEquiv _ _).surjective y
      exact ⟨y, (shiftFunctor T (1 : ℤ)).map_injective ((hd y).trans hy.symm)⟩
    · rintro ⟨y, rfl⟩
      refine (shiftFunctor T (1 : ℤ)).map_injective ?_
      rw [Functor.map_comp, AddMonoidHom.mk'_apply, hd, Category.assoc, Functor.map_zero]
      exact (congrArg (_ ≫ ·) (comp_distTriang_mor_zero₃₁ _ hT)).trans comp_zero

end Maps

end Triangles

end Supplements.Towers
