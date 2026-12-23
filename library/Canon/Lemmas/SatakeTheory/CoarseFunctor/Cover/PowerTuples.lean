import Canon.Lemmas.CategoryTheory.Monoidal.PlacedMaps
import Canon.Lemmas.CategoryTheory.Monoidal.TensorTuple
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.PlacedPowers

/-!
# Exterior powers as images of tensor products

Let symmetric monoidal categories with pullback functors be given over the objects of a category.
The exterior power of an object over `T` along a tuple of morphisms `A ⟶ T` is the tensor product of
the pullbacks.  If these map to the images of the objects of a tuple under a braided functor, then
the exterior power maps to the image of the tensor product of the tuple, and the permutations of its
factors come from maps between tensor products of the tuple.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.powTuple`: exterior powers as tensor products.
* `SatakeTheory.CoarseFunctor.powImage`: the map to the image of a tensor product, with
  `SatakeTheory.CoarseFunctor.map_powImage`.
* `SatakeTheory.CoarseFunctor.comesFromTuple_permPow`: permutations of the factors.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory MonoidalCategory BraidRep CategoryTheory.GradedSystem Functor.LaxMonoidal
  Functor.OplaxMonoidal Functor.Monoidal

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] Hom.monoid Hom.commMonoid

variable {S : Type u₁} [Category.{v₁} S] {𝒜 : S → Type u₂} [∀ A, Category.{v₂} (𝒜 A)]
  [∀ A, MonoidalCategory (𝒜 A)] [∀ A, SymmetricCategory (𝒜 A)] {F : TensorPullback 𝒜}
  {U T A B : S} {d : T ⟶ U} {c : 𝒜 T} [CartesianMonoidalCategory S] [MonObj U]

variable (F d c) in
/-- Exterior powers are tensor products of tuples. -/
def powTuple : (n : ℕ) → (p : Fin n → (A ⟶ T)) →
    ((tensorPow (placed F d c) n).obj (powIndex F d c n p) ≅
      tensorTuple fun j => (F.map (p j)).obj c)
  | 0, _ => Iso.refl _
  | n + 1, p => whiskerLeftIso ((F.map (p 0)).obj c) (powTuple n fun j => p j.succ)

/-- The pullback of an exterior power is the exterior power of the pullbacks. -/
theorem map_powTuple (s : B ⟶ A) {n : ℕ} {p : Fin n → (A ⟶ T)} {q : Fin n → (B ⟶ T)}
    (h : ∀ j, s ≫ p j = q j) (h' : (tensorPow (placed F d c) n).restrict s (powIndex F d c n p) =
      powIndex F d c n q) :
    ((tensorPow (placed F d c) n).iso s h').hom ≫ (powTuple F d c n q).hom ≫
        tupleMap (F.map s) (fun j => (F.comp (h j)).inv.app c) =
      (F.map s).map (powTuple F d c n p).hom := by
  induction n with
  | zero =>
    change η (F.map s) ≫ 𝟙 _ ≫ ε (F.map s) = (F.map s).map (𝟙 _)
    simp
  | succ n ih =>
    have e {X Y Y' : 𝒜 A} {W V V' : 𝒜 B} (a : (F.map s).obj X ≅ W)
        (b : (F.map s).obj Y ⟶ V) (b' : V ⟶ V') (b'' : V' ⟶ (F.map s).obj Y') (f : Y ⟶ Y')
        (hb : b ≫ b' ≫ b'' = (F.map s).map f) : (δ (F.map s) X Y ≫ (a.hom ⊗ₘ b)) ≫ W ◁ b' ≫
          (a.inv ⊗ₘ b'') ≫ μ (F.map s) X Y' = (F.map s).map (X ◁ f) := by
      rw [← id_tensorHom, Category.assoc, tensorHom_comp_tensorHom_assoc,
        tensorHom_comp_tensorHom_assoc, Category.assoc b, hb, Category.comp_id, Iso.hom_inv_id,
        id_tensorHom, μ_natural_right, δ_μ_assoc]
    exact e ((F.comp (h 0)).app c) _ _ _ _ (ih (fun j => h j.succ) (congrArg Prod.snd h'))

variable {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] (Φ : C ⥤ 𝒜 A) {n : ℕ}

section Image

variable {p : Fin n → (A ⟶ T)} {X : Fin n → C} (k : ∀ j, (F.map (p j)).obj c ⟶ Φ.obj (X j))

variable (d) in
/-- The map from an exterior power to the image of a tensor product. -/
def powImage [Φ.LaxMonoidal] :
    (tensorPow (placed F d c) n).obj (powIndex F d c n p) ⟶ Φ.obj (tensorTuple X) :=
  (powTuple F d c n p).hom ≫ tupleMap Φ k

theorem isIso_powImage [Φ.Monoidal] (hk : ∀ j, IsIso (k j)) : IsIso (powImage d Φ k) :=
  have := isIso_tupleMap Φ k
  inferInstanceAs (IsIso ((powTuple F d c n p).hom ≫ tupleMap Φ k))

theorem map_powImage [Φ.LaxMonoidal] (s : B ⟶ A) {q : Fin n → (B ⟶ T)} (h : ∀ j, s ≫ p j = q j)
    (h' : (tensorPow (placed F d c) n).restrict s (powIndex F d c n p) = powIndex F d c n q)
    {Ψ : C ⥤ 𝒜 B} [Ψ.LaxMonoidal] (τ : Φ ⋙ F.map s ⟶ Ψ) [NatTrans.IsMonoidal τ] :
    (F.map s).map (powImage d Φ k) ≫ τ.app (tensorTuple X) =
      ((tensorPow (placed F d c) n).iso s h').hom ≫ powImage d Ψ fun j =>
        (F.comp (h j)).inv.app c ≫ (F.map s).map (k j) ≫ τ.app (X j) := by
  rw [powImage, Functor.map_comp, ← map_powTuple s h h', powImage, Category.assoc, Category.assoc,
    Category.assoc, ← Category.assoc (tupleMap _ _), tupleMap_map]
  exact congrArg (_ ≫ _ ≫ ·) ((tupleMap_app τ _).trans
    (congrArg _ (funext fun j => Category.assoc _ _ _)))

end Image

section Permutations

variable {I : Type*} (P : I → (A ⟶ T)) (X : I → C) (k : ∀ m, (F.map (P m)).obj c ⟶ Φ.obj (X m))

/-- A map of an exterior power comes from a map of tensor products of objects of `C`. -/
def ComesFromTuple [Φ.LaxMonoidal]
    (φ : tensorPow (placed F d c) n ⟶ tensorPow (placed F d c) n) (a a' : Fin n → I) : Prop :=
  ∃ (h : φ.index (powIndex F d c n fun j => P (a j)) = powIndex F d c n fun j => P (a' j))
    (g : tensorTuple (fun j => X (a j)) ⟶ tensorTuple fun j => X (a' j)),
    valueAt φ h ≫ powImage d Φ (fun j => k (a' j)) = powImage d Φ (fun j => k (a j)) ≫ Φ.map g

variable {Φ P X k}

theorem ComesFromTuple.comp [Φ.LaxMonoidal]
    {φ ψ : tensorPow (placed F d c) n ⟶ tensorPow (placed F d c) n} {a a' a'' : Fin n → I}
    (hφ : ComesFromTuple Φ P X k φ a a') (hψ : ComesFromTuple Φ P X k ψ a' a'') :
    ComesFromTuple Φ P X k (φ ≫ ψ) a a'' := by
  obtain ⟨h, g, hg⟩ := hφ
  obtain ⟨h', g', hg'⟩ := hψ
  refine ⟨(congrArg ψ.index h).trans h', g ≫ g', ?_⟩
  rw [valueAt_comp φ ψ h h', Category.assoc, hg', reassoc_of% hg, Functor.map_comp]

variable [BraidedCategory S] [IsCommMonObj U] [BraidedCategory C] [Φ.Braided]

theorem valueAt_braidFirst (Y Z : GradedSystem.{v₁} F U) (i i' : Y.index A) (j : Z.index A)
    (h : (braidFirst Y Z).hom.index (i, (i', j)) = (i', (i, j))) :
    valueAt (braidFirst Y Z).hom (i := (i, (i', j))) (j := (i', (i, j))) h =
      (α_ (Y.obj i) (Y.obj i') (Z.obj j)).inv ≫ (β_ (Y.obj i) (Y.obj i')).hom ▷ Z.obj j ≫
        (α_ (Y.obj i') (Y.obj i) (Z.obj j)).hom := by
  change ((𝟙 _ ≫ (α_ (Y.obj i) (Y.obj i') (Z.obj j)).inv) ≫
    ((β_ (Y.obj i) (Y.obj i')).hom ⊗ₘ 𝟙 (Z.obj j)) ≫
      (α_ (Y.obj i') (Y.obj i) (Z.obj j)).hom) ≫ 𝟙 _ = _
  simp

theorem comesFromTuple_gen (i : Fin n) {a a' : Fin (n + 1) → I}
    (ha : a' = a ∘ Equiv.swap i.castSucc i.succ) :
    ComesFromTuple Φ P X k (gen (placed F d c) n i).hom a a' := by
  have h : (gen (placed F d c) n i).hom.index (powIndex F d c (n + 1) fun j => P (a j)) =
      powIndex F d c (n + 1) fun j => P (a' j) := ha ▸ gen_powIndex i fun j => P (a j)
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    induction i using Fin.cases with
    | zero =>
      obtain rfl : a' = Fin.cons (a 1) (Fin.cons (a 0) fun j => a j.succ.succ) := by
        rw [ha]
        refine funext (Fin.cases ?_ (Fin.cases ?_ fun j => ?_))
        · exact congrArg a (Equiv.swap_apply_left _ _)
        · exact congrArg a (Equiv.swap_apply_right _ _)
        · exact congrArg a (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) fun h =>
            Fin.succ_ne_zero j (Fin.succ_injective _ h))
      refine ⟨h, (α_ (X (a 0)) (X (a 1)) (tensorTuple fun j => X (a j.succ.succ))).inv ≫
        (β_ (X (a 0)) (X (a 1))).hom ▷ _ ≫ (α_ (X (a 1)) (X (a 0)) _).hom, ?_⟩
      have h₁ {W W' V V' : 𝒜 A} {Y Y' Z : C} (k : W ⟶ Φ.obj Y) (k' : W' ⟶ Φ.obj Y') (t : V ⟶ V')
          (l : V' ⟶ Φ.obj Z) : W ◁ W' ◁ t ≫ (k ⊗ₘ (k' ⊗ₘ l) ≫ μ Φ Y' Z) ≫ μ Φ Y (Y' ⊗ Z) =
            (k ⊗ₘ (k' ⊗ₘ t ≫ l) ≫ μ Φ Y' Z) ≫ μ Φ Y (Y' ⊗ Z) := by
        rw [← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.id_comp]
      refine (congrArg₂ (· ≫ ·) (valueAt_braidFirst (placed F d c) (tensorPow (placed F d c) n)
        (P (a 0)) (P (a 1)) (powIndex F d c n fun j => P (a j.succ.succ)) h) (h₁ ..)).trans ?_
      exact (exchange_comp Φ _ _ _).trans (congrArg (· ≫ Φ.map _) (h₁ ..).symm)
    | succ i =>
      obtain ⟨b, rfl⟩ : ∃ b, a' = Fin.cons (a 0) b := by
        refine ⟨fun j => a' j.succ, funext (Fin.cases ?_ fun j => rfl)⟩
        rw [ha]
        exact congrArg a (Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero i.castSucc).symm
          (Fin.succ_ne_zero i.succ).symm)
      obtain ⟨h', g, hg⟩ := ih i (a := fun j => a j.succ) (a' := b) (funext fun j =>
        (congrFun ha j.succ).trans (congrArg a ((Fin.succ_injective _).swap_apply i.castSucc i.succ
          j))) (congrArg Prod.snd h)
      refine ⟨h, X (a 0) ◁ g, ?_⟩
      have h₁ {W V V' V'' V''' : 𝒜 A} {Y Z Z' : C} (k : W ⟶ Φ.obj Y) (v : V ⟶ V') (t : V' ⟶ V'')
          (l : V'' ⟶ Φ.obj Z') (t' : V ⟶ V''') (l' : V''' ⟶ Φ.obj Z) (g : Z ⟶ Z')
          (hg : v ≫ t ≫ l = (t' ≫ l') ≫ Φ.map g) : W ◁ v ≫ W ◁ t ≫ (k ⊗ₘ l) ≫ μ Φ Y Z' =
            (W ◁ t' ≫ (k ⊗ₘ l') ≫ μ Φ Y Z) ≫ Φ.map (Y ◁ g) := by
        rw [Category.assoc, Category.assoc, ← μ_natural_right, ← id_tensorHom, ← id_tensorHom,
          ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc,
          tensorHom_comp_tensorHom_assoc, Category.assoc v, hg]
        simp only [Category.id_comp, Category.comp_id]
      refine Eq.trans (congrArg (· ≫ _) ?_) (h₁ (k (a 0)) _ _ _ _ _ g hg)
      exact (valueAt_tensorHom (𝟙 (placed F d c)) (gen (placed F d c) n i).hom rfl h').trans
        ((congrArg (· ⊗ₘ _) (Category.comp_id _)).trans (id_tensorHom _ _))

/-- **Permutations of the factors** of an exterior power come from maps of tensor products. -/
theorem comesFromTuple_permPow (σ : Equiv.Perm (Fin n)) (a : Fin n → I) :
    ComesFromTuple Φ P X k (permPow (placed F d c) n σ).hom a (a ∘ σ.symm) := by
  have h1 (n : ℕ) (a : Fin n → I) :
      ComesFromTuple Φ P X k (permPow (placed F d c) n 1).hom a a := by
    rw [map_one]
    refine ⟨rfl, 𝟙 _, (congrArg (· ≫ _) (Category.comp_id _)).trans
      ((Category.id_comp _).trans ?_)⟩
    rw [Φ.map_id, Category.comp_id]
  cases n with
  | zero =>
    rw [Subsingleton.elim σ 1]
    exact h1 0 a
  | succ n =>
    induction σ using perm_induction generalizing a with
    | swap i =>
      rw [permPow_swap_castSucc]
      exact comesFromTuple_gen i rfl
    | one => exact h1 _ a
    | mul σ τ hσ hτ =>
      rw [map_mul]
      exact (hτ a).comp (hσ _)

end Permutations

end SatakeTheory.CoarseFunctor

end
