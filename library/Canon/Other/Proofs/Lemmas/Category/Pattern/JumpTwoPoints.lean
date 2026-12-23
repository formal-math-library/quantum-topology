import Canon.Other.Proofs.Lemmas.Category.Pattern.Algebra
import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpExchange

/-!
# Jumps of two objects at every pair of objects

The commutation of two jumps at objects with duals extends to all objects: with the copies of the
coend algebra exchanged by the crossings of a pattern, two jumps round any two handles, or round one
handle, agree in either order, whether an object is in front of the other being read off from the
places of the ends of the handles.

## Main results

* `Canon.CoendAlgebra.jumpIso_two_points`: two different handles.
* `Canon.CoendAlgebra.jumpIso_two_points_same`: one handle, entered at the lower end in one order
  and left at the upper end in the other.
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {a : Mon C}

section

variable [IsLocallyFinitelyPresentable.{v} C] [BraidedCategory C]
  [∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)]

/-- Maps out of the free module on a product agree if they agree on compact objects in both
factors. -/
theorem freeModule_tensor_hom_ext {x y : C} {Z : (actionMonad a C).Algebra}
    {φ ψ : (freeModule a).obj (x ⊗ y) ⟶ Z}
    (h : ∀ ⦃x' y' : C⦄ (f : x' ⟶ x) (f' : y' ⟶ y),
      IsFinitelyPresentable.{v} x' → IsFinitelyPresentable.{v} y' →
        (freeModule a).map (f ⊗ₘ f') ≫ φ = (freeModule a).map (f ⊗ₘ f') ≫ ψ) : φ = ψ := by
  have : PreservesColimitsOfSize.{v, v} (freeModule a) :=
    (freeModuleAdjunction a).leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{v, v} (tensorRight y) :=
    preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight y)
  let j := smallCompacts (C := C)
  refine (isColimitOfPreserves (tensorRight y ⋙ freeModule a) (j.denseAt x)).hom_ext fun f => ?_
  have hf : ((Functor.LeftExtension.mk (𝟭 C) j.rightUnitor.inv).coconeAt x).ι.app f = f.hom :=
    Category.id_comp f.hom
  simp only [Functor.mapCocone_ι_app, hf]
  refine (isColimitOfPreserves (tensorLeft (j.obj f.left) ⋙ freeModule a)
    (j.denseAt y)).hom_ext fun f' => ?_
  have hf' : ((Functor.LeftExtension.mk (𝟭 C) j.rightUnitor.inv).coconeAt y).ι.app f' = f'.hom :=
    Category.id_comp f'.hom
  simp only [Functor.mapCocone_ι_app, hf']
  show (freeModule a).map (j.obj f.left ◁ f'.hom) ≫ (freeModule a).map (f.hom ▷ y) ≫ φ =
    (freeModule a).map (j.obj f.left ◁ f'.hom) ≫ (freeModule a).map (f.hom ▷ y) ≫ ψ
  rw [← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← tensorHom_def']
  exact h f.hom f'.hom (isFinitelyPresentable_smallCompacts _)
    (isFinitelyPresentable_smallCompacts _)

end

/-- A natural family of maps of free modules tensored from the right is natural in both
objects. -/
theorem freeModuleTensorMap_app_natural (J : freeModule a ⟶ freeModule a) {x x' y y' : C}
    (f : x' ⟶ x) (f' : y' ⟶ y) :
    (freeModule a).map (f ⊗ₘ f') ≫ freeModuleTensorMap a (J.app x) y =
      freeModuleTensorMap a (J.app x') y' ≫ (freeModule a).map (f ⊗ₘ f') := by
  rw [tensorHom_def, Functor.map_comp, Category.assoc, ← freeModuleTensorMap_naturality,
    ← freeModuleTensorMap_map, ← Category.assoc, ← freeModuleTensorMap_comp, J.naturality,
    freeModuleTensorMap_comp, Category.assoc]

/-- An equation between two composites of jumps, read from the second object. -/
theorem comp_eq_comp_swap {D : Type*} [Category D] {X Y : D} {A : X ⟶ X} {B : Y ⟶ Y}
    {c₀ c₁ c₂ c₃ : X ≅ Y} (h : B ≫ c₂.inv ≫ A = c₀.inv ≫ A ≫ c₁.hom ≫ B ≫ c₃.inv) :
    A ≫ c₁.hom ≫ B = c₀.hom ≫ B ≫ c₂.inv ≫ A ≫ c₃.hom := by
  rw [reassoc_of% h]
  simp

namespace CoendAlgebra

variable [BraidedCategory C] {F : CoendAlgebra C} {n : ℕ} {P : GluingPattern n}
  {e : Fin n → (F.toMon ⟶ a)}
  (he : ∀ i j, i < j → ∃ X, P.IsCrossing F i j X ∧
    ((e j).hom ⊗ₘ (e i).hom) ≫ μ[a.X] = X ≫ ((e i).hom ⊗ₘ (e j).hom) ≫ μ[a.X])

include he

theorem exchange_of_isUnlinked {p q : Fin n} (h : P.IsUnlinked p q) :
    ((e q).hom ⊗ₘ (e p).hom) ≫ μ[a.X] =
      (β_ F.pt F.pt).hom ≫ ((e p).hom ⊗ₘ (e q).hom) ≫ μ[a.X] := by
  have := P.lt p
  have := P.lt q
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · obtain ⟨X, hX, hXe⟩ := he p q hpq
    rcases hX with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, rfl⟩ | ⟨h', -⟩
    all_goals first
      | exact hXe
      | (simp only [GluingPattern.IsLinked, GluingPattern.IsNested, GluingPattern.IsUnlinked,
          GluingPattern.fst, GluingPattern.snd] at h h'; omega)
  · simp only [GluingPattern.IsUnlinked, GluingPattern.fst, GluingPattern.snd] at h; omega
  · obtain ⟨X, hX, hXe⟩ := he q p hpq
    rcases hX with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, rfl⟩
    all_goals first
      | exact ((Iso.eq_inv_comp _).1 hXe).symm
      | (simp only [GluingPattern.IsLinked, GluingPattern.IsNested, GluingPattern.IsUnlinked,
          GluingPattern.fst, GluingPattern.snd] at h h'; omega)

theorem exchange_of_isNested {p q : Fin n} (h : P.IsNested p q) :
    ∃ N, IsNestedCrossing F N ∧
      ((e q).hom ⊗ₘ (e p).hom) ≫ μ[a.X] = N.hom ≫ ((e p).hom ⊗ₘ (e q).hom) ≫ μ[a.X] := by
  have := P.lt p
  have := P.lt q
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · obtain ⟨X, hX, hXe⟩ := he p q hpq
    rcases hX with ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, N, hN, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact ⟨N, hN, hXe⟩
      | (simp only [GluingPattern.IsLinked, GluingPattern.IsNested, GluingPattern.IsUnlinked,
          GluingPattern.fst, GluingPattern.snd] at h h'; omega)
  · simp only [GluingPattern.IsNested, GluingPattern.fst, GluingPattern.snd] at h; omega
  · obtain ⟨X, hX, hXe⟩ := he q p hpq
    rcases hX with ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨-, N, hN, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact ⟨N, hN, ((Iso.eq_inv_comp _).1 hXe).symm⟩
      | (simp only [GluingPattern.IsLinked, GluingPattern.IsNested, GluingPattern.IsUnlinked,
          GluingPattern.fst, GluingPattern.snd] at h h'; omega)

theorem exchange_of_isLinked {p q : Fin n} (h : P.IsLinked p q) :
    ∃ L, IsLinkedCrossing F L ∧
      ((e q).hom ⊗ₘ (e p).hom) ≫ μ[a.X] = L.hom ≫ ((e p).hom ⊗ₘ (e q).hom) ≫ μ[a.X] := by
  have := P.lt p
  have := P.lt q
  rcases lt_trichotomy p q with hpq | rfl | hpq
  · obtain ⟨X, hX, hXe⟩ := he p q hpq
    rcases hX with ⟨-, L, hL, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact ⟨L, hL, hXe⟩
      | (simp only [GluingPattern.IsLinked, GluingPattern.IsNested, GluingPattern.IsUnlinked,
          GluingPattern.fst, GluingPattern.snd] at h h'; omega)
  · simp only [GluingPattern.IsLinked, GluingPattern.fst, GluingPattern.snd] at h; omega
  · obtain ⟨X, hX, hXe⟩ := he q p hpq
    rcases hX with ⟨h', -⟩ | ⟨-, L, hL, rfl⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩ | ⟨h', -⟩
    all_goals first
      | exact ⟨L, hL, ((Iso.eq_inv_comp _).1 hXe).symm⟩
      | (simp only [GluingPattern.IsLinked, GluingPattern.IsNested, GluingPattern.IsUnlinked,
          GluingPattern.fst, GluingPattern.snd] at h h'; omega)

/-- Two jumps agree in either order when the first handle starts first. -/
theorem freeJump_two_points_of_lt {p q : Fin n} (h : P.fst p < P.fst q) (V x W y : C)
    [ExactPairing V x] [ExactPairing W y] :
    freeModuleTensorMap a (freeJump (e p) V x) y ≫
        (freeModule a).map (passToFront (P.snd p < P.fst q) x y).hom ≫
          freeModuleTensorMap a (freeJump (e q) W y) x =
      (freeModule a).map (passToFront (P.fst p < P.fst q) x y).hom ≫
        freeModuleTensorMap a (freeJump (e q) W y) x ≫
          (freeModule a).map (passToFront (P.fst p < P.snd q) x y).inv ≫
            freeModuleTensorMap a (freeJump (e p) V x) y ≫
              (freeModule a).map (passToFront (P.snd p < P.snd q) x y).hom := by
  have := P.lt p
  have := P.lt q
  have h₂ : P.fst p < P.snd q := h.trans (P.lt q)
  rw [passToFront_pos h, passToFront_pos h₂]
  by_cases hu : P.snd p < P.fst q
  · rw [passToFront_pos hu, passToFront_pos (hu.trans (P.lt q))]
    exact freeJump_unlinked (exchange_of_isUnlinked he hu)
  · have hne : P.snd p ≠ P.fst q := fun e => absurd (P.place.injective e) (by simp)
    have hne' : P.snd p ≠ P.snd q := fun e => by
      obtain rfl : p = q := congrArg Prod.fst (P.place.injective e)
      exact lt_irrefl _ h
    have hu' : P.fst q < P.snd p := lt_of_le_of_ne (not_lt.1 hu) hne.symm
    rw [passToFront_neg hu]
    by_cases hs : P.snd p < P.snd q
    · rw [passToFront_pos hs]
      obtain ⟨L, hL, hLe⟩ := exchange_of_isLinked he (⟨h, hu', hs⟩ : P.IsLinked p q)
      exact freeJump_linked hL hLe
    · rw [passToFront_neg hs]
      obtain ⟨N, hN, hNe⟩ := exchange_of_isNested he
        (⟨h, lt_of_le_of_ne (not_lt.1 hs) hne'.symm⟩ : P.IsNested p q)
      exact freeJump_nested hN hNe

/-- Two jumps round different handles agree in either order, at objects with left duals. -/
theorem freeJump_two_points {p q : Fin n} (hpq : p ≠ q) (V x W y : C)
    [ExactPairing V x] [ExactPairing W y] :
    freeModuleTensorMap a (freeJump (e p) V x) y ≫
        (freeModule a).map (passToFront (P.snd p < P.fst q) x y).hom ≫
          freeModuleTensorMap a (freeJump (e q) W y) x =
      (freeModule a).map (passToFront (P.fst p < P.fst q) x y).hom ≫
        freeModuleTensorMap a (freeJump (e q) W y) x ≫
          (freeModule a).map (passToFront (P.fst p < P.snd q) x y).inv ≫
            freeModuleTensorMap a (freeJump (e p) V x) y ≫
              (freeModule a).map (passToFront (P.snd p < P.snd q) x y).hom := by
  have hne : ∀ {b b' : Bool}, P.place (p, b) ≠ P.place (q, b') := fun e =>
    hpq (congrArg Prod.fst (P.place.injective e))
  rcases lt_or_gt_of_ne (hne (b := false) (b' := false)) with h | h
  · exact freeJump_two_points_of_lt he h V x W y
  have hs : ∀ {s t : Prop} [Decidable s] [Decidable t], (s ↔ ¬t) →
      passToFront s y x = (passToFront t x y).symm := fun {s t} _ _ hst => by
    by_cases ht : t
    · rw [passToFront_pos ht, passToFront_neg fun hs => hst.1 hs ht, Iso.symm_symm_eq]
    · rw [passToFront_neg ht, passToFront_pos (hst.2 ht)]
  have hnot : ∀ b b', P.place (q, b) < P.place (p, b') ↔ ¬P.place (p, b') < P.place (q, b) :=
    fun b b' => ⟨not_lt_of_gt, fun hlt => lt_of_le_of_ne (not_lt.1 hlt) hne.symm⟩
  have key := freeJump_two_points_of_lt he h W y V x
  rw [hs (hnot true false), hs (hnot false false), hs (hnot false true), hs (hnot true true)]
    at key
  exact comp_eq_comp_swap (c₀ := (freeModule a).mapIso (passToFront (P.fst p < P.fst q) x y))
    (c₁ := (freeModule a).mapIso (passToFront (P.snd p < P.fst q) x y))
    (c₂ := (freeModule a).mapIso (passToFront (P.fst p < P.snd q) x y))
    (c₃ := (freeModule a).mapIso (passToFront (P.snd p < P.snd q) x y)) key

variable [IsLocallyFinitelyPresentable.{v} C]
  [∀ X : C, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  (hd : ∀ x : C, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))

/-- Two jumps round different handles agree in either order. -/
theorem jumpIso_two_points {p q : Fin n} (hpq : p ≠ q) (x y : C) :
    freeModuleTensorMap a ((jumpIso (e p) hd).hom.app x) y ≫
        (freeModule a).map (passToFront (P.snd p < P.fst q) x y).hom ≫
          freeModuleTensorMap a ((jumpIso (e q) hd).hom.app y) x =
      (freeModule a).map (passToFront (P.fst p < P.fst q) x y).hom ≫
        freeModuleTensorMap a ((jumpIso (e q) hd).hom.app y) x ≫
          (freeModule a).map (passToFront (P.fst p < P.snd q) x y).inv ≫
            freeModuleTensorMap a ((jumpIso (e p) hd).hom.app x) y ≫
              (freeModule a).map (passToFront (P.snd p < P.snd q) x y).hom := by
  refine freeModule_tensor_hom_ext fun x' y' f f' hx hy => ?_
  obtain ⟨dx⟩ := hd x' hx
  obtain ⟨dy⟩ := hd y' hy
  have e' := freeJump_two_points he hpq (ᘁx') x' (ᘁy') y'
  rw [reassoc_of% freeModuleTensorMap_app_natural _ f f', ← Functor.map_comp_assoc,
    passToFront_hom_natural, Functor.map_comp_assoc, freeModuleTensorMap_app_natural _ f' f,
    ← Functor.map_comp_assoc (f := f ⊗ₘ f'), passToFront_hom_natural, Functor.map_comp_assoc,
    reassoc_of% freeModuleTensorMap_app_natural _ f' f, ← Functor.map_comp_assoc (f := f' ⊗ₘ f),
    passToFront_inv_natural, Functor.map_comp_assoc,
    reassoc_of% freeModuleTensorMap_app_natural _ f f', ← Functor.map_comp,
    passToFront_hom_natural, Functor.map_comp,
    jumpIso_app (e p) hd (ᘁx') x', jumpIso_app (e q) hd (ᘁy') y', reassoc_of% e']

omit he in
/-- Two jumps round one handle agree in either order: the object behind at the lower end is in front
at the upper end. -/
theorem jumpIso_two_points_same (p : Fin n) (x y : C) :
    freeModuleTensorMap a ((jumpIso (e p) hd).hom.app x) y ≫
        (freeModule a).map (passToFront False x y).hom ≫
          freeModuleTensorMap a ((jumpIso (e p) hd).hom.app y) x =
      (freeModule a).map (passToFront False x y).hom ≫
        freeModuleTensorMap a ((jumpIso (e p) hd).hom.app y) x ≫
          (freeModule a).map (passToFront True x y).inv ≫
            freeModuleTensorMap a ((jumpIso (e p) hd).hom.app x) y ≫
              (freeModule a).map (passToFront True x y).hom := by
  refine freeModule_tensor_hom_ext fun x' y' f f' hx hy => ?_
  obtain ⟨dx⟩ := hd x' hx
  obtain ⟨dy⟩ := hd y' hy
  have e' : freeModuleTensorMap a (freeJump (e p) (ᘁx') x') y' ≫
      (freeModule a).map (passToFront False x' y').hom ≫
        freeModuleTensorMap a (freeJump (e p) (ᘁy') y') x' =
      (freeModule a).map (passToFront False x' y').hom ≫
        freeModuleTensorMap a (freeJump (e p) (ᘁy') y') x' ≫
          (freeModule a).map (passToFront True x' y').inv ≫
            freeModuleTensorMap a (freeJump (e p) (ᘁx') x') y' ≫
              (freeModule a).map (passToFront True x' y').hom := by
    rw [passToFront_neg not_false, passToFront_pos trivial]
    exact freeJump_same (e p) _ _ _ _
  rw [reassoc_of% freeModuleTensorMap_app_natural _ f f', ← Functor.map_comp_assoc,
    passToFront_hom_natural, Functor.map_comp_assoc, freeModuleTensorMap_app_natural _ f' f,
    ← Functor.map_comp_assoc (f := f ⊗ₘ f'), passToFront_hom_natural, Functor.map_comp_assoc,
    reassoc_of% freeModuleTensorMap_app_natural _ f' f, ← Functor.map_comp_assoc (f := f' ⊗ₘ f),
    passToFront_inv_natural, Functor.map_comp_assoc,
    reassoc_of% freeModuleTensorMap_app_natural _ f f', ← Functor.map_comp,
    passToFront_hom_natural, Functor.map_comp,
    jumpIso_app (e p) hd (ᘁx') x', jumpIso_app (e p) hd (ᘁy') y', reassoc_of% e']

end CoendAlgebra

end Canon

end
