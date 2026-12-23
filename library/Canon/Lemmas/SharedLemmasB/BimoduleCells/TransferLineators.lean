/-
A cocontinuous functor commutes with an action when its restriction to compact objects does.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.ExtendLineators

/-!
# Actions and the restriction of a functor to compact objects

Let a cocontinuous functor `G : M ⥤ N` restrict, up to isomorphism, to a functor `F` between the
compact objects. When `F` commutes with the action of the compact objects of a monoidal category
`A`, the functor `G` commutes with the action of `A`, compatibly with the isomorphism.

* `SharedLemmasB.exists_leftLinear_of_iso`, `SharedLemmasB.exists_rightLinear_of_iso`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

namespace SharedLemmasB

variable {A M N : Type (u + 1)} [Category.{u} A] [Category.{u} M] [Category.{u} N]
  [MonoidalCategory A] [IsLocallyFinitelyPresentable.{u} A] [IsLocallyFinitelyPresentable.{u} M]
  [(ObjectProperty.isFinitelyPresentable.{u} A).IsMonoidal]
  [∀ a : A, PreservesColimitsOfSize.{u, u} (tensorLeft a)]
  [∀ a : A, PreservesColimitsOfSize.{u, u} (tensorRight a)] (G : M ⥤ N)
  [PreservesColimitsOfSize.{u, u} G]

section Left

variable [MonoidalLeftAction A M] [MonoidalLeftAction A N]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalLeftAction.curriedAction A M).obj a)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} ((MonoidalLeftAction.curriedAction A M).flip.obj m)]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalLeftAction.curriedAction A N).obj a)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} ((MonoidalLeftAction.curriedAction A N).flip.obj n)]
  (hM : ∀ (a : A) (m : M), IsFinitelyPresentable.{u} a → IsFinitelyPresentable.{u} m →
    IsFinitelyPresentable.{u} (a ⊙ₗ m))
  (hN : ∀ (a : A) (n : N), IsFinitelyPresentable.{u} a → IsFinitelyPresentable.{u} n →
    IsFinitelyPresentable.{u} (a ⊙ₗ n))

/-- A cocontinuous functor commutes with a left action when its restriction to compact objects
does. -/
theorem exists_leftLinear_of_iso (F : Compact M ⥤ Compact N)
    (hF : letI := compactLeftAction hM; letI := compactLeftAction hN; F.LeftLinear (Compact A))
    (e : compactι M ⋙ G ≅ F ⋙ compactι N) :
    letI := compactLeftAction hM
    letI := compactLeftAction hN
    ∃ _ : G.LeftLinear A, ∀ (a : Compact A) (m : Compact M),
      δₗ G a.obj m.obj ≫ (a.obj ⊴ₗ e.hom.app m) = e.hom.app (a ⊙ₗ m) ≫ (δₗ F a m).hom := by
  let := compactLeftAction hM
  let := compactLeftAction hN
  let e' (m : Compact M) : G.obj m.obj ≅ (F.obj m).obj := e.app m
  let δ (a : Compact A) (m : Compact M) : (F.obj (a ⊙ₗ m)).obj ≅ a.obj ⊙ₗ (F.obj m).obj :=
    (compactι N).mapIso (Functor.LeftLinear.μₗIso F a m).symm
  have hδ (a : Compact A) (m : Compact M) : (δ a m).hom = (δₗ F a m).hom := rfl
  let ε (a : Compact A) (m : Compact M) : G.obj (a.obj ⊙ₗ m.obj) ≅ a.obj ⊙ₗ G.obj m.obj :=
    e' (a ⊙ₗ m) ≪≫ δ a m ≪≫ ((MonoidalLeftAction.curriedAction A N).obj a.obj).mapIso (e' m).symm
  have hε (a : Compact A) (m : Compact M) : (ε a m).hom =
      (e' (a ⊙ₗ m)).hom ≫ (δ a m).hom ≫ a.obj ⊴ₗ (e' m).inv := rfl
  have ne {m m' : Compact M} (f : m ⟶ m') :
      G.map f.hom ≫ (e' m').hom = (e' m).hom ≫ (F.map f).hom :=
    e.hom.naturality f
  have nei {m m' : Compact M} (f : m ⟶ m') :
      (e' m).inv ≫ G.map f.hom = (F.map f).hom ≫ (e' m').inv :=
    (e.inv.naturality f).symm
  obtain ⟨L, hL⟩ := exists_leftLinear G hM ε
    (fun {a a'} f m => by
      have h : (F.map (f ⊵ₗ m)).hom ≫ (δ a' m).hom = (δ a m).hom ≫ f.hom ⊵ₗ (F.obj m).obj :=
        congrArg (·.hom) (δₗ_naturality_left F f m)
      have h' : G.map (f.hom ⊵ₗ m.obj) ≫ (e' (a' ⊙ₗ m)).hom =
        (e' (a ⊙ₗ m)).hom ≫ (F.map (f ⊵ₗ m)).hom := ne (f ⊵ₗ m)
      rw [hε, hε, reassoc_of% h', reassoc_of% h, Category.assoc, Category.assoc,
        MonoidalLeftAction.action_exchange])
    (fun a {m m'} f => by
      have h : (F.map (a ⊴ₗ f)).hom ≫ (δ a m').hom = (δ a m).hom ≫ a.obj ⊴ₗ (F.map f).hom :=
        congrArg (·.hom) (δₗ_naturality_right F a f)
      have h' : G.map (a.obj ⊴ₗ f.hom) ≫ (e' (a ⊙ₗ m')).hom =
        (e' (a ⊙ₗ m)).hom ≫ (F.map (a ⊴ₗ f)).hom := ne (a ⊴ₗ f)
      rw [hε, hε, reassoc_of% h', reassoc_of% h, Category.assoc, Category.assoc,
        ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp, nei])
    (fun a a' m => by
      have h : (δ (a ⊗ a') m).hom ≫ (αₗ a.obj a'.obj (F.obj m).obj).hom =
          (F.map (αₗ a a' m).hom).hom ≫ (δ a (a' ⊙ₗ m)).hom ≫ a.obj ⊴ₗ (δ a' m).hom :=
        congrArg (·.hom) (δₗ_associativity F a a' m)
      have h' : G.map (αₗ a.obj a'.obj m.obj).hom ≫ (e' (a ⊙ₗ a' ⊙ₗ m)).hom =
          (e' ((a ⊗ a') ⊙ₗ m)).hom ≫ (F.map (αₗ a a' m).hom).hom := ne (αₗ a a' m).hom
      have h'' : (a.obj ⊗ a'.obj) ⊴ₗ (e' m).inv ≫ (αₗ a.obj a'.obj (G.obj m.obj)).hom =
          (αₗ a.obj a'.obj (F.obj m).obj).hom ≫ a.obj ⊴ₗ a'.obj ⊴ₗ (e' m).inv := by simp
      change ((e' ((a ⊗ a') ⊙ₗ m)).hom ≫ (δ (a ⊗ a') m).hom ≫ (a.obj ⊗ a'.obj) ⊴ₗ (e' m).inv) ≫ _ =
        _ ≫ (ε a (a' ⊙ₗ m)).hom ≫ _
      rw [hε, hε, Category.assoc, Category.assoc, h'', reassoc_of% h, ← reassoc_of% h']
      simp)
    (fun m => by
      have h : (δ (𝟙_ (Compact A)) m).hom ≫ (λₗ (F.obj m).obj).hom =
          (F.map (λₗ[Compact A] m).hom).hom :=
        congrArg (·.hom) (δₗ_unitality_hom (C := Compact A) F m)
      have h' : G.map (λₗ m.obj).hom ≫ (e' m).hom =
          (e' (𝟙_ (Compact A) ⊙ₗ m)).hom ≫ (F.map (λₗ[Compact A] m).hom).hom :=
        ne (λₗ[Compact A] m).hom
      change ((e' (𝟙_ (Compact A) ⊙ₗ m)).hom ≫ (δ (𝟙_ (Compact A)) m).hom ≫
        𝟙_ A ⊴ₗ (e' m).inv) ≫ _ = _
      rw [Category.assoc, Category.assoc, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
        reassoc_of% h, ← reassoc_of% h', Iso.hom_inv_id, Category.comp_id])
  refine ⟨L, fun a m => ?_⟩
  rw [hL, hε]
  change _ ≫ a.obj ⊴ₗ (e' m).hom = _
  rw [Category.assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, Iso.inv_hom_id,
    MonoidalLeftAction.actionHomRight_id, Category.comp_id]
  rfl

end Left

section Right

variable [MonoidalRightAction A M] [MonoidalRightAction A N]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A M).obj a)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A M).flip.obj m)]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A N).obj a)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A N).flip.obj n)]
  (hM : ∀ (m : M) (a : A), IsFinitelyPresentable.{u} m → IsFinitelyPresentable.{u} a →
    IsFinitelyPresentable.{u} (m ⊙ᵣ a))
  (hN : ∀ (n : N) (a : A), IsFinitelyPresentable.{u} n → IsFinitelyPresentable.{u} a →
    IsFinitelyPresentable.{u} (n ⊙ᵣ a))

/-- A cocontinuous functor commutes with a right action when its restriction to compact objects
does. -/
theorem exists_rightLinear_of_iso (F : Compact M ⥤ Compact N)
    (hF : letI := compactRightAction hM; letI := compactRightAction hN; F.RightLinear (Compact A))
    (e : compactι M ⋙ G ≅ F ⋙ compactι N) :
    letI := compactRightAction hM
    letI := compactRightAction hN
    ∃ _ : G.RightLinear A, ∀ (m : Compact M) (a : Compact A),
      δᵣ G m.obj a.obj ≫ (e.hom.app m ⊵ᵣ a.obj) = e.hom.app (m ⊙ᵣ a) ≫ (δᵣ F m a).hom := by
  let := compactRightAction hM
  let := compactRightAction hN
  let e' (m : Compact M) : G.obj m.obj ≅ (F.obj m).obj := e.app m
  let δ (m : Compact M) (a : Compact A) : (F.obj (m ⊙ᵣ a)).obj ≅ (F.obj m).obj ⊙ᵣ a.obj :=
    (compactι N).mapIso (Functor.RightLinear.μᵣIso F m a).symm
  let ε (m : Compact M) (a : Compact A) : G.obj (m.obj ⊙ᵣ a.obj) ≅ G.obj m.obj ⊙ᵣ a.obj :=
    e' (m ⊙ᵣ a) ≪≫ δ m a ≪≫ ((MonoidalRightAction.curriedAction A N).obj a.obj).mapIso (e' m).symm
  have hε (m : Compact M) (a : Compact A) : (ε m a).hom =
      (e' (m ⊙ᵣ a)).hom ≫ (δ m a).hom ≫ (e' m).inv ⊵ᵣ a.obj := rfl
  have ne {m m' : Compact M} (f : m ⟶ m') :
      G.map f.hom ≫ (e' m').hom = (e' m).hom ≫ (F.map f).hom :=
    e.hom.naturality f
  have nei {m m' : Compact M} (f : m ⟶ m') :
      (e' m).inv ≫ G.map f.hom = (F.map f).hom ≫ (e' m').inv :=
    (e.inv.naturality f).symm
  obtain ⟨L, hL⟩ := exists_rightLinear G hM ε
    (fun m {a a'} f => by
      have h : (F.map (m ⊴ᵣ f)).hom ≫ (δ m a').hom = (δ m a).hom ≫ (F.obj m).obj ⊴ᵣ f.hom :=
        congrArg (·.hom) (δᵣ_naturality_right F m f)
      have h' : G.map (m.obj ⊴ᵣ f.hom) ≫ (e' (m ⊙ᵣ a')).hom =
        (e' (m ⊙ᵣ a)).hom ≫ (F.map (m ⊴ᵣ f)).hom := ne (m ⊴ᵣ f)
      rw [hε, hε, reassoc_of% h', reassoc_of% h, Category.assoc, Category.assoc,
        MonoidalRightAction.action_exchange])
    (fun {m m'} f a => by
      have h : (F.map (f ⊵ᵣ a)).hom ≫ (δ m' a).hom = (δ m a).hom ≫ (F.map f).hom ⊵ᵣ a.obj :=
        congrArg (·.hom) (δᵣ_naturality_left F f a)
      have h' : G.map (f.hom ⊵ᵣ a.obj) ≫ (e' (m' ⊙ᵣ a)).hom =
        (e' (m ⊙ᵣ a)).hom ≫ (F.map (f ⊵ᵣ a)).hom := ne (f ⊵ᵣ a)
      rw [hε, hε, reassoc_of% h', reassoc_of% h, Category.assoc, Category.assoc,
        ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft, nei])
    (fun m a a' => by
      have h : (δ m (a ⊗ a')).hom ≫ (αᵣ (F.obj m).obj a.obj a'.obj).hom =
          (F.map (αᵣ m a a').hom).hom ≫ (δ (m ⊙ᵣ a) a').hom ≫ (δ m a).hom ⊵ᵣ a'.obj :=
        congrArg (·.hom) (δᵣ_associativity F m a a')
      have h' : G.map (αᵣ m.obj a.obj a'.obj).hom ≫ (e' ((m ⊙ᵣ a) ⊙ᵣ a')).hom =
          (e' (m ⊙ᵣ (a ⊗ a'))).hom ≫ (F.map (αᵣ m a a').hom).hom := ne (αᵣ m a a').hom
      have h'' : (e' m).inv ⊵ᵣ (a.obj ⊗ a'.obj) ≫ (αᵣ (G.obj m.obj) a.obj a'.obj).hom =
          (αᵣ (F.obj m).obj a.obj a'.obj).hom ≫ ((e' m).inv ⊵ᵣ a.obj) ⊵ᵣ a'.obj := by simp
      change ((e' (m ⊙ᵣ (a ⊗ a'))).hom ≫ (δ m (a ⊗ a')).hom ≫ (e' m).inv ⊵ᵣ (a.obj ⊗ a'.obj)) ≫ _ =
        _ ≫ (ε (m ⊙ᵣ a) a').hom ≫ _
      rw [hε, hε, Category.assoc, Category.assoc, h'', reassoc_of% h, ← reassoc_of% h']
      simp)
    (fun m => by
      have h : (δ m (𝟙_ (Compact A))).hom ≫ (ρᵣ (F.obj m).obj).hom =
          (F.map (ρᵣ[Compact A] m).hom).hom :=
        congrArg (·.hom) (δᵣ_unitality_hom (C := Compact A) F m)
      have h' : G.map (ρᵣ m.obj).hom ≫ (e' m).hom =
          (e' (m ⊙ᵣ 𝟙_ (Compact A))).hom ≫ (F.map (ρᵣ[Compact A] m).hom).hom :=
        ne (ρᵣ[Compact A] m).hom
      change ((e' (m ⊙ᵣ 𝟙_ (Compact A))).hom ≫ (δ m (𝟙_ (Compact A))).hom ≫
        (e' m).inv ⊵ᵣ 𝟙_ A) ≫ _ = _
      rw [Category.assoc, Category.assoc, ← MonoidalRightAction.actionUnitIso_hom_naturality,
        reassoc_of% h, ← reassoc_of% h', Iso.hom_inv_id, Category.comp_id])
  refine ⟨L, fun m a => ?_⟩
  rw [hL, hε]
  change _ ≫ (e' m).hom ⊵ᵣ a.obj = _
  rw [Category.assoc, Category.assoc, ← MonoidalRightAction.comp_actionHomLeft, Iso.inv_hom_id,
    MonoidalRightAction.id_actionHomLeft, Category.comp_id]
  rfl

end Right

end SharedLemmasB
