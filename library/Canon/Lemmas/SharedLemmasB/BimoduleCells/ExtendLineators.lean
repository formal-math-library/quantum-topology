/-
Lineators of a cocontinuous functor are determined by their values on compact objects.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactRestriction
import Canon.TensorCat.BimoduleBalanced

/-!
# Extension of lineators from compact objects

Let `A` be a monoidal category that acts on categories `M` and `N`, everything being compactly
generated and cocontinuous in each variable. A cocontinuous functor `G : M ⥤ N` together with
coherent isomorphisms `G (a ⊙ₗ m) ≅ a ⊙ₗ G m` for compact `a` and `m` commutes with the whole
action, and likewise for right actions.

* `SharedLemmasB.exists_leftLinear`, `SharedLemmasB.exists_rightLinear`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

open Checks.CompactFunctors (isIndCompletion_ι)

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
  (hl : ∀ (a : A) (m : M), IsFinitelyPresentable.{u} a → IsFinitelyPresentable.{u} m →
    IsFinitelyPresentable.{u} (a ⊙ₗ m))

include hl in
/-- Left lineators on compact objects extend to a left linear structure. -/
theorem exists_leftLinear
    (e : ∀ (a : Compact A) (m : Compact M), G.obj (a.obj ⊙ₗ m.obj) ≅ a.obj ⊙ₗ G.obj m.obj)
    (nl : ∀ {a a' : Compact A} (f : a ⟶ a') (m : Compact M),
      G.map (f.hom ⊵ₗ m.obj) ≫ (e a' m).hom = (e a m).hom ≫ f.hom ⊵ₗ G.obj m.obj)
    (nr : ∀ (a : Compact A) {m m' : Compact M} (f : m ⟶ m'),
      G.map (a.obj ⊴ₗ f.hom) ≫ (e a m').hom = (e a m).hom ≫ a.obj ⊴ₗ G.map f.hom)
    (ha : ∀ (a a' : Compact A) (m : Compact M),
      (e (a ⊗ a') m).hom ≫ (αₗ a.obj a'.obj (G.obj m.obj)).hom =
        G.map (αₗ a.obj a'.obj m.obj).hom ≫
          (e a ⟨a'.obj ⊙ₗ m.obj, hl a'.obj m.obj a'.property m.property⟩).hom ≫
            a.obj ⊴ₗ (e a' m).hom)
    (hu : ∀ m : Compact M, (e (𝟙_ (Compact A)) m).hom ≫ (λₗ (G.obj m.obj)).hom =
      G.map (λₗ m.obj).hom) :
    ∃ _ : G.LeftLinear A, ∀ (a : Compact A) (m : Compact M),
      δₗ G a.obj m.obj = (e a m).hom := by
  have hF (P : A ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  have hF' (P : M ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  obtain ⟨E, hl', hr', hE⟩ : ∃ E : ∀ (a : A) (m : M), G.obj (a ⊙ₗ m) ≅ a ⊙ₗ G.obj m,
      (∀ {a a' : A} (f : a ⟶ a') (m : M),
        G.map (f ⊵ₗ m) ≫ (E a' m).hom = (E a m).hom ≫ f ⊵ₗ G.obj m) ∧
      (∀ (a : A) {m m' : M} (f : m ⟶ m'),
        G.map (a ⊴ₗ f) ≫ (E a m').hom = (E a m).hom ≫ a ⊴ₗ G.map f) ∧
      ∀ (a : Compact A) (m : Compact M), (E a.obj m.obj).hom = (e a m).hom := by
    let T : A ⥤ M ⥤ N :=
      MonoidalLeftAction.curriedAction A M ⋙ (Functor.whiskeringRight M M N).obj G
    let S : A ⥤ M ⥤ N :=
      MonoidalLeftAction.curriedAction A N ⋙ (Functor.whiskeringLeft M N N).obj G
    have t₁ (a : A) : PreservesColimitsOfSize.{u, u} (T.obj a) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalLeftAction.curriedAction A M).obj a ⋙ G))
    have t₂ (m : M) : PreservesColimitsOfSize.{u, u} (T.flip.obj m) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalLeftAction.curriedAction A M).flip.obj m ⋙ G))
    have s₁ (a : A) : PreservesColimitsOfSize.{u, u} (S.obj a) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        (G ⋙ (MonoidalLeftAction.curriedAction A N).obj a))
    have s₂ (m : M) : PreservesColimitsOfSize.{u, u} (S.flip.obj m) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalLeftAction.curriedAction A N).flip.obj (G.obj m)))
    obtain ⟨ν, hν⟩ := exists_iso_of_isIndCompletion (isIndCompletion_ι (C := A))
      (isIndCompletion_ι (C := M)) (T := T) (S := S) e nr nl
    exact ⟨fun a m => (ν.app a).app m, fun f m => congrArg (fun t => t.app m) (ν.hom.naturality f),
      fun a _ _ f => (ν.hom.app a).naturality f, hν⟩
  have h₀ (a a' : Compact A) (m : Compact M) :
      (E (a.obj ⊗ a'.obj) m.obj).hom ≫ (αₗ a.obj a'.obj (G.obj m.obj)).hom =
        G.map (αₗ a.obj a'.obj m.obj).hom ≫ (E a.obj (a'.obj ⊙ₗ m.obj)).hom ≫
          a.obj ⊴ₗ (E a'.obj m.obj).hom := by
    have h₁ := hE (a ⊗ a') m
    have h₂ := hE a ⟨a'.obj ⊙ₗ m.obj, hl a'.obj m.obj a'.property m.property⟩
    dsimp at h₁ h₂
    rw [h₁, h₂, hE a' m, ha]
  have h₁ (a : A) (a' : Compact A) (m : Compact M) :
      (E (a ⊗ a'.obj) m.obj).hom ≫ (αₗ a a'.obj (G.obj m.obj)).hom =
        G.map (αₗ a a'.obj m.obj).hom ≫ (E a (a'.obj ⊙ₗ m.obj)).hom ≫
          a ⊴ₗ (E a'.obj m.obj).hom := by
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := A))
      (G := tensorRight a'.obj ⋙ (MonoidalLeftAction.curriedAction A M).flip.obj m.obj ⋙ G)
      fun a₀ (f : a₀.obj ⟶ a) => ?_
    change G.map ((f ▷ a'.obj) ⊵ₗ m.obj) ≫ _ = G.map ((f ▷ a'.obj) ⊵ₗ m.obj) ≫ _
    have hf : (f ▷ a'.obj) ⊵ₗ m.obj ≫ (αₗ a a'.obj m.obj).hom =
        (αₗ a₀.obj a'.obj m.obj).hom ≫ f ⊵ₗ (a'.obj ⊙ₗ m.obj) := by simp
    rw [reassoc_of% hl' (f ▷ a'.obj) m.obj, ← G.map_comp_assoc, hf, G.map_comp_assoc,
      reassoc_of% hl' f (a'.obj ⊙ₗ m.obj), ← MonoidalLeftAction.action_exchange,
      ← reassoc_of% h₀ a₀ a' m, MonoidalLeftAction.whiskerRight_actionHomLeft]
    simp
  have h₂ (a a' : A) (m : Compact M) :
      (E (a ⊗ a') m.obj).hom ≫ (αₗ a a' (G.obj m.obj)).hom =
        G.map (αₗ a a' m.obj).hom ≫ (E a (a' ⊙ₗ m.obj)).hom ≫ a ⊴ₗ (E a' m.obj).hom := by
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := A))
      (G := tensorLeft a ⋙ (MonoidalLeftAction.curriedAction A M).flip.obj m.obj ⋙ G)
      fun a₀ (f : a₀.obj ⟶ a') => ?_
    change G.map ((a ◁ f) ⊵ₗ m.obj) ≫ _ = G.map ((a ◁ f) ⊵ₗ m.obj) ≫ _
    have hf : (a ◁ f) ⊵ₗ m.obj ≫ (αₗ a a' m.obj).hom =
        (αₗ a a₀.obj m.obj).hom ≫ a ⊴ₗ (f ⊵ₗ m.obj) := by simp
    rw [reassoc_of% hl' (a ◁ f) m.obj, ← G.map_comp_assoc, hf, G.map_comp_assoc,
      reassoc_of% hr' a (f ⊵ₗ m.obj), ← MonoidalLeftAction.actionHomRight_comp, hl',
      MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h₁ a a₀ m,
      MonoidalLeftAction.whiskerLeft_actionHomLeft]
    simp
  refine ⟨TensorCat.leftLinearOfLineator G E hl' hr' (fun a a' m => ?_) (fun m => ?_), hE⟩
  · refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := M))
      (G := (MonoidalLeftAction.curriedAction A M).obj (a ⊗ a') ⋙ G) fun m₀ (f : m₀.obj ⟶ m) => ?_
    change G.map ((a ⊗ a') ⊴ₗ f) ≫ _ = G.map ((a ⊗ a') ⊴ₗ f) ≫ _
    have hf : (a ⊗ a') ⊴ₗ f ≫ (αₗ a a' m).hom = (αₗ a a' m₀.obj).hom ≫ a ⊴ₗ a' ⊴ₗ f := by
      simp
    rw [reassoc_of% hr' (a ⊗ a') f, ← G.map_comp_assoc, hf, G.map_comp_assoc,
      reassoc_of% hr' a (a' ⊴ₗ f), ← MonoidalLeftAction.actionHomRight_comp, hr',
      MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h₂ a a' m₀,
      MonoidalLeftAction.tensor_actionHomRight]
    simp
  · refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := M))
      (G := (MonoidalLeftAction.curriedAction A M).obj (𝟙_ A) ⋙ G) fun m₀ (f : m₀.obj ⟶ m) => ?_
    change G.map (𝟙_ A ⊴ₗ f) ≫ _ = G.map (𝟙_ A ⊴ₗ f) ≫ _
    have h := hE (𝟙_ (Compact A)) m₀
    have h' := hu m₀
    rw [← h] at h'
    have h'' : (E (𝟙_ A) m₀.obj).hom ≫ (λₗ (G.obj m₀.obj)).hom = G.map (λₗ m₀.obj).hom := h'
    rw [reassoc_of% hr' (𝟙_ A) f, ← MonoidalLeftAction.actionUnitIso_hom_naturality,
      reassoc_of% h'', ← G.map_comp, ← G.map_comp, MonoidalLeftAction.actionUnitIso_hom_naturality]

end Left

section Right

variable [MonoidalRightAction A M] [MonoidalRightAction A N]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A M).obj a)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A M).flip.obj m)]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A N).obj a)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction A N).flip.obj n)]
  (hr : ∀ (m : M) (a : A), IsFinitelyPresentable.{u} m → IsFinitelyPresentable.{u} a →
    IsFinitelyPresentable.{u} (m ⊙ᵣ a))

include hr in
/-- Right lineators on compact objects extend to a right linear structure. -/
theorem exists_rightLinear
    (e : ∀ (m : Compact M) (a : Compact A), G.obj (m.obj ⊙ᵣ a.obj) ≅ G.obj m.obj ⊙ᵣ a.obj)
    (nr : ∀ (m : Compact M) {a a' : Compact A} (f : a ⟶ a'),
      G.map (m.obj ⊴ᵣ f.hom) ≫ (e m a').hom = (e m a).hom ≫ G.obj m.obj ⊴ᵣ f.hom)
    (nl : ∀ {m m' : Compact M} (f : m ⟶ m') (a : Compact A),
      G.map (f.hom ⊵ᵣ a.obj) ≫ (e m' a).hom = (e m a).hom ≫ G.map f.hom ⊵ᵣ a.obj)
    (ha : ∀ (m : Compact M) (a a' : Compact A),
      (e m (a ⊗ a')).hom ≫ (αᵣ (G.obj m.obj) a.obj a'.obj).hom =
        G.map (αᵣ m.obj a.obj a'.obj).hom ≫
          (e ⟨m.obj ⊙ᵣ a.obj, hr m.obj a.obj m.property a.property⟩ a').hom ≫
            (e m a).hom ⊵ᵣ a'.obj)
    (hu : ∀ m : Compact M, (e m (𝟙_ (Compact A))).hom ≫ (ρᵣ (G.obj m.obj)).hom =
      G.map (ρᵣ m.obj).hom) :
    ∃ _ : G.RightLinear A, ∀ (m : Compact M) (a : Compact A),
      δᵣ G m.obj a.obj = (e m a).hom := by
  have hF (P : A ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  have hF' (P : M ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  obtain ⟨E, hr', hl', hE⟩ : ∃ E : ∀ (m : M) (a : A), G.obj (m ⊙ᵣ a) ≅ G.obj m ⊙ᵣ a,
      (∀ (m : M) {a a' : A} (f : a ⟶ a'),
        G.map (m ⊴ᵣ f) ≫ (E m a').hom = (E m a).hom ≫ G.obj m ⊴ᵣ f) ∧
      (∀ {m m' : M} (f : m ⟶ m') (a : A),
        G.map (f ⊵ᵣ a) ≫ (E m' a).hom = (E m a).hom ≫ G.map f ⊵ᵣ a) ∧
      ∀ (m : Compact M) (a : Compact A), (E m.obj a.obj).hom = (e m a).hom := by
    let T : A ⥤ M ⥤ N :=
      MonoidalRightAction.curriedAction A M ⋙ (Functor.whiskeringRight M M N).obj G
    let S : A ⥤ M ⥤ N :=
      MonoidalRightAction.curriedAction A N ⋙ (Functor.whiskeringLeft M N N).obj G
    have t₁ (a : A) : PreservesColimitsOfSize.{u, u} (T.obj a) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalRightAction.curriedAction A M).obj a ⋙ G))
    have t₂ (m : M) : PreservesColimitsOfSize.{u, u} (T.flip.obj m) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalRightAction.curriedAction A M).flip.obj m ⋙ G))
    have s₁ (a : A) : PreservesColimitsOfSize.{u, u} (S.obj a) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        (G ⋙ (MonoidalRightAction.curriedAction A N).obj a))
    have s₂ (m : M) : PreservesColimitsOfSize.{u, u} (S.flip.obj m) :=
      inferInstanceAs (PreservesColimitsOfSize.{u, u}
        ((MonoidalRightAction.curriedAction A N).flip.obj (G.obj m)))
    obtain ⟨ν, hν⟩ := exists_iso_of_isIndCompletion (isIndCompletion_ι (C := A))
      (isIndCompletion_ι (C := M)) (T := T) (S := S) (fun a m => e m a)
      (fun a _ _ f => nl f a) (fun f m => nr m f)
    exact ⟨fun m a => (ν.app a).app m,
      fun m _ _ f => congrArg (fun t => t.app m) (ν.hom.naturality f),
      fun f a => (ν.hom.app a).naturality f, fun m a => hν a m⟩
  have h₀ (m : Compact M) (a a' : Compact A) :
      (E m.obj (a.obj ⊗ a'.obj)).hom ≫ (αᵣ (G.obj m.obj) a.obj a'.obj).hom =
        G.map (αᵣ m.obj a.obj a'.obj).hom ≫ (E (m.obj ⊙ᵣ a.obj) a'.obj).hom ≫
          (E m.obj a.obj).hom ⊵ᵣ a'.obj := by
    have h₁ := hE m (a ⊗ a')
    have h₂ := hE ⟨m.obj ⊙ᵣ a.obj, hr m.obj a.obj m.property a.property⟩ a'
    dsimp at h₁ h₂
    rw [h₁, h₂, hE m a, ha]
  have h₁ (m : Compact M) (a : A) (a' : Compact A) :
      (E m.obj (a ⊗ a'.obj)).hom ≫ (αᵣ (G.obj m.obj) a a'.obj).hom =
        G.map (αᵣ m.obj a a'.obj).hom ≫ (E (m.obj ⊙ᵣ a) a'.obj).hom ≫
          (E m.obj a).hom ⊵ᵣ a'.obj := by
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := A))
      (G := tensorRight a'.obj ⋙ (MonoidalRightAction.curriedAction A M).flip.obj m.obj ⋙ G)
      fun a₀ (f : a₀.obj ⟶ a) => ?_
    change G.map (m.obj ⊴ᵣ (f ▷ a'.obj)) ≫ _ = G.map (m.obj ⊴ᵣ (f ▷ a'.obj)) ≫ _
    have hf (x : M) : x ⊴ᵣ (f ▷ a'.obj) ≫ (αᵣ x a a'.obj).hom =
        (αᵣ x a₀.obj a'.obj).hom ≫ (x ⊴ᵣ f) ⊵ᵣ a'.obj := by simp
    have hf' (x : N) : x ⊴ᵣ (f ▷ a'.obj) ≫ (αᵣ x a a'.obj).hom =
        (αᵣ x a₀.obj a'.obj).hom ≫ (x ⊴ᵣ f) ⊵ᵣ a'.obj := by simp
    rw [reassoc_of% hr' m.obj (f ▷ a'.obj), ← G.map_comp_assoc, hf, G.map_comp_assoc,
      reassoc_of% hl' (m.obj ⊴ᵣ f) a'.obj, ← MonoidalRightAction.comp_actionHomLeft, hr',
      MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% h₀ m a₀ a', hf']
  have h₂ (m : Compact M) (a a' : A) :
      (E m.obj (a ⊗ a')).hom ≫ (αᵣ (G.obj m.obj) a a').hom =
        G.map (αᵣ m.obj a a').hom ≫ (E (m.obj ⊙ᵣ a) a').hom ≫ (E m.obj a).hom ⊵ᵣ a' := by
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := A))
      (G := tensorLeft a ⋙ (MonoidalRightAction.curriedAction A M).flip.obj m.obj ⋙ G)
      fun a₀ (f : a₀.obj ⟶ a') => ?_
    change G.map (m.obj ⊴ᵣ (a ◁ f)) ≫ _ = G.map (m.obj ⊴ᵣ (a ◁ f)) ≫ _
    have hf (x : M) : x ⊴ᵣ (a ◁ f) ≫ (αᵣ x a a').hom =
        (αᵣ x a a₀.obj).hom ≫ (x ⊙ᵣ a) ⊴ᵣ f := by simp
    have hf' (x : N) : x ⊴ᵣ (a ◁ f) ≫ (αᵣ x a a').hom =
        (αᵣ x a a₀.obj).hom ≫ (x ⊙ᵣ a) ⊴ᵣ f := by simp
    rw [reassoc_of% hr' m.obj (a ◁ f), ← G.map_comp_assoc, hf, G.map_comp_assoc,
      reassoc_of% hr' (m.obj ⊙ᵣ a) f, MonoidalRightAction.action_exchange,
      ← reassoc_of% h₁ m a a₀, hf']
  refine ⟨TensorCat.rightLinearOfLineator G E hr' hl' (fun m a a' => ?_) (fun m => ?_), hE⟩
  · refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := M))
      (G := (MonoidalRightAction.curriedAction A M).obj (a ⊗ a') ⋙ G)
      fun m₀ (f : m₀.obj ⟶ m) => ?_
    change G.map (f ⊵ᵣ (a ⊗ a')) ≫ _ = G.map (f ⊵ᵣ (a ⊗ a')) ≫ _
    have hf {x y : M} (g : x ⟶ y) : g ⊵ᵣ (a ⊗ a') ≫ (αᵣ y a a').hom =
        (αᵣ x a a').hom ≫ (g ⊵ᵣ a) ⊵ᵣ a' := by simp
    have hf' {x y : N} (g : x ⟶ y) : g ⊵ᵣ (a ⊗ a') ≫ (αᵣ y a a').hom =
        (αᵣ x a a').hom ≫ (g ⊵ᵣ a) ⊵ᵣ a' := by simp
    rw [reassoc_of% hl' f (a ⊗ a'), ← G.map_comp_assoc, hf, G.map_comp_assoc,
      reassoc_of% hl' (f ⊵ᵣ a) a', ← MonoidalRightAction.comp_actionHomLeft, hl',
      MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% h₂ m₀ a a', hf']
  · refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := M))
      (G := (MonoidalRightAction.curriedAction A M).obj (𝟙_ A) ⋙ G)
      fun m₀ (f : m₀.obj ⟶ m) => ?_
    change G.map (f ⊵ᵣ 𝟙_ A) ≫ _ = G.map (f ⊵ᵣ 𝟙_ A) ≫ _
    have h := hE m₀ (𝟙_ (Compact A))
    have h' := hu m₀
    rw [← h] at h'
    have h'' : (E m₀.obj (𝟙_ A)).hom ≫ (ρᵣ (G.obj m₀.obj)).hom = G.map (ρᵣ m₀.obj).hom := h'
    rw [reassoc_of% hl' f (𝟙_ A), ← MonoidalRightAction.actionUnitIso_hom_naturality,
      reassoc_of% h'', ← G.map_comp, ← G.map_comp,
      MonoidalRightAction.actionUnitIso_hom_naturality]

end Right

end SharedLemmasB
