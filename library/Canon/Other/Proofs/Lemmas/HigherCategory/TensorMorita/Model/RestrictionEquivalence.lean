import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleRestriction
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.BimoduleTransport

/-!
# Bimodule functors under restriction along monoidal equivalences

A functor linear over a monoidal category is linear over every equivalent one, so restriction of
bimodule functors along monoidal equivalences is an equivalence of categories.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.LaxRightLinear
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ u₄ u₅ u₆

section Left

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {M : Type u₃} [Category.{v₃} M] [MonoidalLeftAction B M]
  {M' : Type u₄} [Category.{v₄} M'] [MonoidalLeftAction B M']
  (J : A ⥤ B) [J.Monoidal] [J.IsEquivalence] (H : M ⥤ M')

/-- A functor linear over the actions restricted along a monoidal equivalence is linear over the
original actions, with the same comparisons. -/
theorem exists_leftLinear_of_restrict :
    letI := restrictLeftAction J M
    letI := restrictLeftAction J M'
    ∀ [H.LeftLinear A], ∃ L : H.LeftLinear B,
      ∀ (a : A) (m : M), L.μₗ (J.obj a) m = μₗ H a m := by
  let _ := restrictLeftAction J M
  let _ := restrictLeftAction J M'
  intro _
  let φ := J.objObjPreimageIso
  let e (d : B) (m : M) : d ⊙ₗ H.obj m ≅ H.obj (d ⊙ₗ m) :=
    ((MonoidalLeftAction.curriedAction B M').mapIso (φ d).symm).app (H.obj m) ≪≫
      Functor.LeftLinear.μₗIso H (J.objPreimage d) m ≪≫
        H.mapIso (((MonoidalLeftAction.curriedAction B M).mapIso (φ d)).app m)
  have key : ∀ {a : A} {d : B} (ψ : J.obj a ⟶ d) (m : M),
      ψ ⊵ₗ H.obj m ≫ (e d m).hom = μₗ H a m ≫ H.map (ψ ⊵ₗ m) := by
    intro a d ψ m
    obtain ⟨g, hg⟩ := J.map_surjective (ψ ≫ (φ d).inv)
    have hψ : ψ = J.map g ≫ (φ d).hom := by rw [hg]; simp
    change ψ ⊵ₗ H.obj m ≫ (φ d).inv ⊵ₗ H.obj m ≫
      μₗ H (J.objPreimage d) m ≫ H.map ((φ d).hom ⊵ₗ m) = _
    rw [← MonoidalLeftAction.comp_actionHomLeft_assoc, ← hg, hψ,
      MonoidalLeftAction.comp_actionHomLeft, H.map_comp]
    exact (μₗ_naturality_left_assoc H g m _)
  have hiso : ∀ {d d' : B} (f : d ≅ d') (m : M'), IsIso (f.hom ⊵ₗ m) := fun f m ↦
    (((MonoidalLeftAction.curriedAction B M').mapIso f).app m).isIso_hom
  refine ⟨leftLinearOfIso e ?_ ?_ ?_ ?_, fun a m ↦ ?_⟩
  · intro d d' f m
    have := hiso (φ d) (H.obj m)
    rw [← cancel_epi ((φ d).hom ⊵ₗ H.obj m), ← MonoidalLeftAction.comp_actionHomLeft_assoc, key,
      reassoc_of% key, MonoidalLeftAction.comp_actionHomLeft, H.map_comp]
  · intro d m m' f
    have := hiso (φ d) (H.obj m)
    rw [← cancel_epi ((φ d).hom ⊵ₗ H.obj m), ← MonoidalLeftAction.action_exchange_assoc, key,
      reassoc_of% key]
    have hn : J.obj (J.objPreimage d) ⊴ₗ H.map f ≫ μₗ H (J.objPreimage d) m' =
        μₗ H (J.objPreimage d) m ≫ H.map (J.obj (J.objPreimage d) ⊴ₗ f) :=
      μₗ_naturality_right H (J.objPreimage d) f
    rw [reassoc_of% hn, ← H.map_comp, ← H.map_comp, MonoidalLeftAction.action_exchange]
  · intro d d' m
    let x := J.objPreimage d
    let y := J.objPreimage d'
    let ψ : J.obj (x ⊗ y) ≅ d ⊗ d' := (Functor.Monoidal.μIso J x y).symm ≪≫ (φ d ⊗ᵢ φ d')
    have := hiso ψ (H.obj m)
    have hA : μₗ H (x ⊗ y) m ≫ H.map (δ J x y ⊵ₗ m ≫ (αₗ (J.obj x) (J.obj y) m).hom) =
        (δ J x y ⊵ₗ H.obj m ≫ (αₗ (J.obj x) (J.obj y) (H.obj m)).hom) ≫
          J.obj x ⊴ₗ μₗ H y m ≫ μₗ H x (J.obj y ⊙ₗ m) :=
      μₗ_associativity (C := A) H x y m
    rw [← cancel_epi (ψ.hom ⊵ₗ H.obj m), reassoc_of% key]
    have hl : ψ.hom ⊵ₗ m ≫ (αₗ d d' m).hom =
        (δ J x y ⊵ₗ m ≫ (αₗ (J.obj x) (J.obj y) m).hom) ≫
          J.obj x ⊴ₗ ((φ d').hom ⊵ₗ m) ≫ (φ d).hom ⊵ₗ (d' ⊙ₗ m) := by
      simp [ψ, x, y, MonoidalCategory.tensorHom_def']
    have hl' : ψ.hom ⊵ₗ H.obj m ≫ (αₗ d d' (H.obj m)).hom =
        (δ J x y ⊵ₗ H.obj m ≫ (αₗ (J.obj x) (J.obj y) (H.obj m)).hom) ≫
          J.obj x ⊴ₗ ((φ d').hom ⊵ₗ H.obj m) ≫ (φ d).hom ⊵ₗ (d' ⊙ₗ H.obj m) := by
      simp [ψ, x, y, MonoidalCategory.tensorHom_def']
    have hn : J.obj x ⊴ₗ H.map ((φ d').hom ⊵ₗ m) ≫ μₗ H x (d' ⊙ₗ m) =
        μₗ H x (J.obj y ⊙ₗ m) ≫ H.map (J.obj x ⊴ₗ (φ d').hom ⊵ₗ m) :=
      μₗ_naturality_right H x ((φ d').hom ⊵ₗ m)
    rw [reassoc_of% hl', ← H.map_comp, hl, H.map_comp, reassoc_of% hA,
      ← MonoidalLeftAction.action_exchange_assoc, key,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, key,
      MonoidalLeftAction.actionHomRight_comp_assoc, reassoc_of% hn]
    simp only [H.map_comp]
    rfl
  · intro m
    let u : J.obj (𝟙_ A) ≅ 𝟙_ B := (Functor.Monoidal.εIso J).symm
    have := hiso u (H.obj m)
    have hU : u.hom ⊵ₗ H.obj m ≫ (λₗ (H.obj m)).hom =
        μₗ H (𝟙_ A) m ≫ H.map (u.hom ⊵ₗ m ≫ (λₗ m).hom) :=
      μₗ_unitality (C := A) H m
    rw [← cancel_epi (u.hom ⊵ₗ H.obj m), reassoc_of% key, ← H.map_comp]
    exact hU
  · have h := key (𝟙 (J.obj a)) m
    rw [MonoidalLeftAction.id_actionHomLeft, MonoidalLeftAction.id_actionHomLeft] at h
    erw [H.map_id, Category.id_comp, Category.comp_id] at h
    exact h

end Left

section Right

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B]
  {M : Type u₃} [Category.{v₃} M] [MonoidalRightAction B M]
  {M' : Type u₄} [Category.{v₄} M'] [MonoidalRightAction B M']
  (J : A ⥤ B) [J.Monoidal] [J.IsEquivalence] (H : M ⥤ M')

/-- A functor linear over the right actions restricted along a monoidal equivalence is linear over
the original actions, with the same comparisons. -/
theorem exists_rightLinear_of_restrict :
    letI := restrictRightAction J M
    letI := restrictRightAction J M'
    ∀ [H.RightLinear A], ∃ L : H.RightLinear B,
      ∀ (m : M) (a : A), L.μᵣ m (J.obj a) = μᵣ H m a := by
  let _ := restrictRightAction J M
  let _ := restrictRightAction J M'
  intro _
  let φ := J.objObjPreimageIso
  let e (m : M) (d : B) : H.obj m ⊙ᵣ d ≅ H.obj (m ⊙ᵣ d) :=
    ((MonoidalRightAction.curriedAction B M').mapIso (φ d).symm).app (H.obj m) ≪≫
      Functor.RightLinear.μᵣIso H m (J.objPreimage d) ≪≫
        H.mapIso (((MonoidalRightAction.curriedAction B M).mapIso (φ d)).app m)
  have key : ∀ {a : A} {d : B} (ψ : J.obj a ⟶ d) (m : M),
      H.obj m ⊴ᵣ ψ ≫ (e m d).hom =
        μᵣ H m a ≫ H.map (m ⊴ᵣ ψ : m ⊙ᵣ J.obj a ⟶ m ⊙ᵣ d) := by
    intro a d ψ m
    obtain ⟨g, hg⟩ := J.map_surjective (ψ ≫ (φ d).inv)
    have hψ : ψ = J.map g ≫ (φ d).hom := by rw [hg]; simp
    change H.obj m ⊴ᵣ ψ ≫ H.obj m ⊴ᵣ (φ d).inv ≫
      μᵣ H m (J.objPreimage d) ≫
        H.map (m ⊴ᵣ (φ d).hom : m ⊙ᵣ J.obj (J.objPreimage d) ⟶ m ⊙ᵣ d) = _
    rw [← MonoidalRightAction.actionHomRight_comp_assoc, ← hg, hψ,
      MonoidalRightAction.actionHomRight_comp, H.map_comp]
    exact (μᵣ_naturality_right_assoc H m g _)
  have hiso : ∀ {d d' : B} (f : d ≅ d') (m : M'), IsIso (m ⊴ᵣ f.hom) := fun f m ↦
    (((MonoidalRightAction.curriedAction B M').mapIso f).app m).isIso_hom
  refine ⟨rightLinearOfIso e ?_ ?_ ?_ ?_, fun m a ↦ ?_⟩
  · intro m d d' f
    have := hiso (φ d) (H.obj m)
    rw [← cancel_epi (H.obj m ⊴ᵣ (φ d).hom), ← MonoidalRightAction.actionHomRight_comp_assoc,
      key, reassoc_of% key, MonoidalRightAction.actionHomRight_comp, H.map_comp]
  · intro m m' f d
    have := hiso (φ d) (H.obj m)
    rw [← cancel_epi (H.obj m ⊴ᵣ (φ d).hom), MonoidalRightAction.action_exchange_assoc, key,
      reassoc_of% key]
    have hn : H.map f ⊵ᵣ J.obj (J.objPreimage d) ≫ μᵣ H m' (J.objPreimage d) =
        μᵣ H m (J.objPreimage d) ≫ H.map (f ⊵ᵣ J.obj (J.objPreimage d)) :=
      μᵣ_naturality_left H f (J.objPreimage d)
    rw [reassoc_of% hn, ← H.map_comp, ← H.map_comp, MonoidalRightAction.action_exchange]
  · intro m d d'
    let x := J.objPreimage d
    let y := J.objPreimage d'
    let ψ : J.obj (x ⊗ y) ≅ d ⊗ d' := (Functor.Monoidal.μIso J x y).symm ≪≫ (φ d ⊗ᵢ φ d')
    have := hiso ψ (H.obj m)
    have hA : μᵣ H m (x ⊗ y) ≫ H.map ((m ⊴ᵣ δ J x y :
        m ⊙ᵣ J.obj (x ⊗ y) ⟶ m ⊙ᵣ (J.obj x ⊗ J.obj y)) ≫ (αᵣ m (J.obj x) (J.obj y)).hom) =
        (H.obj m ⊴ᵣ δ J x y ≫ (αᵣ (H.obj m) (J.obj x) (J.obj y)).hom) ≫
          μᵣ H m x ⊵ᵣ J.obj y ≫ μᵣ H (m ⊙ᵣ J.obj x) y :=
      μᵣ_associativity (C := A) H m x y
    rw [← cancel_epi (H.obj m ⊴ᵣ ψ.hom), reassoc_of% key]
    have hl : m ⊴ᵣ ψ.hom ≫ (αᵣ m d d').hom =
        (m ⊴ᵣ δ J x y ≫ (αᵣ m (J.obj x) (J.obj y)).hom) ≫
          (m ⊴ᵣ (φ d).hom) ⊵ᵣ J.obj y ≫ (m ⊙ᵣ d) ⊴ᵣ (φ d').hom := by
      simp [ψ, x, y, MonoidalCategory.tensorHom_def]
    have hl' : H.obj m ⊴ᵣ ψ.hom ≫ (αᵣ (H.obj m) d d').hom =
        (H.obj m ⊴ᵣ δ J x y ≫ (αᵣ (H.obj m) (J.obj x) (J.obj y)).hom) ≫
          (H.obj m ⊴ᵣ (φ d).hom) ⊵ᵣ J.obj y ≫ (H.obj m ⊙ᵣ d) ⊴ᵣ (φ d').hom := by
      simp [ψ, x, y, MonoidalCategory.tensorHom_def]
    have hn : H.map (m ⊴ᵣ (φ d).hom) ⊵ᵣ J.obj y ≫ μᵣ H (m ⊙ᵣ d) y =
        μᵣ H (m ⊙ᵣ J.obj x) y ≫ H.map ((m ⊴ᵣ (φ d).hom) ⊵ᵣ J.obj y) :=
      μᵣ_naturality_left H (m ⊴ᵣ (φ d).hom) y
    rw [reassoc_of% hl', ← H.map_comp, hl, H.map_comp, reassoc_of% hA,
      MonoidalRightAction.action_exchange_assoc, key,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, key,
      MonoidalRightAction.comp_actionHomLeft_assoc, reassoc_of% hn]
    simp only [H.map_comp]
    rfl
  · intro m
    let u : J.obj (𝟙_ A) ≅ 𝟙_ B := (Functor.Monoidal.εIso J).symm
    have := hiso u (H.obj m)
    have hU : H.obj m ⊴ᵣ u.hom ≫ (ρᵣ (H.obj m)).hom =
        μᵣ H m (𝟙_ A) ≫ H.map ((m ⊴ᵣ u.hom : m ⊙ᵣ J.obj (𝟙_ A) ⟶ m ⊙ᵣ 𝟙_ B) ≫ (ρᵣ m).hom) :=
      μᵣ_unitality (C := A) H m
    rw [← cancel_epi (H.obj m ⊴ᵣ u.hom), reassoc_of% key, ← H.map_comp]
    exact hU
  · have h := key (𝟙 (J.obj a)) m
    rw [MonoidalRightAction.actionHomRight_id, MonoidalRightAction.actionHomRight_id] at h
    erw [H.map_id, Category.id_comp, Category.comp_id] at h
    exact h

end Right

section Bimodule

variable {k : Type w} [CommRing k]
  {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [Preadditive A] [Linear k A]
  {B : Type u₂} [Category.{v₂} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  {C : Type u₃} [Category.{v₃} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₄} [Category.{v₄} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {M : Type u₅} [Category.{v₅} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]
  {N : Type u₆} [Category.{v₆} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction C N] [MonoidalRightAction D N] [BimoduleCategory k C D N]
  (J : A ⥤ C) [J.Monoidal] [J.IsEquivalence] (K : B ⥤ D) [K.Monoidal] [K.IsEquivalence]

/-- Restriction along monoidal equivalences is an equivalence of categories of bimodule
functors. -/
theorem BimoduleFunctor.isEquivalence_restrict (hJ : IsRightExactLinear k J)
    (hK : IsRightExactLinear k K) :
    letI := restrictLeftAction J M
    letI := restrictRightAction K M
    letI := restrictLeftAction J N
    letI := restrictRightAction K N
    letI := BimoduleCategory.restrict (M := M) J K hJ hK
    letI := BimoduleCategory.restrict (M := N) J K hJ hK
    (BimoduleFunctor.restrict J K hJ hK :
      BimoduleFunctor k C D M N ⥤ BimoduleFunctor k A B M N).IsEquivalence := by
  let _ := restrictLeftAction J M
  let _ := restrictRightAction K M
  let _ := restrictLeftAction J N
  let _ := restrictRightAction K N
  let _ := BimoduleCategory.restrict (M := M) J K hJ hK
  let _ := BimoduleCategory.restrict (M := N) J K hJ hK
  let R : BimoduleFunctor k C D M N ⥤ BimoduleFunctor k A B M N :=
    BimoduleFunctor.restrict J K hJ hK
  have : R.Faithful := ⟨fun {_ _} η θ h ↦
    BimoduleFunctor.hom_ext (congrArg (fun t ↦ BimoduleTransformation.toNatTrans t) h :)⟩
  have hisoL : ∀ (c : C) (n : N), IsIso ((J.objObjPreimageIso c).hom ⊵ₗ n) := fun c n ↦
    (((MonoidalLeftAction.curriedAction C N).mapIso (J.objObjPreimageIso c)).app n).isIso_hom
  have hisoR : ∀ (d : D) (n : N), IsIso (n ⊴ᵣ (K.objObjPreimageIso d).hom) := fun d n ↦
    (((MonoidalRightAction.curriedAction D N).mapIso (K.objObjPreimageIso d)).app n).isIso_hom
  have : R.Full := by
    refine ⟨fun {F G} θ ↦ ⟨{ toNatTrans := θ.toNatTrans
                             left_comm := fun c m ↦ ?_
                             right_comm := fun m d ↦ ?_ }, rfl⟩⟩
    · let t : F.toFunctor ⟶ G.toFunctor := θ.toNatTrans
      have := hisoL c (F.toFunctor.obj m)
      have h : ∀ a : A, μₗ F.toFunctor (J.obj a) m ≫ t.app (J.obj a ⊙ₗ m) =
          J.obj a ⊴ₗ t.app m ≫ μₗ G.toFunctor (J.obj a) m := fun a ↦ θ.left_comm a m
      change μₗ F.toFunctor c m ≫ t.app _ = c ⊴ₗ t.app m ≫ _
      rw [← cancel_epi ((J.objObjPreimageIso c).hom ⊵ₗ F.toFunctor.obj m),
        μₗ_naturality_left_assoc, t.naturality, reassoc_of% h, ← μₗ_naturality_left,
        MonoidalLeftAction.action_exchange_assoc]
    · let t : F.toFunctor ⟶ G.toFunctor := θ.toNatTrans
      have := hisoR d (F.toFunctor.obj m)
      have h : ∀ b : B, μᵣ F.toFunctor m (K.obj b) ≫ t.app (m ⊙ᵣ K.obj b) =
          t.app m ⊵ᵣ K.obj b ≫ μᵣ G.toFunctor m (K.obj b) := fun b ↦ θ.right_comm m b
      change μᵣ F.toFunctor m d ≫ t.app _ = t.app m ⊵ᵣ d ≫ _
      rw [← cancel_epi (F.toFunctor.obj m ⊴ᵣ (K.objObjPreimageIso d).hom),
        μᵣ_naturality_right_assoc, t.naturality, reassoc_of% h, ← μᵣ_naturality_right,
        MonoidalRightAction.action_exchange_assoc]
  have : R.EssSurj := by
    refine ⟨fun G ↦ ?_⟩
    obtain ⟨L, hL⟩ := exists_leftLinear_of_restrict J G.toFunctor
    obtain ⟨L', hL'⟩ := exists_rightLinear_of_restrict K G.toFunctor
    let F : BimoduleFunctor k C D M N :=
      { toFunctor := G.toFunctor
        rightExactLinear := G.rightExactLinear
        leftLinear := L
        rightLinear := L'
        μ_middle := fun c m d ↦ by
          let _ : G.toFunctor.LeftLinear C := L
          let _ : G.toFunctor.RightLinear D := L'
          let a := J.objPreimage c
          let b := K.objPreimage d
          let f := (J.objObjPreimageIso c).hom
          let g := (K.objObjPreimageIso d).hom
          let t := G.toFunctor
          have := hisoL c (t.obj m)
          have : IsIso ((f ⊵ₗ t.obj m) ⊵ᵣ K.obj b) :=
            ((MonoidalRightAction.actionRight N (K.obj b)).mapIso
              (asIso (f ⊵ₗ t.obj m))).isIso_hom
          have := hisoR d (c ⊙ₗ t.obj m)
          have hm : μₗ t (J.obj a) m ⊵ᵣ K.obj b ≫ μᵣ t (J.obj a ⊙ₗ m) (K.obj b) ≫
              t.map (BimoduleCategory.middle k (J.obj a) m (K.obj b)).hom =
              (BimoduleCategory.middle k (J.obj a) (t.obj m) (K.obj b)).hom ≫
                J.obj a ⊴ₗ μᵣ t m (K.obj b) ≫ μₗ t (J.obj a) (m ⊙ᵣ K.obj b) := by
            rw [hL, hL, hL', hL']
            exact G.μ_middle a m b
          change μₗ t c m ⊵ᵣ d ≫ μᵣ t (c ⊙ₗ m) d ≫ t.map _ =
            (BimoduleCategory.middle k c (t.obj m) d).hom ≫ c ⊴ₗ μᵣ t m d ≫ μₗ t c (m ⊙ᵣ d)
          rw [← cancel_epi ((f ⊵ₗ t.obj m) ⊵ᵣ K.obj b ≫ (c ⊙ₗ t.obj m) ⊴ᵣ g)]
          simp only [Category.assoc]
          rw [← MonoidalRightAction.action_exchange_assoc,
            ← MonoidalRightAction.comp_actionHomLeft_assoc, μₗ_naturality_left,
            MonoidalRightAction.action_exchange_assoc,
            MonoidalRightAction.comp_actionHomLeft_assoc, μᵣ_naturality_right_assoc,
            μᵣ_naturality_left_assoc, ← t.map_comp, ← t.map_comp,
            BimoduleCategory.middle_naturality_right (k := k) c m g,
            reassoc_of% BimoduleCategory.middle_naturality_left (k := k) f m (K.obj b),
            t.map_comp, reassoc_of% hm,
            reassoc_of% BimoduleCategory.middle_naturality_right (k := k) c (t.obj m) g,
            reassoc_of% BimoduleCategory.middle_naturality_left (k := k) f (t.obj m) (K.obj b),
            ← MonoidalLeftAction.actionHomRight_comp_assoc, μᵣ_naturality_right,
            MonoidalLeftAction.actionHomRight_comp_assoc,
            ← MonoidalLeftAction.action_exchange_assoc, μₗ_naturality_right,
            μₗ_naturality_left_assoc, ← t.map_comp] }
    exact ⟨F, ⟨BimoduleFunctor.isoOfNatIso (Iso.refl G.toFunctor)
      (fun a m ↦ by
        change L.μₗ (J.obj a) m ≫ 𝟙 _ = J.obj a ⊴ₗ 𝟙 _ ≫ μₗ G.toFunctor a m
        simp [hL])
      fun m b ↦ by
        change L'.μᵣ m (K.obj b) ≫ 𝟙 _ = 𝟙 _ ⊵ᵣ K.obj b ≫ μᵣ G.toFunctor m b
        simp [hL']⟩⟩
  exact { }

end Bimodule

end Canon
