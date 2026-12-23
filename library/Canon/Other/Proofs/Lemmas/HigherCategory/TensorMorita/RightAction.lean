import Canon.Other.Proofs.HigherCategory.TensorMorita.RelativeTensor

/-!
# The right action as a universal balanced functor

For a bimodule category `M` with right action of `D`, the right action `M × D ⥤ M` exhibits `M`
as a relative tensor product of `M` and the regular module category `D` over `D`.
-/

open CategoryTheory Limits MonoidalCategory
open MonoidalLeftAction MonoidalRightAction

namespace Canon

universe w v₁ v₂ v₃ v u₁ u₂ u₃ u

variable (k : Type w) [CommRing k]
  (C : Type u₁) [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  (M : Type u₃) [Category.{v₃} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

/-- The right action of `D` on `M`, as a balanced functor out of `M` and `D`. -/
def rightActionBalanced : BalancedFunctor k D M D M where
  toFunctor := (MonoidalRightAction.curriedAction D M).flip
  rightExactLinear_left m := BimoduleCategory.right_actionLeft (C := C) (D := D) m
  rightExactLinear_right d := BimoduleCategory.right_actionRight (C := C) (M := M) d
  balance m c n := (MonoidalRightAction.actionAssocIso m c n).symm
  balance_naturality_left {m m'} f c n := by
    change (f ⊵ᵣ c) ⊵ᵣ n ≫ (αᵣ m' c n).inv = (αᵣ m c n).inv ≫ f ⊵ᵣ (c ⊗ n)
    simp
  balance_naturality_middle m c c' g n := by
    change (m ⊴ᵣ g) ⊵ᵣ n ≫ (αᵣ m c' n).inv = (αᵣ m c n).inv ≫ m ⊴ᵣ (g ▷ n)
    simp
  balance_naturality_right m c n n' h := by
    change (m ⊙ᵣ c) ⊴ᵣ h ≫ (αᵣ m c n').inv = (αᵣ m c n).inv ≫ m ⊴ᵣ (c ◁ h)
    simp
  pentagon m c c' n := by
    change (αᵣ m (c ⊗ c') n).inv ≫ m ⊴ᵣ (α_ c c' n).hom =
      (αᵣ m c c').hom ⊵ᵣ n ≫ (αᵣ (m ⊙ᵣ c) c' n).inv ≫ (αᵣ m c (c' ⊗ n)).inv
    simp [Iso.inv_comp_eq, ← MonoidalRightAction.actionHom_associator_assoc]
  triangle m n := by
    change (αᵣ m (𝟙_ D) n).inv ≫ m ⊴ᵣ (λ_ n).hom = (ρᵣ m).hom ⊵ᵣ n
    simp

namespace rightActionBalanced

variable {k C D M} {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L]

lemma postcomp_faithful : ((rightActionBalanced k C D M).postcomp L).Faithful where
  map_injective {G H} η θ h := by
    ext m
    have h' := congrArg (fun t ↦ (t.toNatTrans.app m).app (𝟙_ D)) h
    change η.hom.app (m ⊙ᵣ 𝟙_ D) = θ.hom.app (m ⊙ᵣ 𝟙_ D) at h'
    rw [← cancel_epi (G.obj.map (MonoidalRightAction.actionUnitIso (C := D) m).hom),
      η.hom.naturality, θ.hom.naturality, h']

omit [Preadditive D] [Preadditive M] [Preadditive L] in
/-- Natural families on the image of the right action, commuting with the associators, come from
natural transformations. -/
lemma exists_natTrans (G H : M ⥤ L) (t : ∀ m d, G.obj (m ⊙ᵣ d : M) ⟶ H.obj (m ⊙ᵣ d : M))
    (natM : ∀ {m m' : M} (f : m ⟶ m'),
      G.map (f ⊵ᵣ 𝟙_ D) ≫ t m' (𝟙_ D) = t m (𝟙_ D) ≫ H.map (f ⊵ᵣ 𝟙_ D))
    (natD : ∀ (m : M) (d : D),
      G.map (m ⊴ᵣ (ρ_ d).hom) ≫ t m d = t m (d ⊗ 𝟙_ D) ≫ H.map (m ⊴ᵣ (ρ_ d).hom))
    (comm : ∀ (m : M) (d : D), G.map (αᵣ m d (𝟙_ D)).inv ≫ t m (d ⊗ 𝟙_ D) =
      t (m ⊙ᵣ d) (𝟙_ D) ≫ H.map (αᵣ m d (𝟙_ D)).inv) :
    ∃ η : G ⟶ H, ∀ m d, η.app (m ⊙ᵣ d) = t m d := by
  refine ⟨
    { app := fun m ↦ G.map (MonoidalRightAction.actionUnitIso (C := D) m).inv ≫ t m (𝟙_ D) ≫
        H.map (MonoidalRightAction.actionUnitIso (C := D) m).hom
      naturality := fun m m' f ↦ ?_ }, fun m d ↦ ?_⟩
  · rw [← Functor.map_comp_assoc, ← MonoidalRightAction.actionUnitIso_inv_naturality,
      Functor.map_comp_assoc, reassoc_of% natM, ← Functor.map_comp,
      ← MonoidalRightAction.actionUnitIso_hom_naturality]
    simp
  · have hn := natD m d
    rw [MonoidalRightAction.actionHom_rightUnitor, Functor.map_comp, Functor.map_comp,
      Category.assoc] at hn
    rw [← cancel_epi (G.map (MonoidalRightAction.actionUnitIso (C := D) (m ⊙ᵣ d)).hom),
      ← cancel_epi (G.map (MonoidalRightAction.actionAssocIso m d (𝟙_ D)).hom), hn,
      ← cancel_epi (G.map (MonoidalRightAction.actionAssocIso m d (𝟙_ D)).inv),
      reassoc_of% (comm m d)]
    simp [← Functor.map_comp_assoc, ← Functor.map_comp]

lemma postcomp_full : ((rightActionBalanced k C D M).postcomp L).Full where
  map_surjective {G H} τ := by
    obtain ⟨η, hη⟩ := exists_natTrans G.obj H.obj
      (fun m d ↦ (τ.toNatTrans.app m).app d)
      (fun f ↦ NatTrans.congr_app (τ.toNatTrans.naturality f) (𝟙_ D))
      (fun m d ↦ (τ.toNatTrans.app m).naturality (ρ_ d).hom)
      (fun m d ↦ τ.comm m d (𝟙_ D))
    refine ⟨ObjectProperty.homMk η, ?_⟩
    ext m d
    exact hη m d

/-- The functor `M ⥤ L` obtained from a balanced functor by fixing the unit of `D`. -/
def factor (F : BalancedFunctor k D M D L) : RightExactLinearFunctor k M L :=
  ⟨F.toFunctor.flip.obj (𝟙_ D), F.rightExactLinear_right _⟩

/-- The comparison between a balanced functor and its factorisation through the right action. -/
def factorIso (F : BalancedFunctor k D M D L) (m : M) (d : D) :
    (F.toFunctor.obj (m ⊙ᵣ d)).obj (𝟙_ D) ≅ (F.toFunctor.obj m).obj d :=
  F.balance m d (𝟙_ D) ≪≫ (F.toFunctor.obj m).mapIso (ρ_ d)

lemma factorIso_comm (F : BalancedFunctor k D M D L) (m : M) (c n : D) :
    (F.toFunctor.map (MonoidalRightAction.actionAssocIso m c n).inv).app (𝟙_ D) ≫
        (factorIso F m (c ⊗ n)).hom =
      (factorIso F (m ⊙ᵣ c) n).hom ≫ (F.balance m c n).hom := by
  have hp := F.pentagon m c n (𝟙_ D)
  have hn := F.balance_naturality_right m c (ρ_ n).hom
  have hr : (ρ_ (c ⊗ n)).hom = (α_ c n (𝟙_ D)).hom ≫ c ◁ (ρ_ n).hom := by simp
  change (F.balance m (c ⊗ n) (𝟙_ D)).hom ≫ (F.toFunctor.obj m).map (α_ c n (𝟙_ D)).hom =
    (F.toFunctor.map (MonoidalRightAction.actionAssocIso m c n).hom).app (𝟙_ D) ≫
      (F.balance (m ⊙ᵣ c) n (𝟙_ D)).hom ≫ (F.balance m c (n ⊗ 𝟙_ D)).hom at hp
  change (F.toFunctor.obj (m ⊙ᵣ c)).map (ρ_ n).hom ≫ (F.balance m c n).hom =
    (F.balance m c (n ⊗ 𝟙_ D)).hom ≫ (F.toFunctor.obj m).map (c ◁ (ρ_ n).hom) at hn
  simp only [factorIso, Iso.trans_hom, Functor.mapIso_hom, Category.assoc, hr, Functor.map_comp,
    reassoc_of% hp, hn]
  rw [← Category.assoc, ← NatTrans.comp_app, ← Functor.map_comp]
  simp

lemma postcomp_essSurj : ((rightActionBalanced k C D M).postcomp L).EssSurj where
  mem_essImage F := by
    refine ⟨factor F,
      ⟨⟨⟨NatTrans.mk (fun m ↦ NatTrans.mk (fun d ↦ (factorIso F m d).hom) ?_) ?_, ?_⟩,
        ⟨NatTrans.mk (fun m ↦ NatTrans.mk (fun d ↦ (factorIso F m d).inv) ?_) ?_, ?_⟩, ?_, ?_⟩⟩⟩
    · intro d d' h
      change (F.toFunctor.map (m ⊴ᵣ h)).app (𝟙_ D) ≫ (factorIso F m d').hom =
        (factorIso F m d).hom ≫ (F.toFunctor.obj m).map h
      simp only [factorIso, Iso.trans_hom, Functor.mapIso_hom,
        reassoc_of% (F.balance_naturality_middle m h (𝟙_ D)), Category.assoc,
        ← Functor.map_comp]
      change _ ≫ (F.toFunctor.obj m).map (h ▷ 𝟙_ D ≫ _) = _
      simp
    · intro m m' f
      ext d
      change (F.toFunctor.map (f ⊵ᵣ d)).app (𝟙_ D) ≫ (factorIso F m' d).hom =
        (factorIso F m d).hom ≫ (F.toFunctor.map f).app d
      simp [factorIso, reassoc_of% (F.balance_naturality_left f d (𝟙_ D))]
    · intro m c n
      exact factorIso_comm F m c n
    · intro d d' h
      change (F.toFunctor.obj m).map h ≫ (factorIso F m d').inv =
        (factorIso F m d).inv ≫ (F.toFunctor.map (m ⊴ᵣ h)).app (𝟙_ D)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      simp only [factorIso, Iso.trans_hom, Functor.mapIso_hom,
        reassoc_of% (F.balance_naturality_middle m h (𝟙_ D)), Category.assoc,
        ← Functor.map_comp]
      change _ = _ ≫ (F.toFunctor.obj m).map (h ▷ 𝟙_ D ≫ _)
      simp
    · intro m m' f
      ext d
      change (F.toFunctor.map f).app d ≫ (factorIso F m' d).inv =
        (factorIso F m d).inv ≫ (F.toFunctor.map (f ⊵ᵣ d)).app (𝟙_ D)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      simp [factorIso, reassoc_of% (F.balance_naturality_left f d (𝟙_ D))]
    · intro m c n
      change (F.balance m c n).hom ≫ (factorIso F m (c ⊗ n)).inv =
        (factorIso F (m ⊙ᵣ c) n).inv ≫
          (F.toFunctor.map (MonoidalRightAction.actionAssocIso m c n).inv).app (𝟙_ D)
      rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
      exact (factorIso_comm F m c n).symm
    · ext m d
      exact (factorIso F m d).hom_inv_id
    · ext m d
      exact (factorIso F m d).inv_hom_id

end rightActionBalanced

lemma isRelativeTensor_rightActionBalanced
    (M : Type u₃) [Category.{v₃} M] [Abelian M] [Linear k M]
    [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M] :
    (rightActionBalanced k C D M).IsRelativeTensor := fun _ ↦
  { faithful := rightActionBalanced.postcomp_faithful
    full := rightActionBalanced.postcomp_full
    essSurj := rightActionBalanced.postcomp_essSurj }

end Canon
