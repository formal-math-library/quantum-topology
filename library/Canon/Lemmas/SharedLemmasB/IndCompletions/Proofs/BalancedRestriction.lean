/-
Extension of balanced functors from compact objects.
-/
import Canon.BraidedDualizability.Base.Proofs.Universal
import Canon.Lemmas.SharedLemmasB.IndCompletions.BalancedRestriction

/-!
# Extension of balanced functors from compact objects

Let a monoidal category `C` act on `M` from the right and on `N` from the left, all three locally
finitely presentable and the actions cocontinuous and compatible with compact objects.

* `exists_balancing`: a balancing at compact objects extends to all objects.
* `essSurj_restrictBalanced`: every balanced functor on compact objects with a cocomplete linear
  target is the restriction of a cocontinuous one.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

namespace SharedLemmasB.IndCompletions

/-- Two natural families that agree at an object agree at the objects isomorphic to it. -/
theorem natural_eq_of_iso {X : Type*} [Category* X] {L : Type*} [Category* L] {F G : X ⥤ L}
    (α β : ∀ x, F.obj x ⟶ G.obj x)
    (hα : ∀ {x y} (f : x ⟶ y), F.map f ≫ α y = α x ≫ G.map f)
    (hβ : ∀ {x y} (f : x ⟶ y), F.map f ≫ β y = β x ≫ G.map f) {x y : X} (e : x ≅ y)
    (h : α x = β x) : α y = β y := by
  rw [← cancel_epi (F.map e.hom), hα, hβ, h]

/-- Conjugation with isomorphisms preserves naturality. -/
theorem square_conj {X : Type*} [Category* X] {a a' b b' c c' d d' : X} (p : a ⟶ a') (q : b ⟶ b')
    (r : c ⟶ c') (s : d ⟶ d') (e : a ≅ b) (e' : a' ≅ b') (g : b ⟶ c) (g' : b' ⟶ c') (h : d ≅ c)
    (h' : d' ≅ c') (h₁ : p ≫ e'.hom = e.hom ≫ q) (h₂ : q ≫ g' = g ≫ r)
    (h₃ : s ≫ h'.hom = h.hom ≫ r) :
    p ≫ e'.hom ≫ g' ≫ h'.inv = (e.hom ≫ g ≫ h.inv) ≫ s := by
  have h₄ : r ≫ h'.inv = h.inv ≫ s := by
    rw [Iso.comp_inv_eq, Category.assoc, h₃, h.inv_hom_id_assoc]
  rw [reassoc_of% h₁, reassoc_of% h₂, h₄]
  simp only [Category.assoc]

variable {k : Type u} [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalRightAction C M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction C N]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]

variable [IsLocallyFinitelyPresentable.{u} M] [IsLocallyFinitelyPresentable.{u} N]

section Balancing

variable [IsLocallyFinitelyPresentable.{u} C]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N c)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight C n)]

/-- A natural family of isomorphisms between the two sides of a balancing at compact objects extends
to all objects. -/
theorem exists_balancing {F : M ⥤ N ⥤ L} (hF : IsCocontinuousBilinear k F)
    (β : ∀ (m : Compact M) (c : Compact C) (n : Compact N),
      (F.obj (m.obj ⊙ᵣ c.obj)).obj n.obj ≅ (F.obj m.obj).obj (c.obj ⊙ₗ n.obj))
    (h₁ : ∀ {m m' : Compact M} (f : m ⟶ m') (c n),
      (F.map (f.hom ⊵ᵣ c.obj)).app n.obj ≫ (β m' c n).hom =
        (β m c n).hom ≫ (F.map f.hom).app (c.obj ⊙ₗ n.obj))
    (h₂ : ∀ (m) {c c' : Compact C} (g : c ⟶ c') (n),
      (F.map (m.obj ⊴ᵣ g.hom)).app n.obj ≫ (β m c' n).hom =
        (β m c n).hom ≫ (F.obj m.obj).map (g.hom ⊵ₗ n.obj))
    (h₃ : ∀ (m c) {n n' : Compact N} (h : n ⟶ n'),
      (F.obj (m.obj ⊙ᵣ c.obj)).map h.hom ≫ (β m c n').hom =
        (β m c n).hom ≫ (F.obj m.obj).map (c.obj ⊴ₗ h.hom)) :
    ∃ η : Canon.balanceSource C F ≅ Canon.balanceTarget C F, ∀ m c n,
      ((η.hom.app m.obj).app c.obj).app n.obj = (β m c n).hom := by
  have := isDense_of_isIndCompletion (Checks.CompactFunctors.isIndCompletion_ι (C := M))
  have := isDense_of_isIndCompletion (Checks.CompactFunctors.isIndCompletion_ι (C := N))
  have := isDense_of_isIndCompletion (Checks.CompactFunctors.isIndCompletion_ι (C := C))
  have := fun m => (hF.1 m).2.2
  have := fun n => (hF.2 n).2.2
  let i := (equivSmallModel.{u} (Compact M)).inverse
  let j := (equivSmallModel.{u} (Compact C)).inverse
  let l := (equivSmallModel.{u} (Compact N)).inverse
  obtain ⟨η, hη⟩ := Canon.exists_balanceIso F (i ⋙ compactι M) (j ⋙ compactι C) (l ⋙ compactι N)
    (fun a b c => β (i.obj a) (j.obj b) (l.obj c)) (fun f b c => h₁ (i.map f) _ _)
    (fun a _ _ g c => h₂ _ (j.map g) _) (fun a b _ _ h => h₃ _ _ (l.map h))
  have e₃ (a b) (n : Compact N) : ((η.hom.app (i.obj a).obj).app (j.obj b).obj).app n.obj =
      (β (i.obj a) (j.obj b) n).hom :=
    natural_eq_of_iso (F := compactι N ⋙ F.obj ((i.obj a).obj ⊙ᵣ (j.obj b).obj))
      (G := compactι N ⋙ MonoidalLeftAction.actionLeft N (j.obj b).obj ⋙ F.obj (i.obj a).obj)
      (fun n => ((η.hom.app (i.obj a).obj).app (j.obj b).obj).app n.obj)
      (fun n => (β (i.obj a) (j.obj b) n).hom)
      (fun h => ((η.hom.app (i.obj a).obj).app (j.obj b).obj).naturality h.hom) (h₃ _ _)
      (l.objObjPreimageIso n) (hη a b _)
  have e₂ (a) (c : Compact C) (n : Compact N) : ((η.hom.app (i.obj a).obj).app c.obj).app n.obj =
      (β (i.obj a) c n).hom :=
    natural_eq_of_iso
      (F := compactι C ⋙ MonoidalRightAction.actionLeft C (i.obj a).obj ⋙ F.flip.obj n.obj)
      (G := compactι C ⋙ MonoidalLeftAction.actionRight C n.obj ⋙ F.obj (i.obj a).obj)
      (fun c => ((η.hom.app (i.obj a).obj).app c.obj).app n.obj)
      (fun c => (β (i.obj a) c n).hom)
      (fun g => congrArg (fun t => t.app n.obj) ((η.hom.app (i.obj a).obj).naturality g.hom))
      (fun g => h₂ _ g n) (j.objObjPreimageIso c) (e₃ a _ n)
  exact ⟨η, fun m c n => natural_eq_of_iso
    (F := compactι M ⋙ MonoidalRightAction.actionRight M c.obj ⋙ F.flip.obj n.obj)
    (G := compactι M ⋙ F.flip.obj (c.obj ⊙ₗ n.obj))
    (fun m => ((η.hom.app m.obj).app c.obj).app n.obj) (fun m => (β m c n).hom)
    (fun f => congrArg (fun t => (t.app c.obj).app n.obj) (η.hom.naturality f.hom))
    (fun f => h₁ f c n) (i.objObjPreimageIso m) (e₂ _ c n)⟩

end Balancing

variable [(ObjectProperty.isFinitelyPresentable.{u} C).IsMonoidal] [IsCompactRightAction C M]
  [IsCompactLeftAction C N]

attribute [local instance] rightActionOnCompact leftActionOnCompact

variable [IsLocallyFinitelyPresentable.{u} C]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionRight M c)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} (MonoidalRightAction.actionLeft C m)]
variable [HasColimitsOfSize.{u, u} L] [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorLeft c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (tensorRight c)]
  [∀ c : C, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionLeft N c)]
  [∀ n : N, PreservesColimitsOfSize.{u, u} (MonoidalLeftAction.actionRight C n)]

/-- Every balanced functor on compact objects is the restriction of a cocontinuous one, when the
target is cocomplete. -/
theorem essSurj_restrictBalanced : (restrictBalanced (k := k) C M N L).EssSurj where
  mem_essImage F₀ := by
    have : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
    have : IsLocallyPresentable.{u} M := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
    have : IsLocallyPresentable.{u} N := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
    have := isDense_of_isIndCompletion (Checks.CompactFunctors.isIndCompletion_ι (C := M))
    have := isDense_of_isIndCompletion (Checks.CompactFunctors.isIndCompletion_ι (C := N))
    have := isDense_of_isIndCompletion (Checks.CompactFunctors.isIndCompletion_ι (C := C))
    obtain ⟨F, hF, ⟨e⟩⟩ := exists_isCocontinuousBilinear (I := compactι M) (J := compactι N)
      Checks.CompactFunctors.isIndCompletion_ι ⟨inferInstance, inferInstance, inferInstance⟩
      Checks.CompactFunctors.isIndCompletion_ι ⟨inferInstance, inferInstance, inferInstance⟩
      F₀.isRightExactBilinear
    have := fun m => (hF.1 m).2.2
    have := fun n => (hF.2 n).2.2
    let e' (m : Compact M) (n : Compact N) : (F.obj m.obj).obj n.obj ≅ (F₀.functor.obj m).obj n :=
      (e.app m).app n
    let β (m : Compact M) (c : Compact C) (n : Compact N) :
        (F.obj (m.obj ⊙ᵣ c.obj)).obj n.obj ≅ (F.obj m.obj).obj (c.obj ⊙ₗ n.obj) :=
      e' (m ⊙ᵣ c) n ≪≫ F₀.balancing m c n ≪≫ (e' m (c ⊙ₗ n)).symm
    have n₁ {m m' : Compact M} (f : m ⟶ m') (n : Compact N) : (F.map f.hom).app n.obj ≫
        (e' m' n).hom = (e' m n).hom ≫ (F₀.functor.map f).app n :=
      congrArg (fun t => t.app n) (e.hom.naturality f)
    have n₂ (m : Compact M) {n n' : Compact N} (f : n ⟶ n') : (F.obj m.obj).map f.hom ≫
        (e' m n').hom = (e' m n).hom ≫ (F₀.functor.obj m).map f :=
      (e.hom.app m).naturality f
    obtain ⟨η, hη⟩ := exists_balancing hF β
      (fun {m m'} f c n => square_conj _ _ _ _ (e' (m ⊙ᵣ c) n) (e' (m' ⊙ᵣ c) n) _ _
        (e' m (c ⊙ₗ n)) (e' m' (c ⊙ₗ n)) (n₁ (f ⊵ᵣ c) n)
        (F₀.toOther.balance_naturality_left f c n) (n₁ f (c ⊙ₗ n)))
      (fun m {c c'} g n => square_conj _ _ _ _ (e' (m ⊙ᵣ c) n) (e' (m ⊙ᵣ c') n) _ _
        (e' m (c ⊙ₗ n)) (e' m (c' ⊙ₗ n)) (n₁ (m ⊴ᵣ g) n)
        (F₀.toOther.balance_naturality_middle m g n) (n₂ m (g ⊵ₗ n)))
      (fun m c {n n'} h => square_conj _ _ _ _ (e' (m ⊙ᵣ c) n) (e' (m ⊙ᵣ c) n') _ _
        (e' m (c ⊙ₗ n)) (e' m (c ⊙ₗ n')) (n₂ (m ⊙ᵣ c) h)
        (F₀.toOther.balance_naturality_right m c h) (n₂ m (c ⊴ₗ h)))
    have pent (m : Compact M) (c c' : Compact C) (n : Compact N) :
        ((η.hom.app m.obj).app (c ⊗ c').obj).app n.obj ≫
            (F.obj m.obj).map (αₗ c.obj c'.obj n.obj).hom =
          (F.map (αᵣ m.obj c.obj c'.obj).hom).app n.obj ≫
            ((η.hom.app (m ⊙ᵣ c).obj).app c'.obj).app n.obj ≫
              ((η.hom.app m.obj).app c.obj).app (c' ⊙ₗ n).obj := by
      have a := n₂ m (αₗ c c' n).hom
      have b := n₁ (αᵣ m c c').hom n
      have p := F₀.pentagon m c c' n
      rw [hη, hη, hη]
      refine (cancel_mono (e' m (c ⊙ₗ c' ⊙ₗ n)).hom).1 ?_
      change (((e' (m ⊙ᵣ (c ⊗ c')) n).hom ≫ (F₀.balancing m (c ⊗ c') n).hom ≫
        (e' m ((c ⊗ c') ⊙ₗ n)).inv) ≫ (F.obj m.obj).map (αₗ c c' n).hom.hom) ≫ _ =
          ((F.map (αᵣ m c c').hom.hom).app n.obj ≫ ((e' ((m ⊙ᵣ c) ⊙ᵣ c') n).hom ≫
            (F₀.balancing (m ⊙ᵣ c) c' n).hom ≫ (e' (m ⊙ᵣ c) (c' ⊙ₗ n)).inv) ≫
              (e' (m ⊙ᵣ c) (c' ⊙ₗ n)).hom ≫ (F₀.balancing m c (c' ⊙ₗ n)).hom ≫
                (e' m (c ⊙ₗ c' ⊙ₗ n)).inv) ≫ _
      simp only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id]
      rw [a, Iso.inv_hom_id_assoc, reassoc_of% b, p]
    have tri (m : Compact M) (n : Compact N) :
        ((η.hom.app m.obj).app (𝟙_ (Compact C)).obj).app n.obj ≫
            (F.obj m.obj).map (λₗ[C] n.obj).hom = (F.map (ρᵣ[C] m.obj).hom).app n.obj := by
      have a := n₂ m (λₗ[Compact C] n).hom
      have b := n₁ (ρᵣ[Compact C] m).hom n
      have p := F₀.triangle m n
      rw [hη]
      refine (cancel_mono (e' m n).hom).1 ?_
      change (((e' (m ⊙ᵣ 𝟙_ (Compact C)) n).hom ≫ (F₀.balancing m (𝟙_ (Compact C)) n).hom ≫
        (e' m (𝟙_ (Compact C) ⊙ₗ n)).inv) ≫
          (F.obj m.obj).map (λₗ[Compact C] n).hom.hom) ≫ _ =
            (F.map (ρᵣ[Compact C] m).hom.hom).app n.obj ≫ _
      simp only [Category.assoc]
      rw [a, Iso.inv_hom_id_assoc, b, p]
    let G : Canon.BalancedFunctor k C M N L :=
      { toFunctor := F
        rightExactLinear_left := fun m => isRightExactLinear_iff_other.1 (hF.1 m).isRightExactLinear
        rightExactLinear_right := fun n =>
          isRightExactLinear_iff_other.1 (hF.2 n).isRightExactLinear
        balance := fun m c n => ((η.app m).app c).app n
        balance_naturality_left := fun f c n =>
          congrArg (fun t => (t.app c).app n) (η.hom.naturality f)
        balance_naturality_middle := fun m c c' g n =>
          congrArg (fun t => t.app n) ((η.hom.app m).naturality g)
        balance_naturality_right := fun m c n n' h => ((η.hom.app m).app c).naturality h
        pentagon := Canon.balance_pentagon_of_dense
          ((equivSmallModel.{u} (Compact M)).inverse ⋙ compactι M)
          ((equivSmallModel.{u} (Compact C)).inverse ⋙ compactι C)
          ((equivSmallModel.{u} (Compact N)).inverse ⋙ compactι N)
          (fun m c n => ((η.hom.app m).app c).app n)
          (fun f c n => congrArg (fun t => (t.app c).app n) (η.hom.naturality f))
          (fun m _ _ g n => congrArg (fun t => t.app n) ((η.hom.app m).naturality g))
          (fun m c _ _ h => ((η.hom.app m).app c).naturality h)
          fun x y y' z => pent _ _ _ _
        triangle := Canon.balance_triangle_of_dense
          ((equivSmallModel.{u} (Compact M)).inverse ⋙ compactι M)
          ((equivSmallModel.{u} (Compact N)).inverse ⋙ compactι N)
          (fun m c n => ((η.hom.app m).app c).app n)
          (fun f c n => congrArg (fun t => (t.app c).app n) (η.hom.naturality f))
          (fun m c _ _ h => ((η.hom.app m).app c).naturality h)
          fun x z => tri _ _ }
    refine ⟨⟨BalancedFunctor.ofOther G, hF⟩, ⟨BalancedFunctor.isoMk e fun m c n => ?_⟩⟩
    refine (congrArg (· ≫ _) (hη m c n)).trans ?_
    change (_ ≫ _ ≫ (e' m (c ⊙ₗ n)).inv) ≫ (e' m (c ⊙ₗ n)).hom = (e' (m ⊙ᵣ c) n).hom ≫ _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end SharedLemmasB.IndCompletions
