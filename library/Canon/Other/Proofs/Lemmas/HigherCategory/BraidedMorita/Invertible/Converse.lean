import Canon.Other.Proofs.Category.Center.QuantumDouble
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Fusion
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Invertible
import Canon.Other.Proofs.HigherCategory.BraidedMorita.Nondegenerate
import Canon.Other.Proofs.Lemmas.Category.BalancedVectorSpaces.DeligneKelly
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Basic
import Canon.Other.Proofs.Lemmas.Category.IndFiniteSemisimple.Centralizer
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.BimoduleActions
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.CompositeTransfer
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.Invertible.ScalarRetract

/-!
# Invertible braided fusion categories are non-degenerate

Let a braided fusion category `A` have a product `P` with some `A'` which is equivalent to vector
spaces by central algebras `C` and `D`, and let `z` be transparent in `A`. Then `z' = box (z, 𝟙)` is
transparent in `P`, so in the composite `X ≅ id P` its two images in the centre agree. As `C` and
`D` compose to vector spaces the other way, this makes the first image a retract of a vector
space, hence so is `z'`, and `z` is a sum of units. Neither characteristic zero nor an
algebraically closed field is needed.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*.
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open MonoidalLeftAction MonoidalRightAction
open scoped CategoryTheory.Prod

namespace Canon

universe w u v₁ u₁ v₂ u₂

variable {k : Type w} [Field k]

/-- A transparent object of the first factor is transparent in a product. -/
theorem BraidedTensorCatProduct.braiding_braiding_eq_id {A A' P : BraidedTensorCat.{w, w, u} k}
    (π : BraidedTensorCatProduct A A' P) {z : A.carrier}
    (hz : ∀ y, (β_ z y).hom ≫ (β_ y z).hom = 𝟙 _) (p : P.carrier) :
    (β_ (π.box.obj (z, 𝟙_ _)) p).hom ≫ (β_ p (π.box.obj (z, 𝟙_ _))).hom = 𝟙 _ := by
  let z' := π.box.obj (z, 𝟙_ _)
  have := P.isLocallyPresentable
  refine π.isDeligneKellyProduct.app_eq (P.isCocontinuousLinear_tensorLeft z')
    (P.isCocontinuousLinear_tensorLeft z') (fun p ↦ (β_ z' p).hom ≫ (β_ p z').hom) (fun p ↦ 𝟙 _)
    (fun {p p'} f ↦ by
      change z' ◁ f ≫ _ = (_ ≫ _) ≫ z' ◁ f
      rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left,
        Category.assoc])
    (fun f ↦ (Category.comp_id _).trans (Category.id_comp _).symm) (fun x ↦ ?_) p
  change (β_ z' (π.box.obj x)).hom ≫ (β_ (π.box.obj x) z').hom = 𝟙 _
  rw [← cancel_mono (μ π.box (z, 𝟙_ _) x), Category.assoc, ← π.map_braiding x (z, 𝟙_ _),
    ← reassoc_of% π.map_braiding (z, 𝟙_ _) x, ← π.box.map_comp]
  have h : Prod.mkHom (β_ z x.1).hom (β_ (𝟙_ A'.carrier) x.2).hom ≫
      Prod.mkHom (β_ x.1 z).hom (β_ x.2 (𝟙_ A'.carrier)).hom = 𝟙 ((z, 𝟙_ A'.carrier) ⊗ x) :=
    Prod.ext (hz x.1) (by simp [braiding_tensorUnit_left, braiding_tensorUnit_right])
  rw [h, π.box.map_id, Category.comp_id, Category.id_comp]

/-- A non-zero vector space has the line as a retract. -/
private theorem nonempty_retract_line {V : ModuleCat.{w} k} (hV : ¬ IsZero V) :
    Nonempty (Retract (𝟙_ (ModuleCat.{w} k)) V) := by
  have : Nontrivial V := not_subsingleton_iff_nontrivial.1 fun h ↦
    hV (ModuleCat.isZero_of_subsingleton V)
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  obtain ⟨g, hg⟩ := (LinearMap.toSpanSingleton k V x).exists_leftInverse_of_injective
    (LinearMap.ker_toSpanSingleton k hx)
  exact ⟨⟨ModuleCat.ofHom (LinearMap.toSpanSingleton k V x), ModuleCat.ofHom g,
    ModuleCat.hom_ext hg⟩⟩

/-- If vector spaces are a composite through a tensor category `Y`, some cocontinuous functor from
`Y` to vector spaces is non-zero at the unit. -/
theorem TensorCat.exists_retract_of_composite {Y : TensorCat.{w, w, w + 1} k}
    {N : TensorCatBimodule (BraidedTensorCat.vect k).toTensorCat Y}
    {M : TensorCatBimodule Y (BraidedTensorCat.vect k).toTensorCat}
    {T : BimoduleBalancedFunctor k (BraidedTensorCat.vect k).carrier Y.carrier
      (BraidedTensorCat.vect k).carrier N.carrier M.carrier
      (BraidedTensorCat.vect k).toTensorCat.regularBimodule.carrier}
    (hT : T.toBalancedFunctor.IsBalancedDeligneKellyProduct) :
    ∃ F : Y.carrier ⥤ ModuleCat.{w} k, IsCocontinuousLinear k F ∧
      Nonempty (Retract (𝟙_ (ModuleCat.{w} k)) (F.obj (𝟙_ _))) := by
  obtain ⟨n, m, h⟩ : ∃ n m, ¬ IsZero ((T.toFunctor.obj n).obj m) := by
    by_contra! h
    let V := (BraidedTensorCat.vect k).toTensorCat.regularBimodule
    have := V.isLocallyPresentable
    have hid : IsCocontinuousLinear k (𝟭 V.carrier) :=
      ⟨inferInstance, inferInstance, inferInstance⟩
    have e := congr_app (hT.natTrans_ext hid hid (α := 𝟙 (𝟭 V.carrier)) (β := 0) fun n m ↦
      (h n m).eq_of_src _ _) (ModuleCat.of k k)
    have e' : (𝟙 (ModuleCat.of k k) : _ ⟶ _).hom (1 : k) = (0 : ModuleCat.of k k ⟶ _).hom 1 :=
      congrArg (fun f : ModuleCat.of k k ⟶ ModuleCat.of k k ↦ f.hom (1 : k)) e
    simp at e'
  obtain ⟨r⟩ := nonempty_retract_line (k := k) h
  exact ⟨actionRight Y.carrier m ⋙ T.toFunctor.obj n,
    (M.isCocontinuousLinear_left' m).comp (hT.isCocontinuousBilinear.cocontinuousLinear_left n),
    ⟨r.trans (Retract.ofIso ((T.toFunctor.obj n).mapIso (λₗ m).symm))⟩⟩

/-- A crossing past the action of the algebra. -/
private abbrev crossAction {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X] {M : Type u₂}
    [Category.{v₂} M] [MonoidalLeftAction X M] {a x : X} (σ : a ⊗ x ⟶ x ⊗ a) (m : M) :
    a ⊙ₗ (x ⊙ₗ m) ⟶ x ⊙ₗ (a ⊙ₗ m) :=
  (αₗ a x m).inv ≫ σ ⊵ₗ m ≫ (αₗ x a m).hom

/-- Crossings past the action are natural in the crossing object. -/
private lemma crossAction_naturality {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction X M] {a a' x : X} {f : a ⟶ a'}
    {σ : a ⊗ x ⟶ x ⊗ a} {σ' : a' ⊗ x ⟶ x ⊗ a'} (h : f ▷ x ≫ σ' = σ ≫ x ◁ f) (m : M) :
    f ⊵ₗ (x ⊙ₗ m) ≫ crossAction σ' m = crossAction σ m ≫ x ⊴ₗ (f ⊵ₗ m) := by
  simp only [crossAction, Category.assoc, MonoidalLeftAction.actionHomLeft_action,
    Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc, h]
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc]
  simp [MonoidalLeftAction.whiskerLeft_actionHomLeft]

/-- The crossing of the unit past the action is given by the unitors. -/
private lemma crossAction_unit {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
    {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction X M] (x : X) (m : M) :
    crossAction ((λ_ x).hom ≫ (ρ_ x).inv) m ≫ x ⊴ₗ (λₗ m).hom = (λₗ (x ⊙ₗ m)).hom := by
  simp [crossAction]
  rw [← MonoidalLeftAction.rightUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
    Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft, Category.comp_id]

/-- Vector spaces in the centre act as vector spaces: compatibly with morphisms of bimodules and
with crossings. -/
private lemma exists_scalars_action {X Q : TensorCat.{w, w, u} k} (M : TensorCatBimodule X Q)
    (S : ModuleCat.{w} k ⥤ X.carrier) (hS : IsCocontinuousLinear k S)
    (σ : ∀ V x, S.obj V ⊗ x ⟶ x ⊗ S.obj V)
    (hσ : ∀ {V V'} (v : V ⟶ V') x, S.map v ▷ x ≫ σ V' x = σ V x ≫ x ◁ S.map v)
    (e : S.obj (𝟙_ _) ≅ 𝟙_ X.carrier)
    (he : ∀ x, e.hom ▷ x ≫ ((λ_ x).hom ≫ (ρ_ x).inv) = σ _ x ≫ x ◁ e.hom)
    (S' : ModuleCat.{w} k ⥤ Q.carrier) (hS' : IsCocontinuousLinear k S')
    (e' : S'.obj (𝟙_ _) ≅ 𝟙_ Q.carrier) :
    ∃ W : ∀ (m : M.carrier) (V : ModuleCat.{w} k), S.obj V ⊙ₗ m ≅ m ⊙ᵣ S'.obj V,
      (∀ {m m' : M.carrier} (f : m ⟶ m') V,
        CommSq (W m V).hom (S.obj V ⊴ₗ f) (f ⊵ᵣ S'.obj V) (W m' V).hom) ∧
      ∀ (x : X.carrier) (m : M.carrier) V,
        CommSq (W (x ⊙ₗ m) V).hom (crossAction (σ V x) m)
          (BimoduleCategory.middle k x m (S'.obj V)).hom (x ⊴ₗ (W m V).hom) := by
  let F : M.carrier → ModuleCat.{w} k ⥤ M.carrier := fun m ↦
    S ⋙ MonoidalLeftAction.actionRight X.carrier m
  let G : M.carrier → ModuleCat.{w} k ⥤ M.carrier := fun m ↦
    S' ⋙ MonoidalRightAction.actionLeft Q.carrier m
  have hF : ∀ m, IsCocontinuousLinear k (F m) := fun m ↦ hS.comp (M.isCocontinuousLinear_left' m)
  have hG : ∀ m, IsCocontinuousLinear k (G m) := fun m ↦
    hS'.comp (M.isCocontinuousLinear_right' m)
  let e₀ : ∀ m : M.carrier, S.obj (𝟙_ _) ⊙ₗ m ≅ m ⊙ᵣ S'.obj (𝟙_ _) := fun m ↦
    (MonoidalLeftAction.actionRight X.carrier m).mapIso e ≪≫ (λₗ m) ≪≫ (ρᵣ m).symm ≪≫
      (MonoidalRightAction.actionLeft Q.carrier m).mapIso e'.symm
  let W : ∀ m, F m ≅ G m := fun m ↦ CocontinuousModule.extendIso (hF m) (hG m) (e₀ m)
  let Wa : ∀ (m : M.carrier) V, S.obj V ⊙ₗ m ⟶ m ⊙ᵣ S'.obj V := fun m V ↦ (W m).hom.app V
  have hW₀ : ∀ m, Wa m (ModuleCat.of k k) = (e₀ m).hom := fun m ↦
    CocontinuousModule.extend_app_line (hF m) (hG m) _
  have hv : ∀ m {V V'} (v : V ⟶ V'),
      S.map v ⊵ₗ m ≫ Wa m V' = Wa m V ≫ m ⊴ᵣ S'.map v :=
    fun m _ _ v ↦ (W m).hom.naturality v
  refine ⟨fun m V ↦ (W m).app V, fun {m m'} f V ↦ ⟨?_⟩, fun x m V ↦ ⟨?_⟩⟩
  · refine congr_app (CocontinuousModule.natTrans_ext (G := F m) (G' := G m')
      (η := { app := fun V ↦ Wa m V ≫ f ⊵ᵣ S'.obj V
              naturality := fun V V' v ↦ ?_ })
      (θ := { app := fun V ↦ S.obj V ⊴ₗ f ≫ Wa m' V
              naturality := fun V V' v ↦ ?_ }) (hF m) ?_) V
    · change S.map v ⊵ₗ m ≫ _ ≫ _ = (_ ≫ _) ≫ m' ⊴ᵣ S'.map v
      rw [reassoc_of% hv m v, Category.assoc, MonoidalRightAction.action_exchange]
    · change S.map v ⊵ₗ m ≫ _ ≫ _ = (_ ≫ _) ≫ m' ⊴ᵣ S'.map v
      rw [← MonoidalLeftAction.action_exchange_assoc, hv m' v, Category.assoc]
    · change Wa m (ModuleCat.of k k) ≫ f ⊵ᵣ S'.obj (𝟙_ _) =
        S.obj (𝟙_ _) ⊴ₗ f ≫ Wa m' (ModuleCat.of k k)
      rw [hW₀, hW₀]
      change (e.hom ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ e'.inv) ≫ _ =
        _ ≫ e.hom ⊵ₗ m' ≫ (λₗ m').hom ≫ (ρᵣ m').inv ≫ m' ⊴ᵣ e'.inv
      simp only [Category.assoc]
      rw [MonoidalRightAction.action_exchange,
        MonoidalRightAction.actionUnitIso_inv_naturality_assoc f,
        MonoidalLeftAction.actionUnitIso_hom_naturality_assoc f,
        ← MonoidalLeftAction.action_exchange_assoc]
  · refine congr_app (CocontinuousModule.natTrans_ext (G := F (x ⊙ₗ m))
      (G' := G m ⋙ MonoidalLeftAction.actionLeft M.carrier x)
      (η := { app := fun V ↦ Wa (x ⊙ₗ m) V ≫
                (BimoduleCategory.middle k x m (S'.obj V)).hom
              naturality := fun V V' v ↦ ?_ })
      (θ := { app := fun V ↦ crossAction (σ V x) m ≫ x ⊴ₗ Wa m V
              naturality := fun V V' v ↦ ?_ }) (hF _) ?_) V
    · change S.map v ⊵ₗ (x ⊙ₗ m) ≫ _ ≫ _ = (_ ≫ _) ≫ x ⊴ₗ (m ⊴ᵣ S'.map v)
      rw [reassoc_of% hv (x ⊙ₗ m) v, Category.assoc, BimoduleCategory.middle_naturality_right]
    · change S.map v ⊵ₗ (x ⊙ₗ m) ≫ _ ≫ _ = (_ ≫ _) ≫ x ⊴ₗ (m ⊴ᵣ S'.map v)
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (crossAction_naturality (hσ v x) m)).trans ((Category.assoc _ _ _).trans
          ((congrArg (_ ≫ ·) ((MonoidalLeftAction.actionHomRight_comp _ _ _).symm.trans
            ((congrArg (x ⊴ₗ ·) (hv m v)).trans
              (MonoidalLeftAction.actionHomRight_comp _ _ _)))).trans
              (Category.assoc _ _ _).symm)))
    · change Wa _ (ModuleCat.of k k) ≫ _ =
        crossAction (σ (𝟙_ _) x) m ≫ x ⊴ₗ Wa m (ModuleCat.of k k)
      rw [hW₀, hW₀]
      change (e.hom ⊵ₗ (x ⊙ₗ m) ≫ (λₗ (x ⊙ₗ m)).hom ≫ (ρᵣ (x ⊙ₗ m)).inv ≫
          (x ⊙ₗ m) ⊴ᵣ e'.inv) ≫ (BimoduleCategory.middle k x m (S'.obj (𝟙_ _))).hom =
        _ ≫ x ⊴ₗ (e.hom ⊵ₗ m ≫ (λₗ m).hom ≫ (ρᵣ m).inv ≫ m ⊴ᵣ e'.inv)
      have hρ : (ρᵣ (x ⊙ₗ m)).inv ≫ (BimoduleCategory.middle k x m (𝟙_ Q.carrier)).hom =
          x ⊴ₗ (ρᵣ m).inv := by
        rw [Iso.inv_comp_eq, ← BimoduleCategory.triangle_right (k := k) x m, Category.assoc,
          ← MonoidalLeftAction.actionHomRight_comp, Iso.hom_inv_id,
          MonoidalLeftAction.actionHomRight_id, Category.comp_id]
      simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc]
      rw [BimoduleCategory.middle_naturality_right, reassoc_of% hρ,
        ← reassoc_of% crossAction_naturality (he x) m, reassoc_of% crossAction_unit x m]

/-- The centring at an acted object is the centring followed by the middle, across the
crossing. -/
private lemma CenteredStructure.commSq_left_action {A : Type u₁} [Category.{v₁} A]
    [MonoidalCategory A] {C : Type u₂} [Category.{v₂} C] [MonoidalCategory C] [Preadditive C]
    [Linear k C] {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
    {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {G : A ⥤ DrinfeldCenter D} [G.Monoidal]
    {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
    [MonoidalRightAction D M] [BimoduleCategory k C D M] (η : CenteredStructure k F G M) (a : A)
    (c : C) (m : M) :
    CommSq (η.iso a (c ⊙ₗ m)).hom (crossAction ((F.obj a).2.β c).hom m)
      (BimoduleCategory.middle k c m (G.obj a).1).hom (c ⊴ₗ (η.iso a m).hom) :=
  ⟨by simp [η.iso_left_action a c m, crossAction]⟩

/-- Two factorisations through an isomorphism differ by the comparison of their middle terms. -/
private lemma comp_eq_of_factor {C : Type u₁} [Category.{v₁} C] {a a' b l r c : C} {i : a ≅ b}
    {j : a ⟶ c} (p : a ≅ a') (u : a' ≅ l) {u' : a' ⟶ r} {x : l ⟶ b} {y : r ⟶ c} {v : l ⟶ r}
    (hi : i.hom = p.hom ≫ u.hom ≫ x) (hj : j = p.hom ≫ u' ≫ y) (hu : u.hom ≫ v = u') :
    v ≫ y = x ≫ i.inv ≫ j := by
  rw [← cancel_epi u.hom, ← cancel_epi p.hom, reassoc_of% hu, ← hj, ← reassoc_of% hi,
    Iso.hom_inv_id_assoc]

/-- Conjugating an isomorphism which respects crossings gives one which does. -/
private lemma crossing_trans {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {q a b L R : C}
    {σL : L ⊗ q ⟶ q ⊗ L} {σR : R ⊗ q ⟶ q ⊗ R} {cL : a ⊗ q ⟶ q ⊗ a} {cR : b ⊗ q ⟶ q ⊗ b}
    (l : L ≅ a) (r : R ≅ b) (f : L ≅ R) (hl : σL ≫ q ◁ l.hom = l.hom ▷ q ≫ cL)
    (hr : σR ≫ q ◁ r.hom = r.hom ▷ q ≫ cR) (hf : f.hom ▷ q ≫ σR = σL ≫ q ◁ f.hom) :
    cL ≫ q ◁ (l.symm ≪≫ f ≪≫ r).hom = (l.symm ≪≫ f ≪≫ r).hom ▷ q ≫ cR := by
  simp [← cancel_epi (l.hom ▷ q), ← reassoc_of% hl, ← hr, reassoc_of% hf]

/-- Along an equivalence with the identity algebra, a transparent object has isomorphic images in
the centre. -/
theorem CentralAlgebraEquivalence.exists_iso_left_right {P : BraidedTensorCat.{w, w, u} k}
    {X : CentralAlgebra P P} (e : CentralAlgebraEquivalence X (CentralAlgebra.id P)) {z : P.carrier}
    (hz : ∀ p, (β_ z p).hom ≫ (β_ p z).hom = 𝟙 _) :
    Nonempty (X.central.left.obj z ≅ X.central.right.obj z) := by
  obtain ⟨T, hT, -, -⟩ := e.hom_inv
  let N := e.inv
  let θ : ∀ n : N.carrier, n ⊙ᵣ (X.central.left.obj z).1 ≅ n ⊙ᵣ (X.central.right.obj z).1 :=
    fun n ↦ (N.centeredLeft.iso z n).symm ≪≫ N.centeredRight.iso z n
  refine BimoduleBalancedFunctor.exists_iso_center (M := e.hom.toTensorCatBimodule)
    (N := N.toTensorCatBimodule) (T := T) hT θ
    (fun {n n'} f ↦ ((CommSq.horiz_inv (f := N.centeredLeft.iso z n)
      (i := N.centeredLeft.iso z n') ⟨(N.centeredLeft.naturality_right z f).symm⟩).horiz_comp
        ⟨(N.centeredRight.naturality_right z f).symm⟩).w.symm)
    (fun (d : P.carrier) n ↦ ?_) fun n y ↦ ?_
  · let _ : MonoidalLeftAction P.carrier N.carrier := N.leftAction
    let _ : BimoduleCategory k P.carrier X.carrier N.carrier := N.bimodule
    have hb : (β_ z d).hom = (β_ d z).inv := by
      rw [← cancel_mono (β_ d z).hom, hz, Iso.inv_hom_id]
    have hQ : crossAction (β_ z d).hom n = crossAction (β_ d z).inv n :=
      congrArg (fun b ↦ crossAction b n) hb
    have hR := N.centeredRight.commSq_left_action z d n
    have h := ((CommSq.horiz_inv (f := N.centeredLeft.iso z (d ⊙ₗ n))
      (i := (MonoidalLeftAction.actionLeft N.carrier d).mapIso (N.centeredLeft.iso z n))
      (N.centeredLeft.commSq_left_action z d n)).horiz_comp
        (show CommSq (N.centeredRight.iso z (d ⊙ₗ n)).hom
          (crossAction (β_ z d).hom n)
          (BimoduleCategory.middle k d n _).hom (d ⊴ₗ (N.centeredRight.iso z n).hom) from
            hQ ▸ hR)).w
    exact h.trans (congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm)
  · refine (comp_eq_of_factor (i := N.centeredLeft.iso z (n ⊙ᵣ y))
      (j := (N.centeredRight.iso z (n ⊙ᵣ y)).hom)
      (BimoduleCategory.middle k ((CentralAlgebra.id P).central.left.obj z).1 n y).symm
      ((MonoidalRightAction.actionRight N.carrier y).mapIso (N.centeredLeft.iso z n))
      (N.centeredLeft.iso_right_action z n y) (N.centeredRight.iso_right_action z n y)
      ((MonoidalRightAction.comp_actionHomLeft _ _ _).symm.trans
        (congrArg (· ⊵ᵣ y) (Iso.hom_inv_id_assoc _ _)))).trans ?_
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))

/-- Along an equivalence with the identity algebra, an object whose first image is a retract of a
vector space in the centre is itself a retract of one. -/
theorem CentralAlgebraEquivalence.exists_retract {P : BraidedTensorCat.{w, w, u} k}
    {X : CentralAlgebra P P} (e : CentralAlgebraEquivalence X (CentralAlgebra.id P)) {z : P.carrier}
    (RX : ModuleCat.{w} k ⥤ DrinfeldCenter X.carrier) [RX.Monoidal]
    (hRX : IsCocontinuousLinear k (RX ⋙ DrinfeldCenter.forget X.carrier))
    (RP : ModuleCat.{w} k ⥤ DrinfeldCenter P.carrier) [RP.Monoidal]
    (hRP : IsCocontinuousLinear k (RP ⋙ DrinfeldCenter.forget P.carrier))
    {V : ModuleCat.{w} k} (r : Retract (X.central.left.obj z) (RX.obj V)) :
    Nonempty (Retract z (RP.obj V).1) := by
  obtain ⟨T, hT, -, -⟩ := e.inv_hom
  let M := e.hom
  let L := X.central.left.obj z
  obtain ⟨W, hWn, hWl⟩ := exists_scalars_action (M := M.toTensorCatBimodule)
    (RX ⋙ DrinfeldCenter.forget X.carrier) hRX (fun V x ↦ ((RX.obj V).2.β x).hom)
    (fun v x ↦ (RX.map v).comm x)
    ((DrinfeldCenter.forget X.carrier).mapIso (Functor.Monoidal.εIso RX).symm)
    (fun x ↦ (Functor.Monoidal.εIso RX).inv.comm x)
    (RP ⋙ DrinfeldCenter.forget P.carrier : ModuleCat.{w} k ⥤ (CentralAlgebra.id P).carrier) hRP
    ((DrinfeldCenter.forget P.carrier).mapIso (Functor.Monoidal.εIso RP).symm)
  let R := fun m : M.carrier ↦ (Retract.ofIso (M.centeredLeft.iso z m).symm).trans
    (((r.map (DrinfeldCenter.forget X.carrier)).map
      (MonoidalLeftAction.actionRight X.carrier m)).trans (Retract.ofIso (W m V)))
  have hn := fun {m m' : M.carrier} (f : m ⟶ m') ↦
    (CommSq.mk (M.centeredLeft.naturality_right z f).symm :
      CommSq (M.centeredLeft.iso z m).hom (L.1 ⊴ₗ f) _ (M.centeredLeft.iso z m').hom)
  have hg : ∀ {Z Z' : DrinfeldCenter X.carrier} (g : Z ⟶ Z') {m m' : M.carrier} (f : m ⟶ m'),
      CommSq (g.f ⊵ₗ m) (Z.1 ⊴ₗ f) (Z'.1 ⊴ₗ f) (g.f ⊵ₗ m') :=
    fun g _ _ f ↦ ⟨(MonoidalLeftAction.action_exchange g.f f).symm⟩
  have hc : ∀ {Z Z' : DrinfeldCenter X.carrier} (g : Z ⟶ Z') (x : X.carrier) (m : M.carrier),
      CommSq (g.f ⊵ₗ (x ⊙ₗ m)) (crossAction (Z.2.β x).hom m) (crossAction (Z'.2.β x).hom m)
        (x ⊴ₗ (g.f ⊵ₗ m)) :=
    fun g x m ↦ ⟨crossAction_naturality (g.comm x) m⟩
  obtain ⟨g, hgι⟩ := BimoduleBalancedFunctor.exists_represents (M := e.inv.toTensorCatBimodule)
    (N := M.toTensorCatBimodule) (T := T) hT (fun m ↦ (R m).i)
    (fun {m m'} f ↦ ((CommSq.horiz_inv (f := M.centeredLeft.iso z m)
      (i := M.centeredLeft.iso z m') (hn f)).horiz_comp
        ((hg r.i f).horiz_comp (hWn f V))).w.symm)
    (fun x m ↦ ((CommSq.horiz_inv (f := M.centeredLeft.iso z (x ⊙ₗ m))
      (i := (MonoidalLeftAction.actionLeft M.carrier x).mapIso (M.centeredLeft.iso z m))
      (M.centeredLeft.commSq_left_action z x m)).horiz_comp
        ((hc r.i x m).horiz_comp (hWl x m V))).w.trans
          (congrArg (_ ≫ ·)
            ((congrArg (_ ≫ ·) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm).trans
              (MonoidalLeftAction.actionHomRight_comp _ _ _).symm)))
  obtain ⟨g', hgπ⟩ := BimoduleBalancedFunctor.exists_represents (M := e.inv.toTensorCatBimodule)
    (N := M.toTensorCatBimodule) (T := T) hT (fun m ↦ (R m).r)
    (fun {m m'} f ↦ (((CommSq.horiz_inv (f := W m V) (i := W m' V) (hWn f V)).horiz_comp
      (hg r.r f)).horiz_comp (hn f)).w.symm)
    (fun x m ↦ (((CommSq.horiz_inv (f := W (x ⊙ₗ m) V)
      (i := (MonoidalLeftAction.actionLeft M.carrier x).mapIso (W m V))
      (hWl x m V)).horiz_comp (hc r.r x m)).horiz_comp
        (M.centeredLeft.commSq_left_action z x m)).w.trans
          (congrArg (_ ≫ ·)
            ((congrArg (· ≫ _) (MonoidalLeftAction.actionHomRight_comp _ _ _).symm).trans
              (MonoidalLeftAction.actionHomRight_comp _ _ _).symm)))
  have h : (fun m ↦ (R m).i ≫ (R m).r) = fun m ↦ 𝟙 _ := funext fun m ↦ (R m).retract
  have hgg := hgι.comp hgπ
  rw [h] at hgg
  exact ⟨⟨g, g', hgg.unique hT (BimoduleBalancedFunctor.Represents.id (T := T) z)⟩⟩

/-- A morphism from a compact object to the value of a cocontinuous functor at a vector space which
is non-zero has a non-zero component at the line. -/
private theorem exists_ne_zero_line {L : Type u} [Category.{w} L] [Abelian L] [Linear k L]
    [IsIndFiniteSemisimple k L] {G : ModuleCat.{w} k ⥤ L} (hG : IsCocontinuousLinear k G) {S : L}
    [IsFinitelyPresentable.{w} S] {V : ModuleCat.{w} k} {g : S ⟶ G.obj V} (hg : g ≠ 0) :
    ∃ g' : S ⟶ G.obj (ModuleCat.of k k), g' ≠ 0 := by
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := L)
  have := IsIndFiniteSemisimple.hasColimits k (M := L)
  by_contra! h
  exact hg (eq_zero_of_comp_cofanProj
    (CocontinuousModule.isColimitMapPoint hG V (Module.Basis.ofVectorSpace k V)) g fun i ↦ h _)

/-- An invertible braided fusion category is non-degenerate.

See more: Brochier, Jordan, Safronov, Snyder, *Invertible braided tensor categories*. -/
theorem BraidedTensorCat.IsInvertible.isNondegenerate {A : BraidedTensorCat.{w, w, w + 1} k}
    (hA : A.IsBraidedFusion) (h : A.IsInvertible) : A.IsNondegenerate := by
  intro z hzc hz
  obtain ⟨A', P, π, C, D, X, Y, ⟨γX⟩, ⟨eX⟩, ⟨γY⟩, ⟨eY⟩⟩ := h
  let z' := π.box.obj (z, 𝟙_ A'.carrier)
  obtain ⟨hab, hfus⟩ := hA
  let _ := hab.abelian
  have := hfus
  have hz' := π.braiding_braiding_eq_id
    (IsIndMultifusionCategory.centralizes_of_compact (C := A.carrier) k hz)
  obtain ⟨φ₀⟩ := eX.exists_iso_left_right hz'
  let φ : γX.proj.obj ((C.central.left.obj z').1, 𝟙_ D.carrier) ≅
      γX.proj.obj (𝟙_ C.carrier, (D.central.right.obj z').1) :=
    (γX.leftIso.app z').symm ≪≫ (DrinfeldCenter.forget X.carrier).mapIso φ₀ ≪≫ γX.rightIso.app z'
  have hφ : ∀ p, pairCrossing γX.proj (C.central.left.obj z') (𝟙_ _) p ≫
      γX.proj.obj p ◁ φ.hom =
        φ.hom ▷ γX.proj.obj p ≫ pairCrossing γX.proj (𝟙_ _) (D.central.right.obj z') p := fun p ↦ by
    exact crossing_trans (γX.leftIso.app z') (γX.rightIso.app z')
      ((DrinfeldCenter.forget X.carrier).mapIso φ₀) (γX.leftIso_crossing z' p)
      (γX.rightIso_crossing z' p) (φ₀.hom.comm _)
  -- Two functors to vector spaces, non-zero at the units, as `D` and `C` compose to vector spaces.
  obtain ⟨T, hT, -, -⟩ := eY.inv_hom
  obtain ⟨F, hF, ⟨rF⟩⟩ := TensorCat.exists_retract_of_composite (Y := Y.toTensorCat)
    (N := eY.inv.toTensorCatBimodule) (M := eY.hom.toTensorCatBimodule) (T := T) hT
  let lamD := (Functor.curry.obj γY.proj).flip.obj (𝟙_ C.carrier) ⋙ F
  let lamC := (Functor.curry.obj γY.proj).obj (𝟙_ D.carrier) ⋙ F
  let rY : Retract (𝟙_ (ModuleCat.{w} k)) (F.obj (γY.proj.obj (𝟙_ D.carrier, 𝟙_ C.carrier))) :=
    rF.trans (Retract.ofIso (F.mapIso (Functor.Monoidal.εIso γY.proj)))
  have hproj : IsDeligneKellyProduct k (Functor.curry.obj γX.proj) := by
    let _ : MonoidalRightAction (ModuleCat.{w} k) C.carrier :=
      restrictRightAction C.rightFunctor C.carrier
    let _ : MonoidalLeftAction (ModuleCat.{w} k) D.carrier :=
      restrictLeftAction D.leftFunctor D.carrier
    exact BalancedFunctor.IsBalancedDeligneKellyProduct.isDeligneKellyProduct
      (fun c ↦ (⟨C.central.right_additive, C.central.right_linear,
        C.central.right_preservesColimits⟩ : IsCocontinuousLinear k C.rightFunctor).comp
          (C.isCocontinuousLinear_tensorLeft c))
      (fun d ↦ (⟨D.central.left_additive, D.central.left_linear,
        D.central.left_preservesColimits⟩ : IsCocontinuousLinear k D.leftFunctor).comp
          (D.isCocontinuousLinear_tensorRight d))
      γX.universal
  -- The first image of `z'` is a retract of a vector space in the centre, hence so is `z'`.
  obtain ⟨RC, _, hRC, -, -⟩ := C.toTensorCat.exists_scalars_centerFunctor
  obtain ⟨RX, _, hRX, -, -⟩ := X.toTensorCat.exists_scalars_centerFunctor
  obtain ⟨RP, _, hRP, -, -⟩ := P.toTensorCat.exists_scalars_centerFunctor
  obtain ⟨RA, _, hRA, -, -⟩ := A.toTensorCat.exists_scalars_centerFunctor
  obtain ⟨rC⟩ := exists_retract_scalars hproj RC hRC lamD
    ((γY.cocontinuousBilinear.cocontinuousLinear_right _).comp hF) rY φ hφ
  obtain ⟨rX⟩ := exists_retract_scalars_image hproj RC hRC RX hRX (γX.leftIso.app z')
    (γX.leftIso_crossing z') rC
  obtain ⟨rP⟩ := eX.exists_retract RX hRX RP hRP rX
  -- A functor from `P` to `A` retracting `z'` onto `z`.
  let lam := ((Functor.curry.obj π.box).obj (𝟙_ A.carrier) ⋙ C.leftFunctor) ⋙ lamC
  have hlam : IsCocontinuousLinear k lam :=
    ((π.isDeligneKellyProduct.isCocontinuousBilinear.cocontinuousLinear_left _).comp
      ⟨C.central.left_additive, C.central.left_linear, C.central.left_preservesColimits⟩).comp
      ((γY.cocontinuousBilinear.cocontinuousLinear_left _).comp hF)
  let eC : 𝟙_ C.carrier ≅ C.leftFunctor.obj (π.box.obj (𝟙_ A.carrier, 𝟙_ A'.carrier)) :=
    Functor.Monoidal.εIso C.leftFunctor ≪≫ C.leftFunctor.mapIso (Functor.Monoidal.εIso π.box)
  let rlam : Retract (𝟙_ (ModuleCat.{w} k)) (lam.obj (𝟙_ A'.carrier)) :=
    rY.trans (Retract.ofIso (lamC.mapIso eC))
  let S := lam ⋙ RA ⋙ DrinfeldCenter.forget A.carrier
  have hS : IsCocontinuousLinear k S := hlam.comp hRA
  let B : A.carrier × A'.carrier ⥤ A.carrier := (𝟭 A.carrier).prod S ⋙ tensor A.carrier
  have hB : IsCocontinuousBilinear k (Functor.curry.obj B) :=
    ⟨fun a ↦ (hS.comp (A.isCocontinuousLinear_tensorLeft a)).of_iso
      (NatIso.ofComponents (fun y ↦ Iso.refl _) fun {y y'} f ↦ by simp [B, S]),
    fun y ↦ (A.isCocontinuousLinear_tensorRight (S.obj y)).of_iso
      (NatIso.ofComponents (fun a ↦ Iso.refl _) fun {a a'} f ↦ by simp [B, S])⟩
  have := A.isLocallyPresentable
  obtain ⟨H, hH, ⟨eH⟩⟩ := π.isDeligneKellyProduct.exists_functor_pairs B hB
  let eA : (RA.obj (𝟙_ _)).1 ≅ 𝟙_ A.carrier :=
    (DrinfeldCenter.forget A.carrier).mapIso (Functor.Monoidal.εIso RA).symm
  let rz : Retract z (H.obj (RP.obj (lamD.obj (D.central.right.obj z').1)).1) :=
    (Retract.ofIso ((ρ_ z).symm ≪≫ whiskerLeftIso z eA.symm)).trans
      (((rlam.map (RA ⋙ DrinfeldCenter.forget A.carrier)).map (tensorLeft z)).trans
        ((Retract.ofIso (eH.app (z, 𝟙_ A'.carrier)).symm).trans (rP.map H)))
  have := IsIndFusionCategory.simple_unit (k := k) (C := A.carrier)
  obtain ⟨ι, f, c, hs, ⟨hc⟩, ⟨a⟩⟩ := IsIndFiniteSemisimple.exists_simple_cofan (k := k) z
  -- Every simple summand of `z` maps non-trivially to a vector space, hence to the unit.
  have hunit : ∀ i, Nonempty (f i ≅ 𝟙_ A.carrier) := fun i ↦ by
    have := hs i
    have := IsIndFiniteSemisimple.isFinitelyPresentable_simple (k := k) _ (hs i)
    have hne : c.inj i ≫ a.hom ≫ rz.i ≠ 0 := fun h0 ↦ id_nonzero (f i) (by
      have := h0 =≫ (rz.r ≫ a.inv ≫ cofanProj hc i)
      simpa using this)
    obtain ⟨g, hg⟩ := exists_ne_zero_line (hRP.comp hH) hne
    let u : H.obj (RP.obj (𝟙_ _)).1 ≅ S.obj (𝟙_ A'.carrier) :=
      H.mapIso ((DrinfeldCenter.forget P.carrier).mapIso (Functor.Monoidal.εIso RP).symm) ≪≫
        H.mapIso (Functor.Monoidal.εIso π.box) ≪≫ eH.app (𝟙_ A.carrier, 𝟙_ A'.carrier) ≪≫
          λ_ (S.obj (𝟙_ A'.carrier))
    obtain ⟨g', hg'⟩ := exists_ne_zero_line hRA
      (g := g ≫ u.hom) fun h0 ↦ hg ((cancel_mono u.hom).1 (h0.trans zero_comp.symm))
    have : g' ≫ eA.hom ≠ 0 := fun h0 ↦ hg' ((cancel_mono eA.hom).1 (h0.trans zero_comp.symm))
    have := isIso_of_hom_simple this
    exact ⟨asIso (g' ≫ eA.hom)⟩
  have := IsIndFiniteSemisimple.hasCoproducts (k := k) (M := A.carrier)
  have := IsIndFiniteSemisimple.hasColimits k (M := A.carrier)
  have : Fact (Cardinal.aleph0.{w}).IsRegular := Cardinal.fact_isRegular_aleph0
  have : IsFinitelyPresentable.{w} c.pt := isCardinalPresentable_of_iso a.symm _
  have := finite_of_isFinitelyPresentable_cofan hc fun i ↦ by
    have := hs i
    exact id_nonzero _
  have : HasFiniteBiproducts A.carrier :=
    have := hab.hasFiniteProducts
    HasFiniteBiproducts.of_hasFiniteProducts
  let E := Finite.equivFin ι
  exact ⟨Nat.card ι, biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
    ⟨a.symm ≪≫ hc.coconePointUniqueUpToIso (biproduct.isColimit f) ≪≫
      biproduct.whiskerEquiv E fun i ↦ (hunit i).some.symm⟩⟩

end Canon
