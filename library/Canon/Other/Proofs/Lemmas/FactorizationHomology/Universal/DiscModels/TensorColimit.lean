import Canon.Other.Proofs.Lemmas.Category.LocallyPresentable.LinearAdjoint
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.TensorYoneda

/-!
# Maps out of tensor products into a colimit

When compact objects have duals, tensoring with one has a cocontinuous right adjoint. So maps
between functors of a positive number of variables `X ↦ Hom(X₁ ⊗ ⋯ ⊗ Xᵣ, N)` are determined by,
and can be given by, their components at the objects of a diagram with colimit `N`, although
`Hom(Y, N)` itself is not a colimit.

## Main results

* `Canon.DiscTuple.tensorYoneda_hom_ext`: maps into the value at a colimit are tested on the
  diagram;
* `Canon.DiscTuple.existsUnique_tensorYoneda_lift`: compatible families lift uniquely.
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.DiscTuple

universe w v u v' u'

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]

section Adjoint

variable {L R : A ⥤ A} (adj : L ⊣ R) [L.Additive] [L.Linear k]

/-- Maps out of the values of a left adjoint are maps into those of the right adjoint. -/
def linearYonedaOpAdjunctionIso :
    R.op ⋙ linearYonedaOp k A ≅ linearYonedaOp k A ⋙ (Functor.whiskeringLeft _ _ _).obj L :=
  haveI := adj.right_adjoint_additive
  haveI : R.Linear k := linear_rightAdjoint adj
  NatIso.ofComponents
    (fun N => NatIso.ofComponents
      (fun a => (LinearEquiv.toModuleIso (R := k) (X₁ := (L.obj a ⟶ N.unop))
        (X₂ := (a ⟶ R.obj N.unop))
        { toFun := adj.homEquiv a N.unop
          invFun := (adj.homEquiv a N.unop).symm
          left_inv := Equiv.symm_apply_apply _
          right_inv := Equiv.apply_symm_apply _
          map_add' := fun f g => by simp [Adjunction.homEquiv_apply]
          map_smul' := fun c f => by simp [Adjunction.homEquiv_apply] }).op)
      fun {a b} f => Quiver.Hom.unop_inj (ModuleCat.hom_ext (LinearMap.ext fun h =>
        (adj.homEquiv_naturality_left f h).symm)))
    fun {N N'} g => NatTrans.ext (funext fun a => Quiver.Hom.unop_inj (ModuleCat.hom_ext
      (LinearMap.ext fun h => (adj.homEquiv_naturality_right h g.unop).symm)))

end Adjoint

section Lift

universe vD uD

variable {D : Type uD} [Category.{vD} D] {F G : Aᵒᵖ ⥤ D} [F.Full] [F.Faithful] {R : A ⥤ A}
  (i : R.op ⋙ F ≅ G) {J : Type u'} [Category.{v'} J] {K : J ⥤ A} {c : Cocone K}

omit [Preadditive A] in
include i in
/-- A compatible family of maps from a representable object lifts uniquely to the colimit. -/
theorem existsUnique_representable_lift (hc : IsColimit c) [PreservesColimit K R] (X : Aᵒᵖ)
    (α : ∀ j, F.obj X ⟶ G.obj (op (K.obj j)))
    (hα : ∀ {j j'} (f : j ⟶ j'), α j' ≫ G.map (K.map f).op = α j) :
    ∃! φ : F.obj X ⟶ G.obj (op c.pt), ∀ j, φ ≫ G.map (c.ι.app j).op = α j := by
  let β : ∀ j, R.obj (K.obj j) ⟶ X.unop :=
    fun j => (F.preimage (α j ≫ i.inv.app (op (K.obj j)))).unop
  have hβ : ∀ j, F.map (β j).op = α j ≫ i.inv.app _ := fun j => F.map_preimage _
  have hnat : ∀ {j j'} (f : j ⟶ j'), R.map (K.map f) ≫ β j' = β j := fun {j j'} f => by
    refine Quiver.Hom.op_inj (F.map_injective ?_)
    rw [op_comp, Functor.map_comp, hβ, hβ, ← hα f, Category.assoc, Category.assoc]
    exact congrArg (α j' ≫ ·) (i.inv.naturality (K.map f).op).symm
  let hR := isColimitOfPreserves R hc
  let s : Cocone (K ⋙ R) :=
    { pt := X.unop
      ι := { app := β, naturality := fun j j' f => (hnat f).trans (Category.comp_id _).symm } }
  let d : R.obj c.pt ⟶ X.unop := hR.desc s
  have key : ∀ (b : R.obj c.pt ⟶ X.unop) (j : J),
      (F.map b.op ≫ i.hom.app (op c.pt)) ≫ G.map (c.ι.app j).op =
        F.map (R.map (c.ι.app j) ≫ b).op ≫ i.hom.app _ := fun b j => by
    rw [Category.assoc, op_comp, Functor.map_comp, Category.assoc]
    exact congrArg (_ ≫ ·) (i.hom.naturality (c.ι.app j).op).symm
  refine ⟨F.map d.op ≫ i.hom.app (op c.pt), fun j => ?_, fun φ hφ => ?_⟩
  · rw [key, show R.map (c.ι.app j) ≫ d = β j from hR.fac s j, hβ, Category.assoc,
      i.inv_hom_id_app, Category.comp_id]
  · obtain ⟨b, hb⟩ := F.map_surjective (φ ≫ i.inv.app (op c.pt))
    have hφ' : φ = F.map b ≫ i.hom.app _ := by simp [hb]
    obtain rfl : b = d.op := Quiver.Hom.unop_inj <| hR.hom_ext fun j => by
      refine (Quiver.Hom.op_inj (F.map_injective ?_)).trans (hR.fac s j).symm
      have h := hφ j
      rw [hφ', ← b.op_unop, key] at h
      show _ = F.map (β j).op
      rw [hβ, ← h, Category.assoc, i.hom_inv_id_app]
      exact (Category.comp_id _).symm
    exact hφ'

end Lift

section Tuples

variable [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A] [BraidedCategory A]
  [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  (hunit : IsFinitelyPresentable.{v} (𝟙_ A))
  (hcompact : ∀ X Y : A, IsFinitelyPresentable.{v} X → IsFinitelyPresentable.{v} Y →
    IsFinitelyPresentable.{v} (X ⊗ Y))
  (hrigid : ∀ X : A, IsFinitelyPresentable.{v} X → Nonempty (HasRightDual X))
  {J : Type u'} [Category.{v'} J] {K : J ⥤ A} [∀ X : A, PreservesColimit K (tensorRight X)]
  {c : Cocone K} (hc : IsColimit c) {r : ℕ} {N : Aᵒᵖ}

include hunit hcompact hrigid

omit [BraidedCategory A] [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] [MonoidalPreadditive A]
  [MonoidalLinear k A] [Linear k A] [Preadditive A]
  [∀ X : A, PreservesColimit K (tensorRight X)] in
theorem exists_adjunction_consFunctor (P : Fin r → A) (hP : IsCompact P) :
    ∃ (Q : A), Nonempty (consFunctor P ⋙ tensor A (r + 1) ⊣ tensorRight Q) := by
  obtain ⟨d⟩ := hrigid _ (isFinitelyPresentable_tensor hunit hcompact P hP)
  exact ⟨d.rightDual,
    ⟨(tensorRightAdjunction _ d.rightDual).ofNatIsoLeft (consFunctorTensorIso P).symm⟩⟩

omit [BraidedCategory A] [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
include hc in
/-- One entry varying before compact ones: compatible families lift uniquely. -/
theorem existsUnique_slot_lift {P P' : Fin r → A} (hP : IsCompact P) (hP' : IsCompact P')
    (α : ∀ j, consFunctor P' ⋙ (tensorYoneda k A (r + 1)).obj N ⟶
      consFunctor P ⋙ (tensorYoneda k A (r + 1)).obj (op (K.obj j)))
    (hα : ∀ {j j'} (f : j ⟶ j'), α j' ≫ Functor.whiskerLeft (consFunctor P)
      ((tensorYoneda k A (r + 1)).map (K.map f).op) = α j) :
    ∃! φ : consFunctor P' ⋙ (tensorYoneda k A (r + 1)).obj N ⟶
        consFunctor P ⋙ (tensorYoneda k A (r + 1)).obj (op c.pt),
      ∀ j, φ ≫ Functor.whiskerLeft (consFunctor P)
        ((tensorYoneda k A (r + 1)).map (c.ι.app j).op) = α j := by
  obtain ⟨Q, ⟨adj⟩⟩ := exists_adjunction_consFunctor hunit hcompact hrigid P hP
  obtain ⟨Q', ⟨adj'⟩⟩ := exists_adjunction_consFunctor hunit hcompact hrigid P' hP'
  have : (consFunctor P ⋙ tensor A (r + 1)).Additive :=
    Functor.additive_of_iso (consFunctorTensorIso P).symm
  have : (consFunctor P ⋙ tensor A (r + 1)).Linear k :=
    Functor.linear_of_iso k (consFunctorTensorIso P).symm
  have : (consFunctor P' ⋙ tensor A (r + 1)).Additive :=
    Functor.additive_of_iso (consFunctorTensorIso P').symm
  have : (consFunctor P' ⋙ tensor A (r + 1)).Linear k :=
    Functor.linear_of_iso k (consFunctorTensorIso P').symm
  let i : (linearYonedaOp k A).obj (op ((tensorRight Q').obj N.unop)) ≅
      consFunctor P' ⋙ (tensorYoneda k A (r + 1)).obj N :=
    (linearYonedaOpAdjunctionIso adj').app N
  obtain ⟨φ, hφ, huniq⟩ := existsUnique_representable_lift
    (linearYonedaOpAdjunctionIso (k := k) adj) hc
    (op ((tensorRight Q').obj N.unop)) (fun j => i.hom ≫ α j) fun f => by
      refine (Category.assoc _ _ _).trans ?_
      exact congrArg (i.hom ≫ ·) (hα f)
  refine ⟨i.inv ≫ φ, fun j => ?_, fun ψ hψ => ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (i.inv ≫ ·) (hφ j)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ α j) i.inv_hom_id).trans (Category.id_comp _))
  · rw [← huniq (i.hom ≫ ψ) fun j => (Category.assoc _ _ _).trans (congrArg (i.hom ≫ ·) (hψ j))]
    simp

omit hunit hcompact hrigid [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [∀ X : A, PreservesColimit K (tensorRight X)] [Linear k A] [MonoidalLinear k A] in
theorem consSelf_aux (Y : Fin (r + 1) → A) (i : Fin (r + 1)) :
    (consFunctor (Fin.tail Y)).obj (Y 0) i = Y i := by
  induction i using Fin.cases <;> rfl

omit hunit hcompact hrigid [Preadditive A] [MonoidalCategory A] [MonoidalPreadditive A]
  [BraidedCategory A] [IsFinitelyAccessibleCategory.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  [∀ X : A, PreservesColimit K (tensorRight X)] [Linear k A] [MonoidalLinear k A] in
/-- A tuple is its first entry put before the others. -/
def consSelfIso (Y : Fin (r + 1) → A) : (consFunctor (Fin.tail Y)).obj (Y 0) ≅ Y :=
  Pi.isoMk fun i => eqToIso (consSelf_aux Y i)

include hc in
/-- Maps into the value at a colimit are tested on the diagram. -/
theorem tensorYoneda_hom_ext
    {u u' : (tensorYoneda k A (r + 1)).obj N ⟶ (tensorYoneda k A (r + 1)).obj (op c.pt)}
    (h : ∀ j, u ≫ (tensorYoneda k A (r + 1)).map (c.ι.app j).op =
      u' ≫ (tensorYoneda k A (r + 1)).map (c.ι.app j).op) : u = u' := by
  refine NatTrans.ext (funext fun X =>
    (isMulticocontinuous_tensorYoneda N).hom_ext fun Y g hY => ?_)
  rw [u.naturality, u'.naturality]
  congr 1
  rw [← cancel_epi (((tensorYoneda k A (r + 1)).obj N).map (consSelfIso Y).hom), u.naturality,
    u'.naturality]
  congr 1
  have hP : IsCompact (Fin.tail Y) := fun i => hY i.succ
  exact congr_app ((existsUnique_slot_lift hunit hcompact hrigid hc hP hP
    (fun j => Functor.whiskerLeft (consFunctor (Fin.tail Y))
      (u ≫ (tensorYoneda k A (r + 1)).map (c.ι.app j).op))
    fun {j j'} f => by
      rw [← Functor.whiskerLeft_comp, Category.assoc, ← Functor.map_comp, ← op_comp, c.w]).unique
    (y₁ := Functor.whiskerLeft _ u) (y₂ := Functor.whiskerLeft _ u')
    (fun j => (Functor.whiskerLeft_comp _ _ _).symm)
    fun j => (Functor.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (Functor.whiskerLeft _) (h j).symm)) (Y 0)

include hc in
/-- A compatible family lifts uniquely to the value at the colimit. -/
theorem existsUnique_tensorYoneda_lift
    (α : ∀ j, (tensorYoneda k A (r + 1)).obj N ⟶ (tensorYoneda k A (r + 1)).obj (op (K.obj j)))
    (hα : ∀ {j j'} (f : j ⟶ j'), α j' ≫ (tensorYoneda k A (r + 1)).map (K.map f).op = α j) :
    ∃! φ : (tensorYoneda k A (r + 1)).obj N ⟶ (tensorYoneda k A (r + 1)).obj (op c.pt),
      ∀ j, φ ≫ (tensorYoneda k A (r + 1)).map (c.ι.app j).op = α j := by
  let Φ := (tensorYoneda k A (r + 1)).obj N
  let Ψ := (tensorYoneda k A (r + 1)).obj (op c.pt)
  let π : ∀ j, Ψ ⟶ (tensorYoneda k A (r + 1)).obj (op (K.obj j)) := fun j =>
    (tensorYoneda k A (r + 1)).map (c.ι.app j).op
  have slot : ∀ (P : Fin r → A) (hP : IsCompact P),
      ∃ φ : consFunctor P ⋙ Φ ⟶ consFunctor P ⋙ Ψ,
        ∀ j, φ ≫ Functor.whiskerLeft (consFunctor P) (π j) =
          Functor.whiskerLeft (consFunctor P) (α j) := fun P hP =>
    (existsUnique_slot_lift hunit hcompact hrigid hc hP hP
      (fun j => Functor.whiskerLeft (consFunctor P) (α j))
      fun f => by rw [← Functor.whiskerLeft_comp, hα f]).exists
  choose θ hθ using slot
  have hθ' : ∀ P hP a j, (θ P hP).app a ≫ (π j).app _ = (α j).app _ := fun P hP a j =>
    congr_app (hθ P hP j) a
  let η : ∀ Y, IsCompact Y → (Φ.obj Y ⟶ Ψ.obj Y) := fun Y hY =>
    Φ.map (consSelfIso Y).inv ≫ (θ _ fun i => hY i.succ).app (Y 0) ≫ Ψ.map (consSelfIso Y).hom
  have hη' : ∀ Y hY j, η Y hY ≫ (π j).app Y = (α j).app Y := fun Y hY j => by
    have h1 := (π j).naturality (consSelfIso Y).hom
    have h2 := (α j).naturality (consSelfIso Y).hom
    have h3 := hθ' (Fin.tail Y) (fun i => hY i.succ) (Y 0) j
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) h1).trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) h3).trans h2.symm))))).trans ?_)
    exact (Φ.map_comp_assoc _ _ _).symm.trans (by rw [Iso.inv_hom_id, Φ.map_id, Category.id_comp])
  have hη : ∀ {Y Y'} (hY : IsCompact Y) (hY' : IsCompact Y') (g : Y ⟶ Y'),
      Φ.map g ≫ η Y' hY' = η Y hY ≫ Ψ.map g := fun {Y Y'} hY hY' g => by
    have hP : IsCompact (Fin.tail Y) := fun i => hY i.succ
    have hP' : IsCompact (Fin.tail Y') := fun i => hY' i.succ
    let h : Fin.tail Y ⟶ Fin.tail Y' := fun i => g i.succ
    let nat : consFunctor (Fin.tail Y) ⟶ consFunctor (Fin.tail Y') :=
      { app := fun a => fun i => Fin.cases (𝟙 a) h i
        naturality := fun a b f => by
          funext i
          induction i using Fin.cases with
          | zero => exact (Category.comp_id f).trans (Category.id_comp f).symm
          | succ i => exact (Category.id_comp (h i)).trans (Category.comp_id (h i)).symm }
    have key : Functor.whiskerRight nat Φ ≫ θ _ hP' = θ _ hP ≫ Functor.whiskerRight nat Ψ := by
      refine (existsUnique_slot_lift hunit hcompact hrigid hc hP' hP
        (fun j => Functor.whiskerRight nat Φ ≫
          Functor.whiskerLeft (consFunctor (Fin.tail Y')) (α j))
        fun f => by rw [Category.assoc, ← Functor.whiskerLeft_comp, hα f]).unique
        (fun j => (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (hθ _ hP' j))) fun j => ?_
      ext a : 2
      show ((θ _ hP).app a ≫ Ψ.map (nat.app a)) ≫ (π j).app _ =
        Φ.map (nat.app a) ≫ (α j).app _
      rw [Category.assoc, (π j).naturality, reassoc_of% (hθ' _ hP a j), (α j).naturality]
    let q : (consFunctor (Fin.tail Y)).obj (Y 0) ⟶ (consFunctor (Fin.tail Y')).obj (Y' 0) :=
      (consFunctor (Fin.tail Y)).map (g 0) ≫ nat.app (Y' 0)
    have hq : (consSelfIso Y).hom ≫ g = q ≫ (consSelfIso Y').hom := by
      funext i
      induction i using Fin.cases with
      | zero =>
        show 𝟙 (Y 0) ≫ g 0 = (g 0 ≫ 𝟙 (Y' 0)) ≫ 𝟙 (Y' 0)
        simp
      | succ i =>
        show 𝟙 (Y i.succ) ≫ g i.succ = (𝟙 (Y i.succ) ≫ g i.succ) ≫ 𝟙 (Y' i.succ)
        simp
    have hq' : g ≫ (consSelfIso Y').inv = (consSelfIso Y).inv ≫ q :=
      (Iso.comp_inv_eq _).2 ((Category.assoc _ _ _).trans
        ((congrArg ((consSelfIso Y).inv ≫ ·) hq.symm).trans (Iso.inv_hom_id_assoc _ _))).symm
    have hθq : Φ.map q ≫ (θ _ hP').app (Y' 0) = (θ _ hP).app (Y 0) ≫ Ψ.map q := by
      have h1 : Φ.map ((consFunctor (Fin.tail Y)).map (g 0)) ≫ (θ _ hP).app (Y' 0) =
          (θ _ hP).app (Y 0) ≫ Ψ.map ((consFunctor (Fin.tail Y)).map (g 0)) :=
        (θ _ hP).naturality (g 0)
      have h2 : Φ.map (nat.app (Y' 0)) ≫ (θ _ hP').app (Y' 0) =
          (θ _ hP).app (Y' 0) ≫ Ψ.map (nat.app (Y' 0)) := congr_app key (Y' 0)
      simp only [q, Functor.map_comp, Category.assoc, h2, reassoc_of% h1]
    calc Φ.map g ≫ η Y' hY'
        = (Φ.map g ≫ Φ.map (consSelfIso Y').inv) ≫ (θ _ hP').app (Y' 0) ≫
            Ψ.map (consSelfIso Y').hom := (Category.assoc _ _ _).symm
      _ = (Φ.map (consSelfIso Y).inv ≫ Φ.map q) ≫ (θ _ hP').app (Y' 0) ≫
            Ψ.map (consSelfIso Y').hom := congrArg (· ≫ _)
              ((Φ.map_comp _ _).symm.trans ((congrArg Φ.map hq').trans (Φ.map_comp _ _)))
      _ = Φ.map (consSelfIso Y).inv ≫ (Φ.map q ≫ (θ _ hP').app (Y' 0)) ≫
            Ψ.map (consSelfIso Y').hom := by simp only [Category.assoc]
      _ = Φ.map (consSelfIso Y).inv ≫ ((θ _ hP).app (Y 0) ≫ Ψ.map q) ≫
            Ψ.map (consSelfIso Y').hom := congrArg (fun t => _ ≫ t ≫ _) hθq
      _ = Φ.map (consSelfIso Y).inv ≫ (θ _ hP).app (Y 0) ≫
            Ψ.map (q ≫ (consSelfIso Y').hom) := by simp only [Category.assoc, Ψ.map_comp]
      _ = Φ.map (consSelfIso Y).inv ≫ (θ _ hP).app (Y 0) ≫
            Ψ.map ((consSelfIso Y).hom ≫ g) := congrArg (fun t => _ ≫ _ ≫ Ψ.map t) hq.symm
      _ = η Y hY ≫ Ψ.map g := ((congrArg (fun t => _ ≫ _ ≫ t) (Ψ.map_comp _ _)).trans
            ((congrArg (_ ≫ ·) (Category.assoc _ _ _).symm).trans (Category.assoc _ _ _).symm))
  obtain ⟨φ, hφ, -⟩ := (isMulticocontinuous_tensorYoneda (k := k) N).existsUnique_extension η hη
  have hφ' : ∀ j, φ ≫ π j = α j := fun j => NatTrans.ext (funext fun X =>
    (isMulticocontinuous_tensorYoneda N).hom_ext fun Y g hY => by
      rw [(φ ≫ π j).naturality, (α j).naturality, NatTrans.comp_app, hφ Y hY, hη' Y hY j])
  exact ⟨φ, hφ', fun ψ hψ => tensorYoneda_hom_ext hunit hcompact hrigid hc fun j =>
    (hψ j).trans (hφ' j).symm⟩

end Tuples

end Canon.DiscTuple

end
