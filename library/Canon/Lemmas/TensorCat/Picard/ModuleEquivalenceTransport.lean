/-
The natural isomorphisms that module equivalences carry between transports.
-/
import Canon.Lemmas.TensorCat.LineatorComp
import Canon.Lemmas.TensorCat.Picard.AlphaFunctors

/-!
# Module equivalences and transports

* `TensorCat.SemisimpleModuleCat.TransportIso.Carries`: a module functor carries a transformation
  `τ : L ⟶ L'` from a transport of `L` to a transport of `L'`.
* `TensorCat.SemisimpleModuleCat.TransportIso.Carries.unique`: it carries at most one, and
  `TensorCat.SemisimpleModuleCat.TransportIso.exists_carries`: a module equivalence carries a
  monoidal isomorphism, when alpha-induction on the target is fully faithful.
* `TensorCat.SemisimpleModuleCat.TransportIso.Carries.id`, `.comp`, `.of_iso`: what identities,
  composites and isomorphic functors carry.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w v u

/-- A natural isomorphism between composites with an equivalence comes from one between the
functors. -/
theorem exists_natIso_of_isEquivalence {A : Type*} [Category A] {B : Type*} [Category B]
    {D : Type*} [Category D] (F : A ⥤ B) [F.IsEquivalence] {G G' : B ⥤ D} (c : F ⋙ G ≅ F ⋙ G') :
    ∃ ψ : G ≅ G', ∀ a, ψ.hom.app (F.obj a) = c.hom.app a := by
  have : ((Functor.whiskeringLeft A B D).obj F).IsEquivalence :=
    F.asEquivalence.symm.congrLeft.isEquivalence_functor
  exact ⟨((Functor.whiskeringLeft A B D).obj F).preimageIso c, fun a =>
    congrArg (fun η => η.app a) (((Functor.whiskeringLeft A B D).obj F).map_preimage c.hom)⟩

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M N P : SemisimpleModuleCat k C} {L L' L'' : C.carrier ⥤ C.carrier}

/-- Two morphisms that act alike on the image of an essentially surjective functor are equal. -/
theorem eq_of_actionHomLeft_obj_eq [N.alphaMinus.Faithful] (F : M.carrier ⥤ N.carrier)
    [F.EssSurj] {a b : C.carrier} {f g : a ⟶ b}
    (h : ∀ m : M.carrier, f ⊵ₗ F.obj m = g ⊵ₗ F.obj m) : f = g := by
  refine eq_of_actionHomLeft_eq (M := N) fun n => ?_
  rw [← cancel_epi (a ⊴ₗ (F.objObjPreimageIso n).hom), MonoidalLeftAction.action_exchange,
    MonoidalLeftAction.action_exchange, h]

namespace TransportIso

section Defs

variable [L.LaxMonoidal] [L'.LaxMonoidal] [L''.LaxMonoidal]

/-- The module functor `F` carries `τ : L ⟶ L'` from `eM` to `eN`. -/
def Carries (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier] (eM : M.TransportIso L)
    (eN : N.TransportIso L') (τ : L ⟶ L') : Prop :=
  ∀ (x : C.carrier) (m : M.carrier), δₗ F x m ≫ (eN.θ x (F.obj m)).hom =
    F.map (eM.θ x m).hom ≫ δₗ F (L.obj x) m ≫ τ.app x ⊵ₗ F.obj m

variable {F : M.carrier ⥤ N.carrier} [F.LeftLinear C.carrier] {eM : M.TransportIso L}
  {eN : N.TransportIso L'} {τ : L ⟶ L'}

/-- A module functor carries at most one transformation. -/
theorem Carries.unique [N.alphaMinus.Faithful] [F.EssSurj] {τ' : L ⟶ L'}
    (h : Carries F eM eN τ) (h' : Carries F eM eN τ') : τ = τ' := by
  ext x
  refine eq_of_actionHomLeft_obj_eq F fun m => ?_
  simpa only [cancel_epi] using (h x m).symm.trans (h' x m)

/-- The identity carries the identity. -/
theorem Carries.id (e : M.TransportIso L) :
    letI := leftLinearId (C := C.carrier) (M := M.carrier)
    Carries (𝟭 M.carrier) e e (𝟙 L) := by
  intro x m
  simp [δₗ_leftLinearId]

/-- Composites carry composites. -/
theorem Carries.comp {G : N.carrier ⥤ P.carrier} [G.LeftLinear C.carrier]
    {eP : P.TransportIso L''} {σ : L' ⟶ L''} (hF : Carries F eM eN τ) (hG : Carries G eN eP σ) :
    letI := leftLinearComp (C := C.carrier) F G
    Carries (F ⋙ G) eM eP (τ ≫ σ) := by
  intro x m
  rw [δₗ_leftLinearComp, δₗ_leftLinearComp]
  simp only [Functor.comp_obj, Functor.comp_map, Category.assoc, NatTrans.comp_app]
  rw [hG x (F.obj m), ← G.map_comp_assoc, hF x m]
  simp only [G.map_comp, Category.assoc, MonoidalLeftAction.comp_actionHomLeft]
  rw [← δₗ_naturality_left_assoc]

/-- Isomorphic module functors carry the same transformations. -/
theorem Carries.of_iso {G : M.carrier ⥤ N.carrier} [G.LeftLinear C.carrier] (φ : F ≅ G)
    (hφ : ∀ (x : C.carrier) (m : M.carrier),
      δₗ F x m ≫ x ⊴ₗ φ.hom.app m = φ.hom.app (x ⊙ₗ m) ≫ δₗ G x m)
    (h : Carries F eM eN τ) : Carries G eM eN τ := by
  intro x m
  rw [← cancel_epi (φ.hom.app (x ⊙ₗ m)), ← reassoc_of% hφ, eN.θ_naturality_right,
    reassoc_of% h x m, ← φ.hom.naturality_assoc, ← reassoc_of% hφ,
    MonoidalLeftAction.action_exchange]

/-- On `a ⊙ₗ m` a family with the property of `Carries` is determined by its value at `m`. -/
theorem carries_action {x : C.carrier} (c : ∀ m, L.obj x ⊙ₗ F.obj m ⟶ L'.obj x ⊙ₗ F.obj m)
    (hc : ∀ m, δₗ F x m ≫ (eN.θ x (F.obj m)).hom =
      F.map (eM.θ x m).hom ≫ δₗ F (L.obj x) m ≫ c m) (a : C.carrier) (m : M.carrier) :
    (αₗ a (L.obj x) (F.obj m)).inv ≫ (β_ (L.obj x) a).inv ⊵ₗ F.obj m ≫
        (αₗ (L.obj x) a (F.obj m)).hom ≫ L.obj x ⊴ₗ μₗ F a m ≫ c (a ⊙ₗ m) ≫
          L'.obj x ⊴ₗ δₗ F a m =
      a ⊴ₗ c m ≫ (αₗ a (L'.obj x) (F.obj m)).inv ≫ (β_ (L'.obj x) a).inv ⊵ₗ F.obj m ≫
        (αₗ (L'.obj x) a (F.obj m)).hom := by
  have hB₁ := map_braidedMiddle F a x m
  have hB₂ := map_braidedMiddle F (L.obj x) a m
  rw [← cancel_epi (a ⊴ₗ δₗ F (L.obj x) m), ← cancel_epi (a ⊴ₗ F.map (eM.θ x m).hom),
    ← cancel_epi (δₗ F a (x ⊙ₗ m)),
    ← cancel_epi (F.map ((αₗ x a m).inv ≫ (β_ a x).inv ⊵ₗ m ≫ (αₗ a x m).hom))]
  have hr : a ⊴ₗ F.map (eM.θ x m).hom ≫ a ⊴ₗ δₗ F (L.obj x) m ≫ a ⊴ₗ c m =
      a ⊴ₗ δₗ F x m ≫ a ⊴ₗ (eN.θ x (F.obj m)).hom := by
    simp only [← MonoidalLeftAction.actionHomRight_comp, hc m]
  rw [reassoc_of% hr, reassoc_of% hB₁, ← eN.θ_action x a (F.obj m)]
  conv_lhs => rw [← δₗ_naturality_right_assoc, ← reassoc_of% hB₂]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, Functor.LeftLinear.δₗ_comp_μₗ,
    MonoidalLeftAction.actionHomRight_id, Category.id_comp, ← F.map_comp_assoc,
    ← F.map_comp_assoc]
  simp only [Category.assoc]
  rw [← eM.θ_action, ← reassoc_of% hc (a ⊙ₗ m), eN.θ_naturality_right]

end Defs

variable [L.Monoidal] [L'.Monoidal] (F : M.carrier ⥤ N.carrier) [F.LeftLinear C.carrier]

/-- A module equivalence carries an isomorphism, at each object. -/
theorem exists_carries_app [F.IsEquivalence] [N.alphaMinus.Full] [N.alphaMinus.Faithful]
    (eM : M.TransportIso L) (eN : N.TransportIso L') (x : C.carrier) :
    ∃ t : L.obj x ≅ L'.obj x, ∀ m : M.carrier, δₗ F x m ≫ (eN.θ x (F.obj m)).hom =
      F.map (eM.θ x m).hom ≫ δₗ F (L.obj x) m ≫ t.hom ⊵ₗ F.obj m := by
  let i (m : M.carrier) : L.obj x ⊙ₗ F.obj m ≅ L'.obj x ⊙ₗ F.obj m :=
    Functor.LeftLinear.μₗIso F (L.obj x) m ≪≫ F.mapIso (eM.θ x m).symm ≪≫
      (Functor.LeftLinear.μₗIso F x m).symm ≪≫ eN.θ x (F.obj m)
  have hi (m : M.carrier) : δₗ F x m ≫ (eN.θ x (F.obj m)).hom =
      F.map (eM.θ x m).hom ≫ δₗ F (L.obj x) m ≫ (i m).hom := by
    simp [i, Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← F.map_comp_assoc]
  let c : F ⋙ MonoidalLeftAction.actionLeft N.carrier (L.obj x) ≅
      F ⋙ MonoidalLeftAction.actionLeft N.carrier (L'.obj x) :=
    NatIso.ofComponents i fun {m m'} f => by
      change L.obj x ⊴ₗ F.map f ≫ (i m').hom = (i m).hom ≫ L'.obj x ⊴ₗ F.map f
      rw [← cancel_epi (δₗ F (L.obj x) m), ← cancel_epi (F.map (eM.θ x m).hom),
        ← δₗ_naturality_right_assoc, ← F.map_comp_assoc, ← eM.θ_naturality_right,
        F.map_comp_assoc, ← hi m', ← reassoc_of% hi m, δₗ_naturality_right_assoc,
        eN.θ_naturality_right]
  obtain ⟨ψ, hψ⟩ := exists_natIso_of_isEquivalence F c
  let p (n : N.carrier) : L.obj x ⊙ₗ n ⟶ L'.obj x ⊙ₗ n := ψ.hom.app n
  have hp {n n' : N.carrier} (f : n ⟶ n') : L.obj x ⊴ₗ f ≫ p n' = p n ≫ L'.obj x ⊴ₗ f :=
    ψ.hom.naturality f
  have hpi (m : M.carrier) : p (F.obj m) = (i m).hom := hψ m
  have key : ∀ (a : C.carrier) (n : N.carrier),
      ((αₗ (L.obj x) a n).inv ≫ (β_ (L.obj x) a).hom ⊵ₗ n ≫ (αₗ a (L.obj x) n).hom) ≫
          a ⊴ₗ p n = p (a ⊙ₗ n) ≫
        (αₗ (L'.obj x) a n).inv ≫ (β_ (L'.obj x) a).hom ⊵ₗ n ≫ (αₗ a (L'.obj x) n).hom := by
    intro a n
    have hm (m : M.carrier) :
        ((αₗ (L.obj x) a (F.obj m)).inv ≫ (β_ (L.obj x) a).hom ⊵ₗ F.obj m ≫
              (αₗ a (L.obj x) (F.obj m)).hom) ≫ a ⊴ₗ p (F.obj m) =
          p (a ⊙ₗ F.obj m) ≫ (αₗ (L'.obj x) a (F.obj m)).inv ≫
            (β_ (L'.obj x) a).hom ⊵ₗ F.obj m ≫ (αₗ a (L'.obj x) (F.obj m)).hom := by
      have h := carries_action (fun m => (i m).hom) hi a m
      rw [← hpi (a ⊙ₗ m), ← hpi m, reassoc_of% hp (μₗ F a m),
        ← MonoidalLeftAction.actionHomRight_comp, Functor.LeftLinear.μₗ_comp_δₗ,
        MonoidalLeftAction.actionHomRight_id, Category.comp_id] at h
      rw [← cancel_epi ((αₗ a (L.obj x) (F.obj m)).inv ≫
        (β_ (L.obj x) a).inv ⊵ₗ F.obj m ≫ (αₗ (L.obj x) a (F.obj m)).hom)]
      simp [reassoc_of% h]
    let e := F.objObjPreimageIso n
    rw [← cancel_epi (L.obj x ⊴ₗ a ⊴ₗ e.hom), reassoc_of% hp (a ⊴ₗ e.hom)]
    have hz : L.obj x ⊴ₗ a ⊴ₗ e.hom ≫
        ((αₗ (L.obj x) a n).inv ≫ (β_ (L.obj x) a).hom ⊵ₗ n ≫ (αₗ a (L.obj x) n).hom) =
        ((αₗ (L.obj x) a _).inv ≫ (β_ (L.obj x) a).hom ⊵ₗ _ ≫ (αₗ a (L.obj x) _).hom) ≫
          a ⊴ₗ L.obj x ⊴ₗ e.hom := by
      simpa [braidAction_hom] using braidAction_naturality_right (L.obj x) a e.hom
    have hz' : L'.obj x ⊴ₗ a ⊴ₗ e.hom ≫
        ((αₗ (L'.obj x) a n).inv ≫ (β_ (L'.obj x) a).hom ⊵ₗ n ≫ (αₗ a (L'.obj x) n).hom) =
        ((αₗ (L'.obj x) a _).inv ≫ (β_ (L'.obj x) a).hom ⊵ₗ _ ≫ (αₗ a (L'.obj x) _).hom) ≫
          a ⊴ₗ L'.obj x ⊴ₗ e.hom := by
      simpa [braidAction_hom] using braidAction_naturality_right (L'.obj x) a e.hom
    rw [← Category.assoc (L.obj x ⊴ₗ a ⊴ₗ e.hom), hz, hz', ← Category.assoc (p _), ← hm,
      Category.assoc, Category.assoc, ← MonoidalLeftAction.actionHomRight_comp, hp,
      MonoidalLeftAction.actionHomRight_comp]
    simp only [Category.assoc]
  let η : N.alphaMinus.obj (L.obj x) ≅ N.alphaMinus.obj (L'.obj x) :=
    ModuleEnd.isoMk ψ key
  refine ⟨N.alphaMinus.preimageIso η, fun m => ?_⟩
  rw [hi m]
  congr 2
  have hη := congrArg (fun f => (ModuleEnd.natTrans f).app (F.obj m))
    (N.alphaMinus.map_preimage η.hom)
  exact (hpi m).symm.trans hη.symm

/-- **A module equivalence carries a monoidal isomorphism.** -/
theorem exists_carries [F.IsEquivalence] [N.alphaMinus.Full] [N.alphaMinus.Faithful]
    (eM : M.TransportIso L) (eN : N.TransportIso L') :
    ∃ τ : L ≅ L', NatTrans.IsMonoidal τ.hom ∧ Carries F eM eN τ.hom := by
  choose t ht using exists_carries_app F eM eN
  have hnat {x y : C.carrier} (f : x ⟶ y) : L.map f ≫ (t y).hom = (t x).hom ≫ L'.map f := by
    refine eq_of_actionHomLeft_obj_eq F fun m => ?_
    rw [MonoidalLeftAction.comp_actionHomLeft, MonoidalLeftAction.comp_actionHomLeft,
      ← cancel_epi (δₗ F (L.obj x) m), ← cancel_epi (F.map (eM.θ x m).hom),
      ← δₗ_naturality_left_assoc, ← F.map_comp_assoc, ← eM.θ_naturality_left,
      F.map_comp_assoc, ← ht y m, ← reassoc_of% ht x m, ← eN.θ_naturality_left,
      δₗ_naturality_left_assoc]
  refine ⟨NatIso.ofComponents t hnat, ⟨?_, fun x y => ?_⟩, ht⟩
  · refine eq_of_actionHomLeft_obj_eq F fun m => ?_
    simp only [NatIso.ofComponents_hom_app, MonoidalLeftAction.comp_actionHomLeft]
    rw [← cancel_epi (λₗ (F.obj m)).inv, ← eN.θ_unit]
    conv_rhs => rw [δₗ_unitality_inv, Category.assoc, ht, ← F.map_comp_assoc, eM.θ_unit,
      F.map_comp_assoc, δₗ_naturality_left_assoc]
    rw [δₗ_unitality_inv, Category.assoc]
  · refine eq_of_actionHomLeft_obj_eq F fun m => ?_
    simp only [NatIso.ofComponents_hom_app, MonoidalLeftAction.comp_actionHomLeft]
    have hl : F.map (αₗ x y m).inv ≫ δₗ F (x ⊗ y) m ≫ (eN.θ (x ⊗ y) (F.obj m)).hom =
        δₗ F x (y ⊙ₗ m) ≫ x ⊴ₗ δₗ F y m ≫ (eN.θ x (y ⊙ₗ F.obj m)).hom ≫
          L'.obj x ⊴ₗ (eN.θ y (F.obj m)).hom ≫
            (αₗ (L'.obj x) (L'.obj y) (F.obj m)).inv ≫ μ L' x y ⊵ₗ F.obj m := by
      rw [← eN.θ_tensor, δₗ_associativity_inv_assoc]
    rw [ht (x ⊗ y) m, ← F.map_comp_assoc, eM.θ_tensor] at hl
    simp only [F.map_comp, Category.assoc, δₗ_naturality_left_assoc] at hl
    rw [eN.θ_naturality_right_assoc, reassoc_of% ht x (y ⊙ₗ m), cancel_epi,
      ← δₗ_associativity_inv_assoc, δₗ_naturality_right_assoc, cancel_epi,
      ← MonoidalLeftAction.action_exchange_assoc, ← MonoidalLeftAction.action_exchange_assoc,
      ← MonoidalLeftAction.actionHomRight_comp_assoc (L.obj x) (δₗ F y m), ht y m] at hl
    simp only [MonoidalLeftAction.actionHomRight_comp, Category.assoc, cancel_epi] at hl
    rw [← cancel_epi (αₗ (L.obj x) (L.obj y) (F.obj m)).inv, hl]
    simp [MonoidalCategory.tensorHom_def']

end TransportIso

end SemisimpleModuleCat

end TensorCat
