/-
Module autoequivalences and automorphisms of the transported functor.
-/
import Canon.Lemmas.TensorCat.ActionFixedPoint
import Canon.Lemmas.TensorCat.ModuleEquivalenceInverse
import Canon.Lemmas.TensorCat.Picard.ModuleEquivalenceTransport
import Canon.Lemmas.TensorCat.Picard.MonoidalAutomorphisms

/-!
# Module autoequivalences and automorphisms of transports

Let `M` have a transport of an autoequivalence `L` and let alpha-induction by the reversed
braiding be an equivalence. The module autoequivalences of `M` are the `g ⊙ₗ -` with `g`
invertible, and `g ⊙ₗ -` carries the inverse double braiding with `g`. Over a non-degenerate
category module autoequivalences up to isomorphism are thus the monoidal automorphisms of `L`.

* `TensorCat.SemisimpleModuleCat.TransportIso.carries_alphaMinus_iff`: what `g ⊙ₗ -` carries.
* `TensorCat.SemisimpleModuleCat.exists_invertible_iso_alphaMinus`: every module
  autoequivalence is of this form.
* `TensorCat.SemisimpleModuleCat.TransportIso.exists_iso_id_of_carries_id`: one carrying the
  identity is the identity.
* `TensorCat.SemisimpleModuleCat.TransportIso.exists_autoequivalence_carries`: every monoidal
  automorphism is carried.
-/

noncomputable section

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxMonoidal

universe w v u

namespace SemisimpleModuleCat

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} [BraidedCategory C.carrier]
  {M : SemisimpleModuleCat k C}

/-- An invertible object acts by an equivalence. -/
theorem isEquivalence_alphaMinus_obj {g : C.carrier} (hg : TensorCat.IsInvertible g) :
    (M.alphaMinus.obj g).toFunctor.IsEquivalence := by
  obtain ⟨h, ⟨e⟩, ⟨e'⟩⟩ := (exists_exactPairing_isIso_iff g).1 hg
  exact TensorCat.isEquivalence_actionLeft M.carrier e e'

/-- **Every module autoequivalence is the action of an invertible object.** -/
theorem exists_invertible_iso_alphaMinus [M.alphaMinus.IsEquivalence]
    (F : M.carrier ⥤ M.carrier) [F.LeftLinear C.carrier] (hF : IsRightExactLinear k F)
    [F.IsEquivalence] :
    ∃ g : C.carrier, TensorCat.IsInvertible g ∧
      ∃ φ : (M.alphaMinus.obj g).toFunctor ≅ F, ∀ (a : C.carrier) (m : M.carrier),
        δₗ (M.alphaMinus.obj g).toFunctor a m ≫ a ⊴ₗ φ.hom.app m =
          φ.hom.app (a ⊙ₗ m) ≫ δₗ F a m := by
  obtain ⟨_, _, _⟩ := hF
  let e := F.asEquivalence
  let : e.functor.LeftLinear C.carrier := ‹F.LeftLinear C.carrier›
  let : e.inverse.LeftLinear C.carrier := inverseLeftLinear e
  have : e.functor.Additive := ‹F.Additive›
  have : e.functor.Linear k := ‹F.Linear k›
  let EF : ModuleEnd k C.carrier M.carrier := ⟨F, inferInstance, inferInstance, inferInstance,
    ‹F.LeftLinear C.carrier›⟩
  let EK : ModuleEnd k C.carrier M.carrier := ⟨e.inverse, inferInstance, inferInstance,
    ⟨fun J _ _ => inferInstance⟩, inverseLeftLinear e⟩
  let i : EF ⊗ EK ≅ 𝟙_ _ := ModuleEnd.isoMk (F := EF ⊗ EK) (G := 𝟙_ _) e.counitIso fun c m => by
    change (e.functor.map (δₗ e.inverse c m) ≫ δₗ e.functor c (e.inverse.obj m)) ≫
      c ⊴ₗ e.counit.app m = e.counit.app (c ⊙ₗ m) ≫ 𝟙 (c ⊙ₗ m)
    exact ((Category.assoc _ _ _).trans (map_δₗ_inverse_comp_counit e c m)).trans
      (Category.comp_id _).symm
  let j : 𝟙_ _ ≅ EK ⊗ EF := ModuleEnd.isoMk (F := 𝟙_ _) (G := EK ⊗ EF) e.unitIso fun c m =>
    (Category.id_comp _).trans (unit_comp_map_δₗ_comp_δₗ_inverse e c m).symm
  let g := M.alphaMinus.objPreimage EF
  let h := M.alphaMinus.objPreimage EK
  let ig : M.alphaMinus.obj g ≅ EF := M.alphaMinus.objObjPreimageIso EF
  let ih : M.alphaMinus.obj h ≅ EK := M.alphaMinus.objObjPreimageIso EK
  let ε' := (Functor.Monoidal.εIso M.alphaMinus)
  have gh : g ⊗ h ≅ 𝟙_ C.carrier := M.alphaMinus.preimageIso
    ((Functor.Monoidal.μIso M.alphaMinus g h).symm ≪≫ (ig ⊗ᵢ ih) ≪≫ i ≪≫ ε')
  have hg : h ⊗ g ≅ 𝟙_ C.carrier := M.alphaMinus.preimageIso
    ((Functor.Monoidal.μIso M.alphaMinus h g).symm ≪≫ (ih ⊗ᵢ ig) ≪≫ j.symm ≪≫ ε')
  refine ⟨g, .of_tensorIso gh hg,
    ⟨ModuleEnd.natTrans ig.hom, ModuleEnd.natTrans ig.inv,
      congrArg ModuleEnd.natTrans ig.hom_inv_id, congrArg ModuleEnd.natTrans ig.inv_hom_id⟩,
    fun a m => ?_⟩
  exact ModuleEnd.δₗ_natTrans ig.hom a m

namespace TransportIso

variable {L : C.carrier ⥤ C.carrier} [L.Monoidal]

/-- `g ⊙ₗ -` carries exactly the inverse double braiding with `g`. -/
theorem carries_alphaMinus_iff [M.alphaMinus.Faithful] (e : M.TransportIso L) (g : C.carrier)
    (τ : L ⟶ L) :
    Carries (M.alphaMinus.obj g).toFunctor e e τ ↔
      ∀ x, τ.app x ▷ g = (β_ g (L.obj x)).inv ≫ (β_ (L.obj x) g).inv := by
  have key (x : C.carrier) (m : M.carrier) :
      (((αₗ g x m).inv ≫ (β_ g x).hom ⊵ₗ m ≫ (αₗ x g m).hom) ≫ (e.θ x (g ⊙ₗ m)).hom =
        g ⊴ₗ (e.θ x m).hom ≫ ((αₗ g (L.obj x) m).inv ≫ (β_ g (L.obj x)).hom ⊵ₗ m ≫
          (αₗ (L.obj x) g m).hom) ≫ τ.app x ⊵ₗ (g ⊙ₗ m)) ↔
      (τ.app x ▷ g) ⊵ₗ m = ((β_ g (L.obj x)).inv ≫ (β_ (L.obj x) g).inv) ⊵ₗ m := by
    rw [e.θ_action]
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      MonoidalLeftAction.hom_inv_actionHomLeft_assoc, Iso.inv_hom_id_assoc, cancel_epi]
    rw [MonoidalLeftAction.comp_actionHomLeft, ← cancel_epi ((β_ g (L.obj x)).hom ⊵ₗ m),
      MonoidalLeftAction.hom_inv_actionHomLeft_assoc, ← cancel_mono (αₗ (L.obj x) g m).hom]
    simp [MonoidalLeftAction.actionHomLeft_action, eq_comm]
  refine ⟨fun h x => eq_of_actionHomLeft_eq fun m => (key x m).1 (h x m),
    fun h x m => (key x m).2 (congrArg (· ⊵ₗ m) (h x))⟩

variable [IsAlgClosed k] [IsFusion k C.carrier] [M.alphaMinus.IsEquivalence]

/-- **A module autoequivalence that carries the identity is the identity**, over a
non-degenerate category. -/
theorem exists_iso_id_of_carries_id (hC : HasTrivialMugerCenter C.carrier) [L.IsEquivalence]
    (e : M.TransportIso L) (F : M.carrier ⥤ M.carrier) [F.LeftLinear C.carrier]
    (hF : IsRightExactLinear k F) [F.IsEquivalence] (h : Carries F e e (𝟙 L)) :
    ∃ φ : F ≅ 𝟭 M.carrier, ∀ (a : C.carrier) (m : M.carrier),
      δₗ F a m ≫ a ⊴ₗ φ.hom.app m = φ.hom.app (a ⊙ₗ m) := by
  obtain ⟨g, hg, φ, hφ⟩ := exists_invertible_iso_alphaMinus F hF
  have hφ' : ∀ (a : C.carrier) (m : M.carrier), δₗ F a m ≫ a ⊴ₗ φ.inv.app m =
      φ.inv.app (a ⊙ₗ m) ≫ δₗ (M.alphaMinus.obj g).toFunctor a m := by
    intro a m
    rw [← cancel_epi (φ.hom.app (a ⊙ₗ m)), ← reassoc_of% hφ a m,
      ← MonoidalLeftAction.actionHomRight_comp]
    simp
  have hc := (carries_alphaMinus_iff e g (𝟙 L)).1 (h.of_iso φ.symm hφ')
  have ht : mugerCenter C.carrier g := by
    intro z _
    obtain ⟨x, ⟨i⟩⟩ : ∃ x, Nonempty (L.obj x ≅ z) := ⟨_, ⟨L.objObjPreimageIso z⟩⟩
    have h1 := hc x
    rw [NatTrans.id_app, id_whiskerRight] at h1
    have h2 : (β_ g (L.obj x)).hom ≫ (β_ (L.obj x) g).hom = 𝟙 _ := by
      have h3 := congrArg (fun f => (β_ g (L.obj x)).hom ≫ f ≫ (β_ (L.obj x) g).hom) h1
      simpa using h3
    change (β_ g z).hom ≫ (β_ z g).hom = 𝟙 _
    rw [← cancel_epi (g ◁ i.hom), BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_left, reassoc_of% h2, Category.comp_id]
  obtain ⟨i⟩ := nonempty_iso_unit_of_invertible_transparent k hC hg ht
  let ψ : M.alphaMinus.obj g ≅ 𝟙_ _ :=
    M.alphaMinus.mapIso i ≪≫ (Functor.Monoidal.εIso M.alphaMinus).symm
  let ψ' : (M.alphaMinus.obj g).toFunctor ≅ 𝟭 M.carrier :=
    ⟨ModuleEnd.natTrans ψ.hom, ModuleEnd.natTrans ψ.inv,
      congrArg ModuleEnd.natTrans ψ.hom_inv_id, congrArg ModuleEnd.natTrans ψ.inv_hom_id⟩
  refine ⟨φ.symm ≪≫ ψ', fun a m => ?_⟩
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    MonoidalLeftAction.actionHomRight_comp, reassoc_of% hφ' a m]
  congr 1
  exact (ModuleEnd.δₗ_natTrans ψ.hom a m).trans (Category.comp_id _)

/-- **Every monoidal automorphism is carried by a module autoequivalence**, over a
non-degenerate category. -/
theorem exists_autoequivalence_carries [CharZero k] (hC : HasTrivialMugerCenter C.carrier)
    [L.IsEquivalence] (e : M.TransportIso L) (τ : L ≅ L) [NatTrans.IsMonoidal τ.hom] :
    ∃ g : C.carrier, TensorCat.IsInvertible g ∧
      Carries (M.alphaMinus.obj g).toFunctor e e τ.hom := by
  obtain ⟨σ, hσ⟩ := exists_natIso_of_isEquivalence L
    (G := 𝟭 C.carrier) (G' := 𝟭 C.carrier) (L.rightUnitor ≪≫ τ ≪≫ L.rightUnitor.symm)
  have hσ' (x : C.carrier) : σ.hom.app (L.obj x) = τ.hom.app x := by
    rw [hσ]; simp
  have hn {a b : C.carrier} (f : a ⟶ b) : f ≫ σ.hom.app b = σ.hom.app a ≫ f :=
    σ.hom.naturality f
  have : NatTrans.IsMonoidal σ.hom := by
    refine ⟨?_, fun a b => ?_⟩
    · simp only [Functor.id_obj, id_ε, Category.id_comp]
      rw [← cancel_mono (ε L), ← hn, hσ', NatTrans.IsMonoidal.unit]
      simp
    · simp only [Functor.id_obj, id_μ, Category.id_comp, Category.comp_id]
      let i := L.objObjPreimageIso a
      let j := L.objObjPreimageIso b
      rw [← cancel_epi (i.hom ⊗ₘ j.hom), hn, MonoidalCategory.tensorHom_comp_tensorHom, hn i.hom,
        hn j.hom, hσ', hσ', ← MonoidalCategory.tensorHom_comp_tensorHom]
      congr 1
      rw [← cancel_mono (μ L _ _), ← hn, hσ', NatTrans.IsMonoidal.tensor]
  obtain ⟨g, hg, h⟩ := exists_invertible_of_monoidalAut k hC σ
  exact ⟨g, hg, (carries_alphaMinus_iff e g τ.hom).2 fun x => by rw [← hσ', h]⟩

end TransportIso

end SemisimpleModuleCat

end TensorCat
