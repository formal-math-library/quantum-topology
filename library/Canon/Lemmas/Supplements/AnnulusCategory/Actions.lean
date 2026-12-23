/-
Module categories over the annulus, as module categories over a tensor category.
-/
import Canon.Lemmas.BraidedDualizability.MopDual.ActionExtensionRight
import Canon.Lemmas.Supplements.AnnulusCategory.Balancing
import Canon.Lemmas.Supplements.AnnulusCategory.Extension
import Canon.Lemmas.Supplements.AnnulusCategory.Families
import Canon.FurtherTheorems.AnnulusTensor
import Mathlib.CategoryTheory.Monoidal.Action.End

/-!
# The actions of the tensor category of the annulus

A module category over `A` with a loop is one over the tensor category `D` of the annulus.

* `Supplements.exists_restrictsToRight`: for right module categories, where the loop is a braided
  module structure.
* `Supplements.exists_restrictsToLeft`: for left module categories.
-/

universe u

open CategoryTheory MonoidalCategory PrTensor TensorCat
open BraidedDualizability.TensDual (exists_leftAction exists_rightAction)
open Functor.LaxMonoidal (μ ε)
open Functor.OplaxMonoidal (δ η)
open scoped MonoidalLeftAction MonoidalRightAction

noncomputable section

namespace Supplements

attribute [local instance] endofunctorMonoidalCategory

section Automorphisms

variable {A : Type*} [Category* A] [MonoidalCategory A] [BraidedCategory A]
  {N : Type*} [Category* N]

open MonoidalRightAction in
/-- A braided module structure is an automorphism of the tensor functor `A → End(N)` that obeys the
laws (3.4) and (3.5). -/
theorem exists_isAnnulusAutomorphism_curriedAction [MonoidalRightAction A N]
    (E : BraidedModuleCategory A N) : ∃ t : curriedAction A N ≅ curriedAction A N,
      AnnulusTensor.IsAnnulusAutomorphism (curriedAction A N) t ∧
        ∀ a n, (t.hom.app a).app n = (E.aut n a).hom := by
  have hn {m n : N} (a : A) (g : m ⟶ n) :
      g ⊵ᵣ a ≫ (E.aut n a).hom = (E.aut m a).hom ≫ g ⊵ᵣ a := by
    simpa using E.aut_naturality g (𝟙 a)
  have ha {a b : A} (f : a ⟶ b) (n : N) :
      n ⊴ᵣ f ≫ (E.aut n b).hom = (E.aut n a).hom ≫ n ⊴ᵣ f := by
    simpa using E.aut_naturality (𝟙 n) f
  refine ⟨NatIso.ofComponents (fun a => NatIso.ofComponents (fun n => E.aut n a) fun g => hn a g)
    fun f => NatTrans.ext (funext fun n => ha f n), ⟨fun a b => NatTrans.ext (funext fun n =>
      E.aut_action n a b), fun a b => NatTrans.ext (funext fun n => ?_)⟩, fun _ _ => rfl⟩
  refine (E.aut_tensor n a b).trans ?_
  change _ = n ⊴ᵣ (β_ a b).hom ≫ n ⊴ᵣ (β_ b a).hom ≫ (αᵣ n a b).hom ≫
    ((E.aut (n ⊙ᵣ a) b).hom ≫ (E.aut n a).hom ⊵ᵣ b) ≫ (αᵣ n a b).inv
  rw [Category.assoc]

open MonoidalLeftAction in
/-- The loop of a module category over the annulus is an automorphism of the tensor functor
`A → End(N)` that obeys the laws (3.4) and (3.5). -/
theorem IsAnnulusModule.exists_isAnnulusAutomorphism [MonoidalLeftAction A N]
    {Λ : ∀ (a : A) (n : N), a ⊙ₗ n ≅ a ⊙ₗ n} (h : IsAnnulusModule Λ) :
    ∃ t : curriedActionMop A N ≅ curriedActionMop A N,
      AnnulusTensor.IsAnnulusAutomorphism (curriedActionMop A N) t ∧
        ∀ a n, (t.hom.app a).unmop.app n = (Λ a n).hom := by
  have hn {m n : N} (a : A) (g : m ⟶ n) : a ⊴ₗ g ≫ (Λ a n).hom = (Λ a m).hom ≫ a ⊴ₗ g := by
    simpa using h.naturality (𝟙 a) g
  have ha {a b : A} (f : a ⟶ b) (n : N) : f ⊵ₗ n ≫ (Λ b n).hom = (Λ a n).hom ≫ f ⊵ₗ n := by
    simpa using h.naturality f (𝟙 n)
  refine ⟨NatIso.ofComponents (fun a => Iso.mop (NatIso.ofComponents (Λ a) fun g => hn a g))
    fun f => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n => ha f n)), ⟨fun a b =>
      MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n => h.id_tensor a b n)), fun a b =>
        MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n => ?_))⟩, fun _ _ => rfl⟩
  refine (h.tensor a b n).trans ?_
  change _ = (β_ a b).hom ⊵ₗ n ≫ (β_ b a).hom ⊵ₗ n ≫ (αₗ a b n).hom ≫
    ((Λ a (b ⊙ₗ n)).hom ≫ a ⊴ₗ (Λ b n).hom) ≫ (αₗ a b n).inv
  rw [reassoc_of% hn a (Λ b n).hom, Category.assoc]

end Automorphisms

variable {k : Type u} [Field k] {A : Type (u + 1)} [Category.{u} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [BraidedCategory A]
  {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  {I : A ⥤ D} [I.Monoidal] {ν : I ≅ I}
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [IsLocallyPresentable.{u} N]

/-- Morphisms at the discs between cocontinuous functors are natural for all morphisms between the
discs if they are so for those of `A` and for the loops. -/
theorem IsAnnulusCategory.isNaturalOnDiscs (h : IsAnnulusCategory k I ν) {B J : Type*} [Category* B]
    {V : J → B ⥤ N} (hV : ∀ {X Y : B} {f g : X ⟶ Y}, (∀ j, (V j).map f = (V j).map g) → f = g)
    {G H : D ⥤ B} (hG : ∀ j, IsCocontinuousLinear k (G ⋙ V j))
    (hH : ∀ j, IsCocontinuousLinear k (H ⋙ V j)) : IsNaturalOnDiscs ν G H :=
  fun θ hθ hθ' X Y f => hV fun j => by
    obtain ⟨γ, hγ⟩ := h.exists_natTrans (hG j) (hH j) (fun X => (V j).map (θ X))
      (fun g => by simpa using congrArg (V j).map (hθ g))
      fun X Y => by simpa using congrArg (V j).map (hθ' X Y)
    simpa [hγ] using γ.naturality f

/-- A braided module category over `A` is a right module category over the annulus. -/
theorem exists_restrictsToRight (h : IsAnnulusCategory k I ν) [MonoidalRightAction A N]
    (hN : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction A N))
    (E : BraidedModuleCategory A N) :
    ∃ (_ : MonoidalRightAction D N) (φ : ∀ (n : N) (a : A), n ⊙ᵣ I.obj a ≅ n ⊙ᵣ a),
      IsCocontinuousBilinear k (MonoidalRightAction.curriedAction D N) ∧
        RestrictsToRight I ν E.aut φ := by
  obtain ⟨t, ht, ht'⟩ := exists_isAnnulusAutomorphism_curriedAction E
  have hb := ht.isAnnulusBalancing_goRound
  obtain ⟨T, v, hT, hv, hv', hvt⟩ := h.exists_bifunctor
    (Z := (MonoidalRightAction.curriedAction A N).flip) ⟨hN.2, hN.1⟩
    (t := fun n X Y => (goRound _ t X Y).app n)
    (fun n => ⟨fun f g => congrArg (fun s => s.app n) (hb.naturality f g),
      fun X Y Z => congrArg (fun s => s.app n) (hb.tensor X Y Z)⟩)
    fun f X Y => ((goRound _ t X Y).hom.naturality f).symm
  let Φ : D ⥤ N ⥤ N := T.flip
  let e : LoopExtension ν t Φ :=
    .ofTurn (fun X => NatIso.ofComponents (fun n => v n X) fun f => hv f X)
      (fun f => NatTrans.ext (funext fun n => hv' n f))
      fun X Y => NatTrans.ext (funext fun n => hvt n X Y)
  have hD := h.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hV {X Y : N ⥤ N} {f g : X ⟶ Y}
      (hfg : ∀ n, ((evaluation N N).obj n).map f = ((evaluation N N).obj n).map g) : f = g :=
    NatTrans.ext (funext hfg)
  let := discMonoidal I
  let := Monoidal.fromInducedMonoidal _ (discData I)
  let := e.discFunctorMonoidal h.toIsAnnulusAutomorphism ht
    (fun Z => h.isNaturalOnDiscs hV (fun n => hT.1 (n ⊙ᵣ Z))
      fun n => (hD.1 (I.obj Z)).comp k (hT.1 n))
    fun Z => h.isNaturalOnDiscs hV (fun n => (hT.1 n).comp k (hN.1 Z))
      fun n => (hD.2 (I.obj Z)).comp k (hT.1 n)
  let := MonoidalRightAction.actionOfMonoidalFunctorToEndofunctor e.discFunctor
  obtain ⟨R, hR, ⟨r⟩⟩ := exists_rightAction h.isCocontDense_disc hD Φ ⟨hT.2, hT.1⟩
    (NatIso.ofComponents (fun X => e.iso X) fun {X Y} f =>
      (Iso.hom_inv_id_assoc (e.iso X) (Φ.map f.hom ≫ (e.iso Y).hom)).symm)
  let w (n : N) (a : A) : n ⊙ᵣ a ≅ n ⊙ᵣ I.obj a := r.iso n a
  have hw (n : N) {a b : A} (f : I.obj a ⟶ I.obj b) {f' : n ⊙ᵣ a ⟶ n ⊙ᵣ b}
      (hf : ((e.iso a).inv ≫ Φ.map f ≫ (e.iso b).hom).app n = f') :
      n ⊴ᵣ f ≫ (w n b).inv = (w n a).inv ≫ f' := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hf]
    exact (r.naturality_right n (InducedCategory.homMk f)).symm
  have hw' {m n : N} (f : m ⟶ n) (a : A) : f ⊵ᵣ I.obj a ≫ (w n a).inv = (w m a).inv ≫ f ⊵ᵣ a := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (r.naturality_left f a).symm
  refine ⟨R, fun n a => (w n a).symm, hR, fun {m n a b} f g => ?_, fun n a b => ?_, fun n => ?_,
    fun n a => hw n _ ((congrArg (fun s => s.app n) (e.inv_comp_map_loop_comp_hom a)).trans
      (ht' a n))⟩
  · change (f ⊙ᵣₘ I.map g) ≫ (w n b).inv = (w m a).inv ≫ (f ⊙ᵣₘ g)
    rw [MonoidalRightAction.actionHom_def, MonoidalRightAction.actionHom_def, Category.assoc,
      hw n (I.map g) (f' := n ⊴ᵣ g) (congrArg (fun s => s.app n) (e.inv_comp_map_comp_hom g)),
      reassoc_of% hw']
  · have hr : (w n (a ⊗ b)).hom ≫ n ⊴ᵣ δ I a b ≫ (αᵣ n (I.obj a) (I.obj b)).hom =
      (αᵣ n a b).hom ≫ (w (n ⊙ᵣ a) b).hom ≫ (w n a).hom ⊵ᵣ I.obj b := r.associativity n a b
    change n ⊴ᵣ μ I a b ≫ (w n (a ⊗ b)).inv ≫ (αᵣ n a b).hom =
      (αᵣ n (I.obj a) (I.obj b)).hom ≫ (w n a).inv ⊵ᵣ I.obj b ≫ (w (n ⊙ᵣ a) b).inv
    rw [← cancel_mono ((w (n ⊙ᵣ a) b).hom ≫ (w n a).hom ⊵ᵣ I.obj b), Category.assoc,
      Category.assoc, ← hr, Iso.inv_hom_id_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
      Functor.Monoidal.μ_δ]
    simp
  · have hr : (w n (𝟙_ A)).hom ≫ n ⊴ᵣ η I ≫ (ρᵣ n).hom = (ρᵣ n).hom := r.unitality n
    change n ⊴ᵣ ε I ≫ (w n (𝟙_ A)).inv ≫ (ρᵣ n).hom = (ρᵣ n).hom
    rw [← hr, Iso.inv_hom_id_assoc, ← MonoidalRightAction.actionHomRight_comp_assoc,
      Functor.Monoidal.ε_η]
    simp

/-- A left module category over `A` with a loop is one over the annulus. -/
theorem exists_restrictsToLeft (h : IsAnnulusCategory k I ν) [MonoidalLeftAction A N]
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A N))
    {Λ : ∀ (a : A) (n : N), a ⊙ₗ n ≅ a ⊙ₗ n} (hΛ : IsAnnulusModule Λ) :
    ∃ (_ : MonoidalLeftAction D N) (φ : ∀ (a : A) (n : N), I.obj a ⊙ₗ n ≅ a ⊙ₗ n),
      IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction D N) ∧
        RestrictsToLeft I ν Λ φ := by
  obtain ⟨t, ht, ht'⟩ := hΛ.exists_isAnnulusAutomorphism
  have hb := ht.isAnnulusBalancing_goRound
  obtain ⟨T, v, hT, hv, hv', hvt⟩ := h.exists_bifunctor
    (Z := (MonoidalLeftAction.curriedAction A N).flip) ⟨hN.2, hN.1⟩
    (t := fun n X Y => (goRound _ t X Y).unmop.app n)
    (fun n => ⟨fun f g => congrArg (fun s => s.unmop.app n) (hb.naturality f g),
      fun X Y Z => congrArg (fun s => s.unmop.app n) (hb.tensor X Y Z)⟩)
    fun f X Y => ((goRound _ t X Y).hom.unmop.naturality f).symm
  let Φ : D ⥤ (N ⥤ N)ᴹᵒᵖ := T.flip ⋙ mopFunctor _
  let e : LoopExtension ν t Φ :=
    .ofTurn (fun X => Iso.mop (NatIso.ofComponents (fun n => v n X) fun f => hv f X))
      (fun f => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n => hv' n f)))
      fun X Y => MonoidalOpposite.hom_ext (NatTrans.ext (funext fun n => hvt n X Y))
  have hD := h.isPrTensor.isCocontinuousBilinear_curriedTensor
  have hV {X Y : (N ⥤ N)ᴹᵒᵖ} {f g : X ⟶ Y} (hfg : ∀ n, (unmopFunctor _ ⋙ (evaluation N N).obj n).map
      f = (unmopFunctor _ ⋙ (evaluation N N).obj n).map g) : f = g :=
    MonoidalOpposite.hom_ext (NatTrans.ext (funext hfg))
  let := discMonoidal I
  let := Monoidal.fromInducedMonoidal _ (discData I)
  let := e.discFunctorMonoidal h.toIsAnnulusAutomorphism ht
    (fun Z => h.isNaturalOnDiscs hV (fun n => (hT.1 n).comp k (hN.1 Z))
      fun n => (hD.1 (I.obj Z)).comp k (hT.1 n))
    fun Z => h.isNaturalOnDiscs hV (fun n => hT.1 (Z ⊙ₗ n))
      fun n => (hD.2 (I.obj Z)).comp k (hT.1 n)
  let := MonoidalLeftAction.actionOfMonoidalFunctorToEndofunctorMop e.discFunctor
  obtain ⟨R, hR, ⟨r⟩⟩ := exists_leftAction h.isCocontDense_disc hD T.flip ⟨hT.2, hT.1⟩
    (NatIso.ofComponents (fun X => (e.iso X).unmop) fun {X Y} f => congrArg (fun s => s.unmop)
      (Iso.hom_inv_id_assoc (e.iso X) (Φ.map f.hom ≫ (e.iso Y).hom)).symm)
  let w (a : A) (n : N) : a ⊙ₗ n ≅ I.obj a ⊙ₗ n := r.iso a n
  have hw (n : N) {a b : A} (f : I.obj a ⟶ I.obj b) {f' : a ⊙ₗ n ⟶ b ⊙ₗ n}
      (hf : ((e.iso a).inv ≫ Φ.map f ≫ (e.iso b).hom).unmop.app n = f') :
      f ⊵ₗ n ≫ (w b n).inv = (w a n).inv ≫ f' := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, ← hf]
    exact (r.naturality_left (InducedCategory.homMk f) n).symm
  have hw' (a : A) {m n : N} (f : m ⟶ n) : I.obj a ⊴ₗ f ≫ (w a n).inv = (w a m).inv ≫ a ⊴ₗ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (r.naturality_right a f).symm
  refine ⟨R, fun a n => (w a n).symm, hR, fun {a b m n} g f => ?_, fun a b n => ?_, fun n => ?_,
    fun a n => hw n _ ((congrArg (fun s => s.unmop.app n) (e.inv_comp_map_loop_comp_hom a)).trans
      (ht' a n))⟩
  · change (I.map g ⊙ₗₘ f) ≫ (w b n).inv = (w a m).inv ≫ (g ⊙ₗₘ f)
    rw [MonoidalLeftAction.actionHom_def, MonoidalLeftAction.actionHom_def, Category.assoc, hw',
      reassoc_of% hw m (I.map g) (f' := g ⊵ₗ m)
        (congrArg (fun s => s.unmop.app m) (e.inv_comp_map_comp_hom g))]
  · have hr : (w (a ⊗ b) n).hom ≫ δ I a b ⊵ₗ n ≫ (αₗ (I.obj a) (I.obj b) n).hom =
      (αₗ a b n).hom ≫ (w a (b ⊙ₗ n)).hom ≫ I.obj a ⊴ₗ (w b n).hom := r.associativity a b n
    change μ I a b ⊵ₗ n ≫ (w (a ⊗ b) n).inv ≫ (αₗ a b n).hom =
      (αₗ (I.obj a) (I.obj b) n).hom ≫ I.obj a ⊴ₗ (w b n).inv ≫ (w a (b ⊙ₗ n)).inv
    rw [← cancel_mono ((w a (b ⊙ₗ n)).hom ≫ I.obj a ⊴ₗ (w b n).hom), Category.assoc,
      Category.assoc, ← hr, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      Functor.Monoidal.μ_δ]
    simp
  · have hr : (w (𝟙_ A) n).hom ≫ η I ⊵ₗ n ≫ (λₗ n).hom = (λₗ n).hom := r.unitality n
    change ε I ⊵ₗ n ≫ (w (𝟙_ A) n).inv ≫ (λₗ n).hom = (λₗ n).hom
    rw [← hr, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      Functor.Monoidal.ε_η]
    simp

end Supplements

end
