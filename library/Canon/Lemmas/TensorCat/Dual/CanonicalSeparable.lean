/-
An algebra of internal endomorphisms over a category with an averaging datum is separable.
-/
import Canon.Lemmas.Ostrik.Separable
import Canon.Lemmas.TensorCat.Dual.Averaging
import Canon.Lemmas.TensorCat.Dual.CenterCoend

/-!
# Separable algebras of internal endomorphisms, by averaging

Let a linear monoidal category `E` with duals and with an averaging datum act bilinearly on
`N`, let `m` be an object of `N` from which every object is obtained naturally, by a functor
`G : N ⥤ E` with `G n ⊙ₗ m ≅ n`, and let `A = Hom(m, m)`. The evaluation
`Hom(m, n) ⊙ₗ m ⟶ n` has a section natural in `n`; its average over the averaging datum commutes
with the action of `E`, so `A` is a separable algebra
(`TensorCat.Ostrik.isSeparableAlgebra_endMon_of_averagingDatum`). Only the natural section is
used: `TensorCat.Ostrik.isSeparableAlgebra_endMon_of_natural_section`.
-/

universe w v u v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction

namespace TensorCat

namespace ActionFamily

variable {𝒞 : Type u} [Category.{v} 𝒞] [MonoidalCategory 𝒞]
variable {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction 𝒞 N]

/-- A functor applied to a family. -/
@[simps]
def mapFamily {Φ Γ : N ⥤ N} (t : ActionFamily 𝒞 Φ Γ) (F : N ⥤ N) :
    ActionFamily 𝒞 (Φ ⋙ F) (Γ ⋙ F) where
  app c n := F.map (t.app c n)
  naturality_left g n := by
    simp only [Functor.comp_map, ← F.map_comp, t.naturality_left]
  naturality_right c _ _ h := by
    simp only [Functor.comp_map, ← F.map_comp, t.naturality_right]

/-- Averaging commutes with applying a functor. -/
theorem avg_mapFamily {Φ Γ : N ⥤ N} (t : ActionFamily 𝒞 Φ Γ) (F : N ⥤ N)
    (D : AveragingDatum 𝒞) (n : N) : (t.mapFamily F).avg D n = F.map (t.avg D n) := by
  simp only [avg, theta, conj, mapFamily_app, Functor.comp_map, ← F.map_comp]

end ActionFamily

namespace Ostrik

variable (k : Type w) [Field k] {E : Type u} [Category.{v} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [MonoidalPreadditive E] {N : Type u₂} [Category.{v₂} N] [Preadditive N]
  [Linear k N] [MonoidalLeftAction E N] [ActionLinear k E N] {m : N}

include k in
/-- Averaging makes natural sections of the evaluations `Hom(m, n) ⊙ₗ m ⟶ n` compatible with the
action of `E`. -/
theorem exists_action_section_ev (ih : ∀ n : N, InternalHom E m n)
    (hdual : ∀ U : E, ∃ U' : E, Nonempty (ExactPairing U U')) (D : AveragingDatum E)
    (hD : D.IsAdditivelyPresented) (hiso : ∀ (X : E) (n : N), IsIso (tau ih X n))
    (q : ∀ n, n ⟶ (ih n).obj ⊙ₗ m)
    (hqn : ∀ {n n' : N} (f : n ⟶ n'), f ≫ q n' = q n ≫ ihomMap ih f ⊵ₗ m)
    (hq : ∀ n, q n ≫ (ih n).ev = 𝟙 n) :
    ∃ σ : ∀ n, n ⟶ (ih n).obj ⊙ₗ m, (∀ n, σ n ≫ (ih n).ev = 𝟙 n) ∧
      (∀ {n n' : N} (f : n ⟶ n'), f ≫ σ n' = σ n ≫ ihomMap ih f ⊵ₗ m) ∧
      ∀ U n, σ (U ⊙ₗ n) = U ⊴ₗ σ n ≫ (homActIso ih hiso U n).hom := by
  let H : N ⥤ N := ihom ih ⋙ actionRight E m
  -- its translates form a family, whose average is the sought section
  let t : ActionFamily E (𝟭 N) H :=
    { app := fun c n => c ⊴ₗ q n ≫ (homActIso ih hiso c n).hom
      naturality_left := fun {c c'} g n => by
        change g ⊵ₗ n ≫ c' ⊴ₗ q n ≫ _ = (c ⊴ₗ q n ≫ _) ≫ ihomMap ih (g ⊵ₗ n) ⊵ₗ m
        rw [← action_exchange_assoc, homActIso_naturality_left, Category.assoc]
      naturality_right := fun c n n' h => by
        change c ⊴ₗ h ≫ c ⊴ₗ q n' ≫ _ = (c ⊴ₗ q n ≫ _) ≫ ihomMap ih (c ⊴ₗ h) ⊵ₗ m
        rw [← actionHomRight_comp_assoc, hqn h, actionHomRight_comp_assoc, homActIso_naturality_right, Category.assoc] }
  let ev : H ⟶ 𝟭 N :=
    { app := fun n => (ih n).ev, naturality := fun _ _ f => ihomMap_ev ih f }
  have htev : ∀ c n, (c ⊴ₗ q n ≫ (homActIso ih hiso c n).hom) ≫ (ih (c ⊙ₗ n)).ev =
      𝟙 (c ⊙ₗ n) := fun c n => by
    rw [Category.assoc, homActIso_hom, Category.assoc, tau_ev, Iso.inv_hom_id_assoc,
      ← actionHomRight_comp, hq, actionHomRight_id]
  have h₁ : ∀ n, t.avg D n ≫ (ih n).ev = 𝟙 n := fun n => by
    have : t.postcomp ev = ActionFamily.ofNatTrans (𝟙 (𝟭 N)) :=
      ActionFamily.ext (funext fun c => funext fun n => htev c n)
    calc t.avg D n ≫ (ih n).ev = (t.postcomp ev).avg D n := (t.avg_postcomp D ev n).symm
      _ = 𝟙 n := by rw [this, ActionFamily.avg_ofNatTrans]; rfl
  have hU : ∀ U : E, ∀ n,
      t.avg D (U ⊙ₗ n) = U ⊴ₗ t.avg D n ≫ (homActIso ih hiso U n).hom := fun U n => by
    obtain ⟨U', ⟨e⟩⟩ := hdual U
    let b : H ⋙ actionLeft N U ⟶ actionLeft N U ⋙ H :=
      { app := fun n => (homActIso ih hiso U n).hom
        naturality := fun _ _ h => homActIso_naturality_right ih hiso U h }
    have hs : t.shift U = ((t.mapFamily (actionLeft N U)).postcomp b :
        ActionFamily E (actionLeft N U) (actionLeft N U ⋙ H)) := by
      refine ActionFamily.ext (funext fun d => funext fun n => ?_)
      change (αₗ U d n).inv ≫ ((U ⊗ d) ⊴ₗ q n ≫ _) ≫ ihomMap ih (αₗ U d n).hom ⊵ₗ m =
        U ⊴ₗ (d ⊴ₗ q n ≫ (homActIso ih hiso d n).hom) ≫ (homActIso ih hiso U (d ⊙ₗ n)).hom
      rw [Category.assoc, homActIso_associativity, tensor_actionHomRight]
      simp only [Category.assoc, actionHomRight_comp, Iso.inv_hom_id_assoc]
    have a₁ : ∀ p : N, (actionRight E p).Additive := actionRight_additive k
    have a₂ : (actionLeft N U).Additive :=
      ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) U f g⟩
    rw [← t.avg_shift D U U' n (hD.isUniversalFor (actionRight E (U ⊙ₗ n) ⋙ 𝟭 N))
      (hD.isUniversalFor (actionRight E n ⋙ actionLeft N U ⋙ 𝟭 N)), hs]
    exact ((t.mapFamily (actionLeft N U)).avg_postcomp D b n).trans
      (congrArg (· ≫ b.app n) (t.avg_mapFamily (actionLeft N U) D n))
  exact ⟨fun n => t.avg D n, h₁, fun f => t.avg_naturality D f, hU⟩

include k in
/-- The algebra of internal endomorphisms of an object `m` is separable when `E` has duals and an
averaging datum and the evaluations `Hom(m, n) ⊙ₗ m ⟶ n` have sections natural in `n`. -/
theorem isSeparableAlgebra_endMon_of_natural_section (ih : ∀ n : N, InternalHom E m n)
    (hdual : ∀ U : E, ∃ U' : E, Nonempty (ExactPairing U U')) (D : AveragingDatum E)
    (hD : D.IsAdditivelyPresented) (q : ∀ n, n ⟶ (ih n).obj ⊙ₗ m)
    (hqn : ∀ {n n' : N} (f : n ⟶ n'), f ≫ q n' = q n ≫ ihomMap ih f ⊵ₗ m)
    (hq : ∀ n, q n ≫ (ih n).ev = 𝟙 n) :
    IsSeparableAlgebra (endMon ih).X := by
  have hiso : ∀ (X : E) (n : N), IsIso (tau ih X n) := fun X n => by
    obtain ⟨X', ⟨e⟩⟩ := hdual X
    exact isIso_tau ih X X' n
  obtain ⟨σ, hσ₁, hσ₂, hσ₃⟩ :=
    exists_action_section_ev k ih hdual D hD hiso q hqn hq
  have hσ : (ih m).ev ≫ σ m = ((ih m).obj ⊴ₗ σ m ≫ (homActIso ih hiso (ih m).obj m).hom) ≫
      ihomMap ih (ih m).ev ⊵ₗ m :=
    (hσ₂ (ih m).ev).trans (congrArg (fun x => x ≫ ihomMap ih (ih m).ev ⊵ₗ m)
      (hσ₃ (ih m).obj m))
  have := hiso (ih m).obj m
  refine exists_section_comp ih (σ m) (hσ₁ m) (hσ.trans ?_)
  rw [homActIso_hom, comp_eq_tau_comp_ihomMap_ev, comp_actionHomLeft]
  simp only [Category.assoc]

include k in
/-- The algebra of internal endomorphisms of an object `m` is separable when `E` has duals and an
averaging datum and every object `n` is naturally of the form `G n ⊙ₗ m`. -/
theorem isSeparableAlgebra_endMon_of_averagingDatum (ih : ∀ n : N, InternalHom E m n)
    (hdual : ∀ U : E, ∃ U' : E, Nonempty (ExactPairing U U')) (D : AveragingDatum E)
    (hD : D.IsAdditivelyPresented) (G : N ⥤ E) (j : G ⋙ actionRight E m ≅ 𝟭 N) :
    IsSeparableAlgebra (endMon ih).X := by
  obtain ⟨J, hJ, hJ'⟩ : ∃ J : ∀ n, G.obj n ⊙ₗ m ≅ n,
      (∀ {n n' : N} (f : n ⟶ n'), G.map f ⊵ₗ m ≫ (J n').hom = (J n).hom ≫ f) ∧
        ∀ {n n' : N} (f : n ⟶ n'), f ≫ (J n').inv = (J n).inv ≫ G.map f ⊵ₗ m :=
    ⟨fun n => j.app n, fun f => j.hom.naturality f, fun f => j.inv.naturality f⟩
  -- a section of the evaluation that is natural in the object
  have he : ∀ {n n' : N} (f : n ⟶ n'),
      G.map f ≫ (ih n').homEquiv (G.obj n') (J n').hom =
        (ih n).homEquiv (G.obj n) (J n).hom ≫ ihomMap ih f := fun {n n'} f => by
    apply (ih n').hom_ext_ev
    rw [comp_actionHomLeft, Category.assoc, InternalHom.homEquiv_actionHomLeft_comp_ev,
      comp_actionHomLeft, Category.assoc, ihomMap_ev,
      ← Category.assoc _ (ih n).ev, InternalHom.homEquiv_actionHomLeft_comp_ev]
    exact hJ f
  obtain ⟨q, hqn, hq⟩ : ∃ q : ∀ n, n ⟶ (ih n).obj ⊙ₗ m,
      (∀ {n n' : N} (f : n ⟶ n'), f ≫ q n' = q n ≫ ihomMap ih f ⊵ₗ m) ∧
        ∀ n, q n ≫ (ih n).ev = 𝟙 n := by
    refine ⟨fun n => (J n).inv ≫ (ih n).homEquiv (G.obj n) (J n).hom ⊵ₗ m, fun {n n'} f => ?_,
      fun n => ?_⟩
    · rw [Category.assoc, ← comp_actionHomLeft, ← he, comp_actionHomLeft,
        reassoc_of% (hJ' f)]
    · rw [Category.assoc, InternalHom.homEquiv_actionHomLeft_comp_ev, Iso.inv_hom_id]
  exact isSeparableAlgebra_endMon_of_natural_section k ih hdual D hD q hqn hq

end Ostrik

end TensorCat
