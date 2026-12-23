import Canon.Other.Proofs.FactorizationHomology.PushOffDisc
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.OperatorLaws
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps

/-!
# Isotopies of one disc with the unit in it

An isotopy of one disc acts trivially when the disc carries the unit: pushed off a marked disc it
is the restriction of an isotopy of two discs which forgets to the constant one.

## Main results

* `Canon.ModuleCocone.conjugate_unit_transport`.
-/

open CategoryTheory Limits MonoidalCategory Opposite Topology
open scoped unitInterval

noncomputable section

namespace Canon.ModuleCocone

universe w v u uM

attribute [local instance] ModuleActions.linearOpposite

section Topology

variable {M : Type uM} [TopologicalSpace M] {o : SurfaceOrientation M} (P : PushOffDisc o)

/-- The marked disc joined to a disc. -/
abbrev joinOne : C(DiscEmbeddings o 1, DiscEmbeddings o 2) :=
  P.join 1

/-- Forgetting the marked disc leaves the pushed disc. -/
theorem drop_joinOne (e : DiscEmbeddings o 1) :
    (DiscConfiguration.drop 1).precomp (joinOne P e) = P.pushStage 1 e :=
  DiscEmbeddings.ext fun i z => by
    simp [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.drop,
      PushOffDisc.join_succ]
    rfl

/-- Forgetting the pushed disc leaves the marked disc. -/
theorem drop_relabel_joinOne (e : DiscEmbeddings o 1) :
    (DiscConfiguration.drop 1).precomp
      ((DiscConfiguration.relabel (swapFirst 0)).precomp (joinOne P e)) = P.disc :=
  DiscEmbeddings.ext fun i z => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    simp [DiscConfiguration.precomp_apply, DiscConfiguration.toFun, DiscConfiguration.drop,
      DiscConfiguration.relabel, swapFirst]
    rfl

/-- The push, as a homotopy to forgetting the marked disc after joining it. -/
def pushHomotopy : (ContinuousMap.id (DiscEmbeddings o 1)).Homotopy
    ((DiscConfiguration.drop 1).precomp.comp (joinOne P)) where
  toFun z := P.pushStage z.1 z.2
  continuous_toFun := by
    have : LocallyCompactSpace PlaneDisc := Metric.isOpen_ball.locallyCompactSpace
    refine continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _ ?_)
    exact P.pushBy.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
      (continuous_eval.comp
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)))
  map_zero_left e := DiscEmbeddings.ext fun i z => P.pushBy_zero _
  map_one_left e := (drop_joinOne P e).symm

end Topology

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [Preadditive A] [Linear k A] [BraidedCategory A] {M : Type uM} [TopologicalSpace M]
  {o : SurfaceOrientation M} (e₁ : DiscEmbeddings o 1)
  [∀ r, PathConnectedSpace (DiscEmbeddings o r)] (X : OperatorObject k A o)

variable (hid : ∀ {r : ℕ} (x : FundamentalGroupoid (DiscEmbeddings o (r + 1))),
    X.transport (𝟙 x) = 𝟙 _)
  (hcomp : ∀ {r : ℕ} {x y z : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y)
    (q : y ⟶ z), X.transport (p ≫ q) = X.transport p ≫ X.transport q)
  (hrelabel : ∀ {r : ℕ} (τ : Equiv.Perm (Fin (r + 1)))
    {x y : FundamentalGroupoid (DiscEmbeddings o (r + 1))} (p : x ⟶ y),
    (X.relabel τ x).hom ≫ conjugate _ (relabelCanonical k A τ)
        (X.transport ((FundamentalGroupoid.map (DiscConfiguration.relabel τ).precomp).map p)) =
      X.transport p ≫ (X.relabel τ y).hom)
  (hunit : ∀ (r : ℕ) {x y : FundamentalGroupoid (DiscEmbeddings o (r + 2))} (p : x ⟶ y),
    X.transport ((FundamentalGroupoid.map (DiscConfiguration.drop (r + 1)).precomp).map p) ≫
        (X.unit (r + 1) y).hom =
      (X.unit (r + 1) x).hom ≫ conjugate _ (unitCanonical k A (r + 1)) (X.transport p))

omit [∀ r, PathConnectedSpace (DiscEmbeddings o r)] [BraidedCategory A] in
/-- A conjugate which is trivial at a tuple is so after any change of variables. -/
theorem app_conjugate_eq_id_iff {r n : ℕ} (Q : (Fin r → A) ⥤ (Fin n → A))
    (c : DiscTuple.tensorYoneda k A n ⋙ (Functor.whiskeringLeft _ _ _).obj Q ≅
      DiscTuple.tensorYoneda k A r) {N : Aᵒᵖ}
    (φ : (DiscTuple.tensorYoneda k A n).obj N ⟶ (DiscTuple.tensorYoneda k A n).obj N)
    (Z : Fin r → A) : (conjugate Q c φ).app Z = 𝟙 _ ↔ φ.app (Q.obj Z) = 𝟙 _ := by
  show ((c.app N).app Z).inv ≫ φ.app (Q.obj Z) ≫ ((c.app N).app Z).hom = _ ↔ _
  rw [Iso.inv_comp_eq, Category.comp_id]
  exact ⟨fun h => (cancel_mono ((c.app N).app Z).hom).1 (h.trans (Category.id_comp _).symm),
    fun h => (congrArg (· ≫ _) h).trans (Category.id_comp _)⟩

include hid hrelabel hunit in
omit [∀ r, PathConnectedSpace (DiscEmbeddings o r)] in
theorem app_transport_drop {x : FundamentalGroupoid (DiscEmbeddings o 2)} (q : x ⟶ x)
    (hq : (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map
      ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map q) = 𝟙 _)
    (Z : Fin 0 → A) :
    (X.transport ((FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map q)).app
      ((DiscTuple.addUnit A 0).obj Z) = 𝟙 _ := by
  let q' := (FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map q
  let W := (DiscTuple.addUnit A 1).obj ((DiscTuple.addUnit A 0).obj Z)
  have h1 : (X.transport q').app W = 𝟙 _ := by
    refine (app_conjugate_eq_id_iff _ (unitCanonical k A 1) _ _).1 ?_
    have h := congr_app (hunit 0 q') ((DiscTuple.addUnit A 0).obj Z)
    rw [hq, hid] at h
    simp only [NatTrans.comp_app, NatTrans.id_app] at h
    exact ((cancel_epi ((X.unit 1 _).hom.app ((DiscTuple.addUnit A 0).obj Z))).1
      ((Category.comp_id _).trans ((Category.id_comp _).symm.trans h))).symm
  have hW : (DiscTuple.relabel A (swapFirst 0)).obj W = W := by
    funext i
    induction i using Fin.cases with
    | zero => rfl
    | succ i => obtain rfl : i = 0 := Fin.fin_one_eq_zero i; rfl
  have h2 : (X.transport q').app ((DiscTuple.relabel A (swapFirst 0)).obj W) = 𝟙 _ := by
    rw [hW]; exact h1
  have h3 : (X.transport q).app W = 𝟙 _ := by
    have h := congr_app (hrelabel (swapFirst 0) q) W
    simp only [NatTrans.comp_app] at h
    rw [(app_conjugate_eq_id_iff _ (relabelCanonical k A (swapFirst 0)) _ _).2 h2,
      Category.comp_id] at h
    exact (cancel_mono ((X.relabel (swapFirst 0) x).hom.app W)).1
      (h.symm.trans (Category.id_comp _).symm)
  have h := congr_app (hunit 0 q) ((DiscTuple.addUnit A 0).obj Z)
  simp only [NatTrans.comp_app] at h
  rw [(app_conjugate_eq_id_iff _ (unitCanonical k A 1) _ _).2 h3, Category.comp_id] at h
  exact (cancel_mono ((X.unit 1 _).hom.app _)).1 (h.trans (Category.id_comp _).symm)

include hid hcomp hrelabel hunit in
/-- Isotopies of one disc act trivially on the unit, if the chosen isotopies to the standard disc
do. -/
theorem conjugate_unit_transport (P : PushOffDisc o)
    (hstd : ∀ x : FundamentalGroupoid (DiscEmbeddings o 1),
      X.transport (pathToStandard e₁ x) = 𝟙 _)
    {x y : FundamentalGroupoid (DiscEmbeddings o 1)} (p : x ⟶ y) :
    conjugate _ (unitCanonical k A 0) (X.transport p) = 𝟙 _ := by
  refine NatTrans.ext (funext fun Z => (app_conjugate_eq_id_iff _ _ _ _).2 ?_)
  let W := (DiscTuple.addUnit A 0).obj Z
  have happ : ∀ {x y z : FundamentalGroupoid (DiscEmbeddings o 1)} (f : x ⟶ y) (g : y ⟶ z),
      (X.transport (f ≫ g)).app W = (X.transport f).app W ≫ (X.transport g).app W :=
    fun f g => congr_app (hcomp f g) W
  have hrefl : ∀ x : FundamentalGroupoid (DiscEmbeddings o 1),
      (X.transport (𝟙 x)).app W = 𝟙 _ := fun x => congr_app (hid x) W
  have hloop : ∀ {x : FundamentalGroupoid (DiscEmbeddings o 1)} (f : x ⟶ x),
      (X.transport f).app W = 𝟙 _ := fun {x} f => by
    obtain ⟨f', rfl⟩ := Path.Homotopic.Quotient.mk_surjective f
    let q : (FundamentalGroupoid.map (joinOne P)).obj x ⟶
        (FundamentalGroupoid.map (joinOne P)).obj x :=
      (FundamentalGroupoid.map (joinOne P)).map (Path.Homotopic.Quotient.mk f')
    have hq : (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map
        ((FundamentalGroupoid.map (DiscConfiguration.relabel (swapFirst 0)).precomp).map q) = 𝟙 _ :=
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t =>
        (drop_relabel_joinOne P (f' t)).trans (drop_relabel_joinOne P x.as).symm))
    let g : x ⟶ (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).obj
        ((FundamentalGroupoid.map (joinOne P)).obj x) :=
      Path.Homotopic.Quotient.mk ((pushHomotopy P).evalAt x.as)
    have hg : (Path.Homotopic.Quotient.mk f' : x ⟶ x) ≫ g =
        g ≫ (FundamentalGroupoid.map (DiscConfiguration.drop 1).precomp).map q :=
      Path.Homotopic.Quotient.eq.2 (Path.Homotopic.map_trans_evalAt (pushHomotopy P) f')
    have h := congrArg (fun t => (X.transport t).app W) hg
    simp only [happ] at h
    rw [app_transport_drop X hid hrelabel hunit q hq Z, Category.comp_id] at h
    have hgi : IsIso ((X.transport g).app W) :=
      ⟨(X.transport (inv g)).app W, by rw [← happ, IsIso.hom_inv_id, hrefl],
        by rw [← happ, IsIso.inv_hom_id, hrefl]⟩
    exact (cancel_mono ((X.transport g).app W)).1 (h.trans (Category.id_comp _).symm)
  have hp := congrArg (fun t => (X.transport t).app W)
    (show p ≫ pathToStandard e₁ y =
      pathToStandard e₁ x ≫ (inv (pathToStandard e₁ x) ≫ p ≫ pathToStandard e₁ y) by simp)
  simp only [happ] at hp
  rw [congr_app (hstd x) W, congr_app (hstd y) W] at hp
  erw [Category.comp_id, Category.id_comp] at hp
  refine hp.trans ((congrArg (_ ≫ ·) ?_).trans (((happ _ _).trans
    (congrArg (_ ≫ ·) (happ _ _))).symm.trans
      (hloop (inv (pathToStandard e₁ x) ≫ p ≫ pathToStandard e₁ y))))
  exact (Category.comp_id _).symm.trans (congrArg (_ ≫ ·) (congr_app (hstd y) W).symm)

end Canon.ModuleCocone

end
