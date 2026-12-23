import Canon.Lemmas.StableHomotopy.LevelBack
import Canon.Lemmas.StableHomotopy.SuspensionToShift

/-!
# Weak equivalences with inverses up to homotopy

Criteria for a map of spectra to be a weak equivalence: it has an inverse up to homotopy on every
level, or maps back from one level to the next that compose with it to the structure maps up to
homotopy.

## Main statements

* `SequentialSpectrum.weakEquivalences_of_levelBack_homotopicRel`
* `SequentialSpectrum.weakEquivalences_of_suspensionBack`
* `SequentialSpectrum.weakEquivalences_of_levelInverse`
-/

open CategoryTheory
open scoped unitInterval Topology

noncomputable section

namespace SequentialSpectrum

open GenLoop

variable {X Y : SequentialSpectrum.{0}}

/-- A map with maps back from the cylinders that compose with the map, on both sides and up to
homotopy relative to the collapsed part, to the structure maps is a weak equivalence. -/
theorem weakEquivalences_of_levelBack_homotopicRel {f : X ⟶ Y}
    (g : ∀ q, C(I × Y.space q, X.space (q + 1)))
    (hg : ∀ q, ∀ p ∈ collar (Y.base q), g q p = X.base (q + 1))
    (hgf : ∀ q, (X.structMap q).HomotopicRel
      ((g q).comp ((ContinuousMap.id I).prodMap (Hom.app f q))) (collar (X.base q)))
    (hfg : ∀ q, (Y.structMap q).HomotopicRel ((Hom.app f (q + 1)).comp (g q))
      (collar (Y.base q))) :
    weakEquivalences f := by
  have of_eq : ∀ {Z : Type} [TopologicalSpace Z] {z : Z} {d : ℕ} {a b : GenLoop (Fin d) Z z},
      a = b → GenLoop.Homotopic a b := fun h => h ▸ GenLoop.Homotopic.refl _
  have hgf' (q : ℕ) : ∀ p ∈ collar (X.base q),
      ((g q).comp ((ContinuousMap.id I).prodMap (Hom.app f q))) p = X.base (q + 1) :=
    fun p hp => hg q _ (hp.imp id (Or.imp id fun h =>
      (congrArg (Hom.app f q) h).trans (f.app_base q)))
  refine weakEquivalences_of_levelwise (fun k m _ x hx => ?_) fun k m _ y => ?_
  · induction x using Quotient.inductionOn with
    | _ γ =>
      refine Quotient.sound (?_ : GenLoop.Homotopic (X.suspendLoop k m γ) GenLoop.const)
      have h : GenLoop.Homotopic (f.mapLoop k γ) GenLoop.const := Quotient.exact hx
      refine (graphLoop_homotopicRel (X.structMap_collar k) (hgf' k) (hgf k) γ).trans
        ((of_eq (GenLoop.ext _ _ fun y => rfl)).trans
          ((graphLoop_homotopic (g k) (hg k) h).trans (of_eq (graphLoop_const _ _))))
  · induction y using Quotient.inductionOn with
    | _ δ =>
      refine ⟨⟦graphLoop (g k) (hg k) δ⟧, Quotient.sound ?_⟩
      refine (of_eq ?_).trans (graphLoop_homotopicRel (Y.structMap_collar k)
        (fun p hp => (congrArg (Hom.app f (k + 1)) (hg k p hp)).trans (f.app_base (k + 1)))
          (hfg k) δ).symm
      exact GenLoop.ext _ _ fun _ => rfl

/-- The point `[x, t]` of `X_q ∧ S¹` as a function on the cylinder on `X_q`. -/
def cylinderMk (X : SequentialSpectrum.{0}) (q : ℕ) : C(I × X.space q, X.suspension.space q) :=
  (X.suspensionMk q).comp ⟨Prod.swap, continuous_swap⟩

/-- A map `f : X ∧ S¹ → Y` with maps back `Y_q → X_{q+1}` that compose with `f` to the structure
maps, up to homotopy and a reflection of the circle on one side, is a weak equivalence. -/
theorem weakEquivalences_of_suspensionBack {f : X.suspension ⟶ Y}
    (b : ∀ q, C(Y.space q, X.space (q + 1))) (hb : ∀ q, b q (Y.base q) = X.base (q + 1))
    (h₁ : ∀ q, (X.structMap q).HomotopicRel
      ((b q).comp ((Hom.app f q).comp (X.cylinderMk q))) (collar (X.base q)))
    (h₂ : ∀ q, (Y.structMap q).HomotopicRel
      ((Hom.app f (q + 1)).comp ((X.coneEnd (q + 1)).comp ((ContinuousMap.id I).prodMap (b q))))
      (collar (Y.base q))) :
    weakEquivalences f := by
  have hc (q : ℕ) : ∀ p ∈ collar (Y.base q),
      ((X.coneEnd (q + 1)).comp ((ContinuousMap.id I).prodMap (b q))) p =
        X.suspension.base (q + 1) := fun p hp =>
    X.coneEnd_collar (q + 1) _ (hp.imp id (Or.imp id fun h => (congrArg (b q) h).trans (hb q)))
  refine weakEquivalences_of_levelBack_homotopicRel
    (fun q => (X.coneEnd (q + 1)).comp ((ContinuousMap.id I).prodMap (b q))) hc (fun q => ?_) h₂
  have rot : (X.suspension.structMap q).HomotopicRel
      ((X.coneEnd (q + 1)).comp ((ContinuousMap.id I).prodMap (X.suspensionCollapse q)))
      (collar (X.suspension.base q)) := by
    refine ⟨{
      toFun := fun p => X.rotStructMap q ((p.1, p.2.1), p.2.2)
      continuous_toFun := (X.rotStructMap q).continuous.comp
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).prodMk
          (continuous_snd.comp continuous_snd))
      map_zero_left := fun p => X.rotStructMap_zero q p.1 p.2
      map_one_left := fun p => X.rotStructMap_one q p.1 p.2
      prop' := ?_ }⟩
    rintro r ⟨s, z⟩ hp
    refine Eq.trans ?_ (X.suspension.structMap_collar q _ hp).symm
    rcases hp with h | h | h
    · exact X.rotStructMap_of_mem q r (Or.inl h) z
    · exact X.rotStructMap_of_mem q r (Or.inr h) z
    · obtain rfl : z = X.suspension.base q := h
      exact X.rotStructMap_base q _
  obtain ⟨K⟩ := h₁ q
  have hK (r : I) (p p' : X.space q × I) (h : X.IsCollapsed I {0, 1} q p ∧
      X.IsCollapsed I {0, 1} q p') : K (r, p.swap) = K (r, p'.swap) := by
    have key (p : X.space q × I) (hp : X.IsCollapsed I {0, 1} q p) :
        K (r, p.swap) = X.base (q + 1) := by
      have hp' : p.swap ∈ collar (X.base q) := by
        rcases hp with h | h | h
        exacts [Or.inr (Or.inr h), Or.inl h, Or.inr (Or.inl h)]
      exact (K.eq_fst r hp').trans (X.structMap_collar q _ hp')
    exact (key p h.1).trans (key p' h.2).symm
  let L : C(I × X.suspension.space q, X.space (q + 1)) :=
    ⟨fun p => Quot.lift (fun z : X.space q × I => K (p.1, z.swap)) (hK p.1) p.2,
      isQuotientMap_quot_mk.continuous_lift_prod_right
        (K.continuous.comp (continuous_fst.prodMk (continuous_swap.comp continuous_snd)))⟩
  refine rot.trans ⟨{
    toFun := fun p => X.coneEnd (q + 1) (p.2.1, L (p.1, p.2.2))
    continuous_toFun := (X.coneEnd (q + 1)).continuous.comp
      ((continuous_fst.comp continuous_snd).prodMk (L.continuous.comp
        (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · rintro ⟨s, z⟩
    induction z using Quot.ind with
    | _ p => exact congrArg (fun w => X.coneEnd (q + 1) (s, w)) (K.apply_zero p.swap)
  · rintro ⟨s, z⟩
    induction z using Quot.ind with
    | _ p => exact congrArg (fun w => X.coneEnd (q + 1) (s, w)) (K.apply_one p.swap)
  · rintro r ⟨s, z⟩ hp
    have hL : ∀ r, L (r, X.suspension.base q) = X.base (q + 1) := fun r =>
      (K.eq_fst r (Or.inr (Or.inr rfl))).trans (X.structMap_collar q _ (Or.inr (Or.inr rfl)))
    refine (X.coneEnd_collar (q + 1) (s, L (r, z)) ?_).trans
      (X.coneEnd_collar (q + 1) (s, X.suspensionCollapse q z) ?_).symm
    · rcases hp with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr ((congrArg (fun z => L (r, z)) h).trans
        (hL r)))]
    · rcases hp with h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr
        ((congrArg (X.suspensionCollapse q) h).trans (X.suspensionCollapse_base q)))]

/-- A map that on every level has a homotopy inverse relative to the base point is a weak
equivalence. -/
theorem weakEquivalences_of_levelInverse (f : X ⟶ Y)
    (b : ∀ q, C(Y.space q, X.space q)) (hb : ∀ q, b q (Y.base q) = X.base q)
    (h₁ : ∀ q, (ContinuousMap.id _).HomotopicRel ((b q).comp (Hom.app f q)) {X.base q})
    (h₂ : ∀ q, (ContinuousMap.id _).HomotopicRel ((Hom.app f q).comp (b q)) {Y.base q}) :
    weakEquivalences f := by
  refine weakEquivalences_of_bijective f fun k m _ => ⟨fun x y => ?_, fun y => ?_⟩
  · induction x using Quotient.inductionOn with
    | _ γ =>
      induction y using Quotient.inductionOn with
      | _ δ =>
        intro h
        have h' : GenLoop.Homotopic (f.mapLoop k γ) (f.mapLoop k δ) := Quotient.exact h
        have e (γ : GenLoop (Fin m) (X.space k) (X.base k)) :
            GenLoop.Homotopic γ (pushLoop (b k) (hb k) (f.mapLoop k γ)) :=
          pushLoop_homotopicRel (f := ContinuousMap.id _) rfl
            ((congrArg (b k) (f.app_base k)).trans (hb k)) (h₁ k) γ
        exact Quotient.sound ((e γ).trans ((pushLoop_homotopic (b k) (hb k) h').trans (e δ).symm))
  · induction y using Quotient.inductionOn with
    | _ δ =>
      exact ⟨⟦pushLoop (b k) (hb k) δ⟧, Quotient.sound (pushLoop_homotopicRel
        (f := ContinuousMap.id _) rfl ((congrArg (Hom.app f k) (hb k)).trans (f.app_base k))
          (h₂ k) δ).symm⟩

end SequentialSpectrum
