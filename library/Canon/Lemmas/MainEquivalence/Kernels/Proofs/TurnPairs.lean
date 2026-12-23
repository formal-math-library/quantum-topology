import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.ModuleRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.StepPairs

/-!
# Chains by which two colours act in turn, as pairs

Let an operation on the module be one operation after another, where all colours that act in the
second one are kept by the first.  The chains with roots over the composite are the pairs of chains
over the two operations with a common bundle between them.  So two colours act in turn by the pairs
of a chain by which the first one acts and one by which the second one acts, with a common bundle.

## Main results

* `SatakeTheory.MainEquivalence.exists_compositePair`: composites.
* `SatakeTheory.MainEquivalence.exists_pairsOfPair`: two colours that act in turn.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsStatement.HeckeActionOperad LanglandsTheory LanglandsTheory.Hecke SatakeTheory.ModuleFibre
  SatakeTheory.HeckeKernel SatakeTheory.CoarseFunctor
open LanglandsTheory.SegalSquare (cuts_of_keepsActing)

namespace SatakeTheory.MainEquivalence

section Composites

variable {Y T Z : HeckeActionOperad.{u + 1}} {f : Y ⟶ Z} {h : Y ⟶ T} {g : T ⟶ Z} (e : h ≫ g = f)

/-- The first of two operations is a part of their composite. -/
abbrev innerPart : mapOperation f ⟶ mapOperation h :=
  partOfFac (𝟙 _) h g ((Category.id_comp _).trans e)

/-- The second of two operations is a part of their composite. -/
abbrev outerPart : mapOperation f ⟶ mapOperation g :=
  partOfFac h g (𝟙 _) ((congrArg (h ≫ ·) (Category.comp_id g)).trans e)

/-- The end of the first operation is the start of the second one. -/
theorem finish_lift_innerPart :
    (finish (mapOperation h)).lift (innerPart e) = (GlobalCut.start _).lift (outerPart e) := by
  subst e
  rw [← Tori.start_lift_toEnd, ← Tori.start_lift_toStart g]
  exact (lift_lift (toInner h g) (innerToMiddle h) _).trans
    ((congrArg (fun o => GlobalCut.lift o _) (toOuter_outerToMiddle h g).symm).trans
      (lift_lift (toOuter h g) (outerToMiddle g) _).symm)

variable (hk : LanglandsTheory.Segal.KeepsActing h g)

include hk in
/-- Every step of the composite is one of the two operations. -/
theorem coversSteps_composite : CoversSteps (innerPart e) (outerPart e) := by
  subst e
  exact fun c n a hc ha hn hj => Or.inr (LanglandsTheory.Segal.exists_inner_or_outer_step hk c n a hc
    ha hn hj)

include hk in
/-- Every cut of the composite is one of the two operations. -/
theorem exists_lift_composite (c : GlobalCut (mapOperation f)) :
    (∃ d, c = GlobalCut.lift (innerPart e) d) ∨ ∃ d, c = GlobalCut.lift (outerPart e) d := by
  subst e
  exact ((cuts_of_keepsActing hk rfl rfl rfl rfl (oP := toOuter h g) (oQ := toInner h g)
    (pE := outerToMiddle g) (qE := innerToMiddle h) (by simp) (by simp) (by simp) (by simp)).1
      c).symm

/-- Cuts of the first operation are determined by those of the composite. -/
theorem lift_innerPart_injective : Function.Injective (GlobalCut.lift (innerPart e)) := by
  subst e
  exact toInner_lift_injective h g

/-- Cuts of the second operation are determined by those of the composite. -/
theorem lift_outerPart_injective : Function.Injective (GlobalCut.lift (outerPart e)) := by
  subst e
  exact fun p p' e => Subtype.ext
    (LanglandsTheory.Segal.toOuter_lift_injective h g p.2 p'.2 (congrArg Subtype.val e))

/-- The two operations have one cut in common. -/
theorem eq_finish_of_lift_composite {d : GlobalCut (mapOperation h)}
    {p : GlobalCut (mapOperation g)} (w : d.lift (innerPart e) = p.lift (outerPart e)) :
    d = finish (mapOperation h) := by
  subst e
  obtain ⟨m, hm, hd, -⟩ :=
    LanglandsTheory.Segal.exists_eq_lift_of_toInner h g p.2 d.2 (congrArg Subtype.val w)
  have := (isIdle_identityOperation T).subsingleton_globalCut
  rw [← Tori.start_lift_toEnd, Subsingleton.elim (GlobalCut.start (identityOperation T)) ⟨m, hm⟩]
  exact Subtype.ext hd.symm

end Composites

section Fibres

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (L : StackLine (bunStack X (hopfGroup k H))) {s : ℕ}

/-- **Chains over a composite are pairs of chains** over its two operations with a common bundle. -/
theorem exists_compositePair {Y : HeckeActionOperad.{u + 1}} {P P' : FactorisationOperad.{u + 1}}
    {f : Y ⟶ ModuleFibre.withModule P' s} {h : Y ⟶ ModuleFibre.withModule P s}
    {g : ModuleFibre.withModule P s ⟶ ModuleFibre.withModule P' s} (e : h ≫ g = f)
    (hk : LanglandsTheory.Segal.KeepsActing h g) (hl : ∀ i : Fin s, g.label i = i) :
    ∃ θ : (rootedCurveTransport L (innerPart e)).comp (cutTupleAt L (finish (mapOperation h))) ⟶
        (rootedCurveTransport L (outerPart e)).comp
          (cutTupleAt L (GlobalCut.start (mapOperation g))),
      IsPointEquivalence (pairLift _ _ θ) := by
  obtain ⟨θ, hθ⟩ := exists_pairTransformation L (o := innerPart e) (o' := outerPart e) rfl
    (finish_lift_innerPart e) hl fun _ => rfl
  exact ⟨θ, isPointEquivalence_pairLift_parts L rfl (finish_lift_innerPart e) hl (fun _ => rfl)
    (lift_innerPart_injective e) (lift_outerPart_injective e) (exists_lift_composite e hk)
    (fun d p w => eq_finish_of_lift_composite e w) (coversSteps_composite e hk) θ hθ⟩

variable {n r t : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1)) (hq : Function.Surjective q)
  (e : Fin (t + 1) → Fin s)

/-- The second colour is kept when the first one acts. -/
theorem keepsActing_actBeside (l : Fin (n + 1) → Fin s) (l' : Fin (r + 1) → Fin s) :
    LanglandsTheory.Segal.KeepsActing (actBeside.{u} r l) (colourAction r l') := by
  intro b _ _
  obtain rfl : (0 : Fin 1) = b := Subsingleton.elim _ _
  exact ⟨(1 : Fin 2), fun (a : Fin 2) => match a with
    | 0 => iff_of_false nofun (Fin.zero_ne_one (n := 0))
    | 1 => iff_of_true rfl rfl, rfl, rfl, Function.bijective_id, fun _ _ h => h⟩

omit [IsAlgClosed k] in
/-- The last bundle when the first colour acts, without the second one or beside it. -/
theorem nonempty_alone_last (l : Fin (n + 1) → Fin s) :
    Nonempty ((rootedCurveTransport L (toJoinAction (keepFirst.{u + 1} n r) l)).comp
        (labelsLast L l) ⟶ (rootedCurveTransport L (forgetKept r l)).comp
          (cutTupleAt L (finish (mapOperation (actBeside r l))))) :=
  ⟨(exists_pairTransformation L (finish_eq_lift (toJoinAction (keepFirst n r) l) fun _ => rfl)
    (finish_eq_lift (forgetKept r l) fun _ => rfl) (fun _ => rfl) (fun _ => rfl)).choose⟩

/-- **Two colours act in turn by pairs of chains with a common bundle.** -/
theorem exists_pairsOfPair : ∃ θ : (firstOfPair L q hq e).comp (labelsLast L _) ⟶
      (laterOfPair L q hq e).comp (labelsFirst L _),
    IsPointEquivalence (pairLift (firstOfPair L q hq e) (laterOfPair L q hq e) θ) := by
  obtain ⟨θ, h⟩ := exists_compositePair L (actBeside_comp q hq e) (keepsActing_actBeside _ _)
    fun _ => rfl
  obtain ⟨ε⟩ := nonempty_alone_last (r := r) L (e ∘ q ∘ leftLabel n r)
  exact ⟨_, isPointEquivalence_pairLift_along (isPointEquivalence_forgetKept L _)
    (isPointEquivalence_keepFirst L _) h (invTransformation (firstAloneHom L q hq e)) ε⟩

end Fibres

end SatakeTheory.MainEquivalence

end
