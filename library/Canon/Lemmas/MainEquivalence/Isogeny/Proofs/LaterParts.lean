import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.MiddleBundles
import Canon.Lemmas.MainEquivalence.Parabolic.ReducedSources
import Canon.Lemmas.MainEquivalence.Reducible.BorelDegree

/-!
# The later part of a chain with a lift of its last bundle

Let `A` be a chain of bundles for a group `H₂` on a curve, and let its last bundle come from a chain
for a group `H₁` with a map to `H₂`. If at most one colour acts in `A`, then the whole of `A` comes
from a chain for `H₁` as soon as its first bundle, a modification of the last one, does so with the
lift of the last bundle. This first bundle may be read in any chain of which `A` is the later part.

## Main definitions

* `MainEquivalence.outerHom`: the map from a chain to the image of the lift of its last bundle.
* `MainEquivalence.liftNode`: the node over the start of the chain in this lift.

## Main results

* `MainEquivalence.ReducesAlong.of_isPush`: inverse images of modifications whose source reduces.
* `MainEquivalence.isPush_overLift_comp`: the first bundle, read in a longer chain.
* `MainEquivalence.isPush_liftedModification`: the first bundle of the chain and the lift.
* `MainEquivalence.exists_curveChain_of_reducesAlong`: the lift of the chain.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry Opposite ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor

namespace MainEquivalence

section Along

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {Y Y₁ Y₂ : Over (Spec (CommRingCat.of k))} {c : Y₁ ⟶ Y₂}
  {j₁ : Y₁ ⟶ Y} {j₂ : Y₂ ⟶ Y} {Q : SchemeTorsor (hopfGroup k H₁) Y}
  {P : SchemeTorsor (hopfGroup k H₂) Y} {Q₁ : SchemeTorsor (hopfGroup k H₁) Y₁}
  {P₁ : SchemeTorsor (hopfGroup k H₂) Y₁} {Q₂ : SchemeTorsor (hopfGroup k H₁) Y₂}
  {P₂ : SchemeTorsor (hopfGroup k H₂) Y₂}

/-- Maps of torsors along a map of groups that commute with the maps to torsors commute. -/
theorem comp_along_eq (a : MapOver c Q₁ Q₂) (a' : MapOver c P₁ P₂) (v₁ : TorsorMapAlong φ Q₁ P₁)
    (v₂ : TorsorMapAlong φ Q₂ P₂) (q₁ : MapOver j₁ Q₁ Q) (p₁ : MapOver j₁ P₁ P)
    (q₂ : MapOver j₂ Q₂ Q) (p₂ : MapOver j₂ P₂ P) (u : TorsorMapAlong φ Q P)
    (h₁ : q₁.hom ≫ u.hom = v₁.hom ≫ p₁.hom) (h₂ : q₂.hom ≫ u.hom = v₂.hom ≫ p₂.hom)
    (ha : a.hom ≫ q₂.hom = q₁.hom) (ha' : a'.hom ≫ p₂.hom = p₁.hom) :
    a.hom ≫ v₂.hom = v₁.hom ≫ a'.hom := by
  refine p₂.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, ← h₂, ← Category.assoc, ha, h₁, Category.assoc, ha']
  · rw [Category.assoc, v₂.hom_proj, a.isPullback.w, Category.assoc, a'.isPullback.w,
      ← Category.assoc, v₁.hom_proj]

/-- The inverse image of a lift of a torsor that agrees with another one on a part of the base. -/
theorem exists_lift_of_agreement {U U' : Over (Spec (CommRingCat.of k))} {i₁ : Y₁ ⟶ U'}
    {i₂ : Y₂ ⟶ U} {g : U' ⟶ U} (hc : c ≫ i₂ = i₁ ≫ g) {S : SchemeTorsor (hopfGroup k H₁) U}
    {R : SchemeTorsor (hopfGroup k H₂) U} {R' : SchemeTorsor (hopfGroup k H₂) U'}
    {o : MapOver i₂ Q₂ S} {w : TorsorMapAlong φ S R} {v₁ : TorsorMapAlong φ Q₁ P₁}
    {v₂ : TorsorMapAlong φ Q₂ P₂} {off : MapOver i₂ P₂ R} (how : o.hom ≫ w.hom = v₂.hom ≫ off.hom)
    {m : MapOver g R' R} {off' : MapOver i₁ P₁ R'} {a : MapOver c Q₁ Q₂} {a' : MapOver c P₁ P₂}
    {q₁ : MapOver j₁ Q₁ Q} {p₁ : MapOver j₁ P₁ P} {q₂ : MapOver j₂ Q₂ Q} {p₂ : MapOver j₂ P₂ P}
    {u : TorsorMapAlong φ Q P} (h₁ : q₁.hom ≫ u.hom = v₁.hom ≫ p₁.hom)
    (h₂ : q₂.hom ≫ u.hom = v₂.hom ≫ p₂.hom) (hq : a.hom ≫ q₂.hom = q₁.hom)
    (hp : a'.hom ≫ p₂.hom = p₁.hom) (hm : off'.hom ≫ m.hom = a'.hom ≫ off.hom) :
    ∃ (S' : SchemeTorsor (hopfGroup k H₁) U') (o' : MapOver i₁ Q₁ S') (w' : TorsorMapAlong φ S' R'),
      o'.hom ≫ w'.hom = v₁.hom ≫ off'.hom := by
  have ha := comp_along_eq a a' v₁ v₂ q₁ p₁ q₂ p₂ u h₁ h₂ hq hp
  let e := MapOver.ofPullback S g
  obtain ⟨j, hj, hj', hj''⟩ := exists_lift_of_mapOver m e w.hom_proj w.act_hom
  let o' := e.lift (a.compOver o hc) i₁ rfl
  have ho' : o'.hom ≫ e.hom = a.hom ≫ o.hom := MapOver.lift_hom_fst _ _ _ _
  refine ⟨S.pullback g, o', ⟨j, hj', hj''⟩, m.isPullback.hom_ext ?_ ?_⟩
  · refine (Category.assoc _ _ _).trans ((congrArg (o'.hom ≫ ·) hj).trans ?_)
    rw [← Category.assoc, ho', Category.assoc, how, ← Category.assoc, ha, Category.assoc,
      Category.assoc, hm]
  · rw [Category.assoc, hj', o'.isPullback.w, Category.assoc, off'.isPullback.w, ← Category.assoc,
      v₁.hom_proj]

end Along

section Push

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {I : Type u} [Fintype I] {R A B : Type u} [CommRing R] [Algebra k R] [CommRing A]
  [Algebra k A] [CommRing B] [Algebra k B] {x : I → ((Spec (.of R)).asOver (Spec (.of k)) ⟶ X)}
  {Q : SchemeTorsor (hopfGroup k H₁) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {P : SchemeTorsor (hopfGroup k H₂) (X ⊗ (Spec (.of R)).asOver (Spec (.of k)))}
  {u : TorsorMapAlong φ Q P} {M : Modification A x P} {M' : Modification B x P} {g : A →ₐ[k] B}

/-- **Inverse images of modifications whose source reduces** to a group have such a source. -/
theorem ReducesAlong.of_isPush (h : Modification.IsPush g M M') (hM : ReducesAlong u M) :
    ReducesAlong u M' := by
  obtain ⟨S, o, w, how⟩ := hM
  obtain ⟨g', R', off'⟩ := M'
  obtain ⟨hg, m, hm⟩ := h
  obtain rfl : g.comp M.map = g' := hg
  exact exists_lift_of_agreement (complementMap_ι x (f := M.map) (g := g) rfl) how
    (u.pullback_hom_pullbackFst _) (u.pullback_hom_pullbackFst _) (offMap_hom_fst rfl)
    (offMap_hom_fst rfl) hm

end Push

section Lifts

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] {φ : H₂ →ₐc[k] H₁} {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {A A' : GlobalChain.{u, u + 1} X (hopfGroup k H₂)} {C : GlobalChain.{u, u + 1} X (hopfGroup k H₁)}
  (S : InducedGlobalBundles φ C) (e : GlobalChain.Hom A' A) (r : GlobalChain.Hom A S.chain)
  [IsIso r.map] [IsIso (e.comp r).map] {c₀ : GlobalCut A'.operation} {c₁ : GlobalCut A.operation}
  {d : GlobalCut C.operation} {N : GlobalNode C.operation} (h₁ : d.1 ≤ N)
  (h₀ : c₀.1 ≤ c₁.1.lift e.operation) (h₂ : c₁.1 ≤ N.lift r.operation)
  (h₃ : c₀.1 ≤ N.lift (e.comp r).operation) {I : Type u} [Fintype I]
  {l : I → Fin C.operation.tgt.size} (hl : N.punctured ⊆ Set.range l)

include h₀ in
/-- The bundle of a later part of a chain, over the image of a lift. -/
theorem isPush_overLift_comp : Modification.IsPush e.map.hom (overLift S (r := e.comp r) h₁ h₃ hl)
    (overLift S (r := r) h₁ h₂ hl) :=
  have hm : inv (e.comp r).map ≫ e.map = inv r.map :=
    (cancel_mono r.map).1 ((Category.assoc _ _ _).trans
      ((IsIso.inv_hom_id (e.comp r).map).trans (IsIso.inv_hom_id r.map).symm))
  have hsq : e.comp r = (e.comp r).comp (GlobalChain.Hom.id S.chain) :=
    (Category.comp_id (X := A') (Y := S.chain) (e.comp r)).symm
  have hg : (S.map S (GlobalChain.Hom.id C)).comp (GlobalChain.Hom.id S.chain) =
    S.map S (GlobalChain.Hom.id C) := Category.comp_id (X := S.chain) (Y := S.chain) _
  isPush_bottomModification (U := S.chain) (V := S.chain) (N := N) (N' := N)
    e (GlobalChain.Hom.id S.chain) r h₀ (GlobalNode.lift_id N).ge
    hsq hg (congrArg CommAlgCat.Hom.hom hm)

end Lifts

section Labels

open ModuleOperation

/-- Maps of operations with other names of the operations are onto on labels, too. -/
theorem surjective_labelMap_comp_eqToHom {ρ ρ' σ σ' : ModuleOperation.{u}} (h : ρ = ρ')
    (h' : σ' = σ) {o : ρ' ⟶ σ'} (ho : Function.Surjective (labelMap o)) :
    Function.Surjective (labelMap (eqToHom h ≫ o ≫ eqToHom h')) := by
  subst h h'
  rwa [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

end Labels

section Chains

open ModuleOperation SatakeTheory.Tori

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] {φ : H₂ →ₐc[k] H₁}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L₁ : StackLine (bunStack X (hopfGroup k H₁))} {L₂ : StackLine (bunStack X (hopfGroup k H₂))}
  {i : StackLine.Iso L₁ (L₂.pullback (bunHopfMap X φ))} {ρ σ σ' : ModuleOperation.{u + 1}}
  {o : ρ ⟶ σ'}

/-- The map from a chain to the image of the lift of its part, without roots. -/
abbrev outerHom (b : (curveLifts i o).obj) :
    GlobalChain.Hom b.fst.1.chain (inducedGlobal φ b.snd.1.chain).chain :=
  RootedGlobalChain.Hom.chain (curveOuterMap b)

instance isIso_outerHom_map (b : (curveLifts i o).obj) : IsIso (outerHom b).map :=
  isIso_map_curveOuterMap i b

variable (b : (curveLifts i (toLastPart σ)).obj)

/-- The node over the start of a chain, in the lift of its last part. -/
abbrev liftNode : GlobalNode b.snd.1.chain.operation :=
  nodeAt ((forgetCurveRoots L₁ _).obj b.snd) (reachedNode σ)

/-- The labels of the chain are those of the image of the lift. -/
theorem surjective_labelMap_outerHom : Function.Surjective (labelMap (outerHom b).operation) := by
  have h := surjective_labelMap_comp_eqToHom b.fst.2 b.snd.2.symm (o := toLastPart σ)
    Function.surjective_id
  exact (congrArg labelMap (operation_curveOuterMap i b)) ▸ h

/-- The start of the lift lies under this node. -/
theorem lastStart_le : (cutAt ((forgetCurveRoots L₁ _).obj b.snd) (GlobalCut.start _)).1 ≤
    liftNode b :=
  GlobalNode.lift_monotone _ (start_le_of_inputs_eq_empty rfl)

/-- The start of the chain lies under this node. -/
theorem firstStart_le : (cutAt ((forgetCurveRoots L₂ _).obj b.fst) (GlobalCut.start σ)).1 ≤
    (liftNode b).lift (outerHom b).operation :=
  wholeStart_le_lift (a := (forgetCurveRoots L₂ _).obj b.fst)
    (b := (forgetCurveRoots L₂ _).obj ((curveFibreMap i _).obj b.snd)) (outerHom b)
      (operation_curveOuterMap i b) (isLeastOverStart_reachedNode σ).start_le

/-- The labels of the punctured points of this node. -/
def liftLabel (s : StepLabel (reachedNode σ) ((forgetCurveRoots L₂ _).obj
    ((curveFibreMap i _).obj b.snd))) : Fin b.snd.1.chain.operation.tgt.size :=
  s.down.1

/-- These are all of them. -/
theorem punctured_subset_range_liftLabel : (liftNode b).punctured ⊆ Set.range (liftLabel b) :=
  fun s hs => ⟨⟨⟨s, hs⟩⟩, rfl⟩

/-- The first bundle of a chain and the lift of its last bundle. -/
theorem isPush_liftedModification : Modification.IsPush (AlgHom.id k _) (liftedModification b)
    (overLift (inducedGlobal φ b.snd.1.chain) (r := outerHom b) (lastStart_le b) (firstStart_le b)
      (punctured_subset_range_liftLabel b)) := by
  obtain ⟨κ, hκ, hκ'⟩ := exists_comp_stepSource_eq b
  let S := inducedGlobal φ b.snd.1.chain
  have h₁ : (GlobalChain.Hom.id b.fst.1.chain).comp (outerHom b) =
      (stepSource (outerSlice b)).comp κ.1 :=
    (Category.id_comp (X := b.fst.1.chain) (Y := S.chain) (outerHom b)).trans hκ'.symm
  have h₂ : (stepTarget (outerSlice b)).1.comp κ.1 = S.map S (GlobalChain.Hom.id b.snd.1.chain) :=
    (congrArg Subtype.val hκ).trans ((globalChainFunctor φ X).map_id b.snd.1.chain).symm
  let t : GlobalChain.Hom b.fst.1.chain S.chain := outerHom b
  have ht : IsIso t.map := isIso_outerHom_map b
  let ψ : S.chain.algebra ⟶ b.fst.1.chain.algebra := inv t.map
  have key := @isPush_stepModification_of_hom k _ X _ (hopfGroup k H₂) _ σ (lastPart σ)
    (toLastPart σ) (reachedNode σ) _ rfl (isLeastOverStart_reachedNode σ).start_le (outerSlice b)
    b.fst.1.chain S.chain (GlobalChain.Hom.id b.fst.1.chain) κ.1 t ht
    (cutAt ((forgetCurveRoots L₂ _).obj b.fst) (GlobalCut.start σ)) (liftNode b)
    (S.map S (GlobalChain.Hom.id b.snd.1.chain))
    ((lastStart_le b).trans (GlobalNode.lift_id (liftNode b)).ge) (firstStart_le b)
    ψ (IsIso.inv_hom_id t.map)
    (exists_paramTuple_eq_of_lift S (punctured_subset_range_liftLabel b))
    (GlobalNode.lift_id _).ge (nodeAt_lift κ (reachedNode σ)).le h₁ h₂
  exact key

/-- **A chain whose modification reduces** to the group of the lift of its last bundle lifts. -/
theorem exists_curveChain_of_reducesAlong [IsAlgClosed k] (hσ : (actingInputs σ).Subsingleton)
    (b : (curveLifts i (toLastPart σ)).obj)
    (h : ReducesAlong (lastAlong b) (liftedModification b)) :
    ∃ (R : (curveFibre X (hopfGroup k H₁) σ).obj) (f : R.1 ⟶ b.snd.1.chain)
      (χ : b.fst.1.chain ⟶ (globalChainFunctor φ X).obj R.1),
      GlobalChain.Hom.operation χ = eqToHom (b.fst.2.trans (operation_eq R).symm) ∧
        IsIso (GlobalChain.Hom.map χ) ∧
          χ ≫ (globalChainFunctor φ X).map f = RootedGlobalChain.Hom.chain (curveOuterMap b) := by
  obtain ⟨S₀, h⟩ := h
  let S := inducedGlobal φ b.snd.1.chain
  let t : GlobalChain.Hom b.fst.1.chain S.chain := outerHom b
  have ht : IsIso t.map := isIso_outerHom_map b
  let ψ : S.chain.algebra ⟶ b.fst.1.chain.algebra := inv t.map
  let d := cutAt ((forgetCurveRoots L₂ _).obj b.fst) (GlobalCut.start σ)
  obtain ⟨S', g, s, w, -, hs⟩ := exists_startLift_of_reducesTo S S (GlobalChain.Hom.id _) t
    ((lastStart_le b).trans (GlobalNode.lift_id (liftNode b)).ge) (firstStart_le b) ψ
    (IsIso.inv_hom_id t.map) (exists_paramTuple_eq_of_lift S (punctured_subset_range_liftLabel b))
    (fun s => ⟨s.down.1, s.down.2, congrArg (· ≫ S.chain.points s.down.1)
      (algHomEquivSpec_eq_testHom ψ).symm⟩) h (isPush_liftedModification b).symm
  obtain ⟨R, f, χ, -, -, h₁, h₂, h₃, -⟩ := exists_curveChain_of_startLift
    (isNodeExtension_toLastPart σ hσ) (isLeastOverStart_reachedNode σ) b.fst.2
    ((forgetCurveRoots L₁ _).obj b.snd) t ht (operation_curveOuterMap i b) (m := d.1)
    (inputs_lift_eqToHom (operation_eq ((forgetCurveRoots L₂ _).obj b.fst)) rfl) d.2
    (firstStart_le b) s w hs
  exact ⟨R, f, χ, h₁, h₂, h₃⟩

end Chains

end MainEquivalence
