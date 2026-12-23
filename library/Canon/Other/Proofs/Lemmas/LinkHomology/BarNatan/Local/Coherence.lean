import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Natural
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SignRigidity

/-!
# The maps of refined cuts

The isomorphism of a cut along a composite diagram that refines two levels of cuts is, up to one
sign, theirs composed with the substitution of tensor products. So the map of the refined cut is
the map of the coarse one applied to the maps of the inner ones.

## Main results

* `Canon.BarNatan.Cut.IsRefinement.iso_eq_or_eq_neg`;
* `Canon.BarNatan.Cut.IsRefinement.map_eq_or_eq_neg`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram

variable {d : ℕ} {k : Fin d → ℕ} {d' : Fin d → ℕ} {k' : ∀ i, Fin (d' i) → ℕ} {A : ArcCode k 0}
  {E : ∀ i, ArcCode (k' i) (k i)} {S S' : ∀ i j, VirtualTangleDiagram (k' i j)}
  {T T' : ∀ i, VirtualTangleDiagram (k i)} {D D' : VirtualTangleDiagram 0}

variable (A E) in
/-- The substitution of the brackets of two levels of pieces. -/
abbrev bracketSubstitution (hS : ∀ i j, (S i j).IsPlanar) :
    ((A.comp E).cobFunctor ℤ).tensorComplex
        (fun p => (flatPieces S p).bracket ℤ (hS _ _)) ≅
      (A.cobFunctor ℤ).tensorComplex fun i =>
        ((E i).cobFunctor ℤ).tensorComplex fun j => (S i j).bracket ℤ (hS i j) :=
  Functor.tensorComplexSubstitution (F := A.cobFunctor ℤ) (G := fun i => (E i).cobFunctor ℤ)
    (fun i j => (S i j).bracket ℤ (hS i j)) (A.compFunctorIso E ℤ)

namespace Cut

variable {cA : Cut A T D} {cE : ∀ i, Cut (E i) (S i) (T i)}
  {cC : Cut (A.comp E) (flatPieces S) D}

/-- Refined cuts have the same isomorphism, up to one sign. -/
theorem IsRefinement.iso_eq_or_eq_neg (h : IsRefinement cA cE cC) (hS : ∀ i j, (S i j).IsPlanar)
    (hT : ∀ i, (T i).IsPlanar) (hD : D.IsPlanar) :
    (A.cobFunctor ℤ).tensorMap (fun i => ((cE i).iso (hS i) (hT i) ℤ).hom) ≫
        (cA.iso hT hD ℤ).hom =
      (bracketSubstitution A E hS).inv ≫ (cC.iso (fun p => hS _ _) hD ℤ).hom ∨
    (A.cobFunctor ℤ).tensorMap (fun i => ((cE i).iso (hS i) (hT i) ℤ).hom) ≫
        (cA.iso hT hD ℤ).hom =
      -((bracketSubstitution A E hS).inv ≫ (cC.iso (fun p => hS _ _) hD ℤ).hom) := by
  let K := (A.cobFunctor ℤ).tensorComplex fun i =>
    ((E i).cobFunctor ℤ).tensorComplex fun j => (S i j).bracket ℤ (hS i j)
  let G : ∀ i, (∀ j, UndottedCob ℤ (k' i j)) ⥤ UndottedCob ℤ (k i) := fun i => (E i).cobFunctor ℤ
  let flat := fun r => Functor.flattenEquiv ((A.comp E).cobFunctor ℤ) (A.cobFunctor ℤ) G
    (fun i j => (S i j).bracket ℤ (hS i j)) r
  let σ : ∀ r, (K.X r).ι ≃ D.Layer r := fun r =>
    (flat r).trans (cC.layerEquiv (fun p => hS _ _) r)
  let B : ∀ r, (K.X r).ι → ∀ i j, Finset (Fin (S i j).numCrossings) := fun r z i j =>
    summandState ((z.1 i).2.1 j)
  choose m hm using fun r z => cC.iso_entry (R := ℤ) (fun p => hS _ _) hD r (flat r z)
  let Φ : ∀ r (z : (K.X r).ι), (K.X r).X z ≅ ((D.bracket ℤ hD).X r).X (σ r z) := fun r z =>
    UndottedCob.signedIso (R := ℤ) (m r z) (UndottedCob.relabelIso
      ((A.nestEquiv E fun i j => stateSmoothing (hS i j) (B r z i j)).symm.trans
        (cC.circleEquiv (fun p => hS _ _) hD (flatStates (B r z))))
      ((cC.matching_eq (fun p => hS _ _) hD (flatStates (B r z))).trans
        (A.nest_matching E fun i j => stateSmoothing (hS i j) (B r z i j)).symm))
  refine eq_or_eq_neg_of_entries hD _ _ σ Φ (fun r z => ?_) (fun r z L hL => ?_) (fun r z => ?_)
    fun r z L hL => ?_
  · -- the refined cut
    refine (Mat_.reindex_comp_apply _ _ _ z _).trans ((congrArg (_ ≫ ·) (hm r z)).trans ?_)
    refine (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (((-1) ^ m r z : ℤ) • ·) ?_)
    refine (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
      (UndottedCob.isUndotted_relabel _ _)).trans ?_
    exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_relabel _ _ _ _))
  · refine (Mat_.reindex_comp_apply _ _ _ z _).trans ?_
    exact (congrArg (_ ≫ ·) (cC.iso_entry_eq_zero _ hD hL)).trans Limits.comp_zero
  all_goals
    let x : TensorLayer ℤ T hT r :=
        ⟨fun i => ⟨(z.1 i).1, (cE i).layerEquiv (hS i) _ (z.1 i).2⟩, z.2⟩
    have hrow : ∀ x' : TensorLayer ℤ T hT r, x' ≠ x →
        ((A.cobFunctor ℤ).tensorMap fun i => ((cE i).iso (hS i) (hT i) ℤ).hom).f r z x' = 0 := by
      intro x' hx'
      obtain ⟨i, hi⟩ : ∃ i, x'.1 i ≠ x.1 i := by
        by_contra hcon
        exact hx' (Subtype.ext (funext fun i => not_not.1 fun e => hcon ⟨i, e⟩))
      have hoff : ∀ b : Σ s, (((T i).bracket ℤ (hT i)).X s).ι,
          b ≠ ⟨(z.1 i).1, (cE i).layerEquiv (hS i) _ (z.1 i).2⟩ →
          HomologicalComplex.homEntry ((cE i).iso (hS i) (hT i) ℤ).hom (z.1 i) b = 0 := by
        rintro ⟨s, a⟩ hb
        by_cases hdeg : (z.1 i).1 = s
        · subst hdeg
          rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
          exact (cE i).iso_entry_eq_zero (hS i) (hT i) fun e => hb (e ▸ rfl)
        · exact HomologicalComplex.homEntry_of_ne _ hdeg
      exact (Functor.tensorMap_f_apply _ _ r z x').trans
        (Functor.map_eq_zero_of_coord _ i (hoff _ hi))
    have hstate : (σ r z).1 = (cA.layerEquiv hT r x).1 := h.state_eq (B r z)
  · -- the two levels
    choose q hq using fun i =>
      (cE i).iso_entry (R := ℤ) (hS i) (hT i) (z.1 i).1 (z.1 i).2
    obtain ⟨n, hn⟩ := cA.iso_entry (R := ℤ) hT hD r x
    have hlevels : (((A.cobFunctor ℤ).tensorMap fun i => ((cE i).iso (hS i) (hT i) ℤ).hom) ≫
        (cA.iso hT hD ℤ).hom).f r z (cA.layerEquiv hT r x) = ((-1) ^ ((∑ i, q i) + n) : ℤ) •
          (UndottedCob.relabelIso (levelsCircleEquiv cA cE hS hT hD (B r z))
            (levels_matching_eq cA cE hS hT hD (B r z))).hom := by
      refine (entry_comp (((A.cobFunctor ℤ).tensorMap fun i =>
        ((cE i).iso (hS i) (hT i) ℤ).hom).f r) ((cA.iso hT hD ℤ).hom.f r) z x _ hrow).trans ?_
      have hA : ((A.cobFunctor ℤ).tensorMap fun i => ((cE i).iso (hS i) (hT i) ℤ).hom).f r z x =
          ((-1) ^ (∑ i, q i) : ℤ) • (UndottedCob.relabelIso
            (A.circleEquiv (fun i => (cE i).circleEquiv (hS i) (hT i) (B r z i))
              fun i => (cE i).matching_eq (hS i) (hT i) (B r z i))
            (A.fillSmoothing_matching_eq fun i =>
              (cE i).matching_eq (hS i) (hT i) (B r z i))).hom := by
        refine (Functor.tensorMap_f_apply _ _ r z x).trans ?_
        refine Eq.trans (congrArg (A.cobFunctor ℤ).map (funext fun i => ?_))
          ((A.cobFunctor_map_smul (fun i => ((-1) ^ q i : ℤ)) _).trans
            (congrArg₂ (· • ·) (Finset.prod_pow_eq_pow_sum _ _ _) (A.cobFunctor_map_relabel _ _ ℤ)))
        rw [HomologicalComplex.homEntry, HomologicalComplex.degreeMatrix_self]
        exact hq i
      refine (congrArg₂ (· ≫ ·) hA hn).trans ?_
      refine (UndottedCob.neg_one_pow_smul_comp _ _ _ _).trans (congrArg _ ?_)
      refine (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
        (UndottedCob.isUndotted_relabel _ _)).trans ?_
      exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_relabel _ _ _ _))
    have htrans : ∀ (L : D.Layer r) (hL : L = cA.layerEquiv hT r x)
        (θ : (A.fillSmoothing (ArcCode.innerFill E fun i j =>
          stateSmoothing (hS i j) (B r z i j))).Circle ≃ (stateSmoothing hD L.1).Circle)
        (hθm : (stateSmoothing hD L.1).matching = (A.fillSmoothing (ArcCode.innerFill E fun i j =>
          stateSmoothing (hS i j) (B r z i j))).matching),
        (∀ y, Smoothing.Component.map θ hθm
          (A.innerComponent E (fun i j => stateSmoothing (hS i j) (B r z i j))
            (fun i j => stateComponent (hS i j) (B r z i j)) (refinedSpot cA cE y)) =
          stateComponent hD L.1 y) →
        ∃ n' : ℕ, (((A.cobFunctor ℤ).tensorMap fun i => ((cE i).iso (hS i) (hT i) ℤ).hom) ≫
            (cA.iso hT hD ℤ).hom).f r z L =
          ((-1) ^ n' : ℤ) • (UndottedCob.relabelIso θ hθm).hom := by
      rintro L rfl θ hθm hθ
      obtain rfl : θ = levelsCircleEquiv cA cE hS hT hD (B r z) :=
        Smoothing.eq_of_component_map hθm hθ
          (fun y => stateComponent_levelsCircleEquiv cA cE hS hT hD (B r z) y)
          (exists_stateComponent_eq hD _)
      exact ⟨_, hlevels⟩
    obtain ⟨n', hn'⟩ := htrans (σ r z) (Subtype.ext hstate) _ _
      (h.stateComponent_circleEquiv hS hD (B r z))
    rw [hn']
    rcases neg_one_pow_eq_or ℤ n' with e | e <;>
      rcases neg_one_pow_eq_or ℤ (m r z) with e' | e' <;>
      simp only [Φ, UndottedCob.signedIso, e, e']
    · exact .inl rfl
    · exact .inr ((one_smul ℤ _).trans ((neg_neg _).symm.trans
        (congrArg Neg.neg (neg_one_smul ℤ _).symm)))
    · exact .inr ((neg_one_smul ℤ _).trans (congrArg Neg.neg (one_smul ℤ _).symm))
    · exact .inl rfl
  · refine (entry_comp (((A.cobFunctor ℤ).tensorMap fun i =>
      ((cE i).iso (hS i) (hT i) ℤ).hom).f r) ((cA.iso hT hD ℤ).hom.f r) z x L hrow).trans ?_
    refine (congrArg (_ ≫ ·) (cA.iso_entry_eq_zero hT hD fun e => hL ?_)).trans Limits.comp_zero
    exact e.trans (Subtype.ext hstate.symm)

/-- The map of a refined cut is the map of the coarse one applied to the inner maps. -/
theorem IsRefinement.map_eq_or_eq_neg {cA' : Cut A T' D'}
    {cE' : ∀ i, Cut (E i) (S' i) (T' i)} {cC' : Cut (A.comp E) (flatPieces S') D'}
    (h : IsRefinement cA cE cC) (h' : IsRefinement cA' cE' cC')
    {hS : ∀ i j, (S i j).IsPlanar} {hS' : ∀ i j, (S' i j).IsPlanar}
    (hT : ∀ i, (T i).IsPlanar) (hT' : ∀ i, (T' i).IsPlanar) (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (f : ∀ i j, (S i j).bracket ℤ (hS i j) ⟶ (S' i j).bracket ℤ (hS' i j)) :
    cC.map cC' hD hD' (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
        cA.map cA' hD hD' (fun i => (cE i).map (cE' i) (hT i) (hT' i) (f i)) ∨
      cC.map cC' hD hD' (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
        -cA.map cA' hD hD' (fun i => (cE i).map (cE' i) (hT i) (hT' i) (f i)) := by
  have hflat : ((A.comp E).cobFunctor ℤ).tensorMap
      (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
      (bracketSubstitution A E hS).hom ≫ (A.cobFunctor ℤ).tensorMap
        (fun i => ((E i).cobFunctor ℤ).tensorMap (f i)) ≫ (bracketSubstitution A E hS').inv := by
    rw [← Category.assoc, Iso.eq_comp_inv]
    exact Functor.tensorMap_comp_substitution (G := fun i => (E i).cobFunctor ℤ)
      (A.compFunctorIso E ℤ) f
  let u := (cC.iso (fun p => hS _ _) hD ℤ)
  let v := (Functor.tensorMapIso (A.cobFunctor ℤ) fun i => (cE i).iso (hS i) (hT i) ℤ) ≪≫
    cA.iso hT hD ℤ
  let w := (bracketSubstitution A E hS).symm ≪≫ u
  let u' := (cC'.iso (fun p => hS' _ _) hD' ℤ)
  let v' := (Functor.tensorMapIso (A.cobFunctor ℤ) fun i => (cE' i).iso (hS' i) (hT' i) ℤ) ≪≫
    cA'.iso hT' hD' ℤ
  let w' := (bracketSubstitution A E hS').symm ≪≫ u'
  let M := (A.cobFunctor ℤ).tensorMap fun i => ((E i).cobFunctor ℤ).tensorMap (f i)
  have hC : cC.map cC' hD hD' (fun p => f (finSigmaFinEquiv.symm p).1 (finSigmaFinEquiv.symm p).2) =
      w.inv ≫ M ≫ w'.hom := by
    simp only [map, hflat, w, w', u, u', M, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
      Iso.symm_inv, Category.assoc]
  have hA : cA.map cA' hD hD' (fun i => (cE i).map (cE' i) (hT i) (hT' i) (f i)) =
      v.inv ≫ M ≫ v'.hom := by
    simp only [map, v, v', M, Iso.trans_hom, Iso.trans_inv, Functor.tensorMapIso,
      Functor.tensorMap_comp, Category.assoc]
  have hv : v.hom = w.hom ∨ v.hom = -w.hom := h.iso_eq_or_eq_neg hS hT hD
  have hv' : v'.hom = w'.hom ∨ v'.hom = -w'.hom := h'.iso_eq_or_eq_neg hS' hT' hD'
  rw [hC, hA]
  have hinv : v.inv = w.inv ∨ v.inv = -w.inv := hv.imp (fun e => ?_) fun e => ?_
  · rcases hinv with e | e <;> rcases hv' with e' | e' <;> rw [e, e']
    · exact .inl rfl
    · exact .inr (by simp only [Preadditive.comp_neg, neg_neg])
    · exact .inr (by simp only [Preadditive.neg_comp, neg_neg])
    · exact .inl (by simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg])
  · rw [← cancel_epi v.hom, v.hom_inv_id, e, w.hom_inv_id]
  · rw [← cancel_epi v.hom, v.hom_inv_id, e, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
      w.hom_inv_id]

end Cut

end Canon.BarNatan

end
