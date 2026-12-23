/-
A loop in one plaquette, resolved by any resolutions of the edges.
-/
import Canon.Lemmas.StringNet.GappedBoundary.LoopColour

/-!
# A loop by any resolutions

A loop in a plaquette is defined with chosen resolutions of the edges around it. Any other
resolutions give the same operator.

* `StringNet.SurfaceLattice.pairSite`, `StringNet.SurfaceLattice.pairBoundarySite`: the maps of a
  loop at the vertices, for given morphisms at the edges.
* `StringNet.SurfaceLattice.plaquetteLoop_eq_sum_resolution`: the loop by any resolutions.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat TensorCat.GappedBoundary

/-- Two morphisms between equal objects that are the identity. -/
def IsIdPair {D : Type*} [Category D] {A B : D} (r : (A ⟶ B) × (B ⟶ A)) : Prop :=
  ∃ h : A = B, r = (eqToHom h, eqToHom h.symm)

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [RightRigidCategory C] {M : Type u₂} [Category.{v₂} M]
  [Preadditive M] [Linear k M] [MonoidalLeftAction C M] {X : C}

section Weights

/-- An end away from the loop has weight one. -/
theorem homScalar_pulledPair_of_isIdPair [IsFusion k C] {q : EdgeSides} (hq : q = .away)
    {a b : C} (hl : sideColour q.1 X = a) (hr : sideColour q.2 X = b) (ha : a = 𝟙_ C)
    (hb : b = 𝟙_ C) {y y' : SimpleClass C} {r : (y'.out ⟶ pulled q X y.out) × (pulled q X y.out ⟶ y'.out)}
    (h : IsIdPair r) :
    homScalar k y' y ((pulledPair hl hr r).1 ≫ (bulkUnitAt ha hb y.out).hom) = 1 ∧
      homScalar k y y' ((bulkUnitAt ha hb y.out).inv ≫ (pulledPair hl hr r).2) = 1 := by
  subst hq hl hr
  obtain ⟨h, rfl⟩ := h
  obtain rfl : y' = y := by
    rw [← SimpleClass.mk_out y', ← SimpleClass.mk_out y]
    simp only [show y'.out = y.out from h]
  change homScalar k y' y' ((𝟙 _ ≫ (bulkUnit y'.out).inv ≫ 𝟙 _) ≫ 𝟙 _ ≫ (bulkUnit y'.out).hom) = 1 ∧
    homScalar k y' y' (((bulkUnit y'.out).inv ≫ 𝟙 _) ≫ (𝟙 _ ≫ (bulkUnit y'.out).hom) ≫ 𝟙 _) = 1
  simp

omit [Preadditive C] [Linear k C] [RightRigidCategory C] in
/-- An end of a boundary edge away from the loop has weight one. -/
theorem homScalar_boundaryPulledPair_of_isIdPair [IsLocallyFinite k M] {b : Bool}
    (hb : b = false) {a : C} (hl : sideColour b X = a) (ha : a = 𝟙_ C) {y y' : SimpleClass M}
    {r : (y'.out ⟶ boundaryPulled b X y.out) × (boundaryPulled b X y.out ⟶ y'.out)}
    (h : IsIdPair r) :
    homScalar k y' y ((boundaryPulledPair hl r).1 ≫ (bdryUnitAt ha y.out).hom) = 1 ∧
      homScalar k y y' ((bdryUnitAt ha y.out).inv ≫ (boundaryPulledPair hl r).2) = 1 := by
  subst hb hl
  obtain ⟨h, rfl⟩ := h
  obtain rfl : y' = y := by
    rw [← SimpleClass.mk_out y', ← SimpleClass.mk_out y]
    simp only [show y'.out = y.out from h]
  change homScalar k y' y' ((𝟙 _ ≫ (λₗ[C] y'.out).inv ≫ 𝟙 _) ≫ 𝟙 _ ≫ (λₗ[C] y'.out).hom) = 1 ∧
    homScalar k y' y' (((λₗ[C] y'.out).inv ≫ 𝟙 _) ≫ (𝟙 _ ≫ (λₗ[C] y'.out).hom) ≫ 𝟙 _) = 1
  simp

end Weights

namespace SurfaceLattice

open BoundaryLattice (endEdgeOf leavesOf)

attribute [local instance] Classical.propDecidable

variable [MonoidalPreadditive C] [MonoidalLinear k C] [PivotalCategoryB C] [IsFusion k C]
  [IsModuleCategory k C M] {V W E : Type*} {L : SurfaceLattice V W E} (p : L.Plaquette) (X)
  {l l' : Labels C M (W := W) (E := E)}
  (r : ∀ e, ((l'.1 e).out ⟶ pulled (L.edgePos p e) X (l.1 e).out) ×
    (pulled (L.edgePos p e) X (l.1 e).out ⟶ (l'.1 e).out))
  (r' : ∀ w, ((l'.2 w).out ⟶ boundaryPulled (L.boundaryEdgePos p w) X (l.2 w).out) ×
    (boundaryPulled (L.boundaryEdgePos p w) X (l.2 w).out ⟶ (l'.2 w).out))

/-- The map of a loop at a bulk vertex, for given morphisms at the edges. -/
def pairSite (v : V) : Module.End k (L.BulkSite k C v) :=
  if L.OnPlaquette p v then
    LinearMap.single k _ (fun i => l'.1 (L.leg v i)) ∘ₗ
      bulkLoopMap k (L.split v) X (L.edgePos p (L.leg v 0)) (L.edgePos p (L.leg v 1))
        (L.edgePos p (L.leg v 2)) (r (L.leg v 0)) (r (L.leg v 1)) (r (L.leg v 2)) ∘ₗ
      LinearMap.proj fun i => l.1 (L.leg v i)
  else 1

/-- The map of a loop at a boundary vertex, for given morphisms at the edges. -/
def pairBoundarySite (w : W) : Module.End k (L.BoundarySite k C M w) :=
  if L.BoundaryOnPlaquette p w then
    LinearMap.single k _ (l'.1 (L.boundaryLeg w), l'.2 (L.next.symm w), l'.2 w) ∘ₗ
      boundaryLoopMap k (L.boundarySplit w) X (L.edgePos p (L.boundaryLeg w))
        (L.boundaryEdgePos p (L.next.symm w)) (L.boundaryEdgePos p w) (r (L.boundaryLeg w))
        (r' (L.next.symm w)) (r' w) ∘ₗ
      LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)
  else 1

variable (l l') in
/-- The summand of a loop for the old labels `l`, the new labels `l'` and given morphisms at the
edges. -/
def pairTerm : Module.End k (L.Space k C M) :=
  L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e)) (fun w => relabel k (l.2 w) (l'.2 w))
    (pairSite X p r) (pairBoundarySite X p r r')

/-- **A summand of a loop for given morphisms is a resolved insertion of the colouring with one
loop.** -/
theorem siteMap_pairSite_eq_insertionTerm (hr : ∀ e, L.edgePos p e = .away → IsIdPair (r e))
    (hr' : ∀ w, L.boundaryEdgePos p w = false → IsIdPair (r' w)) :
    L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e)) (fun w => relabel k (l.2 w) (l'.2 w))
        (pairSite X p r) (pairBoundarySite X p r r') =
      insertionTerm (L.OnPlaquette p) (L.BoundaryOnPlaquette p)
        ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l) l'
        (fun e => (pulledPair (colour_edgePos X p e).1 (colour_edgePos X p e).2 (r e)).1)
        (fun e => (pulledPair (colour_edgePos X p e).1 (colour_edgePos X p e).2 (r e)).2)
        (fun w => (boundaryPulledPair (colour_boundaryEdgePos X p w) (r' w)).1)
        (fun w => (boundaryPulledPair (colour_boundaryEdgePos X p w) (r' w)).2) := by
  have hwt : ∀ e, L.edgePos p e = .away → ∀ x, endEdgeOf L.leg L.boundaryLeg x = e →
      Insertion.endWeight ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l) l'
        (fun e => (pulledPair (colour_edgePos X p e).1 (colour_edgePos X p e).2 (r e)).1)
        (fun e => (pulledPair (colour_edgePos X p e).1 (colour_edgePos X p e).2 (r e)).2) x =
          1 := by
    rintro _ he x rfl
    have ha : Function.update (fun _ => 𝟙_ C) p X
        (L.leftPlaquette (endEdgeOf L.leg L.boundaryLeg x)) = 𝟙_ C :=
      (colour_edgePos X p _).1.symm.trans (by rw [he]; rfl)
    have hb : Function.update (fun _ => 𝟙_ C) p X
        (L.rightPlaquette (endEdgeOf L.leg L.boundaryLeg x)) = 𝟙_ C :=
      (colour_edgePos X p _).2.symm.trans (by rw [he]; rfl)
    have h := homScalar_pulledPair_of_isIdPair (k := k) he (colour_edgePos X p _).1
      (colour_edgePos X p _).2 ha hb (hr _ he)
    unfold Insertion.endWeight
    simp only [colourFamily]
    cases leavesOf L.split L.boundarySplit x <;> simp only [cond_false, cond_true] <;>
      rw [dif_pos ⟨ha, hb⟩]
    · exact h.1
    · exact h.2
  have hwB : ∀ u, L.boundaryEdgePos p u = false →
      ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l).bdryEndIn u (l'.2 u)
          (boundaryPulledPair (colour_boundaryEdgePos X p u) (r' u)).1 = 1 ∧
        ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l).bdryEndOut u (l'.2 u)
          (boundaryPulledPair (colour_boundaryEdgePos X p u) (r' u)).2 = 1 := by
    intro u hu
    have ha : Function.update (fun _ => 𝟙_ C) p X (L.sidePlaquette u) = 𝟙_ C :=
      (colour_boundaryEdgePos X p u).symm.trans (by rw [hu]; rfl)
    have h := homScalar_boundaryPulledPair_of_isIdPair (k := k) hu (colour_boundaryEdgePos X p u)
      ha (hr' u hu)
    simp only [colourFamily]
    rw [dif_pos ha, dif_pos ha]
    exact h
  unfold insertionTerm
  congr 1
  · funext v
    unfold pairSite bulkFactor
    split_ifs with hv
    · rw [bulkLoopMap_eq (L.split v) (isBulkCorner_edgePos p v)
        (congrArg (Function.update (fun _ => 𝟙_ C) p X) (L.leftPlaquette_leg_one v).symm)
        (congrArg (Function.update (fun _ => 𝟙_ C) p X) (L.rightPlaquette_leg_one v))
        (congrArg (Function.update (fun _ => 𝟙_ C) p X) (L.rightPlaquette_leg_two v))
        (colour_edgePos X p _).1 (colour_edgePos X p _).2 (colour_edgePos X p _).1
        (colour_edgePos X p _).2 (colour_edgePos X p _).1 (colour_edgePos X p _).2]
      rfl
    · rw [hwt _ (L.edgePos_leg_eq_away hv 0) _ rfl, hwt _ (L.edgePos_leg_eq_away hv 1) _ rfl,
        hwt _ (L.edgePos_leg_eq_away hv 2) _ rfl]
      simp
  · funext w
    unfold pairBoundarySite bdryFactor
    split_ifs with hw
    · rw [boundaryLoopMap_eq (L.boundarySplit w) (isBoundaryCorner_edgePos p w)
        (by cases h : L.boundarySplit w <;> simp [L.leftPlaquette_boundaryLeg w, h])
        (by cases h : L.boundarySplit w <;> simp [L.rightPlaquette_boundaryLeg w, h])
        (colour_edgePos X p _).1 (colour_edgePos X p _).2 (colour_boundaryEdgePos X p _)
        (colour_boundaryEdgePos X p _)]
      rfl
    · rw [hwt _ (L.edgePos_boundaryLeg_eq_away hw) _ rfl,
        (hwB _ (L.boundaryEdgePos_symm_eq_away hw)).1, (hwB _ (L.boundaryEdgePos_eq_away hw)).2]
      simp

variable [Fintype (SimpleClass C)] [Fintype (SimpleClass M)] [IsSemisimple M] [Fintype E]
  [Fintype W]

/-- **A loop by any resolutions** of the edges around its plaquette. -/
theorem plaquetteLoop_eq_sum_resolution
    (R : ∀ (e : E) (y : SimpleClass C), Resolution (pulled (L.edgePos p e) X y.out))
    (S : ∀ (w : W) (m : SimpleClass M),
      Resolution (boundaryPulled (L.boundaryEdgePos p w) X m.out))
    (hR : ∀ e y, L.edgePos p e = .away → ∀ t, IsIdPair ((R e y).ι t, (R e y).π t))
    (hS : ∀ w m, L.boundaryEdgePos p w = false → ∀ t, IsIdPair ((S w m).ι t, (S w m).π t)) :
    L.plaquetteLoop k C M p X = ∑ l : (E → SimpleClass C) × (W → SimpleClass M),
      ∑ i : ∀ e, (R e (l.1 e)).index, ∑ j : ∀ w, (S w (l.2 w)).index,
        pairTerm X p l (fun e => (R e (l.1 e)).idx (i e), fun w => (S w (l.2 w)).idx (j w))
          (fun e => ((R e (l.1 e)).ι (i e), (R e (l.1 e)).π (i e)))
          fun w => ((S w (l.2 w)).ι (j w), (S w (l.2 w)).π (j w)) := by
  rw [plaquetteLoop_eq_colourOperator, colourOperator]
  refine Finset.sum_congr rfl fun l _ => ?_
  refine (((sumTerm_eq_resolved (L.OnPlaquette p) (L.BoundaryOnPlaquette p)
    ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l) (fun e => R e (l.1 e))
    (fun w => S w (l.2 w))
    (fun e => (pulledAt (colour_edgePos X p e).1 (colour_edgePos X p e).2 (l.1 e).out).hom)
    (fun e => (pulledAt (colour_edgePos X p e).1 (colour_edgePos X p e).2 (l.1 e).out).inv)
    (fun w => (boundaryPulledAt (colour_boundaryEdgePos X p w) (l.2 w).out).hom)
    (fun w => (boundaryPulledAt (colour_boundaryEdgePos X p w) (l.2 w).out).inv)).trans
    (congrArg₂ (resolved (L.OnPlaquette p) (L.BoundaryOnPlaquette p)
      ((L.colourFamily k C M (Function.update (fun _ => 𝟙_ C) p X)).at l))
      (funext fun e => Iso.inv_hom_id _) (funext fun w => Iso.inv_hom_id _))).symm).trans ?_
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  exact (siteMap_pairSite_eq_insertionTerm X p (l := l)
    (l' := (fun e => (R e (l.1 e)).idx (i e), fun w => (S w (l.2 w)).idx (j w)))
    (fun e => ((R e (l.1 e)).ι (i e), (R e (l.1 e)).π (i e)))
    (fun w => ((S w (l.2 w)).ι (j w), (S w (l.2 w)).π (j w))) (fun e he => hR e _ he _)
    fun w hw => hS w _ hw _).symm

end SurfaceLattice

end StringNet
