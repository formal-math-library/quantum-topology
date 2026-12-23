import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Permutation
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.LocalMap
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Refinement
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Reindexing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SignRigidity

/-!
# Cuts with the holes in another order

Two cuts of a diagram along arc diagrams that differ in the order of the holes, with the same
pieces, give the same maps up to one sign, by the Koszul permutation of the tensor products and
rigidity of signs.

## Main definitions

* `Canon.BarNatan.Cut.IsReindexing`

## Main results

* `Canon.BarNatan.Cut.IsReindexing.map_eq_or_eq_neg`
-/

noncomputable section

namespace Canon.BarNatan.Cut

open CategoryTheory UnorientedVirtualTangleDiagram Smoothing Sum

variable {d d₁ : ℕ} {k : Fin d → ℕ} {l : ℕ} {π : Fin d₁ ≃ Fin d}
  {A₁ : ArcCode (fun i => k (π i)) l} {A : ArcCode k l}

section States

variable {T : ∀ j, VirtualTangleDiagram (k j)} {D : VirtualTangleDiagram l}

/-- The cut `c₁` is the cut `c` with the holes in the order `π`: the same crossings, and each free
circle on the same component at every state. -/
structure IsReindexing (h : ArcCode.Reindexing π A₁ A) (c₁ : Cut A₁ (fun i => T (π i)) D)
    (c : Cut A T D) : Prop where
  /-- The crossings are the same. -/
  crossing_eq : ∀ i a, c₁.crossing ⟨i, a⟩ = c.crossing ⟨π i, a⟩
  /-- A free circle is on the same component on either side, at every state. -/
  linked : ∀ (f : Fin D.numFreeCircles) (hT : ∀ j, (T j).IsPlanar)
    (B : ∀ j, Finset (Fin (T j).numCrossings)),
    A.fillComponent (fun j => stateSmoothing (hT j) (B j)) (fun j => stateComponent (hT j) (B j))
        (h.fillSpot (Q := fun j => (T j).toUnorientedVirtualTangleDiagram.Spot)
          (c₁.spot (inr f))) =
      A.fillComponent (fun j => stateSmoothing (hT j) (B j)) (fun j => stateComponent (hT j) (B j))
        (c.spot (inr f))

variable {h : ArcCode.Reindexing π A₁ A} {c₁ : Cut A₁ (fun i => T (π i)) D} {c : Cut A T D}
  (hc : IsReindexing h c₁ c)

include hc

/-- The states correspond. -/
theorem IsReindexing.state_eq (B : ∀ j, Finset (Fin (T j).numCrossings)) :
    (c₁.state fun i => B (π i)) = c.state B := by
  refine Finset.ext fun z => ?_
  obtain ⟨⟨i, a⟩, rfl⟩ := c₁.crossing.surjective z
  rw [c₁.crossing_mem_state, hc.crossing_eq, c.crossing_mem_state]

/-- Each point lies on the same component on either side. -/
theorem IsReindexing.component_eq (y : D.Spot) (hT : ∀ j, (T j).IsPlanar)
    (B : ∀ j, Finset (Fin (T j).numCrossings)) :
    A.fillComponent (fun j => stateSmoothing (hT j) (B j)) (fun j => stateComponent (hT j) (B j))
        (h.fillSpot (Q := fun j => (T j).toUnorientedVirtualTangleDiagram.Spot) (c₁.spot y)) =
      A.fillComponent (fun j => stateSmoothing (hT j) (B j)) (fun j => stateComponent (hT j) (B j))
        (c.spot y) := by
  rcases y with (⟨z, r⟩ | o) | f
  · obtain ⟨⟨i, a⟩, rfl⟩ := c₁.crossing.surjective z
    rw [c₁.spot_crossing, hc.crossing_eq, c.spot_crossing]
    rfl
  · rw [c₁.spot_rim, c.spot_rim]
    rfl
  · exact hc.linked f hT B

/-- The reindexed cut carries the component through each point to that through the same point. -/
theorem IsReindexing.stateComponent_circleEquiv (hT : ∀ j, (T j).IsPlanar) (hD : D.IsPlanar)
    (B : ∀ j, Finset (Fin (T j).numCrossings)) (y : D.Spot) :
    Component.map ((h.circleEquiv fun j => stateSmoothing (hT j) (B j)).symm.trans
        (c₁.circleEquiv (fun i => hT (π i)) hD fun i => B (π i)))
        ((c₁.matching_eq (fun i => hT (π i)) hD fun i => B (π i)).trans
          (h.matching_eq fun j => stateSmoothing (hT j) (B j)).symm)
        (A.fillComponent (fun j => stateSmoothing (hT j) (B j))
          (fun j => stateComponent (hT j) (B j)) (c.spot y)) =
      stateComponent hD (c₁.state fun i => B (π i)) y := by
  rw [← hc.component_eq y hT B]
  refine (congrArg _ (h.fillComponent_eq (fun j => stateSmoothing (hT j) (B j))
    (Q := fun j => (T j).toUnorientedVirtualTangleDiagram.Spot)
    (fun j => stateComponent (hT j) (B j)) (c₁.spot y)).symm).trans ?_
  refine (Component.map_map _ _ _ _ _).trans ?_
  simp only [← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
  exact c₁.stateComponent_circleEquiv (fun i => hT (π i)) hD _ y

end States

section Maps

variable {T T' : ∀ j, VirtualTangleDiagram (k j)} {D D' : VirtualTangleDiagram l}

/-- The Koszul permutation of the brackets of the pieces. -/
abbrev bracketPermutation (h : ArcCode.Reindexing π A₁ A) (hT : ∀ j, (T j).IsPlanar) :
    (A.cobFunctor ℤ).tensorComplex (fun j => (T j).bracket ℤ (hT j)) ≅
      (A₁.cobFunctor ℤ).tensorComplex fun i => (T (π i)).bracket ℤ (hT (π i)) :=
  Functor.tensorComplexPermutation π (A₁.cobFunctor ℤ) (A.cobFunctor ℤ)
    (fun j => (T j).bracket ℤ (hT j)) (h.functorIso ℤ)

variable {h : ArcCode.Reindexing π A₁ A} {c₁ : Cut A₁ (fun i => T (π i)) D} {c : Cut A T D}

/-- The permutation followed by the reindexed cut is the cut, up to one sign. -/
theorem IsReindexing.iso_eq_or_eq_neg (hc : IsReindexing h c₁ c) (hT : ∀ j, (T j).IsPlanar)
    (hD : D.IsPlanar) :
    (bracketPermutation h hT).hom ≫ (c₁.iso (fun i => hT (π i)) hD ℤ).hom = (c.iso hT hD ℤ).hom ∨
      (bracketPermutation h hT).hom ≫ (c₁.iso (fun i => hT (π i)) hD ℤ).hom =
        -(c.iso hT hD ℤ).hom := by
  choose m hm using fun r z => c.iso_entry (R := ℤ) hT hD r z
  refine eq_or_eq_neg_of_entries hD _ _ (c.layerEquiv hT)
    (fun r z => UndottedCob.signedIso (R := ℤ) (m r z)
      (UndottedCob.relabelIso (c.circleEquiv hT hD fun j => summandState (z.1 j))
        (c.matching_eq hT hD fun j => summandState (z.1 j)))) hm
    (fun r z L hL => c.iso_entry_eq_zero hT hD hL) (fun r z => ?_) fun r z L hL => ?_
  · obtain ⟨q, hq⟩ := c₁.iso_entry (R := ℤ) (fun i => hT (π i)) hD r
      (Functor.permEquiv π (A₁.cobFunctor ℤ) (A.cobFunctor ℤ)
        (fun j => (T j).bracket ℤ (hT j)) r z)
    have htrans : ∀ (L : D.Layer r) (hL : L = c₁.layerEquiv (fun i => hT (π i)) r
        (Functor.permEquiv π (A₁.cobFunctor ℤ) (A.cobFunctor ℤ)
          (fun j => (T j).bracket ℤ (hT j)) r z))
        (θ : (A.fillSmoothing fun j => stateSmoothing (hT j) (summandState (z.1 j))).Circle ≃
          (stateSmoothing hD L.1).Circle)
        (hθm : (stateSmoothing hD L.1).matching =
          (A.fillSmoothing fun j => stateSmoothing (hT j) (summandState (z.1 j))).matching),
        (∀ y, Component.map θ hθm (A.fillComponent
          (fun j => stateSmoothing (hT j) (summandState (z.1 j)))
          (fun j => stateComponent (hT j) (summandState (z.1 j))) (c.spot y)) =
          stateComponent hD L.1 y) →
        ∃ n : ℕ, ((bracketPermutation h hT).hom ≫ (c₁.iso (fun i => hT (π i)) hD ℤ).hom).f r z L =
          ((-1) ^ n : ℤ) • (UndottedCob.relabelIso θ hθm).hom := by
      rintro L rfl θ hθm hθ
      obtain rfl : θ =
          (h.circleEquiv fun j => stateSmoothing (hT j) (summandState (z.1 j))).symm.trans
          (c₁.circleEquiv (fun i => hT (π i)) hD fun i => summandState (z.1 (π i))) :=
        eq_of_component_map hθm hθ
          (fun y => hc.stateComponent_circleEquiv hT hD (fun j => summandState (z.1 j)) y)
          (exists_stateComponent_eq hD _)
      have hsigned : ∀ (u : ℤˣ) {X Y : UndottedCob ℤ l} (e : X ⟶ Y),
          ∃ p : ℕ, u • e = ((-1) ^ p : ℤ) • e := fun u X Y e => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact ⟨0, by rw [one_smul, pow_zero, one_smul]⟩
        · exact ⟨1, by rw [pow_one, Units.smul_def, Units.val_neg, Units.val_one]⟩
      obtain ⟨p, hp⟩ := hsigned
        (Functor.permSign π (C := fun j => UndottedCob ℤ (k j))
          (K := fun j => (T j).bracket ℤ (hT j)) z.1)
        (UndottedCob.relabelIso (k := ℤ)
          (h.circleEquiv fun j => stateSmoothing (hT j) (summandState (z.1 j)))
          (h.matching_eq fun j => stateSmoothing (hT j) (summandState (z.1 j)))).inv
      refine ⟨p + q, ?_⟩
      refine (Mat_.reindex_comp_apply _ _ _ z _).trans ((congrArg₂ (· ≫ ·) hp hq).trans ?_)
      refine (UndottedCob.neg_one_pow_smul_comp _ _ _ _).trans (congrArg _ ?_)
      refine (UndottedCob.ofCobordism_comp _ _ (UndottedCob.isUndotted_relabel _ _)
        (UndottedCob.isUndotted_relabel _ _)).trans ?_
      exact Subtype.ext (congrArg (localClass _) (Cobordism.relabel_comp_relabel _ _ _ _))
    obtain ⟨n, hn⟩ := htrans (c.layerEquiv hT r z)
      (Subtype.ext (hc.state_eq fun j => summandState (z.1 j)).symm) _ _
      (c.stateComponent_circleEquiv hT hD fun j => summandState (z.1 j))
    refine Or.imp hn.trans hn.trans ?_
    rcases neg_one_pow_eq_or ℤ n with e | e <;>
      rcases neg_one_pow_eq_or ℤ (m r z) with e' | e' <;>
      simp only [UndottedCob.signedIso, e, e']
    · exact .inl rfl
    · exact .inr ((one_smul ℤ _).trans ((neg_neg _).symm.trans
        (congrArg Neg.neg (neg_one_smul ℤ _).symm)))
    · exact .inr ((neg_one_smul ℤ _).trans (congrArg Neg.neg (one_smul ℤ _).symm))
    · exact .inl rfl
  · refine (Mat_.reindex_comp_apply _ _ _ z _).trans ?_
    refine (congrArg (_ ≫ ·) (c₁.iso_entry_eq_zero (fun i => hT (π i)) hD fun e => hL ?_)).trans
      Limits.comp_zero
    exact e.trans (Subtype.ext (hc.state_eq fun j => summandState (z.1 j)))

variable {c₁' : Cut A₁ (fun i => T' (π i)) D'} {c' : Cut A T' D'}

/-- Cuts with the holes in another order give the same maps, up to one sign. -/
theorem IsReindexing.map_eq_or_eq_neg (hc : IsReindexing h c₁ c) (hc' : IsReindexing h c₁' c')
    {hT : ∀ j, (T j).IsPlanar} {hT' : ∀ j, (T' j).IsPlanar} (hD : D.IsPlanar) (hD' : D'.IsPlanar)
    (f : ∀ j, (T j).bracket ℤ (hT j) ⟶ (T' j).bracket ℤ (hT' j)) :
    c.map c' hD hD' f = c₁.map c₁' hD hD' (fun i => f (π i)) ∨
      c.map c' hD hD' f = -c₁.map c₁' hD hD' (fun i => f (π i)) := by
  let w := bracketPermutation h hT ≪≫ c₁.iso (fun i => hT (π i)) hD ℤ
  let w' := bracketPermutation h hT' ≪≫ c₁'.iso (fun i => hT' (π i)) hD' ℤ
  have hnat : (A.cobFunctor ℤ).tensorMap f ≫ w'.hom =
      (bracketPermutation h hT).hom ≫ (A₁.cobFunctor ℤ).tensorMap (fun i => f (π i)) ≫
        (c₁'.iso (fun i => hT' (π i)) hD' ℤ).hom := by
    have h₁ := Functor.tensorMap_comp_permutation (H := A₁.cobFunctor ℤ) (F := A.cobFunctor ℤ) π
      (h.functorIso ℤ) f
    rw [Iso.trans_hom, reassoc_of% h₁]
  have hw : c₁.map c₁' hD hD' (fun i => f (π i)) =
      w.inv ≫ (A.cobFunctor ℤ).tensorMap f ≫ w'.hom := by
    rw [hnat]
    simp only [map, w, Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
  have hv : w.hom = (c.iso hT hD ℤ).hom ∨ w.hom = -(c.iso hT hD ℤ).hom :=
    hc.iso_eq_or_eq_neg hT hD
  have hv' : w'.hom = (c'.iso hT' hD' ℤ).hom ∨ w'.hom = -(c'.iso hT' hD' ℤ).hom :=
    hc'.iso_eq_or_eq_neg hT' hD'
  have hinv : w.inv = (c.iso hT hD ℤ).inv ∨ w.inv = -(c.iso hT hD ℤ).inv :=
    hv.imp (fun e => by rw [← cancel_epi w.hom, w.hom_inv_id, e, Iso.hom_inv_id]) fun e => by
      rw [← cancel_epi w.hom, w.hom_inv_id, e, Preadditive.neg_comp, Preadditive.comp_neg, neg_neg,
        Iso.hom_inv_id]
  rw [hw, map]
  rcases hinv with e | e <;> rcases hv' with e' | e' <;> rw [e, e'] <;>
    simp only [Preadditive.comp_neg, Preadditive.neg_comp, neg_neg, true_or, or_true]

end Maps

end Canon.BarNatan.Cut

end
