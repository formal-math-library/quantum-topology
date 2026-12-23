/-
Defect bordisms are closed under cylinders, gluing and disjoint union.
-/
import Canon.AlgebraicTopology.TQFT.Defect.LocalModels
import Canon.Lemmas.OrientedStratified.DisjointUnion
import Canon.Lemmas.OrientedStratified.OpenProduct
import Canon.Lemmas.OrientedStratified.TopOriented

/-!
# Closure properties of defect bordisms

* `OrientedStratified.isModelledAt_prodHalf`: products of models are models.
* `OrientedStratified.Bord.isDefect_cylinder`, `OrientedStratified.Bord.IsDefect.comp`,
  `OrientedStratified.Bord.IsDefect.sum`: the closure properties.
-/

open Set Filter Topology TopologicalSpace SignedModel

noncomputable section

namespace OrientedStratified

namespace Stratification

variable {n : ℕ} {X : Type} [TopologicalSpace X]

/-- Being modelled passes along an injective isomorphism. -/
theorem IsModelledAt.map {C : ∀ j, Set (Fin j → ℝ)} {N : Set (Stratification C n (Euc n))}
    {Y : Type} [TopologicalSpace Y] {S : Stratification C n X} {S' : Stratification C n Y} {x : X}
    (g : X → Y) (hg : Function.Injective g) {U : Set X}
    (hU : ∀ T ∈ N, ∀ f : Euc n → X, (∀ y, T.IsOrientedIsoAt S f y) → range f ⊆ U)
    (hiso : ∀ x ∈ U, S.IsOrientedIsoAt S' g x) (h : S.IsModelledAt N x) :
    S'.IsModelledAt N (g x) := by
  obtain ⟨T, hT, f, hf, ⟨y, rfl⟩, hfi⟩ := h
  have hgf : ∀ z, T.IsOrientedIsoAt S' (g ∘ f) z := fun z =>
    (hfi z).comp (hiso _ (hU T hT f hfi ⟨z, rfl⟩))
  exact ⟨T, hT, g ∘ f, isOpenEmbedding_of_isOrientedIsoAt (hg.comp hf.injective) hgf, ⟨y, rfl⟩,
    hgf⟩

/-- The image of a boundaryless model consists of interior points. -/
theorem range_subset_interior {N : Set (Stratification fullSpace n (Euc n))}
    {S : Stratification halfSpace n X} :
    ∀ T ∈ toHalf '' N, ∀ f : Euc n → X, (∀ y, T.IsOrientedIsoAt S f y) → range f ⊆ S.interior := by
  rintro _ ⟨T, -, rfl⟩ f hf _ ⟨y, rfl⟩
  exact (mem_interior_iff_of_isOrientedIsoAt (hf y)).2 (mem_interior_toHalf T y)

end Stratification

open Stratification

/-- A neighbourhood `T` of a point gives the neighbourhood `T × ℝ` of every interior point of the
product with the half line. -/
theorem isModelledAt_prodHalf {m : ℕ} {X : Type} [TopologicalSpace X]
    {S : Stratification fullSpace (m + 1) X} {y : X}
    (h : S.IsModelledAt (localNeighbourhoods m) y) (t : (Ici 0 : Set ℝ)) (ht : 0 < (t : ℝ)) :
    S.prodHalf.IsModelledAt (toHalf '' localNeighbourhoods (m + 1)) (y, t) := by
  obtain ⟨T, hT, f₀, hf₀, ⟨z, rfl⟩, hfi⟩ := h
  let E := eucProdHomeomorph (m + 1)
  let f : Euc (m + 2) → X × (Ici 0 : Set ℝ) := Prod.map f₀ id ∘ expHalf ∘ E
  have hf : ∀ w, T.lineCylinder.toHalf.IsOrientedIsoAt S.prodHalf f w := fun w =>
    ((isOrientedIsoAt_comap T.prodLine E E.isOpenEmbedding w).toHalf.comp
      (isOrientedIsoAt_expHalf T _)).comp ((hfi _).prodHalf _)
  refine ⟨_, ⟨_, Or.inl ⟨T, hT, rfl⟩, rfl⟩, f, isOpenEmbedding_of_isOrientedIsoAt ?_ hf,
    ⟨E.symm (z, ⟨Real.log t, trivial⟩), ?_⟩, hf⟩
  · refine (hf₀.injective.prodMap Function.injective_id).comp (Function.Injective.comp ?_ E.injective)
    intro a b hab
    exact Prod.ext (congrArg Prod.fst hab :) (Subtype.ext
      (Real.exp_injective (congrArg (fun r : Euc (m + 1) × (Ici 0 : Set ℝ) => (r.2 : ℝ)) hab :)))
  · show Prod.map f₀ id (expHalf (E (E.symm _))) = _
    rw [E.apply_symm_apply]
    exact Prod.ext rfl (Subtype.ext (Real.exp_log ht))

namespace Bord

open Gluing

/-- The cylinder of an object of defect bordisms is a defect bordism. -/
theorem isDefect_cylinder : ∀ {n : ℕ} (M : Closed.{0} n), IsDefectObject M → (cylinder M).IsDefect
  | 0, M, hM => isTopOriented_of_forall fun x => by
    obtain ⟨b, p, rfl⟩ := Cylinder.exists_mem_range_incl M.toMfd x
    refine TopOrientedAt.map (Cylinder.isOrientedIsoAt_incl M.toMfd b p) ?_
    have hp : TopOrientedAt M.strat.prodHalf p := (IsTopOriented.topOrientedAt hM p.1).prodHalf p.2
    cases b
    · exact hp
    · exact hp.rev
  | m + 1, M, hM => fun x hx => by
    obtain ⟨h0, h1⟩ := (Cylinder.mem_interior_iff M.toMfd x).1 hx
    obtain ⟨t, ht⟩ : x.2 ∈ range Cylinder.lineToInterval := by
      rw [Cylinder.range_lineToInterval]
      exact h1
    have htp : 0 < (t : ℝ) := by
      refine lt_of_le_of_ne t.2 fun h => ?_
      rw [← ht] at h0
      simp [Cylinder.lineToInterval, ← h] at h0
    rw [show x = Cylinder.incl M.toMfd false (x.1, t) from Prod.ext rfl ht.symm]
    exact (isModelledAt_prodHalf (hM x.1) t htp).map (Cylinder.incl M.toMfd false)
      (Cylinder.isOpenEmbedding_incl M.toMfd false).injective (U := univ)
      (fun _ _ _ _ => subset_univ _) fun p _ => Cylinder.isOrientedIsoAt_incl M.toMfd false p

/-- The cylinder of an isomorphism out of an object of defect bordisms is a defect bordism. -/
theorem isDefect_ofHomeo : ∀ {n : ℕ} {M N : Closed.{0} n} (e : M.carrier ≃ₜ N.carrier)
    (he : Closed.IsIso e), IsDefectObject M → (ofHomeo e he).IsDefect
  | 0, M, _, _, _, hM => isDefect_cylinder M hM
  | _ + 1, M, _, _, _, hM => isDefect_cylinder M hM

/-- Gluing keeps defect bordisms. -/
theorem IsDefect.comp : ∀ {n : ℕ} {M N P : Closed.{0} n} {W : Bord M N} {V : Bord N P},
    IsDefectObject N → W.IsDefect → V.IsDefect → (W.comp V).IsDefect
  | 0, _, N, _, W, V, hN, hW, hV => isTopOriented_of_forall fun x => by
    have hseam : ∀ y, TopOrientedAt (W.comp V).strat (seam W V (y, 0)) := fun y => by
      refine TopOrientedAt.map (Gluing.isOrientedIsoAt_incl W V 1 (y, 0)) ?_
      exact ((IsTopOriented.topOrientedAt hN y).prodHalf _).of_map
        (isOrientedIsoAt_comap N.strat.prodHalf expLine (isOpenEmbedding_expLine _) (y, 0))
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · by_cases hp : p ∈ range (outEnd W)
      · obtain ⟨y, rfl⟩ := hp
        rw [← seam_zero W V y]
        exact hseam y
      · exact (IsTopOriented.topOrientedAt hW p).map (Gluing.isOrientedIsoAt_inl W V p hp)
    · by_cases hp : p ∈ range (inEnd V)
      · obtain ⟨y, rfl⟩ := hp
        rw [← GluedSpace.inl_seam, ← seam_zero W V y]
        exact hseam y
      · exact (IsTopOriented.topOrientedAt hV p).map (Gluing.isOrientedIsoAt_inr W V p hp)
  | m + 1, _, N, _, W, V, hN, hW, hV => fun x hx => by
    have hseam : ∀ y, (W.comp V).strat.IsModelledAt (toHalf '' localNeighbourhoods (m + 1))
        (seam W V (y, 0)) := fun y => by
      obtain ⟨T, hT, f, hf, ⟨z, hz⟩, hfi⟩ := isModelledAt_prodHalf (hN y)
        ⟨Real.exp 0, mem_Ici.2 (Real.exp_pos _).le⟩ (Real.exp_pos _)
      have hr : range f ⊆ range (expLine : N.carrier × ℝ → _) := by
        rintro _ ⟨w, rfl⟩
        rw [range_expLine]
        exact (mem_interior_prodHalf_iff _ _).1 (range_subset_interior T hT f hfi ⟨w, rfl⟩)
      choose g hg using fun w => hr ⟨w, rfl⟩
      have hgc : Continuous g := (isOpenEmbedding_expLine _).isInducing.continuous_iff.2 (by
        rw [show expLine ∘ g = f from funext hg]
        exact hf.continuous)
      have hgi : ∀ w, T.IsOrientedIsoAt (pieceStrat W V 1) g w := fun w =>
        Stratification.IsOrientedIsoAt.of_comp_left
          (isOrientedIsoAt_comap N.strat.prodHalf expLine (isOpenEmbedding_expLine _) (g w))
          ((hfi w).congr (Eventually.of_forall hg)) hgc.continuousAt
      have hinj : Function.Injective g := fun a b h => hf.injective (by rw [← hg a, ← hg b, h])
      have hgz : g z = (y, 0) :=
        (isOpenEmbedding_expLine _).injective ((hg z).trans hz)
      rw [← hgz]
      have hall : ∀ w, T.IsOrientedIsoAt (W.comp V).strat (seam W V ∘ g) w := fun w =>
        (hgi w).comp (Gluing.isOrientedIsoAt_incl W V 1 (g w))
      exact ⟨T, hT, seam W V ∘ g, isOpenEmbedding_of_isOrientedIsoAt
        ((Gluing.isOpenEmbedding_incl W V 1).injective.comp hinj) hall, ⟨z, rfl⟩, hall⟩
    rcases GluedSpace.exists_inl_or_inr x with ⟨p, rfl⟩ | ⟨p, rfl⟩
    · by_cases hp : p ∈ range (outEnd W)
      · obtain ⟨y, rfl⟩ := hp
        rw [← seam_zero W V y]
        exact hseam y
      · refine (hW p ((mem_interior_iff_of_isOrientedIsoAt
          (Gluing.isOrientedIsoAt_inl W V p hp)).1 hx)).map (GluedSpace.inl _ _)
          (GluedSpace.inl_injective (isClosedEmbedding_outEnd W).injective
            (isClosedEmbedding_inEnd V).injective) range_subset_interior fun q hq => ?_
        refine Gluing.isOrientedIsoAt_inl W V q fun ⟨y, hy⟩ => ?_
        rw [← hy] at hq
        exact lt_irrefl (0 : ℝ) ((W.outCollar.mem_interior_iff_out _).1 hq)
    · by_cases hp : p ∈ range (inEnd V)
      · obtain ⟨y, rfl⟩ := hp
        rw [← GluedSpace.inl_seam, ← seam_zero W V y]
        exact hseam y
      · refine (hV p ((mem_interior_iff_of_isOrientedIsoAt
          (Gluing.isOrientedIsoAt_inr W V p hp)).1 hx)).map (GluedSpace.inr _ _)
          (GluedSpace.inr_injective (isClosedEmbedding_outEnd W).injective
            (isClosedEmbedding_inEnd V).injective) range_subset_interior fun q hq => ?_
        refine Gluing.isOrientedIsoAt_inr W V q fun ⟨y, hy⟩ => ?_
        rw [← hy] at hq
        exact lt_irrefl (0 : ℝ) ((V.inCollar.mem_interior_iff_in _).1 hq)

/-- Disjoint union keeps defect bordisms. -/
theorem IsDefect.sum : ∀ {n : ℕ} {M N M' N' : Closed.{0} n} {W : Bord M N} {V : Bord M' N'},
    W.IsDefect → V.IsDefect → (W.sum V).IsDefect
  | 0, _, _, _, _, _, _, hW, hV => isTopOriented_of_forall fun
    | .inl x => (IsTopOriented.topOrientedAt hW x).map (Stratification.isOrientedIsoAt_inl x)
    | .inr x => (IsTopOriented.topOrientedAt hV x).map (Stratification.isOrientedIsoAt_inr x)
  | _ + 1, _, _, _, _, W, V, hW, hV => fun
    | .inl x, hx => (hW x ((mem_interior_inl W V x).1 hx)).map Sum.inl Sum.inl_injective
        range_subset_interior fun q _ => Stratification.isOrientedIsoAt_inl q
    | .inr x, hx => (hV x ((mem_interior_inr W V x).1 hx)).map Sum.inr Sum.inr_injective
        range_subset_interior fun q _ => Stratification.isOrientedIsoAt_inr q

end Bord

/-- Disjoint unions of objects of defect bordisms are objects. -/
theorem isDefectObject_sum : ∀ {n : ℕ} {M N : Closed.{0} n},
    IsDefectObject M → IsDefectObject N → IsDefectObject (M.sum N)
  | 0, _, _, hM, hN => isTopOriented_of_forall fun
    | .inl x => (IsTopOriented.topOrientedAt hM x).map (Stratification.isOrientedIsoAt_inl x)
    | .inr x => (IsTopOriented.topOrientedAt hN x).map (Stratification.isOrientedIsoAt_inr x)
  | _ + 1, _, _, hM, hN => fun
    | .inl x => (hM x).map Sum.inl Sum.inl_injective (U := univ) (fun _ _ _ _ => subset_univ _)
        fun q _ => Stratification.isOrientedIsoAt_inl q
    | .inr x => (hN x).map Sum.inr Sum.inr_injective (U := univ) (fun _ _ _ _ => subset_univ _)
        fun q _ => Stratification.isOrientedIsoAt_inr q

/-- The empty manifold is an object of defect bordisms. -/
theorem isDefectObject_empty : ∀ n : ℕ, IsDefectObject (Closed.empty.{0} n)
  | 0 => isTopOriented_of_forall fun x => (show PEmpty from x).elim
  | _ + 1 => fun x => (show PEmpty from x).elim

end OrientedStratified

end
