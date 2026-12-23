import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Retraction
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.SpannedSurfaces

/-!
# Chain maps of brackets from matrices between all states

A matrix between all the states of two diagrams that keeps the homological degree and commutes
with the matrices of all edges is a chain map of the formal brackets, and sums over the states of
one degree are products of such matrices.
-/

noncomputable section

namespace Canon.LinkHomology

open BarNatan UnorientedVirtualTangleDiagram CategoryTheory

variable (k : Type*) [CommRing k] {D D' D'' : LinkDiagram}
  (hD : (VirtualTangleDiagram.ofLinkDiagram D).IsPlanar)
  (hD' : (VirtualTangleDiagram.ofLinkDiagram D').IsPlanar)
  (hD'' : (VirtualTangleDiagram.ofLinkDiagram D'').IsPlanar)

/-- The matrix keeps the homological degree. -/
def IsDegreeZero (F : allStates k hD ⟶ allStates k hD') : Prop :=
  Mat_.SupportedIn (VirtualTangleDiagram.ofLinkDiagram D).stateDegree
    (VirtualTangleDiagram.ofLinkDiagram D').stateDegree 0 F

variable {k hD hD' hD''}

/-- Composites of matrices that keep the degree keep it. -/
theorem IsDegreeZero.comp {F : allStates k hD ⟶ allStates k hD'}
    {G : allStates k hD' ⟶ allStates k hD''} (hF : IsDegreeZero k hD hD' F)
    (hG : IsDegreeZero k hD' hD'' G) : IsDegreeZero k hD hD'' (F ≫ G) :=
  Mat_.SupportedIn.comp hF hG (add_zero 0)

/-- A sum over the states of one degree is an entry of the product. -/
theorem sum_layer_comp {F : allStates k hD ⟶ allStates k hD'}
    (G : allStates k hD' ⟶ allStates k hD'') (hF : IsDegreeZero k hD hD' F) {r : ℤ}
    (B : (VirtualTangleDiagram.ofLinkDiagram D).Layer r) (C : Finset (Fin D''.numCrossings)) :
    ∑ A : (VirtualTangleDiagram.ofLinkDiagram D').Layer r,
        (F (layerState B) (layerState A) ≫ G (layerState A) C : StateHom k hD hD''
            (layerState B) C) =
      (F ≫ G) (layerState B) C := by
  classical
  refine Eq.trans ?_ (Mat_.comp_apply F G (layerState B) C).symm
  refine (Finset.sum_subtype (Finset.univ.filter fun A =>
    (VirtualTangleDiagram.ofLinkDiagram D').stateDegree A = r)
    (fun _ => Finset.mem_filter_univ _) fun A => F (layerState B) A ≫ G A C).symm.trans ?_
  refine Finset.sum_subset (Finset.subset_univ _) fun A _ hA => ?_
  rw [hF (layerState B) A fun e => hA (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)]
  · exact Limits.zero_comp
  · exact e.trans ((add_zero _).trans B.2)

/-- The entries of the identity. -/
theorem chainEntry_id {r : ℤ} (B B₁ : (VirtualTangleDiagram.ofLinkDiagram D).Layer r) :
    chainEntry k hD hD (𝟙 _) r B B₁ = (𝟙 (allStates k hD)) (layerState B) (layerState B₁) := by
  classical
  let X := ((VirtualTangleDiagram.ofLinkDiagram D).bracket k hD).X r
  show (𝟙 X : X ⟶ X) B B₁ = _
  by_cases h : B = B₁
  · subst h
    exact (Mat_.id_apply_self X B).trans
      (Mat_.id_apply_self (allStates k hD) (layerState B)).symm
  · exact (Mat_.id_apply_of_ne X B B₁ h).trans
      (Mat_.id_apply_of_ne (allStates k hD) (layerState B) (layerState B₁)
        fun e => h (Subtype.ext e)).symm

/-- A matrix that keeps the degree and commutes with the edges is a chain map. -/
theorem exists_hom_of_matrix {F : allStates k hD ⟶ allStates k hD'}
    (hF : IsDegreeZero k hD hD' F)
    (hc : edgeMatrix k hD ≫ F = F ≫ edgeMatrix k hD') :
    ∃ φ, ∀ r B B', chainEntry k hD hD' φ r B B' = F (layerState B) (layerState B') := by
  classical
  refine exists_hom_of_entries k hD hD' (fun B B' => F B B') fun r B C' => ?_
  refine (sum_layer_comp (edgeMatrix k hD') hF B (layerState C')).trans ?_
  rw [← hc]
  refine (Mat_.comp_apply (edgeMatrix k hD) F (layerState B) (layerState C')).trans ?_
  refine (Finset.sum_subset (Finset.subset_univ _) fun C _ hC => ?_).symm.trans
    (Finset.sum_subtype (Finset.univ.filter fun C =>
      (VirtualTangleDiagram.ofLinkDiagram D).stateDegree C = r + 1)
      (fun _ => Finset.mem_filter_univ _) fun C =>
      edgeMatrix k hD (layerState B) C ≫ F C (layerState C'))
  rw [supportedIn_edgeMatrix hD ((VirtualTangleDiagram.ofLinkDiagram D).numNegative : ℤ)
    (layerState B) C fun e => hC (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)]
  · exact Limits.zero_comp
  · exact e.trans (congrArg (· + 1) B.2)

/-- A split inclusion by matrices that keep the degree and commute with the edges gives the chain
maps of both. -/
theorem exists_hom_pair_of_matrix {F : allStates k hD ⟶ allStates k hD'}
    {G : allStates k hD' ⟶ allStates k hD}
    (hF : IsDegreeZero k hD hD' F) (hG : IsDegreeZero k hD' hD G)
    (hcF : edgeMatrix k hD ≫ F = F ≫ edgeMatrix k hD')
    (hcG : edgeMatrix k hD' ≫ G = G ≫ edgeMatrix k hD) (hFG : F ≫ G = 𝟙 _) :
    (∃ φ, ∀ r B B', chainEntry k hD hD' φ r B B' = F (layerState B) (layerState B')) ∧
      ∃ ψ, ∀ r B B₁, ∑ A, F (layerState B) (layerState A) ≫ chainEntry k hD' hD ψ r A B₁ =
        chainEntry k hD hD (𝟙 _) r B B₁ := by
  obtain ⟨ψ, hψ⟩ := exists_hom_of_matrix hG hcG
  refine ⟨exists_hom_of_matrix hF hcF, ψ, fun r B B₁ => ?_⟩
  simp only [hψ]
  rw [sum_layer_comp G hF B (layerState B₁), hFG, chainEntry_id]

/-- A matrix that carries the one row to the other does so summed over one degree, if the first
row is supported there. -/
theorem sum_layer_comp_of_rows {D₀ : LinkDiagram}
    {hD₀ : (VirtualTangleDiagram.ofLinkDiagram D₀).IsPlanar} {S : Finset (Fin D₀.numCrossings)}
    {Z : Mat_ (UndottedCob k 0)} {g : Z ⟶ allStates k hD} {g' : Z ⟶ allStates k hD'}
    {F : allStates k hD ⟶ allStates k hD'}
        (u : ∀ z, (⟨stateSmoothing hD₀ S⟩ : UndottedCob k 0) ⟶ Z.X z)
    {L : ∀ A, StateHom k hD₀ hD S A} {L' : ∀ A, StateHom k hD₀ hD' S A}
    (hL : ∀ A, L A = ∑ z, u z ≫ g z A) (hL' : ∀ A, L' A = ∑ z, u z ≫ g' z A) (hF : g ≫ F = g')
    {r : ℤ} (hdeg : ∀ A, L A ≠ 0 → (VirtualTangleDiagram.ofLinkDiagram D).stateDegree A = r)
    (C : Finset (Fin D'.numCrossings)) :
    ∑ A : (VirtualTangleDiagram.ofLinkDiagram D).Layer r, L (layerState A) ≫ F (layerState A) C =
      L' C := by
  classical
  refine Eq.trans ?_ (hL' C).symm
  refine Eq.trans ((Finset.sum_subtype (Finset.univ.filter fun A =>
      (VirtualTangleDiagram.ofLinkDiagram D).stateDegree A = r) (fun _ => Finset.mem_filter_univ _)
      fun A => L A ≫ F A C).symm.trans (Finset.sum_subset (Finset.subset_univ _) fun A _
          hA => ?_)) ?_
  · by_contra h
    exact hA (Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hdeg A fun e => h (by rw [e, Limits.zero_comp])⟩)
  · refine (Finset.sum_congr rfl fun A _ => (congrArg (· ≫ F A C) (hL A)).trans
      ((Preadditive.sum_comp _ _ _).trans
        (Finset.sum_congr rfl fun z _ => Category.assoc _ _ _))).trans
      (Finset.sum_comm.trans (Finset.sum_congr rfl fun z _ => ?_))
    rw [← hF]
    exact (Preadditive.comp_sum _ _ _).symm.trans
      (congrArg (u z ≫ ·) (Mat_.comp_apply g F z C).symm)

/-- Coefficients along a list of states gathered into one coefficient for each state. -/
theorem exists_sum_eq {C : Type*} [Category C] [Preadditive C] {ι T : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype T] {X : ι → C} {Y : C} (P : ι → Prop) [DecidablePred P] (s : T → ι)
    (hs : ∀ t, P (s t)) (a : ∀ t, Y ⟶ X (s t)) :
    ∃ c : ∀ j, Y ⟶ X j, ∀ {W : C} (L : ∀ j, X j ⟶ W),
      ∑ j with P j, c j ≫ L j = ∑ t, a t ≫ L (s t) := by
  refine ⟨fun j => ∑ t, if h : s t = j then a t ≫ eqToHom (congrArg X h) else 0, fun {W} L => ?_⟩
  simp only [Preadditive.sum_comp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single (s t) (fun j _ hj => by rw [dif_neg (Ne.symm hj), Limits.zero_comp])
    fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ _, hs t⟩) h]
  simp

end Canon.LinkHomology
