import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.CircleChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.DiagonalChainMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.HomogeneousMatrix
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Moves
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.RelabelledMap

/-!
# Degrees of the formal maps of Morse steps and relabellings

A renaming of circles has degree zero, a birth and a death degree one and a saddle degree minus
one, and none of these steps changes the signs of the crossings. So every formal map of such a
step is homogeneous of the degree of the step, the shifts of the brackets counted.
-/

noncomputable section

namespace Canon

open BarNatan LinkHomology VirtualTangleDiagram UnorientedVirtualTangleDiagram

namespace BarNatan.Cobordism

variable {E : Type} [Fintype E] {S T : Smoothing 0} {qS : E → S.Circle} {qT : E → T.Circle}
  {hS : Function.Surjective qS} {hT : Function.Surjective qT}

open scoped Classical in
/-- A surface with one site has degree minus one. -/
theorem IsSiteSurface.degree_eq_neg_one {f : Cobordism S T} {j : Setoid E} {a : E}
    (h : IsSiteSurface f hS hT j {a}) (hf : f.IsUndotted) : f.degree = -1 := by
  have hsurj := pointClass_surjective (hS := hS) (hT := hT) h.le_left
  rw [hf.degree_eq, h.components_eq]
  simp only [labelComponents, Finset.image_univ_of_surjective hsurj, Multiset.map_map,
    Function.comp_def]
  show ∑ K, siteDegree j {a} K = -1
  simp [siteDegree, Multiset.count_singleton]

end BarNatan.Cobordism

namespace LinkHomology.MovieStep

variable {k : Type*} [CommRing k] {D D' : LinkDiagram}
  {hD : (ofLinkDiagram D).IsPlanar} {hD' : (ofLinkDiagram D').IsPlanar}

/-- Every formal map of a relabelling has degree zero. -/
theorem isHomogeneousMap_relabel (M : D.Relabelling D')
    {φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D').bracket k hD'}
    (hφ : (MovieStep.relabel M).IsFormalStepMap k hD hD' φ) :
    IsHomogeneousMap
      ((ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum +
          (MovieStep.relabel M).degree) φ := by
  have h0 : (ofLinkDiagram D).signSum - (ofLinkDiagram D').signSum +
      (MovieStep.relabel M).degree = 0 := by
    have hp : (ofLinkDiagram D').numPositive = (ofLinkDiagram D).numPositive :=
      numPositive_eq_of_relabelling M
    have hn : (ofLinkDiagram D').numNegative = (ofLinkDiagram D).numNegative :=
      numNegative_eq_of_relabelling M
    simp only [VirtualTangleDiagram.signSum, MovieStep.degree, hp, hn]
    ring
  rw [h0]
  intro r B B'
  refine (congrArg (· ∈ _) (hφ r B B')).mpr ?_
  unfold relabelEntry
  split_ifs with h
  · refine Submodule.smul_mem _ _ ?_
    suffices ∀ X, X = (layerState B).image M.crossing →
        pointSurface k hD hD' (layerState B) X (fun p q => q = M.point p) ∈
          UndottedCob.homDegree k 0 _ _ from this _ h
    rintro _ rfl
    rw [pointSurface_relabel]
    exact Submodule.subset_span ⟨_, UndottedCob.isUndotted_relabel _ _,
      Cobordism.degree_relabel _ _, rfl⟩
  · exact Submodule.zero_mem _

variable {hE : (ofLinkDiagram D.addCircle).IsPlanar}

/-- Every formal map of a birth has degree one. -/
theorem isHomogeneousMap_birth
    {φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram D.addCircle).bracket k hE}
    (hφ : (MovieStep.birth D).IsFormalStepMap k hD hE φ) :
    IsHomogeneousMap ((ofLinkDiagram D).signSum - (ofLinkDiagram D.addCircle).signSum +
      (MovieStep.birth D).degree) φ := by
  have h0 : (ofLinkDiagram D).signSum - (ofLinkDiagram D.addCircle).signSum +
      (MovieStep.birth D).degree = 1 := add_eq_right.2 (sub_eq_zero.2 rfl)
  rw [h0]
  intro r B B'
  refine (congrArg (· ∈ _) (hφ r B B')).mpr ?_
  unfold birthEntry
  split_ifs with h
  · suffices ∀ X, X = layerState B → pointSurface k hD hE (layerState B) X
        (fun p q => q = keptPoint D p) ∈ UndottedCob.homDegree k 1 _ _ from this _ h
    rintro _ rfl
    refine Submodule.subset_span ⟨_, Cobordism.isUndotted_spanned _ _, ?_, rfl⟩
    rw [spanned_birth hD hE, Cobordism.degree_comp, degree_cupOn, Cobordism.degree_relabel]
    rfl
  · exact Submodule.zero_mem _

/-- Every formal map of a death has degree one. -/
theorem isHomogeneousMap_death
    {φ : (ofLinkDiagram D.addCircle).bracket k hE ⟶ (ofLinkDiagram D).bracket k hD}
    (hφ : (MovieStep.death D).IsFormalStepMap k hE hD φ) :
    IsHomogeneousMap ((ofLinkDiagram D.addCircle).signSum - (ofLinkDiagram D).signSum +
      (MovieStep.death D).degree) φ := by
  have h0 : (ofLinkDiagram D.addCircle).signSum - (ofLinkDiagram D).signSum +
      (MovieStep.death D).degree = 1 := add_eq_right.2 (sub_eq_zero.2 rfl)
  rw [h0]
  intro r B B'
  refine (congrArg (· ∈ _) (hφ r B B')).mpr ?_
  unfold deathEntry
  split_ifs with h
  · suffices ∀ X, X = layerState B → pointSurface k hE hD (layerState B) X
        (fun p q => p = keptPoint D q) ∈ UndottedCob.homDegree k 1 _ _ from this _ h
    rintro _ rfl
    refine Submodule.subset_span ⟨_, Cobordism.isUndotted_spanned _ _, ?_, rfl⟩
    refine (congrArg Cobordism.degree (spanned_death hD hE (layerState B))).trans ?_
    rw [Cobordism.degree_comp, degree_capOff, Cobordism.degree_relabel]
    rfl
  · exact Submodule.zero_mem _

/-- Every formal map of a saddle has degree minus one. -/
theorem isHomogeneousMap_saddle (band : D.SaddleBand)
    {hS : (ofLinkDiagram (D.saddle band)).IsPlanar}
    {φ : (ofLinkDiagram D).bracket k hD ⟶ (ofLinkDiagram (D.saddle band)).bracket k hS}
    (hφ : (MovieStep.saddle D band).IsFormalStepMap k hD hS φ) :
    IsHomogeneousMap ((ofLinkDiagram D).signSum - (ofLinkDiagram (D.saddle band)).signSum +
      (MovieStep.saddle D band).degree) φ := by
  have h0 : (ofLinkDiagram D).signSum - (ofLinkDiagram (D.saddle band)).signSum +
      (MovieStep.saddle D band).degree = -1 := add_eq_right.2 (sub_eq_zero.2 rfl)
  rw [h0]
  intro r B B'
  refine (congrArg (· ∈ _) (hφ r B B')).mpr ?_
  unfold saddleEntry
  split_ifs with h
  · suffices ∀ X, X = layerState B → pointSurface k hD hS (layerState B) X
        (fun p q => q = band.point p ∨ ((p = band.ends.1 ∨ p = band.ends.2) ∧
          (q = band.newEnds.1 ∨ q = band.newEnds.2))) ∈ UndottedCob.homDegree k (-1) _ _ from
      this _ h
    rintro _ rfl
    exact Submodule.subset_span ⟨_, Cobordism.isUndotted_spanned _ _,
      (isSiteSurface_saddleSurface band hS (layerState B)
        ((closedCircleOf_surjective hD).comp (pointBefore_surjective band))
        ((closedCircleOf_surjective hS).comp (pointAfter_surjective band))).degree_eq_neg_one
          (Cobordism.isUndotted_spanned _ _), rfl⟩
  · exact Submodule.zero_mem _

end LinkHomology.MovieStep

end Canon
