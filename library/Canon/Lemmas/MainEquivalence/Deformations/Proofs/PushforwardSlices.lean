import Canon.Lemmas.MainEquivalence.Deformations.Proofs.ShiftDerivedPoint

/-!
# Slices of pushforward deformations

Let a deformation of a point over `K ⊕ V[1]` be the pushforward of a dg point along a map of
algebras.  Then the slice under the deformation maps to that under the dg point, and the slices of
both under the deformed point correspond.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEquivalence_sliceMap`: slices of two slices.
* `SatakeTheory.MainEquivalence.exists_sliceMaps`,
  `SatakeTheory.MainEquivalence.exists_sliceMap_pushforward`: the maps of a pushforward.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.MainEquivalence

section Slices

variable {k : Type u} [CommRing k] {Y : Prestack k} {x y σ : Y.points _⦋0⦌} {g : SSet.Edge y x}
  {e : SSet.Edge x σ} {ε : SSet.Edge y σ} (h : edgeClass g ≫ edgeClass e = edgeClass ε)
  {q : pointSlice Y x ⟶ pointSlice Y y} (hq : q ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _)
  (G : SSet.Edge (pointSlice.identityPoint Y y)
    ((Hom.points q).app _ (pointSlice.identityPoint Y x)))
  (hG : (Hom.points (pointSlice.toBase Y y)).app _ G.edge = g.edge)

include h hq hG

/-- **Points of two slices that are the same point correspond**, over the identity. -/
theorem exists_edge_edgeVertex : ∃ ρ : SSet.Edge (X := (pointSlice Y y).points)
    (altSlice.edgeVertex _ ε) ((Hom.points q).app _ (altSlice.edgeVertex _ e)),
      Nonempty ρ.InvStruct ∧
        (Hom.points (pointSlice.toBase Y y)).app _ ρ.edge = Y.points.σ 0 σ := by
  have := pointSlice.quasicategory_base Y
  have hp := pointSlice.leftFibrations_points Y y
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff g e ε).2 h
  obtain ⟨a, ha⟩ := altSlice.exists_edge_identity ε
  obtain ⟨b, hb⟩ := altSlice.exists_edge_identity e
  obtain ⟨τ, hτ₂, hτ₁, hτ⟩ := hp.exists_triangle G.edge a.edge s.simplex
    (G.src_eq.trans a.src_eq.symm) (s.d₂.trans hG.symm) (s.d₁.trans ha.symm)
  let c : SSet.Edge ((Hom.points q).app _ (pointSlice.identityPoint Y x))
      (altSlice.edgeVertex _ ε) := SSet.Edge.mk ((pointSlice Y y).points.δ 0 τ)
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) τ).symm.trans
      ((congrArg ((pointSlice Y y).points.δ 0) hτ₂).trans G.tgt_eq))
    ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl τ).symm.trans
      ((congrArg ((pointSlice Y y).points.δ 0) hτ₁).trans a.tgt_eq))
  obtain ⟨ρ, hρ, hρ'⟩ := hp.exists_invertible_of_lifts c (b.map (Hom.points q)) (by
    refine Eq.trans (δ_naturality_apply _ _ _) ?_
    rw [hτ, s.d₀]
    exact hb.symm.trans (ConcreteCategory.congr_hom (NatTrans.congr_app
      (congrArg Hom.points hq : Hom.points q ≫ _ = _) _) b.edge).symm)
  exact ⟨ρ, hρ, hρ'.trans (congrArg (Y.points.σ 0) (SSet.yonedaEquiv_const σ))⟩

/-- **Slices of two slices under the same point correspond.** -/
theorem exists_isEquivalence_sliceMap :
    ∃ m : pointSlice (pointSlice Y x) (altSlice.edgeVertex _ e) ⟶
        pointSlice (pointSlice Y y) (altSlice.edgeVertex _ ε),
      m ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _ ≫ q ∧
        InfinityCat.IsEquivalence (Hom.points m) := by
  have := pointSlice.quasicategory_base Y
  have := pointSlice.quasicategory_base (pointSlice Y x)
  have := pointSlice.quasicategory_base (pointSlice Y y)
  obtain ⟨ρ, hρ, -⟩ := exists_edge_edgeVertex h hq G hG
  obtain ⟨z, -, hz, hz', -⟩ := (pointSlice.leftFibrations_points (pointSlice Y y) _)
    |>.exists_isStronglyInitial_of_invertible (HomInitial.isStronglyInitial_identity _)
      (pointSlice.toBase_identityPoint _ _) ρ hρ
  obtain ⟨f, hf, rfl⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice.leftFibrations_points (pointSlice Y y) _)
    (Hom.points (pointSlice.toBase (pointSlice Y x) (altSlice.edgeVertex _ e) ≫ q))
    (HomInitial.isStronglyInitial_identity _) z (hz'.trans (congrArg ((Hom.points q).app _)
      (pointSlice.toBase_identityPoint (pointSlice Y x) _)).symm)
  refine ⟨ObjectProperty.homMk (Over.homMk f ?_), ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hf), ?_⟩
  · exact (congrArg (f ≫ ·) (Hom.points_proj _)).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (pointSlice Y y).proj) hf).trans (Hom.points_proj _)))
  · have h₁ := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _
      (pointSlice.leftFibrations_points (pointSlice Y x) (altSlice.edgeVertex _ e))
      (pointSlice.leftFibrations_points Y x)
    have h₂ := SSet.leftHornInclusions.{u + 1}.rlp.comp_mem _ _
      (pointSlice.leftFibrations_points (pointSlice Y y) (altSlice.edgeVertex _ ε))
      (pointSlice.leftFibrations_points Y y)
    exact SSet.leftFibrations.isEquivalence_of_isStronglyInitial h₁ h₂ f
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hf).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (congrArg Hom.points hq)))))
      (HomInitial.isStronglyInitial_identity _) hz

end Slices

section Pushforward

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k} {V : Type u}
  [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V]
  [IsScalarTower k K V] {Y : Prestack k} {σ : Y.points _⦋0⦌}
  {y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} (ε : SSet.Edge y.1.1 σ)
  {F : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶ squareZeroShift k K V 1}
  {d : ShiftDeformation K V σ} (hd : d.IsPushforward (edgeClass ε) F)

include hd

/-- The slice under a deformation that is the pushforward of a dg point maps to that under the dg
point. -/
theorem exists_map_pointSlice :
    ∃ (φ : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶
        (resolvedAlgebra (squareZeroShift k K V 1)).1)
      (g : SSet.Edge y.1.1 (resolvedDGPoint d.point).1.1)
      (q : pointSlice Y (resolvedDGPoint d.point).1.1 ⟶ pointSlice Y y.1.1)
      (G : SSet.Edge (pointSlice.identityDGPoint Y y) ((dgPointsMap q).app _
        (pointSlice.identityDGPoint Y (resolvedDGPoint d.point)))),
      φ ≫ resolutionProj _ = F ∧ edgeClass g ≫ d.map = edgeClass ε ∧
        q ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _ ∧
          (Hom.points (pointSlice.toBase Y y.1.1)).app _ G.edge.1.1 = g.edge ∧
            (dgPoints.algebra _).app _ G.edge = (algebraEdge φ).edge := by
  have := pointSlice.quasicategory_base Y
  obtain ⟨φ, g, hφ, hg, hgd⟩ := hd
  have hy : (dgPoints.algebra Y).app _ y =
      algebraVertex (algebraOf ((dgPoints.algebra Y).app _ y)) := CoherentNerve.eq_vertexOf_obj _
  let η : (dgPoints Y : SSet.{u + 1}) _⦋1⦌ := ⟨(g.edge, (algebraEdge φ).edge), hg⟩
  obtain ⟨G, hG₁, hG⟩ := (pointSlice.leftFibrations_dgPointsMap Y y.1.1).exists_lift_edge
    (pointSlice.identityDGPoint Y y) η ((Subtype.ext (Prod.ext g.src_eq
      ((algebraEdge φ).src_eq.trans hy.symm))).trans
        (pointSlice.dgPointsMap_identityDGPoint Y y).symm)
  let t := (dgPoints (pointSlice Y y.1.1) : SSet.{u + 1}).δ 0 G
  have ht : (dgPointsMap (pointSlice.toBase Y y.1.1)).app _ t = resolvedDGPoint d.point := by
    refine (δ_naturality_apply _ _ _).trans ?_
    rw [hG]
    exact Subtype.ext (Prod.ext g.tgt_eq (algebraEdge φ).tgt_eq)
  have ht₁ : (Hom.points (pointSlice.toBase Y y.1.1)).app _ t.1.1 =
      (resolvedDGPoint d.point).1.1 := congrArg (fun z => z.1.1) ht
  obtain ⟨f, hf, hft⟩ := SSet.leftFibrations.exists_map_of_isStronglyInitial
    (pointSlice.leftFibrations_points Y y.1.1)
    (Hom.points (pointSlice.toBase Y (resolvedDGPoint d.point).1.1))
    (HomInitial.isStronglyInitial_identity _) t.1.1
    (ht₁.trans (pointSlice.toBase_identityPoint Y _).symm)
  let q : pointSlice Y (resolvedDGPoint d.point).1.1 ⟶ pointSlice Y y.1.1 :=
    ObjectProperty.homMk (Over.homMk f
      ((congrArg (f ≫ ·) (Hom.points_proj _)).symm.trans ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ Y.proj) hf).trans (Hom.points_proj _)))))
  have hqt : (dgPointsMap q).app _ (pointSlice.identityDGPoint Y (resolvedDGPoint d.point)) = t :=
    Subtype.ext (Prod.ext hft (congrArg (fun z => z.1.2) ht).symm)
  exact ⟨φ, g, q, SSet.Edge.mk G hG₁ hqt.symm, hφ, hgd, ObjectProperty.hom_ext _
    (Over.OverMorphism.ext hf), congrArg (fun z => z.1.1) hG, congrArg (fun z => z.1.2) hG⟩

variable {e : SSet.Edge (resolvedDGPoint d.point).1.1 σ} (he : edgeClass e = d.map)

include he

/-- **The slices of a deformation that is the pushforward of a dg point.**  The slice under the
deformation maps to that under the dg point, as the map of algebras does, and the slices under the
deformed point correspond. -/
theorem exists_sliceMaps :
    ∃ (φ : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶
        (resolvedAlgebra (squareZeroShift k K V 1)).1)
      (q : pointSlice Y (resolvedDGPoint d.point).1.1 ⟶ pointSlice Y y.1.1)
      (m : pointSlice (pointSlice Y (resolvedDGPoint d.point).1.1) (altSlice.edgeVertex _ e) ⟶
        pointSlice (pointSlice Y y.1.1) (altSlice.edgeVertex _ ε))
      (g : SSet.Edge (pointSlice.identityDGPoint Y y) ((dgPointsMap q).app _
        (pointSlice.identityDGPoint Y (resolvedDGPoint d.point)))),
      φ ≫ resolutionProj _ = F ∧ q ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _ ∧
        m ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _ ≫ q ∧
          InfinityCat.IsEquivalence (Hom.points m) ∧
            (dgPoints.algebra _).app _ g.edge = (algebraEdge φ).edge := by
  obtain ⟨φ, g, q, G, hφ, hgd, hq, hG, hG'⟩ := exists_map_pointSlice ε hd
  obtain ⟨m, hm, hm'⟩ := exists_isEquivalence_sliceMap (ε := ε) ((congrArg (_ ≫ ·) he).trans hgd) hq
    (G.map ((dgPoints _).ι ≫ CartesianMonoidalCategory.fst _ _)) hG
  exact ⟨φ, q, m, G, hφ, hq, hm, hm', hG'⟩

/-- **The slice under a deformation that is the pushforward of a dg point** maps to that under the
dg point, as the map of algebras does, and the deformed points correspond, over the identity. -/
theorem exists_sliceMap_pushforward :
    ∃ (φ : (algebraOf ((dgPoints.algebra Y).app _ y)).1 ⟶
        (resolvedAlgebra (squareZeroShift k K V 1)).1)
      (q : pointSlice Y (resolvedDGPoint d.point).1.1 ⟶ pointSlice Y y.1.1)
      (ρ : SSet.Edge (X := (pointSlice Y y.1.1).points) (altSlice.edgeVertex _ ε)
        ((Hom.points q).app _ (altSlice.edgeVertex _ e)))
      (g : SSet.Edge (pointSlice.identityDGPoint Y y) ((dgPointsMap q).app _
        (pointSlice.identityDGPoint Y (resolvedDGPoint d.point)))),
      φ ≫ resolutionProj _ = F ∧ q ≫ pointSlice.toBase _ _ = pointSlice.toBase _ _ ∧
        (Hom.points (pointSlice.toBase Y y.1.1)).app _ ρ.edge = Y.points.σ 0 σ ∧
          (dgPoints.algebra _).app _ g.edge = (algebraEdge φ).edge := by
  obtain ⟨φ, g, q, G, hφ, hgd, hq, hG, hG'⟩ := exists_map_pointSlice ε hd
  obtain ⟨ρ, -, hρ⟩ := exists_edge_edgeVertex (ε := ε) ((congrArg (_ ≫ ·) he).trans hgd) hq
    (G.map ((dgPoints _).ι ≫ CartesianMonoidalCategory.fst _ _)) hG
  exact ⟨φ, q, ρ, G, hφ, hq, hρ, hG'⟩

end Pushforward

end SatakeTheory.MainEquivalence

end
