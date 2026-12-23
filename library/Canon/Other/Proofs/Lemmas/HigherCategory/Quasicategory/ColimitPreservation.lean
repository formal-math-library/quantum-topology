import Canon.Other.Proofs.Lemmas.HigherCategory.EquivalenceEdge
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InitialVertexEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.CoconeFamily
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Maps preserving one colimit preserve all

Two colimit cylinders under one diagram are joined by an invertible homotopy moving the cone point
along an equivalence, so a map sends one of them to a colimit exactly when it does so to the
other.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial

universe u

namespace SSet

variable {K X Y : SSet.{u}} {k k' : K ⊗ Δ[1] ⟶ X} {z z' : X _⦋0⦌}

/-- A homotopy of cylinders constant at the start and one equivalence at the end is invertible. -/
theorem Homotopy.isInvertible_of_ends {F : K ⟶ X} (L : Homotopy k k') {a : Edge z z'}
    (ha : IsEquivalenceEdge_o a) (hstart : ι₀ ▷ Δ[1] ≫ L.h = fst _ _ ≫ F)
    (hend : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm a.edge) : L.IsInvertible := by
  rintro ⟨p, s⟩
  rcases eq_or_eq_of_mem_boundary_one (m := op ⦋0⦌) (e := s)
    (by rw [boundary_obj_eq_univ 0 1]; trivial) with hs | hs
  · obtain rfl : s = ((ι₀ : K ⟶ _).app _ p).2 := stdSimplex.ext _ _ fun i ↦ hs i
    refine isEquivalenceEdge_of_edge_eq (e := (Edge.id p).map F) ?_
      ⟨(Edge.InvStruct.invStructId p).map F⟩
    refine Eq.trans ?_ (congrArg (L.h.app (op ⦋1⦌)) (Prod.ext (x := ((ι₀ : K ⟶ _).app (op ⦋1⦌)
      (Edge.id p).edge, stdSimplex.objMk₁ 1)) (congrArg Edge.edge (Edge.map_id p ι₀)) rfl))
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hstart _)
      (((Edge.id p).edge, stdSimplex.objMk₁ 1) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).symm
  · obtain rfl : s = ((ι₁ : K ⟶ _).app _ p).2 := stdSimplex.ext _ _ fun i ↦ hs i
    refine isEquivalenceEdge_of_edge_eq (e := a) ?_ ha
    refine Eq.trans ?_ (congrArg (L.h.app (op ⦋1⦌)) (Prod.ext (x := ((ι₁ : K ⟶ _).app (op ⦋1⦌)
      (Edge.id p).edge, stdSimplex.objMk₁ 1)) (congrArg Edge.edge (Edge.map_id p ι₁)) rfl))
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app hend _)
      (((Edge.id p).edge, stdSimplex.objMk₁ 1) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌)).symm
    show a.edge = (yonedaEquiv.symm a.edge).app _ (stdSimplex.objMk₁ 1)
    rw [show (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋1⦌) = stdSimplex.objEquiv.symm (𝟙 _) from
      stdSimplex.ext _ _ fun i ↦ by fin_cases i <;> rfl, yonedaEquiv_symm_app_objEquiv_symm]
    exact (X.map_id_apply _ _).symm

variable [Quasicategory Y]

/-- If a map sends a colimit cylinder to a colimit, it does so to every colimit cylinder under the
same diagram. -/
theorem IsColimitCylinder.comp_of_ι₀_eq (hk : IsColimitCylinder k z)
    (hk' : IsColimitCylinder k' z') (h₀ : ι₀ ≫ k = ι₀ ≫ k') (g : X ⟶ Y)
    (hg : IsColimitCylinder (k ≫ g) (g.app _ z)) :
    IsColimitCylinder (k' ≫ g) (g.app _ z') := by
  obtain ⟨F, H, rfl, hη⟩ := hk
  obtain ⟨F', H', rfl, hη'⟩ := hk'
  obtain rfl : F = F' := H.h₀.symm.trans (h₀.trans H'.h₀)
  obtain ⟨e⟩ := NerveCocone.edge_of_isInitialVertex hη (coconeSpace_o.ofHomotopy H')
  let Φ : Δ[1] ⟶ coconeSpace_o F := yonedaEquiv.symm e.edge
  let G := coconeSpace_o.cylinderOf Φ
  let S : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ (K ⊗ Δ[1]) ⊗ Δ[1] :=
    lift (lift (fst _ _ ≫ fst _ _) (snd _ _)) (fst _ _ ≫ snd _ _)
  let t : K ⟶ K ⊗ Δ[0] := lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _)
  have face : ∀ {w : X _⦋0⦌} (K₁ : Homotopy F (const w)) (j : Δ[0] ⟶ (Δ[1] : SSet.{u})),
      j ≫ Φ = yonedaEquiv.symm (coconeSpace_o.ofHomotopy K₁) →
        (t ≫ K ◁ j) ▷ Δ[1] ≫ G = K₁.h := fun K₁ j hj ↦ by
    rw [comp_whiskerRight_assoc, show (K ◁ j) ▷ Δ[1] ≫ G = coconeSpace_o.cylinderOf (j ≫ Φ) from rfl,
      hj]
    refine (congrArg (t ▷ Δ[1] ≫ ·) (coconeSpace_o.cylinderOf_yonedaEquiv_symm _)).trans ?_
    show t ▷ Δ[1] ≫ fst _ _ ▷ Δ[1] ≫ K₁.h = K₁.h
    rw [← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
  have e₀ : ι₀ ≫ S = (t ≫ K ◁ stdSimplex.δ (1 : Fin 2)) ▷ Δ[1] := by
    refine SSet.hom_ext fun m ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective (by ext i; rfl))) rfl
  have e₁ : ι₁ ≫ S = (t ≫ K ◁ stdSimplex.δ (0 : Fin 2)) ▷ Δ[1] := by
    refine SSet.hom_ext fun m ↦ ?_
    refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
    exact Prod.ext (Prod.ext rfl (stdSimplex.objEquiv.injective (by ext i; rfl))) rfl
  let L : Homotopy H.h H'.h := Homotopy.ofCylinder (S ≫ G)
    (by rw [← Category.assoc, e₀, face H _ ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (congrArg yonedaEquiv.symm e.src_eq))])
    (by rw [← Category.assoc, e₁, face H' _ ((stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans
      (congrArg yonedaEquiv.symm e.tgt_eq))])
  let a : Edge z z' := e.map (coconeSpace_o.apex F)
  have hae : IsEquivalenceEdge_o a := (isEquivalenceEdge_of_isInitialVertex hη hη' e).map fun I ↦
    I.map (coconeSpace_o.apex F)
  have hend : ι₁ ▷ Δ[1] ≫ L.h = snd _ _ ≫ yonedaEquiv.symm a.edge := by
    show ι₁ ▷ Δ[1] ≫ S ≫ G = _
    rw [← Category.assoc, show ι₁ ▷ Δ[1] ≫ S = ι₁ (X := K ⊗ Δ[1]) from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, coconeSpace_o.ι₁_cylinderOf]
    exact congrArg (snd _ _ ≫ ·) (yonedaEquiv_symm_comp _ _)
  have hstart : ι₀ ▷ Δ[1] ≫ L.h = fst _ _ ≫ F := by
    show ι₀ ▷ Δ[1] ≫ S ≫ G = _
    rw [← Category.assoc, show ι₀ ▷ Δ[1] ≫ S = ι₀ (X := K ⊗ Δ[1]) from
      SSet.hom_ext fun m ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl, coconeSpace_o.ι₀_cylinderOf]
  refine (IsColimitCylinder.iff_of_homotopy (Homotopy.ofCylinder (L.h ≫ g) (L.h₀_assoc g)
    (L.h₁_assoc g)) ?_ (a.map g) (hae.map fun I ↦ I.map g) ?_).1 hg
  · exact fun x ↦ isEquivalenceEdge_of_edge_eq rfl
      ((L.isInvertible_of_ends hae hstart hend).postcomp g x)
  · show ι₁ ▷ Δ[1] ≫ L.h ≫ g = _
    rw [reassoc_of% hend, yonedaEquiv_symm_comp]
    rfl

end SSet
