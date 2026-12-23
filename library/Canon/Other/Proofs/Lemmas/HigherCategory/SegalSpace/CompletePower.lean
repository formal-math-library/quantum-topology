import Canon.Other.Proofs.Lemmas.HigherCategory.Discrete.Space
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Power

/-!
# Powers of complete Segal spaces

In a discretely fibrant complete Segal space the squares with invertible sides are, up to
homotopy, the edges. So the power by the interval is complete, and, decomposing simplices into
spines, restriction along the product of any simplex with the first vertex of the walking chain is
a trivial fibration.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open SSet.modelCategoryQuillen

universe u

namespace Canon.SimplicialSpace

variable {X : SimplicialSpace.{u}} {P : SSet.{u}}

/-- The restrictions of a square along a triangle in it. -/
noncomputable def squarePart (X : SimplicialSpace.{u})
    (φ : SSet.stdSimplex.{u}.obj ⦋2⦌ ⟶ (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj ⦋1⦌) :
    (X.power (Δ[1] : SSet.{u})) _⦋1⦌ ⟶ X _⦋2⦌ :=
  (evalStd ⦋1⦌ (X.power (Δ[1] : SSet.{u}))).inv ≫ (powerIso _ _ X).hom ≫
    mapSpace.precomp (discreteSpaceMap φ) X ≫ (evalStd ⦋2⦌ X).hom

/-- An edge of a triangle in the square which is a section at a point restricts squares to their
values at that point. -/
theorem squarePart_face {φ : SSet.stdSimplex.{u}.obj ⦋2⦌ ⟶
      (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj ⦋1⦌} {i : Fin 3} {p : (Δ[0] : SSet.{u}) ⟶ Δ[1]}
    (h : SSet.stdSimplex.map (SimplexCategory.δ i) ≫ φ = sectionAt p ⦋1⦌) :
    squarePart X φ ≫ X.face₂ i = (powerEval p X).app (op ⦋1⦌) := by
  change squarePart X φ ≫ X.map (SimplexCategory.δ i).op = powerEvalApp p X ⦋1⦌
  simp only [squarePart, powerEvalApp, Category.assoc]
  rw [← evalStd_naturality, ← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp, h]

/-- The edges as the points of the power by the interval. -/
noncomputable def powerIntervalVertices (X : SimplicialSpace.{u}) :
    (X.power (Δ[1] : SSet.{u})) _⦋0⦌ ≅ X _⦋1⦌ :=
  (evalStd ⦋0⦌ _).symm ≪≫ powerIso (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj ⦋0⦌) X ≪≫
    mapSpace.isoOfIso (Functor.isoWhiskerRight intervalTensorIso.symm _) X ≪≫ evalStd ⦋1⦌ X

/-- A triangle of a degenerate square is degenerate. -/
theorem deg₀_squarePart {φ : SSet.stdSimplex.{u}.obj ⦋2⦌ ⟶
      (Δ[1] : SSet.{u}) ⊗ SSet.stdSimplex.obj ⦋1⦌} {i : Fin 2}
    (h : φ ≫ fst _ _ = SSet.stdSimplex.map (SimplexCategory.σ i)) :
    (X.power (Δ[1] : SSet.{u})).deg₀ ≫ squarePart X φ =
      (powerIntervalVertices X).hom ≫ X.deg₁ i := by
  let Y := X.power (Δ[1] : SSet.{u})
  have nat : Y.deg₀ ≫ (evalStd ⦋1⦌ Y).inv = (evalStd ⦋0⦌ Y).inv ≫
      mapSpace.precomp (discreteSpaceMap
        (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 1)))) Y := by
    rw [← cancel_mono (evalStd ⦋1⦌ Y).hom, Category.assoc, Category.assoc,
      evalStd_naturality, Iso.inv_hom_id, Category.comp_id, Iso.inv_hom_id_assoc]
    rfl
  simp only [squarePart, powerIntervalVertices, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% nat, reassoc_of% powerIso_precomp,
    show X.deg₁ i = X.map (SimplexCategory.σ i).op from rfl, ← evalStd_naturality,
    mapSpace.isoOfIso_hom, ← reassoc_of% mapSpace.precomp_comp,
    ← reassoc_of% mapSpace.precomp_comp, ← Functor.whiskerRight_comp,
    show (Functor.isoWhiskerRight intervalTensorIso.symm _).inv =
      discreteSpaceMap intervalTensorIso.hom from rfl, ← Functor.whiskerRight_comp]
  refine congrArg (fun t ↦ _ ≫ _ ≫ mapSpace.precomp (discreteSpaceMap t) X ≫ _) ?_
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (Category.assoc _ _ _).trans ((congrArg (φ ≫ ·)
    (CartesianMonoidalCategory.whiskerLeft_fst _ _)).trans (h.trans ?_))
  refine Eq.trans ?_ (Category.assoc _ _ _).symm
  exact ((congrArg (_ ≫ ·) (CartesianMonoidalCategory.lift_fst _ _)).trans
    (Category.comp_id _)).symm

namespace IsDiscretelyFibrant

variable (hF : X.IsDiscretelyFibrant) (hX : X.IsCompleteSegalSpace)

include hF hX

/-- A simplicial space whose edges are the pairs of triangles with common long edge, whose points
are the edges and which evaluates to the outer sides of the triangles, is complete. -/
theorem isWeakEquivalence_toInvertibleEdges_of_squares {Y : SimplicialSpace.{u}}
    {A B : Y _⦋1⦌ ⟶ X _⦋2⦌} (pbQ : IsPullback A B (X.face₂ 1) (X.face₂ 1))
    (G : Fin 2 → (Y ⟶ X)) (hA : A ≫ X.face₂ 2 = (G 1).app (op ⦋1⦌))
    (hB : B ≫ X.face₂ 0 = (G 0).app (op ⦋1⦌)) (w : Y _⦋0⦌ ≅ X _⦋1⦌)
    (hdA : Y.deg₀ ≫ A = w.hom ≫ X.deg₁ 0) (hdB : Y.deg₀ ≫ B = w.hom ≫ X.deg₁ 1) :
    IsWeakEquivalence Y.toInvertibleEdges := by
  have := fun a ↦ hX.isKan a
  let ι := X.invertibleEdges.ι
  -- squares with invertible sides
  have hι : X.toInvertibleEdges ≫ ι = X.deg₀ := SSet.Subcomplex.lift_ι _ _
  let TL := pullback (X.face₂ 2) ι
  let TR := pullback (X.face₂ 0) ι
  let dL : TL ⟶ X _⦋1⦌ := pullback.fst _ _ ≫ X.face₂ 1
  let dR : TR ⟶ X _⦋1⦌ := pullback.fst _ _ ≫ X.face₂ 1
  have := fibration_componentsSubcomplex_ι (X _⦋1⦌)
    {c | ∃ f, SSet.π₀.mk f = c ∧ X.IsInvertibleEdge f}
  have : Fibration ι := this
  have : Fibration (X.face₂ 1) := hF.fibration_map (SimplexCategory.δ (1 : Fin 3))
  have := fibration_pullback_fst (X.face₂ 0) ι
  have := fibration_pullback_fst (X.face₂ 2) ι
  have : Fibration dL := MorphismProperty.comp_mem (fibrations SSet) _ _
    (mem_fibrations (pullback.fst (X.face₂ 2) ι)) (mem_fibrations (X.face₂ 1)) |>
      (HomotopicalAlgebra.fibration_iff _).2
  have : SSet.KanComplex TR := isFibrant_of_fibration (pullback.fst (X.face₂ 0) ι)
  let sT : X _⦋1⦌ ⟶ pullback dL dR := pullback.lift
    (pullback.lift (X.deg₁ 0) (X.face₁ 1 ≫ X.toInvertibleEdges) (by
      rw [Category.assoc, hι]
      exact X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)))
    (pullback.lift (X.deg₁ 1) (X.face₁ 0 ≫ X.toInvertibleEdges) (by
      rw [Category.assoc, hι]
      exact X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl))
    (by
      rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc]
      exact (X.δ_comp_σ_succ (i := (0 : Fin 2))).trans (X.δ_comp_σ_self (i := (1 : Fin 2))).symm)
  have hsT : IsWeakEquivalence sT := by
    obtain ⟨hL, hR⟩ := hF.isWeakEquivalence_longEdge hX
    have hfst : IsWeakEquivalence (pullback.fst dL dR) :=
      IsWeakEquivalence.of_isPullback hR (IsPullback.of_hasPullback dL dR)
    refine (IsWeakEquivalence.comp_iff_left (hfst.comp hL)).1 ?_
    rw [pullback.lift_fst_assoc, pullback.lift_fst_assoc,
      show X.deg₁ 0 ≫ X.face₂ 1 = 𝟙 _ from X.δ_comp_σ_succ (i := (0 : Fin 2))]
    exact IsWeakEquivalence.id _
  let j : pullback dL dR ⟶ Y _⦋1⦌ := pbQ.lift (pullback.fst _ _ ≫ pullback.fst _ _)
    (pullback.snd _ _ ≫ pullback.fst _ _)
    (by simpa [dL, dR] using pullback.condition (f := dL) (g := dR))
  have hj : w.hom ≫ sT ≫ j = Y.deg₀ := pbQ.hom_ext
    (by simp only [Category.assoc, j, sT, pbQ.lift_fst, pullback.lift_fst_assoc,
      pullback.lift_fst, hdA])
    (by simp only [Category.assoc, j, sT, pbQ.lift_snd, pullback.lift_snd_assoc,
      pullback.lift_fst, hdB])
  have hjS : ∀ x, SSet.π₀.mk (j.app (op ⦋0⦌) x) ∈
      {c | ∃ e, SSet.π₀.mk e = c ∧ Y.IsInvertibleEdge e} := fun x ↦ by
    obtain ⟨c, hc⟩ := hsT.bijective_mapπ₀.2 (SSet.π₀.mk x)
    obtain ⟨z, rfl⟩ := c.mk_surjective
    refine ⟨(Y.σ 0).app _ (w.inv.app _ z), ?_, Y.isInvertibleEdge_σ _⟩
    have h := congrArg (SSet.mapπ₀ j) hc
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
    refine Eq.trans ?_ h
    refine congrArg SSet.π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app
      (show w.inv ≫ Y.deg₀ = sT ≫ j by rw [Iso.inv_comp_eq, hj]) (op ⦋0⦌)) z)
  let Jf : pullback dL dR ⟶ (Y.invertibleEdges : SSet.{u}) := componentsLift _ j hjS
  have hK : ∀ (v : Fin 2) (x : (Y.invertibleEdges : SSet.{u}) _⦋0⦌),
      SSet.π₀.mk ((Y.invertibleEdges.ι ≫ (G v).app (op ⦋1⦌)).app (op ⦋0⦌) x) ∈
        {c | ∃ e, SSet.π₀.mk e = c ∧ X.IsInvertibleEdge e} := fun v x ↦ by
    obtain ⟨e, he, he'⟩ := π₀_mk_mem_of_componentsSubcomplex _ x
    refine ⟨_, ?_, he'.map (G v)⟩
    have := congrArg (SSet.mapπ₀ ((G v).app (op ⦋1⦌))) he
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
    exact this
  let side : Fin 2 → ((Y.invertibleEdges : SSet.{u}) ⟶ (X.invertibleEdges : SSet.{u})) :=
    fun v ↦ componentsLift _ _ (hK v)
  have hside : ∀ v, side v ≫ ι = Y.invertibleEdges.ι ≫ (G v).app (op ⦋1⦌) :=
    fun v ↦ componentsLift_ι _ _ _
  let KL : (Y.invertibleEdges : SSet.{u}) ⟶ TL :=
    pullback.lift (Y.invertibleEdges.ι ≫ A) (side 1) (by rw [Category.assoc, hA, hside])
  let KR : (Y.invertibleEdges : SSet.{u}) ⟶ TR :=
    pullback.lift (Y.invertibleEdges.ι ≫ B) (side 0) (by rw [Category.assoc, hB, hside])
  let K : (Y.invertibleEdges : SSet.{u}) ⟶ pullback dL dR := pullback.lift KL KR (by
    simp only [KL, KR, dL, dR, pullback.lift_fst_assoc, Category.assoc, pbQ.w])
  have hJι : Jf ≫ Y.invertibleEdges.ι = j := componentsLift_ι _ _ _
  have hKJ : K ≫ Jf = 𝟙 _ := by
    rw [← cancel_mono Y.invertibleEdges.ι, Category.assoc, hJι, Category.id_comp]
    refine pbQ.hom_ext ?_ ?_
    · simp only [K, KL, j, Category.assoc, pbQ.lift_fst, pullback.lift_fst_assoc,
        pullback.lift_fst]
    · simp only [K, KR, j, Category.assoc, pbQ.lift_snd, pullback.lift_snd_assoc,
        pullback.lift_fst]
  have hJK : Jf ≫ K = 𝟙 _ := by
    have mL : Mono (pullback.fst (X.face₂ 2) ι) := inferInstance
    have mR : Mono (pullback.fst (X.face₂ 0) ι) := inferInstance
    refine pullback.hom_ext ?_ ?_
    · rw [← cancel_mono (pullback.fst (X.face₂ 2) ι)]
      simp only [K, KL, Category.assoc, pullback.lift_fst,
        Category.id_comp, reassoc_of% hJι, j, pbQ.lift_fst]
    · rw [← cancel_mono (pullback.fst (X.face₂ 0) ι)]
      simp only [K, KR, Category.assoc, pullback.lift_snd_assoc, pullback.lift_fst,
        Category.id_comp, reassoc_of% hJι, j, pbQ.lift_snd]
  have : IsIso Jf := ⟨K, hJK, hKJ⟩
  have key : Y.toInvertibleEdges = (w.hom ≫ sT) ≫ Jf := by
    rw [← cancel_mono Y.invertibleEdges.ι, Category.assoc, Category.assoc, hJι, hj]
    exact SSet.Subcomplex.lift_ι _ _
  rw [key]
  exact ((IsWeakEquivalence.of_isIso w.hom).comp hsT).comp (IsWeakEquivalence.of_isIso Jf)

/-- The power of a complete Segal space by the interval is complete. -/
theorem isWeakEquivalence_toInvertibleEdges_power_interval :
    IsWeakEquivalence (X.power (Δ[1] : SSet.{u})).toInvertibleEdges := by
  let e₁ := (evalStd ⦋1⦌ (X.power (Δ[1] : SSet.{u}))).symm ≪≫
    powerIso (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj ⦋1⦌) X
  have pbQ : IsPullback
      (squarePart X (lift (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))
        (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))))
      (squarePart X (lift (SSet.stdSimplex.map (SimplexCategory.σ (1 : Fin 2)))
        (SSet.stdSimplex.map (SimplexCategory.σ (0 : Fin 2)))))
      (X.face₂ 1) (X.face₂ 1) :=
    (mapSpace.isPullback_precomp (isPushout_discreteSpaceMap isPushout_squareTriangles) X).of_iso
      e₁.symm (evalStd ⦋2⦌ X) (evalStd ⦋2⦌ X) (evalStd ⦋1⦌ X)
      (by simp [e₁, squarePart]) (by simp [e₁, squarePart])
      (evalStd_naturality (SimplexCategory.δ (1 : Fin 3)) X)
      (evalStd_naturality (SimplexCategory.δ (1 : Fin 3)) X)
  refine hF.isWeakEquivalence_toInvertibleEdges_of_squares hX pbQ
    (fun i ↦ powerEval (SSet.stdSimplex.map (SimplexCategory.δ i)) X) (squarePart_face ?_)
    (squarePart_face ?_) (powerIntervalVertices X)
    (deg₀_squarePart (CartesianMonoidalCategory.lift_fst _ _))
    (deg₀_squarePart (CartesianMonoidalCategory.lift_fst _ _)) <;>
  refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_ <;>
    refine SSet.yonedaEquiv.injective (SSet.stdSimplex.objEquiv.injective ?_) <;>
    ext k <;> fin_cases k <;> rfl

/-- In a complete Segal space restriction along the product of a simplex with the first vertex
of the walking chain is a trivial fibration. -/
theorem restrictionEquivalences_vertex_tensor (m : ℕ) :
    X.restrictionEquivalences ((Δ[m] : SSet.{u}) ◁ invertibleChainVertex) := by
  let v := invertibleChainVertex
  have hS := hX.toIsSegalSpace
  let F := powerEval v X
  have iff : ∀ a : ℕ, IsWeakEquivalence (F.app (op ⦋a⦌)) ↔
      X.restrictionEquivalences ((Δ[a] : SSet.{u}) ◁ v) := fun a ↦
    hF.isWeakEquivalence_powerEval_app_iff v ⦋a⦌
  have h₀ : X.restrictionEquivalences ((Δ[0] : SSet.{u}) ◁ v) :=
    (restrictionEquivalences_point_tensor_iff v).2 ((hF.restrictionEquivalences_iff v).2
      ((hF.isWeakEquivalence_toInvertibleEdges_iff hS).1 hX.complete))
  have h₁ : X.restrictionEquivalences ((Δ[1] : SSet.{u}) ◁ v) := by
    refine (restrictionEquivalences_power_iff v).1
      (((hF.power _).restrictionEquivalences_iff v).2 ?_)
    exact ((hF.power _).isWeakEquivalence_toInvertibleEdges_iff (hF.isSegalSpace_power hS _)).1
      (hF.isWeakEquivalence_toInvertibleEdges_power_interval hX)
  exact (iff m).1 ((hF.power _).isWeakEquivalence_app_of_segal F (hF.isSegalSpace_power hS _) hF
    hS ((iff 0).2 h₀) ((iff 1).2 h₁) m)

end IsDiscretelyFibrant

end Canon.SimplicialSpace
