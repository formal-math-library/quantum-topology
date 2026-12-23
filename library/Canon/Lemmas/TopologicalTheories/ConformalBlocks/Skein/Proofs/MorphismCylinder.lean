/-
Cobordisms of morphisms of labelled marked surfaces and their composites.
-/
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.MarkRays
import Canon.DefectTQFT.Proofs.RT.MappingCylinder.Rays
import Canon.DGGPR.Proofs.StateSpace.Cylinder.Retarget
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Readout.Weight
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Skein.RealSpan

/-!
# The cobordisms of morphisms of labelled marked surfaces

A diffeomorphism of labelled marked surfaces carries the decorations up to positive factors of
the framings.  So each morphism `(f, s)` has a mapping cylinder of weight `-s`, all of these have
one linear map in a graph functor, and the composite of two of them is that of the composite
morphism: the Maslov index of the gluing is the correction of the composition.

## Main results

* `DefectTQFT.MappingCylinder.exists_cylinder_of_preserves`: existence of cylinders.
* `DefectTQFT.MappingCylinder.isDiffeomorphic_of_isGluing`,
  `DefectTQFT.MappingCylinder.map_comp_eq_map_of_weight_eq`: composites of cylinders of any
  weights, with framings carried up to positive factors.
* `FarTopology.ConformalBlocks.isMorphismCobordism_of_isGluing`: the cobordisms of two morphisms
  glue to one of the composite.
* `FarTopology.ConformalBlocks.exists_isMorphismCobordism`,
  `FarTopology.ConformalBlocks.map_eq_of_isMorphismCobordism`,
  `FarTopology.ConformalBlocks.map_comp_of_isMorphismCobordism`,
  `FarTopology.ConformalBlocks.map_eq_id_of_isMorphismCobordism`.
-/

open AlgebraicTopology BordismB BordismB.MarkedSurface CategoryTheory DGGPR MonoidalCategory Set
open DefectTQFT.MappingCylinder
open scoped Manifold ContDiff

noncomputable section

universe w v u

namespace DefectTQFT.MappingCylinder

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε) {R S T : DecoratedSurface C}

/-- **Cylinders exist** for diffeomorphisms which carry orientation and framings up to positive
factors, whatever the Lagrangian subspaces. -/
theorem exists_cylinder_of_preserves (f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier)
    (hf : S.surface.orientation.Preserves T.surface.orientation f)
    (hr : SameRays (MarkedPoint.map f '' S.marks) T.marks) :
    ∃ A : DecoratedCobordism S T, A.IsMappingCylinder f := by
  obtain ⟨A, hA⟩ := exists_cylinder (S := S) (T := rayTarget T f) f hf rfl
  exact ⟨readRays hr A, isMappingCylinder_reframeOut (T := rayTarget T f) T.finite_marks T.injOn_pt
    hr hA⟩

/-- **Gluings of cylinders.**  For diffeomorphisms which carry framings up to positive factors, the
cylinders with weights `a` and `b` glue to one with weight `a + b` minus the Maslov index of the
carried, the middle and the pulled back Lagrangian subspace. -/
theorem isDiffeomorphic_of_isGluing
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    {A : DecoratedCobordism R S} {B : DecoratedCobordism S T} {X Y : DecoratedCobordism R T}
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder h)
    (hY : (reweight Y 0).IsMappingCylinder (f.trans h))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hw : Y.weight = A.weight + B.weight - β.maslovIndexB
      (R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S.lagrangian
      (T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩)))
    (hX : A.IsGluing B X) : X.IsDiffeomorphic Y := by
  obtain ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, γ, hγ, hwX⟩ := id hX
  let X₀ := reweight X (X.weight - A.weight - B.weight)
  have hX₀ : (reweight A 0).IsGluing (reweight B 0) X₀ := ⟨j₁, j₂, hg, hsupp, hfig₁, hfig₂, γ, hγ,
    by
      show X.weight - A.weight - B.weight = 0 + 0 - _
      rw [hwX]
      simp only [reweight]
      ring⟩
  have hX₀w := cylinder_gluing_weight hA hB hX₀
  rw [S.toExtendedSurface.isIntersectionForm_intersectionForm.eq hβ] at hX₀w
  have hwXY : X.weight = Y.weight := by
    rw [hw]
    have e : X₀.weight = X.weight - A.weight - B.weight := rfl
    omega
  -- the same data between the surfaces with the carried marked points
  have rA := sameRays_of_isMappingCylinder hA
  have rY := sameRays_of_isMappingCylinder hY
  let S₁ := rayTarget S f
  let T₁ := rayTarget T (f.trans h)
  let A₁ : DecoratedCobordism R S₁ :=
    reframeOut (reweight A 0) S₁.finite_marks S₁.injOn_pt rA.symm
  let B₁ : DecoratedCobordism S₁ T₁ :=
    reframeOut (reframeIn (reweight B 0) S₁.finite_marks S₁.injOn_pt rA.symm) T₁.finite_marks
      T₁.injOn_pt rY.symm
  let X₁ : DecoratedCobordism R T₁ := reframeOut X₀ T₁.finite_marks T₁.injOn_pt rY.symm
  let Y₁ : DecoratedCobordism R T₁ :=
    reframeOut (reweight Y 0) T₁.finite_marks T₁.injOn_pt rY.symm
  have fA : A₁.graph.figure = A.graph.figure :=
    figure_reframeOut (T := S) (reweight A 0) S₁.finite_marks S₁.injOn_pt rA.symm
  have fB : B₁.graph.figure = B.graph.figure :=
    (figure_reframeOut (T := T) _ T₁.finite_marks T₁.injOn_pt rY.symm).trans
      (figure_reframeIn (reweight B 0) S₁.finite_marks S₁.injOn_pt rA.symm)
  have fX : X₁.graph.figure = X.graph.figure :=
    figure_reframeOut (T := T) X₀ T₁.finite_marks T₁.injOn_pt rY.symm
  have fY : Y₁.graph.figure = Y.graph.figure :=
    figure_reframeOut (T := T) (reweight Y 0) T₁.finite_marks T₁.injOn_pt rY.symm
  have sA : A₁.graph.support = A.graph.support :=
    support_reframeOut (T := S) (reweight A 0) S₁.finite_marks S₁.injOn_pt rA.symm
  have sB : B₁.graph.support = B.graph.support :=
    (support_reframeOut (T := T) _ T₁.finite_marks T₁.injOn_pt rY.symm).trans
      (support_reframeIn (reweight B 0) S₁.finite_marks S₁.injOn_pt rA.symm)
  have sX : X₁.graph.support = X.graph.support :=
    support_reframeOut (T := T) X₀ T₁.finite_marks T₁.injOn_pt rY.symm
  have hA₁ : DecoratedCobordism.IsMappingCylinder (S' := S₁) f A₁ :=
    isMappingCylinder_reframeOut (T := S) S₁.finite_marks S₁.injOn_pt rA.symm hA
  have hY₁ : DecoratedCobordism.IsMappingCylinder (S' := T₁) (f.trans h) Y₁ :=
    isMappingCylinder_reframeOut (T := T) T₁.finite_marks T₁.injOn_pt rY.symm hY
  have hB₁ : DecoratedCobordism.IsMappingCylinder (S := S₁) (S' := T₁) h B₁ := by
    obtain ⟨χ, hχ, hfig, -⟩ := hB
    refine ⟨χ, hχ, ?_, rfl⟩
    refine fB.trans (hfig.trans ?_)
    exact (verticalFigure_withMarks (T := T) T₁.finite_marks T₁.injOn_pt rY.symm _).symm
  have hX₁ : A₁.IsGluing B₁ X₁ := by
    refine ⟨j₁, j₂, hg, ?_, ?_, ?_, γ, hγ, ?_⟩
    · rw [sX, sA, sB]
      exact hsupp
    · rw [fX, fA, fB]
      exact hfig₁
    · rw [fX, fA, fB]
      exact hfig₂
    · obtain ⟨-, -, -, -, -, -, γ', hγ', h0⟩ := hX₀
      obtain rfl : γ' = γ := ClosedOrientedManifold.IsCupPairing.eq (k := 1) hγ' hγ
      exact h0
  have hmh : MarkedPoint.map h '' S₁.marks = T₁.marks := by
    show MarkedPoint.map h '' (MarkedPoint.map f '' R.marks) = MarkedPoint.map _ '' R.marks
    rw [image_image]
    simp_rw [MarkedPoint.map_trans]
  obtain ⟨χ, hχ, hfig, -⟩ := gluing_cylinder (S := S₁) (T := T₁) hf hh rfl hmh hA₁ hB₁ hX₁ hY₁
  refine ⟨χ, hχ, ?_, hwXY⟩
  have hfig' : X₁.graph.figure.map χ = Y₁.graph.figure := hfig
  rwa [fX, fY] at hfig'

include hZ

/-- Cylinders of one diffeomorphism with one weight have one map. -/
theorem map_eq_map_of_weight_eq {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    {A B : DecoratedCobordism S T} (hA : (reweight A 0).IsMappingCylinder f)
    (hB : (reweight B 0).IsMappingCylinder f) (hw : A.weight = B.weight) : map A = map B := by
  obtain ⟨ψ, hψ, hfig, -⟩ := hA.isDiffeomorphic hB
  exact hZ.map_congr A B ⟨ψ, hψ, hfig, hw⟩

/-- **Composites of cylinders.**  For diffeomorphisms which carry framings up to positive
factors, the cylinders with weights `a` and `b` compose to the one with weight `a + b` minus the
Maslov index of the carried, the middle and the pulled back Lagrangian subspace. -/
theorem map_comp_eq_map_of_weight_eq
    {f : R.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {h : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ T.surface.carrier}
    (hf : R.surface.orientation.Preserves S.surface.orientation f)
    (hh : S.surface.orientation.Preserves T.surface.orientation h)
    {A : DecoratedCobordism R S} {B : DecoratedCobordism S T} {Y : DecoratedCobordism R T}
    (hA : (reweight A 0).IsMappingCylinder f) (hB : (reweight B 0).IsMappingCylinder h)
    (hY : (reweight Y 0).IsMappingCylinder (f.trans h))
    {β : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.surface.carrier ℝ 1)}
    (hβ : S.surface.IsCupPairing (p := 1) (q := 1) ℝ β)
    (hw : Y.weight = A.weight + B.weight - β.maslovIndexB
      (R.lagrangian.comap (singularCohomologyB.map ℝ ℝ 1 ⟨f, f.continuous⟩)) S.lagrangian
      (T.lagrangian.map (singularCohomologyB.map ℝ ℝ 1 ⟨h, h.continuous⟩))) :
    map A ≫ map B = map Y := by
  obtain ⟨X, hX⟩ := DecoratedCobordism.exists_isGluing A B
  rw [← hZ.map_comp A B X hX]
  exact hZ.map_congr X Y (isDiffeomorphic_of_isGluing hf hh hA hB hY hβ hw hX)

end DefectTQFT.MappingCylinder

namespace FarTopology.ConformalBlocks

variable {C : Type u} {Λ : Type} {δ : ∀ S, SurfaceDecoration S} {col : Λ → C}

/-- Two vectors at one point which span one ray differ by a positive factor. -/
theorem exists_pos_smul_of_ray_eq {v w : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) (hw : w ≠ 0)
    (h : rayOfNeZero ℝ v hv = rayOfNeZero ℝ w hw) : ∃ c : ℝ, 0 < c ∧ v = c • w :=
  ((ray_eq_iff hv hw).1 h).exists_pos_right hv hw

variable {X Y : Labeled Λ}

/-- A diffeomorphism which carries labels carries the marked points of the decorated surfaces up
to positive factors of the framings. -/
theorem sameRays_decorationOf [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]
    (h : Morphism.MarkedDiffeo X.toMarkedSurface Y.toMarkedSurface)
    (hl : ∀ p : X.toMarkedSurface.points,
      Y.label ⟨h.1 p, (h.2.apply_mem_points_iff p).2 p.2⟩ = X.label p) :
    SameRays (MarkedPoint.map h.1 '' (decorationOf δ col X).marks)
      (decorationOf δ col Y).marks := by
  have key : ∀ p : X.toMarkedSurface.points, ∃ c : ℝ, 0 < c ∧
      ((δ Y.toMarkedSurface ⟨h.1 p, (h.2.apply_mem_points_iff p).2 p.2⟩).1 :
          EuclideanSpace ℝ (Fin 2)) =
        c • mfderiv (𝓡 2) (𝓡 2) h.1 p (δ X.toMarkedSurface p).1 := fun p => by
    obtain ⟨hv, hray⟩ := (δ X.toMarkedSurface p).2
    obtain ⟨hy, e⟩ := h.2.ray_eq p
    obtain ⟨hw, hray'⟩ := (δ Y.toMarkedSurface ⟨h.1 p, hy⟩).2
    rw [← hray, ← hray', Module.Ray.map_apply] at e
    exact exists_pos_smul_of_ray_eq hw _ e
  refine ⟨?_, ?_⟩
  · rintro _ ⟨_, ⟨p, -, rfl⟩, rfl⟩
    obtain ⟨c, hc, e⟩ := key p
    set q : Y.toMarkedSurface.points := ⟨h.1 p, (h.2.apply_mem_points_iff p).2 p.2⟩
    exact ⟨(δ Y.toMarkedSurface).mark (fun p => col (Y.label p)) q, ⟨q, mem_univ q, rfl⟩, rfl,
      rfl, congrArg col (hl p), c, hc, e⟩
  · rintro _ ⟨⟨y, hy⟩, -, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (Set.ext_iff.1 h.2.2.1 y).2 hy
    obtain ⟨c, hc, e⟩ := key ⟨x, hx⟩
    exact ⟨MarkedPoint.map h.1 ((δ X.toMarkedSurface).mark (fun p => col (X.label p)) ⟨x, hx⟩),
      ⟨_, ⟨⟨x, hx⟩, mem_univ _, rfl⟩, rfl⟩, rfl, rfl,
      (congrArg col (hl ⟨x, hx⟩)).symm, c⁻¹, inv_pos.2 hc,
      (inv_smul_smul₀ hc.ne' _).symm.trans (congrArg (c⁻¹ • ·) e.symm)⟩

variable [Category.{0} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Every morphism has a cobordism**: a mapping cylinder with the weight `-s`. -/
theorem exists_isMorphismCobordism (f : X ⟶ Y) :
    ∃ M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y),
      IsMorphismCobordism δ col f M := by
  obtain ⟨h, hh⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  have hr := sameRays_decorationOf (δ := δ) (col := col) h (f.preservesLabels h hh)
  obtain ⟨A, hA⟩ := exists_cylinder_of_preserves (S := decorationOf δ col X)
    (T := decorationOf δ col Y) h.1 h.2.1 hr
  obtain ⟨ψ, hψ, hfig, -⟩ := hA
  exact ⟨reweight A (-f.toMorphism.weight), rfl, h, hh, ψ, hψ, hfig, rfl⟩

/-- **Composites**: the cobordisms of two morphisms glue to a cobordism of the composite. -/
theorem isMorphismCobordism_of_isGluing {Z : Labeled Λ} {f : X ⟶ Y} {g : Y ⟶ Z}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ col Z)}
    {W : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Z)}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    (hW : M.IsGluing N W) : IsMorphismCobordism δ col (f ≫ g) W := by
  obtain ⟨P, hwP, h'', hh'', hcylP⟩ := exists_isMorphismCobordism (δ := δ) (col := col) (f ≫ g)
  obtain ⟨hwM, h, hh, hcylM⟩ := hM
  obtain ⟨hwN, h', hh', hcylN⟩ := hN
  have hcomp : (f ≫ g).toMorphism =
      Morphism.comp ⟨Quot.mk _ h', g.toMorphism.weight⟩ ⟨Quot.mk _ h, f.toMorphism.weight⟩ := by
    rw [hh, hh']
    rfl
  have hcl : Quot.mk _ h'' = Quot.mk (Morphism.Isotopic) (h.trans h') :=
    hh''.trans (congrArg Morphism.isotopyClass hcomp)
  obtain ⟨β, hβ⟩ := exists_isCupPairing_real_one Y.toMarkedSurface.surface
  have hWP : W.IsDiffeomorphic P := by
    refine isDiffeomorphic_of_isGluing h.2.1 h'.2.1 hcylM hcylN
      (Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 hcl) hcylP) hβ ?_ hW
    rw [hwP, hwM, hwN, hcomp, comp_weight_eq_add_maslovIndexB h h' _ _ hβ]
    show _ = _ - β.maslovIndexB
      ((Submodule.span ℝ (intClassMap X.toMarkedSurface.surface.carrier 1 ''
        X.toMarkedSurface.lagrangian)).comap _) _ _
    ring!
  obtain ⟨-, -, -, hw⟩ := id hWP
  exact ⟨hw.trans hwP, h'', hh'', hcylP.of_isDiffeomorphic (hWP.withWeight 0).symm⟩

variable {k : Type w} [Field k] {obj : DecoratedSurface C → ModuleCat.{w} k}
  {map : ∀ {S T : DecoratedSurface C}, DecoratedCobordism S T → (obj S ⟶ obj T)}
  {μ : ∀ S T : DecoratedSurface C, obj S ⊗ obj T ≅ obj (S.sum T)}
  {ε : 𝟙_ (ModuleCat.{w} k) ≅ obj DecoratedSurface.empty}
  (hZ : IsGraphFunctor obj map μ ε)

include hZ

/-- **The map of the cobordism of a morphism does not depend on the representative.** -/
theorem map_eq_of_isMorphismCobordism {f : X ⟶ Y}
    {M M' : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    (hM : IsMorphismCobordism δ col f M) (hM' : IsMorphismCobordism δ col f M') :
    map M = map M' := by
  obtain ⟨hw, h, hh, hcyl⟩ := hM
  obtain ⟨hw', h', hh', hcyl'⟩ := hM'
  exact map_eq_map_of_weight_eq hZ
    (Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1 (hh.trans hh'.symm)) hcyl)
    hcyl' (hw.trans hw'.symm)

/-- The cobordism of an identity morphism acts as the identity. -/
theorem map_eq_id_of_isMorphismCobordism
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col X)}
    (hM : IsMorphismCobordism δ col (𝟙 X) M) : map M = 𝟙 (obj (decorationOf δ col X)) := by
  obtain ⟨hw, h, hh, hcyl⟩ := hM
  have hw0 : M.weight = 0 := hw.trans neg_zero
  have hI := Skein.isMappingCylinder_of_isotopic (Morphism.mk_eq_mk_iff.1
    (show Quot.mk Morphism.Isotopic h =
      Quot.mk _ ⟨Diffeomorph.refl _ _ _, Morphism.isMarkedDiffeo_refl X.toMarkedSurface⟩ from hh))
    hcyl
  obtain ⟨ψ, hψ, hfig, -⟩ := hI
  exact hZ.map_id _ M ⟨ψ, hψ, hfig, hw0⟩

/-- **Composites**: the cobordisms of two morphisms compose to that of the composite morphism. -/
theorem map_comp_of_isMorphismCobordism {Z : Labeled Λ} {f : X ⟶ Y} {g : Y ⟶ Z}
    {M : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Y)}
    {N : DecoratedCobordism (decorationOf δ col Y) (decorationOf δ col Z)}
    {P : DecoratedCobordism (decorationOf δ col X) (decorationOf δ col Z)}
    (hM : IsMorphismCobordism δ col f M) (hN : IsMorphismCobordism δ col g N)
    (hP : IsMorphismCobordism δ col (f ≫ g) P) : map M ≫ map N = map P := by
  obtain ⟨W, hW⟩ := DecoratedCobordism.exists_isGluing M N
  rw [← hZ.map_comp M N W hW]
  exact map_eq_of_isMorphismCobordism hZ (isMorphismCobordism_of_isGluing hM hN hW) hP

end FarTopology.ConformalBlocks

end
