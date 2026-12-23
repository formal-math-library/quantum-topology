/-
The Segal condition for families of singular manifolds.
-/
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CylinderNerve
import Canon.Lemmas.InfinityCat.PiLift
import Canon.Lemmas.Topology.Conical.FamilyFibre

/-!
# The Segal condition for families of singular manifolds

For every `m` the fibre of the families of singular manifolds over the pointed set `⟨m⟩` is the
`m`-fold product of the fibre over `⟨1⟩`, by the functors that take the members, and these are
associated to the edges `ρ^i`.  So the families are a symmetric monoidal ∞-category when their
mapping spaces are Kan complexes and disjointly embedded families assemble.

## Main results

* `Topology.SnglrFam.segal_proj`
* `Topology.SnglrFam.isSymmetricMonoidal_proj`
-/

open CategoryTheory Opposite Simplicial SimplicialCategory SSet Set InfinityCat
open MonoidalCategory CartesianMonoidalCategory

noncomputable section

namespace Topology.SnglrFam

/-- The monotone map to `{0, 1}` that a simplex of `Δ[1]` is. -/
def coord {d : SimplexCategoryᵒᵖ} (t : (Δ[1] : SSet.{1}).obj d) :
    ULift.{0} (Fin (d.unop.len + 1)) →o Fin 2 :=
  (SSet.stdSimplex.objEquiv t).toOrderHom.comp ⟨ULift.down, fun _ _ h => h⟩

/-- The transformation from the fibre over `⟨m⟩` to the members of index `i`. -/
def memberTransformation (m : ℕ) (i : Fin m) :
    (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) ⊗ Δ[1] ⟶ snglrTensorNerve where
  app d := ↾fun x => (cylData (isOverPt_of_mem x.1.2) i (coord x.2)).functor
  naturality d d' θ := by
    ext x
    exact (CoherentNerve.RetractData.functor_comap
      (cylData (isOverPt_of_mem x.1.2) i (coord x.2)) θ.unop.toOrderHom.uliftMap).symm

theorem ι₀_comp_memberTransformation (m : ℕ) (i : Fin m) :
    SSet.ι₀ ≫ memberTransformation m i = (fibre snglrTensorNerve.proj (NFin.pt.{1} m)).ι := by
  ext d x
  exact cylData_functor_zero (isOverPt_of_mem x.2) i

theorem ι₁_comp_memberTransformation_app (m : ℕ) (i : Fin m) {d : SimplexCategoryᵒᵖ}
    (x : (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}).obj d) :
    (SSet.ι₁ ≫ memberTransformation m i).app d x = memberSimplex (isOverPt_of_mem x.2) i :=
  rfl

/-- On a functor from two vertices the conjugate is the edge of the morphism followed by the
morphism to the member of the target. -/
theorem cylData_functor_eq_ofOrderFunctor {m : ℕ}
    {σ : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 2))) SnglrFam}
    (hσ : IsOverPt m σ) (i : Fin m) :
    (cylData hσ i ⟨ULift.down, fun _ _ h => h⟩).functor =
      CoherentNerve.ofOrderFunctor (CoherentNerve.down.{0} 1 ⋙ ComposableArrows.mk₁
        ((CoherentNerve.underlying σ).map
            (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
          memberHom (σ.obj ⟨⟨1⟩⟩) (Fin.cast (hσ.card ⟨1⟩).symm i))) := by
  have key : (CoherentNerve.underlying (cylData hσ i ⟨ULift.down, fun _ _ h => h⟩).functor).map
      (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) =
        (CoherentNerve.underlying σ).map
            (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
          memberHom (σ.obj ⟨⟨1⟩⟩) (Fin.cast (hσ.card ⟨1⟩).symm i) := by
    rw [CoherentNerve.RetractData.underlying_functor_map]
    exact Category.id_comp _
  exact (CoherentNerve.eq_ofOrderFunctor_mk₁ _).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{0} 1 ⋙ ComposableArrows.mk₁ f)) key)

/-- The component at a family is the edge of the morphism to its member. -/
theorem memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) _⦋0⦌) :
    SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformation m i) =
      (CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (memberHom (k.1.obj ⟨⟨0⟩⟩)
          (Fin.cast ((isOverPt_of_mem k.2).card ⟨0⟩).symm i))) := by
  have hS := isOverPt_of_mem k.2
  let S : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 1))) SnglrFam := k.1
  have h2 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) = 𝟙 (S.obj ⟨⟨0⟩⟩) := by
    rw [CoherentNerve.underlying_comp_map, CoherentNerve.underlying_functor_map_edgePath]
    exact (congrArg (CoherentNerve.underlying S).map (CoherentNerve.edgePath_self _ _)).trans
      ((CoherentNerve.underlying S).map_id _)
  have h3 : (CoherentNerve.underlying ((SimplicialThickening.functor
      (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap).comp SSet S)).map
        (CoherentNerve.edgePath ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2))) ≫
      memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) =
      memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i) :=
    (congrArg (fun g => g ≫ memberHom (S.obj ⟨⟨0⟩⟩) (Fin.cast (hS.card ⟨0⟩).symm i)) h2).trans
      (Category.id_comp _)
  exact (cylData_functor_eq_ofOrderFunctor
      (IsOverPt.comap (σ := S) hS (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).toOrderHom.uliftMap) i).trans
    (congrArg (fun f => CoherentNerve.ofOrderFunctor
      (CoherentNerve.down.{0} 1 ⋙ ComposableArrows.mk₁ f)) h3)

/-- The morphism to a member lies over `ρ^i`. -/
theorem proj_app_memberHom (x : SnglrFam) {m : ℕ} (h : x.card = m) (i : Fin m) :
    snglrTensorNerve.proj.app (op ⦋1⦌) ((CoherentNerve.ofNerve SnglrFam).app (op ⦋1⦌)
        (ComposableArrows.mk₁ (memberHom x (Fin.cast h.symm i)))) = (NFin.rho.{1} m i).edge := by
  subst h
  exact CoherentNerve.toNerveApp_ofNerve_mk₁ isConstantOnEdges_indexFunctor
    (memberHom x (Fin.cast rfl i))

/-- The transformation lies over the edge `ρ^i`. -/
theorem memberTransformation_comp_proj (m : ℕ) (i : Fin m) :
    memberTransformation m i ≫ snglrTensorNerve.proj =
      snd _ _ ≫ SSet.yonedaEquiv.symm (NFin.rho.{1} m i).edge := by
  have : (NFin.{1}).IsStrictSegal := inferInstanceAs (nerve FinPtd.{1}).IsStrictSegal
  refine cylinder_hom_ext ?_ ?_ fun k => ?_
  · rw [← Category.assoc, ι₀_comp_memberTransformation, fibre_ι_comp, ι₀_snd_yonedaEquiv_symm,
      (NFin.rho m i).src_eq]
  · ext d x
    refine eq_of_mem_ofSimplex_vertex (NFin.pt 1) ?_ ?_
    · have h := ι₁_comp_memberTransformation_app m i x
      change snglrTensorNerve.proj.app d ((SSet.ι₁ ≫ memberTransformation m i).app d x) ∈ _
      rw [h]
      exact mem_of_isOverPt (isOverPt_memberSimplex _ i)
    · rw [ι₁_snd_yonedaEquiv_symm, (NFin.rho m i).tgt_eq]
      exact (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).2 ⟨SimplexCategory.const _ _ 0, rfl⟩
  · rw [← component_eq_app_σ, ← component_eq_app_σ, component_comp,
      memberTransformation_component, component_snd_yonedaEquiv_symm]
    exact proj_app_memberHom _ ((isOverPt_of_mem k.2).card ⟨0⟩) i

/-- The functor that takes the member of index `i`. -/
def memberFunctor (m : ℕ) (i : Fin m) :
    (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) ⟶
      fibre snglrTensorNerve.proj (NFin.pt 1) :=
  SSet.Subcomplex.lift (SSet.ι₁ ≫ memberTransformation m i) (range_le_fibre _ _ _ (by
    rw [Category.assoc, memberTransformation_comp_proj, ι₁_snd_yonedaEquiv_symm]
    exact congrArg SSet.const (NFin.rho.{1} m i).tgt_eq))

variable [∀ X Y : SnglrFam, KanComplex (sHom X Y)]

/-- The components are coCartesian. -/
theorem isCoCartesianEdge_memberTransformation_component (m : ℕ) (i : Fin m)
    (k : (fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) _⦋0⦌) :
    IsCoCartesianEdge snglrTensorNerve.proj
      (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ memberTransformation m i)) := by
  rw [memberTransformation_component]
  exact CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ indexFunctor
    isConstantOnEdges_indexFunctor snglrTensorNerve.proj (fun _ _ => rfl) _
    (isStrictlyCoCartesian_memberHom _ _)

/-- The Segal condition for families of singular manifolds. -/
theorem segal_proj (m : ℕ) :
    ∃ F : Fin m → ((fibre snglrTensorNerve.proj (NFin.pt.{1} m) : SSet.{1}) ⟶
        fibre snglrTensorNerve.proj (NFin.pt 1)),
      (∀ i, IsAssociatedFunctor snglrTensorNerve.proj (NFin.rho m i) (F i)) ∧
        IsEquivalence (Limits.Pi.lift F) := by
  have : Quasicategory snglrTensorNerve :=
    inferInstanceAs (Quasicategory (SimplicialNerve SnglrFam))
  have h1 : SSet.InnerFibration snglrTensorNerve.proj :=
    innerFibration_of_quasicategory_nerve (D := FinPtd.{1}) _
  have h2 : IsIso (Limits.Pi.lift (memberFunctor m)) := by
    refine isIso_pi_lift_of_bijective _ _ (fun d x y h => ?_) fun d z => ?_
    · refine Subtype.ext (eq_of_memberSimplex_eq (isOverPt_of_mem x.2) (isOverPt_of_mem y.2)
        fun i => ?_)
      exact congrArg Subtype.val (h i)
    · obtain ⟨σ, hσ, hτ⟩ := exists_memberSimplex_eq (fun i => (z i).1)
        (fun i => isOverPt_of_mem (z i).2)
      exact ⟨⟨σ, mem_of_isOverPt hσ⟩, fun i => Subtype.ext (hτ i)⟩
  exact ⟨memberFunctor m, fun i => ⟨memberTransformation m i,
    ⟨memberTransformation_comp_proj m i, isCoCartesianEdge_memberTransformation_component m i⟩,
    ι₀_comp_memberTransformation m i, rfl⟩, isEquivalence_of_isIso _⟩

/-- Families of singular manifolds are a symmetric monoidal ∞-category when their mapping
spaces are Kan complexes and disjointly embedded families assemble. -/
theorem isSymmetricMonoidal_proj (hcop : HasCopairs) :
    IsSymmetricMonoidal snglrTensorNerve.proj :=
  ⟨isCoCartesianFibration_proj hcop, segal_proj⟩

end Topology.SnglrFam
