/-
An annulus in a bordered surface with connected complement, and the bordered surface cut along it.
-/
import Mathlib.Geometry.Manifold.Instances.Icc
import Canon.Lemmas.Bordism.Collar
import Canon.Lemmas.Bordism.EndsEmbedding
import Canon.Lemmas.Bordism.TorusSum
import Canon.Lemmas.CGP.GluingExists.Seam
import Canon.Lemmas.Surface.AnnulusExtension
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.BordismModel
import Canon.Lemmas.Surface.BoundaryCount
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.StableMappingClass.SeparatingCurve.SeamAnnulus

/-!
# Non-separating annuli

The reversed pair of pants on a disc is an annulus; glued along both of its circles to a pair of
pants with `k` handles it gives a surface of type `(1 + k, 1, 0)`.  A diffeomorphism carries this
to any surface of that type, which is thereby the union of a closed annulus and a surface of type
`(k, 3, 0)`, meeting along the two ends of the annulus.

## Main results

* `StableMappingClass.exists_annulus_complement`: the annulus and its complement.
-/

open Set Function Topology CategoryTheory MonoidalCategory
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

open BordismB BordismB.ClosedOrientedManifold Surface

/-- An annulus with both circles outgoing and a pair of pants with `k` handles, of the right
types, whose gluing has type `(1 + k, 1, 0)`. -/
private theorem exists_pieces (k : ℕ) :
    ∃ (W₁ : BordismB (ClosedOrientedManifold.empty 1) (circle.sum circle))
      (W₂ : BordismB (circle.sum circle) circle),
      IsOfType W₁.carrier 0 2 0 ∧ IsOfType W₂.carrier k 3 0 ∧
      IsOfType (glue W₁ W₂).carrier (1 + k) 1 0 := by
  obtain ⟨W₁, h₁⟩ := Hom.exists_rep
    ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫
      (Hom.mk copants : circle ⟶ circle ⊗ circle) :
        𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle ⊗ circle)
  obtain ⟨W₂, h₂⟩ := Hom.exists_rep
    ((Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ handlePow k : circle ⊗ circle ⟶ circle)
  have hcc : Fintype.card (ConnectedComponents (circle.sum circle).carrier) = 2 :=
    (card_circles_tensorObj circle circle).trans (by rw [card_circles_circle])
  have c₁ := Hom.compCount_comp_eq_one compCount_mk_disc isInSurjective_mk_copants
  have c₂ := Hom.compCount_comp_eq_one compCount_mk_pants (isInSurjective_handlePow k)
  refine ⟨W₁, W₂, ?_, ?_, ?_⟩
  · refine isOfType_carrier_of_hom (m := 0) (n := 2) W₁ (by rw [h₁]; exact c₁) ?_
      card_circles_unit hcc
    have key := Hom.genusSum_comp (Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle)
      (Hom.mk copants : circle ⟶ circle ⊗ circle)
    rw [c₁, compCount_mk_disc, compCount_mk_copants, genusSum_mk_disc, genusSum_mk_copants,
      card_circles_circle] at key
    rw [h₁]
    omega
  · refine isOfType_carrier_of_hom (m := 2) (n := 1) W₂ (by rw [h₂]; exact c₂) ?_
      hcc card_circles_circle
    have key := Hom.genusSum_comp (Hom.mk pants : circle ⊗ circle ⟶ circle) (handlePow k)
    rw [c₂, compCount_mk_pants, compCount_handlePow, genusSum_mk_pants, genusSum_handlePow,
      card_circles_circle] at key
    rw [h₂]
    omega
  · have hX : (Hom.mk (glue W₁ W₂) : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) =
        (Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫ handlePow (1 + k) := by
      have e : (Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫
          handlePow (1 + k) = ((Hom.mk disc : 𝟙_ (BordismB.ClosedOrientedManifold 1) ⟶ circle) ≫
            (Hom.mk copants : circle ⟶ circle ⊗ circle)) ≫
            ((Hom.mk pants : circle ⊗ circle ⟶ circle) ≫ handlePow k) := by
        simp [handlePow_add, handlePow_succ, handlePow_zero, handle, Category.assoc]
      rw [e, ← h₁, ← h₂]
      exact (Hom.comp_eq_of_isComp
        ⟨W₁, W₂, _, _, _, rfl, rfl, rfl, isGluing_glue W₁ W₂⟩).symm
    exact isOfType_carrier_of_hom (m := 0) (n := 1) (glue W₁ W₂)
      (by rw [hX]; exact compCount_mk_disc_comp_handlePow _)
      (by rw [hX]; exact genusSum_mk_disc_comp_handlePow _) card_circles_unit card_circles_circle

/-- The cylinder over the circle has type `(0, 2, 0)`. -/
private theorem isOfType_cylinder_circle : IsOfType (cylinder circle).carrier 0 2 0 :=
  isOfType_carrier_of_hom (m := 1) (n := 1) (cylinder circle)
    ((Hom.compCount_id circle).trans card_circles_circle) (Hom.genusSum_id circle)
    card_circles_circle card_circles_circle

/-- A linear form on a line which takes the value one is bijective. -/
private theorem bijective_of_apply_eq_one (f : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
    {u : EuclideanSpace ℝ (Fin 1)} (hu : f u = 1) : Bijective f := by
  have hs : Surjective (f : EuclideanSpace ℝ (Fin 1) →ₗ[ℝ] ℝ) := fun c => ⟨c • u, by simp [hu]⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).2 hs, hs⟩

/-- The middle third of the annulus has invertible differential. -/
private theorem bijective_mfderiv_rescale_third (p : Circle × Icc (0 : ℝ) 1) :
    Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
      (AnnulusExtension.rescale (1 / 3) (1 / 3)) p) := by
  let V : Circle × Icc (0 : ℝ) 1 → Circle × ℝ := Prod.map id Subtype.val
  let A : Circle × ℝ → Circle × ℝ := fun q => (q.1, 1 / 3 + 1 / 3 * q.2)
  have hv : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) ∞ (Subtype.val : Icc (0 : ℝ) 1 → ℝ) :=
    contMDiff_subtype_coe_Icc
  have hV : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ V :=
    contMDiff_fst.prodMk (hv.comp contMDiff_snd)
  have hVb : ∀ q, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) V q) := by
    intro q
    have h1 : Bijective (mfderiv (𝓡 1) (𝓡 1) (id : Circle → Circle) q.1) := by
      rw [mfderiv_id]
      exact bijective_id
    have h2 : Bijective (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) q.2) :=
      bijective_of_apply_eq_one
        (mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) q.2)
        (mfderiv_subtype_coe_Icc_one q.2)
    change Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ))
      (Prod.map (id : Circle → Circle) (Subtype.val : Icc (0 : ℝ) 1 → ℝ)) q)
    rw [mfderiv_prodMap mdifferentiableAt_id (hv.mdifferentiable (by simp) q.2)]
    exact h1.prodMap h2
  have hA : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ A :=
    contMDiff_fst.prodMk ((contDiff_const.add (contDiff_const.mul contDiff_id)).contMDiff.comp
      contMDiff_snd)
  have hAb : ∀ q, Bijective (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) A q) := by
    intro q
    have hI : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : Circle × ℝ => (q.1, 3 * q.2 - 1)) :=
      contMDiff_fst.prodMk (((contDiff_const.mul contDiff_id).sub contDiff_const).contMDiff.comp
        contMDiff_snd)
    refine Manifold.bijective_mfderiv_of_inverse (hA.mdifferentiable (by simp) q)
      (hI.mdifferentiable (by simp) _) (Filter.Eventually.of_forall fun r => ?_)
      (Filter.Eventually.of_forall fun r => ?_)
    · exact Prod.ext rfl (by show 3 * (1 / 3 + 1 / 3 * r.2) - 1 = r.2; ring)
    · exact Prod.ext rfl (by show 1 / 3 + 1 / 3 * (3 * r.2 - 1) = r.2; ring)
  have hR := AnnulusExtension.contMDiff_rescale (α := 1 / 3) (β := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  have h : V ∘ AnnulusExtension.rescale (1 / 3) (1 / 3) = A ∘ V := funext fun q =>
    Prod.ext rfl (AnnulusExtension.coe_rescale_snd (by norm_num) (by norm_num) (by norm_num) q)
  have hd : (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) V
        (AnnulusExtension.rescale (1 / 3) (1 / 3) p)).comp
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1))
        (AnnulusExtension.rescale (1 / 3) (1 / 3)) p) =
      (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) A (V p)).comp
        (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) V p) := by
    rw [← mfderiv_comp p (hV.mdifferentiable (by simp) _) (hR.mdifferentiable (by simp) p),
      ← mfderiv_comp p (hA.mdifferentiable (by simp) _) (hV.mdifferentiable (by simp) p), h]
  refine ⟨fun v w hvw => ((hAb (V p)).comp (hVb p)).1 ?_, fun u => ?_⟩
  · exact (DFunLike.congr_fun hd v).symm.trans
      ((congrArg (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) V
        (AnnulusExtension.rescale (1 / 3) (1 / 3) p)) hvw).trans (DFunLike.congr_fun hd w))
  · obtain ⟨v, hv⟩ := ((hAb (V p)).comp (hVb p)).2
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ, ℝ)) V
        (AnnulusExtension.rescale (1 / 3) (1 / 3) p) u)
    exact ⟨v, (hVb _).1 ((DFunLike.congr_fun hd v).trans hv)⟩

/-- The height a third plus a third of a height of the unit interval lies in the interval. -/
theorem third_mem_Icc (t : Icc (0 : ℝ) 1) : 1 / 3 + (t : ℝ) / 3 ∈ Icc (0 : ℝ) 1 :=
  ⟨by linarith [t.2.1], by linarith [t.2.2]⟩

/-- **A non-separating annulus.**  A surface of type `(1 + k, 1, 0)` is the union of a closed
annulus in its interior and a surface of type `(k, 3, 0)`, which meet exactly in the two ends of
the annulus; the third boundary circle of the latter is the boundary of the surface, and the
middle third of the annulus is smoothly embedded. -/
theorem exists_annulus_complement {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {k : ℕ} (hS : IsOfType S (1 + k) 1 0) :
    ∃ (W : Type) (_ : TopologicalSpace W) (L : C(Circle × Icc (0 : ℝ) 1, S)) (j : C(W, S))
      (i1 i0 d : C(Circle, W)),
      IsOfType W k 3 0 ∧ Injective L ∧ Injective j ∧ range L ∪ range j = univ ∧
      (∀ p, L p ∈ range j ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) ∧
      (∀ z, j (i1 z) = L (z, ⊤) ∧ j (i0 z) = L (z, ⊥)) ∧
      Injective d ∧ range (j ∘ d) = (𝓡∂ 2).boundary S ∧
      Disjoint (range L) ((𝓡∂ 2).boundary S) ∧
      (∀ z, ¬ IsPlanarAt (i1 z) ∧ ¬ IsPlanarAt (i0 z) ∧ ¬ IsPlanarAt (d z)) ∧
      ∃ e : Circle × Icc (0 : ℝ) 1 → S,
        (∀ z t, e (z, t) = L (z, ⟨1 / 3 + (t : ℝ) / 3, third_mem_Icc t⟩)) ∧
        ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ e ∧
        ∀ p, Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) e p) := by
  obtain ⟨W₁, W₂, hW₁, hW₂, hX⟩ := exists_pieces k
  obtain ⟨Φ₁, -⟩ := exists_diffeomorph_of_isOfType_bordered (cylinder circle).orientation
    W₁.orientation isOfType_cylinder_circle hW₁
  obtain ⟨Φ, -⟩ := exists_diffeomorph_of_isOfType_bordered (glue W₁ W₂).orientation o hX hS
  have hg := isGluing_glue W₁ W₂
  let Ψ : (Circle × Icc (0 : ℝ) 1) ≃ₘ⟮(𝓡 1).prod (𝓡∂ 1), 𝓡∂ 2⟯ W₁.carrier :=
    (cylinderDiffeomorphSwap circle).symm.trans Φ₁
  have hΦb : ∀ x, Φ x ∈ (𝓡∂ 2).boundary S ↔ x ∈ (𝓡∂ 2).boundary (glue W₁ W₂).carrier := by
    intro x
    change (𝓡∂ 2).IsBoundaryPoint (Φ x) ↔ (𝓡∂ 2).IsBoundaryPoint x
    rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
      (Φ.isLocalDiffeomorph x).isInteriorPoint_iff (by simp)]
  have hseam : ∀ p, Ψ p ∈ W₁.outCollar '' {q | q.1.1 0 = 0} ↔
      (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
    intro p
    have h1 : Ψ p ∈ W₁.outCollar '' {q | q.1.1 0 = 0} ↔ Ψ p ∈ (𝓡∂ 2).boundary W₁.carrier := by
      rw [W₁.boundary_eq]
      exact ⟨Or.inr, fun h => h.elim (fun ⟨q, _, _⟩ => isEmptyElim q.2) id⟩
    have h2 : Ψ p ∈ (𝓡∂ 2).boundary W₁.carrier ↔
        p ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (Circle × Icc (0 : ℝ) 1) := by
      change (𝓡∂ 2).IsBoundaryPoint (Ψ p) ↔ ((𝓡 1).prod (𝓡∂ 1)).IsBoundaryPoint p
      rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint,
        (Ψ.isLocalDiffeomorph p).isInteriorPoint_iff (by simp)]
    rw [h1, h2, ModelWithCorners.boundary_of_boundaryless_left, boundary_Icc]
    exact ⟨fun ⟨_, h⟩ => h.imp (congrArg Subtype.val) (congrArg Subtype.val),
      fun h => ⟨trivial, h.imp (fun h => Subtype.ext h) fun h => Subtype.ext h⟩⟩
  let L : C(Circle × Icc (0 : ℝ) 1, S) :=
    ⟨fun p => Φ (glueInl W₁ W₂ (Ψ p)),
      Φ.continuous.comp (hg.continuous_left.comp Ψ.continuous)⟩
  let j : C(W₂.carrier, S) :=
    ⟨fun w => Φ (glueInr W₁ W₂ w), Φ.continuous.comp hg.continuous_right⟩
  have hLinj : Injective L := (Φ.injective.comp hg.injective_left).comp Ψ.injective
  have hjinj : Injective j := Φ.injective.comp hg.injective_right
  have hj : IsEmbedding j := (j.continuous.isClosedEmbedding hjinj).isEmbedding
  have hmeet : ∀ p, L p ∈ range j ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
    intro p
    rw [← hseam p]
    constructor
    · rintro ⟨w, hw⟩
      obtain ⟨y, hy, -⟩ := (hg.eq_iff _ w).1 (Φ.injective hw).symm
      exact (IsGluing.mem_outSeam_iff W₁ _).2 ⟨y, hy⟩
    · intro h
      obtain ⟨y, hy⟩ := (IsGluing.mem_outSeam_iff W₁ _).1 h
      exact ⟨W₂.inCollar (Manifold.halfLineMk 0, y),
        congrArg Φ ((hg.eq_iff _ _).2 ⟨y, hy, rfl⟩).symm⟩
  have hin : ∀ (w : W₂.carrier) p, j w = L p → w ∈ (𝓡∂ 2).boundary W₂.carrier := by
    intro w p h
    obtain ⟨y, -, rfl⟩ := (hg.eq_iff _ w).1 (Φ.injective h).symm
    rw [W₂.boundary_eq]
    exact Or.inl ((IsGluing.mem_inSeam_iff W₂ _).2 ⟨y, rfl⟩)
  have hend : ∀ t : Icc (0 : ℝ) 1, ((t : ℝ) = 0 ∨ (t : ℝ) = 1) →
      ∃ i : C(Circle, W₂.carrier), ∀ z, j (i z) = L (z, t) := by
    intro t ht
    refine ⟨⟨fun z => hj.toHomeomorph.symm ⟨L (z, t), (hmeet (z, t)).2 ht⟩,
      hj.toHomeomorph.symm.continuous.comp
        ((L.continuous.comp (Continuous.prodMk_left t)).subtype_mk _)⟩, fun z => ?_⟩
    exact congrArg Subtype.val (hj.toHomeomorph.apply_symm_apply _)
  obtain ⟨i1, hi1⟩ := hend ⊤ (Or.inr rfl)
  obtain ⟨i0, hi0⟩ := hend ⊥ (Or.inl rfl)
  let d : C(Circle, W₂.carrier) := W₂.outEnd
  have hd : ∀ z, d z ∈ W₂.outCollar '' {p | p.1.1 0 = 0} := fun z =>
    W₂.image_outCollar_zero.symm.subset ⟨z, rfl⟩
  have hdb : ∀ z, d z ∈ (𝓡∂ 2).boundary W₂.carrier := fun z =>
    W₂.boundary_eq.symm.subset (Or.inr (hd z))
  have hdout : ∀ z, d z ∉ W₂.inCollar '' {p | p.1.1 0 = 0} := fun z h =>
    Set.disjoint_left.1 W₂.disjoint_range (image_subset_range _ _ h)
      (image_subset_range _ _ (hd z))
  have hLoff : ∀ p, L p ∉ (𝓡∂ 2).boundary S := by
    intro p hp
    obtain ⟨hb, hn⟩ := (hg.left_mem_boundary_iff _).1 ((hΦb _).1 hp)
    rw [W₁.boundary_eq] at hb
    exact hb.elim (fun ⟨q, _, _⟩ => isEmptyElim q.2) hn
  have hR := AnnulusExtension.contMDiff_rescale (α := 1 / 3) (β := 1 / 3)
    (by norm_num) (by norm_num) (by norm_num)
  let e : Circle × Icc (0 : ℝ) 1 → S := L ∘ AnnulusExtension.rescale (1 / 3) (1 / 3)
  have hLsm : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2) ∞ L :=
    Φ.contMDiff.comp (hg.contMDiff_left.comp Ψ.contMDiff)
  refine ⟨W₂.carrier, inferInstance, L, j, i1, i0, d, hW₂, hLinj, hjinj, ?_, hmeet,
    fun z => ⟨hi1 z, hi0 z⟩, ?_, ?_, ?_, ?_, e, ?_, hLsm.comp hR, ?_⟩
  · refine eq_univ_of_forall fun x => ?_
    obtain ⟨y, rfl⟩ := Φ.surjective x
    rcases hg.range_union.symm.subset (mem_univ y) with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · obtain ⟨p, rfl⟩ := Ψ.surjective w
      exact Or.inl ⟨p, rfl⟩
    · exact Or.inr ⟨w, rfl⟩
  · exact W₂.isClosedEmbedding_outCollar_zero.injective
  · refine Subset.antisymm ?_ fun x hx => ?_
    · rintro _ ⟨z, rfl⟩
      exact (hΦb _).2 ((hg.right_mem_boundary_iff _).2 ⟨hdb z, hdout z⟩)
    · obtain ⟨y, rfl⟩ := Φ.surjective x
      rcases hg.range_union.symm.subset (mem_univ y) with ⟨w, rfl⟩ | ⟨w, rfl⟩
      · obtain ⟨p, rfl⟩ := Ψ.surjective w
        exact absurd hx (hLoff p)
      · obtain ⟨hb, hn⟩ := (hg.right_mem_boundary_iff w).1 ((hΦb _).1 hx)
        rw [W₂.boundary_eq] at hb
        obtain ⟨z, rfl⟩ := W₂.image_outCollar_zero.subset (hb.resolve_left hn)
        exact ⟨z, rfl⟩
  · exact Set.disjoint_left.2 fun x ⟨p, hp⟩ hx => hLoff p (hp ▸ hx)
  · exact fun z => ⟨not_isPlanarAt_of_mem_boundary (hin _ _ (hi1 z)),
      not_isPlanarAt_of_mem_boundary (hin _ _ (hi0 z)), not_isPlanarAt_of_mem_boundary (hdb z)⟩
  · intro z t
    refine congrArg L (Prod.ext rfl (Subtype.ext ?_))
    rw [AnnulusExtension.coe_rescale_snd (by norm_num) (by norm_num) (by norm_num)]
    show 1 / 3 + 1 / 3 * (t : ℝ) = 1 / 3 + (t : ℝ) / 3
    ring
  · intro p
    let r := AnnulusExtension.rescale (1 / 3) (1 / 3) p
    have hr : (r.2 : ℝ) = 1 / 3 + 1 / 3 * (p.2 : ℝ) :=
      AnnulusExtension.coe_rescale_snd (by norm_num) (by norm_num) (by norm_num) p
    have hns : Ψ r ∉ W₁.outCollar '' {q | q.1.1 0 = 0} := fun h => by
      rcases (hseam r).1 h with h | h <;> linarith [p.2.2.1, p.2.2.2]
    show Bijective (mfderiv ((𝓡 1).prod (𝓡∂ 1)) (𝓡∂ 2)
      (Φ ∘ (glueInl W₁ W₂ ∘ (Ψ ∘ AnnulusExtension.rescale (1 / 3) (1 / 3)))) p)
    rw [mfderiv_comp p (Φ.mdifferentiable (by simp) _)
        ((hg.contMDiff_left.comp (Ψ.contMDiff.comp hR)).mdifferentiable (by simp) p),
      mfderiv_comp p (hg.contMDiff_left.mdifferentiable (by simp) _)
        ((Ψ.contMDiff.comp hR).mdifferentiable (by simp) p),
      mfderiv_comp p (Ψ.mdifferentiable (by simp) _) (hR.mdifferentiable (by simp) p)]
    exact ((Φ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
      (((hg.isLocalDiffeomorphAt_left _ hns).bijective_mfderiv (by simp)).comp
        (((Ψ.isLocalDiffeomorph _).bijective_mfderiv (by simp)).comp
          (bijective_mfderiv_rescale_third p)))

end StableMappingClass
