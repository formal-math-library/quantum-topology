/-
A diffeomorphism of a sutured manifold between the surfaces of two balanced diagrams.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.Manifold.DiffeomorphOfInterior
import Canon.Lemmas.Manifold.EmbeddedFactor
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Lemmas.Sutured.DiagramCircles
import Canon.Lemmas.Sutured.DiagramOfField.Frames
import Canon.Lemmas.Sutured.DiagramOfField.SuturedFlow
import Canon.Lemmas.Sutured.GeneratorSpinc.Trajectory
import Canon.Lemmas.Sutured.LevelNearBoundary
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Diffeomorphisms between the surfaces of two balanced diagrams

A diffeomorphism `φ` of the manifold that carries the surface of the diagram `D` onto that of `D'`
is a diffeomorphism of the two surfaces.  It preserves their orientations when it preserves that
of the manifold, the part `R₋` of the boundary and the sutures: the height of `D'`
composed with `φ` increases along the field of `D` on the sutures, hence on the whole surface,
as every component of the surface reaches a suture.

## Main results

* `Sutured.BalancedDiagram.contMDiff_of_comp_inclusion`: smoothness of maps into the surface.
* `Sutured.BalancedDiagram.exists_surfaceDiffeomorph`: the diffeomorphism of the surfaces.
* `Sutured.BalancedDiagram.mfderiv_height_map_field_pos`: the height of the image diagram
  increases along the field.
* `Sutured.BalancedDiagram.det_mfderiv_pos_of_maps_diagram`: orientation.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Module

noncomputable section

namespace Sutured.BalancedDiagram

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- The model space. -/
private abbrev E3 : Type :=
  EuclideanSpace ℝ (Fin 3)

section Lift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X] [ChartedSpace H X]

/-- A map into the surface is smooth when it is smooth as a map into the manifold. -/
theorem contMDiff_of_comp_inclusion (D : BalancedDiagram γ) {f : X → D.Surface}
    (h : ContMDiff I (𝓡∂ 3) ∞ (D.inclusion ∘ f)) : ContMDiff I 𝓘(ℝ, ℂ) ∞ f := by
  obtain ⟨n, j, hj, hje, hjd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ 3) (M := M)
  have : T2Space D.Surface := D.isEmbedding.t2Space
  refine Manifold.contMDiff_of_comp_embedding (hj.comp D.contMDiff)
    (hje.isEmbedding.comp D.isEmbedding) (fun p => ?_) (hj.comp h)
  rw [mfderiv_comp p ((hj _).mdifferentiableAt (by simp))
    ((D.contMDiff p).mdifferentiableAt (by simp))]
  exact (hjd _).comp (D.injective_mfderiv p)

end Lift

/-- **The diffeomorphism of the surfaces** given by a diffeomorphism of the manifold that carries
one surface onto the other. -/
theorem exists_surfaceDiffeomorph (D D' : BalancedDiagram γ) (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hφ : φ '' range D.inclusion = range D'.inclusion) :
    ∃ e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface,
      ∀ z, D'.inclusion (e z) = φ (D.inclusion z) := by
  have h₁ : ∀ z, ∃ z', D'.inclusion z' = φ (D.inclusion z) := fun z =>
    hφ.subset (mem_image_of_mem φ (mem_range_self z))
  have h₂ : ∀ z', ∃ z, D.inclusion z = φ.symm (D'.inclusion z') := fun z' => by
    obtain ⟨_, ⟨z, rfl⟩, hz⟩ := hφ.ge (mem_range_self z')
    exact ⟨z, by rw [← hz, φ.symm_apply_apply]⟩
  choose e he using h₁
  choose e' he' using h₂
  refine ⟨{ toFun := e
            invFun := e'
            left_inv := fun z => D.isEmbedding.injective
              (by rw [he', he, φ.symm_apply_apply])
            right_inv := fun z => D'.isEmbedding.injective
              (by rw [he, he', φ.apply_symm_apply])
            contMDiff_toFun := D'.contMDiff_of_comp_inclusion ?_
            contMDiff_invFun := D.contMDiff_of_comp_inclusion ?_ }, he⟩
  · exact (φ.contMDiff.comp D.contMDiff).congr fun z => he z
  · exact (φ.symm.contMDiff.comp D'.contMDiff).congr fun z => he' z

variable (D : BalancedDiagram γ)

/-- The differential of the height vanishes on the vectors tangent to the surface. -/
theorem mfderiv_height_mfderiv_inclusion (z : D.Surface) (v : ℂ) :
    (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion z)
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z v)) = 0 := by
  have h0 : D.height ∘ D.inclusion = fun _ => (0 : ℝ) := funext fun y =>
    (D.range_inclusion.subset (mem_range_self y)).2
  have h := mfderiv_comp_apply z ((D.isGradientLike.2.1 _).mdifferentiableAt (by simp))
    ((D.contMDiff z).mdifferentiableAt (by simp)) v
  rw [h0, mfderiv_const] at h
  exact h.symm

/-- The height increases along the field at the points of the surface. -/
theorem mfderiv_height_field_pos (z : D.Surface) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.inclusion z)
      (D.field (D.inclusion z))) := by
  have h0 : D.height (D.inclusion z) = 0 := (D.range_inclusion.subset (mem_range_self z)).2
  refine D.isGradientLike.mfderiv_pos (fun hw => ?_) (by simp [h0])
  rcases (D.isGradientLike.2.2.2.1 _).1 hw with ⟨i, hi⟩ | ⟨j, hj⟩
  · exact ((D.isGradientLike.2.2.2.2.1 i).2.trans_eq' (hi ▸ h0.symm).symm).ne rfl
  · exact ((D.isGradientLike.2.2.2.2.2.1 j).2.trans_eq (hj ▸ h0)).ne rfl

/-- A boundary point of height zero lies on a suture. -/
theorem exists_eq_suture_of_height_eq_zero {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (h0 : D.height q = 0) : ∃ i z, q = γ.suture i z := by
  obtain ⟨-, hsm, -, -, -, -, ⟨-, hm, hp, hs⟩, hinc, hbd⟩ := D.isGradientLike
  have hq' := hq
  rw [γ.boundary_eq, D.tori_eq_empty, union_empty] at hq'
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ : ∃ i, q ∈ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    rcases hq' with (h | h) | h
    · simp [hp q h] at h0
    · simp [hm q h] at h0
    · exact mem_iUnion.1 h
  refine ⟨i, z, ?_⟩
  set c := fun s : ℝ => γ.collar i (z, s)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hmono : StrictMonoOn (D.height ∘ c) (Ioo (-1 : ℝ) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (hsm.continuous.comp hc.continuous).continuousOn fun s hs' => ?_
    rw [interior_Ioo] at hs'
    have hmem : γ.collar i (z, s) ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
    obtain ⟨a, ha, hav⟩ := (hbd _).2.2 i z s (Ioo_subset_Icc_self hs') rfl
    have hedge : γ.collar i (z, s) ∉
        {p | ∃ j w, p = γ.collar j (w, -1) ∨ p = γ.collar j (w, 1)} := by
      rintro ⟨j, w, he⟩
      obtain ⟨r, hr, her⟩ : ∃ r, (r = (-1 : ℝ) ∨ r = 1) ∧ γ.collar i (z, s) = γ.collar j (w, r) :=
        he.elim (fun h => ⟨_, .inl rfl, h⟩) (fun h => ⟨_, .inr rfl, h⟩)
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, her.symm⟩
      obtain ⟨-, rfl⟩ := Prod.mk.inj ((γ.collar_isEmbedding i).injective her)
      rcases hr with rfl | rfl <;> simp at hs'
    have hpos := hinc _ hedge (D.field_ne_zero_of_mem_boundary hmem)
    have hd : deriv (D.height ∘ c) s = (show ℝ from
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c s) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s (1 : ℝ))) := by
      rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
      exact mfderiv_comp_apply s ((hsm _).mdifferentiableAt (by simp))
        ((hc s).mdifferentiableAt (by simp)) (1 : ℝ)
    have hval : (show E3 from D.field (c s)) =
        a • (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c s (1 : ℝ)) := hav
    refine pos_of_mul_pos_right (a := a) (lt_of_lt_of_eq hpos ?_) ha.le
    rw [hd]
    refine (congrArg (show E3 →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c s)) hval).trans ?_
    exact (show E3 →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c s)).map_smul a _
  have h00 : (D.height ∘ c) 0 = 0 := hs i z
  exact congrArg (fun s => γ.collar i (z, s))
    (hmono.injOn ht (by norm_num) ((h0 : (D.height ∘ c) t = 0).trans h00.symm))

/-- The velocity across a suture and the velocity along it are independent. -/
theorem linearIndependent_suture_velocities (i : Fin γ.numAnnuli) (z : Circle) :
    LinearIndependent ℝ
      ![(show E3 from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, 0)) 0 (1 : ℝ)),
        (show E3 from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) 0 (1 : ℝ))] := by
  obtain ⟨ν, hν⟩ : ∃ ν : TangentSpace (𝓡∂ 3) (γ.collar i (z, (0 : ℝ))),
      Manifold.IsOutwardPointing (𝓡∂ 3) (γ.collar i (z, (0 : ℝ))) ν :=
    Manifold.exists_isOutwardPointing (γ.collar_subset i (mem_range_self _))
  obtain ⟨b, hb, -⟩ := γ.positive i z 0 ν hν
  have h := b.linearIndependent.comp
    ![Fin.cast finrank_euclideanSpace_fin.symm 1, Fin.cast finrank_euclideanSpace_fin.symm 2]
    (by intro x y; fin_cases x <;> fin_cases y <;> simp [Fin.ext_iff])
  have h' : LinearIndependent ℝ (fun k => (show E3 from
    b (![Fin.cast finrank_euclideanSpace_fin.symm 1,
      Fin.cast finrank_euclideanSpace_fin.symm 2] k))) := h
  have heq : (fun k => (show E3 from
      b (![Fin.cast finrank_euclideanSpace_fin.symm 1,
        Fin.cast finrank_euclideanSpace_fin.symm 2] k))) =
      ![(show E3 from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, 0)) 0 (1 : ℝ)),
        (show E3 from
          mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) 0 (1 : ℝ))] :=
    funext fun k => by fin_cases k <;> exact hb _
  rw [heq] at h'
  exact h'

variable {D} {D' : BalancedDiagram γ}

/-- Where `φ` respects `R₋` and the sutures, the height of the second diagram after `φ`
increases along the field of the first at the boundary points of its zero level. -/
theorem mfderiv_height_map_field_pos_of_mem_boundary (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hm : φ '' γ.rMinus = γ.rMinus)
    (hs : ∀ i, φ '' range (γ.suture i) = range (γ.suture i))
    {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) (h0 : D.height q = 0) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (D'.height ∘ φ) q (D.field q)) := by
  obtain ⟨i, z, rfl⟩ := D.exists_eq_suture_of_height_eq_zero hq h0
  obtain ⟨-, -, -, -, -, -, ⟨-, hm', hp', hs'⟩, -, -⟩ := D'.isGradientLike
  have hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (D'.height ∘ φ) :=
    D'.isGradientLike.2.1.comp φ.contMDiff
  have hbdry : ∀ r ∈ (𝓡∂ 3).boundary M, φ r ∈ (𝓡∂ 3).boundary M := fun r hr => by
    rw [← ModelWithCorners.compl_interior] at hr ⊢
    exact fun h => hr (((φ.isLocalDiffeomorph r).isInteriorPoint_iff (by simp)).2 h)
  set c : ℝ → M := fun s => γ.collar i (z, s)
  have hc : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c :=
    (γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  set θ : ℝ → M := fun s => γ.collar i (z * Circle.exp s, (0 : ℝ))
  have hθ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ θ :=
    (γ.collar i).contMDiff.comp
      ((contMDiff_const.mul contMDiff_circleExp).prodMk contMDiff_const)
  set T : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c 0 (1 : ℝ)
  set R : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) θ 0 (1 : ℝ)
  set L : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (D'.height ∘ φ) (γ.suture i z)
  have hθ0 : θ 0 = γ.suture i z := by simp [θ, SuturedManifold.suture]
  -- the composed height vanishes along the suture and is monotone across it
  have hLR : L R = 0 := by
    have hzero : (D'.height ∘ φ) ∘ θ = fun _ => (0 : ℝ) := funext fun s => by
      obtain ⟨w, hw⟩ := (hs i).subset (mem_image_of_mem φ (mem_range_self (z * Circle.exp s)))
      show D'.height (φ (γ.suture i (z * Circle.exp s))) = 0
      rw [← hw, hs']
    have h := mfderiv_comp_apply (0 : ℝ) ((hG _).mdifferentiableAt (by simp))
      ((hθ 0).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [hzero, mfderiv_const, hθ0] at h
    exact h.symm
  have hLT : deriv ((D'.height ∘ φ) ∘ c) 0 = L T := by
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv]
    exact mfderiv_comp_apply (0 : ℝ) ((hG _).mdifferentiableAt (by simp))
      ((hc 0).mdifferentiableAt (by simp)) (1 : ℝ)
  have hge : 0 ≤ L T := by
    have hne : ∀ s : ℝ, (D'.height ∘ φ) (c s) = 0 → s = 0 := fun s hs0 => by
      obtain ⟨j, w, hw⟩ := D'.exists_eq_suture_of_height_eq_zero
        (hbdry _ (γ.collar_subset i (mem_range_self _))) hs0
      obtain ⟨_, ⟨v, rfl⟩, hv⟩ := (hs j).ge (mem_range_self w)
      have hcv : γ.collar i (z, s) = γ.collar j (v, 0) := φ.injective (hw.trans hv.symm)
      obtain rfl : i = j := by
        by_contra hij
        exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, hcv.symm⟩
      exact (Prod.mk.inj ((γ.collar_isEmbedding i).injective hcv)).2
    have hcont : Continuous ((D'.height ∘ φ) ∘ c) := hG.continuous.comp hc.continuous
    have hneg : ∀ s : ℝ, s < 0 → (D'.height ∘ φ) (c s) < 0 := fun s hs0 => by
      by_contra hpos
      have hlow : (D'.height ∘ φ) (c (min s (-1))) = -1 :=
        hm' _ (hm.subset (mem_image_of_mem φ ((γ.mem_rMinus_iff i _).2 (min_le_right _ _))))
      obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (min_le_left s (-1))
        hcont.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨hlow.le.trans (by norm_num), not_lt.1 hpos⟩)
      exact (hr.2.trans_lt hs0).ne (hne r hr0)
    have hval : (D'.height ∘ φ) (c 0) = 0 := by
      obtain ⟨w, hw⟩ := (hs i).subset (mem_image_of_mem φ (mem_range_self z))
      show D'.height (φ (γ.suture i z)) = 0
      rw [← hw, hs']
    rw [← hLT]
    by_contra hlt
    have hd : HasDerivAt ((D'.height ∘ φ) ∘ c) (deriv ((D'.height ∘ φ) ∘ c) 0) 0 :=
      (((hG.comp hc) 0).mdifferentiableAt (by simp)).differentiableAt.hasDerivAt
    obtain ⟨s, hs1, hs0⟩ := (((hasDerivAt_iff_tendsto_slope.1 hd).mono_left
      (nhdsWithin_mono 0 (s := Iio 0) fun x (hx : x < 0) => hx.ne)).eventually (gt_mem_nhds (not_le.1 hlt))
      |>.and self_mem_nhdsWithin).exists
    rw [slope_def_field, show ((D'.height ∘ φ) ∘ c) 0 = 0 from hval, sub_zero, sub_zero] at hs1
    exact (div_pos_of_neg_of_neg (hneg s hs0) hs0).not_gt hs1
  -- some tangent vector of the boundary has positive derivative
  obtain ⟨w, hw⟩ := (hs i).subset (mem_image_of_mem φ (mem_range_self z))
  set c' : ℝ → M := fun s => φ.symm (γ.collar i (w, s))
  have hc' : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ c' :=
    φ.symm.contMDiff.comp ((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id))
  have hc'0 : c' 0 = γ.suture i z := by
    show φ.symm (γ.suture i w) = _
    rw [hw, φ.symm_apply_apply]
  have hc'b : ∀ s, c' s ∈ (𝓡∂ 3).boundary M := fun s => by
    have h := γ.collar_subset i (mem_range_self (w, s))
    rw [← ModelWithCorners.compl_interior] at h ⊢
    exact fun h' => h (((φ.symm.isLocalDiffeomorph _).isInteriorPoint_iff (by simp)).2 h')
  set U : E3 := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c' 0 (1 : ℝ)
  have hLU : 0 < L U := by
    have hcomp : (D'.height ∘ φ) ∘ c' = fun s => D'.height (γ.collar i (w, s)) :=
      funext fun s => congrArg D'.height (φ.apply_symm_apply _)
    have h := mfderiv_comp_apply (0 : ℝ) ((hG _).mdifferentiableAt (by simp))
      ((hc' 0).mdifferentiableAt (by simp)) (1 : ℝ)
    rw [hcomp, hc'0] at h
    refine lt_of_lt_of_eq ?_ h
    set q' : M := γ.collar i (w, (0 : ℝ))
    have hq' : q' ∈ (𝓡∂ 3).boundary M := γ.collar_subset i (mem_range_self _)
    obtain ⟨a, ha, hav⟩ := (D'.isGradientLike.2.2.2.2.2.2.2.2 q').2.2 i w 0 (by norm_num) rfl
    have hpos := D'.isGradientLike.mfderiv_pos (D'.field_ne_zero_of_mem_boundary hq')
      (show |D'.height q'| ≠ 1 by rw [show D'.height q' = 0 from hs' i w]; norm_num)
    have hval : (show E3 from D'.field q') = a • (show E3 from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (w, s)) 0 (1 : ℝ)) := hav
    refine pos_of_mul_pos_right (a := a) (lt_of_lt_of_eq hpos ?_) ha.le
    refine (congrArg (show E3 →L[ℝ] ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height q') hval).trans
      ((map_smul _ a _).trans ?_)
    refine congrArg (a • ·) (mfderiv_comp_apply (g := D'.height)
      (f := fun s : ℝ => γ.collar i (w, s)) (0 : ℝ)
      ((D'.isGradientLike.2.1 _).mdifferentiableAt (by simp))
      ((((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)) (0 : ℝ)).mdifferentiableAt
        (by simp)) (1 : ℝ)).symm
  -- the tangent plane of the boundary is spanned by the two velocities
  have hP : U ∈ Submodule.span ℝ (range ![R, T]) := by
    set P : Submodule ℝ E3 :=
      LinearMap.ker ((EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ) : E3 →ₗ[ℝ] ℝ)
    have hle : Submodule.span ℝ (range ![R, T]) ≤ P := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact velocity_apply_zero_of_mem_boundary ((hθ 0).mdifferentiableAt (by simp))
          fun s => γ.collar_subset i (mem_range_self _)
      · exact velocity_apply_zero_of_mem_boundary ((hc 0).mdifferentiableAt (by simp))
          fun s => γ.collar_subset i (mem_range_self _)
    have hcard : finrank ℝ (Submodule.span ℝ (range ![R, T])) = 2 :=
      (finrank_span_eq_card (linearIndependent_suture_velocities i z)).trans (by simp)
    have hP2 : finrank ℝ P ≤ 2 := by
      refine Nat.lt_succ_iff.1 (Submodule.finrank_lt (fun htop => ?_) |>.trans_eq
        finrank_euclideanSpace_fin)
      have : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ P := htop ▸ Submodule.mem_top
      simp [P] at this
    rw [Submodule.eq_of_le_of_finrank_le hle (hP2.trans hcard.ge)]
    exact velocity_apply_zero_of_mem_boundary ((hc' 0).mdifferentiableAt (by simp)) hc'b
  have hLTpos : 0 < L T := by
    refine lt_of_le_of_ne hge fun hT0 => ?_
    obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hP
    rw [Fin.sum_univ_two] at hf
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hf
    rw [← hf, map_add, map_smul, map_smul, hLR, ← hT0] at hLU
    simp at hLU
  obtain ⟨a, ha, hav⟩ := (D.isGradientLike.2.2.2.2.2.2.2.2 _).2.2 i z 0 (by norm_num) rfl
  have hval : (show E3 from D.field (γ.suture i z)) = a • T := hav
  exact lt_of_lt_of_eq (mul_pos ha hLTpos) ((congrArg L hval).trans (map_smul L a T)).symm

/-- **The height of the image diagram increases along the field** on the surface. -/
theorem mfderiv_height_map_field_pos (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M)
    (hm : φ '' γ.rMinus = γ.rMinus)
    (hs : ∀ i, φ '' range (γ.suture i) = range (γ.suture i))
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ z, D'.inclusion (e z) = φ (D.inclusion z)) (z : D.Surface) :
    0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (D'.height ∘ φ) (D.inclusion z)
      (D.field (D.inclusion z))) := by
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  set g : M → ℝ := fun q => mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (D'.height ∘ φ) q (D.field q)
  have hG : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ (D'.height ∘ φ) :=
    D'.isGradientLike.2.1.comp φ.contMDiff
  have hg : Continuous g :=
    continuous_snd.comp ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.comp
      ((hG.continuous_tangentMap (by simp)).comp D.isGradientLike.1.continuous))
  have hne : ∀ y, g (D.inclusion y) ≠ 0 := fun y h0 => by
    -- otherwise the differential of the composed height would vanish
    obtain ⟨b, hb, -⟩ := D.positive y
    set L : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (D'.height ∘ φ) (D.inclusion y)
    have hz : (D'.height ∘ φ) ∘ D.inclusion = D'.height ∘ D'.inclusion ∘ e :=
      funext fun w => congrArg D'.height (he w).symm
    have htan : ∀ v : ℂ, L (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion y v) = 0 := fun v => by
      have h1 := mfderiv_comp_apply y ((hG _).mdifferentiableAt (by simp))
        ((D.contMDiff y).mdifferentiableAt (by simp)) v
      have h2 : (D'.height ∘ φ) ∘ D.inclusion = fun _ => (0 : ℝ) := by
        rw [hz]
        funext w
        exact (D'.range_inclusion.subset (mem_range_self _)).2
      rw [h2, mfderiv_const] at h1
      exact h1.symm
    have hall : ∀ k, L (show E3 from b k) = 0 := fun k => by
      rw [hb k]
      obtain ⟨k', rfl⟩ : ∃ k', k = Fin.cast finrank_euclideanSpace_fin.symm k' :=
        ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
      fin_cases k'
      · exact h0
      · exact htan 1
      · exact htan Complex.I
    have hL0 : L = 0 := by
      refine ContinuousLinearMap.coe_injective ?_
      exact b.ext hall
    obtain ⟨u, hu⟩ : ∃ u, mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (D.inclusion y) u =
        D'.field (φ (D.inclusion y)) := by
      rw [← (φ.isLocalDiffeomorph (D.inclusion y)).mfderivToContinuousLinearEquiv_coe (by simp)]
      exact ((φ.isLocalDiffeomorph (D.inclusion y)).mfderivToContinuousLinearEquiv
        (by simp)).surjective _
    have hpos := D'.mfderiv_height_field_pos (e y)
    rw [he y] at hpos
    rw [← hu] at hpos
    have hch := mfderiv_comp_apply (D.inclusion y)
      ((D'.isGradientLike.2.1 _).mdifferentiableAt (by simp))
      ((φ.contMDiff _).mdifferentiableAt (by simp)) u
    exact hpos.ne' (hch.symm.trans (DFunLike.congr_fun hL0 u))
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨p, hp₁, hp₂⟩ : ((connectedComponent z) ∩ (⋃ i, range (D.lower i))ᶜ).Nonempty :=
    (FloerAnalysis.dense_compl_iUnion_range D.isCurveFamily_lower).inter_open_nonempty _
      isOpen_connectedComponent ⟨z, mem_connectedComponent⟩
  obtain ⟨q, hqcl, hqb⟩ := D.lower_reaches p hp₂
  set K := closure (D.inclusion '' connectedComponent z)
  have hKpre : IsPreconnected K :=
    (isPreconnected_connectedComponent.image _ D.isEmbedding.continuous.continuousOn).closure
  have hqK : q ∈ K := closure_mono (image_mono
    (isPreconnected_connectedComponentIn.subset_connectedComponent
      (mem_connectedComponentIn hp₂) |>.trans (connectedComponent_eq hp₁).ge)) hqcl
  have hK0 : ∀ r ∈ K, D.height r = 0 := fun r hr =>
    closure_minimal (t := {r | D.height r = 0})
      (image_subset_range _ _ |>.trans fun r hr => (D.range_inclusion.subset hr).2)
      (isClosed_eq D.isGradientLike.2.1.continuous continuous_const) hr
  have hKne : ∀ r ∈ K, g r ≠ 0 := fun r hr => by
    by_cases hint : r ∈ (𝓡∂ 3).interior M
    · obtain ⟨y, rfl⟩ := D.range_inclusion.superset ⟨hint, hK0 r hr⟩
      exact hne y
    · rw [← mem_compl_iff, ModelWithCorners.compl_interior] at hint
      exact (mfderiv_height_map_field_pos_of_mem_boundary φ hm hs hint (hK0 r hr)).ne'
  by_contra hcon
  have hzK : D.inclusion z ∈ K := subset_closure (mem_image_of_mem _ mem_connectedComponent)
  obtain ⟨r, hr, hr0⟩ := hKpre.intermediate_value hzK hqK hg.continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.1 hcon,
      (mfderiv_height_map_field_pos_of_mem_boundary φ hm hs hqb (hK0 q hqK)).le⟩)
  exact hKne r hr hr0

/-- **Orientation of the surface map.**  The diffeomorphism of the surfaces given by a
diffeomorphism of the manifold which preserves its orientation, `R₋` and the sutures
preserves orientation. -/
theorem det_mfderiv_pos_of_maps_diagram (φ : M ≃ₘ⟮𝓡∂ 3, 𝓡∂ 3⟯ M) (ho : o.Preserves o φ)
    (hm : φ '' γ.rMinus = γ.rMinus)
    (hs : ∀ i, φ '' range (γ.suture i) = range (γ.suture i))
    (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ z, D'.inclusion (e z) = φ (D.inclusion z)) (z : D.Surface) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z : ℂ →L[ℝ] ℂ).det := by
  have hpush : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (φ (D.inclusion z))
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (D.inclusion z) (D.field (D.inclusion z)))) :=
    lt_of_lt_of_eq (mfderiv_height_map_field_pos φ hm hs e he z)
      (mfderiv_comp_apply (D.inclusion z) ((D'.isGradientLike.2.1 _).mdifferentiableAt (by simp))
        ((φ.contMDiff _).mdifferentiableAt (by simp)) _)
  set A : E3 →L[ℝ] E3 := mfderiv (𝓡∂ 3) (𝓡∂ 3) φ (D.inclusion z)
  set ι : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D.inclusion z
  set ι' : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) D'.inclusion (e z)
  set B : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e z
  set f : E3 := D.field (D.inclusion z)
  set f' : E3 := D'.field (D'.inclusion (e z))
  set l : E3 →L[ℝ] ℝ := mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D'.inclusion (e z))
  have hAι : ∀ v, A (ι v) = ι' (B v) := fun v => by
    have h1 := mfderiv_comp_apply z ((φ.contMDiff _).mdifferentiableAt (by simp))
      ((D.contMDiff z).mdifferentiableAt (by simp)) v
    have h2 := mfderiv_comp_apply z ((D'.contMDiff _).mdifferentiableAt (by simp))
      ((e.contMDiff z).mdifferentiableAt (by simp)) v
    rw [show (φ : M → M) ∘ D.inclusion = D'.inclusion ∘ e from funext fun w => (he w).symm] at h1
    exact h1.symm.trans h2
  have hl' : 0 < l f' := D'.mfderiv_height_field_pos (e z)
  have hlι : ∀ v, l (ι' v) = 0 := D'.mfderiv_height_mfderiv_inclusion (e z)
  have hlA : 0 < l (A f) := by
    show (0 : ℝ) < (show E3 →L[ℝ] ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D'.height (D'.inclusion (e z))) (A f)
    rw [he z]
    exact hpush
  -- the two frames
  have hsign : o.sign spaceBasis.orientation (φ (D.inclusion z)) *
      o.sign spaceBasis.orientation (φ (D.inclusion z)) = 1 := by
    unfold Manifold.Orientation.sign
    split_ifs <;> norm_num
  have hframe : IsPositiveFrame o (φ (D.inclusion z)) ![A f, A (ι 1), A (ι Complex.I)] := by
    obtain ⟨b, hb, hbo⟩ := D.positive z
    obtain ⟨A', hA', hA'o⟩ := ho (D.inclusion z)
    refine ⟨b.map A', fun k => ?_, ?_⟩
    · rw [Basis.map_apply, hA', hb]
      obtain ⟨k', rfl⟩ : ∃ k', k = Fin.cast finrank_euclideanSpace_fin.symm k' :=
        ⟨Fin.cast finrank_euclideanSpace_fin k, by simp⟩
      fin_cases k' <;> rfl
    · rw [← hA'o, ← hbo, Basis.orientation_map]
      exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
  have hframe' : IsPositiveFrame o (φ (D.inclusion z)) ![f', ι' 1, ι' Complex.I] := by
    have key : ∀ p, D'.inclusion (e z) = p → IsPositiveFrame o p ![f', ι' 1, ι' Complex.I] := by
      rintro _ rfl
      exact D'.positive (e z)
    exact key _ (he z)
  rw [isPositiveFrame_iff_det] at hframe hframe'
  replace hframe : 0 < o.sign spaceBasis.orientation (φ (D.inclusion z)) *
      spaceDet ![A f, A (ι 1), A (ι Complex.I)] := hframe
  replace hframe' : 0 < o.sign spaceBasis.orientation (φ (D.inclusion z)) *
      spaceDet ![f', ι' 1, ι' Complex.I] := hframe'
  have hBdet : B.det = (B 1).re * (B Complex.I).im - (B 1).im * (B Complex.I).re := by
    show LinearMap.det (B : ℂ →ₗ[ℝ] ℂ) = _
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr]
    ring
  have hsplit : ∀ c : ℂ, ι' c = c.re • ι' 1 + c.im • ι' Complex.I := fun c => by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Complex.ext <;> simp
  have hdet : spaceDet ![A f, A (ι 1), A (ι Complex.I)] =
      B.det * spaceDet ![A f, ι' 1, ι' Complex.I] := by
    rw [hAι, hAι, hsplit (B 1), hsplit (B Complex.I), spaceDet_combine, hBdet]
  -- the first vectors differ by a tangent vector and a positive factor
  have hprop : spaceDet ![A f, ι' 1, ι' Complex.I] * l f' =
      l (A f) * spaceDet ![f', ι' 1, ι' Complex.I] := by
    have hne : spaceDet ![f', ι' 1, ι' Complex.I] ≠ 0 := right_ne_zero_of_mul hframe'.ne'
    set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
    let Λ : E3 →ₗ[ℝ] ℝ :=
      (b.det.toMultilinearMap.toLinearMap ![0, ι' 1, ι' Complex.I] (0 : Fin 3))
    have hΛ : ∀ u, Λ u = spaceDet ![u, ι' 1, ι' Complex.I] := fun u => by
      show b.det (Function.update ![0, ι' 1, ι' Complex.I] 0 u) = _
      congr 1
      funext k
      fin_cases k <;> simp [Function.update]
    obtain ⟨hli, hsp⟩ := b.is_basis_iff_det.2
      (isUnit_iff_ne_zero.2 hne : IsUnit (b.det ![f', ι' 1, ι' Complex.I]))
    have hext : (l f') • Λ = (Λ f') • (l : E3 →ₗ[ℝ] ℝ) := by
      refine (Basis.mk hli hsp.ge).ext fun k => ?_
      rw [Basis.mk_apply]
      have h1 : spaceDet ![ι' 1, ι' 1, ι' Complex.I] = 0 :=
        b.det.map_eq_zero_of_eq _ (i := 0) (j := 1) rfl (by decide)
      have h2 : spaceDet ![ι' Complex.I, ι' 1, ι' Complex.I] = 0 :=
        b.det.map_eq_zero_of_eq _ (i := 0) (j := 2) rfl (by decide)
      fin_cases k <;> simp [hΛ, hlι, h1, h2, mul_comm]
    have h := LinearMap.congr_fun hext (A f)
    simp only [LinearMap.smul_apply, smul_eq_mul, hΛ, ContinuousLinearMap.coe_coe] at h
    linarith
  rw [hdet] at hframe
  have h3 : 0 < B.det * (l (A f) * l f') := by
    have h4 := mul_pos hframe hl'
    have h5 : o.sign spaceBasis.orientation (φ (D.inclusion z)) *
        (B.det * spaceDet ![A f, ι' 1, ι' Complex.I]) * l f' =
        B.det * l (A f) * (o.sign spaceBasis.orientation (φ (D.inclusion z)) *
          spaceDet ![f', ι' 1, ι' Complex.I]) := by
      linear_combination (o.sign spaceBasis.orientation (φ (D.inclusion z)) * B.det) * hprop
    rw [h5] at h4
    exact mul_pos ((pos_iff_pos_of_mul_pos h4).2 hframe') hl' |>.trans_eq (by ring)
  exact (pos_iff_pos_of_mul_pos h3).2 (mul_pos hlA hl')

end Sutured.BalancedDiagram
