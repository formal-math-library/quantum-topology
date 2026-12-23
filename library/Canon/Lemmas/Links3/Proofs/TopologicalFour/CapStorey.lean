/-
A storey of caps is a capped grope of height zero.
-/
import Canon.Lemmas.DiscEmbedding.Grope.Storey
import Canon.Lemmas.Links3.Proofs.TopologicalFour.PlumbedDiscs
import Canon.Lemmas.Surface.DiscType
import Canon.TopologicalFour.Tower.CappedGrope

/-!
# Storeys and capped gropes

The proofs on towers build capped gropes storey by storey, with `DiscEmbedding.IsStorey`: the caps
are plumbed discs and a surface stage has its own coordinates along its circles.  In
`TopologicalFour.GropeStages` all pieces have smooth tubes over surfaces with boundary.

## Main results

* `Published3.Links.CapStorey.exists_gropeStages`: a storey of height zero is the union of the
  cores of a capped grope of height zero, attached to the same set.
-/

open Set Metric Function
open scoped Manifold ContDiff
open DiscEmbedding (PlumbedDiscs IsStorey sheetFlip)
open TopologicalFour (ClosedDisc Plumbing FramedPiece GropeStages)
open Published3.Links.PlumbedDiscs (ofPlane discTube pairPoint exists_plumbing)

noncomputable section

namespace Published3.Links.CapStorey

/-- The closed disc is a surface of genus zero with one boundary circle. -/
theorem isOfType_closedDisc : Surface.IsOfType ClosedDisc 0 1 0 :=
  Surface.isOfType_closedBall_complex.of_homeomorph
    { toFun := fun z => ClosedDisc.mk z (mem_closedBall_zero_iff.1 z.2)
      invFun := fun x => ⟨x.val, mem_closedBall_zero_iff.2 x.norm_val_le⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtype_val.subtype_mk _
      continuous_invFun := ClosedDisc.continuous_val.subtype_mk _ }

/-- The boundary circle of the closed disc. -/
def bound (z : Circle) : ClosedDisc := ClosedDisc.mk z z.norm_coe.le

attribute [local instance] finrank_real_complex_fact'

/-- The boundary circle is smooth. -/
theorem contMDiff_bound : ContMDiff (𝓡 1) (𝓡∂ 2) ∞ bound :=
  ClosedDisc.contMDiff_mk (contMDiff_coe_sphere (E := ℂ) (n := 1)) _

/-- The boundary circle is regular. -/
theorem injective_mfderiv_bound (θ : Circle) : Injective (mfderiv (𝓡 1) (𝓡∂ 2) bound θ) := by
  have h := mfderiv_comp θ (ClosedDisc.contMDiff_val.mdifferentiableAt (by simp))
    (contMDiff_bound.mdifferentiableAt (x := θ) (by simp))
  have h2 : Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (ClosedDisc.val ∘ bound) θ) :=
    injective_mvfderiv_subtypeVal_sphere (E := ℂ) (n := 1) θ
  rw [h] at h2
  exact Injective.of_comp h2

/-- The boundary circle is the boundary of the closed disc. -/
theorem range_bound : range bound = (𝓡∂ 2).boundary ClosedDisc := by
  ext x
  refine Iff.trans ?_ (ClosedDisc.isBoundaryPoint_iff x).symm
  refine ⟨?_, fun h => ⟨⟨x.val, mem_sphere_zero_iff_norm.2 h⟩, rfl⟩⟩
  rintro ⟨z, rfl⟩
  exact z.norm_coe

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]

/-- The framed piece of a tube of the closed disc. -/
def discPiece [IsManifold (𝓡∂ 4) ∞ M] (t : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M)
    (ht : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t)
    (hi : ∀ p, Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) t p)) : FramedPiece M where
  carrier := ClosedDisc
  genus := 0
  surface := ⟨ClosedDisc.orientation, isOfType_closedDisc⟩
  bound := bound
  contMDiff_bound := contMDiff_bound
  injective_bound := fun _ _ h => Subtype.ext (congrArg ClosedDisc.val h)
  injective_mfderiv_bound := injective_mfderiv_bound
  range_bound := range_bound
  tube := t
  contMDiff_tube := ht
  injective_mfderiv_tube := hi
  curve k := k.1.elim0
  contMDiff_curve k := k.1.elim0
  injective_curve k := k.1.elim0
  injective_mfderiv_curve k := k.1.elim0
  curve_mem_interior k := k.1.elim0
  crossOnce_curve i := i.elim0
  transverse_curve i := i.elim0
  disjoint_curve k := k.1.elim0

/-- A thickened disc has a tube over the whole plane that agrees with it near the core. -/
theorem exists_tube {h : ℂ × ℂ → M} {r R : ℝ} (hr : 0 < r) (hrR : r < R)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) ∞ h (ball 0 2 ×ˢ ball 0 R))
    (hb : ∀ p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R, Bijective (mfderiv 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) h p)) :
    ∃ t : ClosedDisc × EuclideanSpace ℝ (Fin 2) → M,
      ContMDiff ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) ∞ t ∧
      (∀ p, Injective (mfderiv ((𝓡∂ 2).prod (𝓡 2)) (𝓡∂ 4) t p)) ∧
      ∀ x, ∀ v ∈ closedBall 0 1, t (x, v) = h (x.val, r • ofPlane v) := by
  obtain ⟨φ, hφ, hφi, hφb, hφR, hφr⟩ := FurtherNotions.exists_embedding_ball (0 : ℂ) hr hrR
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
    r • ofPlane.toContinuousLinearEquiv.toContinuousLinearMap
  have hL : Injective L :=
    (ofPlane.toLinearEquiv.trans (Units.mk0 r hr.ne' • LinearEquiv.refl ℝ ℂ)).injective
  let g : ClosedDisc × EuclideanSpace ℝ (Fin 2) → ℂ × ℂ := fun p => (p.1.val, φ (L p.2))
  have hg : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) 𝓘(ℝ, ℂ × ℂ) ∞ g := by
    have h1 : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        fun p : ClosedDisc × EuclideanSpace ℝ (Fin 2) => p.1.val :=
      ClosedDisc.contMDiff_val.comp contMDiff_fst
    have h2 : ContMDiff ((𝓡∂ 2).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        fun p : ClosedDisc × EuclideanSpace ℝ (Fin 2) => φ (L p.2) :=
      (hφ.comp L.contDiff).contMDiff.comp contMDiff_snd
    exact h1.prodMk_space h2
  have hmem : ∀ p, g p ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) R := fun p =>
    ⟨mem_ball_zero_iff.2 (p.1.norm_val_le.trans_lt one_lt_two), hφR (mem_range_self _)⟩
  refine ⟨h ∘ g, fun p => ?_, fun p => ?_, fun x v hv => ?_⟩
  · exact ((hs _ (hmem p)).contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds (hmem p))).comp p
      (hg p)
  · rw [mfderiv_comp p (((hs _ (hmem p)).contMDiffAt
      ((isOpen_ball.prod isOpen_ball).mem_nhds (hmem p))).mdifferentiableAt (by simp))
      (hg.mdifferentiableAt (by simp))]
    refine (hb _ (hmem p)).1.comp ?_
    have h1 := (ClosedDisc.contMDiff_val.mdifferentiableAt (x := p.1) (by simp)).hasMFDerivAt.comp p
      (hasMFDerivAt_fst (I := 𝓡∂ 2) (I' := 𝓡 2) (x := p))
    have h2 := (((hφ.differentiable (by simp) (L p.2)).hasFDerivAt.comp p.2
      L.hasFDerivAt).hasMFDerivAt).comp p
      (hasMFDerivAt_snd (I := 𝓡∂ 2) (I' := 𝓡 2) (x := p))
    have h3 := ((ContinuousLinearMap.inl ℝ ℂ ℂ).hasMFDerivAt.comp p h1).add
      ((ContinuousLinearMap.inr ℝ ℂ ℂ).hasMFDerivAt.comp p h2)
    rw [show g = (ContinuousLinearMap.inl ℝ ℂ ℂ ∘ ClosedDisc.val ∘ Prod.fst) +
      (ContinuousLinearMap.inr ℝ ℂ ℂ ∘ (φ ∘ L) ∘ Prod.snd) from funext fun q => by simp [g],
      h3.mfderiv]
    intro u v huv
    have h4 : (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val p.1 u.1 : ℂ) + 0 =
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val p.1 v.1 : ℂ) + 0 :=
      congrArg (fun w : ℂ × ℂ => w.1) huv
    have h5 : (0 : ℂ) + fderiv ℝ φ (L p.2) (L u.2) = 0 + fderiv ℝ φ (L p.2) (L v.2) :=
      congrArg (fun w : ℂ × ℂ => w.2) huv
    exact Prod.ext ((ClosedDisc.bijective_mfderiv_val p.1).1 (add_right_cancel h4))
      (hL ((hφb _).1 (add_left_cancel h5)))
  · show h (x.val, φ (r • ofPlane v)) = _
    rw [hφr]
    rw [mem_closedBall_zero_iff] at hv ⊢
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le hv

/-- **A storey of height zero is a capped grope of height zero.**  The caps of the storey are the
cores of its pieces, they meet the set they are attached to in their boundaries, and they are
plumbed to themselves only. -/
theorem exists_gropeStages [IsManifold (𝓡∂ 4) ∞ M] {X S : Set M} {κ : Type} [Nonempty κ]
    {C : κ → ℂ × ℂ → M} {P : Set (Σ ι : Type, PlumbedDiscs (𝓡∂ 4) M ι)}
    (h : IsStorey (𝓡∂ 4) X C 0 P S) :
    ∃ G : GropeStages M 0, ⋃ i, range (G.piece 0 i).core = S ∧
      (∀ i, (G.piece 0 i).core ⁻¹' X = (𝓡∂ 2).boundary (G.piece 0 i).carrier) ∧
      ∀ k, G.plumbing.sheet k false = G.plumbing.sheet k true := by
  cases h with
  | caps D hX hC hD =>
    obtain ⟨Q, e, hQ⟩ := exists_plumbing D (half_pos D.radius_pos) (half_lt_self D.radius_pos)
    choose t ht hi htr using fun i => exists_tube (half_pos D.radius_pos)
      (half_lt_self D.radius_pos) (D.contMDiffOn i) (D.bijective_mfderiv i)
    let G : GropeStages M 0 :=
      { Index := fun _ => κ
        finite_index := fun _ => inferInstance
        nonempty_index := inferInstance
        piece := fun _ i => discPiece (t i) (ht i) (hi i)
        genus_pos := fun j => j.elim0
        genus_cap := fun _ => rfl
        child := fun j => j.elim0
        isAttachedAlong := fun j => j.elim0
        injOn_tube := fun j => j.elim0
        disjoint_block := fun p q _ h => absurd ⟨Fin.eq_zero p.1, Fin.eq_zero q.1⟩ h
        plumbing :=
          { count := Q.count
            sheet := Q.sheet
            chart := Q.chart
            isOpenEmbedding_chart := Q.isOpenEmbedding_chart
            contMDiff_chart := Q.contMDiff_chart
            injective_mfderiv_chart := Q.injective_mfderiv_chart
            disjoint_chart := Q.disjoint_chart
            tube_eq := fun k a ha b hb =>
              (htr _ _ b hb).trans ((Q.tube_eq k a ha b hb).trans (htr _ _ a ha).symm)
            eq_or_plumbed := fun x y hx hy hxy => Q.eq_or_plumbed x y hx hy
              ((htr _ _ _ hx).symm.trans (hxy.trans (htr _ _ _ hy))) } }
    have hcore (i : κ) (x : ClosedDisc) : (G.piece 0 i).core x = D.toFun i (x.val, 0) := by
      refine (htr i x 0 (mem_closedBall_self zero_le_one)).trans ?_
      rw [map_zero, smul_zero]
    refine ⟨G, ?_, fun i => ?_, fun k => ?_⟩
    · refine iUnion_congr fun i => Subset.antisymm ?_ ?_
      · rintro _ ⟨x, rfl⟩
        exact ⟨x.val, mem_closedBall_zero_iff.2 x.norm_val_le, (hcore i x).symm⟩
      · rintro _ ⟨z, hz, rfl⟩
        exact ⟨ClosedDisc.mk z (mem_closedBall_zero_iff.1 hz), hcore i _⟩
    · exact Set.ext fun x => (Iff.of_eq (congrArg (· ∈ X) (hcore i x))).trans
        ((hX i x.val (mem_closedBall_zero_iff.2 x.norm_val_le)).trans
          (ClosedDisc.isBoundaryPoint_iff x).symm)
    · exact ((hQ k false).1.trans (hD.1 _ (e k).2)).trans (hQ k true).1.symm

end Published3.Links.CapStorey
