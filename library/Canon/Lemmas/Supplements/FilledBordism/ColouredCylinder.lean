/-
The cylinder over a filled surface as a coloured cobordism.
-/
import Canon.Lemmas.Bordism.GlueSmooth
import Canon.Lemmas.Supplements.FilledBordism.CylinderFilling
import Canon.Lemmas.Manifold.Orientation.SphereFrame
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledSurface

/-!
# The cylinder over a filled surface

The cylinder over a filled surface `(Σ, H)` bounds the product of a segment and `H`.  With the
cylinder coloured this is a part of a slab over `H`, an arrow from `H` to a copy of it further along
the slab.

## Main results

* `Supplements.exists_colouredCobordism_cylinder`: the coloured cobordism.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB FurtherNotions
open scoped Manifold ContDiff

noncomputable section

namespace Supplements

/-- At every point of a slab some positive basis is a frame. -/
theorem exists_basis_slab {n : ℕ} [NeZero n] {X Q : Type} {E : X → Type}
    [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {N : Type} [TopologicalSpace N]
    [ChartedSpace (EuclideanHalfSpace n) N] [IsManifold (𝓡∂ n) ∞ N]
    {φ : Q → OrthonormalFrameB (n + 1) E}
    {G : Set (GraphInf (EuclideanSpace ℝ (Fin (n + 1))) E (n + 1) 0)}
    {o : Manifold.Orientation (𝓡∂ n) N} {r : ℕ} {u : N → Fin r → ℝ} {a b : ℝ}
    (h : IsSlab φ G o u a b) {z : ℝ × N} (hz : z.1 ∈ Ioo a b) :
    ∃ B : Basis (Fin (n + 1)) ℝ (TangentSpace (𝓘(ℝ, ℝ).prod (𝓡∂ n)) z),
      (B.reindex (finCongr (finrank_real_prod_euclideanSpace n).symm)).orientation =
        ((-Manifold.lineOrientation).prod o).toFun z ∧
      ∃ q : Q, ∀ i, ((Total.toInf ((slabMap n u z).1, (slabMap n u z).2, ExtSimplex.vertex 0),
        extendZeroProd r (n + 1) (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ n))
          𝓘(ℝ, (Fin r → ℝ) × (Fin (n + 1) → ℝ)) (slabMap n u) z (B i))),
        (⟨(φ q).proj, (φ q).basis i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (n + 1))) E)) ∈ G := by
  obtain ⟨e, he, horth⟩ :=
    exists_orthonormal_orientation_eq o h.contMDiff h.injective_mfderiv (n + 1) z.2
  obtain ⟨B, hB, hB0, hBs⟩ := exists_basis_cons o z e he
  exact ⟨B, hB, h.exists_frame z hz B hB (orthonormal_slabMap h.contMDiff horth hB0 hBs)⟩

section Whole

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}
  {K : Fin 1 → SimplexCategory}
  {C : (((filledBord E).obj (1 : ℕ)).obj (op K)) _⦋0⦌}
  {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op (loopIndex 3 K))) _⦋0⦌}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  {V : Type} [TopologicalSpace V]
  [ChartedSpace (ModelProd (EuclideanHalfSpace 1) (EuclideanHalfSpace 3)) V]
  [IsManifold ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ V]
  {o : Manifold.Orientation (𝓡∂ 3) N} {oV : Manifold.Orientation ((𝓡∂ 1).prod (𝓡∂ 3)) V} {r : ℕ}
  {u : N → Fin r → ℝ} {a b c d : ℝ}

/-- The part of a slab over `N` between the middles of its first and its last interval is the
product of a segment and `N`, up to a smoothing of the corners: the product is embedded onto the
points of the oriented manifold of the slab, and away from `A` smoothly and with its orientation. -/
theorem isWhole_of_isSlab
    (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      K).app (op ⦋0⦌) C = p)
    (hc : ((p.1.1 3).a 0 (ExtSimplex.vertex 0) + (p.1.1 3).b 0 (ExtSimplex.vertex 0)) / 2 = c)
    (hd : ((p.1.1 3).a (Fin.last _) (ExtSimplex.vertex 0) +
      (p.1.1 3).b (Fin.last _) (ExtSimplex.vertex 0)) / 2 = d)
    (h : IsSlab (n := 3) φ (p.1.2 0) o u a b) (hac : a < c) (hcd : c < d) (hdb : d < b)
    (e : Icc (0 : ℝ) 1 × N ≃ₜ V) {A : Set V}
    (he : ∀ q, e q ∉ A →
      IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡∂ 3)) ((𝓡∂ 1).prod (𝓡∂ 3)) ∞ e q ∧
        ((-Manifold.Orientation.icc 0 1).prod o).PreservesAt oV e q) :
    Continuous (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) ∧
    Function.Injective (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) ∧
    range (fun x => extend (slabMap 3 u (segmentIncl c d (e.symm x)))) =
      Prod.fst '' positiveFrames hφ C (1 / 2) (1 / 2) ∧
    ∀ x, x ∉ A →
      ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞
        (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) x ∧
      ∃ (B : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)))) ℝ
          (TangentSpace ((𝓡∂ 1).prod (𝓡∂ 3)) x))
        (hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4),
        B.orientation = oV.toFun x ∧
        (extend (slabMap 3 u (segmentIncl c d (e.symm x))), fun i : Fin 4 => extend
          (mfderiv ((𝓡∂ 1).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))
            (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) x (B (Fin.cast hfin.symm i)))) ∈
          positiveFrames hφ C (1 / 2) (1 / 2) := by
  have hc' := (height_half (p := p) 0).trans hc
  have hd' := (height_half (p := p) (Fin.last _)).trans hd
  have hlast : ∀ t : ℝ, (Pi.single 3 t : Fin 4 → ℝ) 3 = t := fun t =>
    Pi.single_eq_same (M := fun _ => ℝ) _ _
  have hmem : ∀ q : Icc (0 : ℝ) 1 × N, (segmentIncl c d q).1 ∈ Icc c d := fun q =>
    ((range_segmentIncl hcd).subset ⟨q, rfl⟩).1
  have hsm := (contMDiff_slabMap (n := 3) h.contMDiff).comp
    (contMDiff_segmentIncl (I := 𝓡∂ 3) (N := N) (c := c) (d := d))
  refine ⟨hsm.continuous.comp e.symm.continuous, fun x y hxy => ?_, ?_, fun x hx => ?_⟩
  · refine e.symm.injective (injective_segmentIncl hcd (Prod.ext ?_ ?_))
    · exact Pi.single_injective (M := fun _ : Fin 4 => ℝ) _ (congrArg Prod.snd hxy)
    · exact h.injective (congrArg Prod.fst hxy)
  · rw [h.fst_image_positiveFrames hC, hc', hd']
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hz := hmem (e.symm x)
      exact ⟨_, ⟨h.support_eq.ge ⟨segmentIncl c d (e.symm x),
        ⟨⟨hac.trans_le hz.1, hz.2.trans_lt hdb⟩, trivial⟩, rfl⟩,
        (congrArg (· ∈ Icc c d) (hlast _)).mpr hz⟩, rfl⟩
    · rintro _ ⟨y, ⟨hy, ht⟩, rfl⟩
      obtain ⟨z, -, rfl⟩ := h.support_eq.subset hy
      obtain ⟨q, rfl⟩ : z ∈ range (segmentIncl c d) :=
        (range_segmentIncl hcd).ge ⟨(congrArg (· ∈ Icc c d) (hlast z.1)).mp ht, trivial⟩
      exact ⟨e q, congrArg (fun q => extend (slabMap 3 u (segmentIncl c d q)))
        (e.symm_apply_apply q)⟩
  · obtain ⟨q, rfl⟩ := e.surjective x
    obtain ⟨hq, ho⟩ := he q hx
    have hcomp : (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) ∘ e =
        slabMap 3 u ∘ segmentIncl c d :=
      funext fun q => congrArg (fun q => slabMap 3 u (segmentIncl c d q)) (e.symm_apply_apply q)
    have hj : ContMDiffAt ((𝓡∂ 1).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) ∞
        (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) (e q) :=
      hq.contMDiffAt_of_comp (hcomp ▸ hsm q)
    have hz := hmem q
    obtain ⟨B, hB, q', hq'⟩ := exists_basis_slab h (z := segmentIncl c d q)
      ⟨hac.trans_le hz.1, hz.2.trans_lt hdb⟩
    have hseg : ((-Manifold.Orientation.icc 0 1).prod o).PreservesAt
        ((-Manifold.lineOrientation).prod o) (segmentIncl c d) q := by
      rw [Manifold.Orientation.neg_prod, Manifold.Orientation.neg_prod]
      exact Manifold.Orientation.preservesAt_neg_neg_iff.2 (preserves_segmentIncl o hcd q)
    obtain ⟨b₁, hb₁, hbB⟩ := exists_basis_of_preservesAt hseg (by simp) _ hB
    obtain ⟨b₂, hb₂, hb⟩ := ho.exists_basis rfl b₁ hb₁
    have hd₂ : ∀ i, mfderiv ((𝓡∂ 1).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ))
        (fun x => slabMap 3 u (segmentIncl c d (e.symm x))) (e q) (b₂ i) =
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (slabMap 3 u)
            (segmentIncl c d q) (mfderiv ((𝓡∂ 1).prod (𝓡∂ 3)) (𝓘(ℝ, ℝ).prod (𝓡∂ 3))
              (segmentIncl c d) q (b₁ i)) := fun i => by
      have h1 := mfderiv_comp_apply q (hj.mdifferentiableAt (by simp))
        (hq.mdifferentiableAt (by simp)) (b₁ i)
      rw [hcomp] at h1
      exact (congrArg _ (hb i).symm).trans (h1.symm.trans (mfderiv_comp_apply q
        ((contMDiff_slabMap h.contMDiff).mdifferentiableAt (by simp))
        (contMDiff_segmentIncl.mdifferentiableAt (by simp)) (b₁ i)))
    have hfin : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3)) = 4 := by simp
    have hw : (extend (slabMap 3 u (segmentIncl c d q)), fun i => extend
        (mfderiv (𝓘(ℝ, ℝ).prod (𝓡∂ 3)) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) (slabMap 3 u)
          (segmentIncl c d q) (B i))) ∈ positiveFrames hφ C (1 / 2) (1 / 2) :=
      (mem_positiveFrames_iff hC).2 ⟨by
        rw [hc', hd']
        exact (congrArg (· ∈ Icc c d) (hlast _)).mpr hz, q', hq'⟩
    refine ⟨hj, b₂, hfin, hb₂, (congrArg (· ∈ positiveFrames hφ C (1 / 2) (1 / 2))
      (Prod.ext ?_ (funext fun i => ?_))).mp hw⟩
    · exact congrArg extend (congrFun hcomp q).symm
    · refine congrArg extend (Eq.trans ?_ (hd₂ _).symm)
      refine congrArg _ (Eq.trans ?_ (hbB _).symm)
      rw [Basis.reindex_apply]
      rfl

end Whole

/-- A slab over the filling of a surface, cut in the middle, is the arrow cell of a coloured copy of
the cylinder over the surface. -/
alias exists_colouredCobordism_of_isSlab := exists_filledCobordism_of_isSlab

/-- **The cylinder over a filled surface is a coloured cobordism**, between two coloured copies of
its filling.  The bounding 4-manifold is the product of a segment and the filling, and has signature
zero. -/
alias exists_colouredCobordism_cylinder := exists_filledCobordism_cylinder

end Supplements

end
