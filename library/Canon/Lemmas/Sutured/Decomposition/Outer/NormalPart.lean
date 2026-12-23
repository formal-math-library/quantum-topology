/-
The part of a vector along the normal of a decomposing surface, and the fibre normal.
-/
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.Manifold.TangentPullback
import Canon.Lemmas.Manifold.TangentSection
import Canon.Lemmas.Sutured.BoundaryCoordinate
import Canon.Sutured.DecomposingSurface

/-!
# The normal part along a decomposing surface

In the product neighbourhood of a decomposing surface a vector at a point of the surface has a
part along the fibres.  It is linear, continuous up to the boundary and positive on positive
normals, so a vector with non-negative normal part is opposite to none.  The velocity of the
fibres is itself a positive normal.  At a boundary point whether a vector with the boundary
condition is opposite to a given positive normal does not depend on the vector.

## Main definitions and results

* `Sutured.DecomposingSurface.normalPart`: the part along the fibres.
* `Sutured.DecomposingSurface.continuous_normalPart`: its continuity.
* `Sutured.DecomposingSurface.isPositiveNormal_fibreVelocity`: the fibre normal.
* `Sutured.DecomposingSurface.not_isPositiveMultiple_of_boundary`: opposition at the boundary.
-/

open Set Filter Bundle Manifold Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace Sutured

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)
private abbrev E2 : Type := EuclideanSpace ℝ (Fin 2)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

namespace SuturedManifold

variable (γ)

/-- The velocities along and across an annulus are values of the differential of the collar, the
first on a vector along the circle that is not zero. -/
theorem exists_velocity_eq_mfderiv_collar (i : Fin γ.numAnnuli) (z : Circle) (t : ℝ) :
    ∃ u : EuclideanSpace ℝ (Fin 1), u ≠ 0 ∧
      (show E3 from
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t) (u, (0 : ℝ)) ∧
      (show E3 from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z, s)) t (1 : ℝ)) =
          mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t) (0, (1 : ℝ)) := by
  have hz : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => z * Circle.exp s) 0 :=
    ((contMDiff_const.mul contMDiff_circleExp : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
      fun s : ℝ => z * Circle.exp s) 0).mdifferentiableAt (by simp)
  let u : EuclideanSpace ℝ (Fin 1) :=
    mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun s : ℝ => z * Circle.exp s) 0 (1 : ℝ)
  have hcol : MDifferentiableAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i)
      (z * Circle.exp 0, t) := ((γ.collar i).contMDiff _).mdifferentiableAt (by simp)
  have h₁ : (show E3 from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) =
        mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z * Circle.exp 0, t) (u, (0 : ℝ)) := by
    refine (DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
      (f := fun s : ℝ => ((z * Circle.exp s, t) : Circle × ℝ)) hcol
      (hz.prodMk mdifferentiableAt_const)) (1 : ℝ)).trans ?_
    refine congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z * Circle.exp 0, t)) ?_
    exact (DFunLike.congr_fun (mfderiv_prodMk hz mdifferentiableAt_const) (1 : ℝ)).trans
      (Prod.ext rfl (by simp [mfderiv_const]; rfl))
  rw [Circle.exp_zero, mul_one] at h₁
  refine ⟨u, fun hu => ?_, h₁, ?_⟩
  · obtain ⟨ν, hν⟩ := Manifold.exists_isOutwardPointing
      (γ.collar_subset i (mem_range_self (z, t)))
    obtain ⟨b, hb, -⟩ := γ.positive i z t ν hν
    refine b.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1) ((hb _).trans ?_)
    refine Eq.trans (h₁ : _) ?_
    rw [hu]
    exact map_zero _
  · refine (DFunLike.congr_fun (mfderiv_comp t (f := fun s : ℝ => ((z, s) : Circle × ℝ))
      (((γ.collar i).contMDiff _).mdifferentiableAt (by simp))
      (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) (1 : ℝ)).trans ?_
    refine congrArg (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (z, t)) ?_
    exact (DFunLike.congr_fun (mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id)
      (1 : ℝ)).trans (Prod.ext (by simp [mfderiv_const]; rfl) (by simp [mfderiv_id]; rfl))

end SuturedManifold

namespace DecomposingSurface

variable (S : DecomposingSurface γ)

/-- The part along the fibres of the product neighbourhood of a vector at a point of the surface. -/
def normalPart (x : S.Surface) (v : TangentSpace (𝓡∂ 3) (S.tube (x, 0))) : ℝ :=
  (show E2 × ℝ from
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)).inverse v).2

/-- The differential of the product neighbourhood is invertible. -/
theorem isInvertible_mfderiv_tube (p : S.Surface × ℝ) :
    (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube p).IsInvertible :=
  Manifold.isInvertible_mfderiv_of_bijective (S.isDecomposingTube.2.2.1 p)

/-- The normal part of an image under the differential of the neighbourhood. -/
theorem normalPart_mfderiv (x : S.Surface) (a : E2 × ℝ) :
    S.normalPart x (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) a) = a.2 :=
  congrArg (Prod.snd : E2 × ℝ → ℝ) ((S.isInvertible_mfderiv_tube _).inverse_apply_eq.2 rfl)

/-- The normal part is linear. -/
theorem normalPart_smul (x : S.Surface) (c : ℝ) (v : TangentSpace (𝓡∂ 3) (S.tube (x, 0))) :
    S.normalPart x (c • v) = c * S.normalPart x v := by
  rw [normalPart, map_smul]
  rfl

/-- The normal part is odd. -/
theorem normalPart_neg (x : S.Surface) (v : TangentSpace (𝓡∂ 3) (S.tube (x, 0))) :
    S.normalPart x (-v) = -S.normalPart x v := by
  rw [← neg_one_smul ℝ v, normalPart_smul, neg_one_mul]

/-- The normal part of a continuous family of vectors along the surface is continuous. -/
theorem continuous_normalPart {X : Type*} [TopologicalSpace X] {g : X → S.Surface}
    (hg : Continuous g) {σ : ∀ a, TangentSpace (𝓡∂ 3) (S.tube (g a, 0))}
    (hσ : Continuous fun a => (⟨S.tube (g a, 0), σ a⟩ : TangentBundle (𝓡∂ 3) M)) :
    Continuous fun a => S.normalPart (g a) (σ a) := by
  have h := (Manifold.continuousOn_inverse_mfderiv (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (f := S.tube)
    (γ := fun a => ((g a, 0) : S.Surface × ℝ)) (σ := σ) (s := univ)
    (fun a _ => (S.isDecomposingTube.1.contMDiffAt).of_le (by simp))
    (fun a _ => S.isInvertible_mfderiv_tube _) (hg.prodMk continuous_const).continuousOn
    hσ.continuousOn)
  rw [continuousOn_univ] at h
  have h2 := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ)).continuous.snd.comp
    (((contMDiff_snd : ContMDiff ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) 1
      (Prod.snd : S.Surface × ℝ → ℝ)).continuous_tangentMap le_rfl).comp h)
  refine h2.congr fun a => ?_
  show (tangentMap _ _ _ _).2 = _
  rw [tangentMap, mfderiv_snd]
  rfl

variable {S}

/-- A positive normal has positive normal part. -/
theorem IsPositiveNormal.normalPart_pos {ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hν : S.IsPositiveNormal ν) (x : S.Surface) : 0 < S.normalPart x (ν x) := by
  obtain ⟨a, ha, hav⟩ := hν.2.1 x
  rw [← hav, S.normalPart_mfderiv x a]
  exact ha

/-- A vector with non-negative normal part is opposite to no vector with positive one. -/
theorem not_isPositiveMultiple_neg {x : S.Surface} {v ν : TangentSpace (𝓡∂ 3) (S.tube (x, 0))}
    (hv : 0 ≤ S.normalPart x v) (hν : 0 < S.normalPart x ν) :
    ¬ SuturedManifold.IsPositiveMultiple v (-ν) := by
  rintro ⟨c, hc, rfl⟩
  rw [S.normalPart_smul, S.normalPart_neg] at hv
  nlinarith

variable (S)

/-- The velocity of the fibres along the surface. -/
def fibreVelocity (x : S.Surface) : TangentSpace (𝓡∂ 3) (S.tube (x, 0)) :=
  mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0) ((0, 1) : E2 × ℝ)

/-- The velocity of the fibres is the derivative of the fibres. -/
theorem fibreVelocity_eq (x : S.Surface) :
    S.fibreVelocity x = mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => S.tube (x, s)) 0 (1 : ℝ) := by
  refine Eq.symm ((DFunLike.congr_fun (mfderiv_comp (0 : ℝ)
    (f := fun s : ℝ => ((x, s) : S.Surface × ℝ))
    ((S.isDecomposingTube.1 _).mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) (1 : ℝ)).trans ?_)
  refine congrArg (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) S.tube (x, 0)) ?_
  exact (DFunLike.congr_fun (mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_id)
    (1 : ℝ)).trans (Prod.ext (by simp [mfderiv_const]; rfl) (by simp [mfderiv_id]; rfl))

/-- The edge of an annulus through a point of the boundary of the surface is followed by the
fibre. -/
theorem exists_fibreVelocity_eq_smul {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface)
    {i : Fin γ.numAnnuli} {z : Circle} {t : ℝ} (ht : t = 1 ∨ t = -1)
    (he : γ.collar i (z, t) = S.tube (x, 0)) :
    ∃ c : ℝ, (show E3 from S.fibreVelocity x) = c • (show E3 from
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) (fun s : ℝ => γ.collar i (z * Circle.exp s, t)) 0 (1 : ℝ)) := by
  classical
  let := boundaryCharts M
  have := isManifold_boundaryCharts M
  have : Nonempty (Circle × ℝ) := ⟨(z, t)⟩
  obtain ⟨hsm, -, -, hb, -, hfib, -⟩ := S.isDecomposingTube
  -- the fibre as a curve in the boundary
  let g : ℝ → (𝓡∂ 3).boundary M := fun s => ⟨S.tube (x, s), (hb (x, s)).2 hx⟩
  have hgM : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 3) ∞ fun s => (g s : M) :=
    hsm.comp (contMDiff_const.prodMk contMDiff_id)
  have hg : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ g := fun s =>
    (Manifold.contMDiffWithinAt_boundary_iff (m := 2) (cs := boundaryCharts M)
      (Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)).2 (hgM s)
  -- its lift through the collar
  have hP := γ.isLocalDiffeomorph_collarToBoundary i (z, t)
  have hg0 : γ.collarToBoundary i (z, t) = g 0 := Subtype.ext he
  let q : ℝ → Circle × ℝ := fun s => hP.localInverse (g s)
  have hq : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) ∞ q 0 :=
    (hg0 ▸ hP.localInverse_contMDiffAt).comp 0 (hg 0)
  have hqg : ∀ᶠ s in 𝓝 (0 : ℝ), γ.collar i (q s) = S.tube (x, s) := by
    have h := hP.localInverse_eventuallyEq_right
    rw [hg0] at h
    filter_upwards [(hg.continuous.tendsto 0).eventually h] with s hs
    exact congrArg Subtype.val hs
  have hq0 : q 0 = (z, t) :=
    (γ.collar_isEmbedding i).injective (hqg.self_of_nhds.trans he.symm)
  -- on the edge
  have hedge : ∀ᶠ s in 𝓝 (0 : ℝ), (q s).2 = t := by
    have htI : t ∈ Icc (-1 : ℝ) 1 := by rcases ht with rfl | rfl <;> norm_num
    have hann : S.tube (x, 0) ∈ γ.annuli := mem_iUnion.2 ⟨i, (z, t), htI, he⟩
    filter_upwards [hqg, Icc_mem_nhds (show (-1 : ℝ) < 0 by norm_num) zero_lt_one] with s hs hsI
    obtain ⟨hfp, hfm, hfa⟩ := hfib x hx s hsI
    obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 (hfa.2 hann)
    obtain rfl : j = i := by
      by_contra hne
      exact disjoint_left.1 (γ.collar_disjoint hne) ⟨p, hpe⟩ ⟨q s, hs⟩
    obtain rfl : p = q s := (γ.collar_isEmbedding j).injective (hpe.trans hs.symm)
    rcases ht with rfl | rfl
    · have hR := hfp.2 (he ▸ (γ.mem_rPlus_iff j _).2 le_rfl)
      rw [← hs, γ.mem_rPlus_iff] at hR
      exact le_antisymm hp.2 hR
    · have hR := hfm.2 (he ▸ (γ.mem_rMinus_iff j _).2 le_rfl)
      rw [← hs, γ.mem_rMinus_iff] at hR
      exact le_antisymm hR hp.1
  -- the velocities
  obtain ⟨u, hu, hH, -⟩ := γ.exists_velocity_eq_mfderiv_collar i z t
  let v : EuclideanSpace ℝ (Fin 1) × ℝ :=
    mfderiv 𝓘(ℝ, ℝ) ((𝓡 1).prod 𝓘(ℝ, ℝ)) q 0 (1 : ℝ)
  have hv2 : v.2 = 0 := by
    have h1 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s => (q s).2) 0 = 0 := by
      have h0 : (fun s => (q s).2) =ᶠ[𝓝 0] fun _ => t := hedge
      rw [h0.mfderiv_eq, mfderiv_const]
      rfl
    have h2 := mfderiv_comp (0 : ℝ) (g := (Prod.snd : Circle × ℝ → ℝ)) mdifferentiableAt_snd
      (hq.mdifferentiableAt (by simp))
    rw [show (Prod.snd : Circle × ℝ → ℝ) ∘ q = fun s => (q s).2 from rfl, h1, mfderiv_snd] at h2
    exact (DFunLike.congr_fun h2 (1 : ℝ)).symm
  obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)) hu v.1
  refine ⟨c, ?_⟩
  rw [S.fibreVelocity_eq]
  have hev : (fun s : ℝ => S.tube (x, s)) =ᶠ[𝓝 0] fun s => γ.collar i (q s) :=
    hqg.mono fun s hs => hs.symm
  rw [hH, hev.mfderiv_eq]
  refine ((DFunLike.congr_fun (mfderiv_comp (0 : ℝ) (g := γ.collar i)
    (((γ.collar i).contMDiff _).mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))) (1 : ℝ))).trans ?_
  have hvu : v = c • ((u, (0 : ℝ)) : EuclideanSpace ℝ (Fin 1) × ℝ) :=
    Prod.ext hc.symm (by simp [hv2])
  show mfderiv ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) (γ.collar i) (q 0) v = _
  rw [hq0, hvu]
  exact map_smul _ _ _

/-- **The fibre normal.**  The velocity of the fibres is a positive normal. -/
theorem isPositiveNormal_fibreVelocity : S.IsPositiveNormal S.fibreVelocity := by
  have hT : Continuous fun x : S.Surface => (⟨(x, 0), ((0, 1) : E2 × ℝ)⟩ :
      TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S.Surface × ℝ)) := by
    have h1 := (Bundle.contMDiff_zeroSection ℝ
      (TangentSpace (𝓡∂ 2) : S.Surface → Type _) (F := E2) (IB := 𝓡∂ 2) (n := 1)).continuous
    exact (contMDiff_equivTangentBundleProd_symm (I := 𝓡∂ 2) (I' := 𝓘(ℝ, ℝ)) (M := S.Surface)
      (M' := ℝ) (n := 1)).continuous.comp
      (h1.prodMk (continuous_const (y := (⟨0, 1⟩ : TangentBundle 𝓘(ℝ, ℝ) ℝ))))
  refine ⟨(S.isDecomposingTube.1.continuous_tangentMap (by simp)).comp hT,
    fun x => ⟨((0, 1) : E2 × ℝ), show (0 : ℝ) < 1 from one_pos, rfl⟩, fun x hx => ?_⟩
  have hb : (𝓡∂ 3).IsBoundaryPoint (S.tube (x, (0 : ℝ))) :=
    (S.isDecomposingTube.2.2.2.1 (x, 0)).2 hx
  have h0 : @id E3 (S.fibreVelocity x) 0 = 0 := by
    rw [S.fibreVelocity_eq]
    exact Manifold.mfderiv_apply_zero_eq_zero (((S.isDecomposingTube.1.comp
      (contMDiff_const.prodMk contMDiff_id)) 0).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint hb (1 : ℝ)
  refine ⟨fun h => ?_, fun _ h => ?_, fun i z t ht he => S.exists_fibreVelocity_eq_smul hx ht he⟩
  · exact h0.not_lt ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h).2
  · have := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 h).2
    change (-(@id E3 (S.fibreVelocity x))) 0 < 0 at this
    rw [PiLp.neg_apply, h0] at this
    linarith

variable {S}

/-- **Opposition at the boundary.**  If one vector with the boundary condition at a boundary
point of the surface is not opposite to a positive normal, no other one is. -/
theorem not_isPositiveMultiple_of_boundary (hT : γ.tori = ∅)
    {ν : ∀ x : S.Surface, TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hν : S.IsPositiveNormal ν)
    {x : S.Surface} (hx : x ∈ (𝓡∂ 2).boundary S.Surface)
    {v u : TangentSpace (𝓡∂ 3) (S.tube (x, 0))} (hv : γ.IsBoundaryVector _ v)
    (hu : γ.IsBoundaryVector _ u) (h : ¬ SuturedManifold.IsPositiveMultiple v (-ν x)) :
    ¬ SuturedManifold.IsPositiveMultiple u (-ν x) := by
  obtain ⟨hout, htan, hedge⟩ := hν.2.2 x hx
  rintro ⟨k, hk, hku⟩
  by_cases hA : S.tube (x, 0) ∈ γ.annuli
  · obtain ⟨i, ⟨z, t⟩, ht, he⟩ := mem_iUnion.1 hA
    obtain ⟨a, ha, hau⟩ := hu.2.2 i z t ht he
    obtain ⟨a', ha', hav⟩ := hv.2.2 i z t ht he
    refine h ⟨a' / a * k, mul_pos (div_pos ha' ha) hk, ?_⟩
    rw [mul_smul, ← hku]
    refine hav.trans ?_
    show a' • (_ : E3) = (a' / a) • (show E3 from u)
    rw [show (show E3 from u) = _ from hau, smul_smul, div_mul_cancel₀ _ ha.ne']
  · have hb := (S.isDecomposingTube.2.2.2.1 (x, 0)).2 hx
    rw [γ.boundary_eq, hT, union_empty] at hb
    rcases hb with (hR | hR) | hR
    · have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hu.1 ⟨hR, hA⟩))
      refine htan ⟨Or.inl hR, hA⟩ ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨h1.1, ?_⟩)
      have h2 := h1.2
      change (@id E3 u) 0 < 0 at h2
      rw [show @id E3 u = k • -(@id E3 (ν x)) from hku, PiLp.smul_apply, PiLp.neg_apply,
        smul_eq_mul] at h2
      show (-(@id E3 (ν x))) 0 < 0
      rw [PiLp.neg_apply]
      nlinarith
    · have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 (hu.2.1 ⟨hR, hA⟩))
      refine hout ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨h1.1, ?_⟩)
      have h2 := h1.2
      change (-(@id E3 u)) 0 < 0 at h2
      rw [show @id E3 u = k • -(@id E3 (ν x)) from hku, PiLp.neg_apply, PiLp.smul_apply,
        PiLp.neg_apply, smul_eq_mul] at h2
      show (@id E3 (ν x)) 0 < 0
      nlinarith
    · obtain ⟨i, p, hp, he⟩ := mem_iUnion.1 hR
      exact hA (mem_iUnion.2 ⟨i, p, Ioo_subset_Icc_self hp, he⟩)

end DecomposingSurface

end Sutured
