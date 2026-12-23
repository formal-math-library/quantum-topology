import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Charts

/-!
# A germ of collar of the boundary of a compact manifold

Let `M` be a compact Hausdorff manifold with boundary, modelled on the half-space of `ℝⁿ`, and
let the boundary `∂M` carry the restricted charts, which make it a manifold without boundary of
dimension `n - 1`.  There is a smooth map `c : [0, ∞) × ∂M → M` with `c (0, x) = x` which sends
the points with `t > 0` to interior points and whose differential at every point `(0, x)` is
bijective and sends the unit vector of the time direction to a vector pointing strictly inwards:
an inward push of `M` with positive normal speed (`Manifold.exists_contMDiff_normalSpeed_pos`),
restricted to the boundary.
-/

open scoped Manifold ContDiff Topology
open Set Function Module

namespace Manifold

open BoundaryStatement BoundaryChartChange

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]

/-- **A germ of collar.**  For a compact Hausdorff manifold `M` with boundary whose boundary
carries restricted charts, there is a smooth map `c : [0, ∞) × ∂M → M` with `c (0, x) = x`
which sends the points with `t > 0` to interior points of `M`, whose differential at the points
`(0, x)` is bijective, and whose velocity at time `0` points strictly inwards: its first
coordinate in the preferred chart at `x` is positive. -/
theorem exists_contMDiff_bijective_mfderiv_boundary [CompactSpace M]
    (cs : ChartedSpace (EuclideanSpace ℝ (Fin (n - 1))) ((𝓡∂ n).boundary M))
    (hcs : ChartsRestrict cs) :
    letI := cs
    ∃ c : EuclideanHalfSpace 1 × (𝓡∂ n).boundary M → M,
      ContMDiff ((𝓡∂ 1).prod (𝓡 (n - 1))) (𝓡∂ n) ∞ c ∧ (∀ x, c (halfLineMk 0, x) = x.1) ∧
      (∀ t x, 0 < halfLineCoord t → (𝓡∂ n).IsInteriorPoint (c (t, x))) ∧
      (∀ x, Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) (𝓡∂ n) c (halfLineMk 0, x))) ∧
      ∀ x, 0 < EuclideanSpace.proj (0 : Fin n) (mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) (𝓡∂ n) c
        (halfLineMk 0, x) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin (n - 1))))) := by
  let := cs
  obtain ⟨Ψ, hΨ, hΨ0, hΨint, hΨspeed⟩ := exists_contMDiff_normalSpeed_pos (n := n) (M := M)
  have hval : ContMDiff (𝓡 (n - 1)) (𝓡∂ n) ∞ (Subtype.val : (𝓡∂ n).boundary M → M) :=
    BoundaryChart.contMDiff_subtypeVal cs hcs
  suffices key : ∀ x : (𝓡∂ n).boundary M,
      Bijective (mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) (𝓡∂ n)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ n).boundary M => Ψ (p.1, p.2.1))
        (halfLineMk 0, x)) ∧
      0 < EuclideanSpace.proj (0 : Fin n) (mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) (𝓡∂ n)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ n).boundary M => Ψ (p.1, p.2.1))
        (halfLineMk 0, x) ((EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1)),
          (0 : EuclideanSpace ℝ (Fin (n - 1))))) from
    ⟨fun p => Ψ (p.1, p.2.1), hΨ.comp (contMDiff_fst.prodMk (hval.comp contMDiff_snd)),
      fun x => hΨ0 x.1, fun t x ht => hΨint t x.1 ht, fun x => (key x).1, fun x => (key x).2⟩
  intro x
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
  set D := mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) (𝓡∂ n)
    (fun p : EuclideanHalfSpace 1 × (𝓡∂ n).boundary M => Ψ (p.1, p.2.1)) (t₀, x) with hD
  have hΨd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (t₀, x.1) :=
    hΨ.mdifferentiableAt (by simp)
  have hvald : MDifferentiableAt (𝓡 (n - 1)) (𝓡∂ n)
      (Subtype.val : (𝓡∂ n).boundary M → M) x := hval.mdifferentiableAt (by simp)
  -- the differential of `(t, y) ↦ (t, y)` from `[0, ∞) × ∂M` to `[0, ∞) × M`
  have h1 : mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) ((𝓡∂ 1).prod (𝓡∂ n))
      (Prod.map id Subtype.val : EuclideanHalfSpace 1 × (𝓡∂ n).boundary M →
        EuclideanHalfSpace 1 × M) (t₀, x) =
      (mfderiv (𝓡∂ 1) (𝓡∂ 1) id t₀).prodMap
        (mfderiv (𝓡 (n - 1)) (𝓡∂ n) (Subtype.val : (𝓡∂ n).boundary M → M) x) :=
    mfderiv_prodMap mdifferentiableAt_id hvald
  have h2 : D = (mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (t₀, x.1)).comp
      (mfderiv ((𝓡∂ 1).prod (𝓡 (n - 1))) ((𝓡∂ 1).prod (𝓡∂ n))
        (Prod.map id Subtype.val : EuclideanHalfSpace 1 × (𝓡∂ n).boundary M →
          EuclideanHalfSpace 1 × M) (t₀, x)) :=
    mfderiv_comp (t₀, x) hΨd (mdifferentiableAt_id.prodMap hvald)
  -- the differential of the collar is the sum of the velocity and of the inclusion
  have h3 : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin (n - 1))),
      D (τ, w) = mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (t₀, x.1) (τ, insertZero n w) := by
    intro τ w
    rw [h2, h1, mfderiv_id]
    have hw := BoundaryChart.mfderiv_subtypeVal cs hcs x w
    exact congrArg (fun u : EuclideanSpace ℝ (Fin n) =>
      mfderiv ((𝓡∂ 1).prod (𝓡∂ n)) (𝓡∂ n) Ψ (t₀, x.1) (τ, u)) hw
  have hid : mfderiv (𝓡∂ n) (𝓡∂ n) (fun z : M => Ψ (t₀, z)) x.1 =
      ContinuousLinearMap.id ℝ (TangentSpace (𝓡∂ n) x.1) := by
    rw [show (fun z : M => Ψ (t₀, z)) = id from funext hΨ0]
    exact mfderiv_id
  have hsplit := fun (τ : EuclideanSpace ℝ (Fin 1)) (u : EuclideanSpace ℝ (Fin n)) =>
    mfderiv_prod_eq_add_apply
      (v := ((τ, u) : TangentSpace ((𝓡∂ 1).prod (𝓡∂ n)) (t₀, x.1))) hΨd
  -- the first coordinate of the differential
  have hfirst : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin (n - 1))),
      EuclideanSpace.proj (0 : Fin n) (D (τ, w)) = τ 0 * normalSpeed n Ψ x.1 := by
    intro τ w
    have hτ : τ = τ 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext i
      fin_cases i
      simp
    have hA : EuclideanSpace.proj (0 : Fin n)
        (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x.1)) t₀ τ) = τ 0 * normalSpeed n Ψ x.1 := by
      have h4 : mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x.1)) t₀ τ =
          τ 0 • mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x.1)) t₀
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        (congrArg (mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x.1)) t₀) hτ).trans (map_smul _ _ _)
      exact (congrArg (EuclideanSpace.proj (0 : Fin n)) h4).trans (map_smul _ _ _)
    have hB : EuclideanSpace.proj (0 : Fin n)
        (mfderiv (𝓡∂ n) (𝓡∂ n) (fun z : M => Ψ (t₀, z)) x.1 (insertZero n w)) = 0 :=
      (congrArg (EuclideanSpace.proj (0 : Fin n))
        (DFunLike.congr_fun hid (insertZero n w))).trans (insertZero_apply_zero w)
    refine (congrArg (EuclideanSpace.proj (0 : Fin n)) ((h3 τ w).trans (hsplit τ _))).trans
      ((map_add (EuclideanSpace.proj (0 : Fin n)) _ _).trans ?_)
    exact (congrArg₂ (· + ·) hA hB).trans (add_zero _)
  -- the differential on the vectors tangent to the boundary
  have hzero : ∀ w : EuclideanSpace ℝ (Fin (n - 1)), D (0, w) = insertZero n w := by
    intro w
    refine ((h3 0 w).trans (hsplit 0 _)).trans ?_
    have hA : mfderiv (𝓡∂ 1) (𝓡∂ n) (fun t => Ψ (t, x.1)) t₀ 0 = 0 := map_zero _
    have hB := DFunLike.congr_fun hid (insertZero n w)
    exact (congrArg₂ (· + ·) hA hB).trans (zero_add _)
  -- the differential is injective, hence bijective
  have hinj : Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    obtain ⟨τ, w⟩ := p
    have h0 : τ 0 * normalSpeed n Ψ x.1 = 0 :=
      (hfirst τ w).symm.trans
        ((congrArg (EuclideanSpace.proj (0 : Fin n)) hp).trans (map_zero _))
    have hτ0 : τ 0 = 0 := (mul_eq_zero.1 h0).resolve_right (hΨspeed x.1 x.2).ne'
    have hτ : τ = 0 := by
      ext i
      fin_cases i
      exact hτ0
    subst hτ
    have hw : insertZero n w = 0 := (hzero w).symm.trans hp
    have hw' : w = 0 := by
      have h5 := congrArg (dropZeroL n) hw
      rw [coe_dropZeroL, dropZero_insertZero] at h5
      exact h5.trans (map_zero (dropZeroL n))
    rw [hw']
    rfl
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin (n - 1))) =
      finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    have hn := NeZero.pos n
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin]
    omega
  refine ⟨⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) hrank).1 hinj⟩, ?_⟩
  have h1 := hfirst (EuclideanSpace.single 0 1) 0
  have h2 : (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 * normalSpeed n Ψ x.1 =
      normalSpeed n Ψ x.1 := by simp
  exact lt_of_lt_of_eq (hΨspeed x.1 x.2) (h1.trans h2).symm

end Manifold
