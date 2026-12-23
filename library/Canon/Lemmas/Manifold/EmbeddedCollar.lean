/-
The smooth collar of an embedded boundary.
-/
import Canon.Lemmas.Manifold.InwardSpeed
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.SurfaceCollar

/-!
# The smooth collar of a boundary given by an embedding

Let `W` be a compact manifold with boundary, modelled on the half-space of `ℝ^(m + 1)`, and
`j : M → W` an embedding with injective differential of a compact `m`-manifold without boundary
onto the boundary of `W`.  Then `j` extends to a collar, an injective local diffeomorphism
`[0, ∞) × M → W`: an inward push of `W` with positive normal speed
(`Manifold.exists_contMDiff_normalSpeed_pos`) precomposed with `j` is a germ of collar, which is
squeezed into a tube on which it is injective.

## Main results

* `Manifold.isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary`: the inverse
  function theorem on the bottom of a half-open cylinder, in every dimension.
* `Manifold.exists_collar_of_embedding`: the collar.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Manifold

variable {m : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M]
  {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W]

/-- **The inverse function theorem on the bottom of a half-open cylinder.**  A smooth map
`c : [0, ∞) × M → W` into a manifold with boundary of dimension `m + 1`, `M` an `m`-manifold
without boundary, which maps the bottom near `(0, b)` into the boundary and has bijective
differential at `(0, b)`, is a local diffeomorphism at `(0, b)`. -/
theorem isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary
    {c : EuclideanHalfSpace 1 × M → W} (hc : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c)
    (b : M) (hb : Function.Bijective
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, b)))
    (hbd : ∀ᶠ b' in 𝓝 b, c (halfLineMk 0, b') ∈ (𝓡∂ (m + 1)).boundary W) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c (halfLineMk 0, b) := by
  set D := ProdOverHalfSpace.diffeomorph m (EuclideanHalfSpace 1 × M) ∞ with hD
  have hcomp : (c ∘ D.symm) ∘ D = c := by
    funext p
    simp
  have hsm : ContMDiff (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (c ∘ D.symm) := hc.comp D.symm.contMDiff
  have h1 : IsLocalDiffeomorphAt (𝓡∂ (m + 1)) (𝓡∂ (m + 1)) ∞ (c ∘ D.symm)
      (D (halfLineMk 0, b)) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_of_boundary hsm ?_ ?_
    · refine bijective_mfderiv_of_comp_isLocalDiffeomorphAt (D.isLocalDiffeomorph _)
        (by simp : (∞ : WithTop ℕ∞) ≠ 0) ((hsm _).mdifferentiableAt (by simp)) ?_
      rw [hcomp]
      exact hb
    · have hcont : ContinuousAt (fun y => (D.symm y).2) (D (halfLineMk 0, b)) :=
        (continuous_snd.comp D.symm.continuous).continuousAt
      have h2 : ∀ᶠ y in 𝓝 (D (halfLineMk 0, b)),
          c (halfLineMk 0, (D.symm y).2) ∈ (𝓡∂ (m + 1)).boundary W := by
        have h : ∀ᶠ b' in 𝓝 (D.symm (D (halfLineMk 0, b))).2,
            c (halfLineMk 0, b') ∈ (𝓡∂ (m + 1)).boundary W := by
          rw [Diffeomorph.symm_apply_apply]
          exact hbd
        exact hcont.eventually h
      filter_upwards [h2] with y hy hyb
      have h3 : D.symm y ∈ ((𝓡∂ 1).prod (𝓡 m)).boundary (EuclideanHalfSpace 1 × M) := by
        rw [← D.symm.image_boundary (by simp)]
        exact mem_image_of_mem _ hyb
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h3
      have h4 : (D.symm y).1 = halfLineMk 0 := by
        refine halfLine_ext ?_
        rw [halfLineCoord_mk, max_self]
        exact (mem_boundary_euclideanHalfSpace_iff _).1 h3.1
      have h5 : D.symm y = (halfLineMk 0, (D.symm y).2) := Prod.ext h4 rfl
      change c (D.symm y) ∈ (𝓡∂ (m + 1)).boundary W
      rw [h5]
      exact hy
  have h2 := D.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 h1
  rwa [hcomp] at h2

variable [T2Space W] [CompactSpace W] {j : M → W}

omit [IsManifold (𝓡 m) ∞ M] in
/-- **A germ of collar along an embedded boundary.**  An inward push of `W` restricted along a
smooth map `j` into the boundary with injective differential has bijective differential along
the bottom, and its velocity at time `0` points strictly inwards. -/
theorem exists_collar_germ_of_immersion (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hjb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (j x))
    (hjd : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x)) :
    ∃ c : EuclideanHalfSpace 1 × M → W,
      ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ (∀ x, c (halfLineMk 0, x) = j x) ∧
      ∀ x, Function.Bijective
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (halfLineMk 0, x)) := by
  obtain ⟨Ψ, hΨ, hΨ0, -, hΨspeed⟩ := exists_contMDiff_normalSpeed_pos (n := m + 1) (M := W)
  set c : EuclideanHalfSpace 1 × M → W := fun p => Ψ (p.1, j p.2) with hc
  have hcs : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c :=
    hΨ.comp (contMDiff_fst.prodMk (hj.comp contMDiff_snd))
  refine ⟨c, hcs, fun x => hΨ0 _, fun x => ?_⟩
  set t₀ : EuclideanHalfSpace 1 := halfLineMk 0 with ht₀
  set D := mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) c (t₀, x) with hD
  have hsplit : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin m)), D (τ, w) =
      mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀ τ +
        mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun z => Ψ (t₀, j z)) x w := fun τ w =>
    mfderiv_prod_eq_add_apply
      (v := ((τ, w) : TangentSpace ((𝓡∂ 1).prod (𝓡 m)) (t₀, x)))
      (hcs.mdifferentiableAt (by simp))
  have hzero : ∀ w : EuclideanSpace ℝ (Fin m),
      (mfderiv (𝓡 m) (𝓡∂ (m + 1)) (fun z => Ψ (t₀, j z)) x w :
          EuclideanSpace ℝ (Fin (m + 1))) = mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w := fun w => by
    rw [show (fun z => Ψ (t₀, j z)) = j from funext fun z => hΨ0 (j z)]
    rfl
  have hjz : ∀ w : EuclideanSpace ℝ (Fin m),
      EuclideanSpace.proj (0 : Fin (m + 1)) (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w) = 0 := fun w =>
    mfderiv_apply_zero_eq_zero (hj.mdifferentiableAt (by simp))
      (BoundarylessManifold.isInteriorPoint' x) (hjb x) w
  have hfirst : ∀ (τ : EuclideanSpace ℝ (Fin 1)) (w : EuclideanSpace ℝ (Fin m)),
      EuclideanSpace.proj (0 : Fin (m + 1)) (D (τ, w)) =
        τ 0 * normalSpeed (m + 1) Ψ (j x) := by
    intro τ w
    have hτ : τ = τ 0 • (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) := by
      ext i
      fin_cases i
      simp
    have hA : EuclideanSpace.proj (0 : Fin (m + 1))
        (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀ τ) =
        τ 0 * normalSpeed (m + 1) Ψ (j x) := by
      have h4 : mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀ τ =
          τ 0 • mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀
            (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) :=
        (congrArg (mfderiv (𝓡∂ 1) (𝓡∂ (m + 1)) (fun t => Ψ (t, j x)) t₀) hτ).trans
          (map_smul _ _ _)
      exact (congrArg (EuclideanSpace.proj (0 : Fin (m + 1))) h4).trans (map_smul _ _ _)
    refine (congrArg (EuclideanSpace.proj (0 : Fin (m + 1))) (hsplit τ w)).trans
      ((map_add (EuclideanSpace.proj (0 : Fin (m + 1))) _ _).trans ?_)
    exact (congrArg₂ (· + ·) hA ((congrArg _ (hzero w)).trans (hjz w))).trans (add_zero _)
  have hinj : Function.Injective D := by
    refine (injective_iff_map_eq_zero D).2 fun p hp => ?_
    obtain ⟨τ, w⟩ := p
    have h0 : τ 0 * normalSpeed (m + 1) Ψ (j x) = 0 :=
      (hfirst τ w).symm.trans
        ((congrArg (EuclideanSpace.proj (0 : Fin (m + 1))) hp).trans (map_zero _))
    have hτ : τ = 0 := by
      ext i
      fin_cases i
      exact (mul_eq_zero.1 h0).resolve_right (hΨspeed _ (hjb x)).ne'
    subst hτ
    have h1 : mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x w = 0 := by
      refine ((hzero w).symm.trans ?_).trans hp
      exact ((congrArg₂ (· + ·) (map_zero _) rfl).trans (zero_add _)).symm.trans
        (hsplit 0 w).symm
    have hw : w = 0 := hjd x (h1.trans (map_zero _).symm)
    rw [hw]
    rfl
  have hrank : finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m)) =
      finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) := by
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, add_comm]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := D.toLinearMap) hrank).1 hinj⟩

/-- **The collar of an embedded boundary.**  An embedding `j` with injective differential of a
compact manifold without boundary onto the boundary of a compact manifold `W` extends to an
injective local diffeomorphism of `[0, ∞) × M` into `W`. -/
theorem exists_collar_of_embedding [CompactSpace M] (hj : ContMDiff (𝓡 m) (𝓡∂ (m + 1)) ∞ j)
    (hji : Function.Injective j) (hjb : ∀ x, (𝓡∂ (m + 1)).IsBoundaryPoint (j x))
    (hjd : ∀ x, Function.Injective (mfderiv (𝓡 m) (𝓡∂ (m + 1)) j x)) :
    ∃ c : EuclideanHalfSpace 1 × M → W,
      IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c ∧ Function.Injective c ∧
      ∀ x, c (halfLineMk 0, x) = j x := by
  obtain ⟨c₀, hc₀s, hc₀0, hbij⟩ := exists_collar_germ_of_immersion hj hjb hjd
  have hloc : ∀ x, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀
      (halfLineMk 0, x) := fun x =>
    isLocalDiffeomorphAt_halfLine_prod_of_bijective_mfderiv_of_boundary hc₀s x (hbij x)
      (Eventually.of_forall fun x' => by rw [hc₀0]; exact hjb x')
  set S : Set (EuclideanHalfSpace 1 × M) := {halfLineMk 0} ×ˢ univ with hS
  have hScpt : IsCompact S := isCompact_singleton.prod isCompact_univ
  have hSeq : ∀ p ∈ S, p = (halfLineMk 0, p.2) := fun p hp => Prod.ext hp.1 rfl
  have hinjS : InjOn c₀ S := by
    intro p hp q hq h
    rw [hSeq p hp, hSeq q hq, hc₀0, hc₀0] at h
    rw [hSeq p hp, hSeq q hq, hji h]
  obtain ⟨T, hT, hinjT⟩ := hinjS.exists_mem_nhdsSet hScpt
    (fun p _ => hc₀s.continuous.continuousAt)
    (fun p hp => by rw [hSeq p hp]; exact (hloc p.2).exists_injOn)
  set O : Set (EuclideanHalfSpace 1 × M) :=
    {p | IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ c₀ p} with hO
  have hOo : IsOpen O := isOpen_iff_mem_nhds.2 fun p hp => by
    obtain ⟨Φ, hx, hΦ⟩ := hp
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  have hSO : S ⊆ O ∩ interior T := fun p hp =>
    ⟨by rw [hSeq p hp]; exact hloc p.2, subset_interior_iff_mem_nhdsSet.2 hT hp⟩
  obtain ⟨u, v, hu, -, hSu, hSv, huv⟩ := generalized_tube_lemma isCompact_singleton
    isCompact_univ (hOo.inter isOpen_interior) hSO
  obtain ⟨ε, hε, hεu⟩ := exists_halfLineCoord_lt_subset hu (hSu rfl)
  obtain ⟨κ, hκ, hκd, hκid, hκlt⟩ := exists_contDiff_squeeze hε
  have hκ0 : κ 0 = 0 := hκid 0 (by positivity)
  have hκmono : StrictMono κ := strictMono_of_deriv_pos hκd
  have hκnn : ∀ t, 0 ≤ t → 0 ≤ κ t := fun t ht => hκ0 ▸ hκmono.monotone ht
  set sq : EuclideanHalfSpace 1 × M → EuclideanHalfSpace 1 × M :=
    Prod.map (halfLineMap κ) id with hsq
  have hcoord : ∀ t : EuclideanHalfSpace 1,
      halfLineCoord (halfLineMap κ t) = κ (halfLineCoord t) :=
    fun t => halfLineCoord_map (hκnn _ (halfLineCoord_nonneg t))
  have hsqmem : ∀ p, sq p ∈ O ∩ interior T := fun p =>
    huv ⟨hεu _ (by
      change halfLineCoord (halfLineMap κ p.1) < ε
      rw [hcoord]
      exact hκlt _), hSv (mem_univ _)⟩
  refine ⟨c₀ ∘ sq, fun p => ?_, fun p q h => ?_, fun x => ?_⟩
  · exact IsLocalDiffeomorphAt.comp _ _
      (((isLocalDiffeomorph_halfLineMap_of_deriv_pos hκ hκd hκ0).prodMap
        (Diffeomorph.refl (𝓡 m) M ∞).isLocalDiffeomorph) p) (hsqmem p).1
  · exact injective_prodMap_halfLineMap hκmono hκ0
      (hinjT (interior_subset (hsqmem p).2) (interior_subset (hsqmem q).2) h)
  · have h0 : sq (halfLineMk 0, x) = (halfLineMk 0, x) := prodMap_halfLineMap_of_eq (by
      change κ (halfLineCoord (halfLineMk 0)) = halfLineCoord (halfLineMk 0)
      rw [halfLineCoord_mk_of_nonneg le_rfl, hκ0])
    rw [Function.comp_apply, h0, hc₀0]

end Manifold
