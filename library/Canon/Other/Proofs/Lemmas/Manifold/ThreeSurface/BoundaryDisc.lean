import Canon.Other.Proofs.Lemmas.Manifold.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Manifold.Surface.BoundaryCircle
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.ProductNeighbourhood
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Contractible

/-!
# Discs in the boundary bounded by a boundary circle of a surface

A disc in the boundary of a 3-manifold that meets a smooth two-sided surface exactly in its rim
has, once collars of the boundary are given, a neighbourhood in the boundary that is contractible
and is the disc together with a half-collar of the rim on which the function cutting out the
surface is negative.

## Main definitions

* `IsBoundaryDisc`: a disc in the boundary that meets a set exactly in its rim.
* `IsSurfaceCollar`: a smooth collar of the boundary that preserves a given set.

## Main results

* `IsBoundaryDisc.exists_collar`: the neighbourhood.
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- A disc in the boundary of `M` that meets `S` exactly in its rim. -/
structure IsBoundaryDisc (S : Set M) (g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M) :
    Prop where
  isEmbedding : IsEmbedding g
  range_subset : range g ⊆ manifoldBoundary 3 M
  preimage_eq : g ⁻¹' S = {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | ‖p.1‖ = 1}

/-- The rim of a disc. -/
def discRim (g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M) : Set M :=
  g '' {p | ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1}

/-- A smooth collar `c` of the boundary, with projection `ρ` and height `τ`, along which membership
of `S` does not change. -/
structure IsSurfaceCollar [ChartedSpace (EuclideanHalfSpace 3) M] (S : Set M)
    (c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) (ρ : M → M) (τ : M → ℝ) : Prop where
  isOpenEmbedding : IsOpenEmbedding c
  smooth_proj : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ρ (range c)
  smooth_height : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ (range c)
  proj_apply : ∀ p, ρ (c p) = p.1
  height_apply : ∀ p, τ (c p) = p.2
  apply_zero : ∀ a : manifoldBoundary 3 M, c (a, ⟨0, by simp⟩) = a
  mem_iff : ∀ p, c p ∈ S ↔ (p.1 : M) ∈ S
  injective_mfderiv : ∀ z ∈ range c, ∀ v : EuclideanSpace ℝ (Fin 3),
    mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z v = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ z v = (0 : ℝ) → v = 0

/-- A collar whose height is a fixed multiple of the parameter gives one whose height is the
parameter. -/
theorem IsSurfaceCollar.of_scaled [ChartedSpace (EuclideanHalfSpace 3) M] {S : Set M}
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ} {ε : ℝ} (hε : 0 < ε)
    (hco : IsOpenEmbedding c) (hρs : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ ρ (range c))
    (hτs : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ τ (range c)) (hρ : ∀ p, ρ (c p) = p.1)
    (hτ : ∀ p, τ (c p) = ε * p.2) (h0 : ∀ a : manifoldBoundary 3 M, c (a, ⟨0, by simp⟩) = a)
    (hS : ∀ p, c p ∈ S ↔ (p.1 : M) ∈ S)
    (hinj : ∀ z ∈ range c, ∀ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) (𝓡∂ 3) ρ z v = 0 → mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) τ z v = (0 : ℝ) → v = 0) :
    IsSurfaceCollar S c ρ (ε⁻¹ • τ) where
  isOpenEmbedding := hco
  smooth_proj := hρs
  smooth_height := ((contMDiffOn_const (c := ε⁻¹)).mul hτs).congr fun _ _ => rfl
  proj_apply := hρ
  height_apply p := by
    show ε⁻¹ * τ (c p) = p.2
    rw [hτ, inv_mul_cancel_left₀ hε.ne']
  apply_zero := h0
  mem_iff := hS
  injective_mfderiv z hz v h1 h2 := hinj z hz v h1 (by
    rw [const_smul_mfderiv ((hτs.contMDiffAt (hco.isOpen_range.mem_nhds hz)).mdifferentiableAt
      (by simp)) ε⁻¹] at h2
    exact (mul_eq_zero.1 h2).resolve_left (inv_ne_zero hε.ne'))

namespace IsBoundaryDisc

variable {S : Set M} {g : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → M}

/-- The rim is the trace of the surface on the disc. -/
theorem rim_eq (hg : IsBoundaryDisc S g) : discRim g = range g ∩ S := by
  rw [discRim, ← hg.preimage_eq, image_preimage_eq_range_inter]

/-- A point of the disc is on the surface exactly when it is on the rim. -/
theorem apply_mem_iff (hg : IsBoundaryDisc S g) (p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :
    g p ∈ S ↔ ‖p.1‖ = 1 :=
  Set.ext_iff.mp hg.preimage_eq p

/-- The rim is path connected. -/
theorem isPathConnected_rim (hg : IsBoundaryDisc S g) : IsPathConnected (discRim g) := by
  refine IsPathConnected.image ?_ hg.isEmbedding.continuous
  refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.mpr ?_
  have : Subtype.val '' {p : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | ‖p.1‖ = 1} = sphere 0
      1 := by
    ext x
    simp only [mem_image, mem_ofPred_eq, mem_sphere_zero_iff_norm]
    exact ⟨fun ⟨p, hp, hpx⟩ => hpx ▸ hp,
      fun hx => ⟨⟨x, mem_closedBall_zero_iff.mpr hx.le⟩, hx, rfl⟩⟩
  rw [this]
  exact isPathConnected_sphere (by simp [← Module.finrank_eq_rank]) 0 zero_le_one

/-- The open part of the disc near a point is connected. -/
theorem isPreconnected_ball_image (hg : IsBoundaryDisc S g) (p : closedBall (0 : EuclideanSpace
    ℝ (Fin 2)) 1)
    (δ : ℝ) : IsPreconnected (g '' {q | (q : EuclideanSpace ℝ (Fin 2)) ∈ ball (p :
        EuclideanSpace ℝ (Fin 2)) δ ∩ ball 0 1}) := by
  refine IsPreconnected.image ?_ _ hg.isEmbedding.continuous.continuousOn
  refine IsEmbedding.subtypeVal.isInducing.isPreconnected_image.mp ?_
  have : Subtype.val '' {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | q.1 ∈ ball p.1 δ ∩
      ball 0 1}
      = ball p.1 δ ∩ ball 0 1 := by
    ext x
    exact ⟨fun ⟨q, hq, hqx⟩ => hqx ▸ hq, fun hx => ⟨⟨x, ball_subset_closedBall hx.2⟩, hx, rfl⟩⟩
  rw [this]
  exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected

variable [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]

/-- The rim is open in the set where the surface meets the boundary. -/
theorem exists_isOpen_inter_eq_rim [T2Space M] [CompactSpace M] (hS : IsSmoothTwoSidedSurface S)
    (hg : IsBoundaryDisc S g) :
    ∃ O : Set M, IsOpen O ∧ O ∩ S ∩ manifoldBoundary 3 M = discRim g := by
  set K : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' S
  have hK : HasArcs K := hS.isProperlyEmbeddedSurface.hasArcs_preimage_boundary
  have hsph : ∀ t : ℝ, ‖(!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2))‖ = 1 := fun t => by
    simp [EuclideanSpace.norm_eq, Fin.sum_univ_two]
  let rimPoint : ℝ → closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun t => ⟨!₂[Real.cos t, Real.sin t], mem_closedBall_zero_iff.mpr (hsph t).le⟩
  let G : ℝ → K := fun t => ⟨⟨g (rimPoint t), hg.range_subset (mem_range_self _)⟩,
    (hg.apply_mem_iff _).mpr (hsph t)⟩
  have hGc : Continuous G :=
    ((hg.isEmbedding.continuous.comp (Continuous.subtype_mk (by fun_prop) _)).subtype_mk
        _).subtype_mk _
  have hGr : (fun z : K => (z.1 : M)) '' range G = discRim g := by
    ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨rimPoint t, hsph t, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' : ‖p.1‖ = 1 := hp
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two, Real.sqrt_eq_one] at hp'
      simp only [Real.norm_eq_abs, sq_abs] at hp'
      obtain ⟨t, hc, hs⟩ : ∃ t, Real.cos t = p.1 0 ∧ Real.sin t = p.1 1 := by
        set x : ℂ := ⟨p.1 0, p.1 1⟩
        have hx : ‖x‖ = 1 := by
          rw [Complex.norm_eq_sqrt_sq_add_sq, hp', Real.sqrt_one]
        have hx0 : x ≠ 0 := fun h => by simp [h] at hx
        exact ⟨x.arg, by rw [Complex.cos_arg hx0, hx, div_one],
          by rw [Complex.sin_arg, hx, div_one]⟩
      refine ⟨G t, mem_range_self t, congrArg g (Subtype.ext ?_)⟩
      ext i
      fin_cases i <;> simp [rimPoint, hc, hs]
  have hopen : IsOpen (range G) := by
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨s, rfl⟩
    refine ⟨G '' Ioo (s - Real.pi) (s + Real.pi), image_subset_range _ _,
      hK.isOpen_image isOpen_Ioo hGc.continuousOn (fun a ha b hb hab => ?_),
      ⟨s, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, rfl⟩⟩
    have h := congrArg Subtype.val (hg.isEmbedding.injective (congrArg (fun z : K => (z.1 : M))
        hab))
    have h0 : Real.cos a = Real.cos b := by
      simpa [rimPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h1 : Real.sin a = Real.sin b := by
      simpa [rimPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
      (Real.Angle.cos_sin_inj h0 h1)
    have hk0 : k = 0 := by
      have hab' : |a - b| < 2 * Real.pi := abs_lt.mpr ⟨by linarith [ha.1, hb.2],
        by linarith [ha.2, hb.1]⟩
      rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at hab'
      have : |(k : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      exact Int.abs_lt_one_iff.mp (by exact_mod_cast this)
    simpa [hk0, sub_eq_zero] using hk
  obtain ⟨O', hO', hOG⟩ := isOpen_induced_iff.mp hopen
  obtain ⟨O, hO, rfl⟩ := isOpen_induced_iff.mp hO'
  refine ⟨O, hO, ?_⟩
  rw [← hGr, ← hOG]
  ext z
  exact ⟨fun h => ⟨⟨⟨z, h.2⟩, h.1.2⟩, h.1.1, rfl⟩,
    fun ⟨w, hw, hwz⟩ => hwz ▸ ⟨⟨hw, w.2⟩, w.1.2⟩⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The inside of the disc is open in the boundary. -/
theorem isOpen_inside [T2Space M] [CompactSpace M] (hg : IsBoundaryDisc S g)
    {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}
    (hc : IsSurfaceCollar S c ρ τ) :
    IsOpen (Subtype.val ⁻¹' (range g \ S) : Set (manifoldBoundary 3 M)) := by
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  let pl : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 2) := fun v => !₂[v 1, v 2]
  have hpl : Continuous pl := by fun_prop
  set V : Set (EuclideanSpace ℝ (Fin 3)) := {v | v 0 ∈ Ioo (0 : ℝ) 1 ∧ ‖pl v‖ < 1}
  have hV : IsOpen V := (isOpen_Ioo.preimage (by fun_prop)).inter
    (isOpen_lt hpl.norm continuous_const)
  classical
  let F : EuclideanSpace ℝ (Fin 3) → M := fun v =>
    if h : v ∈ V then c (⟨g ⟨pl v, mem_closedBall_zero_iff.mpr h.2.le⟩,
      hg.range_subset (mem_range_self _)⟩, ⟨v 0, h.1.1.le, h.1.2⟩) else g ⟨0, by simp⟩
  have hFc : ContinuousOn F V := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (hc.isOpenEmbedding.continuous.comp (Continuous.prodMk
      (Continuous.subtype_mk (hg.isEmbedding.continuous.comp (Continuous.subtype_mk
        (hpl.comp continuous_subtype_val) fun v => mem_closedBall_zero_iff.mpr v.2.2.le))
          fun v => hg.range_subset (mem_range_self _))
      (Continuous.subtype_mk (show Continuous fun v : V => (v : EuclideanSpace ℝ (Fin 3)) 0 by
        fun_prop) fun v => ⟨v.2.1.1.le, v.2.1.2⟩))).congr fun v => ?_
    simp [F, v.2, Function.comp]
  have hFi : InjOn F V := fun v hv w hw h => by
    simp only [F, dif_pos hv, dif_pos hw] at h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp (hc.isOpenEmbedding.injective h)
    have hp := congrArg Subtype.val (hg.isEmbedding.injective (congrArg Subtype.val h1))
    have h0 : v 0 = w 0 := congrArg Subtype.val h2
    ext i
    fin_cases i
    · exact h0
    · simpa [pl] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hp
    · simpa [pl] using congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hp
  have himg := (isOpen_image_and_subset_manifoldInterior
    isTopologicalManifoldWithBoundary_of_chartedSpace hV hFc hFi).1
  have heq : Subtype.val ⁻¹' (range g \ S) =
      (fun a : manifoldBoundary 3 M => c (a, ⟨1 / 2, by norm_num⟩)) ⁻¹' (F '' V) := by
    ext a
    constructor
    · rintro ⟨⟨p, hp⟩, haS⟩
      have hp1 : ‖p.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp p.2)
        fun h => haS (hp ▸ (hg.apply_mem_iff p).mpr h)
      have hpl : pl !₂[(1 / 2 : ℝ), p.1 0, p.1 1] = p.1 := by
        ext i
        fin_cases i <;> simp [pl]
      have hv : !₂[(1 / 2 : ℝ), p.1 0, p.1 1] ∈ V :=
        ⟨by norm_num, by rw [hpl]; exact hp1⟩
      refine ⟨_, hv, ?_⟩
      simp only [F, dif_pos hv, hpl]
      congr 1
      exact Prod.ext (Subtype.ext hp) (Subtype.ext (by simp))
    · rintro ⟨v, hv, he⟩
      simp only [F, dif_pos hv] at he
      have h1 : g ⟨pl v, mem_closedBall_zero_iff.mpr hv.2.le⟩ = (a : M) :=
        congrArg Subtype.val (congrArg Prod.fst (hc.isOpenEmbedding.injective he))
      exact ⟨⟨_, h1⟩, fun haS => hv.2.ne ((hg.apply_mem_iff
        ⟨pl v, mem_closedBall_zero_iff.mpr hv.2.le⟩).mp (h1.symm ▸ haS))⟩
  rw [heq]
  exact himg.preimage (hc.isOpenEmbedding.continuous.comp (by fun_prop))

/-- A disc in the boundary meeting a surface in its rim has a contractible neighbourhood in the
boundary, the disc with a collar of the rim, on which a function cutting out the surface is
positive exactly inside the disc. -/
theorem exists_collar [T2Space M] [CompactSpace M] (hS : IsSmoothTwoSidedSurface S)
    (hg : IsBoundaryDisc S g) {c : manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M}
    {τ : M → ℝ} (hc : IsSurfaceCollar S c ρ τ) :
    ∃ (U : Set M) (f : M → ℝ) (A : Set (manifoldBoundary 3 M)),
      IsOpen U ∧ ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f U ∧ S = {x ∈ U | f x = 0} ∧
      (∀ x ∈ S, ∃ v : EuclideanSpace ℝ (Fin 3), (x ∈ (𝓡∂ 3).boundary M → v 0 = 0) ∧
        mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f x v ≠ (0 : ℝ)) ∧
      IsOpen A ∧ Subtype.val ⁻¹' discRim g ⊆ A ∧
      (∀ a ∈ A, (a : M) ∈ U ∧ ((a : M) ∈ S → (a : M) ∈ discRim g) ∧
        (0 < f a ↔ (a : M) ∈ range g \ S)) ∧
      ContractibleSpace ↥(Subtype.val ⁻¹' range g ∪ A : Set (manifoldBoundary 3 M)) ∧
      IsPathConnected (A \ Subtype.val ⁻¹' range g) := by
  classical
  have hbdy : manifoldBoundary 3 M = (𝓡∂ 3).boundary M := manifoldBoundary_eq_boundary
  obtain ⟨hScl, U, f₀, hU, hf₀, hSf₀, hreg₀⟩ := id hS
  obtain ⟨ε, r, k₀, hε, hk₀, hk₀U, -, hr, hrk₀, hk₀0, hk₀b⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hScl hU hf₀ hSf₀ hreg₀
  obtain ⟨O, hO, hOrim⟩ := hg.exists_isOpen_inter_eq_rim hS
  have hmS : ∀ x, x ∈ S ↔ x ∈ U ∧ f₀ x = 0 := fun x => Set.ext_iff.mp hSf₀ x
  set E : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' range g
  set E₀ : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' (range g \ S)
  have hEcl : IsClosed E :=
    (isCompact_range hg.isEmbedding.continuous).isClosed.preimage continuous_subtype_val
  have hE₀ : IsOpen E₀ := hg.isOpen_inside hc
  have hsplit : ∀ P : Set (manifoldBoundary 3 M), IsPreconnected P → (∀ a ∈ P, (a : M) ∉ S) →
      P ⊆ E₀ ∨ P ⊆ Eᶜ := fun P hP hPS => by
    refine hP.subset_or_subset hE₀ hEcl.isOpen_compl
      (disjoint_left.mpr fun a ha ha' => ha' ha.1) fun a ha => ?_
    by_cases haE : (a : M) ∈ range g
    · exact .inl ⟨haE, hPS a ha⟩
    · exact .inr haE
  set A₀ : Set (manifoldBoundary 3 M) := Subtype.val ⁻¹' (k₀ '' {p | ((p.1 : S) : M) ∈ O})
  have hA₀ : IsOpen A₀ := (hk₀.isOpenMap _ (hO.preimage
    (continuous_subtype_val.comp continuous_fst))).preimage continuous_subtype_val
  -- a point of the rim, and a sign taken by the function next to it inside the disc
  let p₀ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have hp₀S : g p₀ ∈ S := (hg.apply_mem_iff p₀).mpr (by simp [p₀])
  obtain ⟨σ, hσ, δ, hδ, hδA, hδpos⟩ : ∃ σ : ℝ, σ * σ = 1 ∧ ∃ δ : ℝ, 0 < δ ∧
      (∀ q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, q.1 ∈ ball p₀.1 δ →
        g q ∈ k₀ '' {p | ((p.1 : S) : M) ∈ O}) ∧
      ∀ q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, q.1 ∈ ball p₀.1 δ ∩ ball 0 1 →
        0 < σ * f₀ (g q) := by
    have hp₀O : g p₀ ∈ O := by
      have h : g p₀ ∈ O ∩ S ∩ manifoldBoundary 3 M := hOrim.symm ▸ ⟨p₀, by simp [p₀], rfl⟩
      exact h.1.1
    have hnhds : g ⁻¹' (k₀ '' {p | ((p.1 : S) : M) ∈ O}) ∈ 𝓝 p₀ :=
      hg.isEmbedding.continuous.continuousAt.preimage_mem_nhds
        ((hk₀.isOpenMap _ (hO.preimage (continuous_subtype_val.comp continuous_fst))).mem_nhds
          ⟨_, hp₀O, hk₀0 ⟨g p₀, hp₀S⟩⟩)
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hnhds
    set P := g '' {q | (q : EuclideanSpace ℝ (Fin 2)) ∈ ball (p₀ : EuclideanSpace ℝ (Fin 2)) δ ∩
        ball 0 1}
    have hP : IsPreconnected P := hg.isPreconnected_ball_image p₀ δ
    have hPU : P ⊆ U := by
      rintro _ ⟨q, hq, rfl⟩
      exact hk₀U (image_subset_range _ _ (hsub hq.1))
    have hne : ∀ y ∈ P, f₀ y ≠ 0 := by
      rintro _ ⟨q, hq, rfl⟩ h0
      have hS' : g q ∈ S := (hmS _).mpr ⟨hk₀U (image_subset_range _ _ (hsub hq.1)), h0⟩
      exact ((hg.apply_mem_iff q).mp hS').not_lt (mem_ball_zero_iff.mp hq.2)
    have hcases : (∀ y ∈ P, 0 < f₀ y) ∨ ∀ y ∈ P, f₀ y < 0 := by
      by_contra! hcon
      obtain ⟨⟨a, ha, ha0⟩, b, hb, hb0⟩ := hcon
      obtain ⟨y, hy, hy0⟩ := hP.intermediate_value ha hb (hf₀.continuousOn.mono hPU) ⟨ha0, hb0⟩
      exact hne y hy hy0
    rcases hcases with h | h
    · exact ⟨1, one_mul 1, δ, hδ, fun q hq => hsub hq,
        fun q hq => by simpa using h _ ⟨q, hq, rfl⟩⟩
    · exact ⟨-1, by norm_num, δ, hδ, fun q hq => hsub hq,
        fun q hq => by simpa using h _ ⟨q, hq, rfl⟩⟩
  set f : M → ℝ := fun x => σ * f₀ x with hf
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hσabs : |σ| = 1 := by
    rcases mul_self_eq_one_iff.mp hσ with h | h <;> simp [h]
  let k : S × Ioo (-1 : ℝ) 1 → M := fun p => k₀ (p.1, ⟨σ * p.2, abs_lt.mp
    (by rw [abs_mul, hσabs, one_mul]; exact abs_lt.mpr p.2.2)⟩)
  have hkk₀ : ∀ p : S × Ioo (-1 : ℝ) 1, k₀ p = k (p.1, ⟨σ * p.2, abs_lt.mp
      (by rw [abs_mul, hσabs, one_mul]; exact abs_lt.mpr p.2.2)⟩) := fun p => by
    simp only [k, ← mul_assoc, hσ, one_mul]
  have hkc : Continuous k := hk₀.continuous.comp (continuous_fst.prodMk (by fun_prop))
  have hrk : ∀ s t, r (k (s, t)) = s ∧ f (k (s, t)) = ε * t := fun s t => by
    refine ⟨(hrk₀ _ _).1, ?_⟩
    show σ * f₀ (k₀ _) = ε * t
    rw [(hrk₀ _ _).2]
    linear_combination ε * (t : ℝ) * hσ
  have hkU : ∀ p, k p ∈ U := fun p => hk₀U (mem_range_self _)
  have hk0 : ∀ s : S, k (s, ⟨0, by simp⟩) = s := fun s => by
    simp only [k, mul_zero]
    exact hk₀0 s
  have hSk : ∀ s t, k (s, t) ∈ S ↔ (t : ℝ) = 0 := fun s t => by
    rw [hmS]
    have h := (hrk s t).2
    refine ⟨fun hh => ?_, fun hh => ⟨hkU _, ?_⟩⟩
    · have : ε * (t : ℝ) = 0 := by rw [← h]; show σ * f₀ _ = 0; rw [hh.2, mul_zero]
      exact (mul_eq_zero.mp this).resolve_left hε.ne'
    · rw [hh, mul_zero] at h
      exact (mul_eq_zero.mp h).resolve_left hσ0
  have hmemA : ∀ a : manifoldBoundary 3 M, a ∈ A₀ ↔
      ∃ s : S, (s : M) ∈ discRim g ∧ ∃ t, k (s, t) = (a : M) := fun a => by
    constructor
    · rintro ⟨p, hp, hpa⟩
      have hb : k₀ p ∈ (𝓡∂ 3).boundary M := by rw [hpa, ← hbdy]; exact a.2
      refine ⟨p.1, ?_, _, (hkk₀ p).symm.trans hpa⟩
      rw [← hOrim]
      exact ⟨⟨hp, p.1.2⟩, hbdy ▸ (hk₀b p.1 p.2).mp hb⟩
    · rintro ⟨s, hs, t, hst⟩
      exact ⟨_, show (s : M) ∈ O by rw [← hOrim] at hs; exact hs.1.1, hst⟩
  let SR : Set S := {s | (s : M) ∈ discRim g}
  have hSRb : ∀ (s : SR) t, k (s.1, t) ∈ manifoldBoundary 3 M := fun s t => by
    rw [hbdy]
    exact (hk₀b _ _).mpr (hbdy ▸ (hOrim.symm ▸ s.2 : (s.1 : M) ∈ O ∩ S ∩ _).2)
  let kb : SR × Ioo (-1 : ℝ) 1 → manifoldBoundary 3 M := fun p =>
    ⟨k (p.1.1, p.2), hSRb p.1 p.2⟩
  have hkbc : Continuous kb := by fun_prop
  have hSR : IsPathConnected (univ : Set SR) := by
    refine (IsEmbedding.subtypeVal.comp
        IsEmbedding.subtypeVal).isInducing.isPathConnected_iff.mpr ?_
    convert hg.isPathConnected_rim
    ext z
    refine ⟨fun ⟨s, _, hs⟩ => hs ▸ s.2, fun hz => ⟨⟨⟨z, ?_⟩, hz⟩, trivial, rfl⟩⟩
    rw [hg.rim_eq] at hz
    exact hz.2
  have hhalf : ∀ J : Set (Ioo (-1 : ℝ) 1), IsPathConnected J →
      IsPathConnected (kb '' (univ ×ˢ J)) := fun J hJ => (hSR.prod hJ).image hkbc
  set Hp := kb '' (univ ×ˢ {t : Ioo (-1 : ℝ) 1 | 0 < (t : ℝ)})
  set Hn := kb '' (univ ×ˢ {t : Ioo (-1 : ℝ) 1 | (t : ℝ) < 0})
  have hHp : IsPathConnected Hp := hhalf _ (by
    refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.mpr ?_
    convert (convex_Ioo (0 : ℝ) 1).isPathConnected ⟨1 / 2, by norm_num⟩
    ext t
    exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨hs, s.2.2⟩,
      fun ht => ⟨⟨t, by linarith [ht.1], ht.2⟩, ht.1, rfl⟩⟩)
  have hHn : IsPathConnected Hn := hhalf _ (by
    refine IsEmbedding.subtypeVal.isInducing.isPathConnected_iff.mpr ?_
    convert (convex_Ioo (-1 : ℝ) 0).isPathConnected ⟨-(1 / 2), by norm_num⟩
    ext t
    exact ⟨fun ⟨s, hs, hst⟩ => hst ▸ ⟨s.2.1, hs⟩,
      fun ht => ⟨⟨t, ht.1, by linarith [ht.2]⟩, ht.2, rfl⟩⟩)
  have hnotS : ∀ J : Set (Ioo (-1 : ℝ) 1), (∀ t ∈ J, (t : ℝ) ≠ 0) →
      ∀ a ∈ kb '' (univ ×ˢ J), (a : M) ∉ S := by
    rintro J hJ _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩ h
    exact hJ t ht ((hSk _ _).mp h)
  -- points of the collar, by the sign of the function
  have hclass : ∀ a ∈ A₀, (0 < f a → a ∈ Hp) ∧ (f a < 0 → a ∈ Hn) ∧
      (f a = 0 → (a : M) ∈ discRim g) := fun a ha => by
    obtain ⟨s, hs, t, hst⟩ := (hmemA a).mp ha
    have hfa : f a = ε * t := hst ▸ (hrk s t).2
    have hka : kb (⟨s, hs⟩, t) = a := Subtype.ext hst
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · exact ⟨(⟨s, hs⟩, t), ⟨trivial, show (0 : ℝ) < t by nlinarith⟩, hka⟩
    · exact ⟨(⟨s, hs⟩, t), ⟨trivial, show (t : ℝ) < 0 by nlinarith⟩, hka⟩
    · have ht : t = ⟨0, by simp⟩ :=
        Subtype.ext ((mul_eq_zero.mp (hfa ▸ h)).resolve_left hε.ne')
      rw [← hst, ht, hk0]
      exact hs
  -- the positive half is inside
  have hHpE : Hp ⊆ E₀ := by
    refine (hsplit Hp hHp.isConnected.isPreconnected (hnotS _ fun t ht => ht.ne')).resolve_right
      fun hout => ?_
    obtain ⟨θ, hθ0, hθ1⟩ : ∃ θ : ℝ, θ < 1 ∧ (1 - δ < θ ∧ 0 < θ) :=
      ⟨max (1 / 2) (1 - δ / 2), max_lt (by norm_num) (by linarith),
        lt_of_lt_of_le (by linarith) (le_max_right _ _),
        lt_of_lt_of_le (by norm_num) (le_max_left _ _)⟩
    let q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := ⟨θ • p₀.1,
        mem_closedBall_zero_iff.mpr (by
      simp [p₀, norm_smul, abs_of_pos hθ1.2, hθ0.le])⟩
    have hq : q.1 ∈ ball p₀.1 δ ∩ ball 0 1 := by
      refine ⟨?_, by simp [q, p₀, norm_smul, abs_of_pos hθ1.2, hθ0]⟩
      rw [mem_ball, dist_eq_norm, show q.1 - p₀.1 = (θ - 1) • p₀.1 by
        simp [q, sub_smul]]
      simp [p₀, norm_smul, abs_of_neg (sub_neg.mpr hθ0)]
      linarith [hθ1.1]
    let a : manifoldBoundary 3 M := ⟨g q, hg.range_subset (mem_range_self q)⟩
    exact hout ((hclass a (hδA q hq.1)).1 (hδpos q hq)) (mem_range_self q)
  -- the negative half is outside, as near the chosen point of the rim it is not inside
  have hHnE : Hn ⊆ Eᶜ := by
    refine (hsplit Hn hHn.isConnected.isPreconnected (hnotS _ fun t ht => ht.ne)).resolve_left
      fun hin => ?_
    obtain ⟨W, hW, hWg⟩ := isOpen_induced_iff.mp (hg.isEmbedding.isInducing.eq_induced ▸
      (isOpen_ball.preimage continuous_subtype_val :
        IsOpen {q : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 | q.1 ∈ ball p₀.1 δ}))
    let sp : S := ⟨g p₀, hp₀S⟩
    have hspW : k (sp, ⟨0, by simp⟩) ∈ W := by
      rw [hk0]
      exact (Set.ext_iff.mp hWg p₀).mpr (by simpa using hδ)
    obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.mp
      ((hkc.comp (Continuous.prodMk_right sp)).continuousAt.preimage_mem_nhds (hW.mem_nhds hspW))
    set u : ℝ := -(min (η / 2) (1 / 2)) with hu
    have hu1 : -1 < u ∧ u < 0 := ⟨by linarith [min_le_right (η / 2) (1 / 2 : ℝ)],
      neg_lt_zero.mpr (lt_min (half_pos hη) (by norm_num))⟩
    let t : Ioo (-1 : ℝ) 1 := ⟨u, hu1.1, by linarith [hu1.2]⟩
    have htW : k (sp, t) ∈ W := hηW (by
      rw [mem_ball, Subtype.dist_eq, Real.dist_eq, sub_zero]
      show |u| < η
      rw [abs_of_neg hu1.2]
      linarith [min_le_left (η / 2) (1 / 2 : ℝ)])
    obtain ⟨⟨q, hq⟩, hqS⟩ := hin ⟨(⟨sp, ⟨p₀, by simp [p₀], rfl⟩⟩, t), ⟨trivial, hu1.2⟩, rfl⟩
    have hqb : q.1 ∈ ball p₀.1 δ := (Set.ext_iff.mp hWg q).mp (show g q ∈ W from
      hq ▸ htW)
    have hq1 : ‖q.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp q.2)
      fun h => hqS (show k (sp, t) ∈ S from
        (show g q = k (sp, t) from hq) ▸ (hg.apply_mem_iff q).mpr h)
    have hpos : 0 < f (g q) := hδpos q ⟨hqb, mem_ball_zero_iff.mpr hq1⟩
    rw [hq, (hrk sp t).2] at hpos
    nlinarith [hu1.2]
  have hrimA : Subtype.val ⁻¹' discRim g ⊆ A₀ := fun a ha =>
    (hmemA a).mpr ⟨⟨a, (hg.rim_eq ▸ ha : (a : M) ∈ range g ∩ S).2⟩, ha, ⟨0, by simp⟩, hk0 _⟩
  have hfS : ∀ a ∈ A₀, (a : M) ∈ S → f a = 0 := fun a _ h => by
    rw [hmS] at h
    show σ * f₀ a = 0
    rw [h.2, mul_zero]
  have hpos : ∀ a ∈ A₀, 0 < f a ↔ (a : M) ∈ range g \ S := fun a ha => by
    refine ⟨fun h => hHpE ((hclass a ha).1 h), fun h => ?_⟩
    rcases lt_trichotomy (f a) 0 with h' | h' | h'
    · exact absurd h.1 (hHnE ((hclass a ha).2.1 h'))
    · exact absurd (hg.rim_eq ▸ (hclass a ha).2.2 h' : (a : M) ∈ range g ∩ S).2 h.2
    · exact h'
  have hneg : A₀ \ E = Hn := by
    ext a
    refine ⟨fun ha => ?_, fun ha => ⟨?_, hHnE ha⟩⟩
    · rcases lt_trichotomy (f a) 0 with h' | h' | h'
      · exact (hclass a ha.1).2.1 h'
      · exact absurd (hg.rim_eq ▸ (hclass a ha.1).2.2 h' : (a : M) ∈ range g ∩ S).1 ha.2
      · exact absurd ((hpos a ha.1).1 h').1 ha.2
    · obtain ⟨⟨s, t⟩, -, rfl⟩ := ha
      exact (hmemA _).mpr ⟨s.1, s.2, t, rfl⟩
  refine ⟨U, f, A₀, hU, contMDiffOn_const.mul hf₀, ?_, fun x hx => ?_, hA₀, hrimA,
    fun a ha => ⟨?_, fun h => (hclass a ha).2.2 (hfS a ha h), hpos a ha⟩, ?_, hneg ▸ hHn⟩
  · rw [hSf₀]
    ext x
    simp [hf, hσ0]
  · obtain ⟨v, hv0, hv⟩ := hreg₀ x hx
    refine ⟨v, hv0, ?_⟩
    have hd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) f₀ x := (hf₀.contMDiffAt (hU.mem_nhds
      ((hmS x).mp hx).1)).mdifferentiableAt (by simp)
    rw [show f = σ • f₀ from rfl, const_smul_mfderiv hd σ]
    exact mul_ne_zero hσ0 hv
  · obtain ⟨s, -, t, hst⟩ := (hmemA a).mp ha
    exact hst ▸ hkU _
  -- the disc with the collar retracts onto the disc along the collar
  set X : Set (manifoldBoundary 3 M) := E ∪ A₀
  set T : Set X := {x | x.1 ∈ A₀ ∧ f x.1 ≤ 0}
  set EX : Set X := {x | x.1 ∈ E}
  have hTc : IsClosed T := by
    refine ⟨?_⟩
    rw [show Tᶜ = Subtype.val ⁻¹' E₀ from ?_]
    · exact hE₀.preimage continuous_subtype_val
    ext x
    refine ⟨fun h => ?_, fun h h' => not_lt.mpr h'.2 ((hpos _ h'.1).2 h)⟩
    by_cases hx : x.1 ∈ A₀
    · exact (hpos _ hx).1 (lt_of_not_ge fun h' => h ⟨hx, h'⟩)
    · exact ⟨x.2.resolve_right hx, fun hS' => hx (hrimA (by
        show (x.1 : M) ∈ discRim g
        rw [hg.rim_eq]
        exact ⟨x.2.resolve_right hx, hS'⟩))⟩
  have hTm : ∀ x ∈ T, r x.1 ∈ S ∧ r x.1 ∈ discRim g ∧ |f x.1 / ε| < 1 ∧
      ∀ (h : r x.1 ∈ S) (h' : |f x.1 / ε| < 1),
        k (⟨r x.1, h⟩, ⟨f x.1 / ε, abs_lt.mp h'⟩) = x.1 := by
    intro x hx
    obtain ⟨s, hs, t, hst⟩ := (hmemA x.1).mp hx.1
    have hr' : r x.1 = s := hst ▸ (hrk s t).1
    have hft : f x.1 / ε = t := by rw [← hst, (hrk s t).2, mul_div_cancel_left₀ _ hε.ne']
    refine ⟨hr' ▸ s.2, hr' ▸ hs, by rw [hft]; exact abs_lt.mpr t.2, fun h h' => ?_⟩
    refine Eq.trans ?_ hst
    exact congrArg k (Prod.ext (Subtype.ext hr') (Subtype.ext hft))
  have hsmall : ∀ (u : unitInterval) (x : X), x ∈ T →
      (1 - (u : ℝ)) * (f x.1 / ε) ∈ Ioo (-1 : ℝ) 1 := fun u x hx => by
    refine abs_lt.mp (lt_of_le_of_lt ?_ (hTm x hx).2.2.1)
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr u.2.2)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith [u.2.1])
  let H : unitInterval × X → X := fun p =>
    if p.2 ∈ EX then p.2 else if hx : p.2 ∈ T then
      ⟨kb (⟨⟨r p.2.1, (hTm _ hx).1⟩, (hTm _ hx).2.1⟩, ⟨_, hsmall p.1 _ hx⟩),
        .inr ((hmemA _).mpr ⟨_, (hTm _ hx).2.1, _, rfl⟩)⟩
    else p.2
  have hHT : ∀ (u : unitInterval) (x : X) (hx : x ∈ T), ((H (u, x)).1 : M) =
      k (⟨r x.1, (hTm x hx).1⟩, ⟨_, hsmall u x hx⟩) := fun u x hx => by
    by_cases hxE : x ∈ EX
    · have hf0 : f x.1 = 0 := by
        refine le_antisymm hx.2 (not_lt.mp fun h => ?_)
        exact hHnE ((hclass _ hx.1).2.1 h) hxE
      simp only [H, if_pos hxE]
      refine ((hTm x hx).2.2.2 (hTm x hx).1 (hTm x hx).2.2.1).symm.trans ?_
      congr 3
      simp [hf0]
    · simp only [H, if_neg hxE, dif_pos hx]
      rfl
  have hHc : Continuous H := by
    rw [IsEmbedding.subtypeVal.continuous_iff, IsEmbedding.subtypeVal.continuous_iff,
      ← continuousOn_univ]
    have hcov : (univ : Set (unitInterval × X)) = Prod.snd ⁻¹' EX ∪ Prod.snd ⁻¹' T := by
      ext ⟨u, x⟩
      simp only [mem_univ, mem_union, mem_preimage, true_iff]
      by_cases hx : x.1 ∈ E
      · exact .inl hx
      · refine .inr ⟨x.2.resolve_left hx, not_lt.mp fun h => hx ?_⟩
        exact ((hpos _ (x.2.resolve_left hx)).1 h).1
    rw [hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      ((hEcl.preimage continuous_subtype_val).preimage continuous_snd)
      (hTc.preimage continuous_snd)
    · refine ((continuous_subtype_val.comp continuous_subtype_val).comp
        continuous_snd).continuousOn.congr fun p hp => ?_
      simp only [Function.comp_apply, H, if_pos (show p.2 ∈ EX from hp)]
    · rw [continuousOn_iff_continuous_domRestrict]
      have hxr : Continuous fun p : ↥(Prod.snd ⁻¹' T : Set (unitInterval × X)) => (p.1.2.1 : M) :=
        by fun_prop
      have hrange : ∀ p : ↥(Prod.snd ⁻¹' T : Set (unitInterval × X)),
          (p.1.2.1 : M) ∈ range k₀ := fun p => by
        obtain ⟨s, -, t, hst⟩ := (hmemA _).mp p.2.1
        exact ⟨_, hst⟩
      have hrc : Continuous fun p : ↥(Prod.snd ⁻¹' T : Set (unitInterval × X)) => r p.1.2.1 :=
        hr.continuousOn.comp_continuous hxr hrange
      have hfc : Continuous fun p : ↥(Prod.snd ⁻¹' T : Set (unitInterval × X)) => f p.1.2.1 :=
        continuous_const.mul (hf₀.continuousOn.comp_continuous hxr fun p =>
          hk₀U (hrange p))
      refine (hkc.comp (Continuous.prodMk (hrc.subtype_mk fun p => (hTm _ p.2).1)
        (Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp
          (continuous_fst.comp continuous_subtype_val))).mul (hfc.div_const ε)))
          fun p => hsmall _ _ p.2))).congr fun p => ?_
      exact (hHT p.1.1 p.1.2 p.2).symm
  have hH0 : ∀ x, H (0, x) = x := fun x => by
    by_cases hxE : x ∈ EX
    · simp [H, hxE]
    · have hx : x ∈ T := ⟨x.2.resolve_left hxE, not_lt.mp fun h =>
        hxE ((hpos _ (x.2.resolve_left hxE)).1 h).1⟩
      refine Subtype.ext (Subtype.ext ((hHT 0 x hx).trans ?_))
      refine Eq.trans ?_ ((hTm x hx).2.2.2 (hTm x hx).1 (hTm x hx).2.2.1)
      congr 3
      simp
  have hH1 : ∀ x, (H (1, x)).1 ∈ E := fun x => by
    by_cases hxE : x ∈ EX
    · simp only [H, if_pos hxE]
      exact hxE
    · have hx : x ∈ T := ⟨x.2.resolve_left hxE, not_lt.mp fun h =>
        hxE ((hpos _ (x.2.resolve_left hxE)).1 h).1⟩
      show ((H (1, x)).1 : M) ∈ range g
      rw [hHT 1 x hx]
      convert (hg.rim_eq ▸ (hTm x hx).2.1 : r x.1 ∈ range g ∩ S).1 using 1
      refine Eq.trans ?_ (hk0 ⟨_, (hTm x hx).1⟩)
      congr 3
      simp
  have : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).contractibleSpace ⟨0,
        mem_closedBall_self zero_le_one⟩
  have : ContractibleSpace E := by
    let gb : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → manifoldBoundary 3 M :=
      fun p => ⟨g p, hg.range_subset (mem_range_self p)⟩
    have hgb : IsEmbedding gb := hg.isEmbedding.codRestrict _ _
    have hrange : range gb = E := by
      ext a
      exact ⟨fun ⟨p, hp⟩ => ⟨p, congrArg Subtype.val hp⟩, fun ⟨p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩
    exact (hgb.toHomeomorph.trans (Homeomorph.setCongr hrange)).symm.contractibleSpace
  let i : C(E, X) := ⟨fun a => ⟨a.1, .inl a.2⟩, by fun_prop⟩
  let ret : C(X, E) := ⟨fun x => ⟨(H (1, x)).1, hH1 x⟩, by fun_prop⟩
  have hom : (ContinuousMap.id X).Homotopic (i.comp ret) :=
    ⟨⟨⟨H, hHc⟩, hH0, fun x => rfl⟩⟩
  refine (contractible_iff_id_nullhomotopic X).mpr ?_
  obtain ⟨e, he⟩ := ((id_nullhomotopic E).comp_left ret).comp_right i
  exact ⟨e, hom.trans (by simpa using he)⟩

end IsBoundaryDisc

end Canon

end
