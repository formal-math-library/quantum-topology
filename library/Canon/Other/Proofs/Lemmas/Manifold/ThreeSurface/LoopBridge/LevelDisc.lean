import Canon.Other.Proofs.Lemmas.Manifold.PL.DiscZeroSet
import Canon.Other.Proofs.Lemmas.Manifold.PL.LoopTheorem
import Canon.Other.Proofs.Lemmas.Manifold.PL.SingularDisc
import Canon.Other.Proofs.Lemmas.Manifold.RisingZeroSet
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Disc
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Extension
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LoopBridge.Superlevel

/-!
# Compressing discs from null loops

A loop in a regular level of a smooth function which is null in the side above it but not null
after a map of the level to another space gives a smoothly embedded disc in that side, meeting the
level transversely in a rim with the same property: the loop theorem applies to a polyhedral side of
the level, and its disc, carried down to the level along a collar, is smoothed.

## Main results

* `IsPolyhedralSide.exists_polyhedral_disc`: the piecewise-linear disc;
* `exists_smooth_levelDisc_of_map`: the smooth disc, its rim not null after the map;
* `exists_smooth_levelDisc`: the smooth disc with rim not null in the level.
-/

open Set Geometry Filter Metric
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N]

/-- A loop in level zero of a polyhedral side's collar which bounds a disc in the side and collar
and is not null-homotopic after a map `ρ₀` of the level gives a piecewise-linear disc of the side,
the zero set near it of a function affine on the faces of a subdivision and zero at no vertex, with
rim in the graph and, once projected to the level, not null-homotopic after `ρ₀`. -/
theorem IsPolyhedralSide.exists_polyhedral_disc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {K : SimplicialComplex ℝ E} {h : E → N} {P : E → ℝ}
    {c : ℝ} {H : N → ℝ} {Φ : ℝ → N → N} {X : N → EuclideanSpace ℝ (Fin 3)} {δ₁ : ℝ} {Ω W : Set N}
    {π : N → E} (hS : IsPolyhedralSide K h P c H Φ X δ₁ Ω π) (hΩW' : Ω ⊆ W)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFC₀ : MapsTo F (closedBall 0 1) (interior (h '' K.space) ∪ Ω))
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) {Y : Type*} [TopologicalSpace Y]
    (ρ₀ : C({x // x ∈ W ∧ H x = 0}, Y)) (hnull : ¬ (ρ₀.comp γ).Nullhomotopic)
    {e : EuclideanSpace ℝ (Fin 2) ≃ₜ (Fin 2 → ℝ)} (he : e '' closedBall 0 1 = plBall 2)
    (hes : e '' sphere 0 1 = plSphere 1) :
    ∃ (K' : SimplicialComplex ℝ E) (G : E → ℝ) (j : (Fin 2 → ℝ) → E) (U : Set E),
      K'.faces.Finite ∧ IsSubdivision K' K ∧ (∀ v, G v ≠ 0) ∧ ContinuousOn j (plBall 2) ∧
      InjOn j (plBall 2) ∧ MapsTo j (plBall 2) K.space ∧
      (∀ q ∈ plSphere 1, vertexMap K P (j q) = c ∧ h (j q) ∈ Ω) ∧
      (∀ q ∈ plBall 2, vertexMap K P (j q) = c → q ∈ plSphere 1) ∧ IsOpen U ∧
      j '' plBall 2 = U ∩ {p | p ∈ K.space ∧ vertexMap K' G p = 0} ∧
      ∃ δ : C(plSphere 1, {x // x ∈ W ∧ H x = 0}),
        (∀ q, (δ q : N) = collarProjection H Φ (h (j q))) ∧ ¬ (ρ₀.comp δ).Nullhomotopic := by
  classical
  have hlevel : ∀ {p}, p ∈ plBoundary 3 K.space ↔ p ∈ K.space ∧ vertexMap K P p = c := fun {p} ↦
    Set.ext_iff.1 hS.plBoundary_eq p
  obtain ⟨V, hV, hVeq⟩ := continuousOn_iff'.1 hS.complex.continuousOn Ω hS.collar.isOpen
  set R := plBoundary 3 K.space ∩ V with hR
  have hRmem : ∀ p ∈ R, p ∈ K.space ∧ h p ∈ Ω := fun p hp ↦
    ⟨(hlevel.1 hp.1).1, (hVeq.superset ⟨hp.2, (hlevel.1 hp.1).1⟩).1⟩
  have hmemR : ∀ {p}, p ∈ K.space → vertexMap K P p = c → h p ∈ Ω → p ∈ R := fun {p} hp hpc hpΩ ↦
    ⟨hlevel.2 ⟨hp, hpc⟩, (hVeq.subset ⟨hpΩ, hp⟩).1⟩
  have hrS : ∀ p ∈ R, collarProjection H Φ (h p) ∈ W ∧ H (collarProjection H Φ (h p)) = 0 :=
    fun p hp ↦ (hS.collar.projection_mem (hRmem p hp).2).imp_left fun h ↦ hΩW' h
  let ρ : C(R, {x // x ∈ W ∧ H x = 0}) := ⟨fun p ↦ ⟨_, hrS p p.2⟩,
    ((hS.collar.contMDiffOn_projection.continuousOn.comp
      (hS.complex.continuousOn.mono fun p hp ↦ (hRmem p hp).1)
      fun p hp ↦ (hRmem p hp).2).domRestrict).subtype_mk _⟩
  let eS : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, plSphere 1) :=
    ⟨fun z ↦ ⟨e z, hes ▸ mem_image_of_mem e z.2⟩, by fun_prop⟩
  have hback : ∀ q ∈ plBall 2, e.symm q ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
    fun q hq ↦ by
      obtain ⟨p, hp, rfl⟩ := he.symm ▸ hq
      rwa [e.symm_apply_apply]
  -- the singular disc in the side
  set f := fun q ↦ sideLift K h π (F (e.symm q)) with hfdef
  have hFC : ∀ q ∈ plBall 2, F (e.symm q) ∈ interior (h '' K.space) ∪ Ω := fun q hq ↦
    hFC₀ (hback q hq)
  have hf : ContinuousOn f (plBall 2) := hS.continuousOn_sideLift.comp
    (hF.comp e.symm.continuous.continuousOn hback) hFC
  have hfK : MapsTo f (plBall 2) K.space := fun q hq ↦ by
    by_cases hi : F (e.symm q) ∈ h '' K.space
    · simp only [hfdef, sideLift_of_mem hi]; exact Function.invFunOn_mem hi
    · simp only [hfdef, sideLift_of_notMem hi]
      exact (hS.lift_mem _ ((hFC q hq).resolve_left fun h ↦ hi (interior_subset h))).1
  have hrim : ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      f (e z) ∈ R ∧ collarProjection H Φ (h (f (e z))) = γ z := fun z ↦ by
    have h0 : H (F z) = 0 := hγ z ▸ (γ z).2.2
    have hi : F z ∉ h '' K.space := fun ⟨p, hp, hpz⟩ ↦
      (hS.height_pos p hp).ne' (hpz ▸ h0)
    have hΩz : F z ∈ Ω := (hFC₀ (sphere_subset_closedBall z.2)).resolve_left
      fun h ↦ hi (interior_subset h)
    obtain ⟨h1, h2, h3⟩ := hS.lift_mem _ hΩz
    simp only [hfdef, e.symm_apply_apply, sideLift_of_notMem hi]
    exact ⟨hmemR h1 h2 h3, by rw [hS.projection_lift _ hΩz, hS.collar.projection_self h0, hγ]⟩
  have hfrim : MapsTo f (plSphere 1) R := fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := hes.symm ▸ hq
    exact (hrim ⟨p, hp⟩).1
  obtain ⟨g, hg, hgK, hgseg⟩ := exists_piecewiseAffine_singular_disc hS.complex.finite
    hS.isPLManifoldSet hV hf hfK hfrim
  have hgrim : ∀ w : plSphere 1, g w ∈ R := fun w ↦ hgseg w w.2 (right_mem_segment ℝ _ _)
  -- the loop theorem
  obtain ⟨j, hj, hess⟩ := exists_isPLDiscIn_isEssential hS.complex.finite hS.isPLManifoldSet hV
    (ρ₀.comp ρ)
    hg hgK hgrim fun δ hδ hnullδ ↦ by
      refine hnull ?_
      obtain ⟨y, hy⟩ := hnullδ.comp_left eS
      refine ⟨y, ContinuousMap.Homotopic.trans ?_ hy⟩
      have hcseg : ∀ q : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
          (1 - (q.1 : ℝ)) • f (e q.2) + (q.1 : ℝ) • g (e q.2) ∈ R := fun q ↦
        hgseg _ (eS q.2).2 ⟨_, _, by linarith [q.1.2.2], q.1.2.1, by ring, rfl⟩
      have hef : Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ f (e q.2) :=
        (hf.mono (plSphere_subset_plBall 1)).domRestrict.comp (eS.continuous.comp continuous_snd)
      have heg : Continuous fun q : I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 ↦ g (e q.2) :=
        (hg.1.mono (plSphere_subset_plBall 1)).domRestrict.comp (eS.continuous.comp continuous_snd)
      exact ⟨{
        toFun := fun q ↦ ρ₀ (ρ ⟨_, hcseg q⟩)
        continuous_toFun := ρ₀.continuous.comp <| ρ.continuous.comp (Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul hef).add
            ((continuous_subtype_val.comp continuous_fst).smul heg)) _)
        map_zero_left := fun z ↦ congrArg ρ₀ <| Subtype.ext (by
          show collarProjection H Φ (h _) = _
          simpa using (hrim z).2)
        map_one_left := fun z ↦ by
          show ρ₀ (ρ ⟨_, _⟩) = δ (eS z)
          rw [hδ]
          refine congrArg ρ₀ (congrArg ρ (Subtype.ext ?_))
          simp [eS] }⟩
  obtain ⟨K', G₀, j', hK', hsub, hG₀, hj', hess', U, hU, hUeq⟩ :=
    exists_disc_eq_zero_set hS.complex.finite hS.isPLManifoldSet ⟨V, hV, hR⟩ (ρ₀.comp ρ) hj hess
  have hjrim : ∀ q ∈ plSphere 1, j' q ∈ R := fun q hq ↦ hj'.rim_subset (mem_image_of_mem j' hq)
  have hjlev : ∀ q ∈ plBall 2, vertexMap K P (j' q) = c → q ∈ plSphere 1 := fun q hq he' ↦ by
    have hb : j' q ∈ j' '' plBall 2 ∩ plBoundary 3 K.space :=
      ⟨mem_image_of_mem j' hq, hlevel.2 ⟨hj'.mapsTo hq, he'⟩⟩
    rw [hj'.inter_plBoundary] at hb
    obtain ⟨q', hq', hqq⟩ := hb
    rwa [← hj'.injOn (plSphere_subset_plBall 1 hq') hq hqq]
  let δ : C(plSphere 1, {x // x ∈ W ∧ H x = 0}) := ρ.comp ⟨fun q ↦ ⟨j' q, hjrim q q.2⟩,
    ((hj'.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1)).domRestrict).subtype_mk _⟩
  exact ⟨K', G₀, j', U, hK', hsub, hG₀, hj'.isPiecewiseAffineOn.1, hj'.injOn, hj'.mapsTo,
    fun q hq ↦ ⟨(hlevel.1 (hjrim q hq).1).2, (hRmem _ (hjrim q hq)).2⟩, hjlev, hU, hUeq,
    δ, fun q ↦ rfl, hess'.not_nullhomotopic (isCompact_plSphere 1)
      (hj'.isPiecewiseAffineOn.1.mono (plSphere_subset_plBall 1))
      (hj'.injOn.mono (plSphere_subset_plBall 1)) (fun q ↦ hjrim q q.2) (δ := ρ₀.comp δ)
      fun q ↦ rfl⟩

/-- A loop in a regular zero level of a smooth function which bounds a disc in the side `0 ≤ H`
and is not null-homotopic after a map `ρ` of the level gives a smooth embedded disc in that side,
the regular zero set of a smooth function independent of `H` along the rim, meeting the level in a
rim that is not null-homotopic after `ρ`. -/
theorem exists_smooth_levelDisc_of_map {W : Set N} (hW : IsOpen W) {H : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) {Y : Type*} [TopologicalSpace Y]
    (ρ : C({x // x ∈ W ∧ H x = 0}, Y)) (hnull : ¬ (ρ.comp γ).Nullhomotopic) :
    ∃ (O : Set N) (G : N → ℝ) (φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
      (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0})),
      IsOpen O ∧ O ⊆ W ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O ∧ Continuous φ ∧
      Function.Injective φ ∧ range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y} ∧
      (∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      (∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      (∀ z, (δ z : N) = φ ⟨z, sphere_subset_closedBall z.2⟩) ∧ ¬ (ρ.comp δ).Nullhomotopic := by
  classical
  have : Nonempty N := ⟨F 0⟩
  set C := F '' closedBall 0 1
  have hC : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn hF
  have hCW : C ⊆ W := by rintro _ ⟨p, hp, rfl⟩; exact (hFW hp).1
  have hCS : IsCompact (C ∩ H ⁻¹' {0}) := hC.of_isClosed_subset
    ((hH.continuousOn.mono hCW).preimage_isClosed_of_isClosed hC.isClosed isClosed_singleton)
    inter_subset_left
  -- the collar and the polyhedral side
  obtain ⟨Φ, X, δ₀, Ω₀, hc, hCΩ, hΩW, -⟩ := exists_isFlowCollar hW hH hCS
    (fun x hx ↦ hCW hx.1) (fun x hx ↦ hreg x (hCW hx.1) hx.2) fun x hx ↦ hx.2
  obtain ⟨m, K, h, P, c, δ₁, Ω, π, hS, hΩ₀, hKW, hCsub⟩ := exists_isPolyhedralSide hW hH hc hΩW
    hC hCW (by rintro _ ⟨p, hp, rfl⟩; exact (hFW hp).2) fun x hx h0 ↦ hCΩ ⟨hx, h0⟩
  have hΩW' : Ω ⊆ W := hΩ₀.trans hΩW
  obtain ⟨e, he, hes⟩ := exists_homeomorph_disc_plBall
  obtain ⟨K', G₀, j, U, hK', hsub, hG₀, hjc, hjinj, hjK, hjrim, hjlev, hU, hUeq, δj, hδj,
      hess⟩ :=
    hS.exists_polyhedral_disc hΩW' hF (fun p hp ↦ hCsub (mem_image_of_mem F hp)) γ hγ ρ hnull he hes
  have hS' := hS.of_isSubdivision hK' hsub
  have hsp : K'.space = K.space := hsub.space_eq
  have hval : ∀ p ∈ K.space, vertexMap K' (vertexMap K P) p = vertexMap K P p := fun p hp ↦
    vertexMap_vertexMap hsub.exists_face P (hsp.symm ▸ hp)
  obtain ⟨O, g', hO, hOsub, hg', hmem, hrise⟩ := hS'.exists_rising_extension hG₀ hU
    fun p hp hpU hp0 ↦ by
      rw [hsp] at hp
      rw [hval p hp]
      refine (lt_or_eq_of_le (hS.le_level p hp)).imp id fun hpc ↦ ?_
      obtain ⟨q, hq, rfl⟩ := hUeq.superset ⟨hpU, hp, hp0⟩
      exact (hjrim q (hjlev q hq hpc.symm)).2
  have hOW : O ⊆ W := hOsub.trans (union_subset hΩW' fun y hy ↦ by
    obtain ⟨p, hp, rfl⟩ := interior_subset hy
    exact hKW (hsp ▸ hp))
  obtain ⟨φ₀, hφc, hφi, hφimg, hφH, hφrim⟩ := hS'.exists_disc_to_level hjc hjinj
    (fun q hq ↦ hsp.symm ▸ hjK hq)
    (fun q hq ↦ ⟨(hval _ (hjK (plSphere_subset_plBall 1 hq))).trans (hjrim q hq).1,
      (hjrim q hq).2⟩)
    (fun q hq he' ↦ hjlev q hq ((hval _ (hjK hq)).symm.trans he')) he hes
  -- smoothing
  have hDeq : φ₀ '' closedBall 0 1 = {x | x ∈ O ∧ g' x = 0 ∧ 0 ≤ H x} := by
    ext y
    rw [hφimg, mem_ofPred_eq, hmem y, hsp, mem_union, mem_ofPred_eq, hUeq]
    refine or_congr (iff_of_eq (congrArg (y ∈ h '' ·) (Set.ext fun p ↦ ?_))) ?_
    · exact ⟨fun h ↦ ⟨h.2.1, h.1, h.2.2⟩, fun h ↦ ⟨h.2.1, h.1, h.2.2⟩⟩
    · exact and_congr_right fun hy ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, (hS.lift_mem y hy).1, h.2⟩⟩
  have hD : IsCompact (φ₀ '' closedBall 0 1) := (isCompact_closedBall _ _).image_of_continuousOn hφc
  obtain ⟨N₁, G, Γ, hN₁, hN₁O, hG, hΓ, hΓ0, hΓi, hΓimg, hΓH, hΓrim, hGreg⟩ :=
    exists_smooth_zeroSet (E := EuclideanSpace ℝ (Fin 3)) hO hg' (hH.mono hOW) hD hDeq
      (fun x hx h0 ↦ by
        by_contra! hall
        exact hreg x (hOW (hDeq.subset hx).1) h0 (ContinuousLinearMap.ext hall))
      fun x hx ↦ by
        obtain ⟨hxO, hx0, hxH⟩ := hDeq.subset hx
        exact hrise x hxO hx0 hxH
  let φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N := fun p ↦ Γ 1 (φ₀ p)
  have hφcont : Continuous φ := hΓ.comp_continuous (continuous_const.prodMk hφc.domRestrict)
    fun p ↦ ⟨right_mem_Icc.2 zero_le_one, mem_image_of_mem φ₀ p.2⟩
  have hrange : range φ = {y | y ∈ N₁ ∧ G y = 0 ∧ 0 ≤ H y} := by
    rw [← hΓimg, image_image, image_eq_range]
  have hrim' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Γ t (φ₀ z) ∈ W ∧ H (Γ t (φ₀ z)) = 0 := fun t ht z ↦ by
    have hz := sphere_subset_closedBall z.2
    obtain ⟨h1, h2⟩ := hΓrim _ (mem_image_of_mem φ₀ hz)
      ((hφH z hz).2 (mem_sphere_zero_iff_norm.1 z.2)) t ht
    exact ⟨hOW h1, h2⟩
  let slide : C(I × sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}) :=
    ⟨fun q ↦ ⟨Γ q.1 (φ₀ q.2), hrim' _ q.1.2 q.2⟩,
      (hΓ.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
        (hφc.domRestrict.comp
          ((continuous_inclusion sphere_subset_closedBall).comp continuous_snd)))
        fun q ↦ ⟨q.1.2, mem_image_of_mem φ₀ (sphere_subset_closedBall q.2.2)⟩).subtype_mk _⟩
  refine ⟨N₁, G, φ, slide.comp ((ContinuousMap.const _ (1 : I)).prodMk (ContinuousMap.id _)),
    hN₁, hN₁O.trans hOW, hG, hφcont, fun p p' hpp ↦ Subtype.ext (hφi p.2 p'.2
      (hΓi (mem_image_of_mem φ₀ p.2) (mem_image_of_mem φ₀ p'.2) hpp)), hrange,
    fun p ↦ (hΓH _ (mem_image_of_mem φ₀ p.2)).trans (hφH p p.2),
    fun y hy ↦ ?_, fun y hy h0 ↦ ?_, fun z ↦ rfl, fun hnull₁ ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hrange.subset hy
    obtain ⟨w, hw, -⟩ := hGreg y h1 h2 h3
    exact ⟨w, hw.ne'⟩
  · obtain ⟨h1, h2, h3⟩ := hrange.subset hy
    obtain ⟨w, hw, hwH⟩ := hGreg y h1 h2 h3
    exact ⟨w, hwH h0, hw.ne'⟩
  -- the rim is essential
  refine hess ?_
  let eB : C(plSphere 1, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨fun q ↦ ⟨e.symm q, by
      obtain ⟨p, hp, hpq⟩ := hes.symm.subset q.2
      rw [← hpq, e.symm_apply_apply]
      exact hp⟩, by fun_prop⟩
  obtain ⟨y, hy⟩ := hnull₁.comp_left eB
  refine ⟨y, ContinuousMap.Homotopic.trans ⟨{
    toFun := fun q ↦ ρ (slide (q.1, eB q.2))
    continuous_toFun := by fun_prop
    map_zero_left := fun q ↦ congrArg ρ (Subtype.ext ?_)
    map_one_left := fun q ↦ rfl }⟩ hy⟩
  rw [hδj]
  show Γ 0 (φ₀ (e.symm q)) = collarProjection H Φ (h (j q))
  have hq := hφrim (e.symm q) (eB q).2
  rw [hΓ0, hq, e.apply_symm_apply]

/-- A loop in a regular zero level of a smooth function which bounds a disc in the side `0 ≤ H`
and is not null-homotopic in the level gives a smooth embedded disc in that side, the regular zero
set of a smooth function independent of `H` along the rim, meeting the level in a rim that is not
null-homotopic in it. -/
theorem exists_smooth_levelDisc {W : Set N} (hW : IsOpen W) {H : N → ℝ}
    (hH : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ H W)
    (hreg : ∀ x ∈ W, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    {F : EuclideanSpace ℝ (Fin 2) → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFW : MapsTo F (closedBall 0 1) {x | x ∈ W ∧ 0 ≤ H x})
    (γ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0}))
    (hγ : ∀ p, (γ p : N) = F p) (hnull : ¬ γ.Nullhomotopic) :
    ∃ (O : Set N) (G : N → ℝ) (φ : closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 → N)
      (δ : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, {x // x ∈ W ∧ H x = 0})),
      IsOpen O ∧ O ⊆ W ∧ ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ G O ∧ Continuous φ ∧
      Function.Injective φ ∧ range φ = {y | y ∈ O ∧ G y = 0 ∧ 0 ≤ H y} ∧
      (∀ p, H (φ p) = 0 ↔ ‖(p : EuclideanSpace ℝ (Fin 2))‖ = 1) ∧
      (∀ y ∈ range φ, ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      (∀ y ∈ range φ, H y = 0 → ∃ v : EuclideanSpace ℝ (Fin 3),
        mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H y v = (0 : ℝ) ∧ mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G y v ≠ (0 : ℝ)) ∧
      (∀ z, (δ z : N) = φ ⟨z, sphere_subset_closedBall z.2⟩) ∧ ¬ δ.Nullhomotopic :=
  exists_smooth_levelDisc_of_map hW hH hreg hF hFW γ hγ (ContinuousMap.id _) hnull

end Canon
