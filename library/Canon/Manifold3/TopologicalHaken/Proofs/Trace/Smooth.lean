/-
A function in general position whose zeros make a Haken surface.
-/
import Canon.Bridge.Proofs.CassonGordon.Surface
import Canon.Bridge.Proofs.Waldhausen.Sweep.SurfaceClasses
import Canon.Manifold3.SphereRecognition.Proofs.ListedGluing
import Canon.Manifold3.TopologicalHaken.Proofs.Assembly
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Parallel
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Pieces
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Push
import Canon.Manifold3.TopologicalHaken.Proofs.Trace.Surface

/-!
# The function to be traced

On a listed closed manifold that is Haken there is a continuous function in general position to
the tetrahedra whose zeros are injective on fundamental groups and carry an obstructed
homomorphism.  In a smooth structure in which a subdivision of the triangulation has smooth
simplices, almost every small level of a function with two copies of an injective surface as its
zeros crosses all these simplices.

## Main results

* `NormalSurfaces.Haken.hasObstructedHom_surface`
* `NormalSurfaces.Haken.exists_generic_level`
* `NormalSurfaces.Haken.exists_position`
-/

open Set Filter Topology Metric MeasureTheory
open Geometry (SimplicialComplex)
open AbstractSimplicialComplex
open scoped Manifold ContDiff

namespace NormalSurfaces.Haken

open Canon.CharacterVariety Canon.CharacterVariety.HandlebodyDensity in
/-- A surface of positive genus has an obstructed homomorphism: reading the first handle modulo
two does not lift to the dihedral group of order eight. -/
theorem hasObstructedHom_surface {X : Type} [TopologicalSpace X] {m : ℕ} (hm : 1 ≤ m)
    (φ : X ≃ₜ Canon.HandlebodyProfile.Surface m) : HasObstructedHom X := by
  obtain ⟨χ, hf⟩ := Canon.StandardSurface.exists_commHom (g := m)
    (fun k => if k = 0 then Multiplicative.ofAdd ((1, 0) : ZMod 2 × ZMod 2) else 1)
    (fun k => if k = 0 then Multiplicative.ofAdd ((0, 1) : ZMod 2 × ZMod 2) else 1)
  have hχ : ∀ ψ, WaldhausenSphere.Sweep.dihedralParity.comp ψ ≠ χ := fun ψ hψ => by
    set P := Canon.StandardSurface.loops m
    have hval : ∀ l, WaldhausenSphere.Sweep.dihedralParity (ψ l) = χ l := DFunLike.congr_fun hψ
    -- past the first handle the relation only multiplies equal factors
    have hlow : ∀ k, k < m → ψ (prefixProd P.y (k + 1)) =
        ψ (P.y 0) * (ψ (P.x 0))⁻¹ * ψ (prefixProd P.x (k + 1)) := fun k => by
      induction k with
      | zero => simp [prefixProd]
      | succ k ih =>
        intro hk
        have hs : WaldhausenSphere.Sweep.dihedralParity (ψ (P.s (k + 1))) = 1 := by
          rw [hval, (hf (k + 1) hk).2, if_neg k.succ_ne_zero]
        have hy : ψ (P.y (k + 1)) = ψ (P.x (k + 1)) := by
          simp only [Tuple.y, map_mul, map_inv]
          rw [WaldhausenSphere.Sweep.commute_of_dihedralParity_eq_one hs, mul_inv_cancel_right]
        rw [prefixProd_succ (n := k + 1), prefixProd_succ (n := k + 1), map_mul, map_mul, hy,
          ih (by omega), mul_assoc]
    have h := hlow (m - 1) (by omega)
    rw [Nat.sub_add_cancel hm, show prefixProd P.y m = prefixProd P.x m from
      Canon.StandardSurface.relation_loops, eq_comm, mul_eq_right, mul_inv_eq_one] at h
    simp only [Tuple.y, map_mul, map_inv, mul_inv_eq_iff_eq_mul] at h
    refine WaldhausenSphere.Sweep.dihedralParity_ne_of_commute ?_ ?_ h
    · rw [hval, (hf 0 hm).1, if_pos rfl]
    · rw [hval, (hf 0 hm).2, if_pos rfl]
  have h : HasObstructedHom (Canon.HandlebodyProfile.Surface m) :=
    ⟨_, _, inferInstance, inferInstance, inferInstance, inferInstance,
      WaldhausenSphere.Sweep.dihedralParity, _, χ,
      WaldhausenSphere.Sweep.surjective_dihedralParity, hχ⟩
  exact h.of_retraction (φ.symm : C(_, X)) (φ : C(X, _)) φ.apply_symm_apply

/-- Among the levels in an interval some crosses all simplices of a piecewise smooth function. -/
theorem exists_generic_level {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : SimplicialComplex ℝ E} (hR : R.faces.Finite) {F : E → ℝ}
    (hF : ∀ σ ∈ R.faces, ∀ x ∈ convexHull ℝ (σ : Set E), ∃ G : E → ℝ, ∃ V ∈ 𝓝 x,
      (∀ y ∈ V, ContDiffAt ℝ ∞ G y) ∧ EqOn G F (V ∩ convexHull ℝ (σ : Set E)))
    {a : ℝ} (ha : 0 < a) :
    ∃ τ ∈ Ioo (-a) a, ∀ σ ∈ R.faces, ∀ x ∈ Canon.openFace σ, F x = τ →
      ∃ w ∈ vectorSpan ℝ (σ : Set E), deriv (fun u : ℝ => F (x + u • w)) 0 ≠ 0 := by
  set N : Set ℝ := ⋃ σ ∈ R.faces, F '' {x ∈ Canon.openFace σ |
    ∀ w ∈ vectorSpan ℝ (σ : Set E), deriv (fun u : ℝ => F (x + u • w)) 0 = 0}
  have hN : volume N = 0 := (measure_biUnion_null_iff hR.countable).2 fun σ hσ =>
    volume_image_critical_face_eq_zero (hF σ hσ)
  obtain ⟨τ, hτ, hτN⟩ : ∃ τ ∈ Ioo (-a) a, τ ∉ N := by
    by_contra! hsub
    have := measure_mono_null (μ := volume) hsub hN
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith
  refine ⟨τ, hτ, fun σ hσ x hx hFx => ?_⟩
  by_contra! hw
  exact hτN (mem_biUnion hσ ⟨x, ⟨hx, hw⟩, hFx⟩)

variable {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]

/-- The parallel copies of a surface with a component that is no sphere, cut out by a regular
level, have an obstructed homomorphism. -/
theorem hasObstructedHom_level (o : Canon.ManifoldOrientation (𝓡 3) M) {g : M → ℝ}
    (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g)
    (hreg : ∀ y, g y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g y ≠ 0) {S : Set M}
    [LocallyConnectedSpace S] {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hZ : ∀ y, g y = 0 ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y) {z : M}
    (hz : z ∈ S)
    (hsph : IsEmpty (connectedComponentIn S z ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    HasObstructedHom {y | g y = 0} := by
  let t : Ioo (-1 : ℝ) 1 := ⟨t₀, by linarith [ht₀.1], ht₀.2⟩
  refine hasObstructedHom_parallel hc ht₀.1 hZ (t := t) rfl ⟨z, hz⟩ ?_
  set x := c (⟨z, hz⟩, t)
  have hx : g x = 0 := (hZ _).2 ⟨_, abs_of_pos ht₀.1, rfl⟩
  obtain ⟨m, hm⟩ := CassonGordon.exists_isOfType_component o hg hreg hx
  -- the component is that of the surface
  have hj : IsEmbedding fun s : S => c (s, t) := hc.isEmbedding.comp (isEmbedding_prodMkLeft t)
  let φ : connectedComponentIn {y | g y = 0} x ≃ₜ connectedComponentIn S z :=
    ((Homeomorph.setCongr (connectedComponentIn_parallel hc ht₀.1 hZ rfl ⟨z, hz⟩)).trans
      (hj.homeomorphImage (connectedComponent (⟨z, hz⟩ : S))).symm).trans
      ((IsEmbedding.subtypeVal.homeomorphImage _).trans
        (Homeomorph.setCongr (connectedComponentIn_eq_image hz).symm))
  obtain ⟨D, P, -, -, -, hP, ⟨e⟩⟩ := id hm
  obtain rfl := Finset.card_eq_zero.1 hP
  let k : connectedComponentIn {y | g y = 0} x ≃ₜ Surface.standard m :=
    e.trans ((Homeomorph.setCongr (by simp)).trans (Homeomorph.Set.univ _))
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · exact isEmptyElim (φ.symm.trans (k.trans (Homeomorph.setCongr Surface.standard_zero_eq_sphere)))
  · obtain ⟨d⟩ := Surface.nonempty_homeomorph_closedModel_standard m
    exact hasObstructedHom_surface hm0 (k.trans d.symm)

/-- **On a listed closed manifold that is Haken some function is in general position to the
tetrahedra and has injective, locally path connected zeros with an obstructed homomorphism.** -/
theorem exists_position {d : ℕ × List (List ℕ)}
    (g : TetrahedralGluing (Fin (tetraList d).length))
    (hd : Manifold3.IsTriangulatedClosedManifold d) (hg : g.numberList = listedGluing d)
    (h : IsHakenInput g) (hH : Manifold3.IsPi1Haken g.space) :
    ∃ f : g.space → ℝ, IsInGeneralPosition g f ∧ Manifold3.IsPi1Injective {x | f x = 0} ∧
      LocallyPathConnectedSpace {x | f x = 0} ∧ HasObstructedHom {x | f x = 0} := by
  obtain ⟨V, hlab, hVi, -, htwo, hconn, -⟩ := exists_listedTetrahedra hd
  obtain ⟨g', hg'⟩ := exists_isPairingOf hVi htwo
  obtain rfl : g = g' :=
    numberList_injective (hg.trans (hg'.numberList_eq_listedGluing hlab hVi htwo).symm)
  obtain ⟨e₀, he₀⟩ := hg'.exists_homeomorph hVi htwo hconn
  set K := spanComplex (range (tetraSet V))
  have hKspace : K.space = ⋃ i, closedFace (tetraSet V i) :=
    space_spanComplex.trans biUnion_range
  let e : g.space ≃ₜ K.space := e₀.trans (Homeomorph.setCongr hKspace.symm)
  have he : ∀ p, (e (Quot.mk _ p) : Fin (d.1 + 1) → ℝ) = IsPairingOf.toRealisation V p := he₀
  -- the manifold
  have hbd := TopManifold.isClosedManifold_iff_isTopologicalManifold.1 h.closed
  have := h.connected
  have := h.closed.1
  have := h.closed.2.1
  obtain ⟨x₀⟩ := (inferInstance : Nonempty g.space)
  classical
  let back : (Fin (d.1 + 1) → ℝ) → g.space := fun x =>
    if hx : x ∈ K.space then e.symm ⟨x, hx⟩ else x₀
  have hback : ∀ x : K.space, back x = e.symm x := fun x => dif_pos x.2
  have hbij : BijOn back K.space univ := by
    refine ⟨mapsTo_univ _ _, fun x hx y hy hxy => ?_, fun q _ => ⟨e q, (e q).2, ?_⟩⟩
    · rw [hback ⟨x, hx⟩, hback ⟨y, hy⟩] at hxy
      exact congrArg Subtype.val (e.symm.injective hxy)
    · rw [hback, e.symm_apply_apply]
  have hbackc : ContinuousOn back K.space := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact e.symm.continuous.congr fun x => (hback x).symm
  let := h.closed.chartedSpace
  obtain ⟨cs, R, hcs, hRf, hRspace, hRsub, hpieces⟩ :=
    exists_smoothStructure_pieces (finite_faces_spanComplex (F := range (tetraSet V))) hbij hbackc
  let := cs
  obtain ⟨S, U, u, ε, c, hU, hu, hε, hc, hcU, huc, hc0, hSc, hinj, hloc, z, hz, hsph⟩ :=
    exists_collared_surface hbd.2.2 hH
  obtain ⟨lev, a, ha, hlev, hlevels⟩ := exists_parallel_levels hU hu hε hc hcU huc hSc
  -- a level across all simplices
  obtain ⟨τ, hτ, hgen⟩ := exists_generic_level hRf (F := lev ∘ back) (fun σ hσ x hx => by
    obtain ⟨G, W, hW, hG, hGe, -⟩ := hpieces lev hlev σ hσ x hx
    exact ⟨G, W, hW, hG, hGe⟩) ha
  let F : g.space → ℝ := fun y => lev y - τ
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := hlev.sub contMDiff_const
  have hFpieces : ∀ σ ∈ R.faces, ∀ x ∈ convexHull ℝ (σ : Set (Fin (d.1 + 1) → ℝ)),
      ∃ G, ∃ W ∈ 𝓝 x, (∀ y ∈ W, ContDiffAt ℝ ∞ G y) ∧
        EqOn G (F ∘ back) (W ∩ convexHull ℝ (σ : Set (Fin (d.1 + 1) → ℝ))) :=
    fun σ hσ x hx => by
      obtain ⟨G, W, hW, hG, hGe, -⟩ := hpieces F hF σ hσ x hx
      exact ⟨G, W, hW, hG, hGe⟩
  have hFreg : ∀ σ ∈ R.faces, ∀ x ∈ Canon.openFace σ, F (back x) = 0 →
      ∃ w ∈ vectorSpan ℝ (σ : Set (Fin (d.1 + 1) → ℝ)),
        deriv (fun r : ℝ => F (back (x + r • w))) 0 ≠ 0 := fun σ hσ x hx h0 => by
    obtain ⟨w, hw, hd⟩ := hgen σ hσ x hx (sub_eq_zero.1 h0)
    exact ⟨w, hw, by simpa [F, Function.comp_def, deriv_sub_const] using hd⟩
  have hregular : ∀ y, F y = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) F y ≠ 0 := fun y hy h0 => by
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn (mem_univ y)
    obtain ⟨σ, hσ, hxσ⟩ := Canon.exists_face_mem_openFace R (hRspace ▸ hx : x ∈ R.space)
    obtain ⟨w, hw, hd⟩ := hFreg σ hσ x hxσ hy
    obtain ⟨G, W, hW, hG, hGe, hzero⟩ :=
      hpieces F hF σ hσ x (Canon.openFace_subset_convexHull σ hxσ)
    rw [show (fun r : ℝ => F (back (x + r • w))) = fun r : ℝ => (F ∘ back) (x + r • w) from rfl,
      deriv_line_eq hxσ hw hW ((hG x (mem_of_mem_nhds hW)).differentiableAt (by simp)) hGe,
      hzero h0] at hd
    exact hd rfl
  obtain ⟨t₀, ht₀, hZ⟩ := hlevels τ hτ
  have : CompactSpace S := isCompact_iff_compactSpace.1 hSc
  have hZ' : ∀ y, F y = 0 ↔ ∃ p, |(p.2 : ℝ)| = t₀ ∧ c p = y := fun y =>
    sub_eq_zero.trans (hZ y)
  refine ⟨F, isInGeneralPosition_of_hasRisingDirection hF.continuous
    (fun t y => F (back (FunOnFinite.linearMap ℝ ℝ (V t) y))) (fun t p => ?_) (fun t p hp => ?_),
    isPi1Injective_parallel hc hc0 hinj hZ', locallyPathConnectedSpace_parallel hc ht₀ hZ', ?_⟩
  · show F (back (IsPairingOf.toRealisation V ⟨t, p⟩)) = F _
    rw [← he, hback, e.symm_apply_apply]
  · refine hasRisingDirection_of_pieces hVi hRf hRspace hRsub hFpieces hFreg t p.2 ?_
    show F (back (IsPairingOf.toRealisation V ⟨t, p⟩)) = 0
    rw [← he, hback, e.symm_apply_apply]
    exact hp
  · obtain ⟨o⟩ := hH.2.2.2.1
    obtain ⟨o'⟩ := (isOrientableManifold_of_orientation hbd.1 o).isSmoothlyOrientable
      (n := 3) (M := g.space)
    exact hasObstructedHom_level o' hF hregular hc ht₀ hZ' hz hsph

end NormalSurfaces.Haken
