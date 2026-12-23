/-
An oriented compact 3-manifold has no Klein bottle among its boundary components.
-/
import Canon.Lemmas.CircleFibration.SolidKleinBottle
import Canon.Lemmas.SingularHomology.UniverseCongr
import Canon.Lemmas.TopManifold.RelativeFundamentalClassExists

/-!
# No boundary component of an oriented 3-manifold is a Klein bottle

The second integral homology of a Klein bottle vanishes.  If an open and closed part `Y` of the
boundary of a compact oriented manifold `M` of dimension `n + 1` has vanishing `H_n`, then the
relative fundamental class comes from a class of `H_{n+1}(M, ∂M ∖ Y)`.  Such a class vanishes
along a half ball about a point of `Y`, so it cannot restrict to generators at the interior points
of the half ball.

Route: instead of computing the boundary of the fundamental class, the exact sequence of the
triple `(M, ∂M, ∂M ∖ Y)` and the vanishing of the homology along a half ball.

## Main results

* `TopManifold.not_subsingleton_homology_boundary_part`: the top homology of an open and closed
  non-empty part of the boundary does not vanish.
* `TopManifold.not_isPresentation_inv_boundary`: no such part is a Klein bottle.
-/

open AlgebraicTopology CategoryTheory Set Topology
open scoped unitInterval

universe u

namespace TopManifold

/-- The values of an integral orientation of an open part of a manifold do not vanish in the
local homology of the manifold. -/
theorem map_val_rOrientation_ne_zero {M : Type u} [TopologicalSpace M] [T2Space M] {n : ℕ}
    {B : Set M} (hB : IsClosed B) (μ : ROrientation ℤ n ↥Bᶜ) (x : ↥Bᶜ)
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))) (hx : (x : M) ∈ e.source) :
    (relativeHomology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Bᶜ, M))
      (subset_univ ({x}ᶜ : Set ↥Bᶜ)) (subset_univ ({(x : M)}ᶜ : Set M)) (mapsTo_univ _ _)
      (mapsTo_val_compl_singleton x) n).hom (μ.toFun x).val ≠ 0 := by
  let E := ULift.{u} (EuclideanSpace ℝ (Fin n))
  have : FiniteDimensional ℝ E := ULift.moduleEquiv.symm.finiteDimensional
  have hE : Module.finrank ℝ E = n :=
    ULift.moduleEquiv.finrank_eq.trans finrank_euclideanSpace_fin
  obtain ⟨μ₀, h₀⟩ := homologyAlong.exists_bijective_smul_singleton_of_mem_source ℤ
    (E := E) (e.trans Homeomorph.ulift.symm.toOpenPartialHomeomorph) (x := (x : M))
    (by simpa using hx) hE
  have hbij := relativeHomology.bijective_map_val_compl_singleton ℤ hB x isClosed_singleton n
  intro h
  have hspan := LinearMap.span_singleton_apply_eq_top _ hbij.2 (μ.toFun x).span_eq_top
  rw [h, Submodule.span_zero_singleton] at hspan
  have : μ₀ = 0 := (Submodule.mem_bot ℤ).1 (hspan ▸ Submodule.mem_top)
  exact zero_ne_one (h₀.1 (a₁ := (0 : ℤ)) (a₂ := 1) (by simp [this]))

/-- **The top homology of a part of the boundary.**  An open and closed non-empty part `Y` of the
boundary of a compact oriented manifold of dimension `n + 2` has `H_{n+1}(Y; ℤ) ≠ 0`. -/
theorem not_subsingleton_homology_boundary_part {M : Type u} [TopologicalSpace M] [CompactSpace M]
    {n : ℕ} (hM : IsTopologicalManifold (n + 2) M)
    (μ : ROrientation ℤ (n + 2) ↥(manifoldBoundary (n + 2) M)ᶜ) {Y : Set M} (hY : IsClosed Y)
    (hYne : Y.Nonempty) (hsub : Y ⊆ boundary (n + 2) M)
    (hopen : IsOpen (Subtype.val ⁻¹' Y : Set ↥(boundary (n + 2) M))) :
    ¬ Subsingleton ((singularChainComplexB ℤ ↥Y).homology (n + 1)) := by
  intro hsing
  have := hM.t2Space
  obtain ⟨z, hz⟩ := exists_isRelativeFundamentalClass hM μ
  let B : Set M := manifoldBoundary (n + 2) M
  have hBc : IsClosed B :=
    isClosed_boundary_of_forall_exists_chart fun x => hM.exists_halfSpace_chart x
  -- the rest of the boundary is closed
  let D : Set M := B \ Y
  have hDc : IsClosed D := by
    obtain ⟨O, hO, hOY⟩ := isOpen_induced_iff.1 hopen
    have e : D = B \ O := by
      ext w
      refine and_congr_right fun hw => not_congr ?_
      exact (Set.ext_iff.1 hOY ⟨w, hw⟩).symm
    rw [e]
    exact hBc.sdiff hO
  -- the fundamental class comes from a class of the pair `(M, D)`
  have hDB : D ⊆ B := sdiff_subset
  have hrel : Subsingleton (relativeHomology ℤ B D hDB (n + 1)) := by
    have hiso : IsIso (relativeHomology.map ℤ (ContinuousMap.id M) (empty_subset Y) hDB
        (fun w hw => hsub hw) (mapsTo_empty _ _) (n + 1)) := by
      refine relativeHomology.isIso_map_excision' ℤ (Z := D) (O := Yᶜ) hDB (empty_subset Y)
        ?_ Set.sdiff_self.symm hY.isOpen_compl ?_ ?_ _ _ _
      · show Y = B \ (B \ Y)
        exact (sdiff_sdiff_cancel_left hsub).symm
      · rintro w ⟨hw, -⟩
        exact (hDc.closure_eq ▸ hw : w ∈ D).2
      · rintro w ⟨hw, hwB⟩
        exact ⟨hwB, hw⟩
    have hfa := relativeHomology.bijective_fromAbsolute_of_isEmpty ℤ (empty_subset Y) (n + 1)
    have hs : Subsingleton (relativeHomology ℤ Y ∅ (empty_subset Y) (n + 1)) :=
      hfa.2.subsingleton
    exact (ConcreteCategory.bijective_of_isIso (relativeHomology.map ℤ (ContinuousMap.id M)
      (empty_subset Y) hDB (fun w hw => hsub hw) (mapsTo_empty _ _) (n + 1))).2.subsingleton
  have hT := tripleShortComplex_shortExact ℤ (univ : Set M) B D (subset_univ _) hDB
  obtain ⟨z', hz'⟩ : ∃ z' : relativeHomology ℤ (univ : Set M) D (subset_univ _) (n + 2),
      (relativeHomology.map ℤ (ContinuousMap.id M) (subset_univ D) (subset_univ B)
        (mapsTo_univ _ _) (fun _ hw => hDB hw) (n + 2)).hom z' = z :=
    (ShortComplex.moduleCat_exact_iff _).1 (hT.homology_exact₃ (n + 2) (n + 1) rfl) z
      (hrel.elim (α := relativeHomology ℤ B D hDB (n + 1)) _ _)
  -- a half ball about a point of `Y`, away from the rest of the boundary
  obtain ⟨y, hy⟩ := hYne
  obtain ⟨Φ, hΦ, hΦ0⟩ := hsub hy
  let U : Set M := Φ.source ∩ Dᶜ
  have hU : IsOpen U := Φ.open_source.inter hDc.isOpen_compl
  let φ : U → EuclideanHalfSpace (n + 2) := fun w => Φ w
  have hφ : IsOpenEmbedding φ := Φ.isOpenEmbedding_restrict.comp
    (IsOpenEmbedding.inclusion (inter_subset_left : U ⊆ Φ.source)
      (hU.preimage continuous_subtype_val))
  obtain ⟨ε, hε, hball⟩ :=
    exists_pos_forall_closedBall_chart hU φ hφ ⟨y, hΦ, fun h => h.2 hy⟩
  obtain ⟨hK, hKc, hKU, hnhds⟩ := hball (ε / 2) (half_pos hε) (half_lt_self hε)
  set A : Set M := Subtype.val '' (φ ⁻¹' (Subtype.val ⁻¹'
    Metric.closedBall (φ ⟨y, hΦ, fun h => h.2 hy⟩).1 (ε / 2))) with hAdef
  have hAD : ∀ w ∈ A, w ∉ D := by
    rintro _ ⟨v, -, rfl⟩
    exact v.2.2
  have hzero := relativeHomology.isZero_compl_of_convex_of_boundary ℤ hU φ hφ hK hKc hKU
    ⟨_, Metric.mem_closedBall_self (half_pos hε).le, hΦ0⟩ (n + 2)
  -- an interior point of the half ball
  obtain ⟨k, -, hk0, hkY, -⟩ := exists_boundaryCollar hM
  let c : I → M := fun t => k (⟨y, hsub hy⟩, t)
  have hc0 : c 0 = y := hk0 _
  have hcc : Continuous c := by fun_prop
  obtain ⟨t, ht, htA⟩ : ∃ t : I, t ≠ 0 ∧ c t ∈ A := by
    have hA0 : A ∈ 𝓝 (c 0) := by rw [hc0]; exact hnhds
    obtain ⟨δ, hδ, hδA⟩ := Metric.mem_nhds_iff.1 (hcc.continuousAt.preimage_mem_nhds hA0)
    refine ⟨⟨min (δ / 2) 1, le_min (by linarith) zero_le_one, min_le_right _ _⟩, ?_, hδA ?_⟩
    · exact fun h => (lt_min (half_pos hδ) one_pos).ne' (congrArg Subtype.val h)
    · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
      simp only [Icc.coe_zero, sub_zero]
      rw [abs_of_pos (lt_min (half_pos hδ) one_pos)]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hw : c t ∉ B := fun h => ht (hkY _ _ h)
  obtain ⟨e, he⟩ : ∃ e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin (n + 2))),
      c t ∈ e.source := by
    by_contra h
    exact hw ((hM.mem_boundary_iff _).2 h)
  refine map_val_rOrientation_ne_zero hBc μ ⟨c t, hw⟩ e he ((hz ⟨c t, hw⟩).symm.trans ?_)
  -- the restriction factors through the homology along the half ball
  have hDA : MapsTo (ContinuousMap.id M) D Aᶜ := fun w hwD hwA => hAD w hwA hwD
  have e1 := congrArg (fun φ => φ.hom z') (relativeHomology.map_id_comp_map_id ℤ (subset_univ D)
    (subset_univ B) (subset_univ ({c t}ᶜ : Set M)) (mapsTo_univ _ _) (fun _ h => hDB h)
    (mapsTo_univ _ _) (mapsTo_id_compl_singleton_val ⟨c t, hw⟩) (mapsTo_univ _ _)
    (fun _ h h' => hw ((show _ = c t from h') ▸ hDB h)) (n + 2))
  have e2 := congrArg (fun φ => φ.hom z') (relativeHomology.map_id_comp_map_id ℤ (subset_univ D)
    (subset_univ Aᶜ) (subset_univ ({c t}ᶜ : Set M)) (mapsTo_univ _ _) hDA (mapsTo_univ _ _)
    (fun _ h => compl_subset_compl.2 (singleton_subset_iff.2 htA) h) (mapsTo_univ _ _)
    (fun _ h h' => hw ((show _ = c t from h') ▸ hDB h)) (n + 2))
  rw [← hz']
  refine e1.trans (e2.symm.trans ?_)
  rw [ModuleCat.hom_comp, LinearMap.comp_apply,
    (ModuleCat.subsingleton_of_isZero hzero).elim ((relativeHomology.map ℤ (ContinuousMap.id M)
      (subset_univ D) (subset_univ Aᶜ) (mapsTo_univ _ _) hDA (n + 2)).hom z') 0, map_zero]

/-- **No Klein bottle in the boundary.**  No open and closed non-empty part of the boundary of a
compact oriented 3-manifold is a Klein bottle, the mapping torus of the inversion of the
circle. -/
theorem not_isPresentation_inv_boundary {M : Type u} [TopologicalSpace M] [CompactSpace M]
    (hM : IsTopologicalManifold 3 M) (μ : ROrientation ℤ 3 ↥(manifoldBoundary 3 M)ᶜ) {Y : Set M}
    (hY : IsClosed Y) (hYne : Y.Nonempty) (hsub : Y ⊆ boundary 3 M)
    (hopen : IsOpen (Subtype.val ⁻¹' Y : Set ↥(boundary 3 M))) (q : Circle × ℝ → ↥Y) :
    ¬ MappingTorusB.IsPresentation (Homeomorph.inv Circle) q := by
  intro hq
  -- the model in the lowest universe
  let s : Setoid (Circle × ℝ) := ⟨MappingTorusB.SameOrbit (Homeomorph.inv Circle),
    fun a => MappingTorusB.SameOrbit.refl _ a, fun h => h.symm, fun h h' => h.trans h'⟩
  have hq₀ : MappingTorusB.IsPresentation (Homeomorph.inv Circle) (Quotient.mk s) :=
    ⟨isQuotientMap_quotient_mk', fun _ _ => Quotient.eq⟩
  have h := hq₀.subsingleton_homology_two_of_inv_circle
  have hs : Subsingleton (singularHomology ℤ 2 (Quotient s)) := h
  exact not_subsingleton_homology_boundary_part hM μ hY hYne hsub hopen
    ((singularHomologyCongr ℤ (hq.homeomorph hq₀) 2).toEquiv.subsingleton :)

end TopManifold
