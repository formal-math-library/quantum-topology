/-
The class of the oriented simplices of a chart under a differentiable change of coordinates.
-/
import Canon.Lemmas.Manifold.Orientation.SimplexClass

/-!
# Differentiable changes of coordinates and local classes

A chart `g` and the chart `g ∘ φ`, where `φ` is differentiable at a point with an invertible
derivative `L`, give the same class of local homology over that point, when the orientations of
the frames correspond under `L`.

## Main result

* `NormalSurfaces.hasSimplexClass_comp_of_hasFDerivAt`.
-/

open Module AlgebraicTopology Set
open scoped Manifold Topology

noncomputable section

namespace NormalSurfaces

variable {X : Type} [TopologicalSpace X] [T2Space X] {F : Type} [NormedAddCommGroup F]
  [NormedSpace ℝ F] [FiniteDimensional ℝ F] {D D' : Set F} {g g' : F → X} {n : ℕ}

/-- **The class under a differentiable change of coordinates.**  If `g' = g ∘ φ` on `D'` and `φ`
has the derivative `L` at `p`, the simplices of `g'` around `p` with frames of the orientation `ω`
have the class of the simplices of `g` with frames of the orientation `L ω`. -/
theorem hasSimplexClass_comp_of_hasFDerivAt (hF : finrank ℝ F = n) (hn : n ≠ 0)
    {hg : ContinuousOn g D} {hg' : ContinuousOn g' D'} (hD : IsOpen D) (hinj : InjOn g D)
    (hD' : IsOpen D') (hinj' : InjOn g' D') {φ : F → F} (hφ : ContinuousOn φ D')
    (hmaps : MapsTo φ D' D) (hcomp : ∀ q ∈ D', g' q = g (φ q)) {p : F} (hp : p ∈ D')
    (L : F ≃L[ℝ] F) (hL : HasFDerivAt φ (L : F →L[ℝ] F) p) {ω : Orientation ℝ F (Fin n)}
    {κ : homologyAlong ℤ ({g' p} : Set X) n} (h : HasSimplexClass hg' (g' p) ω κ) :
    HasSimplexClass hg (g' p) (Orientation.map (Fin n) L.toLinearEquiv ω) κ := by
  subst hF
  obtain ⟨a, ha, t₀, w, ht₀, h₀, hw, hω, hκ⟩ := h
  have hpa : SingularSimplex.affine a t₀ = p := hinj' (ha t₀) hp h₀
  set o' := _root_.Orientation.map (Fin (finrank ℝ F)) L.toLinearEquiv ω
  -- a small simplex of `g` around the image of `p`
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hD _ (hmaps hp)
  obtain ⟨w₀, hw₀ω, hsub⟩ := exists_basis_simplexAround_subset_ball rfl hn (φ p) o' hr t₀
  set a₀ := simplexAround (φ p) w₀ t₀
  have ha₀ : ∀ t : stdSimplex ℝ (Fin (finrank ℝ F + 1)), SingularSimplex.affine a₀ t ∈ D :=
    fun t => hball (hsub t)
  have hw₀ : ∀ i, w₀ i = a₀ i.succ - a₀ 0 := fun i => (simplexAround_succ_sub _ w₀ t₀ i).symm
  have hp₀ : SingularSimplex.affine a₀ t₀ = φ p :=
    sum_smul_simplexAround _ w₀ (stdSimplex.sum_eq_one t₀)
  -- in the vector space both represent the image orientation
  have hint : ∀ y : F, (𝓘(ℝ, F)).IsInteriorPoint y := fun y =>
    BoundarylessManifold.isInteriorPoint
  have hc1 := Manifold.isLocalCycleAt_single_affineSimplexOn
    (o := Manifold.Orientation.ofModel 𝓘(ℝ, F) o') rfl hφ (hD'.mem_nhds hp) (hint _)
    (fun q hq e => hinj' hq hp (by rw [hcomp q hq, hcomp p hp, e])) L
    (by simpa only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq] using hL)
    a ha t₀ ht₀ hpa (w.map L.toLinearEquiv)
    (fun i k hk => by
      obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
      exact (Basis.map_apply w L.toLinearEquiv i).trans (congrArg L (hw i))) 1
    (Or.inl ⟨(Basis.orientation_map w L.toLinearEquiv).trans (congrArg _ hω), rfl⟩)
  have hc2 := Manifold.isLocalCycleAt_single_affineSimplexOn
    (o := Manifold.Orientation.ofModel 𝓘(ℝ, F) o') rfl
    (g := fun q : F => q) (D := univ) continuousOn_id Filter.univ_mem (hint _)
    (fun q _ e => e) (ContinuousLinearEquiv.refl ℝ F)
    (by
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, id_eq]
      exact hasFDerivAt_id _)
    a₀ (fun _ => mem_univ _) t₀ ht₀ hp₀ w₀
    (fun i k hk => by
      obtain rfl : k = i.succ := Fin.ext (by simpa using hk)
      exact hw₀ i) 1
    (Or.inl ⟨hw₀ω, rfl⟩)
  have hhom := hc1.homologousRel rfl (hint _) hc2
  -- read through `g`
  let σ : C(stdSimplex ℝ (Fin (finrank ℝ F + 1)), F) :=
    ⟨fun s => φ (SingularSimplex.affine a s),
      hφ.comp_continuous (SingularSimplex.affine a).continuous ha⟩
  have hhom' := HomologousRel.comp_chart hD hg hinj (hmaps hp) σ (SingularSimplex.affine a₀)
    (fun s => hmaps (ha s)) ha₀ 1 1 hhom
  have hA : affineSimplexOn hg' a ha = SingularSimplex.ofMap ⟨fun s => g (σ s),
      hg.comp_continuous σ.continuous fun s => hmaps (ha s)⟩ :=
    congrArg SingularSimplex.ofMap (ContinuousMap.ext fun s => hcomp _ (ha s))
  rw [← hA, ← hcomp p hp] at hhom'
  refine ⟨a₀, ha₀, t₀, w₀, ht₀, by rw [hp₀, hcomp p hp], hw₀, hw₀ω, ?_⟩
  rw [← hκ]
  refine (relChainClass_eq_of_homologousRel ?_ hhom').symm
  exact singularChainBoundary_single_affineSimplexOn_mem_compl hinj' a ha w hw 1
    (singleton_subset_iff.2 ⟨_, affine_mem_openSimplex a ht₀, h₀⟩)

end NormalSurfaces
