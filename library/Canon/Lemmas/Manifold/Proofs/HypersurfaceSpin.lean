/-
A hypersurface with a normal field is spin.
-/
import Canon.Lemmas.Bordism.BoundaryFrame
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.Manifold.FrameOrthonormalization
import Canon.Lemmas.FurtherNotions.SpinSurface.OutwardFrames
import Canon.Lemmas.FurtherNotions.SpinSurface.Proofs.ContractibleSpin
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# A hypersurface with a normal field is spin

Let `f` be an immersion of a connected oriented manifold `W`, possibly with boundary, into a vector
space of one dimension more, with a continuous field of vectors transverse to it.  With this vector
in front, the frames of `W` become frames of the vector space, and along this map of frame bundles
the spin structure of the vector space pulls back to one of `W`.

## Main results

* `Manifold.exists_normalFrames`: the map of frame bundles;
* `Manifold.nonempty_spinStructure_of_hypersurface`: the spin structure;
* `BordismB.exists_isBoundaryOf_of_hypersurface`: the spin boundary, for a bordism from the empty
  manifold that is immersed into a regular zero set.
-/

open scoped Manifold ContDiff Topology
open Module Set Function

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W] [IsManifold J 1 W] [ConnectedSpace W]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {o : Orientation J W} {f : W → V} {ν : W → V}

/-- **Frames with a normal vector in front.**  A connected immersed hypersurface with a continuous
transverse field has a map of its oriented frame bundle to that of the vector space, for one of the
two orientations, that puts the transverse vector in front. -/
theorem exists_normalFrames (hf : ContMDiff J 𝓘(ℝ, V) 1 f)
    (hinj : ∀ x, Injective (mfderiv J 𝓘(ℝ, V) f x)) (hν : Continuous ν)
    (hνf : ∀ x, ν x ∉ range (mfderiv J 𝓘(ℝ, V) f x)) (hd : finrank ℝ E + 1 = finrank ℝ V)
    (p₀ : OrientedFrameBundle o) :
    ∃ (oV : Orientation 𝓘(ℝ, V) V) (F : C(OrientedFrameBundle o, OrientedFrameBundle oV)),
      ∀ p, (F p).1.1 = f p.1.1 ∧ ∀ i, (F p).1.2 (Fin.cast hd i.succ) =
        ⟨f p.1.1, mfderiv J 𝓘(ℝ, V) f p.1.1 (OrientedFrameBundle.vec p i)⟩ := by
  -- the vectors, and their continuity
  let A : OrientedFrameBundle o → Fin (finrank ℝ E + 1) → V := fun p =>
    Fin.cons (ν p.1.1) fun i => (mfderiv J 𝓘(ℝ, V) f p.1.1 (OrientedFrameBundle.vec p i) : V)
  have hcont : ∀ k, Continuous fun p => A p k := by
    refine Fin.cases (hν.comp (continuous_fst.comp continuous_subtype_val)) fun i => ?_
    have h1 : Continuous fun p : OrientedFrameBundle o => p.1.2 i :=
      (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
    refine (((continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp
      (hf.continuous_tangentMap le_rfl)).comp h1).congr fun p => ?_
    simp only [comp_apply]
    rw [← OrientedFrameBundle.totalSpaceMk_vec p i]
    rfl
  have hli : ∀ p, LinearIndependent ℝ (A p) := fun p => by
    obtain ⟨b, -, hb⟩ := OrientedFrameBundle.exists_basis_coe_eq_vec p
    let L : E →ₗ[ℝ] V := (mfderiv J 𝓘(ℝ, V) f p.1.1 : E →L[ℝ] V).toLinearMap
    let b' : Basis (Fin (finrank ℝ E)) ℝ E := b
    have h1 : A p = Fin.cons (ν p.1.1) (L ∘ b') :=
      congrArg (Fin.cons (α := fun _ => V) (ν p.1.1))
        (funext fun i => congrArg L (congrFun hb i).symm)
    rw [h1]
    refine linearIndependent_finCons.2 ⟨b'.linearIndependent.map' L
      (LinearMap.ker_eq_bot.2 fun v w hvw => hinj _ hvw), fun hmem => ?_⟩
    rw [range_comp, Submodule.span_image, b'.span_eq, Submodule.map_top] at hmem
    obtain ⟨u, hu⟩ := hmem
    exact hνf _ ⟨u, hu⟩
  -- the bases
  let c : OrientedFrameBundle o → Basis (Fin (finrank ℝ V)) ℝ V := fun p =>
    (basisOfLinearIndependentOfCardEqFinrank (hli p) (by simpa using hd)).reindex (finCongr hd)
  have hc : ∀ p k, c p k = A p (Fin.cast hd.symm k) := fun p k => by
    simp only [c, Basis.reindex_apply, coe_basisOfLinearIndependentOfCardEqFinrank]
    rfl
  have hpos : ∀ p, 0 < (c p₀).det (c p) := fun p => by
    obtain ⟨γ⟩ := OrientedFrameBundle.joined p₀ p
    by_contra hn
    have hg : Continuous fun t => (c p₀).det (c (γ t)) := by
      simp only [Basis.det_apply]
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [Basis.toMatrix_apply, hc]
      exact ((c p₀).coord i).continuous_of_finiteDimensional.comp ((hcont _).comp γ.continuous)
    obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hg
      (c := 0) ⟨1, by simpa using hn⟩ ⟨0, by simp [Basis.det_self]⟩
    exact ((c p₀).isUnit_det (c (γ t))).ne_zero ht
  refine ⟨Orientation.ofModel 𝓘(ℝ, V) (c p₀).orientation, ⟨fun p => ⟨(f p.1.1, fun k =>
    ⟨f p.1.1, A p (Fin.cast hd.symm k)⟩), c p, ?_, fun k => ?_⟩, ?_⟩, fun p => ⟨rfl, fun i => rfl⟩⟩
  · exact ((c p₀).orientation_eq_iff_det_pos (c p)).2 (hpos p) |>.symm
  · exact congrArg (fun v : V => (⟨f p.1.1, v⟩ : TangentBundle 𝓘(ℝ, V) V)) (hc p k).symm
  · have h1 : Continuous fun p : OrientedFrameBundle o => f p.1.1 :=
      hf.continuous.comp (continuous_fst.comp continuous_subtype_val)
    exact (h1.prodMk (continuous_pi fun k => (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, V)).symm.continuous.comp (h1.prodMk (hcont (Fin.cast hd.symm k))))).subtype_mk _

/-- **A hypersurface with a normal field is spin.**  A connected oriented manifold, possibly with
boundary, with an immersion into a vector space of one dimension more and a continuous field of
vectors transverse to it has a spin structure at every base frame. -/
theorem nonempty_spinStructure_of_hypersurface (hf : ContMDiff J 𝓘(ℝ, V) 1 f)
    (hinj : ∀ x, Injective (mfderiv J 𝓘(ℝ, V) f x)) (hν : Continuous ν)
    (hνf : ∀ x, ν x ∉ range (mfderiv J 𝓘(ℝ, V) f x)) (hd : finrank ℝ E + 1 = finrank ℝ V)
    (p₀ : OrientedFrameBundle o) : Nonempty (SpinStructureB o p₀) := by
  obtain ⟨oV, F, hF⟩ := exists_normalFrames hf hinj hν hνf hd p₀
  obtain ⟨τ⟩ := FurtherNotions.SpinSurface.nonempty_spinStructureB_of_contractibleSpace (F p₀)
  refine ⟨⟨τ.1.comp (FundamentalGroup.map F p₀), fun q i k hik g hg => ?_⟩⟩
  have hik' : Fin.cast hd i.succ ≠ Fin.cast hd k.succ := by simpa using hik
  exact τ.2 (F q) _ _ hik' _ ((hg.map F).of_homotopic
    (FurtherNotions.SpinSurface.homotopic_comp_rotationLoop hF q hik hik'))

end Manifold

namespace BordismB

open Manifold

/-- **A hypersurface is spin, with spin boundary.**  A connected bordism from the empty manifold
with an immersion into the zero set of a function with nonvanishing differential, on a space of one
dimension more, has a spin structure, and its outgoing end is its spin boundary. -/
theorem exists_isBoundaryOf_of_hypersurface {m : ℕ} [NeZero m]
    {M L : ClosedOrientedManifold m} (W : BordismB M L) [IsEmpty M.carrier]
    [ConnectedSpace L.carrier] [ConnectedSpace W.carrier]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (hV : finrank ℝ V = m + 2)
    {j : W.carrier → V} (hj : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, V) 1 j)
    (hj' : ∀ w, Injective (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V) j w)) {g : V → ℝ} (hg : ContDiff ℝ 1 g)
    (hgj : ∀ w, g (j w) = 0) (hgj' : ∀ w, fderiv ℝ g (j w) ≠ 0) :
    ∃ (p₀ : OrientedFrameBundle L.orientation) (σ : SpinStructureB L.orientation p₀)
      (F : C(OrientedFrameBundle L.orientation, OrientedFrameBundle W.orientation))
      (τ : SpinStructureB W.orientation (F p₀)), σ.IsBoundaryOf W.outEnd F τ := by
  have : FiniteDimensional ℝ V := FiniteDimensional.of_finrank_pos (by omega)
  obtain ⟨F, hF⟩ := exists_isBoundaryOf_outEnd W
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq L.orientation
    (by rw [finrank_euclideanSpace_fin]; exact NeZero.pos m) (Classical.arbitrary L.carrier)
  let b := finBasis ℝ V
  let ν : W.carrier → V := fun w => ∑ i, fderiv ℝ g (j w) (b i) • b i
  have hν : Continuous ν := continuous_finsetSum _ fun i _ =>
    (((hg.continuous_fderiv one_ne_zero).comp hj.continuous).clm_apply continuous_const).smul
      continuous_const
  have hνj : ∀ w, ν w ∉ range (mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, V) j w) := by
    rintro w ⟨u, hu⟩
    have h1 : fderiv ℝ g (j w) (ν w) = 0 := by
      have h2 := mfderiv_comp w ((hg.differentiable one_ne_zero (j w)).mdifferentiableAt)
        ((hj w).mdifferentiableAt one_ne_zero)
      rw [show g ∘ j = fun _ => 0 from funext hgj, mfderiv_const, mfderiv_eq_fderiv] at h2
      rw [← hu]
      exact (DFunLike.congr_fun h2 u).symm
    have h3 : ∑ i, fderiv ℝ g (j w) (b i) * fderiv ℝ g (j w) (b i) = 0 := by
      simpa [ν, map_sum] using h1
    rw [Finset.sum_mul_self_eq_zero_iff] at h3
    exact hgj' w (ContinuousLinearMap.coe_injective (b.ext fun i => h3 i (Finset.mem_univ i)))
  obtain ⟨τ⟩ := nonempty_spinStructure_of_hypersurface hj hj' hν hνj (by simp [hV]) (F p₀)
  obtain ⟨σ, hσ⟩ := hF p₀ τ
  exact ⟨p₀, σ, F, τ, hσ⟩

end BordismB
