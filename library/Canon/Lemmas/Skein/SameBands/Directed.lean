/-
Framed oriented links with the same bands.
-/
import Canon.Homfly.FramedSkein
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.OrientedSides

/-!
# Framed oriented links with the same bands

Two families of bands of an oriented three-manifold which sweep out one set, and whose centre lines
run along each other in the same direction, are isotopic as framed oriented links.

## Main results

* `Skein.OrientedLinkClass.mk_eq_of_bandSet_eq`: the two classes are equal.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- A smooth change of the parameter which differs by integers from an increasing one has positive
derivative, if it is not zero. -/
theorem deriv_pos_of_strictMonoOn {g ρ : ℝ → ℝ} {s ε : ℝ} (hg : ContDiffAt ℝ ∞ g s)
    (h0 : deriv g s ≠ 0) (hε : 0 < ε) (hρ : StrictMonoOn ρ (Ioo (s - ε) (s + ε)))
    (h : ∀ᶠ u in 𝓝 s, ∃ k : ℤ, ρ u = g u + k) : 0 < deriv g s := by
  by_contra hneg
  have hc : ContinuousAt (fun u => fderiv ℝ g u 1) s :=
    (hg.continuousAt_fderiv (by simp)).clm_apply continuousAt_const
  have h1 : ∀ᶠ u in 𝓝 s, fderiv ℝ g u 1 < 0 := hc.eventually
    (Iio_mem_nhds (show fderiv ℝ g s 1 < 0 from lt_of_le_of_ne (not_lt.1 hneg) h0))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff_ball.1
    ((h1.and h).and (Ioo_mem_nhds (sub_lt_self s hε) (lt_add_of_pos_right s hε)))
  have hI : ∀ u ∈ Icc s (s + δ / 2), u ∈ Metric.ball s δ := fun u hu => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  have hanti : StrictAntiOn g (Icc s (s + δ / 2)) :=
    strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun u hu => ContinuousAt.continuousWithinAt
      (differentiableAt_of_deriv_ne_zero (hδ' u (hI u hu)).1.1.ne).continuousAt) fun u hu => by
        rw [interior_Icc] at hu
        exact (hδ' u (hI u (Ioo_subset_Icc_self hu))).1.1
  choose! k hk using fun u hu => (hδ' u (hI u hu)).1.2
  have hk' : StrictMonoOn k (Icc s (s + δ / 2)) := fun u hu v hv huv => by
    have h2 := hρ (hδ' u (hI u hu)).2 (hδ' v (hI v hv)).2 huv
    have h3 := hanti hu hv huv
    rw [hk u hu, hk v hv] at h2
    exact_mod_cast (show (k u : ℝ) < k v by linarith)
  refine Icc_infinite (show s < s + δ / 2 by linarith) <|
    Finite.of_finite_image (f := k) ((finite_Icc (k s) (k (s + δ / 2))).subset ?_) hk'.injOn
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨hk'.monotoneOn ⟨le_rfl, by linarith⟩ hu hu.1, hk'.monotoneOn hu ⟨by linarith, le_rfl⟩ hu.2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M} {b' : Fin n' → ℝ × ℝ → M}

/-- **Framed oriented links with the same bands**, whose centre lines run along each other, have the
same class, in an oriented three-manifold. -/
theorem OrientedLinkClass.mk_eq_of_bandSet_eq (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') (hr : Homfly.RunsAlong ∅ b b') (hr' : Homfly.RunsAlong ∅ b' b) :
    mk b hb = mk b' hb' := by
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hb.isConnected_band
    (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
    (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  refine mk_eq_of_sides o hE hb hb' (Subset.antisymm (iUnion_subset fun i => ?_)
    (iUnion_subset fun j => ?_)) fun i j s s' h0 => ?_
  · rintro _ ⟨s, rfl⟩
    obtain ⟨j, ε, ρ, hε, -, hρ⟩ := hr i s (notMem_empty _)
    exact mem_iUnion.2 ⟨j, ρ s, hρ s ⟨by linarith, by linarith⟩⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨i, ε, ρ, hε, -, hρ⟩ := hr' j s (notMem_empty _)
    exact mem_iUnion.2 ⟨i, ρ s, hρ s ⟨by linarith, by linarith⟩⟩
  have hij : e i = j := by
    by_contra hne
    exact disjoint_left.1 (hb'.pairwise_disjoint_band hne)
      ((he i).subset ⟨(s, 0), ⟨mem_univ _, by norm_num⟩, h0⟩)
      ⟨(s', 0), ⟨mem_univ _, by norm_num⟩, rfl⟩
  subst hij
  obtain ⟨θ, hθ, hθ0, hev, hinj⟩ := hb'.exists_transition hb (he i).symm.subset (p₀ := (s', 0))
    (p₀' := (s, 0)) (by simp) (by simp) h0.symm
  -- the centre lines correspond
  obtain ⟨j, ε, ρ, hε, hρ, hρe⟩ := hr' (e i) s' (notMem_empty _)
  have hline : ContDiffAt ℝ ∞ (fun u : ℝ => θ (u, 0)) s' :=
    hθ.comp s' (contDiff_id.prodMk contDiff_const).contDiffAt
  have hcore : ∀ᶠ u in 𝓝 s', (θ (u, 0)).2 = 0 ∧ ∃ k : ℤ, ρ u = (θ (u, 0)).1 + k := by
    have hc : ContinuousAt (fun u : ℝ => (u, (0 : ℝ))) s' := by fun_prop
    filter_upwards [hc.eventually hev, Ioo_mem_nhds (sub_lt_self s' hε) (lt_add_of_pos_right s' hε)]
      with u hu hu'
    obtain ⟨h1, h2⟩ := hu (by simp)
    exact (hb.2.2.2.1 i j (θ (u, 0)).1 (θ (u, 0)).2 (ρ u) 0 h1 (by simp)
      (h2.trans (hρe u hu').symm)).2
  have hd : HasDerivAt (fun u : ℝ => θ (u, 0)) (fderiv ℝ θ (s', 0) (1, 0)) s' :=
    (hθ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s'
      ((hasDerivAt_id s').prodMk (hasDerivAt_const s' (0 : ℝ)))
  have h2 : (fderiv ℝ θ (s', 0) (1, 0)).2 = 0 :=
    (hasFDerivAt_snd.comp_hasDerivAt s' hd).unique
      ((hasDerivAt_const s' (0 : ℝ)).congr_of_eventuallyEq (hcore.mono fun u hu => hu.1))
  have hd1 : HasDerivAt (Prod.fst ∘ fun u : ℝ => θ (u, 0)) (fderiv ℝ θ (s', 0) (1, 0)).1 s' :=
    hasFDerivAt_fst.comp_hasDerivAt s' hd
  have h1 : 0 < (fderiv ℝ θ (s', 0) (1, 0)).1 := by
    rw [← hd1.deriv]
    refine deriv_pos_of_strictMonoOn hline.fst ?_ hε hρ (hcore.mono fun u hu => hu.2)
    rw [hd1.deriv]
    intro h1
    exact one_ne_zero (congrArg Prod.fst (hinj ((Prod.ext h1 h2).trans (map_zero _).symm)))
  -- the chain rule
  have hchain : ∀ v : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) I (b' (e i)) (s', 0) v =
      mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, 0) (fderiv ℝ θ (s', 0) v) := fun v => by
    have h3 : b' (e i) =ᶠ[𝓝 (s', (0 : ℝ))] b i ∘ θ := by
      filter_upwards [hev, (continuous_abs.comp continuous_snd).continuousAt.eventually
        (Iio_mem_nhds (show |(0 : ℝ)| < 1 by simp))] with p hp hp1
      exact (hp (le_of_lt hp1)).2.symm
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) I (b i) (θ (s', 0))
        (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (θ (s', 0))) :=
      ((hb.1 i).mdifferentiable (by simp) _).hasMFDerivAt
    have h5 := (h4.comp (s', (0 : ℝ))
      (hθ.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq h3
    rw [h5.mfderiv, hθ0]
    rfl
  have key : ∀ D : ℝ × ℝ →L[ℝ] E, ∀ v, D v = v.1 • D (1, 0) + v.2 • D (0, 1) := fun D v => by
    rw [← map_smul, ← map_smul, ← map_add]
    simp
  refine ⟨_, (fderiv ℝ θ (s', 0) (0, 1)).1, (fderiv ℝ θ (s', 0) (0, 1)).2, h1, ?_, ?_⟩
  · rw [hchain]
    refine (key _ _).trans ?_
    rw [h2, zero_smul, add_zero]
    rfl
  · rw [hchain]
    exact key _ _

end Skein
