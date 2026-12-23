/-
The gauge between two connections on a connected open set, smooth in parameters.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.FlatGluing
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.LayerCurvature
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop
import Canon.Lemmas.Manifold.BallChart
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The gauge between two connections

A gauge transformation between two connections on a connected open set is determined by its value
at one point: along a ray of a chart it is the transports of the two connections on either side
of that value.  So near a compact subset it is given by one function, smooth in the parameters of
the connections and of the value, whether or not there is such a gauge transformation.

* `FarTopology.InstantonClosed.Casson.exists_matchNear`: near a ray, from the value at its centre.
* `FarTopology.InstantonClosed.Casson.exists_smoothMatch`: near a compact set.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

/-- On `N` the gauge transformation `h` carries `B` to `C`. -/
def IsMatchOn (N : Set M) (B C : Form M) (h : M → ℍ[ℝ]) : Prop :=
  ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h N ∧ (∀ x ∈ N, ‖h x‖ = 1) ∧
    ∀ x ∈ N, ∀ a, C a x = gaugeTransform e h B a x

variable {ι : EuclideanSpace ℝ (Fin 3) → M} {B C : W → Form M}

omit [FiniteDimensional ℝ W] in
/-- The values on the rays of a smooth map are a smooth family. -/
theorem contDiff_rayPullback (hι : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι)
    (hB : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => B p.1 a p.2) :
    ContDiff ℝ ∞ fun z : ℝ × (W × EuclideanSpace ℝ (Fin 3)) =>
      layerPullback e ι (B z.2.1) (z.1 • z.2.2) z.2.2 := by
  have hv : ∀ (t v : EuclideanSpace ℝ (Fin 3)) a,
      layerCoeff e ι t v a = ∑ i, v i * layerCoeff e ι t (EuclideanSpace.single i 1) a := by
    intro t v a
    let T : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      (show EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ from e.isFrame.coeff a (ι t)).comp
        (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ι t).toLinearMap
    show T v = ∑ i, v i * T (EuclideanSpace.single i 1)
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, smul_eq_mul]
  have hsum : (fun z : ℝ × (W × EuclideanSpace ℝ (Fin 3)) =>
      layerPullback e ι (B z.2.1) (z.1 • z.2.2) z.2.2) = fun z =>
        ∑ a, (∑ i, z.2.2 i * layerCoeff e ι (z.1 • z.2.2) (EuclideanSpace.single i 1) a) •
          B z.2.1 a (ι (z.1 • z.2.2)) :=
    funext fun z => Finset.sum_congr rfl fun a _ => by rw [← hv]
  rw [hsum]
  have hp : ContDiff ℝ ∞ fun z : ℝ × (W × EuclideanSpace ℝ (Fin 3)) => z.1 • z.2.2 := by fun_prop
  refine ContDiff.sum fun a _ => ContDiff.fun_smul (ContDiff.sum fun i _ => ?_) ?_
  · exact ((contDiff_piLp_apply (p := 2)).comp contDiff_snd.snd).mul
      ((Manifold.contDiff_coeff_mfderiv e.isFrame hι a (EuclideanSpace.single i 1)).comp hp)
  · exact contMDiff_iff_contDiff.1 ((hB a).comp
      (contDiff_snd.fst.contMDiff.prodMk (hι.comp hp.contMDiff)))

/-- The value on the velocity of a ray. -/
theorem alongCurve_ray (hι : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι) (A : Form M)
    (y : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    alongCurve e A (fun σ => ι (σ • y)) r = layerPullback e ι A (r • y) y := by
  have hl : HasDerivAt (fun σ : ℝ => σ • y) y r := by
    simpa using (hasDerivAt_id r).smul_const y
  have h : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun σ => ι (σ • y)) r (1 : ℝ) =
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ι (r • y) y := by
    have h1 := mfderiv_comp r (g := ι) (f := fun σ : ℝ => σ • y)
      ((hι _).mdifferentiableAt (by simp)) hl.differentiableAt.mdifferentiableAt
    rw [mfderiv_eq_fderiv, hl.hasFDerivAt.fderiv] at h1
    refine (congrFun (congrArg DFunLike.coe h1) (1 : ℝ)).trans ?_
    exact congrArg (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ι (r • y)) (one_smul ℝ y)
  simp only [alongCurve, layerPullback, layerCoeff, h]

/-- **The gauge near a ray**: from its value `v` at the centre of a chart. -/
theorem exists_matchNear (hι : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι)
    (hinj : Function.Injective ι) {N : Set M} (hN : IsOpen N) (hιN : range ι ⊆ N)
    (hB : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => B p.1 a p.2)
    (hB' : ∀ w, IsConnection (B w))
    (hC : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => C p.1 a p.2)
    (hC' : ∀ w, IsConnection (C w)) {v : W → ℍ[ℝ]} (hv : ContDiff ℝ ∞ v) :
    ∃ H : W × M → ℍ[ℝ],
      ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ H (univ ×ˢ range ι) ∧
      ∀ w h, IsMatchOn e N (B w) (C w) h → h (ι 0) = v w → ∀ x ∈ range ι, H (w, x) = h x := by
  set α : ℝ × (W × EuclideanSpace ℝ (Fin 3)) → ℍ[ℝ] := fun z =>
    layerPullback e ι (B z.2.1) (z.1 • z.2.2) z.2.2
  set β : ℝ × (W × EuclideanSpace ℝ (Fin 3)) → ℍ[ℝ] := fun z =>
    layerPullback e ι (C z.2.1) (z.1 • z.2.2) z.2.2
  have hα : ContDiff ℝ ∞ α := contDiff_rayPullback e hι.contMDiff hB
  have hβ : ContDiff ℝ ∞ β := contDiff_rayPullback e hι.contMDiff hC
  have hαr : ∀ z, (α z).re = 0 := fun z => re_layerPullback (hB' _) _ _
  have hβr : ∀ z, (β z).re = 0 := fun z => re_layerPullback (hC' _) _ _
  set P : W × EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun p =>
    LinearTransport.transport 0 α (1, p) * v p.1 * star (LinearTransport.transport 0 β (1, p))
  have hP : ContDiff ℝ ∞ P :=
    (((LinearTransport.contDiff_transport 0 hα).comp (contDiff_const.prodMk contDiff_id)).mul
      (hv.comp contDiff_fst)).mul (LinearTransport.contDiff_quaternion_star.comp
        ((LinearTransport.contDiff_transport 0 hβ).comp (contDiff_const.prodMk contDiff_id)))
  refine ⟨fun p => P (p.1, Function.invFun ι p.2), ?_, fun w h hh hhv => ?_⟩
  · rintro ⟨w, x⟩ ⟨-, y, rfl⟩
    obtain ⟨d, hyd, hd⟩ := hι y
    have hx : ι y ∈ d.target := (hd hyd) ▸ d.map_source hyd
    have hsm : ContMDiffAt (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, W × EuclideanSpace ℝ (Fin 3)) ∞
        (fun p : W × M => (p.1, d.symm p.2)) (w, ι y) := by
      exact contMDiffAt_fst.prodMk_space
        ((d.contMDiffOn_invFun.contMDiffAt (d.open_target.mem_nhds hx)).comp (w, ι y)
          contMDiffAt_snd)
    refine ((hP.contMDiff.contMDiffAt.comp (w, ι y) hsm).congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [continuousAt_snd.preimage_mem_nhds (d.open_target.mem_nhds hx)] with p hp
    have hιd : ι (d.symm p.2) = p.2 := (hd (d.map_target hp)).trans (d.right_inv hp)
    show P (p.1, Function.invFun ι p.2) = P (p.1, d.symm p.2)
    rw [← Function.leftInverse_invFun hinj (d.symm p.2), hιd]
  rintro x ⟨y, rfl⟩
  show P (w, Function.invFun ι (ι y)) = h (ι y)
  rw [Function.leftInverse_invFun hinj y]
  set a : ℝ → ℍ[ℝ] := fun r => LinearTransport.transport 0 α (r, (w, y))
  set b : ℝ → ℍ[ℝ] := fun r => LinearTransport.transport 0 β (r, (w, y))
  set f : ℝ → ℍ[ℝ] := fun r => star (a r) * h (ι (r • y)) * b r
  obtain ⟨S, hS⟩ := exists_clm_eq_star
  have hf : ∀ r, HasDerivAt f 0 r := fun r => by
    have ha : HasDerivAt a (-α (r, (w, y)) * a r) r :=
      LinearTransport.hasDerivAt_transport 0 hα r (w, y)
    have hb : HasDerivAt b (-β (r, (w, y)) * b r) r :=
      LinearTransport.hasDerivAt_transport 0 hβ r (w, y)
    have hx : ι (r • y) ∈ N := hιN ⟨_, rfl⟩
    have hcd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (fun σ => ι (σ • y)) r :=
      ((hι.contMDiff _).mdifferentiableAt (by simp)).comp r
        (((hasDerivAt_id r).smul_const y).differentiableAt.mdifferentiableAt)
    have hhd : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) h (ι (r • y)) :=
      (hh.1.contMDiffAt (hN.mem_nhds hx)).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℝ (h ∘ fun σ => ι (σ • y)) r :=
      mdifferentiableAt_iff_differentiableAt.1 (hhd.comp r hcd)
    have hd' : HasDerivAt (fun σ => h (ι (σ • y)))
        (h (ι (r • y)) * β (r, (w, y)) - α (r, (w, y)) * h (ι (r • y))) r := by
      refine hd.hasDerivAt.congr_deriv ?_
      rw [← fderiv_apply_one_eq_deriv, Manifold.fderiv_comp_eq_sum_coeff e.isFrame hcd hhd]
      rw [show β (r, (w, y)) = alongCurve e (C w) (fun σ => ι (σ • y)) r from
          (alongCurve_ray e hι.contMDiff _ y r).symm,
        show α (r, (w, y)) = alongCurve e (B w) (fun σ => ι (σ • y)) r from
          (alongCurve_ray e hι.contMDiff _ y r).symm]
      simp only [alongCurve, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
        mul_smul_comm, smul_mul_assoc, ← smul_sub]
      refine Finset.sum_congr rfl fun c _ => congrArg (_ • ·) ?_
      have h0 : h (ι (r • y)) ≠ 0 := fun h0 => by simpa [h0] using hh.2.1 _ hx
      rw [hh.2.2 _ hx c]
      simp only [gaugeTransform, mul_add, mul_assoc, mul_inv_cancel_left₀ h0]
      rw [add_sub_cancel_left]
      rfl
    have hsa : HasDerivAt (fun σ => star (a σ)) (star (a r) * α (r, (w, y))) r := by
      have h1 := S.hasFDerivAt.comp_hasDerivAt r ha
      simp only [Function.comp_def, hS] at h1
      refine h1.congr_deriv ?_
      rw [star_mul, star_neg, Quaternion.star_eq_neg.2 (hαr _), neg_neg]
    refine ((hsa.mul hd').mul hb).congr_deriv ?_
    simp only [Pi.mul_apply, mul_sub, sub_mul, mul_neg, neg_mul, add_mul, mul_assoc]
    abel
  have hconst := is_const_of_deriv_eq_zero (fun r => (hf r).differentiableAt)
    (fun r => (hf r).deriv) 1 0
  simp only [f, one_smul, zero_smul, hhv] at hconst
  rw [show a 0 = 1 from LinearTransport.transport_zero 0 hα hαr (w, y),
    show b 0 = 1 from LinearTransport.transport_zero 0 hβ hβr (w, y), star_one, one_mul,
    mul_one] at hconst
  have hu : ∀ q : ℍ[ℝ], ‖q‖ = 1 → q * star q = 1 := fun q hq => by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hq]
    simp
  show a 1 * v w * star (b 1) = h (ι y)
  rw [← hconst]
  simp only [← mul_assoc, hu (a 1) (LinearTransport.norm_transport 0 hα hαr _), one_mul]
  rw [mul_assoc, hu (b 1) (LinearTransport.norm_transport 0 hβ hβr _), mul_one]

variable [T2Space M]

/-- **The gauge near a compact set**, smooth in the parameters: one function which agrees there
with every gauge transformation on the connected open set carrying `B w` to `C w` with the given
value at the base point. -/
theorem exists_smoothMatch [SigmaCompactSpace M] {N : Set M} (hN : IsOpen N)
    (hNc : IsPreconnected N) {K : Set M} (hK : IsCompact K) (hKN : K ⊆ N) {x₀ : M} (hx₀ : x₀ ∈ N)
    (hB : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => B p.1 a p.2)
    (hB' : ∀ w, IsConnection (B w))
    (hC : ∀ a, ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : W × M => C p.1 a p.2)
    (hC' : ∀ w, IsConnection (C w)) {c : W → ℍ[ℝ]} (hc : ContDiff ℝ ∞ c) :
    ∃ (H : W × M → ℍ[ℝ]) (N' : Set M), IsOpen N' ∧ K ⊆ N' ∧ N' ⊆ N ∧
      ContMDiff (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ H ∧
      ∀ w h, IsMatchOn e N (B w) (C w) h → h x₀ = c w → ∀ x ∈ N', H (w, x) = h x := by
  classical
  set Good : M → Prop := fun q => ∃ v : W → ℍ[ℝ], ContDiff ℝ ∞ v ∧
    ∀ w h, IsMatchOn e N (B w) (C w) h → h x₀ = c w → h q = v w
  -- a good point in a chart inside `N` makes the whole chart good
  have hchart : ∀ x ∈ N, ∃ ι : EuclideanSpace ℝ (Fin 3) → M,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι ∧
      Function.Injective ι ∧ ι 0 = x ∧ range ι ⊆ N := fun x hx => by
    obtain ⟨ι₀, hι₀, hinj₀, h0⟩ := Manifold.exists_ballChart (E := (EuclideanSpace ℝ (Fin 3))) x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hN.preimage hι₀.contMDiff.continuous) 0
      (show ι₀ 0 ∈ N by rwa [h0])
    let φ := OpenPartialHomeomorph.univBall (0 : EuclideanSpace ℝ (Fin 3)) r
    have hsrc : φ.source = univ := by simp [φ]
    have hφt : ∀ z, φ z ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r := fun z => by
      have := φ.map_source (x := z) (by rw [hsrc]; exact mem_univ z)
      rwa [OpenPartialHomeomorph.univBall_target (0 : EuclideanSpace ℝ (Fin 3)) hr] at this
    refine ⟨ι₀ ∘ φ, fun z => ?_, hinj₀.comp fun p q h => φ.injOn (by rw [hsrc]; exact mem_univ p)
      (by rw [hsrc]; exact mem_univ q) h, by simp [φ, h0], ?_⟩
    · exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M
        ((Manifold.partialDiffeomorphUnivBall
          (0 : EuclideanSpace ℝ (Fin 3)) hr).isLocalDiffeomorphAt
          𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ∞ (by simp [Manifold.partialDiffeomorphUnivBall])) (hι₀ _)
    · rintro _ ⟨z, rfl⟩
      exact hball (hφt z)
  have hspread : ∀ ι : EuclideanSpace ℝ (Fin 3) → M,
      IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι →
      Function.Injective ι → range ι ⊆ N → ∀ q ∈ range ι, Good q →
      (∀ z ∈ range ι, Good z) ∧ ∃ H : W × M → ℍ[ℝ],
        ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ H (univ ×ˢ range ι) ∧
        ∀ w h, IsMatchOn e N (B w) (C w) h → h x₀ = c w → ∀ x ∈ range ι, H (w, x) = h x := by
    rintro ι hι hinj hιN _ ⟨y, rfl⟩ ⟨v, hv, hvh⟩
    set ι' : EuclideanSpace ℝ (Fin 3) → M := fun z => ι (y + z)
    have hrange : range ι' = range ι := ((Equiv.addLeft y).surjective.range_comp ι)
    have hι' : IsLocalDiffeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ ι' := fun z => by
      have ht : IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          ∞ (fun z => y + z) z := by
        let T : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)),
            𝓘(ℝ, EuclideanSpace ℝ (Fin 3))⟯ EuclideanSpace ℝ (Fin 3) :=
          { toEquiv := Equiv.addLeft y
            contMDiff_toFun := (contDiff_const.add contDiff_id).contMDiff
            contMDiff_invFun := (contDiff_const.add contDiff_id).contMDiff }
        exact T.isLocalDiffeomorph z
      exact IsLocalDiffeomorphAt.comp 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) M ht (hι _)
    obtain ⟨H, hH, hHh⟩ := exists_matchNear e hι' (hinj.comp (add_right_injective y)) hN
      (hrange ▸ hιN) hB hB' hC hC' hv
    rw [hrange] at hH hHh
    have key : ∀ w h, IsMatchOn e N (B w) (C w) h → h x₀ = c w →
        ∀ x ∈ range ι, H (w, x) = h x := fun w h hh h0 =>
      hHh w h hh (by simpa [ι'] using hvh w h hh h0)
    refine ⟨fun z hz => ⟨fun w => H (w, z), ?_, fun w h hh h0 => (key w h hh h0 z hz).symm⟩,
      H, hH, key⟩
    refine contMDiff_iff_contDiff.1 fun w => ?_
    exact (hH.contMDiffAt ((isOpen_univ.prod (hι.isOpen_range)).mem_nhds ⟨trivial, hz⟩)).comp w
      ((contMDiffAt_id (I := 𝓘(ℝ, W))).prodMk contMDiffAt_const)
  have hgood : ∀ x ∈ N, Good x := by
    have hopen : IsOpen {x | x ∈ N ∧ Good x} := isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨ι, hι, hinj, h0, hιN⟩ := hchart x hx.1
      exact mem_of_superset (hι.isOpen_range.mem_nhds ⟨0, h0⟩) fun z hz =>
        ⟨hιN hz, (hspread ι hι hinj hιN x ⟨0, h0⟩ hx.2).1 z hz⟩
    have hbad : IsOpen {x | x ∈ N ∧ ¬ Good x} := isOpen_iff_mem_nhds.2 fun x hx => by
      obtain ⟨ι, hι, hinj, h0, hιN⟩ := hchart x hx.1
      exact mem_of_superset (hι.isOpen_range.mem_nhds ⟨0, h0⟩) fun z hz =>
        ⟨hιN hz, fun hzg => hx.2 ((hspread ι hι hinj hιN z hz hzg).1 x ⟨0, h0⟩)⟩
    intro x hx
    by_contra hbx
    obtain ⟨z, -, hz1, hz2⟩ := hNc _ _ hopen hbad
      (fun z hz => (em (Good z)).imp (fun h => ⟨hz, h⟩) fun h => ⟨hz, h⟩)
      ⟨x₀, hx₀, hx₀, c, hc, fun w h _ h0 => h0⟩ ⟨x, hx, hx, hbx⟩
    exact hz2.2 hz1.2
  have hloc : ∀ x : N, ∃ (V : Set M) (H : W × M → ℍ[ℝ]), IsOpen V ∧ (x : M) ∈ V ∧ V ⊆ N ∧
      ContMDiffOn (𝓘(ℝ, W).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ H (univ ×ˢ V) ∧
      ∀ w h, IsMatchOn e N (B w) (C w) h → h x₀ = c w → ∀ z ∈ V, H (w, z) = h z := fun x => by
    obtain ⟨ι, hι, hinj, h0, hιN⟩ := hchart x x.2
    obtain ⟨-, H, hH, hHh⟩ := hspread ι hι hinj hιN x ⟨0, h0⟩ (hgood x x.2)
    exact ⟨range ι, H, hι.isOpen_range, ⟨0, h0⟩, hιN, hH, hHh⟩
  choose V H hV hxV hVN hH hHh using hloc
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨K', hK', hKK', hK'N⟩ := exists_compact_between hK hN hKN
  obtain ⟨t, ht⟩ := hK'.elim_finite_subcover V hV fun z hz =>
    mem_iUnion.2 ⟨⟨z, hK'N hz⟩, hxV _⟩
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) (M := M) hK'.isClosed
    (fun k : t => V k) (fun k => hV k) fun z hz => by
      obtain ⟨k, hk, hzk⟩ := mem_iUnion₂.1 (ht hz)
      exact mem_iUnion.2 ⟨⟨k, hk⟩, hzk⟩
  refine ⟨fun p => ∑ k, φ k p.2 • H k p, interior K', isOpen_interior, hKK',
    interior_subset.trans hK'N, ?_, fun w h hh h0 z hz => ?_⟩
  · rintro ⟨w, z⟩
    refine ContMDiffAt.sum fun k _ => ?_
    by_cases hzk : z ∈ tsupport (φ k)
    · exact ((φ k).contMDiff.contMDiffAt.comp (w, z) contMDiffAt_snd).smul
        ((hH k).contMDiffAt ((isOpen_univ.prod (hV k)).mem_nhds ⟨trivial, hφ k hzk⟩))
    · refine (contMDiffAt_const (c := (0 : ℍ[ℝ]))).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (x := (w, z))
        ((isClosed_tsupport _).isOpen_compl.mem_nhds hzk)] with p hp
      simp [image_eq_zero_of_notMem_tsupport hp]
  · have hsum : ∑ k, φ k z = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact φ.sum_eq_one (interior_subset hz)
    show ∑ k, φ k z • H k (w, z) = h z
    rw [Finset.sum_congr rfl (g := fun k => φ k z • h z) fun k _ => ?_, ← Finset.sum_smul, hsum,
      one_smul]
    by_cases hzk : z ∈ tsupport (φ k)
    · rw [hHh k w h hh h0 z (hφ k hzk)]
    · simp [image_eq_zero_of_notMem_tsupport hzk]

end FarTopology.InstantonClosed.Casson
