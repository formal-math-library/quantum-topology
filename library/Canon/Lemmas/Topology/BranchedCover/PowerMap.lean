import Canon.Lemmas.Covering.ProdMap
import Canon.Lemmas.Topology.BranchedCover.Proper
import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Power maps are branched coverings

* `IsBranchedCovering.of_homeomorph`: branched coverings are carried along homeomorphisms.
* `isBranchedCovering_restrictPreimage_pow`: over an open subset of `ℂ × F` the map
  `(z, t) ↦ (z ^ m, t)` is a branched covering over the axis.
-/

open Set Topology TopologicalSpace

/-- Branched coverings are carried along homeomorphisms of the two spaces. -/
theorem IsBranchedCovering.of_homeomorph {M X M' X' : Type*} [TopologicalSpace M]
    [TopologicalSpace X] [TopologicalSpace M'] [TopologicalSpace X'] {p : M → X} {B : Set X}
    {p' : M' → X'} {B' : Set X'} (hp : IsBranchedCovering p' B') (e : M ≃ₜ M') (e' : X ≃ₜ X')
    (h : ∀ x, e' (p x) = p' (e x)) (hB : ∀ y, y ∈ B ↔ e' y ∈ B') : IsBranchedCovering p B := by
  obtain rfl : B = e' ⁻¹' B' := ext hB
  obtain rfl : p = e'.symm ∘ p' ∘ e := funext fun x => e'.eq_symm_apply.2 (h x)
  have hcomp : ∀ (S : Set M') (x : M), e x ∈ S →
      connectedComponentIn (e ⁻¹' S) x = e ⁻¹' connectedComponentIn S (e x) := fun S x hx => by
    have h := e.symm.image_connectedComponentIn hx
    rwa [e.image_symm, e.symm_apply_apply, eq_comm] at h
  refine ⟨e'.symm.surjective.comp (hp.surjective.comp e.surjective),
    (hp.isCoveringMapOn.comp_homeomorph e).homeomorph_comp e'.symm, fun y N hN => ?_,
    fun x N hN => ?_, fun x => ?_, fun {y K} hK hc => ?_⟩
  · obtain ⟨V, hVN, hV, hy, hVc⟩ := hp.exists_isConnected_diff (e' y)
      (e'.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e'.symm_apply_apply]))
    exact ⟨e' ⁻¹' V, fun z hz => by simpa using hVN hz, hV.preimage e'.continuous, hy,
      e'.isConnected_preimage.2 hVc⟩
  · obtain ⟨V, hVN, hV, hy, hVc⟩ := hp.exists_isConnected_diff_preimage (e x)
      (e.symm.continuous.continuousAt.preimage_mem_nhds (by rwa [e.symm_apply_apply]))
    refine ⟨e ⁻¹' V, fun z hz => by simpa using hVN hz, hV.preimage e.continuous, hy, ?_⟩
    convert e.isConnected_preimage.2 hVc using 1
    ext z
    simp
  · rw [e.nhds_eq_comap x]
    refine ((hp.hasBasis_nhds (e x)).comap e).to_hasBasis (fun U hU => ?_) fun U hU => ?_
    · refine ⟨e' ⁻¹' U, ⟨hU.1.preimage e'.continuous, by simpa using hU.2⟩, ?_⟩
      rw [← hcomp _ _ hU.2]
      exact connectedComponentIn_mono _ fun z hz => by simpa using hz
    · exact ⟨e'.symm ⁻¹' U, ⟨hU.1.preimage e'.symm.continuous, hU.2⟩,
        (hcomp (p' ⁻¹' (e'.symm ⁻¹' U)) _ hU.2).ge⟩
  · let c := OpenNhdsOf.comap (e' : C(X, X')) y
    have hpre (U : OpenNhdsOf (e' y)) : e'.symm ∘ p' ∘ e ⁻¹' (c U) = e ⁻¹' (p' ⁻¹' U) :=
      ext fun z => iff_of_eq (congrArg (· ∈ U) (e'.apply_symm_apply _))
    obtain ⟨x, ⟨hx, hxK⟩, huniq⟩ := hp.existsUnique_mem (K := fun U => e.symm ⁻¹' K (c U))
      (fun U V hUV => preimage_mono (hK (OrderHomClass.mono c hUV))) fun U => by
        obtain ⟨x, hx, hKx⟩ := hc (c U)
        rw [hpre] at hx hKx
        refine ⟨e x, hx, ?_⟩
        rw [hKx, hcomp (p' ⁻¹' (U : Set X')) x hx, ← preimage_comp, e.self_comp_symm, preimage_id]
    have hsurj : ∀ U : OpenNhdsOf y, ∃ V, c V = U := fun U =>
      ⟨⟨⟨e'.symm ⁻¹' U, U.isOpen.preimage e'.symm.continuous⟩, by simpa using U.mem⟩,
        SetLike.ext' (ext fun z => iff_of_eq (congrArg (· ∈ U) (e'.symm_apply_apply z)))⟩
    refine ⟨e.symm x, ⟨by simp [hx], fun U => ?_⟩, fun z ⟨hz, hzK⟩ => ?_⟩
    · obtain ⟨V, rfl⟩ := hsurj U
      exact hxK V
    · exact e.eq_symm_apply.2 (huniq _ ⟨e'.symm_apply_eq.1 hz, fun U => by simpa using hzK (c U)⟩)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Small neighbourhoods in `ℂ × F` are connected off the axis. -/
theorem exists_isConnected_diff_axis (q : ℂ × F) {N : Set (ℂ × F)} (hN : N ∈ 𝓝 q) :
    ∃ V ⊆ N, IsOpen V ∧ q ∈ V ∧ IsConnected (V \ {v | v.1 = 0}) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hN
  obtain ⟨z, t⟩ := q
  rw [← ball_prod_same] at hball
  rcases eq_or_ne z 0 with rfl | hz
  · refine ⟨_, hball, Metric.isOpen_ball.prod Metric.isOpen_ball, by simp [hε], ?_⟩
    have h : Metric.ball (0 : ℂ) ε ×ˢ Metric.ball t ε \ {v | v.1 = 0} =
        ((fun a : ℝ × ℝ => (a.1 : ℂ) * Complex.exp (a.2 * Complex.I)) '' Ioo 0 ε ×ˢ univ) ×ˢ
          Metric.ball t ε := by
      ext ⟨w, u⟩
      simp only [mem_sdiff, mem_prod, mem_ball_zero_iff, mem_ofPred_eq, mem_image, mem_Ioo,
        mem_univ, and_true, Prod.exists]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨⟨‖w‖, w.arg, ⟨norm_pos_iff.2 h3, h1⟩, Complex.norm_mul_exp_arg_mul_I w⟩, h2⟩
      · rintro ⟨⟨r, θ, ⟨h0, h1⟩, rfl⟩, h2⟩
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg h0.le]
        exact ⟨⟨h1, h2⟩, mul_ne_zero (by exact_mod_cast h0.ne') (Complex.exp_ne_zero _)⟩
    rw [h]
    exact (((isConnected_Ioo hε).prod isConnected_univ).image _ (by fun_prop)).prod
      (Metric.isConnected_ball hε)
  · refine ⟨Metric.ball z (min ε ‖z‖) ×ˢ Metric.ball t ε,
      (prod_mono_left (Metric.ball_subset_ball (min_le_left _ _))).trans hball,
      Metric.isOpen_ball.prod Metric.isOpen_ball, by simp [hε, hz], ?_⟩
    rw [sdiff_eq_left.2]
    · exact (Metric.isConnected_ball (by simp [hε, hz])).prod (Metric.isConnected_ball hε)
    · refine disjoint_left.2 fun v hv hv0 => ?_
      have h := (Metric.mem_ball.1 hv.1).trans_le (min_le_right _ _)
      rw [show v.1 = 0 from hv0, dist_zero_left] at h
      exact lt_irrefl _ h

/-- **A power map is a branched covering**: over an open subset of `ℂ × F` the map
`(z, t) ↦ (z ^ m, t)` is one over the axis. -/
theorem isBranchedCovering_restrictPreimage_pow {m : ℕ} (hm : 0 < m) {S : Set (ℂ × F)}
    (hS : IsOpen S) :
    IsBranchedCovering (S.restrictPreimage fun q : ℂ × F => (q.1 ^ m, q.2))
      (Subtype.val ⁻¹' {q | q.1 = 0}) := by
  have hroots : ∀ w : ℂ, {z : ℂ | z ^ m = w}.Finite := fun w => by
    refine (Polynomial.nthRoots m w).toFinset.finite_toSet.subset fun z hz => ?_
    simpa [Polynomial.mem_nthRoots hm] using hz
  have hfin : ∀ q : ℂ × F, ((fun q : ℂ × F => (q.1 ^ m, q.2)) ⁻¹' {q}).Finite := fun q =>
    ((hroots q.1).image fun z => (z, q.2)).subset fun v hv =>
      ⟨v.1, congrArg Prod.fst hv, Prod.ext rfl (congrArg Prod.snd hv).symm⟩
  have hpow : IsProperMap fun z : ℂ => z ^ m :=
    isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨by fun_prop, isClosedMap_pow ℂ m,
      fun w => (hroots w).isCompact⟩
  have hfin' : ∀ q : S, ((S.restrictPreimage fun q : ℂ × F => (q.1 ^ m, q.2)) ⁻¹' {q}).Finite :=
    fun q => Finite.of_finite_image ((hfin q).subset (image_subset_iff.2 fun v hv =>
      congrArg Subtype.val hv)) Subtype.val_injective.injOn
  have hS' : IsOpen ((fun q : ℂ × F => (q.1 ^ m, q.2)) ⁻¹' S) := hS.preimage (by fun_prop)
  have hcov : IsCoveringMapOn (fun q : ℂ × F => (q.1 ^ m, q.2)) {q | q.1 = 0}ᶜ := fun q hq =>
    ((isCoveringMapOn_npow m (by exact_mod_cast hm.ne') q.1 hq).prodMap
      (IsCoveringMap.id q.2)).to_isEvenlyCovered_preimage
  refine .of_isProperMap (isProperMap_iff_isClosedMap_and_compact_fibers.2
      ⟨Continuous.restrictPreimage (by fun_prop),
        (hpow.prodMap isProperMap_id).isClosedMap.restrictPreimage S,
        fun q => (hfin' q).isCompact⟩)
    (restrictPreimage_surjective S fun q => ?_) hfin' (hcov.restrictPreimage S)
    (fun y N => exists_isConnected_diff_subtype (fun _ _ => exists_isConnected_diff_axis _) hS y)
    fun x N hN => ?_
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq q.1 hm
    exact ⟨(z, q.2), Prod.ext hz rfl⟩
  · convert exists_isConnected_diff_subtype (fun _ _ => exists_isConnected_diff_axis _) hS' x hN
      using 6
    ext v
    simp [hm.ne']
