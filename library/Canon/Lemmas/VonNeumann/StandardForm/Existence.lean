/-
Standard forms of separably acting algebras.
-/
import Canon.Lemmas.VonNeumann.ConnesFusion.Coherence
import Canon.Lemmas.VonNeumann.Modular.StandardForm
import Canon.Lemmas.VonNeumann.SpatialTensor.Normal

/-!
# Standard forms of separably acting algebras

On a separable space the amplification to countably many copies has a separating vector, made of
scalar multiples of a dense sequence. Restricted to the orbit of that vector the algebra has a
cyclic separating vector, hence a standard form. Connes fusion keeps separability, since on
bounded sets of bounded vectors it is continuous for pointwise convergence.

## Main results

* `VonNeumannAlgebra.nonempty_standardForm`: a separably acting algebra has a standard form.
* `VonNeumannAlgebra.RelativeTensorProduct.separableSpace`: a fusion of separable spaces is
  separable.
-/

universe u

open Filter Topology TopologicalSpace
open scoped InnerProductSpace ENNReal

noncomputable section

namespace VonNeumannAlgebra

variable {H K L : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]

set_option maxHeartbeats 1000000 in
/-- A standard form of an algebra, pulled back along an isomorphism. -/
private def StandardForm.pullback {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    (S : StandardForm N) (f : M.NormalStarAlgHom N)
    (hf : Function.Bijective f.1) : StandardForm M :=
  have hr : Set.range (S.rep.comp f.1) = Set.range S.rep := hf.surjective.range_comp S.rep
  have hn : ∀ φ : N.toStarSubalgebra → (S.space →L[ℂ] S.space), IsNormalMap φ →
      IsNormalMap fun x => φ (f.1 x) := by
    intro φ hφ
    first
    | exact hφ.comp f.2
    | exact hφ.comp f
    | exact f.2.comp hφ
    | exact IsNormalMap.comp f hφ
    | (unfold IsNormalMap at hφ ⊢
       exact hφ.comp f.2)
  ⟨S.space, S.rep.comp f.1, S.6.comp hf.injective, (hn _ S.7 :), by rw [hr]; exact S.8,
    S.J, S.10, S.cone, S.12, S.right.comp f.1,
    fun y ξ => (S.14 (f.1 y) ξ).trans
      (congrArg (fun x => S.J (S.rep x (S.J ξ))) (map_star f.1 y).symm),
    (hn _ S.15 :),
    fun z => by rw [hr]; exact (S.16 z).trans hf.surjective.exists,
    fun c hc => S.17 (f.1 c) (mem_commutant_iff.2 fun g hg => by
      obtain ⟨m, hm⟩ := hf.surjective ⟨g, hg⟩
      have h : m * c = c * m := Subtype.ext (mem_commutant_iff.1 hc m m.2)
      have h' : f.1 m * f.1 c = f.1 c * f.1 m := by rw [← map_mul f.1, h, map_mul]
      rw [hm] at h'
      exact congrArg Subtype.val h'),
    S.18,
    fun a ξ hξ => by
      have h := S.19 (f.1 a) ξ hξ
      rw [← map_star f.1] at h
      exact h⟩

/-- **A von Neumann algebra on a separable space has a standard form.** -/
theorem nonempty_standardForm [SeparableSpace H] (M : VonNeumannAlgebra H) :
    Nonempty (StandardForm M) := by
  classical
  let e : ℕ → H := denseSeq H
  let c : ℕ → ℝ := fun n => (1 / 2) ^ n / (1 + ‖e n‖)
  have hc : ∀ n, 0 < c n := fun n => by positivity
  have hcle : ∀ n, ‖(c n : ℂ) • e n‖ ≤ (1 / 2) ^ n := fun n => by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hc n)]
    rw [div_mul_eq_mul_div]
    exact div_le_of_le_mul₀ (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (e n)]) (by positivity))
  let Ω : lp (fun _ : ULift.{u} ℕ => H) 2 :=
    ⟨fun n => (c n.down : ℂ) • e n.down, memℓp_gen <| by
      refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
        ((summable_geometric_two).comp_injective ULift.down_injective)
      rw [show ((2 : ℝ≥0∞)).toReal = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      refine (pow_le_pow_left₀ (norm_nonneg _) (hcle _) 2).trans ?_
      exact pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) two_ne_zero⟩
  let ρ : M.toStarSubalgebra →⋆ₐ[ℂ]
      (lp (fun _ : ULift.{u} ℕ => H) 2 →L[ℂ] lp (fun _ : ULift.{u} ℕ => H) 2) :=
    (Bicommutant.ampStarAlgHom (ULift.{u} ℕ)).comp M.toStarSubalgebra.subtype
  have hρ : IsNormalMap fun x => ρ x := isNormalMap_ampCLM M (ULift.{u} ℕ)
  have hsep : ∀ x, ρ x Ω = 0 → x = 0 := fun x hx => by
    refine Subtype.ext (ContinuousLinearMap.coeFn_injective
      ((x : H →L[ℂ] H).continuous.ext_on (denseRange_denseSeq H) continuous_const ?_))
    rintro _ ⟨n, rfl⟩
    have h : (x : H →L[ℂ] H) ((c n : ℂ) • e n) = 0 :=
      congrArg (fun w : lp (fun _ : ULift.{u} ℕ => H) 2 => w ⟨n⟩) hx
    rw [map_smul] at h
    exact (smul_eq_zero.1 h).resolve_left (Complex.ofReal_ne_zero.2 (hc n).ne')
  let A : M.toStarSubalgebra →ₗ[ℂ] lp (fun _ : ULift.{u} ℕ => H) 2 :=
    (ContinuousLinearMap.apply ℂ _ Ω).toLinearMap.comp ρ.toAlgHom.toLinearMap
  let O := (LinearMap.range A).topologicalClosure
  have : CompleteSpace O := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hinv : ∀ x, ∀ v ∈ O, ρ x v ∈ O := fun x =>
    Submodule.topologicalClosure_minimal (t := O.comap (ρ x).toLinearMap) _
      (by
        rintro _ ⟨y, rfl⟩
        refine Submodule.le_topologicalClosure _ ⟨x * y, ?_⟩
        show ρ (x * y) Ω = ρ x (ρ y Ω)
        rw [map_mul]
        rfl)
      ((Submodule.isClosed_topologicalClosure _).preimage (ρ x).continuous)
  obtain ⟨π, hπ, hπW⟩ := exists_rep_of_isometry (S := (M : Set (H →L[ℂ] H)))
    (fun x hx => subset_generated _ hx) ρ hρ O.subtypeₗᵢ fun s hs =>
      ⟨⟨s, hs⟩, rfl, fun v => ⟨⟨⟨_, hinv _ _ v.2⟩, rfl⟩, ⟨⟨_, hinv _ _ v.2⟩, rfl⟩⟩⟩
  let Ω' : O := ⟨Ω, Submodule.le_topologicalClosure _ ⟨1, by
    show ρ 1 Ω = Ω
    rw [map_one]
    rfl⟩⟩
  have hΩ : ∀ x, (π x Ω' : lp (fun _ : ULift.{u} ℕ => H) 2) = A x := fun x => hπW x Ω'
  have hinj : Function.Injective π := (injective_iff_map_eq_zero π).2 fun x hx => hsep x <| by
    refine (hΩ x).symm.trans ?_
    rw [hx]
    rfl
  have hd : Dense ((fun x : O →L[ℂ] O => x Ω') '' (IsNormalMap.range π hπ : Set (O →L[ℂ] O))) := by
    refine Subtype.dense_iff.2 fun v hv => ?_
    have hv' : v ∈ closure (LinearMap.range A : Set (lp (fun _ : ULift.{u} ℕ => H) 2)) := hv
    refine closure_mono ?_ hv'
    rintro _ ⟨x, rfl⟩
    exact ⟨π x Ω', ⟨π x, ⟨x, rfl⟩, rfl⟩, hΩ x⟩
  obtain ⟨S⟩ := nonempty_standardForm_of_cyclic_separating (IsNormalMap.range π hπ) hd
    fun y hy h0 => by
      obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hy
      rw [hsep x ((hΩ x).symm.trans (congrArg Subtype.val h0)), map_zero]
  exact ⟨S.pullback (IsNormalMap.toRange π hπ)
    ⟨fun x y h => hinj (congrArg Subtype.val h), IsNormalMap.toRange_surjective π hπ⟩⟩

namespace RelativeTensorProduct

variable {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {P : VonNeumannAlgebra L}
  {S : StandardForm N} {X : Bimodule M N} {Y : Bimodule N P}

/-- **A fusion of separable spaces over a separable standard space is separable.** -/
theorem separableSpace [SeparableSpace S.space] [SeparableSpace X.space]
    [SeparableSpace Y.space] (F : RelativeTensorProduct S X Y) :
    SeparableSpace F.toBimodule.space := by
  let e : ℕ → S.space := denseSeq S.space
  let B : ℕ → Set (S.boundedVectors X) := fun n => {ξ | ‖(ξ : S.space →L[ℂ] X.space)‖ ≤ n}
  let Φ : S.boundedVectors X → (ℕ → X.space) := fun ξ m => (ξ : S.space →L[ℂ] X.space) (e m)
  have : SecondCountableTopology X.space := UniformSpace.secondCountable_of_separable _
  choose c hcB hc hdense using fun n =>
    (IsSeparable.of_separableSpace (Φ '' B n)).exists_countable_dense_subset
  choose g hgB hg using fun n z (hz : z ∈ c n) => hcB n hz
  let T : Set F.toBimodule.space := Set.range fun p : (Σ n, c n) × ℕ =>
    F.tmul (g p.1.1 p.1.2 p.1.2.2) (denseSeq Y.space p.2)
  have : ∀ n, Countable (c n) := fun n => (hc n).to_subtype
  have hT : IsSeparable T := (Set.countable_range _).isSeparable
  refine isSeparable_univ_iff.1 ((hT.span (R := ℂ)).closure.mono fun w _ => ?_)
  let V := (Submodule.span ℂ T).topologicalClosure
  show w ∈ (V : Set F.toBimodule.space)
  have hVc : IsClosed (V : Set F.toBimodule.space) := Submodule.isClosed_topologicalClosure _
  refine closure_minimal (Submodule.span_le.2 ?_) hVc (F.dense_span w)
  rintro _ ⟨⟨ξ, η⟩, rfl⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ‖(ξ : S.space →L[ℂ] X.space)‖
  obtain ⟨z, hzc, hz⟩ := mem_closure_iff_seq_limit.1 (hdense n ⟨ξ, hn, rfl⟩)
  let d : ℕ → S.boundedVectors X := fun k => g n (z k) (hzc k) - ξ
  have hd : ∀ v, Tendsto (fun k => (d k : S.space →L[ℂ] X.space) v) atTop (𝓝 0) := fun v => by
    have hr : ∀ k, ‖(d k : S.space →L[ℂ] X.space)‖ ≤ 2 * n := fun k =>
      (norm_sub_le _ _).trans ((add_le_add (hgB n (z k) (hzc k)) hn).trans_eq (two_mul _).symm)
    have h0 : ∀ m, Tendsto (fun k => (d k : S.space →L[ℂ] X.space) (e m)) atTop (𝓝 0) :=
      fun m => tendsto_sub_nhds_zero_iff.2
        ((tendsto_pi_nhds.1 hz m).congr fun k => (congrFun (hg n (z k) (hzc k)) m).symm)
    refine Metric.tendsto_atTop.2 fun ε hε => ?_
    obtain ⟨m, hm⟩ : ∃ m, ‖v - e m‖ * (2 * n + 1) < ε / 2 := by
      obtain ⟨m, hm⟩ := (denseRange_denseSeq S.space).exists_dist_lt v
        (show 0 < ε / 2 / (2 * n + 1) by positivity)
      exact ⟨m, by rw [← dist_eq_norm]; exact (lt_div_iff₀ (by positivity)).1 hm⟩
    obtain ⟨k₀, hk₀⟩ := Metric.tendsto_atTop.1 (h0 m) (ε / 2) (half_pos hε)
    refine ⟨k₀, fun k hk => ?_⟩
    have h1 := hk₀ k hk
    rw [dist_zero_right] at h1 ⊢
    have h2 : ‖(d k : S.space →L[ℂ] X.space) (v - e m)‖ ≤ ‖v - e m‖ * (2 * n + 1) := by
      refine ((d k).1.le_opNorm _).trans ?_
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left ((hr k).trans (by linarith)) (norm_nonneg _)
    calc ‖(d k : S.space →L[ℂ] X.space) v‖
        = ‖(d k : S.space →L[ℂ] X.space) (v - e m) +
            (d k : S.space →L[ℂ] X.space) (e m)‖ := by rw [← map_add, sub_add_cancel]
      _ ≤ _ := norm_add_le _ _
      _ < ε := by linarith
  have hlim : Tendsto (fun k => F.tmul (g n (z k) (hzc k)) η) atTop (𝓝 (F.tmul ξ η)) := by
    rw [← tendsto_sub_nhds_zero_iff]
    refine (F.tendsto_tmul_zero d (r := 2 * n) (fun k => (norm_sub_le _ _).trans
      ((add_le_add (hgB n (z k) (hzc k)) hn).trans_eq (two_mul _).symm)) hd η).congr fun k => ?_
    exact LinearMap.map_sub₂ F.tmulₗ _ _ η
  refine hVc.mem_of_tendsto hlim (Eventually.of_forall fun k => ?_)
  refine (denseRange_denseSeq Y.space).induction_on η
    (hVc.preimage (F.creation (g n (z k) (hzc k))).continuous) fun j => ?_
  exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(⟨n, ⟨_, hzc k⟩⟩, j), rfl⟩)

end RelativeTensorProduct

end VonNeumannAlgebra

end
