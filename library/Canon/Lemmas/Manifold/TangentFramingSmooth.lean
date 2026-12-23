/-
Continuous and smooth framings of a smooth manifold.
-/
import Canon.Lemmas.Manifold.SmoothTrivialisation
import Canon.Lemmas.Manifold.TangentFramingContinuous
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.VectorBundle.Hom

/-!
# Framings and smooth framings are the same up to homotopy

A framing of a smooth manifold `M` is an isomorphism of vector bundles `M × ℝⁿ ≅ TM`. On a
σ-compact Hausdorff manifold it makes no difference, up to homotopy, whether the isomorphism is
asked to be continuous or smooth. A partition of unity gives a smooth family of linear maps
`ℝⁿ → T_p M` that differs from a given framing by less than half of it, and the straight segment
between the two consists of isomorphisms.

## Main results

* `Manifold.isTangentFraming_iff_exists_smooth_end`: framings are the beginnings of continuous
  families of trivialisations with a smooth end.
* `Manifold.exists_framing_path_iff_exists_smooth_path`: two smooth framings are joined by
  framings if and only if they are joined by smooth framings.
-/

open scoped Manifold ContDiff Topology
open Set Bundle

namespace Manifold

/-- The inverses of a continuous family of invertible operators are a continuous family. -/
private theorem continuous_symm_of_continuous {V N : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V] [TopologicalSpace N] {e : N → V ≃L[ℝ] V}
    (he : Continuous fun q => (e q : V →L[ℝ] V)) :
    Continuous fun q => ((e q).symm : V →L[ℝ] V) := by
  have h1 : ∀ q, Ring.inverse (e q : V →L[ℝ] V) = ((e q).symm : V →L[ℝ] V) := fun q =>
    Ring.inverse_unit ((ContinuousLinearEquiv.unitsEquiv ℝ V).symm (e q))
  simp only [← h1]
  exact continuous_iff_continuousAt.2 fun q => ContinuousAt.comp (g := Ring.inverse)
    (f := fun q => (e q : V →L[ℝ] V))
    (NormedRing.inverse_continuousAt ((ContinuousLinearEquiv.unitsEquiv ℝ V).symm (e q)))
      he.continuousAt

/-- A continuous family of invertible operators, parametrised by a manifold, has a smooth family
of operators next to it. -/
theorem exists_contMDiffMap_norm_symm_sub_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {K : Type*} [TopologicalSpace K] (J : ModelWithCorners ℝ E' K)
    {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N] [SigmaCompactSpace N]
    [T2Space N] {e : N → V ≃L[ℝ] V} (he : Continuous fun q => (e q : V →L[ℝ] V)) :
    ∃ S : C^∞⟮J, N; 𝓘(ℝ, V →L[ℝ] V), V →L[ℝ] V⟯,
      ∀ q v, ‖(e q).symm (S q v) - v‖ ≤ 1 / 2 * ‖v‖ := by
  have hconv : ∀ q : N, Convex ℝ {B : V →L[ℝ] V | ‖((e q).symm : V →L[ℝ] V) ∘L B - 1‖ ≤ 1 / 2} := by
    intro q A hA B hB a b ha hb hab
    have h1 : ((e q).symm : V →L[ℝ] V) ∘L (a • A + b • B) - 1 =
        a • (((e q).symm : V →L[ℝ] V) ∘L A - 1) + b • (((e q).symm : V →L[ℝ] V) ∘L B - 1) := by
      rw [ContinuousLinearMap.comp_add, ContinuousLinearMap.comp_smul,
        ContinuousLinearMap.comp_smul, eq_sub_of_add_eq hab]
      module
    rw [Set.mem_ofPred_eq, h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    linarith [mul_le_mul_of_nonneg_left hA ha, mul_le_mul_of_nonneg_left hB hb]
  have hloc : ∀ q : N, ∃ B : V →L[ℝ] V, ∀ᶠ q' in 𝓝 q,
      B ∈ {B : V →L[ℝ] V | ‖((e q').symm : V →L[ℝ] V) ∘L B - 1‖ ≤ 1 / 2} := by
    refine fun q => ⟨e q, ?_⟩
    have h1 : Continuous fun q' => ‖((e q').symm : V →L[ℝ] V) ∘L (e q : V →L[ℝ] V) - 1‖ :=
      (((continuous_symm_of_continuous he).clm_comp continuous_const).sub continuous_const).norm
    refine (h1.continuousAt.eventually_lt continuousAt_const ?_).mono fun q' h => le_of_lt h
    rw [ContinuousLinearEquiv.coe_symm_comp_coe]
    show ‖(1 : V →L[ℝ] V) - 1‖ < 1 / 2
    rw [sub_self, norm_zero]
    norm_num
  obtain ⟨S, hS⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const (n := ⊤) J hconv hloc
  exact ⟨S, fun q v =>
    (((e q).symm : V →L[ℝ] V) ∘L S q - 1).le_of_opNorm_le (hS q) v⟩

/-- A linear map which moves each vector by at most half its length, followed by a linear
isomorphism, is a linear isomorphism. -/
theorem bijective_of_norm_symm_sub_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [AddCommGroup W] [Module ℝ W] (f : V ≃ₗ[ℝ] W) {g : V →ₗ[ℝ] W}
    (h : ∀ v, ‖f.symm (g v) - v‖ ≤ 1 / 2 * ‖v‖) : Function.Bijective g := by
  have hinj : Function.Injective (f.symm.toLinearMap ∘ₗ g) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => norm_le_zero_iff.1 ?_
    have h1 := h v
    rw [show f.symm (g v) = 0 from hv, zero_sub, norm_neg] at h1
    linarith [norm_nonneg v]
  have h2 : Function.Bijective (f.symm.toLinearMap ∘ₗ g) :=
    ⟨hinj, LinearMap.surjective_of_injective hinj⟩
  exact (f.symm.bijective.of_comp_iff' g).1 h2

section Model

variable {V H : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace H] {I : ModelWithCorners ℝ V H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- Next to a framing there is a smooth family of linear maps `ℝⁿ → T_p M`: read in the framing,
each of them moves a vector by at most half its length. -/
theorem exists_smooth_norm_symm_sub_le {F : (p : M) → V ≃ₗ[ℝ] TangentSpace I p}
    (h : Continuous fun x : TangentBundle I M => (F x.proj).symm x.2) :
    ∃ s : (p : M) → V →L[ℝ] TangentSpace I p,
      (∀ v, ContMDiff I I.tangent ∞ fun p : M => (⟨p, s p v⟩ : TangentBundle I M)) ∧
      ∀ p v, ‖(F p).symm (s p v) - v‖ ≤ 1 / 2 * ‖v‖ := by
  let L (p : M) : (V →L[ℝ] TangentSpace I p) →ₗ[ℝ] V →L[ℝ] V :=
    { toFun := fun B => LinearMap.toContinuousLinearMap ((F p).symm.toLinearMap ∘ₗ B.toLinearMap)
      map_add' := fun A B => by ext v : 1; simp
      map_smul' := fun c B => by ext v : 1; simp }
  have happly : ∀ {U : Set M} {s : (p : M) → V →L[ℝ] TangentSpace I p},
      ContMDiffOn I (I.prod 𝓘(ℝ, V →L[ℝ] V)) ∞ (fun p => TotalSpace.mk' (V →L[ℝ] V)
        (E := fun p : M => Bundle.Trivial M V p →L[ℝ] TangentSpace I p) p (s p)) U → ∀ v,
      ContMDiffOn I I.tangent ∞ (fun p => (⟨p, s p v⟩ : TangentBundle I M)) U := by
    intro U s hs v
    refine ContMDiffOn.clm_bundle_apply (F₁ := V) (F₂ := V) (E₁ := Bundle.Trivial M V)
      (E₂ := TangentSpace I) (b := fun p => p) (ϕ := s) (v := fun _ => v) hs ?_
    intro p hp
    rw [Bundle.contMDiffWithinAt_section]
    exact contMDiffWithinAt_const
  suffices hloc : ∀ x₀ : M, ∃ U ∈ 𝓝 x₀, ∃ s : (p : M) → V →L[ℝ] TangentSpace I p,
      ContMDiffOn I (I.prod 𝓘(ℝ, V →L[ℝ] V)) ∞ (fun p => TotalSpace.mk' (V →L[ℝ] V)
        (E := fun p : M => Bundle.Trivial M V p →L[ℝ] TangentSpace I p) p (s p)) U ∧
        ∀ p ∈ U, L p (s p) ∈ Metric.ball 1 (1 / 2) by
    obtain ⟨s, hs⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := ⊤)
      (F_fiber := V →L[ℝ] V) (fun p : M => Bundle.Trivial M V p →L[ℝ] TangentSpace I p)
      (fun p => L p ⁻¹' Metric.ball 1 (1 / 2)) (fun p => (convex_ball _ _).linear_preimage (L p))
      hloc
    refine ⟨s, fun v => contMDiffOn_univ.1 (happly s.contMDiff.contMDiffOn v), fun p v => ?_⟩
    exact (L p (s p) - 1).le_of_opNorm_le (mem_ball_iff_norm.1 (hs p)).le v
  intro x₀
  let e := trivializationAt (V →L[ℝ] V)
    (fun p : M => Bundle.Trivial M V p →L[ℝ] TangentSpace I p) x₀
  have hx₀ : x₀ ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let F₀ : V →L[ℝ] TangentSpace I x₀ :=
    { toLinearMap := (F x₀).toLinearMap
      cont := LinearMap.continuous_of_finiteDimensional _ }
  let c := (e ⟨x₀, F₀⟩).2
  have hsm : ContMDiffOn I (I.prod 𝓘(ℝ, V →L[ℝ] V)) ∞ (fun p => TotalSpace.mk' (V →L[ℝ] V)
        (E := fun p : M => Bundle.Trivial M V p →L[ℝ] TangentSpace I p) p (e.symm p c))
      e.baseSet := by
    refine ((e.contMDiffOn_symm (IB := I) (n := ∞)).comp
        (contMDiffOn_id.prodMk (contMDiffOn_const (c := c))) fun x hx => ?_).congr fun x hx => ?_
    · rw [e.target_eq]
      exact ⟨hx, mem_univ _⟩
    · exact e.mk_symm hx c
  have hval : e.symm x₀ c = F₀ := e.symm_apply_apply_mk hx₀ F₀
  have hcont : ContinuousAt (fun p => L p (e.symm p c)) x₀ := by
    refine continuousAt_clm_apply.2 fun v => ?_
    exact (h.comp_continuousOn (happly hsm v).continuousOn).continuousAt
      (e.open_baseSet.mem_nhds hx₀)
  have h1 : L x₀ (e.symm x₀ c) = 1 := by
    rw [hval]
    ext v : 1
    exact (F x₀).symm_apply_apply v
  exact ⟨_, Filter.inter_mem (e.open_baseSet.mem_nhds hx₀) (hcont.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (by rw [h1]; exact Metric.mem_ball_self (by norm_num)))),
    fun p => e.symm p c, hsm.mono inter_subset_left, fun p hp => hp.2⟩

/-- A continuous family of trivialisations with smooth ends may be replaced by a continuous family
of smooth trivialisations with the same ends. -/
theorem exists_contMDiff_path
    {G : unitInterval → (p : M) → V ≃ₗ[ℝ] TangentSpace I p}
    (hG : Continuous fun q : unitInterval × M × V =>
      (⟨q.2.1, G q.1 q.2.1 q.2.2⟩ : TangentBundle I M))
    (h0 : ContMDiff (I.prod 𝓘(ℝ, V)) I.tangent ∞ fun q : M × V =>
      (⟨q.1, G 0 q.1 q.2⟩ : TangentBundle I M))
    (h0' : ContMDiff I.tangent 𝓘(ℝ, V) ∞ fun x : TangentBundle I M => (G 0 x.proj).symm x.2)
    (h1 : ContMDiff (I.prod 𝓘(ℝ, V)) I.tangent ∞ fun q : M × V =>
      (⟨q.1, G 1 q.1 q.2⟩ : TangentBundle I M)) :
    ∃ G' : unitInterval → (p : M) → V ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : unitInterval × M × V =>
        (⟨q.2.1, G' q.1 q.2.1 q.2.2⟩ : TangentBundle I M)) ∧ G' 0 = G 0 ∧ G' 1 = G 1 ∧
      ∀ t, ContMDiff (I.prod 𝓘(ℝ, V)) I.tangent ∞ fun q : M × V =>
        (⟨q.1, G' t q.1 q.2⟩ : TangentBundle I M) := by
  -- the path in the coordinates of the first framing, and a smooth map next to it
  let m (t : ℝ) : unitInterval := projIcc 0 1 zero_le_one t
  let e (q : ℝ × M) : V ≃L[ℝ] V := ((G (m q.1) q.2).trans (G 0 q.2).symm).toContinuousLinearEquiv
  have he : ∀ q v, e q v = (G 0 q.2).symm (G (m q.1) q.2 v) := fun q v => rfl
  have hm : Continuous m := continuous_projIcc
  have hec : Continuous fun q : (ℝ × M) × V => e q.1 q.2 := by
    exact h0'.continuous.comp (hG.comp ((hm.comp continuous_fst.fst).prodMk
      (continuous_fst.snd.prodMk continuous_snd)))
  obtain ⟨S, hS⟩ := exists_contMDiffMap_norm_symm_sub_le (𝓘(ℝ, ℝ).prod I) (e := e)
    (continuous_clm_apply.2 fun v => hec.comp (continuous_id.prodMk continuous_const))
  -- stay at the ends while passing to the smooth map
  let c (t : unitInterval) : ℝ := max 0 (max (1 - 3 * (t : ℝ)) (3 * (t : ℝ) - 2))
  let r (t : unitInterval) : ℝ := m (3 * (t : ℝ) - 1)
  let K (t : unitInterval) (p : M) : V →ₗ[ℝ] V :=
    (1 - c t) • (S (r t, p)).toLinearMap + c t • (e (r t, p)).toLinearMap
  have hc : ∀ t, c t ∈ Icc (0 : ℝ) 1 := fun t => ⟨le_max_left _ _,
    max_le zero_le_one (max_le (by linarith [t.2.1]) (by linarith [t.2.2]))⟩
  have hr : ∀ t, c t ≠ 0 → r t = 0 ∨ r t = 1 := by
    intro t ht
    rcases lt_max_iff.1 ((hc t).1.lt_of_ne' ht) with h2 | h2
    · exact absurd h2 (lt_irrefl 0)
    rcases lt_max_iff.1 h2 with h2 | h2
    · exact Or.inl (congrArg Subtype.val (projIcc_of_le_left zero_le_one (by linarith)))
    · exact Or.inr (congrArg Subtype.val (projIcc_of_right_le zero_le_one (by linarith)))
  have he0 : ∀ p v, e (0, p) v = v := fun p v => by
    rw [he, show m 0 = 0 from projIcc_left _]
    exact (G 0 p).symm_apply_apply v
  have he1 : ∀ p v, e (1, p) v = (G 0 p).symm (G 1 p v) := fun p v => by
    rw [he, show m 1 = 1 from projIcc_right _]
  have hKv : ∀ t p v, K t p v = (1 - c t) • S (r t, p) v + c t • e (r t, p) v := fun t p v => rfl
  have hK : ∀ t p, Function.Bijective (K t p) := fun t p =>
    bijective_of_norm_symm_sub_le (e (r t, p)).toLinearEquiv fun v => by
      have h2 : (e (r t, p)).symm (K t p v) - v =
          (1 - c t) • ((e (r t, p)).symm (S (r t, p) v) - v) := by
        rw [hKv, map_add, map_smul, map_smul, ContinuousLinearEquiv.symm_apply_apply]
        module
      show ‖(e (r t, p)).symm (K t p v) - v‖ ≤ _
      rw [h2, norm_smul, Real.norm_of_nonneg (by linarith [(hc t).2])]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith [(hc t).1])).trans (hS _ v)
  have hKc : Continuous fun q : unitInterval × M × V => K q.1 q.2.1 q.2.2 := by
    have hc' : Continuous fun q : unitInterval × M × V => c q.1 := by fun_prop
    have hr' : Continuous fun q : unitInterval × M × V => (r q.1, q.2.1) := by
      refine (continuous_subtype_val.comp (hm.comp ?_)).prodMk continuous_snd.fst
      fun_prop
    exact ((continuous_const.sub hc').smul ((S.contMDiff.continuous.comp hr').clm_apply
      continuous_snd.snd)).add (hc'.smul (hec.comp (hr'.prodMk continuous_snd.snd)))
  have hKs : ∀ t, ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun q : M × V => K t q.1 q.2 := by
    intro t
    have h2 : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun q : M × V => S (r t, q.1) q.2 :=
      (S.contMDiff.comp (contMDiff_const.prodMk contMDiff_fst)).clm_apply contMDiff_snd
    have h2' : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun q : M × V =>
        (1 - c t) • S (r t, q.1) q.2 := (contDiff_const_smul (1 - c t)).contMDiff.comp h2
    have h3 : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun q : M × V => c t • e (r t, q.1) q.2 := by
      by_cases ht : c t = 0
      · simp only [ht, zero_smul]
        exact contMDiff_const
      have h4 : ContMDiff (I.prod 𝓘(ℝ, V)) 𝓘(ℝ, V) ∞ fun q : M × V => e (r t, q.1) q.2 := by
        rcases hr t ht with h | h
        · simp only [h, he0]
          exact contMDiff_snd
        · simp only [h, he1]
          exact h0'.comp h1
      exact (contDiff_const_smul (c t)).contMDiff.comp h4
    exact h2'.add h3
  refine ⟨fun t p => (LinearEquiv.ofBijective (K t p) (hK t p)).trans (G 0 p),
    h0.continuous.comp (continuous_snd.fst.prodMk hKc), ?_, ?_, fun t =>
      h0.comp (contMDiff_fst.prodMk (hKs t))⟩
  · have h2 : c 0 = 1 := by norm_num [c]
    have h3 : r 0 = 0 := congrArg Subtype.val (projIcc_of_le_left zero_le_one (by norm_num))
    funext p
    ext v
    show G 0 p (K 0 p v) = G 0 p v
    rw [hKv, h2, h3, he0, sub_self, zero_smul, zero_add, one_smul]
  · have h2 : c 1 = 1 := by norm_num [c]
    have h3 : r 1 = 1 := congrArg Subtype.val (projIcc_of_right_le zero_le_one (by norm_num))
    funext p
    ext v
    show G 0 p (K 1 p v) = G 1 p v
    rw [hKv, h2, h3, he1, sub_self, zero_smul, zero_add, one_smul, LinearEquiv.apply_symm_apply]

end Model

variable {n : ℕ} {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [T2Space M] {F F' : (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p}

/-- **Framings are smooth framings up to homotopy.** On a σ-compact Hausdorff smooth manifold a
family `F` of linear isomorphisms `ℝⁿ ≃ T_p M` is a framing if and only if it is the beginning
`G 0` of a continuous family of such isomorphisms `G t`, `0 ≤ t ≤ 1`, whose end `G 1` is a smooth
isomorphism of vector bundles `M × ℝⁿ ≅ TM`. -/
theorem isTangentFraming_iff_exists_smooth_end :
    IsTangentFraming F ↔
      ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
        (Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
          (⟨q.2.1, G q.1 q.2.1 q.2.2⟩ : TangentBundle I M)) ∧ G 0 = F ∧
        ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
          fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, G 1 q.1 q.2⟩ : TangentBundle I M) := by
  constructor
  · intro h
    obtain ⟨s, hs, hnear⟩ := exists_smooth_norm_symm_sub_le (continuous_snd.comp h.2)
    let g (t : unitInterval) (p : M) : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] TangentSpace I p :=
      (1 - (t : ℝ)) • (F p).toLinearMap + (t : ℝ) • (s p).toLinearMap
    have hg : ∀ t p v, (F p).symm (g t p v) = v + (t : ℝ) • ((F p).symm (s p v) - v) := by
      intro t p v
      simp only [g, LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul,
        LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe]
      module
    have hbij : ∀ t p, Function.Bijective (g t p) := fun t p =>
      bijective_of_norm_symm_sub_le (F p) fun v => by
        rw [hg, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (hnear p v)
    have hs' := contMDiff_trivialisation_of_vectorFields
      (F := fun p => LinearEquiv.ofBijective (g 1 p) (hbij 1 p)) fun i => by
        refine (hs (EuclideanSpace.single i 1)).congr fun p => ?_
        simp [g]
    refine ⟨fun t p => LinearEquiv.ofBijective (g t p) (hbij t p), ?_, ?_, hs'⟩
    · have h1 : Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
          (⟨q.2.1, s q.2.1 q.2.2⟩ : TangentBundle I M) :=
        (hs'.continuous.comp continuous_snd).congr fun q => by simp [g]
      have h2 : Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
          (F q.2.1).symm (s q.2.1 q.2.2) := (continuous_snd.comp h.2).comp h1
      refine (h.1.comp (continuous_snd.fst.prodMk (continuous_snd.snd.add
        ((continuous_subtype_val.comp continuous_fst).smul (h2.sub continuous_snd.snd))))).congr
          fun q => ?_
      show _ = (⟨q.2.1, g q.1 q.2.1 q.2.2⟩ : TangentBundle I M)
      rw [← (F q.2.1).apply_symm_apply (g q.1 q.2.1 q.2.2), hg]
      rfl
    · funext p
      ext v
      simp [g]
  · rintro ⟨G, hG, rfl, -⟩
    exact .of_continuous (hG.comp (continuous_const.prodMk continuous_id))

/-- **Homotopies of smooth framings may be smoothed.** On a σ-compact Hausdorff smooth manifold let
`F` and `F'` be smooth isomorphisms of vector bundles `M × ℝⁿ ≅ TM`. They are joined by a continuous
path of framings if and only if they are joined by a continuous path of smooth isomorphisms. -/
theorem exists_framing_path_iff_exists_smooth_path
    (hF : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
      fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F q.1 q.2⟩ : TangentBundle I M))
    (hF' : ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
      fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, F' q.1 q.2⟩ : TangentBundle I M)) :
    (∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
        (⟨q.2.1, G q.1 q.2.1 q.2.2⟩ : TangentBundle I M)) ∧ G 0 = F ∧ G 1 = F' ∧
      ∀ t, IsTangentFraming (G t)) ↔
    ∃ G : unitInterval → (p : M) → EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] TangentSpace I p,
      (Continuous fun q : unitInterval × M × EuclideanSpace ℝ (Fin n) =>
        (⟨q.2.1, G q.1 q.2.1 q.2.2⟩ : TangentBundle I M)) ∧ G 0 = F ∧ G 1 = F' ∧
      ∀ t, ContMDiff (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) I.tangent ∞
        fun q : M × EuclideanSpace ℝ (Fin n) => (⟨q.1, G t q.1 q.2⟩ : TangentBundle I M) := by
  constructor
  · rintro ⟨G, hG, rfl, rfl, -⟩
    exact exists_contMDiff_path hG hF (contMDiff_snd.comp (contMDiff_trivialisation_symm hF)) hF'
  · rintro ⟨G, hG, h0, h1, hs⟩
    exact ⟨G, hG, h0, h1, fun t => .of_continuous (hs t).continuous⟩

end Manifold
