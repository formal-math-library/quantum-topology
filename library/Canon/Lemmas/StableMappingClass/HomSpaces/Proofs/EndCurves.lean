/-
The ends of a bordism to be built, as a closed oriented one-manifold.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Lemmas.Manifold.SubmersiveLevelSet.Basic
import Canon.Lemmas.StableMappingClass.HomSpaces.PlaneRotation
import Canon.Lemmas.StableMappingClass.HomSpaces.Proofs.EndFamily

/-!
# The curves at the two ends

The family of the two ends cuts the two levels in a compact curve.  A structure of complex lines
orients it: a tangent vector `u` is positive when `(a + b - 2 t) ⟨i ℓ(∂ₜ), ℓ(u)⟩` is negative,
with `ℓ` the structure and `t` the level.  Then a surface leaving the curve inwards gets from the
boundary orientation the orientation of the structure.

## Main results

* `StableMappingClass.HomSpaces.exists_domainChart_equation`
* `StableMappingClass.HomSpaces.exists_endCurves`
-/

open Bundle Set Filter Topology Function Module Manifold HigherBord CobordismProgram
open CobordismProgram.TangentialFibre (vec)
open StableMappingClass.Classifying (IsFinitary exists_linear_of_bundleMap isFinitary_vec)
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.HomSpaces

/-- A set with an equation at a point has a chart there. -/
theorem exists_domainChart_equation {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {n c : ℕ} {N : Set V} {x : V} {F : V → Fin c → ℝ}
    (hF : IsLocalEquation N x F) (hdim : c + n = finrank ℝ V) :
    ∃ C : DomainChart (𝓡 n) N, x ∈ C.source := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨hFs, hsurj, U, hU, hxU, hNU⟩ := hF
  obtain ⟨pr, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := n)
    (by rw [finrank_fin_fun]; omega) hsurj
  set f : V → EuclideanSpace ℝ (Fin n) × (Fin c → ℝ) := fun y => (pr y, F y) with hfdef
  have hf : ContDiff ℝ ∞ f := pr.contDiff.prodMk hFs
  obtain ⟨Γ, hxΓ, hΓU, hΓf, -, hΓs⟩ := exists_openPartialHomeomorph_contDiffOn hU hxU
    hf.contDiffOn (a := x) (A := T)
    (hT ▸ pr.hasFDerivAt.prodMk ((hFs.differentiable (by simp)) x).hasFDerivAt)
  have hmem : ∀ y ∈ Γ.source, y ∈ N ↔ F y = 0 := fun y hy =>
    ⟨fun h => ((Set.ext_iff.1 hNU y).1 ⟨h, hΓU hy⟩).1,
      fun h => ((Set.ext_iff.1 hNU y).2 ⟨h, hΓU hy⟩).1⟩
  refine ⟨⟨Γ.source, {z | (z, (0 : Fin c → ℝ)) ∈ Γ.target}, fun y => pr y, fun z => Γ.symm (z, 0),
    Γ.open_source, Γ.open_target.preimage (continuous_id.prodMk continuous_const),
    pr.contDiff.contDiffOn,
    hΓs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => hz, ?_, ?_, ?_, ?_⟩, hxΓ⟩
  · rintro y ⟨hyN, hy⟩
    refine ⟨?_, by simp⟩
    have e : Γ y = (pr y, 0) := (hΓf y).trans (Prod.ext rfl ((hmem y hy).1 hyN))
    exact (e ▸ Γ.map_source hy :)
  · rintro z ⟨hz, -⟩
    have h : f (Γ.symm (z, 0)) = (z, 0) := by rw [← hΓf, Γ.right_inv hz]
    exact ⟨(hmem _ (Γ.map_target hz)).2 (congrArg Prod.snd h), Γ.map_target hz⟩
  · rintro y ⟨hyN, hy⟩
    show Γ.symm (pr y, 0) = y
    rw [show ((pr y, 0) : EuclideanSpace ℝ (Fin n) × (Fin c → ℝ)) = Γ y from
      (Prod.ext rfl ((hmem y hy).1 hyN).symm : (pr y, 0) = f y).trans (hΓf y).symm, Γ.left_inv hy]
  · rintro z ⟨hz, -⟩
    show (f (Γ.symm (z, 0))).1 = z
    rw [← hΓf, Γ.right_inv hz]

variable {A B : CobObj ComplexModel ComplexFibre 2 0} {m : ℝ} {r : ℕ} {M : Set (Total r 1 0)}
  {f : verticalBundle M → TotalSpace ComplexModel ComplexFibre}

/-- The points of the family of the ends at the two levels. -/
def endLevels (M : Set (Total r 1 0)) (a b : ℝ) : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) :=
  {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ M ∧ (y.2 0 = a ∨ y.2 0 = b)}

/-- The two levels have charts. -/
theorem exists_domainChart_endLevels (hM : IsFamily 2 (offTime m) M)
    (hG : bundleGraph f = endGraph A B m) {a b : ℝ} (ham : a < m) (hmb : m < b)
    (x : endLevels M a b) : ∃ C : DomainChart (𝓡 1) (endLevels M a b), (x : _ × _) ∈ C.source := by
  obtain ⟨y, hy, ht⟩ := x
  have hym : y.2 0 ≠ m := by rcases ht with h | h <;> linarith
  obtain ⟨c, G, hdim, hGs, hsurj, U, hU, hxU, hNU⟩ := exists_localEquation hM hy
  set H : (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ _ _) with hH
  set e : (Fin r → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1) with he
  have hker : fderiv ℝ G y e = 0 := by
    have hd : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hev : ∀ᶠ t in 𝓝 (0 : ℝ),
        y + t • e ∈ {y | (y.1, y.2, ExtSimplex.vertex 0) ∈ M} := by
      filter_upwards [(isOpen_lt continuous_const (by fun_prop :
        Continuous fun t : ℝ => (y.2 0 - m) * (y.2 0 + t - m))).mem_nhds
        (show (0 : ℝ) < (y.2 0 - m) * (y.2 0 + 0 - m) by
          rw [add_zero]; exact mul_self_pos.2 (sub_ne_zero.2 hym))] with t ht'
      obtain ⟨h₁, -, -⟩ := exists_translate_of_endFamily hG hy (Submodule.zero_mem _) ht'
      simpa [he, Pi.add_def] using h₁
    exact LinearMap.mem_ker.1 (tangentSpace_le_ker ⟨hGs, hsurj, U, hU, hxU, hNU⟩
      (mem_tangentSpace_of_hasDerivAt hd (by simp) hev))
  set G' : (Fin r → ℝ) × (Fin 1 → ℝ) → Fin (c + 1) → ℝ :=
    fun z => Fin.snoc (G z) (H z - y.2 0) with hG'
  have hG'd : HasFDerivAt G' (ContinuousLinearMap.pi (Fin.lastCases H fun i =>
      (ContinuousLinearMap.proj i).comp (fderiv ℝ G y))) y := by
    refine hasFDerivAt_pi.2 fun j => ?_
    induction j using Fin.lastCases with
    | last => simpa [hG'] using H.hasFDerivAt.sub_const (y.2 0)
    | cast i => simpa [hG'] using hasFDerivAt_pi'.1 (hGs.differentiable (by simp) y).hasFDerivAt i
  have hG's : ContDiff ℝ ∞ G' := contDiff_pi.2 fun j => by
    induction j using Fin.lastCases with
    | last => simpa [hG'] using H.contDiff.sub contDiff_const
    | cast i => simpa [hG'] using contDiff_pi.1 hGs i
  have hsurj' : Surjective (fderiv ℝ G' y) := by
    intro w
    obtain ⟨v, hv⟩ := hsurj fun i => w i.castSucc
    refine ⟨v + (w (Fin.last c) - H v) • e, funext fun j => ?_⟩
    rw [hG'd.fderiv]
    induction j using Fin.lastCases with
    | last => simp [hH, he]
    | cast i => simp [map_add, map_smul, hker, ← congrFun hv i]
  set O : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) :=
    U ∩ {z | 0 < (y.2 0 - m) * (H z - m)} with hO
  have hOo : IsOpen O := hU.inter (isOpen_lt continuous_const (by fun_prop))
  suffices hset : endLevels M a b ∩ O = G' ⁻¹' {0} ∩ O from
    exists_domainChart_equation (n := 1) (N := endLevels M a b) (x := y) (F := G')
      ⟨hG's, hsurj', O, hOo, ⟨hxU, show 0 < (y.2 0 - m) * (y.2 0 - m) from
        mul_self_pos.2 (sub_ne_zero.2 hym)⟩, hset⟩ (by omega)
  ext z
  constructor
  · rintro ⟨⟨hz, hzt⟩, hzO⟩
    refine ⟨funext fun j => ?_, hzO⟩
    induction j using Fin.lastCases with
    | last =>
      have hpos : 0 < (y.2 0 - m) * (z.2 0 - m) := hzO.2
      simp only [hG', Fin.snoc_last, hH, Pi.zero_apply]
      show z.2 0 - y.2 0 = 0
      rcases ht with h | h <;> rcases hzt with h' | h' <;> first
        | linarith
        | (rw [h, h'] at hpos; nlinarith)
    | cast i => simpa [hG'] using congrFun ((Set.ext_iff.1 hNU z).1 ⟨hz, hzO.1⟩).1 i
  · rintro ⟨hz, hzO⟩
    have h0 : z.2 0 = y.2 0 := by
      have := congrFun (show G' z = 0 from hz) (Fin.last c)
      simpa [hG', hH, sub_eq_zero] using this
    refine ⟨⟨((Set.ext_iff.1 hNU z).2 ⟨funext fun i => ?_, hzO.1⟩).1, h0 ▸ ht⟩, hzO⟩
    simpa [hG'] using congrFun (show G' z = 0 from hz) i.castSucc

/-- The curve at the two levels is compact. -/
theorem isCompact_endLevels (hM : IsFamily 2 (offTime m) M) {a b : ℝ} (ham : a < m) (hmb : m < b) :
    IsCompact (endLevels M a b) := by
  let Z : Set ((Fin 1 → ℝ) × ExtSimplex 0) :=
    (fun u : ℝ => ((fun _ => u), ExtSimplex.vertex 0)) '' {a, b}
  have hZ : IsCompact Z := (Set.toFinite {a, b}).isCompact.image (by fun_prop)
  have hZΩ : Z ⊆ offTime m := by
    rintro _ ⟨u, rfl | rfl, rfl⟩
    · exact ham.ne
    · exact hmb.ne'
  convert (hM.isCompact_inter Z hZΩ hZ).image (f := fun x : Total r 1 0 => (x.1, x.2.1))
    (continuous_fst.prodMk (continuous_fst.comp continuous_snd)) using 1
  ext y
  constructor
  · rintro ⟨hy, hyt⟩
    exact ⟨(y.1, y.2, ExtSimplex.vertex 0), ⟨hy, y.2 0, hyt, Prod.ext (funext fun i => by
      rw [Subsingleton.elim i 0]) rfl⟩, rfl⟩
  · rintro ⟨x, ⟨hx, u, hu, he⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · show (x.1, x.2.1, ExtSimplex.vertex 0) ∈ M
      rwa [← ExtSimplex.eq_vertex_zero x.2.2]
    · show x.2.1 0 = a ∨ x.2.1 0 = b
      rw [← congrFun (congrArg Prod.fst he) 0]
      exact hu

/-- A map into the two levels moves no time. -/
theorem mfderiv_time_eq_zero {E H S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace S] [ChartedSpace H S]
    {J : S → (Fin r → ℝ) × (Fin 1 → ℝ)} {a b : ℝ} (hab : a < b)
    (hJ : ∀ x, (J x).2 0 = a ∨ (J x).2 0 = b) {x : S}
    (hd : MDifferentiableAt I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x) (u : TangentSpace I x) :
    (id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
      (mfderiv I 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x u)).2 0 = 0 := by
  let P : (Fin r → ℝ) × (Fin 1 → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).comp
      (ContinuousLinearMap.snd ℝ _ _)
  have hc : ContinuousAt (fun w => P (J w)) x := P.continuous.continuousAt.comp hd.continuousAt
  have hconst : (fun w => P (J w)) =ᶠ[𝓝 x] fun _ => P (J x) := by
    filter_upwards [hc.eventually (Metric.ball_mem_nhds _ (sub_pos.2 hab))] with w hw
    rw [Real.dist_eq, abs_lt] at hw
    have h1 : P (J w) = (J w).2 0 := rfl
    have h2 : P (J x) = (J x).2 0 := rfl
    rcases hJ x with h | h <;> rcases hJ w with h' | h' <;> linarith [hw.1, hw.2]
  have h := (P.hasMFDerivAt (x := J x)).comp x hd.hasMFDerivAt
  have h0 : HasMFDerivAt I 𝓘(ℝ, ℝ) (fun w => P (J w)) x 0 :=
    (hasMFDerivAt_const (P (J x)) x).congr_of_eventuallyEq hconst
  exact DFunLike.congr_fun (hasMFDerivAt_unique h h0) u

/-- The pairing of the structure between the line of time and a nonzero level vector is nonzero. -/
theorem coordDot_complexJ_timeVector_ne_zero (hf : IsBundleMap ComplexModel M f)
    (hG : bundleGraph f = endGraph A B m) {line : M → ComplexLine}
    {L : ∀ p : M, verticalSpace M p.1 →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : ∀ p, Injective (L p) ∧ (∀ v, complexJ (L p v) ∈ LinearMap.range (L p)) ∧
      ∀ v : verticalSpace M p.1, (f ⟨(p.1, v.1), p.2, v.2⟩).proj = line p ∧
        vec (f ⟨(p.1, v.1), p.2, v.2⟩).snd = L p v)
    {y : (Fin r → ℝ) × (Fin 1 → ℝ)} (hy : (y.1, y.2, ExtSimplex.vertex 0) ∈ M) (hym : y.2 0 ≠ m)
    (he : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
      verticalSpace M (y.1, y.2, ExtSimplex.vertex 0))
    {u : verticalSpace M (y.1, y.2, ExtSimplex.vertex 0)} (hu0 : u.1.2 0 = 0) (hu : u ≠ 0) :
    coordDot (complexJ (L ⟨_, hy⟩ ⟨_, he⟩)) (L ⟨_, hy⟩ u) ≠ 0 := by
  intro h1
  set p : M := ⟨_, hy⟩
  set e : (Fin r → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1)
  obtain ⟨w, hw⟩ := (hL p).2.1 ⟨e, he⟩
  obtain ⟨c, d, hpq⟩ := exists_eq_smul_timeVector_add hf hG hy hym u.2 hu0
    (fun h => hu (Subtype.ext h)) w.1 w.2
  have hLw : L p w = c • L p ⟨e, he⟩ + d • L p u := by
    rw [show w = c • (⟨e, he⟩ : verticalSpace M p.1) + d • u from
      Subtype.ext hpq, map_add, map_smul, map_smul]
  have h2 : coordDot (complexJ (L p ⟨e, he⟩)) (complexJ (L p ⟨e, he⟩)) = 0 := by
    conv_lhs => arg 2; rw [show complexJ (L p ⟨e, he⟩) = L p w from hw.symm, hLw]
    rw [map_add, map_smul, map_smul, coordDot_comm (complexJ (L p ⟨e, he⟩)) (L p ⟨e, he⟩),
      coordDot_self_complexJ, h1, smul_zero, smul_zero, add_zero]
  rw [coordDot_complexJ] at h2
  refine (coordDot_self_pos fun h3 => ?_).ne' h2
  have h4 : (⟨e, he⟩ : verticalSpace M p.1) = 0 :=
    (hL p).1 (h3.trans (map_zero _).symm)
  exact one_ne_zero (congrFun (congrArg Prod.snd (congrArg Subtype.val h4)) 0)

/-- The pairing of the structure between the line of time and the vectors of a chart is
continuous. -/
theorem continuousAt_timePairing {S : Type} [TopologicalSpace S] [LocallyCompactSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) S] [IsManifold (𝓡 1) 1 S]
    (hf : IsBundleMap ComplexModel M f) {line : M → ComplexLine}
    {L : ∀ p : M, verticalSpace M p.1 →ₗ[ℝ] (ℕ →₀ ℝ)}
    (hL : ∀ p, Injective (L p) ∧ (∀ v, complexJ (L p v) ∈ LinearMap.range (L p)) ∧
      ∀ v : verticalSpace M p.1, (f ⟨(p.1, v.1), p.2, v.2⟩).proj = line p ∧
        vec (f ⟨(p.1, v.1), p.2, v.2⟩).snd = L p v)
    {J : S → (Fin r → ℝ) × (Fin 1 → ℝ)}
    (hJ : ContMDiff (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ J)
    (hJM : ∀ x, ((J x).1, (J x).2, ExtSimplex.vertex 0) ∈ M)
    (hev : ∀ x, ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
      verticalSpace M ((J x).1, (J x).2, ExtSimplex.vertex 0))
    (hDv : ∀ x u, mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x u ∈
      verticalSpace M ((J x).1, (J x).2, ExtSimplex.vertex 0))
    (x₀ : S) (v : EuclideanSpace ℝ (Fin 1)) :
    ContinuousAt (fun x => coordDot (complexJ (L ⟨_, hJM x⟩ ⟨_, hev x⟩))
      (L ⟨_, hJM x⟩ ⟨_, hDv x (tangentCoordChange (𝓡 1) x₀ x x v)⟩)) x₀ := by
  let pt : S → M := fun x => ⟨((J x).1, (J x).2, ExtSimplex.vertex 0), hJM x⟩
  let e : (Fin r → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1)
  let D : ∀ x : S, TangentSpace (𝓡 1) x →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) := fun x =>
    mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) J x
  let Le : S → ℕ →₀ ℝ := fun x => L (pt x) ⟨e, hev x⟩
  have hpt : Continuous fun x : S => ((pt x).1 : Total r 1 0) :=
    (continuous_fst.comp hJ.continuous).prodMk
      ((continuous_snd.comp hJ.continuous).prodMk continuous_const)
  have he' : Continuous fun x : S => f ⟨((pt x).1, e), (pt x).2, hev x⟩ :=
    hf.1.comp ((hpt.prodMk continuous_const).subtype_mk _)
  have hfin : IsFinitary Le := by
    have h := isFinitary_vec (B := S) continuous_id (s := id) continuous_id he' fun _ => rfl
    exact IsFinitary.congr_local fun x => ⟨_, h, Eventually.of_forall fun w =>
      ((hL (pt w)).2.2 ⟨e, hev w⟩).2.symm⟩
  obtain ⟨N, hN⟩ := hfin.complexJ.exists_bound x₀
  have h1 : ContinuousAt (fun x => D x (tangentCoordChange (𝓡 1) x₀ x x v)) x₀ :=
    ((ContinuousLinearMap.apply ℝ _ v).continuous.continuousAt.comp
      (Manifold.continuousAt_mvfderiv_comp_tangentCoordChange
        ((hJ x₀).of_le (by simp))) : _)
  have h2 : ContinuousAt (fun x =>
      (⟨((pt x).1, D x (tangentCoordChange (𝓡 1) x₀ x x v)), (pt x).2, hDv x _⟩ :
        verticalBundle M)) x₀ :=
    Topology.IsInducing.subtypeVal.continuousAt_iff.2 (hpt.continuousAt.prodMk h1)
  have h3 : ∀ k, ContinuousAt
      (fun x => L (pt x) ⟨_, hDv x (tangentCoordChange (𝓡 1) x₀ x x v)⟩ k) x₀ := fun k =>
    ((continuous_apply k).continuousAt.comp (((TangentialFibre.continuous_vec complexTheta).comp
      hf.1).continuousAt.comp h2)).congr (Eventually.of_forall fun x =>
        congrArg (fun w : ℕ →₀ ℝ => w k) ((hL (pt x)).2.2 ⟨_, hDv x _⟩).2)
  have hsum : ContinuousAt (fun x => ∑ k ∈ Finset.range N,
      complexJ (Le x) k * L (pt x) ⟨_, hDv x (tangentCoordChange (𝓡 1) x₀ x x v)⟩ k) x₀ :=
    tendsto_finsetSum (Finset.range N) fun k _ =>
      (hfin.complexJ.continuous_apply k).continuousAt.mul (h3 k)
  refine hsum.congr ?_
  filter_upwards [hN] with x hx
  exact (coordDot_eq_sum (fun k hk => Finset.mem_range.2
    (not_le.1 fun hle => Finsupp.mem_support_iff.1 hk (hx k hle))) _).symm

/-- **The curves at the two levels, oriented by the structure.** -/
theorem exists_endCurves (hM : IsFamily 2 (offTime m) M) (hf : IsBundleMap ComplexModel M f)
    (hG : bundleGraph f = endGraph A B m) {a b : ℝ} (ham : a < m) (hmb : m < b) :
    ∃ (N : BordismB.ClosedOrientedManifold 1) (ι : N.carrier → (Fin r → ℝ) × (Fin 1 → ℝ)),
      ContMDiff (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ∞ ι ∧ Injective ι ∧
      (∀ x, Injective (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x)) ∧
      range ι = endLevels M a b ∧
      ∀ x (u : TangentSpace (𝓡 1) x), ∃ (hy : ((ι x).1, (ι x).2, ExtSimplex.vertex 0) ∈ M)
        (he : ((0, fun _ => 1) : (Fin r → ℝ) × (Fin 1 → ℝ)) ∈
          verticalSpace M ((ι x).1, (ι x).2, ExtSimplex.vertex 0))
        (hu : mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x u ∈
          verticalSpace M ((ι x).1, (ι x).2, ExtSimplex.vertex 0)),
        (id (α := (Fin r → ℝ) × (Fin 1 → ℝ))
          (mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) ι x u)).2 0 = 0 ∧
        ∀ bas : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x),
          bas.orientation = N.orientation.toFun x → ∀ i, bas i = u →
            (a + b - 2 * (ι x).2 0) * coordDot (complexJ (vec (f ⟨(_, _), hy, he⟩).snd))
              (vec (f ⟨(_, _), hy, hu⟩).snd) < 0 := by
  classical
  set K : Set ((Fin r → ℝ) × (Fin 1 → ℝ)) := endLevels M a b
  let hch := exists_domainChart_endLevels hM hG ham hmb (a := a) (b := b)
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 1)) K := DomainChart.chartedSpace hch
  have _ : IsManifold (𝓡 1) ∞ K := DomainChart.isManifold hch
  have _ : IsManifold (𝓡 1) 1 K := IsManifold.of_le (m := 1) (n := ∞) (by simp)
  have hKc : IsCompact K := isCompact_endLevels hM ham hmb
  have _ : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  have hval := DomainChart.contMDiff_val hch
  let D : ∀ x : K, TangentSpace (𝓡 1) x →L[ℝ] (Fin r → ℝ) × (Fin 1 → ℝ) := fun x =>
    mfderiv (𝓡 1) 𝓘(ℝ, (Fin r → ℝ) × (Fin 1 → ℝ)) (Subtype.val : K → _) x
  have hDinj : ∀ x, Injective (D x) := DomainChart.injective_mfderiv_val hch
  let pt : K → M := fun x => ⟨(x.1.1, x.1.2, ExtSimplex.vertex 0), x.2.1⟩
  have hym : ∀ x : K, x.1.2 0 ≠ m := fun x => by rcases x.2.2 with h | h <;> linarith
  let e : (Fin r → ℝ) × (Fin 1 → ℝ) := (0, fun _ => 1)
  have hev : ∀ x : K, e ∈ verticalSpace M (pt x).1 := fun x =>
    timeVector_mem_verticalSpace hG x.2.1 (hym x)
  have hDv : ∀ x u, D x u ∈ verticalSpace M (pt x).1 := fun x u =>
    mfderiv_mem_verticalSpace (J := (Subtype.val : K → _)) (fun w => w.2.1)
      ((hval x).mdifferentiableAt (by simp)) u
  have hDH : ∀ x u, (D x u).2 0 = 0 := fun x u =>
    mfderiv_time_eq_zero (ham.trans hmb) (fun x : K => x.2.2)
      ((hval x).mdifferentiableAt (by simp)) u
  obtain ⟨line, L, hL⟩ := exists_linear_of_bundleMap hf
  let Le : K → ℕ →₀ ℝ := fun x => L (pt x) ⟨e, hev x⟩
  let wf : ∀ x : K, TangentSpace (𝓡 1) x →ₗ[ℝ] ℝ := fun x =>
    (-(a + b - 2 * x.1.2 0)) • (coordDot (complexJ (Le x)) ∘ₗ L (pt x) ∘ₗ
      (D x).toLinearMap.codRestrict _ (hDv x))
  have hwfne : ∀ x u, u ≠ 0 → wf x u ≠ 0 := by
    intro x u hu h0
    have hc : -(a + b - 2 * x.1.2 0) ≠ 0 := by rcases x.2.2 with h | h <;> linarith
    exact coordDot_complexJ_timeVector_ne_zero hf hG hL x.2.1 (hym x) (hev x) (u := ⟨_, hDv x u⟩)
      (hDH x u) (fun h => hu (hDinj x ((congrArg Subtype.val h).trans (map_zero _).symm)))
      ((mul_eq_zero.1 h0).resolve_left hc)
  have hone : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have _ : Subsingleton (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) := by rw [hone]; infer_instance
  let i₀ : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) := ⟨0, by omega⟩
  let Ω : ∀ x : K, TangentSpace (𝓡 1) x [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))]→ₗ[ℝ] ℝ :=
    fun x => AlternatingMap.ofSubsingleton ℝ (TangentSpace (𝓡 1) x) ℝ i₀ (wf x)
  have hΩ : ∀ x, Ω x ≠ 0 := by
    intro x h
    let bas : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x) :=
      Module.finBasis ℝ (EuclideanSpace ℝ (Fin 1))
    exact hwfne x (bas i₀) (bas.ne_zero i₀) (DFunLike.congr_fun h ⇑bas)
  have hcont : ∀ (x₀ : K) (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1))) →
      EuclideanSpace ℝ (Fin 1)),
      ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 1) x₀ x x (v i)) x₀ := by
    intro x₀ v
    exact (((continuous_const.sub (continuous_const.mul ((continuous_apply 0).comp
      (continuous_snd.comp continuous_subtype_val)))).neg).continuousAt).mul
      (continuousAt_timePairing hf hL hval (fun x : K => x.2.1) hev hDv x₀ (v i₀))
  let o : Manifold.Orientation (𝓡 1) K :=
    ⟨fun x => rayOfNeZero ℝ (Ω x) (hΩ x),
      Manifold.eventually_map_tangentCoordChange_rayOfNeZero Ω hΩ hcont⟩
  refine ⟨{ carrier := K, orientation := o }, (Subtype.val : K → _), hval, Subtype.val_injective,
    hDinj, Subtype.range_val, fun x u => ⟨x.2.1, hev x, hDv x u, hDH x u, ?_⟩⟩
  intro bas hbas i hi
  have h : 0 < Ω x bas := (bas.orientation_eq_rayOfNeZero_iff _ (hΩ x)).1 hbas
  have hval' : Ω x bas = wf x (bas i₀) := rfl
  rw [hval', Subsingleton.elim i₀ i, hi] at h
  have e1 := ((hL (pt x)).2.2 ⟨e, hev x⟩).2
  have e2 := ((hL (pt x)).2.2 ⟨_, hDv x u⟩).2
  have h' : 0 < -(a + b - 2 * x.1.2 0) * coordDot (complexJ (Le x))
      (L (pt x) ⟨_, hDv x u⟩) := h
  simp only [Le, ← e1, ← e2, neg_mul, neg_pos] at h'
  exact h'

end StableMappingClass.HomSpaces
