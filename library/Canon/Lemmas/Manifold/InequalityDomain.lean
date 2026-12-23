import Canon.Lemmas.Bordism.Higher.TangentSpace
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Manifold.DomainChart
import Canon.Lemmas.Manifold.SubmersiveLevelSet

/-!
# Charts of the part of a submanifold in which linear inequalities hold

Let `N` be a submanifold of a vector space and `ℓ i`, `t i` finitely many linear forms and numbers,
such that at each point `y` of `N` with `t i ≤ ℓ i y` for all `i` the forms with `ℓ i y = t i` are
independent on the tangent space.  The set of these points is a manifold with corners.

## Main results

* `Manifold.exists_domainChart_of_mem_range`: ambient coordinates restrict to a chart.
* `Manifold.exists_domainChart_of_inequalities`: the charts.
* `Manifold.isInteriorPoint_iff_of_inequalities`: a point is interior if all inequalities are
  strict there.
-/

open Set Topology Module Function HigherBord
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Ambient coordinates whose second component is an equation, and in which `K` consists of the
zeros of the equation over the range of the model, restrict to a chart of `K`. -/
theorem exists_domainChart_of_mem_range [CompleteSpace V] {E F H : Type} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {K O : Set V} {x : V} {f : V → E × F} (hf : ContDiff ℝ ∞ f)
    {A : V ≃L[ℝ] E × F} (hA : HasFDerivAt f (A : V →L[ℝ] E × F) x) (hO : IsOpen O) (hxO : x ∈ O)
    (hK : ∀ y ∈ O, y ∈ K ↔ (f y).2 = 0 ∧ (f y).1 ∈ range I) :
    ∃ C : DomainChart I K, x ∈ C.source ∧ ∀ y, C.coord y = (f y).1 := by
  obtain ⟨Γ, hxΓ, hΓO, hΓf, hΓ, hΓs⟩ :=
    exists_openPartialHomeomorph_contDiffOn hO hxO hf.contDiffOn hA
  refine ⟨⟨Γ.source, {z | (z, (0 : F)) ∈ Γ.target}, fun y => (f y).1, fun z => Γ.symm (z, 0),
    Γ.open_source, Γ.open_target.preimage (continuous_id.prodMk continuous_const),
    (contDiff_fst.comp hf).contDiffOn,
    hΓs.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hz => hz, ?_, ?_, ?_, ?_⟩,
    hxΓ, fun _ => rfl⟩
  · rintro y ⟨hyK, hy⟩
    have h := (hK y (hΓO hy)).1 hyK
    refine ⟨?_, h.2⟩
    show ((f y).1, (0 : F)) ∈ Γ.target
    rw [← h.1, Prod.mk.eta, ← hΓf]
    exact Γ.map_source hy
  · rintro z ⟨hz, hzr⟩
    have h : f (Γ.symm (z, 0)) = (z, 0) := by rw [← hΓf, Γ.right_inv hz]
    exact ⟨(hK _ (hΓO (Γ.map_target hz))).2 (by rw [h]; exact ⟨rfl, hzr⟩), Γ.map_target hz⟩
  · rintro y ⟨hyK, hy⟩
    show Γ.symm ((f y).1, 0) = y
    rw [← ((hK y (hΓO hy)).1 hyK).1, Prod.mk.eta, ← hΓf, Γ.left_inv hy]
  · rintro z ⟨hz, -⟩
    show (f (Γ.symm (z, 0))).1 = z
    rw [← hΓf, Γ.right_inv hz]

/-- A finite set in `Fin n` and `m` further elements make up `Fin n` if the numbers are right. -/
theorem exists_equiv_sum_of_injective {ι : Type*} [Finite ι] {m n : ℕ} (h : m + Nat.card ι = n)
    {e : ι → Fin n} (he : Injective e) : ∃ σ : Fin m ⊕ ι ≃ Fin n, ∀ i, σ (.inr i) = e i := by
  classical
  have hc : Nat.card ((range e)ᶜ : Set (Fin n)) = m := by
    have h1 := Nat.card_congr (Equiv.Set.sumCompl (range e))
    rw [Nat.card_sum, Nat.card_range_of_injective he, Nat.card_fin] at h1
    omega
  exact ⟨((Equiv.sumComm _ _).trans (Equiv.sumCongr (Equiv.ofInjective e he)
    (Finite.equivFinOfCardEq hc).symm)).trans (Equiv.Set.sumCompl (range e)), fun i => by simp⟩

variable [FiniteDimensional ℝ V] {n : ℕ} {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {J : Set (Fin n)}
  {ι : Type} [Finite ι] {e : ι → Fin n} {N : Set V} {ℓ : ι → V →L[ℝ] ℝ} {t : ι → ℝ}

/-- Near a point with an equation for `N`, at which `K` is cut out of `N` by inequalities that are
equalities at the point and have independent differentials on the tangent space, the set `K` has a
chart in which these inequalities are those of the model. -/
theorem exists_domainChart_of_forall_eq (hI : range I = {z | ∀ j ∈ J, 0 ≤ z j}) (he : Injective e)
    (heJ : ∀ i, e i ∈ J) {K O : Set V} {x : V} {c : ℕ} {F : V → Fin c → ℝ}
    (hF : IsLocalEquation N x F) (hdim : c + n = finrank ℝ V) (hO : IsOpen O) (hxO : x ∈ O)
    (hv : ∀ u : ι → ℝ, ∃ v, fderiv ℝ F x v = 0 ∧ ∀ i, ℓ i v = u i)
    (hK : ∀ y ∈ O, y ∈ K ↔ y ∈ N ∧ ∀ i, t i ≤ ℓ i y) :
    ∃ C : DomainChart I K, x ∈ C.source ∧ (∀ i y, C.coord y (e i) = ℓ i y - t i) ∧
      ∀ j, (∀ i, e i ≠ j) → 0 < C.coord x j := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  have := Fintype.ofFinite ι
  obtain ⟨hFs, hsurj, U, hU, hxU, hNU⟩ := hF
  let L : V →L[ℝ] ι → ℝ := .pi ℓ
  have hs : Surjective ((fderiv ℝ F x).prod L) := fun ⟨y, h⟩ => by
    obtain ⟨w, hw⟩ := hsurj y
    obtain ⟨v, hv, hLv⟩ := hv (h - L w)
    exact ⟨w + v, Prod.ext (by simp [hv, hw]) (funext fun i => by simp [L, hLv])⟩
  obtain ⟨m, hm⟩ : ∃ m, m + Nat.card ι = n :=
    ⟨n - Nat.card ι, Nat.sub_add_cancel (by simpa using Nat.card_le_card_of_injective e he)⟩
  obtain ⟨σ, hσ⟩ := exists_equiv_sum_of_injective hm he
  obtain ⟨π, T, hT⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := m) (by
    rw [finrank_prod, finrank_fin_fun, finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card]
    omega) hs
  let R₀ : (EuclideanSpace ℝ (Fin m) × (ι → ℝ)) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    (((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).prodCongr (.refl ℝ (ι → ℝ))).trans
      ((LinearEquiv.sumArrowLequivProdArrow (Fin m) ι ℝ ℝ).symm.trans
        ((LinearEquiv.funCongrLeft ℝ ℝ σ.symm).trans
          (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm))).toContinuousLinearEquiv
  have hR₀ : ∀ p k, R₀ p (σ k) = Sum.elim (fun i => p.1 i) p.2 k := fun p k => by
    show Sum.elim (fun i => p.1 i) p.2 (σ.symm (σ k)) = _
    rw [σ.symm_apply_apply]
  let R : (EuclideanSpace ℝ (Fin m) × (Fin c → ℝ) × (ι → ℝ)) ≃L[ℝ]
      EuclideanSpace ℝ (Fin n) × (Fin c → ℝ) :=
    (((ContinuousLinearEquiv.refl ℝ _).prodCongr (.prodComm ℝ (Fin c → ℝ) (ι → ℝ))).trans
      (ContinuousLinearEquiv.prodAssoc ℝ _ _ _).symm).trans (R₀.prodCongr (.refl ℝ _))
  let b : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k => 1 - π x k
  have hb : ∀ k, (π x + b) k = 1 := fun k => by simp [b]
  let f : V → EuclideanSpace ℝ (Fin n) × (Fin c → ℝ) := fun y => R (π y + b, F y, L y - t)
  have hf₁ : ∀ y k, (f y).1 (σ (.inl k)) = (π y + b) k := fun y k => hR₀ _ _
  have hf₂ : ∀ y i, (f y).1 (e i) = ℓ i y - t i := fun y i => by
    rw [← hσ]
    exact hR₀ _ _
  have hA : HasFDerivAt f ((T.trans R : V ≃L[ℝ] _) : V →L[ℝ] _) x := by
    have h1 := R.hasFDerivAt.comp x ((π.hasFDerivAt.add_const b).prodMk
      (((hFs.differentiable (by simp)) x).hasFDerivAt.prodMk (L.hasFDerivAt.sub_const t)))
    rw [← hT] at h1
    exact h1
  have hf : ContDiff ℝ ∞ f := R.contDiff.comp ((π.contDiff.add contDiff_const).prodMk
    (hFs.prodMk (L.contDiff.sub contDiff_const)))
  have hO' : IsOpen {y | ∀ k, 0 < (π y + b) k} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun k => isOpen_lt continuous_const
      ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp (π.continuous.add continuous_const))
  obtain ⟨C, hC, hCf⟩ := exists_domainChart_of_mem_range (I := I) (K := K) hf hA
    ((hO.inter hU).inter hO') ⟨⟨hxO, hxU⟩, fun k => (hb k).symm ▸ one_pos⟩ fun y hy => by
      rw [hK y hy.1.1, hI]
      refine and_congr ⟨fun hN => ((Set.ext_iff.1 hNU y).1 ⟨hN, hy.1.2⟩).1,
        fun h => ((Set.ext_iff.1 hNU y).2 ⟨h, hy.1.2⟩).1⟩ ⟨fun h j hj => ?_, fun h i => ?_⟩
      · obtain ⟨k | i, rfl⟩ := σ.surjective j
        · exact (hf₁ y k).symm ▸ (hy.2 k).le
        · rw [hσ, hf₂]
          exact sub_nonneg.2 (h i)
      · exact sub_nonneg.1 ((h _ (heJ i)).trans_eq (hf₂ y i))
  refine ⟨C, hC, fun i y => (congrArg (· (e i)) (hCf y)).trans (hf₂ y i), fun j hj => ?_⟩
  obtain ⟨k | i, rfl⟩ := σ.surjective j
  · rw [hCf, hf₁, hb]
    exact one_pos
  · exact (hj i (hσ i).symm).elim

variable (hI : range I = {z | ∀ j ∈ J, 0 ≤ z j}) (heJ : ∀ i, e i ∈ J) (hN : IsSubmanifold n N)
  (hreg : ∀ y ∈ N, (∀ i, t i ≤ ℓ i y) → InjOn e {i | ℓ i y = t i} ∧
    ∀ u : ι → ℝ, ∃ v ∈ tangentSpace N y, ∀ i, ℓ i y = t i → ℓ i v = u i)

include hI heJ hN hreg

/-- **The part of a submanifold in which linear inequalities hold has charts with corners**, if at
every point the inequalities that are equalities there are independent.  They are coordinates of
the chart, and the other coordinates are positive at the point. -/
theorem exists_domainChart_of_inequalities (x : {y | y ∈ N ∧ ∀ i, t i ≤ ℓ i y}) :
    ∃ C : DomainChart I {y | y ∈ N ∧ ∀ i, t i ≤ ℓ i y}, (x : V) ∈ C.source ∧
      (∀ i, ℓ i x = t i → ∀ y, C.coord y (e i) = ℓ i y - t i) ∧
      ∀ j, (∀ i, ℓ i x = t i → e i ≠ j) → 0 < C.coord x j := by
  obtain ⟨c, F, hc, hF⟩ := hN x x.2.1
  obtain ⟨hinj, hv⟩ := hreg x x.2.1 x.2.2
  have hv' : ∀ u : {i // ℓ i x = t i} → ℝ, ∃ v, fderiv ℝ F x v = 0 ∧
      ∀ i : {i // ℓ i x = t i}, ℓ i v = u i := fun u => by
    classical
    obtain ⟨v, hv, hvu⟩ := hv fun i => if h : ℓ i x = t i then u ⟨i, h⟩ else 0
    refine ⟨v, by simpa using tangentSpace_le_ker hF hv, fun i => ?_⟩
    rw [hvu i i.2, dif_pos i.2]
  obtain ⟨C, hC, hCe, hCj⟩ := exists_domainChart_of_forall_eq (I := I) (ι := {i // ℓ i x = t i})
    (e := fun i => e i) (ℓ := fun i => ℓ i) (t := fun i => t i)
    (K := {y | y ∈ N ∧ ∀ i, t i ≤ ℓ i y}) hI (fun i k h => Subtype.ext (hinj i.2 k.2 h))
    (fun i => heJ i) hF hc (O := ⋂ i : {i // ℓ i x ≠ t i}, {y | t i < ℓ i y})
    (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (ℓ i).continuous)
    (mem_iInter.2 fun i => (x.2.2 i).lt_of_ne' i.2) hv' fun y hy =>
      and_congr_right fun _ => ⟨fun h i => h i, fun h i => by
        by_cases hi : ℓ i x = t i
        · exact h ⟨i, hi⟩
        · exact (mem_iInter.1 hy ⟨i, hi⟩).le⟩
  exact ⟨C, hC, fun i hi => hCe ⟨i, hi⟩, fun j hj => hCj j fun i => hj i i.2⟩

/-- A point is interior exactly if all inequalities are strict at it. -/
theorem isInteriorPoint_iff_of_inequalities (hI' : interior (range I) = {z | ∀ j ∈ J, 0 < z j})
    (x : {y | y ∈ N ∧ ∀ i, t i ≤ ℓ i y}) :
    letI := DomainChart.chartedSpace fun x =>
      (exists_domainChart_of_inequalities hI heJ hN hreg x).imp fun _ h => h.1
    I.IsInteriorPoint x ↔ ∀ i, t i < ℓ i x := by
  obtain ⟨C, hC, hCe, hCj⟩ := exists_domainChart_of_inequalities hI heJ hN hreg x
  rw [DomainChart.isInteriorPoint_iff (fun x =>
    (exists_domainChart_of_inequalities hI heJ hN hreg x).imp fun _ h => h.1) C x hC, hI']
  refine ⟨fun h i => (x.2.2 i).lt_of_ne' fun hi => (h _ (heJ i)).ne' ?_, fun h j _ =>
    hCj j fun i hi => ((h i).ne' hi).elim⟩
  rw [hCe i hi, hi, sub_self]

end Manifold
