/-
Patches in which an elliptic operator is a nearly elliptic system.
-/
import Canon.Lemmas.Analysis.EllipticTorus.Freeze
import Canon.Lemmas.Manifold.DifferentialOperator.LocalForm
import Canon.Lemmas.Manifold.EllipticGlobal.Setup

/-!
# Freezing in patches

An operator given in a patch by smooth coefficients, with injective symbol at a point, is a nearly
elliptic system on the coefficients of sections supported in a smaller patch around the point; so
an elliptic operator has such patches around every point.

## Main results

* `EllipticPatch.Patch.exists_isFrozen_of_localForm`: freezing from a local form.
* `EllipticPatch.Patch.exists_isFrozen`: frozen parts of patches of an elliptic operator.
* `EllipticPatch.Patch.IsFrozen.restrImage`: smaller parts stay frozen.
-/

open Bundle Set Function EllipticTorus Manifold
open scoped Manifold ContDiff Topology

noncomputable section

namespace EllipticPatch

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The part of a patch over an open subset of its image. -/
def Patch.restrImage (P : Patch n M) {N : Set (Fin n → ℝ)} (hN : IsOpen N) : Patch n M where
  chart := P.chart.restrOpen (P.chart.source ∩ P.chart ⁻¹' N) (P.chart.isOpen_inter_preimage hN)
  contMDiffOn_chart := P.contMDiffOn_chart.mono fun _ hx => hx.1
  contMDiffOn_symm := P.contMDiffOn_symm.mono fun _ hy => hy.1
  target_subset _ hy := P.target_subset hy.1

/-- The part of a patch has the preimage as source. -/
theorem Patch.restrImage_source (P : Patch n M) {N : Set (Fin n → ℝ)} (hN : IsOpen N) :
    (P.restrImage hN).chart.source = P.chart.source ∩ P.chart ⁻¹' N := by
  show P.chart.source ∩ (P.chart.source ∩ P.chart ⁻¹' N) = _
  rw [← inter_assoc, inter_self]

variable {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, TopologicalSpace (V x)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module ℝ (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, TopologicalSpace (W x)]
  [∀ x, AddCommGroup (W x)] [∀ x, Module 𝕜 (W x)] [∀ x, Module ℝ (W x)]
  [FiberBundle F' W] [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W]
  [ContMDiffVectorBundle ∞ F' W (𝓡 n)]

omit [FiniteDimensional 𝕜 F] [IsScalarTower ℝ 𝕜 F] [NormedSpace 𝕜 F] [∀ x, Module 𝕜 (V x)]
  [VectorBundle 𝕜 F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)] in
/-- A section vanishing outside a set over an open subset of the image reads the same in the part
of the patch. -/
theorem Patch.read_restrImage {e : Trivialization F (π F V)} [MemTrivializationAtlas e]
    {P : Patch n M} (he : P.chart.source ⊆ e.baseSet) {N : Set (Fin n → ℝ)} (hN : IsOpen N)
    {K : Set M} (hK : K ⊆ (P.restrImage hN).chart.source) {s : ∀ x, V x}
    (hs : ∀ x, x ∉ K → s x = 0) :
    (P.restrImage hN).read e s = P.read e s := by
  funext y
  by_cases hy : y ∈ (P.restrImage hN).chart.target
  · rw [Patch.read_of_mem s hy, Patch.read_of_mem s (show y ∈ P.chart.target from hy.1)]
    rfl
  · rw [Patch.read, indicator_of_notMem hy]
    by_cases hyP : y ∈ P.chart.target
    · rw [Patch.read_of_mem s hyP, hs _ fun hx => hy ?_]
      · exact ((e.linear ℝ (he (P.chart.map_target hyP))).map_zero).symm
      · have := (P.restrImage hN).chart.map_source (hK hx)
        rwa [show (P.restrImage hN).chart (P.chart.symm y) = y from P.chart.right_inv hyP] at this
    · rw [Patch.read, indicator_of_notMem hyP]

variable [T2Space M] [IsManifold (𝓡 n) ∞ M]
  {m : ℕ} {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {P : Patch n M} {eV : Trivialization F (π F V)} [MemTrivializationAtlas eV]
  {eW : Trivialization F' (π F' W)} [MemTrivializationAtlas eW]
  {a : (Fin n → ℕ) → (Fin n → ℝ) → (F →L[𝕜] F')}

omit [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- An operator given in a patch by smooth coefficients with injective symbol at a point is a
nearly elliptic system in a smaller patch around the point. -/
theorem Patch.exists_isFrozen_of_localForm (hm : 1 ≤ m) (hD : IsDifferentialOperator m D)
    (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet)
    (ha : ∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
      ContDiffOn ℝ ∞ (a α) P.chart.target)
    (hform : ∀ (s : contMDiffSections (𝓡 n) 𝕜 F V), ∀ y ∈ P.chart.target,
      P.read eW (D s).1 y = ∑ α ∈ DifferentialOperator.multiIndices (Fin n) m,
        a α y (multiPartial α (P.read eV s.1) y))
    {p : M} (hp : p ∈ P.chart.source)
    (hinj : ∀ ξ : Fin n → ℝ, ξ ≠ 0 → ∀ v : F,
      ∑ α ∈ (DifferentialOperator.multiIndices (Fin n) m).filter (fun α => degree α = m),
        (realMonomial α ξ : 𝕜) • a α (P.chart p) v = 0 → v = 0) :
    ∃ (N : Set (Fin n → ℝ)) (hN : IsOpen N), P.chart p ∈ N ∧
      ∃ Q : NearlyElliptic (Fin n) (CoordSpace 𝕜 F) (CoordSpace 𝕜 F'),
        Q.order = m ∧ (P.restrImage hN).IsFrozen eV eW D Q := by
  set a' : (Fin n → ℕ) → (Fin n → ℝ) → CoordSpace 𝕜 F →L[ℂ] CoordSpace 𝕜 F' :=
    fun α y => cplxMap 𝕜 (a α y) with ha'
  have ha'd : ∀ α ∈ DifferentialOperator.multiIndices (Fin n) m,
      ContDiffOn ℝ ∞ (a' α) P.chart.target :=
    fun α hα => (cplxMap 𝕜 : (F →L[𝕜] F') →L[ℝ] _).contDiff.comp_contDiffOn (ha α hα)
  have hell : EllipticTorus.IsEllipticSymbol
      ((DifferentialOperator.multiIndices (Fin n) m).filter fun α => degree α = m)
      fun α => a' α (P.chart p) := by
    intro ξ hξ z hz
    set T : F →L[𝕜] F' :=
      ∑ α ∈ (DifferentialOperator.multiIndices (Fin n) m).filter (fun α => degree α = m),
        (realMonomial α ξ : 𝕜) • a α (P.chart p) with hT
    have hTinj : Function.Injective T :=
      (injective_iff_map_eq_zero T).2 fun v hv => hinj ξ hξ v (by simpa [hT] using hv)
    have hTz : cplxMap 𝕜 T z = 0 := by
      rw [hT, map_sum, FunLike.coe_sum, Finset.sum_apply, ← hz]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← RCLike.real_smul_eq_coe_smul, map_smul, smul_apply]
      exact (Complex.coe_smul _ _).symm
    exact (injective_iff_map_eq_zero (cplxMap 𝕜 T)).1 (cplxMap_injective hTinj) z hTz
  obtain ⟨N, hN, hpN, -, hNsub, Q, hQ, hfreeze⟩ :=
    exists_nearlyElliptic_freeze (S := DifferentialOperator.multiIndices (Fin n) m)
      P.chart.open_target hm (fun α hα => DifferentialOperator.mem_multiIndices.1 hα) ha'd
      ⟨P.chart.map_source hp, P.target_subset (P.chart.map_source hp)⟩ hell
  refine ⟨N, hN, hpN, Q, hQ, fun s hs => ?_⟩
  obtain ⟨K, hK, hKP, hs0⟩ := hs
  have hDs0 : ∀ x, x ∉ K → (D s).1 x = 0 := fun x hx =>
    hD.apply_eq_zero_of_eventuallyEq (Filter.mem_of_superset
      (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hs0 y hy)
  have hKP' : K ⊆ P.chart.source ∩ P.chart ⁻¹' N := P.restrImage_source hN ▸ hKP
  show Q.apply (coeff fun y => cplx 𝕜 F ((P.restrImage hN).read eV s.1 y)) =
    coeff fun y => cplx 𝕜 F' ((P.restrImage hN).read eW (D s).1 y)
  rw [Patch.read_restrImage heV hN hKP hs0, Patch.read_restrImage heW hN hKP hDs0]
  obtain ⟨hsd, -, hst⟩ := P.contDiff_read heV s.2 hK (hKP'.trans inter_subset_left) hs0
  have hsupp : tsupport (fun y => cplx 𝕜 F (P.read eV s.1 y)) ⊆ N :=
    ((tsupport_comp_subset (cplx 𝕜 F).map_zero _).trans hst).trans fun y hy => by
      obtain ⟨x, hx, rfl⟩ := hy
      exact (hKP' hx).2
  rw [hfreeze (fun y => cplx 𝕜 F (P.read eV s.1 y)) ((cplx 𝕜 F).contDiff.comp hsd) hsupp]
  refine congrArg coeff (funext fun y => ?_)
  have hcomm : ∀ α, multiPartial α (fun y => cplx 𝕜 F (P.read eV s.1 y)) y =
      cplx 𝕜 F (multiPartial α (P.read eV s.1) y) := fun α =>
    DifferentialOperator.multiPartial_clm_comp isOpen_univ α (cplx 𝕜 F) hsd.contDiffOn
      (mem_univ y)
  simp only [hcomm, ha', cplxMap_cplx, ← map_sum]
  refine congrArg _ ?_
  by_cases hy : y ∈ P.chart.target
  · rw [hform s y hy]
  · rw [show P.read eW (D s).1 y = 0 from indicator_of_notMem hy _]
    refine Finset.sum_eq_zero fun α _ => ?_
    have hyt : y ∉ tsupport (P.read eV s.1) := fun h => by
      obtain ⟨x, hx, rfl⟩ := hst h
      exact hy (P.chart.map_source (hKP' hx).1)
    rw [show multiPartial α (P.read eV s.1) y = 0 from
      partialList_eq_zero_of_notMem_tsupport hyt _, map_zero]

omit [ContMDiffVectorBundle ∞ F V (𝓡 n)] [ContMDiffVectorBundle ∞ F' W (𝓡 n)] in
/-- A frozen part of a patch stays frozen in smaller parts. -/
theorem Patch.IsFrozen.restrImage {N N' : Set (Fin n → ℝ)} {hN : IsOpen N} (hN' : IsOpen N')
    (h : N' ⊆ N) (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet)
    (hD : IsDifferentialOperator m D)
    {Q : NearlyElliptic (Fin n) (CoordSpace 𝕜 F) (CoordSpace 𝕜 F')}
    (hQ : (P.restrImage hN).IsFrozen eV eW D Q) : (P.restrImage hN').IsFrozen eV eW D Q := by
  rintro s ⟨K, hK, hKP, hs0⟩
  have hKN : K ⊆ (P.restrImage hN).chart.source := hKP.trans (by
    rw [P.restrImage_source, P.restrImage_source]
    exact inter_subset_inter_right _ (preimage_mono h))
  have hDs0 : ∀ x, x ∉ K → (D s).1 x = 0 := fun x hx =>
    hD.apply_eq_zero_of_eventuallyEq (Filter.mem_of_superset
      (hK.isClosed.isOpen_compl.mem_nhds hx) fun y hy => hs0 y hy)
  have e := hQ s ⟨K, hK, hKN, hs0⟩
  unfold Patch.coeffs Patch.cread at e ⊢
  rwa [Patch.read_restrImage heV hN' hKP hs0, Patch.read_restrImage heW hN' hKP hDs0,
    ← Patch.read_restrImage heV hN hKN hs0, ← Patch.read_restrImage heW hN hKN hDs0]

omit [T2Space M] [IsManifold (𝓡 n) ∞ M] in
/-- The differential of the chart of a patch is onto. -/
theorem Patch.mfderiv_chart_surjective {x : M} (hx : x ∈ P.chart.source) :
    Function.Surjective (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x) := by
  have hy := P.chart.map_source hx
  have hx' : P.chart.symm (P.chart x) = x := P.chart.left_inv hx
  have h1 : MDifferentiableAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart x :=
    (P.contMDiffOn_chart.contMDiffAt (P.chart.open_source.mem_nhds hx)).mdifferentiableAt
      (by simp)
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x) :=
    (P.contMDiffOn_symm.contMDiffAt (P.chart.open_target.mem_nhds hy)).mdifferentiableAt
      (by simp)
  intro w
  refine ⟨mfderiv 𝓘(ℝ, Fin n → ℝ) (𝓡 n) P.chart.symm (P.chart x) w, ?_⟩
  have hcomp := mfderiv_comp_apply (P.chart x) (hx'.symm ▸ h1) h2 w
  have hid : mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (P.chart ∘ P.chart.symm) (P.chart x) w =
      w := by
    have he : (P.chart ∘ P.chart.symm) =ᶠ[𝓝 (P.chart x)] id :=
      Filter.eventuallyEq_of_mem (P.chart.open_target.mem_nhds hy) fun y hy' =>
        P.chart.right_inv hy'
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  rw [hid, hx'] at hcomp
  exact hcomp.symm

/-- An elliptic operator of positive order is a nearly elliptic system in the part of a patch
near any of its points. -/
theorem Patch.exists_isFrozen (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (heV : P.chart.source ⊆ eV.baseSet) (heW : P.chart.source ⊆ eW.baseSet) {p : M}
    (hp : p ∈ P.chart.source) :
    ∃ (N : Set (Fin n → ℝ)) (hN : IsOpen N), P.chart p ∈ N ∧
      ∃ Q : NearlyElliptic (Fin n) (CoordSpace 𝕜 F) (CoordSpace 𝕜 F'),
        Q.order = m ∧ (P.restrImage hN).IsFrozen eV eW D Q := by
  obtain ⟨hD, σ, hσ, hell⟩ := hD
  obtain ⟨a, ha, hform, hsymb⟩ := hD.exists_localForm P eV eW heV heW
  refine P.exists_isFrozen_of_localForm hm hD heV heW ha hform hp ?_
  intro ξ hξ v hv
  set ℓ : (Fin n → ℝ) →L[ℝ] ℝ :=
    ∑ i, ξ i • (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ) with hℓ
  have hℓξ : (fun i => ℓ (Pi.single i 1)) = ξ := funext fun i => by
    simp [hℓ, Pi.single_apply]
  have h := hsymb σ hσ (P.chart p) (P.chart.map_source hp) ℓ v
  rw [P.chart.left_inv hp, hℓξ, hv] at h
  have hpV : p ∈ eV.baseSet := heV hp
  have hpW : p ∈ eW.baseSet := heW hp
  set μ := ℓ.comp (mfderiv (𝓡 n) 𝓘(ℝ, Fin n → ℝ) P.chart p)
  have hμ : μ ≠ 0 := fun h0 => hξ <| hℓξ ▸ funext fun i => by
    obtain ⟨u, hu⟩ := P.mfderiv_chart_surjective hp (Pi.single i 1)
    exact (congrArg ℓ hu.symm).trans (DFunLike.congr_fun h0 u)
  have h1 : σ p μ (eV.symm p v) = 0 := by
    have := congrArg (eW.symm p) h
    rwa [eW.symm_apply_apply_mk hpW, ← eW.symmL_apply (R := 𝕜) hpW 0, map_zero] at this
  have h2 : eV.symm p v = 0 := (hell p μ hμ).1 (h1.trans (map_zero _).symm)
  have h3 := eV.apply_mk_symm hpV v
  rw [h2] at h3
  rw [← show (eV (TotalSpace.mk' F p (0 : V p))).2 = v from congrArg Prod.snd h3]
  exact (eV.linear 𝕜 hpV).map_zero

end EllipticPatch
