import Canon.Other.Proofs.Lemmas.FiniteType.Resolution.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ChargeFrame
import Mathlib.Topology.UrysohnsLemma

/-!
# Changing continuous sections of the tangent bundle

Independence of two continuous vector fields is an open condition, any field has a second one
independent of it at a given point with support nearby, and a field is changed inside an embedded
open set of space by changing its coordinates there on a compact set.

## Main results

* `Canon.isOpen_setOf_linearIndependent_fields`
* `Canon.exists_field_linearIndependent_at`
* `Canon.exists_field_replace`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The points at which two continuous fields are independent form an open set. -/
theorem isOpen_setOf_linearIndependent_fields {v w : ∀ x : M, TangentSpace (𝓡 3) x}
    (hv : Continuous fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M))
    (hw : Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) :
    IsOpen {x | LinearIndependent ℝ ![(v x : E3), (w x : E3)]} := by
  refine isOpen_iff_mem_nhds.2 fun p hp => ?_
  set e := trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  have hcoord : ∀ {z : ∀ x : M, TangentSpace (𝓡 3) x},
      (Continuous fun x => (⟨x, z x⟩ : TangentBundle (𝓡 3) M)) →
        ContinuousAt (fun x => (e ⟨x, z x⟩).2) p := fun hz =>
    ((FiberBundle.continuousAt_totalSpace _ _).1 hz.continuousAt).2
  let c : M → Fin 2 → E3 := fun x => ![(e ⟨x, v x⟩).2, (e ⟨x, w x⟩).2]
  have hc : ContinuousAt c p := continuousAt_pi.2 fun i => by
    fin_cases i
    exacts [hcoord hv, hcoord hw]
  have hiff : ∀ x ∈ e.baseSet,
      (LinearIndependent ℝ (c x) ↔ LinearIndependent ℝ ![(v x : E3), (w x : E3)]) := fun x hx => by
    let L : E3 ≃ₗ[ℝ] E3 := (e.linearEquivAt ℝ x hx :)
    rw [show c x = L.toLinearMap ∘ ![(v x : E3), (w x : E3)] from funext fun i => by
      fin_cases i <;> rfl]
    exact L.toLinearMap.linearIndependent_iff_of_injOn L.injective.injOn
  filter_upwards [hc.preimage_mem_nhds (isOpen_setOfPred_linearIndependent.mem_nhds
    ((hiff p hpe).2 hp)), e.open_baseSet.mem_nhds hpe] with x hx hxe
  exact (hiff x hxe).1 hx

/-- A field without zeros has a continuous field independent of it at a given point that vanishes
off a given neighbourhood. -/
theorem exists_field_linearIndependent_at [T2Space M] [CompactSpace M]
    (v : NonsingularVectorField 3 M) {p : M} {N : Set M} (hN : N ∈ 𝓝 p) :
    ∃ w : ∀ x : M, TangentSpace (𝓡 3) x,
      (Continuous fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M)) ∧ (∀ x ∉ N, w x = 0) ∧
        LinearIndependent ℝ ![(v p : E3), (w p : E3)] := by
  obtain ⟨b, hb⟩ : ∃ b : E3, LinearIndependent ℝ ![(v p : E3), b] := by
    have key : ∀ z : E3, z ≠ 0 → ∃ b, LinearIndependent ℝ ![z, b] := fun z hz => by
      obtain ⟨a, b, hab⟩ := exists_tripleProduct_pos hz
      refine ⟨a, LinearIndependent.pair_iff.2 fun s t hst => ?_⟩
      have h := Fintype.linearIndependent_iff.1
        (linearIndependent_of_tripleProduct_ne_zero hab.ne') ![s, t, 0]
        (by simpa [Fin.sum_univ_three] using hst)
      exact ⟨h 0, h 1⟩
    exact key _ (v.ne_zero p)
  set e := trivializationAt E3 (TangentSpace (𝓡 3) : M → Type _) p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' _
  obtain ⟨O, hON, hO, hpO⟩ := mem_nhds_iff.1 (inter_mem hN (e.open_baseSet.mem_nhds hpe))
  obtain ⟨V, hV, hpV, hVc, hVO⟩ :
      ∃ V, IsOpen V ∧ p ∈ V ∧ IsCompact (closure V) ∧ closure V ⊆ O := by
    obtain ⟨V, hV, hpV, hVO⟩ := normal_exists_closure_subset isClosed_singleton hO
      (singleton_subset_iff.2 hpO)
    exact ⟨V, hV, singleton_subset_iff.1 hpV, isClosed_closure.isCompact, hVO⟩
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_continuous_zero_one_of_isClosed (hV.isClosed_compl)
    isClosed_singleton (by simpa using hpV)
  let b' : E3 := (e.linearEquivAt ℝ p hpe : E3 ≃ₗ[ℝ] E3) b
  let w : ∀ x : M, TangentSpace (𝓡 3) x := fun x => χ x • e.symm x b'
  refine ⟨w, ?_, fun x hx => ?_, ?_⟩
  · refine continuous_iff_continuousAt.2 fun x => ?_
    by_cases hx : x ∈ closure V
    · have hxe := (hON (hVO hx)).2
      have hs : ContinuousOn (fun y => (⟨y, e.symm y b'⟩ : TangentBundle (𝓡 3) M)) e.baseSet := by
        refine (e.continuousOn_symm.comp (Continuous.prodMk_left b').continuousOn
          fun y hy => ⟨hy, mem_univ _⟩).congr fun y hy => ?_
        rfl
      have := (NonsingularVectorField.continuous_smul_family hs.domRestrict
        (χ.continuous.comp continuous_subtype_val))
      exact (continuousOn_iff_continuous_domRestrict.2 this).continuousAt
        (e.open_baseSet.mem_nhds hxe)
    · refine (Bundle.Trivialization.continuous_zeroSection ℝ
        (E := (TangentSpace (𝓡 3) : M → Type _)) (F := E3)).continuousAt.congr ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      have : χ y = 0 := hχ0 fun h => hy (subset_closure h)
      simp [w, this, Bundle.zeroSection]
  · have : χ x = 0 := hχ0 fun h => hx (hON (hVO (subset_closure h))).1
    simp [w, this]
  · have h1 : χ p = 1 := hχ1 rfl
    have h2 : e.symm p b' = b := by
      show e.symm p ((e.linearEquivAt ℝ p hpe) b) = b
      exact (e.linearEquivAt ℝ p hpe).symm_apply_apply b
    have h3 : (w p : E3) = b := by
      show (χ p • e.symm p b' : TangentSpace (𝓡 3) p) = _
      rw [h1, one_smul, h2]
    rwa [h3]

/-- A field is changed inside an embedded open set of space by changing its coordinates there on a
compact set, continuously in a parameter. -/
theorem exists_field_replace [T2Space M] {X : Type*} [TopologicalSpace X]
    {f : E3 → M} {U : Set E3} (hU : IsOpen U)
    (hf : ∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ f x)
    (hemb : IsOpenEmbedding (U.domRestrict f)) {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : Continuous fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)) {K : Set E3} (hK : IsCompact K)
    (hKU : K ⊆ U) (A : X → E3 → E3) (hA : ContinuousOn (uncurry A) (univ ×ˢ U))
    (hAu : ∀ s, ∀ x ∈ U, x ∉ K → differential (𝓡 3) (𝓡 3) f x (A s x) = (u (f x) : E3)) :
    ∃ u' : X → M → E3, (Continuous fun q : X × M => (⟨q.2, u' q.1 q.2⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ s, ∀ x ∈ U, u' s (f x) = differential (𝓡 3) (𝓡 3) f x (A s x)) ∧
      ∀ s, ∀ q ∉ f '' K, u' s q = u q := by
  classical
  let uu : M → E3 := fun q => u q
  let u' : X → M → E3 := fun s q =>
    if hq : q ∈ f '' K then differential (𝓡 3) (𝓡 3) f hq.choose (A s hq.choose) else uu q
  have hinj : InjOn f U := injOn_iff_injective.2 hemb.injective
  have hin : ∀ s, ∀ x ∈ U, u' s (f x) = differential (𝓡 3) (𝓡 3) f x (A s x) := fun s x hx => by
    by_cases hq : f x ∈ f '' K
    · refine (dif_pos hq).trans ?_
      rw [hinj (hKU hq.choose_spec.1) hx hq.choose_spec.2]
    · exact (dif_neg hq).trans (hAu s x hx fun h => hq ⟨x, h, rfl⟩).symm
  refine ⟨u', ?_, hin, fun s q hq => dif_neg hq⟩
  have hfc : ContinuousOn f U := fun x hx => (hf x hx).contMDiffAt.continuousAt.continuousWithinAt
  have hKc : IsClosed (f '' K) := (hK.image_of_continuousOn (hfc.mono hKU)).isClosed
  refine continuous_iff_continuousAt.2 fun ⟨s₀, q₀⟩ => ?_
  by_cases hq : q₀ ∈ f '' K
  · obtain ⟨x₀, hx₀, rfl⟩ := hq
    have ho : IsOpenEmbedding fun p : X × U => (p.1, f p.2) := IsOpenEmbedding.id.prodMap hemb
    refine (ho.continuousAt_iff (g := fun q : X × M => (⟨q.2, u' q.1 q.2⟩ : TangentBundle (𝓡 3) M))
      (x := (s₀, ⟨x₀, hKU hx₀⟩))).1 ?_
    refine Continuous.continuousAt ?_
    have hT : ContinuousOn (tangentMapWithin (𝓡 3) (𝓡 3) f U)
        (Bundle.TotalSpace.proj ⁻¹' U) :=
      ContMDiffOn.continuousOn_tangentMapWithin
        (fun x hx => (hf x hx).contMDiffAt.contMDiffWithinAt) (by simp) hU.uniqueMDiffOn
    have h2 : Continuous fun p : X × U => (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm
        ((p.2 : E3), A p.1 p.2) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 3)).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (hA.comp_continuous (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
            fun p => ⟨mem_univ _, p.2.2⟩))
    refine (hT.comp_continuous h2 fun p => p.2.2).congr fun p => ?_
    simp only [comp_apply]
    rw [hin p.1 p.2 p.2.2]
    show (⟨f p.2, mfderivWithin (𝓡 3) (𝓡 3) f U p.2 (A p.1 p.2)⟩ : TangentBundle (𝓡 3) M) = _
    rw [mfderivWithin_of_isOpen hU p.2.2]
    rfl
  · refine (hu.comp continuous_snd).continuousAt.congr ?_
    filter_upwards [(hKc.isOpen_compl.preimage continuous_snd).mem_nhds hq] with q hq'
    simp only [comp_apply]
    rw [show u' q.1 q.2 = uu q.2 from dif_neg hq']

end Canon

end
