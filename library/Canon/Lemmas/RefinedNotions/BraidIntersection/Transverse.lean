/-
Two surfaces in a symplectisation become transverse by a homotopy with compact support.
-/
import Canon.Lemmas.EmbeddedContact.Index.SameClass
import Canon.Lemmas.EmbeddedContact.WeightedCurve.DiscFamily
import Canon.Lemmas.RefinedNotions.BraidIntersection.Basic

/-!
# Transverse surfaces with the same ends

Two surfaces with compactly many common points become transverse after a homotopy of one of them
that does not move it near the punctures.

## Main results

* `RefinedNotions.exists_isPushed_id`: the transverse copy.
* `RefinedNotions.haveSameClass_of_isPushed`, `RefinedNotions.HasTotalLinking.of_isPushed`: it has the
  same class and the same linking numbers at the ends.
-/

open EmbeddedContact Filter Function Manifold3 Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {o : Manifold.Orientation (𝓡 3) M} {u v : Parametrisation M}

/-- **Transverse surfaces with the same ends**: if the common points of two surfaces form a compact
set, one of them has a copy, equal to it near the punctures, that meets the other one transversally
in finitely many points. -/
theorem exists_isPushed_id [T2Space M] (hα : IsContactForm o α) [IsManifold 𝓘(ℂ) ω u.Domain]
    [CompactSpace u.Domain] [T2Space u.Domain] [IsManifold 𝓘(ℂ) ω v.Domain] [CompactSpace v.Domain]
    [T2Space v.Domain] (hu : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ u.map u.interior)
    (hv : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ v.map v.interior) {σ : u.Domain → ℤˣ}
    {C : u.Domain → Set M} (hC : ∀ p ∈ u.punctures, TendsToEnd (fun _ => u.map) p (σ p) (C p))
    (hc : IsCompact {r ∈ u.interior ×ˢ v.interior | u.map r.1 = v.map r.2}) :
    ∃ (g : v.Domain → ℝ × M) (S : Finset (u.Domain × v.Domain)), IsPushed v id g ∧
      (S : Set (u.Domain × v.Domain)) = {r ∈ u.interior ×ˢ v.interior | u.map r.1 = g r.2} ∧
      ∀ r ∈ S, intersectionSign α u.map g r.1 r.2 ≠ 0 := by
  have hU := u.isOpen_interior
  have hV := v.isOpen_interior
  obtain ⟨C₀, hC₀, hZC₀, hC₀U⟩ := exists_compact_between hc (hU.prod hV) fun r hr => hr.1
  obtain ⟨K, hK, hC₀K, hKV⟩ := exists_compact_between (hC₀.image continuous_snd) hV
    (image_subset_iff.2 fun r hr => (hC₀U hr).2)
  obtain ⟨R, hR⟩ :=
    (hK.image_of_continuousOn (hv.continuousOn.fst.mono hKV)).isBounded.exists_norm_le
  have hL := isCompact_setOf_abs_height_le hu.continuousOn hC (R + 1)
  let f (r : u.Domain × v.Domain) : (ℝ × M) × ℝ × M := (v.map r.2, u.map r.1)
  have hf : ContinuousOn f (u.interior ×ˢ v.interior) :=
    (hv.continuousOn.comp continuousOn_snd fun r hr => hr.2).prodMk
      (hu.continuousOn.comp continuousOn_fst fun r hr => hr.1)
  -- away from `C₀` the points of the surfaces are not close
  have hB := (((hL.prod hK).diff (isOpen_interior (s := C₀))).image_of_continuousOn
    (hf.mono fun r hr => ⟨hr.1.1.1, hKV hr.1.2⟩)).isClosed
  obtain ⟨H, hHs, hH0, hHK, hHW, hHt⟩ := exists_transverseOn hα hU hV hu hv hC₀ hC₀U
    (fun r hr => hC₀K ⟨r, hr, rfl⟩) (((isOpen_lt (f := fun q : (ℝ × M) × ℝ × M =>
      |q.1.1 - q.2.1|) (g := fun _ => 1) (by fun_prop) continuous_const).inter
        hB.isOpen_compl).mem_nhdsSet.2 <| by
        rintro ⟨a, b⟩ (rfl : a = b)
        refine ⟨by simp, ?_⟩
        rintro ⟨r, hr, he⟩
        exact hr.2 (hZC₀ ⟨⟨hr.1.1.1, hKV hr.1.2⟩,
          (congrArg Prod.snd he).trans (congrArg Prod.fst he).symm⟩))
  have hmem (r) (hr : r ∈ u.interior ×ˢ v.interior) (he : u.map r.1 = H 1 r.2) : r ∈ C₀ := by
    by_cases hrK : r.2 ∈ K
    · have h1 := hHW 1 (right_mem_Icc.2 zero_le_one) r.2 hr.2
      rw [← he] at h1
      by_contra hrC
      refine h1.2 ⟨r, ⟨⟨⟨hr.1, ?_⟩, hrK⟩, fun h => hrC (interior_subset h)⟩, rfl⟩
      have h2 : |(v.map r.2).1| ≤ R := hR _ ⟨r.2, hrK, rfl⟩
      have h3 : |(v.map r.2).1 - (u.map r.1).1| < 1 := h1.1
      have h4 := abs_sub_abs_le_abs_sub (u.map r.1).1 (v.map r.2).1
      rw [abs_sub_comm] at h4
      linarith
    · exact interior_subset (hZC₀ ⟨hr, he.trans (hHK 1 r.2 hrK)⟩)
  have h1 : ContMDiffOn 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ (H 1) v.interior :=
    hHs.comp (contMDiffOn_const.prodMk contMDiffOn_id) fun w hw => ⟨mem_univ _, hw⟩
  have hfin := TransverseOn.finite hα hU hV (hu.of_le (by simp)) (h1.of_le (by simp)) hC₀ hC₀U hHt
  refine ⟨H 1, hfin.toFinset, ⟨h1, K, H, hK, hKV, hHs.continuousOn.mono
    (prod_mono (subset_univ _) subset_rfl), fun w _ => ⟨hH0 w, rfl⟩, fun t _ w hw => hHK t w hw.2⟩,
    ?_, fun r hr => ?_⟩
  · rw [Finite.coe_toFinset]
    exact Subset.antisymm (fun r hr => ⟨hC₀U hr.1, hr.2⟩) fun r hr => ⟨hmem r hr.1 hr.2, hr.2⟩
  · exact hHt r (hfin.mem_toFinset.1 hr).1 (hfin.mem_toFinset.1 hr).2

variable {ψ : (x : M) → TangentSpace (𝓡 3) x} {g : v.Domain → ℝ × M} {l : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Near the punctures a copy of a surface equals it. -/
theorem eventually_eq_of_isPushed [T2Space v.Domain] (hg : IsPushed v id g) {p : v.Domain}
    (hp : p ∈ v.punctures) : ∀ᶠ z in 𝓝[≠] p, v.map z = g z := by
  obtain ⟨-, K, H, hK, hKv, -, hH01, hHK⟩ := hg
  filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKv h hp),
    nhdsNE_le_cofinite p v.punctures.finite_toSet.compl_mem_cofinite] with z hz hz'
  exact (hHK 1 (right_mem_Icc.2 zero_le_one) z ⟨hz', hz⟩).symm.trans (hH01 z hz').2

/-- A copy of a surface has the same ends. -/
theorem isEnd_of_isPushed [T2Space v.Domain] (hg : IsPushed v id g) {p : v.Domain}
    (hp : p ∈ v.punctures) {σ : ℤˣ} {C : Set M} {m : ℕ} :
    (v.withMap g).IsEnd α p σ C m ↔ v.IsEnd α p σ C m := by
  have h := eventually_eq_of_isPushed hg hp
  exact ⟨fun h1 => h1.congr (v := v) (p' := p)
    (Parametrisation.eventually_endPoint (u := v) σ (h.mono fun _ => Eq.symm)),
    fun h1 => h1.congr (v := v.withMap g) (p' := p)
      (Parametrisation.eventually_endPoint (u := v) σ h)⟩

/-- A copy of a framed surface is framed and has the same class. -/
theorem haveSameClass_of_isPushed [T2Space M] (hα : IsContactForm o α)
    (hv : IsFramedSurface α ψ v) (hg : IsPushed v id g) :
    IsFramedSurface α ψ (v.withMap g) ∧ HaveSameClass α v (v.withMap g) := by
  obtain ⟨hv1, hv2, hv3, -, hve⟩ := id hv
  refine ⟨⟨hv1, hv2, hv3, hg.1, fun p hp => ?_⟩, ?_⟩
  · obtain ⟨σ, C, m, h1, h2⟩ := hve p hp
    exact ⟨σ, C, m, (isEnd_of_isPushed hg hp).2 h1, h2⟩
  · obtain ⟨-, K, H, hK, hKv, hH, hH01, hHK⟩ := id hg
    refine .of_homotopy hα hv hH hH01 fun p hp σ C m h => ⟨(h.tendsToEnd hα).congr ?_,
      (isEnd_of_isPushed hg hp).2 h⟩
    filter_upwards [nhdsWithin_le_nhds (hK.isClosed.isOpen_compl.mem_nhds fun h => hKv h hp),
      nhdsNE_le_cofinite p v.punctures.finite_toSet.compl_mem_cofinite] with z hz hz' t ht
    exact hHK t ht z ⟨hz', hz⟩

/-- A copy of a surface has the same linking number with another one. -/
theorem HasTotalLinking.of_isPushed [T2Space v.Domain] (h : HasTotalLinking α ψ u v l)
    (hg : IsPushed v id g) : HasTotalLinking α ψ u (v.withMap g) l := by
  obtain ⟨k, hk, rfl⟩ := h
  refine ⟨k, fun p hp p' hp' σ C a σ' C' b h1 h2 => ?_, rfl⟩
  refine (hk p hp p' hp' σ C a σ' C' b h1 ((isEnd_of_isPushed hg hp').1 h2)).imp_left fun h h3 => ?_
  obtain ⟨γ, T, Ψ, x₀, R, R', f, f', h4, h5, h6, h7, h8⟩ := h h3
  obtain ⟨x₁, h9⟩ := exists_isBraidEnd_of_eventually_eq (G' := g) h7
    ((eventually_eq_of_isPushed hg hp').mono fun _ => Eq.symm)
  exact ⟨γ, T, Ψ, max x₀ x₁, R, R', f, f', h4, h5, h6.mono (le_max_left _ _),
    h9.mono (le_max_right _ _), h8⟩

end RefinedNotions
