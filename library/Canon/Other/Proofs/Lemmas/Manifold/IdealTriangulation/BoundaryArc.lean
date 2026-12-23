import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Side
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Arcs and circles inside an open edge

An arc between marked points whose interior lies in an open edge fills it, and no circle lies in
an open edge.

## Main results

* `Canon.IdealArc.image_Ioo_eq_inner`;
* `Canon.IdealArc.not_injective_of_circle`.
-/

noncomputable section

open Set Filter Topology

namespace Canon.IdealArc

variable {S : MarkedSurface} (e : IdealArc S)

/-- A continuous path in an open edge has a continuous parameter. -/
lemma exists_parameter {α : Type*} [TopologicalSpace α] {A : Set α} {γ : α → S.carrier}
    (hγ : ContinuousOn γ A) (hmaps : MapsTo γ A e.inner) :
    ∃ φ : α → ℝ, ContinuousOn φ A ∧ MapsTo φ A (Ioo 0 1) ∧ ∀ a ∈ A, e (φ a) = γ a := by
  classical
  refine ⟨fun a => Function.invFunOn e.toFun (Ioo 0 1) (γ a), fun a ha => ?_,
    fun a ha => Function.invFunOn_mem (hmaps ha), fun a ha => Function.invFunOn_eq (hmaps ha)⟩
  refine tendsto_nhds.2 fun V hV haV => ?_
  have hmem := Function.invFunOn_mem (f := e.toFun) (hmaps ha)
  have heq : e (Function.invFunOn e.toFun (Ioo 0 1) (γ a)) = γ a :=
    Function.invFunOn_eq (hmaps ha)
  have h := e.eventually_parameter_mem hmem hV haV
  rw [heq] at h
  filter_upwards [(hγ a ha).eventually h, eventually_mem_nhdsWithin] with b hb hbA
  exact hb _ (Ioo_subset_Icc_self (Function.invFunOn_mem (hmaps hbA)))
    (Function.invFunOn_eq (hmaps hbA))

/-- An arc with marked ends and interior in an open edge fills the edge. -/
theorem image_Ioo_eq_inner {γ : ℝ → S.carrier} (hγ : ContinuousOn γ (Icc 0 1))
    (hinj : InjOn γ (Ioo 0 1)) (h0 : γ 0 ∈ S.marked) (h1 : γ 1 ∈ S.marked)
    (hsub : γ '' Ioo 0 1 ⊆ e.inner) : γ '' Ioo 0 1 = e.inner := by
  obtain ⟨φ, hφ, hφm, hφe⟩ :=
    e.exists_parameter (hγ.mono Ioo_subset_Icc_self) (mapsTo_iff_image_subset.2 hsub)
  have hφi : InjOn φ (Ioo 0 1) := fun s hs t ht h =>
    hinj hs ht (by rw [← hφe s hs, h, hφe t ht])
  have hopen : IsOpen (φ '' Ioo 0 1) := isOpen_iff_mem_nhds.2 <| forall_mem_image.2 fun s hs => by
    obtain ⟨a, ha, b, hb, has, hsb⟩ :
        ∃ a ∈ Ioo (0 : ℝ) 1, ∃ b ∈ Ioo (0 : ℝ) 1, a < s ∧ s < b :=
      ⟨s / 2, ⟨by linarith [hs.1], by linarith [hs.1, hs.2]⟩, (s + 1) / 2,
        ⟨by linarith [hs.1], by linarith [hs.2]⟩, by linarith [hs.1], by linarith [hs.2]⟩
    have hab : Icc a b ⊆ Ioo (0 : ℝ) 1 := Icc_subset_Ioo ha.1 hb.2
    refine mem_of_superset ?_ (image_mono (Ioo_subset_Icc_self.trans hab))
    rcases ContinuousOn.strictMonoOn_of_injOn_Icc' (has.trans hsb).le (hφ.mono hab)
        (hφi.mono hab) with h | h
    · rw [(hφ.mono hab).image_Ioo_of_strictMonoOn (has.trans hsb).le h]
      exact Ioo_mem_nhds (h (left_mem_Icc.2 (has.trans hsb).le) ⟨has.le, hsb.le⟩ has)
        (h ⟨has.le, hsb.le⟩ (right_mem_Icc.2 (has.trans hsb).le) hsb)
    · rw [(hφ.mono hab).image_Ioo_of_strictAntiOn (has.trans hsb).le h]
      exact Ioo_mem_nhds (h ⟨has.le, hsb.le⟩ (right_mem_Icc.2 (has.trans hsb).le) hsb)
        (h (left_mem_Icc.2 (has.trans hsb).le) ⟨has.le, hsb.le⟩ has)
  refine hsub.antisymm ?_
  have hall : Ioo (0 : ℝ) 1 ⊆ φ '' Ioo 0 1 := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset hopen
      ⟨φ (1 / 2), hφm (by norm_num), mem_image_of_mem φ (by norm_num)⟩ ?_
    rintro u ⟨hu, hu'⟩
    have hcl : e u ∈ γ '' Icc 0 1 := by
      have hK : IsClosed (γ '' Icc 0 1) := (isCompact_Icc.image_of_continuousOn hγ).isClosed
      refine hK.closure_subset_iff.2 ?_ ((e.continuousOn.mono ?_).image_closure ⟨u, hu, rfl⟩)
      · rintro _ ⟨_, ⟨s, hs, rfl⟩, rfl⟩
        exact ⟨s, Ioo_subset_Icc_self hs, (hφe s hs).symm⟩
      · exact isClosed_Icc.closure_subset_iff.2
          (image_subset_iff.2 fun s hs => Ioo_subset_Icc_self (hφm hs))
    obtain ⟨s, hs, hse⟩ := hcl
    have hne := e.notMem_marked u hu'
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
    · exact absurd (hse ▸ h0) hne
    · exact absurd (hse ▸ h1) hne
    · exact ⟨s, hs', e.injOn (hφm hs') hu' ((hφe s hs').trans hse)⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨s, hs, rfl⟩ := hall hu
  exact ⟨s, hs, (hφe s hs).symm⟩

/-- No circle maps injectively and continuously into an open edge. -/
theorem not_injective_of_circle {f : Circle → S.carrier} (hf : Continuous f)
    (hsub : range f ⊆ e.inner) : ¬Function.Injective f := by
  intro hinj
  obtain ⟨φ, hφ, -, hφe⟩ := e.exists_parameter (A := univ) hf.continuousOn
    fun a _ => hsub (mem_range_self a)
  have hφi : Function.Injective φ := fun a b h =>
    hinj (by rw [← hφe a (mem_univ a), h, hφe b (mem_univ b)])
  let g : ℝ → ℝ := φ ∘ Circle.exp
  have hg : Continuous g := (continuousOn_univ.1 hφ).comp Circle.exp.continuous
  have key : ∀ s t : ℝ, g s = g t → ∃ m : ℤ, s = t + m * (2 * Real.pi) := fun s t h =>
    Circle.exp_eq_exp.1 (hφi h)
  have hπ := Real.pi_pos
  have h2 : g (2 * Real.pi) = g 0 := congrArg φ (by simp)
  obtain ⟨c, hc⟩ : ∃ c, c = (g 0 + g Real.pi) / 2 := ⟨_, rfl⟩
  obtain ⟨s, hs, hsc⟩ := intermediate_value_uIcc (a := 0) (b := Real.pi) hg.continuousOn
    (show c ∈ uIcc (g 0) (g Real.pi) by
      rw [mem_uIcc, hc]; rcases le_total (g 0) (g Real.pi) with h | h
      · exact .inl ⟨by linarith, by linarith⟩
      · exact .inr ⟨by linarith, by linarith⟩)
  obtain ⟨t, ht, htc⟩ := intermediate_value_uIcc (a := Real.pi) (b := 2 * Real.pi) hg.continuousOn
    (show c ∈ uIcc (g Real.pi) (g (2 * Real.pi)) by
      rw [mem_uIcc, h2, hc]; rcases le_total (g 0) (g Real.pi) with h | h
      · exact .inr ⟨by linarith, by linarith⟩
      · exact .inl ⟨by linarith, by linarith⟩)
  rw [uIcc_of_le hπ.le] at hs
  rw [uIcc_of_le (by linarith)] at ht
  obtain ⟨m, hm⟩ := key s t (hsc.trans htc.symm)
  have hne : g 0 ≠ g Real.pi := fun h => by
    obtain ⟨n, hn⟩ := key _ _ h
    have h' : (2 * n + 1 : ℝ) = 0 := by
      have : Real.pi * (2 * n + 1) = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hπ.ne'
    have h'' : (2 * n + 1 : ℤ) = 0 := by exact_mod_cast h'
    omega
  have hs' : s ≠ 0 ∧ s ≠ Real.pi := by
    constructor <;> rintro rfl <;> apply hne <;> linarith [hsc, hc]
  have ht' : t ≠ Real.pi ∧ t ≠ 2 * Real.pi := by
    constructor <;> rintro rfl <;> apply hne <;> linarith [htc, hc, h2]
  have hs1 : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs'.1)
  have hs2 : s < Real.pi := lt_of_le_of_ne hs.2 hs'.2
  have ht1 : Real.pi < t := lt_of_le_of_ne ht.1 (Ne.symm ht'.1)
  have ht2 : t < 2 * Real.pi := lt_of_le_of_ne ht.2 ht'.2
  have hm1 : (-1 : ℝ) < m := by nlinarith
  have hm2 : (m : ℝ) < 0 := by nlinarith
  have : (-1 : ℤ) < m := by exact_mod_cast hm1
  have : m < 0 := by exact_mod_cast hm2
  omega

end Canon.IdealArc
