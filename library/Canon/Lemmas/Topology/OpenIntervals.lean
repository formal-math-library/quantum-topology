/-
Subsets of a space that are copies of intervals, and their intersections.
-/
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Order.Interval.Set.OrdConnectedComponent
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.IntermediateValue

/-!
# Intervals in a Hausdorff space

A subset is interval-like when it is the copy of a nonempty interval of the real line.  In a
Hausdorff space the intersection of two open interval-like subsets is the disjoint union of
finitely many: a component of the intersection that is not the whole of the first interval
runs to an end of the second one, and only one component runs to each end.

## Main definition and result

* `Topology.IsIntervalLike`
* `Topology.IsIntervalLike.exists_eq_iUnion_inter`
-/

open Set Topology

namespace Topology

variable {Y : Type*} [TopologicalSpace Y] {a b : Set Y}

/-- The set is homeomorphic to a nonempty interval of the line by the restriction of a real
function. -/
def IsIntervalLike (a : Set Y) : Prop :=
  a.Nonempty ∧ ∃ f : Y → ℝ, IsEmbedding (a.domRestrict f) ∧ (f '' a).OrdConnected

/-- An interval-like subset is contractible. -/
theorem IsIntervalLike.contractibleSpace (ha : IsIntervalLike a) : ContractibleSpace a := by
  obtain ⟨hne, f, hf, hI⟩ := ha
  have := (hI.convex (𝕜 := ℝ)).contractibleSpace (hne.image f)
  exact (hf.toHomeomorph.trans (Homeomorph.setCongr (range_domRestrict f a))).contractibleSpace

/-- A component of the intersection of two open interval-like subsets that is not the whole of
the first runs to an end of the second. -/
private theorem forall_exists_le_or_forall_exists_ge [T2Space Y] {f g : Y → ℝ}
    (hf : IsEmbedding (a.domRestrict f)) (hfJ : (f '' a).OrdConnected)
    (hg : IsEmbedding (b.domRestrict g)) (hgJ : (g '' b).OrdConnected) {C : Set ℝ}
    (hC : C ⊆ f '' (a ∩ b)) (hconv : C.OrdConnected) (hne : C.Nonempty)
    (hopen : ∀ y ∈ C, ∃ O : Set ℝ, IsOpen O ∧ y ∈ O ∧ O ∩ f '' a ⊆ C)
    (hmax : ∀ y, y ∈ f '' (a ∩ b) → (insert y C).OrdConnected → insert y C ⊆ f '' (a ∩ b) → y ∈ C)
    (hproper : C ≠ f '' a) :
    (∀ z ∈ b, ∃ z' ∈ a ∩ f ⁻¹' C, g z ≤ g z') ∨ ∀ z ∈ b, ∃ z' ∈ a ∩ f ⁻¹' C, g z' ≤ g z := by
  have hcb : a ∩ f ⁻¹' C ⊆ b := fun z hz => by
    obtain ⟨w, hw, hwz⟩ := hC hz.2
    have : (⟨w, hw.1⟩ : a) = ⟨z, hz.1⟩ := hf.injective hwz
    obtain rfl : w = z := congrArg Subtype.val this
    exact hw.2
  by_contra! h
  obtain ⟨⟨z₁, hz₁, h₁⟩, z₂, hz₂, h₂⟩ := h
  let H : Set b := b.domRestrict g ⁻¹' Icc (g z₂) (g z₁)
  have hH : IsCompact (Subtype.val '' H) := by
    refine IsCompact.image (hg.isCompact_iff.2 ?_) continuous_subtype_val
    rw [image_preimage_eq_inter_range, range_domRestrict, inter_eq_left.2
      (hgJ.out (mem_image_of_mem g hz₂) (mem_image_of_mem g hz₁))]
    exact isCompact_Icc
  have hcH : a ∩ f ⁻¹' C ⊆ Subtype.val '' H := fun z hz =>
    ⟨⟨z, hcb hz⟩, ⟨(h₂ z hz).le, (h₁ z hz).le⟩, rfl⟩
  obtain ⟨y, ⟨hyJ, hyC⟩, hy⟩ : ∃ y ∈ f '' a ∩ closure C, y ∉ C := by
    by_contra! hcl
    have : PreconnectedSpace ↥(f '' a) := Subtype.preconnectedSpace hfJ.isPreconnected
    have hCa : C ⊆ f '' a := hC.trans (image_mono inter_subset_left)
    have hcomp : IsClopen (Subtype.val ⁻¹' C : Set (f '' a)) := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 fun y hy => ?_⟩
      · have he : (Subtype.val ⁻¹' C : Set (f '' a)) = Subtype.val ⁻¹' closure C :=
          Subset.antisymm (preimage_mono subset_closure) fun y hy => hcl _ ⟨y.2, hy⟩
        rw [he]
        exact isClosed_closure.preimage continuous_subtype_val
      · obtain ⟨O, hO, hyO, hOC⟩ := hopen y hy
        exact Filter.mem_of_superset ((hO.preimage continuous_subtype_val).mem_nhds hyO)
          fun w hw => hOC ⟨hw, w.2⟩
    refine hproper (hCa.antisymm fun y hy => ?_)
    have := hcomp.eq_univ ⟨⟨hne.some, hCa hne.some_mem⟩, hne.some_mem⟩
    exact this.ge (mem_univ (⟨y, hy⟩ : f '' a))
  obtain ⟨z, hz, rfl⟩ := hyJ
  have hzH : z ∈ Subtype.val '' H := by
    have hcl : (⟨z, hz⟩ : a) ∈ closure (a.domRestrict f ⁻¹' C) := by
      rw [hf.closure_eq_preimage_closure_image, image_preimage_eq_inter_range,
        range_domRestrict, inter_eq_left.2 (hC.trans (image_mono inter_subset_left))]
      exact hyC
    exact closure_minimal ((image_subset_iff.2 fun w hw => hcH ⟨w.2, hw⟩ :
      Subtype.val '' (a.domRestrict f ⁻¹' C) ⊆ Subtype.val '' H)) hH.isClosed
      (image_closure_subset_closure_image continuous_subtype_val ⟨_, hcl, rfl⟩)
  obtain ⟨w, -, hw⟩ := hzH
  have hzK : f z ∈ f '' (a ∩ b) := mem_image_of_mem f ⟨hz, hw ▸ w.2⟩
  refine hy (hmax _ hzK ?_ (insert_subset hzK hC))
  exact (hconv.isPreconnected.subset_closure (subset_insert _ _)
    (insert_subset hyC subset_closure)).ordConnected

/-- In a Hausdorff space the intersection of two open interval-like subsets is the disjoint union
of finitely many open interval-like subsets. -/
theorem IsIntervalLike.exists_eq_iUnion_inter [T2Space Y] (ha : IsIntervalLike a)
    (hao : IsOpen a) (hb : IsIntervalLike b) (hbo : IsOpen b) :
    ∃ (n : ℕ) (c : Fin n → Set Y), (∀ i, IsOpen (c i) ∧ IsIntervalLike (c i)) ∧
      Pairwise (fun i j => Disjoint (c i) (c j)) ∧ a ∩ b = ⋃ i, c i := by
  obtain ⟨-, f, hf, hfJ⟩ := ha
  obtain ⟨-, g, hg, hgJ⟩ := hb
  have hfa : ContinuousOn f a := continuousOn_iff_continuous_domRestrict.2 hf.continuous
  have hgb : ContinuousOn g b := continuousOn_iff_continuous_domRestrict.2 hg.continuous
  have hgi : InjOn g b := injOn_iff_injective.2 hg.injective
  have hfi : InjOn f a := injOn_iff_injective.2 hf.injective
  set K := f '' (a ∩ b) with hK
  have hKa : K ⊆ f '' a := image_mono inter_subset_left
  obtain ⟨O, hO, hOab⟩ : ∃ O : Set ℝ, IsOpen O ∧ K = O ∩ f '' a := by
    obtain ⟨O, hO, hOK⟩ := hf.isInducing.isOpen_iff.1
      ((hao.inter hbo).preimage (continuous_subtype_val (p := fun z => z ∈ a)))
    refine ⟨O, hO, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨(hOK.ge (show (⟨z, hz.1⟩ : a) ∈ Subtype.val ⁻¹' (a ∩ b) from hz) :), ⟨z, hz.1, rfl⟩⟩
    · rintro _ ⟨hy, z, hz, rfl⟩
      exact mem_image_of_mem f
        (hOK.le (show (⟨z, hz⟩ : a) ∈ a.domRestrict f ⁻¹' O from hy))
  let comp : ℝ → Set ℝ := ordConnectedComponent K
  have hcompK : ∀ x, comp x ⊆ K := fun x => ordConnectedComponent_subset
  have heq : ∀ {x y}, y ∈ comp x → comp x = comp y := fun hy => ordConnectedComponent_eq hy
  have hopen : ∀ x, ∀ y ∈ comp x, ∃ U : Set ℝ, IsOpen U ∧ y ∈ U ∧ U ∩ f '' a ⊆ comp x := by
    intro x y hy
    have hyK := hcompK x hy
    rw [hOab] at hyK
    obtain ⟨ε, hε, hεO⟩ := Metric.isOpen_iff.1 hO y hyK.1
    refine ⟨Metric.ball y ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    rw [heq hy]
    have : ((Metric.ball y ε) ∩ f '' a).OrdConnected :=
      (convex_ball y ε).ordConnected.inter hfJ
    exact subset_ordConnectedComponent ⟨Metric.mem_ball_self hε, hyK.2⟩
      (hOab ▸ inter_subset_inter_left _ hεO)
  have hc : ∀ x ∈ K, IsOpen (a ∩ f ⁻¹' comp x) ∧ IsIntervalLike (a ∩ f ⁻¹' comp x) := by
    intro x hx
    refine ⟨isOpen_iff_forall_mem_open.2 fun z hz => ?_, ?_, f, ?_, ?_⟩
    · obtain ⟨U, hU, hzU, hUC⟩ := hopen x (f z) hz.2
      exact ⟨a ∩ f ⁻¹' U, fun w hw => ⟨hw.1, hUC ⟨hw.2, mem_image_of_mem f hw.1⟩⟩,
        hfa.isOpen_inter_preimage hao hU, hz.1, hzU⟩
    · obtain ⟨z, hz, rfl⟩ := hx
      exact ⟨z, hz.1, self_mem_ordConnectedComponent.2 (mem_image_of_mem f hz)⟩
    · exact hf.comp (IsEmbedding.inclusion inter_subset_left)
    · rw [image_inter_preimage, inter_eq_right.2 ((hcompK x).trans hKa)]
      exact inferInstanceAs (ordConnectedComponent K x).OrdConnected
  have hone : ∀ x ∈ K, ∀ x' ∈ K, ∀ r : ℝ → ℝ → Prop,
      (∀ p q s, r p q → r q s → q ∈ uIcc p s) →
      (∀ z ∈ b, ∃ z' ∈ a ∩ f ⁻¹' comp x, r (g z) (g z')) →
      (∀ z ∈ b, ∃ z' ∈ a ∩ f ⁻¹' comp x', r (g z) (g z')) → comp x = comp x' := by
    intro x hx x' hx' r hr h h'
    have hsub : ∀ y, a ∩ f ⁻¹' comp y ⊆ b := fun y z hz => by
      obtain ⟨w, hw, hwz⟩ := hcompK y hz.2
      exact hfi hw.1 hz.1 hwz ▸ hw.2
    obtain ⟨z₀, hz₀⟩ := (hc x hx).2.1
    obtain ⟨z₁, hz₁, h₁⟩ := h' z₀ (hsub x hz₀)
    obtain ⟨z₂, hz₂, h₂⟩ := h z₁ (hsub x' hz₁)
    have := (hc x hx).2.contractibleSpace
    have hpre : (g '' (a ∩ f ⁻¹' comp x)).OrdConnected :=
      ((isPreconnected_iff_preconnectedSpace.2 inferInstance).image g
        (hgb.mono (hsub x))).ordConnected
    obtain ⟨w, hw, hwz⟩ := hpre.uIcc_subset (mem_image_of_mem g hz₀) (mem_image_of_mem g hz₂)
      (hr _ _ _ h₁ h₂)
    obtain rfl := hgi (hsub x hw) (hsub x' hz₁) hwz
    exact (heq hw.2).trans (heq hz₁.2).symm
  have hfin : (comp '' K).Finite := by
    let Sle := {C ∈ comp '' K | ∀ z ∈ b, ∃ z' ∈ a ∩ f ⁻¹' C, g z ≤ g z'}
    let Sge := {C ∈ comp '' K | ∀ z ∈ b, ∃ z' ∈ a ∩ f ⁻¹' C, g z' ≤ g z}
    have hle : Sle.Subsingleton := fun _ ⟨⟨x, hx, e⟩, h⟩ _ ⟨⟨x', hx', e'⟩, h'⟩ => by
      subst e e'
      exact hone x hx x' hx' (· ≤ ·) (fun p q s hpq hqs => mem_uIcc.2 (.inl ⟨hpq, hqs⟩)) h h'
    have hge : Sge.Subsingleton := fun _ ⟨⟨x, hx, e⟩, h⟩ _ ⟨⟨x', hx', e'⟩, h'⟩ => by
      subst e e'
      exact hone x hx x' hx' (fun p q => q ≤ p) (fun p q s hpq hqs => mem_uIcc.2 (.inr ⟨hqs, hpq⟩))
        h h'
    refine ((finite_singleton (f '' a)).union (hle.finite.union hge.finite)).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    refine or_iff_not_imp_left.2 fun hJ => ?_
    refine (forall_exists_le_or_forall_exists_ge hf hfJ hg hgJ (hcompK x)
      (inferInstanceAs (ordConnectedComponent K x).OrdConnected)
      ⟨x, self_mem_ordConnectedComponent.2 hx⟩ (hopen x) (fun y _ hins hsub => ?_) hJ).imp
      (fun h => ⟨mem_image_of_mem comp hx, h⟩) fun h => ⟨mem_image_of_mem comp hx, h⟩
    exact mem_ordConnectedComponent.2 ((hins.uIcc_subset
      (mem_insert_of_mem _ (self_mem_ordConnectedComponent.2 hx)) (mem_insert _ _)).trans hsub)
  let e := hfin.toFinset.equivFin.symm
  choose x hx hxe using fun i => hfin.mem_toFinset.1 (e i).2
  refine ⟨_, fun i => a ∩ f ⁻¹' comp (x i), fun i => hc _ (hx i), fun i j hij =>
    disjoint_left.2 fun z hz hz' => hij (e.injective (Subtype.ext ?_)), Subset.antisymm ?_ ?_⟩
  · rw [← hxe i, ← hxe j]
    exact (heq hz.2).trans (heq hz'.2).symm
  · intro z hz
    refine mem_iUnion.2 ⟨e.symm ⟨comp (f z),
      hfin.mem_toFinset.2 (mem_image_of_mem comp (mem_image_of_mem f hz))⟩, hz.1, ?_⟩
    show f z ∈ comp (x _)
    rw [hxe, e.apply_symm_apply]
    exact self_mem_ordConnectedComponent.2 (mem_image_of_mem f hz)
  · refine iUnion_subset fun i z hz => ?_
    obtain ⟨w, hw, hwz⟩ := hcompK _ hz.2
    exact hfi hw.1 hz.1 hwz ▸ hw

end Topology
