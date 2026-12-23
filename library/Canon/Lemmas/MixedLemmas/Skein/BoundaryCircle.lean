/-
Compact boundary components of a surface are circles, cut into arcs by marked points.
-/
import Canon.Lemmas.MixedLemmas.Skein.BoundaryMotion
import Canon.Lemmas.Topology.LineOrCircle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Boundary circles and their marked points

A compact component of the boundary of a surface is a circle.  A nonempty closed set of marked
points on a circle has at least as many points as it has complementary arcs: each arc begins at a
marked point.

## Main results

* `MixedLemmas.Skein.exists_circle_predecessor`: the marked points at which the arcs begin.
* `MixedLemmas.Skein.nonempty_homeomorph_circle_of_isCompact`: compact boundary components are
  circles.
-/

open scoped Manifold ContDiff Topology
open Set Function _root_.Skein _root_.Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

/-- **The last marked point before a point of a circle.**  Let `K` be a nonempty closed subset of
a circle.  To each point off `K` belongs a point of `K` in such a way that points with the same
point of `K` are joined off `K`. -/
theorem exists_circle_predecessor {X : Type*} [TopologicalSpace X] (h : X ≃ₜ Circle) {K : Set X}
    (hK : IsClosed K) (hne : K.Nonempty) :
    ∃ f : X → X, (∀ x, f x ∈ K) ∧ ∀ x ∉ K, ∀ y ∉ K, f x = f y →
      ∃ J, IsPreconnected J ∧ Disjoint J K ∧ x ∈ J ∧ y ∈ J := by
  set γ : ℝ → X := fun s => h.symm (Circle.exp s) with hγ
  have hγc : Continuous γ := h.symm.continuous.comp Circle.exp.continuous
  have hγs : ∀ x, ∃ s, γ s = x := fun x => by
    obtain ⟨s, hs⟩ := Circle.exp_surjective (h x)
    exact ⟨s, by rw [hγ]; simp [hs]⟩
  have hγe : ∀ {s t}, γ s = γ t → ∃ n : ℤ, s = t + n * (2 * Real.pi) := fun h' =>
    Circle.exp_eq_exp.1 (h.symm.injective h')
  have hγp : ∀ s (n : ℤ), γ (s + n * (2 * Real.pi)) = γ s := fun s n =>
    congrArg h.symm (Circle.exp_eq_exp.2 ⟨n, rfl⟩)
  choose s hs using hγs
  have hS : IsClosed (γ ⁻¹' K) := hK.preimage hγc
  have hp : ∀ x, sSup (γ ⁻¹' K ∩ Iic (s x)) ∈ γ ⁻¹' K ∩ Iic (s x) := fun x => by
    refine (hS.inter isClosed_Iic).csSup_mem ?_ (bddAbove_Iic.mono inter_subset_right)
    obtain ⟨k, hk⟩ := hne
    obtain ⟨n, hn⟩ := exists_int_lt ((s x - s k) / (2 * Real.pi))
    refine ⟨s k + n * (2 * Real.pi), ?_, ?_⟩
    · show γ _ ∈ K
      rwa [hγp, hs]
    · rw [lt_div_iff₀ Real.two_pi_pos] at hn
      show s k + n * (2 * Real.pi) ≤ s x
      linarith
  have hle : ∀ x, ∀ w ∈ γ ⁻¹' K, w ≤ s x → w ≤ sSup (γ ⁻¹' K ∩ Iic (s x)) := fun x w hw hwx =>
    le_csSup (bddAbove_Iic.mono inter_subset_right) ⟨hw, hwx⟩
  set p : X → ℝ := fun x => sSup (γ ⁻¹' K ∩ Iic (s x)) with hpdef
  have hlt : ∀ x ∉ K, p x < s x := fun x hx => by
    refine lt_of_le_of_ne (hp x).2 fun h' => hx ?_
    have h1 : γ (p x) ∈ K := (hp x).1
    rwa [h', hs] at h1
  refine ⟨fun x => γ (p x), fun x => (hp x).1, fun x hx y hy hxy => ?_⟩
  obtain ⟨n, hn⟩ := hγe hxy
  set t := s y + n * (2 * Real.pi) with ht
  have hpt : p x < t := by
    have := hlt y hy
    rw [hn, ht]
    linarith
  refine ⟨γ '' Ioc (p x) (max (s x) t), isPreconnected_Ioc.image _ hγc.continuousOn, ?_,
    ⟨s x, ⟨hlt x hx, le_max_left _ _⟩, hs x⟩, ⟨t, ⟨hpt, le_max_right _ _⟩, ?_⟩⟩
  · refine disjoint_left.2 ?_
    rintro _ ⟨w, ⟨hw, hwm⟩, rfl⟩ hwK
    rcases le_max_iff.1 hwm with h1 | h1
    · exact (hle x w hwK h1).not_gt hw
    · have h2 : w - n * (2 * Real.pi) ∈ γ ⁻¹' K := by
        show γ _ ∈ K
        have := hγp (w - n * (2 * Real.pi)) n
        rw [sub_add_cancel] at this
        rwa [← this]
      have h3 := hle y _ h2 (by rw [ht] at h1; linarith)
      have h4 : p y = p x - n * (2 * Real.pi) := by rw [hn]; ring
      have h5 : w - n * (2 * Real.pi) ≤ p y := h3
      linarith
  · rw [ht, hγp, hs]

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F] [SecondCountableTopology F]

/-- A compact component of the boundary of a surface is a circle. -/
theorem nonempty_homeomorph_circle_of_isCompact {x : F} (hx : x ∈ (𝓡∂ 2).boundary F)
    (hc : IsCompact (connectedComponentIn ((𝓡∂ 2).boundary F) x)) :
    Nonempty (connectedComponentIn ((𝓡∂ 2).boundary F) x ≃ₜ Circle) := by
  set C := connectedComponentIn ((𝓡∂ 2).boundary F) x with hC
  have hCc : IsPreconnected C := isPreconnected_connectedComponentIn
  have : ConnectedSpace C :=
    isConnected_iff_connectedSpace.1 ⟨⟨x, mem_connectedComponentIn hx⟩, hCc⟩
  have : CompactSpace C := isCompact_iff_compactSpace.1 hc
  refine (OpenArc.nonempty_homeomorph_real_or_circle fun z => ?_).resolve_left fun ⟨e⟩ => ?_
  · have hzb : z.1 ∈ (𝓡∂ 2).boundary F := connectedComponentIn_subset _ _ z.2
    obtain ⟨κ, hκ, hκt, -, hκ0⟩ := exists_isSmoothChart_target_eq_univ hzb isOpen_univ (mem_univ _)
    have hmem : ∀ w, w ∈ κ.target := fun w => hκt.ge (mem_univ w)
    have hg : Continuous fun t : ℝ => κ.symm (halfPoint 0 t) := by
      have h1 : Continuous κ.symm := by
        rw [← continuousOn_univ, ← hκt]
        exact κ.continuousOn_symm
      exact h1.comp (continuous_halfPoint.comp (continuous_const.prodMk continuous_id))
    have hgb : ∀ t, κ.symm (halfPoint 0 t) ∈ (𝓡∂ 2).boundary F := fun t => by
      refine (Brouwer.isBoundaryPoint_halfSpace_iff κ (κ.map_target (hmem _))).2 ?_
      rw [κ.right_inv (hmem _)]
      exact max_self 0
    have hgC : ∀ t, κ.symm (halfPoint 0 t) ∈ C := fun t => by
      have h1 := (isPreconnected_range hg).subset_connectedComponentIn ⟨0, hκ0⟩
        (range_subset_iff.2 hgb) ⟨t, rfl⟩
      rw [hC, connectedComponentIn_eq z.2]
      exact h1
    have hval : ∀ t, (κ (κ.symm (halfPoint 0 t))).1 1 = t := fun t => by
      rw [κ.right_inv (hmem _)]
      rfl
    refine ⟨fun t => ⟨_, hgC t⟩, .of_continuous_injective_isOpenMap (hg.subtype_mk _)
      (fun s t hst => ?_) fun O hO => ?_, ⟨0, Subtype.ext hκ0⟩⟩
    · exact (hval s).symm.trans ((congrArg (fun w : C => (κ w.1).1 1) hst).trans (hval t))
    · have h1 : IsOpen (κ.source ∩ κ ⁻¹' {w | w.1 1 ∈ O}) := κ.isOpen_inter_preimage
        (hO.preimage ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
          continuous_subtype_val))
      convert h1.preimage (continuous_subtype_val (p := (· ∈ C))) using 1
      ext w
      constructor
      · rintro ⟨t, ht, rfl⟩
        refine ⟨κ.map_target (hmem _), ?_⟩
        show (κ (κ.symm (halfPoint 0 t))).1 1 ∈ O
        rwa [hval]
      · exact fun hw => ⟨_, hw.2, Subtype.ext (symm_halfPoint_of_mem_boundary hw.1
          (connectedComponentIn_subset _ _ w.2))⟩
  · have : CompactSpace ℝ := e.compactSpace
    exact noncompact_univ ℝ isCompact_univ

end MixedLemmas.Skein
