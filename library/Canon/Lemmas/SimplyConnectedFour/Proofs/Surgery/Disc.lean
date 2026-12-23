import Canon.Lemmas.DecompositionSpace.NullShrink
import Canon.Lemmas.SimplyConnectedFour.Surgery.Collapse
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Crossing
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Straighten
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# The disc left of a dual sphere shrinks

A sphere crossing the core of an exchanged sphere once becomes, on the other side, a disc which
ends on the circle.  It is pushed off the circle into itself, hence into a flat disc in a chart,
and so can be made small near itself.

## Main results

* `TopManifold.SphereSurgery.IsExchange.isShrinkable_disc`: the disc shrinks.
-/

open Set Function Filter Topology Metric Module
open HandleCalculus.Wall (CircleModel SphereModel)
open Manifold.CircleSurgery (circleVector norm_circleVector)

noncomputable section

namespace TopManifold.SphereSurgery

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- In the coordinates of a sphere tube, lying over `s` in the direction of `a` is being a
multiple of `s`. -/
private theorem retraction_eq_iff {a : R3} (ha : a ≠ 0) {s : S2} :
    Schoenflies.sphereRetraction 2 a = s ↔ a = ‖a‖ • (s : R3) := by
  rw [Subtype.ext_iff, Schoenflies.coe_sphereRetraction ha,
    inv_smul_eq_iff₀ (norm_ne_zero_iff.2 ha)]

variable {ι X M : Type*} [MetricSpace X] [CompactSpace X] [TopologicalSpace M] [T2Space M]
  [Finite ι] {T : ι → CircleModel → X} {F : ι → SphereModel → M} {h : X → M}

/-- **The disc shrinks.**  If `G` crosses the core of `F i` once and misses the other spheres,
then the circle together with what corresponds to `G` off the spheres can be shrunk. -/
theorem IsExchange.isShrinkable_disc (E : IsExchange T F h) (i : ι) {G : SphereModel → M}
    (hG : IsOpenEmbedding G) (hcross : CrossesOnce (F i) G)
    (hoff : ∀ j, j ≠ i → Disjoint (F j '' {q | q.2 = 0}) (G '' {q | q.2 = 0}))
    (hDc : IsClosed (T i '' {p | p.1 = 0} ∪
      {x | x ∉ circles T ∧ h x ∈ G '' {q | q.2 = 0}})) :
    IsShrinkable (T i '' {p | p.1 = 0} ∪ {x | x ∉ circles T ∧ h x ∈ G '' {q | q.2 = 0}}) := by
  set D₀ : Set X := {x | x ∉ circles T ∧ h x ∈ G '' {q | q.2 = 0}}
  set D : Set X := T i '' {p | p.1 = 0} ∪ D₀
  intro U hU hDU ε hε
  obtain ⟨γ, r₀, hr₀, hγ, hne, hmeet, hgraph⟩ := hcross.exists_graph (E.sphereTube i) hG
  obtain ⟨r, ⟨⟨⟨hrU, hrT⟩, hrr⟩, hr⟩⟩ := ((((exists_radius
      (hU.preimage (E.circleTube i).continuous) fun θ =>
        hDU (Or.inl ⟨(0, θ), rfl, rfl⟩)).and (E.eventually_notMem_circles i)).and
      (nhdsWithin_le_nhds (gt_mem_nhds hr₀))).and self_mem_nhdsWithin).exists
  -- the push off the circle
  obtain ⟨g, hgfix, hgD⟩ := exists_pushOff (γ := γ) hr
    (hγ.mono (closedBall_subset_closedBall hrr.le)) fun v hv => hne v (hv.trans hrr.le)
  have : Nonempty CircleModel := ⟨(0, 1)⟩
  let eT := ((E.circleTube i).toOpenPartialHomeomorph (T i)).symm
  have heT : ∀ z, T i z ∈ eT.source ∧ eT (T i z) = z := fun z =>
    ⟨by simp [eT], (E.circleTube i).toOpenPartialHomeomorph_left_inv (T i)⟩
  obtain ⟨P, hP, hPfix⟩ := DecompositionSpace.exists_extension_by_id eT
    ((isCompact_closedBall (0 : R3) r).prod (isCompact_univ (X := Circle)))
    (by simp [eT]) g fun z hz => by
      have : r < ‖z.1‖ := not_le.1 fun hle => hz ⟨mem_closedBall_zero_iff.2 hle, mem_univ _⟩
      exact hgfix z this.le
  have hPT : ∀ z, P (T i z) = T i (g z) := fun z => by
    rw [hP _ (heT z).1, (heT z).2]
    simp [eT]
  have hgr : ∀ a : R3, ‖a‖ ≤ r → a ≠ 0 → ∀ θ : Circle,
      (T i (a, θ) ∈ D₀ ↔ a = ‖a‖ • (γ (‖a‖ • circleVector θ) : R3)) := fun a ha ha0 θ => by
    rw [← retraction_eq_iff ha0]
    show _ ∧ h (T i (a, θ)) ∈ _ ↔ _
    rw [and_iff_right (hrT a ha ha0 θ), E.map_tube i a ha0 θ]
    exact hgraph _ _ (by rw [norm_smul, norm_norm, norm_circleVector, mul_one]
                         exact ha.trans hrr.le)
  have hPD : ∀ x ∈ D, P x ∈ D₀ := by
    intro x hx
    by_cases hxC : x ∈ T i '' (closedBall (0 : R3) r ×ˢ univ)
    · obtain ⟨⟨a, θ⟩, ⟨ha, -⟩, rfl⟩ := hxC
      rw [mem_closedBall_zero_iff] at ha
      have heq : a = ‖a‖ • (γ (‖a‖ • circleVector θ) : R3) := by
        by_cases ha0 : a = 0
        · simp [ha0]
        · exact (hgr a ha ha0 θ).1 (hx.resolve_left fun hc =>
            ha0 ((mem_core_iff (E.circleTube i).injective).1 hc))
      obtain ⟨hne', hle', heq'⟩ := hgD (a, θ) ha heq
      rw [hPT]
      exact (hgr _ hle' hne' _).2 heq'
    · rw [show P x = x from hPfix (by simpa [eT] using hxC)]
      exact hx.resolve_left fun ⟨z, hz, he⟩ => hxC ⟨z,
        ⟨by rw [show z.1 = 0 from hz]; exact mem_closedBall_self hr.le, mem_univ _⟩, he⟩
  -- the chart about the disc off the circle
  obtain ⟨q, hq⟩ : ∃ q : S2, F i (γ 0, 0) = G (q, 0) := by
    obtain ⟨-, ⟨q, w⟩, rfl, he⟩ := hmeet.symm.subset (mem_singleton (F i (γ 0, 0)))
    exact ⟨q, he.symm⟩
  have hsph : ∀ s : S2, G (s, 0) ∈ spheres F ↔ s = q := fun s => by
    refine ⟨fun hs => ?_, fun hs => mem_iUnion.2 ⟨i, hs ▸ hq ▸ ⟨(γ 0, 0), rfl, rfl⟩⟩⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 hs
    by_cases hji : j = i
    · subst hji
      have : G (s, 0) ∈ ({F j (γ 0, 0)} : Set M) := hmeet.subset ⟨hj, ⟨(s, 0), rfl, rfl⟩⟩
      exact congrArg Prod.fst (hG.injective ((mem_singleton_iff.1 this).trans hq))
    · exact absurd ⟨(s, 0), rfl, rfl⟩ (disjoint_left.1 (hoff j hji) hj)
  have : Nonempty X := ⟨T i (0, 1)⟩
  have : Nonempty SphereModel := ⟨(q, 0)⟩
  obtain ⟨eh, hsrc, htgt, heh⟩ := E.exists_openPartialHomeomorph
  have := Fact.mk (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2 + 1))
  let st := stereographic' 2 q
  let e : OpenPartialHomeomorph X (R2 × R2) :=
    eh.trans ((hG.toOpenPartialHomeomorph G).symm.trans (st.prod (OpenPartialHomeomorph.refl R2)))
  have heG : ∀ z, (hG.toOpenPartialHomeomorph G).symm (G z) = z := fun z =>
    hG.toOpenPartialHomeomorph_left_inv G
  have hD₀ : ∀ x ∈ D₀, x ∈ e.source ∧ (e x).2 = 0 := by
    rintro x ⟨hx, ⟨s, w⟩, hw, he⟩
    obtain rfl : w = 0 := hw
    have hsq : s ≠ q := fun hs => E.apply_notMem hx (he ▸ (hsph s).2 hs)
    refine ⟨?_, ?_⟩
    · simp [e, st, hsrc, heh, hx, ← he, heG, hsq]
    · simp [e, heh, ← he, heG]
  have hB : ∀ u : R2, (u, (0 : R2)) ∈ e.target ∧ e.symm (u, 0) ∈ D₀ := by
    intro u
    have hu : st.symm u ≠ q := by
      have : st.symm u ∈ st.source := st.map_target (by simp [st])
      simpa [st] using this
    have ht : G (st.symm u, 0) ∈ eh.target := by
      rw [htgt]
      exact fun hs => hu ((hsph _).1 hs)
    have hy : e.symm (u, 0) = eh.symm (G (st.symm u, 0)) := by simp [e]
    refine ⟨?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · simp [st]
      · simp
      · simpa using ht
    · rw [hy]
      refine ⟨?_, ?_⟩
      · have := eh.map_target ht
        rwa [hsrc] at this
      · rw [← heh, eh.right_inv ht]
        exact ⟨_, rfl, rfl⟩
  -- the flat disc that holds the pushed one
  set K := P '' D
  have hKc : IsCompact K := hDc.isCompact.image P.continuous
  have hKD₀ : K ⊆ D₀ := image_subset_iff.2 hPD
  obtain ⟨R, hR⟩ := (hKc.image_of_continuousOn
    (e.continuousOn.mono fun x hx => (hD₀ x (hKD₀ hx)).1)).isBounded.subset_closedBall 0
  set R' := max R 0
  set B : Set (R2 × R2) := closedBall (0 : R2) R' ×ˢ {0}
  have hBt : B ⊆ e.target := by rintro ⟨u, w⟩ ⟨-, rfl⟩; exact (hB u).1
  set D₂ := e.symm '' B
  have hD₂ : D₂ ⊆ D₀ := by rintro _ ⟨⟨u, w⟩, ⟨-, rfl⟩, rfl⟩; exact (hB u).2
  have hD₂c : IsCompact D₂ := ((isCompact_closedBall (0 : R2) R').prod isCompact_singleton
    ).image_of_continuousOn (e.continuousOn_symm.mono hBt)
  have hKD₂ : K ⊆ D₂ := fun x hx => by
    obtain ⟨hxe, hx2⟩ := hD₀ x (hKD₀ hx)
    refine ⟨e x, ⟨?_, hx2⟩, e.left_inv hxe⟩
    have := hR (mem_image_of_mem e hx)
    rw [mem_closedBall_zero_iff] at this ⊢
    exact ((norm_fst_le (e x)).trans this).trans (le_max_left _ _)
  have hstar : StarConvex ℝ (0 : R2 × R2) (e '' D₂) := by
    have : e '' D₂ = B := by
      rw [← image_comp]
      exact (image_congr fun y hy => e.right_inv (hBt hy)).trans (image_id B)
    rw [this]
    exact ((convex_closedBall (0 : R2) R').prod (convex_singleton 0)).starConvex
      ⟨mem_closedBall_self (le_max_right _ _), rfl⟩
  obtain ⟨k, hkU, hksmall, -⟩ := DecompositionSpace.shrinksInNullFamilies_of_chart_starConvex e
    (fun x hx => (hD₀ x (hD₂ hx)).1) hD₂c hstar ∅ (by simp) (fun _ _ => by simp) U hU
    (fun x hx => hDU (Or.inr (hD₂ hx))) ε hε
  refine ⟨P.trans k, fun x hx => ?_, fun x hx y hy =>
    hksmall _ (hKD₂ (mem_image_of_mem P hx)) _ (hKD₂ (mem_image_of_mem P hy))⟩
  have hxC : x ∉ eT.symm '' (closedBall (0 : R3) r ×ˢ univ) := by
    rintro ⟨⟨a, θ⟩, ⟨ha, -⟩, rfl⟩
    exact hx (by simpa [eT] using hrU a (mem_closedBall_zero_iff.1 ha) θ)
  show k (P x) = x
  rw [show P x = x from hPfix hxC]
  exact hkU hx

end TopManifold.SphereSurgery
