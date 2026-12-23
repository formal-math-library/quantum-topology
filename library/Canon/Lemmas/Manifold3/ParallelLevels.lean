/-
Three parallel level tori of the thickened torus.
-/
import Canon.Lemmas.Manifold3.ComponentIncompressible
import Canon.Lemmas.Manifold3.LevelTorus
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.FullDimensionClopen
import Canon.Manifold3.TwoSided

/-!
# Three parallel level tori

The union of the levels `1 / 4`, `1 / 2` and `3 / 4` of the thickened torus `T² × [0, 1]`: a
properly embedded two-sided surface with three components, incompressible as a whole.  It
separates conditions on a whole surface from conditions on its components.

## Main statements

* `Manifold3.ParallelLevels.isProperSubmanifold`, `Manifold3.ParallelLevels.isTwoSided`,
  `Manifold3.ParallelLevels.not_isConnected`, `Manifold3.ParallelLevels.isIncompressible`.
-/

open Set Topology
open scoped unitInterval

namespace Manifold3.ParallelLevels

/-- The levels `1 / 4`, `1 / 2` and `3 / 4` of the thickened torus. -/
def levels : Set ((Circle × Circle) × I) :=
  {p | (p.2 : ℝ) = 1 / 4 ∨ (p.2 : ℝ) = 1 / 2 ∨ (p.2 : ℝ) = 3 / 4}

/-- The levels are closed. -/
theorem isClosed : IsClosed levels :=
  (isClosed_eq (by fun_prop) continuous_const).union
    ((isClosed_eq (by fun_prop) continuous_const).union (isClosed_eq (by fun_prop) continuous_const))

/-- A point of the levels has height between `1 / 4` and `3 / 4`. -/
theorem mem_Icc {p : (Circle × Circle) × I} (hp : p ∈ levels) :
    (p.2 : ℝ) ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  rcases hp with h | h | h <;> rw [h] <;> norm_num

/-- Two points of the levels whose heights differ by less than `1 / 4` have the same height. -/
theorem height_eq {p q : (Circle × Circle) × I} (hp : p ∈ levels) (hq : q ∈ levels)
    (h : |(p.2 : ℝ) - q.2| < 1 / 4) : p.2 = q.2 := by
  rw [abs_lt] at h
  refine Subtype.ext ?_
  rcases hp with hp | hp | hp <;> rcases hq with hq | hq | hq <;> rw [hp, hq] at h ⊢ <;> linarith

/-- On a preconnected subset of the levels the height is constant. -/
theorem height_eq_of_isPreconnected {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsPreconnected A) {f : X → (Circle × Circle) × I} (hf : ContinuousOn f A)
    (hfA : MapsTo f A levels) {x y : X} (hx : x ∈ A) (hy : y ∈ A) : (f x).2 = (f y).2 := by
  have hs : IsTotallyDisconnected ({1 / 4, 1 / 2, 3 / 4} : Set ℝ) :=
    (Set.toFinite _).countable.isTotallyDisconnected
  have hc : ContinuousOn (fun z => ((f z).2 : ℝ)) A :=
    (by fun_prop : Continuous fun p : (Circle × Circle) × I => (p.2 : ℝ)).comp_continuousOn hf
  exact Subtype.ext (hs _ (by rintro _ ⟨z, hz, rfl⟩; exact hfA hz) (hA.image _ hc)
    ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩)

/-- The three levels form a proper surface of the thickened torus. -/
theorem isProperSubmanifold : TopManifold.IsProperSubmanifold 3 2 levels := by
  refine ⟨by norm_num, isClosed, ?_⟩
  rintro ⟨x, t⟩ hp
  left
  have ht : t ∉ TopManifold.boundary 1 I := by
    rw [TopManifold.boundary_unitInterval]
    have := mem_Icc hp
    rintro (rfl | rfl) <;> norm_num at this
  obtain ⟨φ, hφ⟩ := not_not.1
    (mt (TopManifold.isTopologicalManifold_unitInterval.mem_boundary_iff t).2 ht)
  obtain ⟨φ', hφ', h0⟩ := TopManifold.exists_chart_eq_zero φ hφ
  obtain ⟨ψ, hψ⟩ := exists_chart_torus_plane x
  refine (TopManifold.hasFlatChartAt_prod_singleton ψ φ' hψ hφ' h0).of_inter_eq
    (W := {q | |(q.2 : ℝ) - t| < 1 / 4}) (isOpen_lt (by fun_prop) continuous_const)
    (by norm_num) (Set.ext fun q => ⟨?_, ?_⟩)
  · rintro ⟨⟨-, hq : q.2 = t⟩, hW⟩
    refine ⟨?_, hW⟩
    change (q.2 : ℝ) = 1 / 4 ∨ (q.2 : ℝ) = 1 / 2 ∨ (q.2 : ℝ) = 3 / 4
    rw [hq]
    exact hp
  · rintro ⟨hq, hW⟩
    exact ⟨⟨mem_univ _, height_eq hq hp hW⟩, hW⟩

/-- The three levels are two-sided: vertical segments of length `1 / 8` about their points form a
bicollar neighbourhood. -/
theorem isTwoSided : IsTwoSided levels := by
  have : CompactSpace levels := isCompact_iff_compactSpace.1 isClosed.isCompact
  let h : levels × Icc (-1 : ℝ) 1 → (Circle × Circle) × I := fun z =>
    (z.1.1.1, projIcc 0 1 zero_le_one ((z.1.1.2 : ℝ) + (z.2 : ℝ) / 16))
  have hc : Continuous h := by fun_prop
  have hval : ∀ z, ((h z).2 : ℝ) = (z.1.1.2 : ℝ) + (z.2 : ℝ) / 16 := fun z => by
    have h1 := mem_Icc z.1.2
    have h2 := z.2.2
    change ((projIcc 0 1 zero_le_one ((z.1.1.2 : ℝ) + (z.2 : ℝ) / 16) : I) : ℝ) = _
    rw [projIcc_of_mem zero_le_one ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩]
  have hinj : Function.Injective h := by
    intro z w hzw
    have h1 : (h z).1 = (h w).1 := by rw [hzw]
    have h2 : ((h z).2 : ℝ) = (h w).2 := by rw [hzw]
    rw [hval, hval] at h2
    have hz := z.2.2
    have hw := w.2.2
    have h3 : z.1.1.2 = w.1.1.2 := height_eq z.1.2 w.1.2 <| by
      rw [abs_lt]
      constructor <;> linarith [hz.1, hz.2, hw.1, hw.2]
    have h4 : (z.2 : ℝ) = w.2 := by rw [h3] at h2; linarith
    exact Prod.ext (Subtype.ext (Prod.ext h1 h3)) (Subtype.ext h4)
  refine ⟨h, (hc.isClosedEmbedding hinj).isEmbedding, fun x s hs => ?_, ?_, ?_⟩
  · exact Prod.ext rfl (Subtype.ext (by rw [hval]; change (x.1.2 : ℝ) + (s : ℝ) / 16 = _; rw [hs]; ring))
  · rw [mem_nhdsSet_iff_forall]
    intro p hp
    refine Filter.mem_of_superset (IsOpen.mem_nhds
      (s := {q : (Circle × Circle) × I | |(q.2 : ℝ) - p.2| < 1 / 16})
      (isOpen_lt (by fun_prop) continuous_const) (by norm_num)) fun q hq => ?_
    have hq' : -(1 / 16) < (q.2 : ℝ) - p.2 ∧ (q.2 : ℝ) - p.2 < 1 / 16 := abs_lt.1 hq
    refine ⟨(⟨(q.1, p.2), hp⟩, ⟨16 * ((q.2 : ℝ) - p.2), by constructor <;> linarith⟩),
      Prod.ext rfl (Subtype.ext ?_)⟩
    rw [hval]
    change (p.2 : ℝ) + 16 * ((q.2 : ℝ) - p.2) / 16 = q.2
    ring
  · have hB : ∀ q : (Circle × Circle) × I, (q.2 : ℝ) ∈ Ioo (0 : ℝ) 1 →
        q ∉ TopManifold.boundary 3 ((Circle × Circle) × I) := by
      intro q hq hqB
      rw [TopManifold.boundary_torus_prod_unitInterval] at hqB
      rcases hqB with h0 | h0 <;> rw [h0] at hq <;> norm_num at hq
    refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      have h1 := mem_Icc z.1.2
      exact absurd hz (hB _ ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    · rintro ⟨⟨z, rfl⟩, hq⟩
      have h1 := mem_Icc z.1.2
      have h2 := z.2.2
      exact absurd hq (hB _ ⟨by rw [hval]; linarith [h1.1, h2.1],
        by rw [hval]; linarith [h1.2, h2.2]⟩)

/-- The three levels are not connected. -/
theorem not_isConnected : ¬ IsConnected levels := fun hc => by
  have h := height_eq_of_isPreconnected hc.isPreconnected continuous_id.continuousOn (fun _ => id)
    (x := (((1 : Circle), (1 : Circle)), ⟨1 / 4, by norm_num, by norm_num⟩))
    (y := (((1 : Circle), (1 : Circle)), ⟨1 / 2, by norm_num, by norm_num⟩))
    (Or.inl rfl) (Or.inr (Or.inl rfl))
  norm_num [Subtype.ext_iff] at h

/-- The three levels satisfy the loop condition: the boundary circle of a compressing disc lies
on one level, onto which the thickened torus retracts. -/
theorem isLoopIncompressible : IsLoopIncompressible levels := by
  have hcontr : IsLoopContractible levels := by
    intro d hd hS
    have hmem : ∀ z : Metric.closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → d z ∈ levels := fun z hz => by
      have : z ∈ d ⁻¹' levels := by rw [hS]; exact hz
      exact this
    have hone : ‖(((⟨1, by simp⟩ : Metric.closedBall (0 : ℂ) 1)) : ℂ)‖ = 1 := by simp
    have := hd.continuous
    refine ⟨fun z => ((d z).1, (d ⟨1, by simp⟩).2), by fun_prop, ?_, fun z hz => ?_⟩
    · rintro _ ⟨z, rfl⟩
      exact hmem _ hone
    · exact Prod.ext rfl (height_eq_of_isPreconnected isPreconnected_unitCircle_closedBall
        hd.continuous.continuousOn hmem hone hz)
  let f : (Circle × Circle) ⊕ ((Circle × Circle) ⊕ (Circle × Circle)) → levels :=
    Sum.elim (fun q => ⟨(q, ⟨1 / 4, by norm_num, by norm_num⟩), Or.inl rfl⟩)
      (Sum.elim (fun q => ⟨(q, ⟨1 / 2, by norm_num, by norm_num⟩), Or.inr (Or.inl rfl)⟩)
        (fun q => ⟨(q, ⟨3 / 4, by norm_num, by norm_num⟩), Or.inr (Or.inr rfl)⟩))
  have hbij : Function.Bijective f := by
    constructor
    · rintro (a | a | a) (b | b | b) h <;> simp [f, Subtype.ext_iff, Prod.ext_iff] at h ⊢ <;>
        first | exact h | norm_num at h
    · rintro ⟨⟨a, s⟩, hs | hs | hs⟩
      · exact ⟨Sum.inl a, Subtype.ext (Prod.ext rfl (Subtype.ext hs.symm))⟩
      · exact ⟨Sum.inr (Sum.inl a), Subtype.ext (Prod.ext rfl (Subtype.ext hs.symm))⟩
      · exact ⟨Sum.inr (Sum.inr a), Subtype.ext (Prod.ext rfl (Subtype.ext hs.symm))⟩
  have hf : Continuous (Equiv.ofBijective f hbij) :=
    Continuous.sumElim (Continuous.subtype_mk (by fun_prop) _)
      (Continuous.sumElim (Continuous.subtype_mk (by fun_prop) _)
        (Continuous.subtype_mk (by fun_prop) _))
  exact hcontr.isLoopIncompressible fun _ hC =>
    hC.boundsDisk_of_homeomorph hf.homeoOfEquivCompactToT2.symm fun _ hD =>
      hD.boundsDisk_sum (fun _ h => h.boundsDisk_torus)
        (fun _ h => h.boundsDisk_sum (fun _ h => h.boundsDisk_torus) fun _ h => h.boundsDisk_torus)

/-- The three levels, taken together, are incompressible: the loop condition holds, and each
component is a torus. -/
theorem isIncompressible : IsIncompressible levels := by
  have hM : TopManifold.IsTopologicalManifold 3 ((Circle × Circle) × I) :=
    TopManifold.isTopologicalManifold_torus.prod_one
      TopManifold.isTopologicalManifold_unitInterval
  refine isIncompressible_of_forall_component_torus
    (IsSurfaceIn.of_isProperSubmanifold hM isProperSubmanifold)
    ⟨(((1 : Circle), (1 : Circle)), ⟨1 / 2, by norm_num, by norm_num⟩), Or.inr (Or.inl rfl)⟩
    (fun p hp => ?_) isLoopIncompressible
  have hC : connectedComponentIn levels p = {q | q.2 = p.2} := by
    refine subset_antisymm (fun q hq => height_eq_of_isPreconnected
      isPreconnected_connectedComponentIn continuous_id.continuousOn
      (connectedComponentIn_subset _ _) hq (mem_connectedComponentIn hp)) ?_
    have himg : {q : (Circle × Circle) × I | q.2 = p.2} =
        range fun a : Circle × Circle => (a, p.2) :=
      Set.ext fun q => ⟨fun h => ⟨q.1, Prod.ext rfl (h : q.2 = p.2).symm⟩,
        by rintro ⟨a, rfl⟩; rfl⟩
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    refine IsPreconnected.subset_connectedComponentIn ?_ rfl fun q (hq : q.2 = p.2) => ?_
    · rw [himg]
      exact isPreconnected_range (by fun_prop)
    · change (q.2 : ℝ) = 1 / 4 ∨ (q.2 : ℝ) = 1 / 2 ∨ (q.2 : ℝ) = 3 / 4
      rw [hq]
      exact hp
  rw [hC]
  exact ⟨LevelTorus.levelHomeomorph p.2⟩

end Manifold3.ParallelLevels
