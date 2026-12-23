/-
Finitely many straight simplices with smeared weights.
-/
import Canon.Manifold3.GromovNorm.Proofs.LocalClass.Cone
import Canon.Manifold3.GromovNorm.Proofs.Smearing.CutVolume
import Canon.Manifold3.GromovNorm.Proofs.Smearing.Snap
import Canon.Manifold3.GromovNorm.Proofs.Straighten.Volume
import Canon.Lemmas.SingularHomology.Subdivision

/-!
# The smeared simplices that meet a compact set

The translates of a fixed simplex, with vertices snapped to orbit points, give up to the group
only finitely many straight simplices that meet the translates of a compact set `C`.  Their
smeared weights are small in total, cancel on every face that meets the translates of `C`, and
give a set inside these translates twice its share of the volume of the fixed simplex.

Route: Thurston's smearing; the simplices that miss the compact core are left out.

## Main results

* `Manifold3.GromovThurston.exists_smeared_tuples`: the finitely many simplices and weights.
-/

noncomputable section

open MeasureTheory Measure Set Function
open scoped MatrixGroups

namespace Manifold3.GromovThurston

open Canon Canon.UpperHalfSpace3 SingularSubdivision Manifold3.Straighten
open Hyperbolic.UpperHalfSpace (toOther)

attribute [local instance] borelSpecialLinear

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {X : Type*} [TopologicalSpace X]
  {D : Set UpperHalfSpace3} {n : ℕ}

/-- The straight simplex on points of the second model. -/
def straightOther (v : Fin (n + 1) → UpperHalfSpace3) : C(Splx n, UpperHalfSpace3) :=
  (⟨toOther, toOther.continuous⟩ : C(Hyperbolic.UpperHalfSpace, UpperHalfSpace3)).comp
    (straightSimplex fun l => toOther.symm (v l))

/-- The values of a straight simplex in the second model. -/
theorem straightOther_apply (v : Fin (n + 1) → UpperHalfSpace3) (t : Splx n) :
    straightOther v t = toOther (straightPoint (fun l => toOther.symm (v l)) t) :=
  rfl

/-- A face of a straight simplex is the straight simplex on the other vertices. -/
theorem straightOther_comp_face (v : Fin (n + 2) → UpperHalfSpace3) (i : Fin (n + 2)) :
    (straightOther v).comp (face n i) = straightOther (v ∘ i.succAbove) :=
  ContinuousMap.ext fun t => congrArg toOther (straightPoint_map i.succAbove _ t)

/-- Straight simplices of the second model commute with the isometries. -/
theorem straightOther_isometryEquiv (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
    (v : Fin (n + 1) → UpperHalfSpace3) (t : Splx n) :
    straightOther (fun l => γ (v l)) t = γ (straightOther v t) := by
  obtain ⟨f, rfl⟩ := Hyperbolic.isometryGroupEquiv.surjective γ
  have h : ∀ q, Hyperbolic.isometryGroupEquiv f q = toOther (f (toOther.symm q)) := fun q => by
    conv_lhs => rw [← toOther.apply_symm_apply q]
    exact Hyperbolic.isometryGroupEquiv_apply f _
  simp only [straightOther_apply, h, IsometryEquiv.symm_apply_apply, straightPoint_isometryEquiv]

/-- A straight simplex stays in a ball around one vertex that contains the others. -/
theorem dist_straightOther_le (v : Fin (n + 1) → UpperHalfSpace3) {R : ℝ}
    (hR : ∀ l, dist (v l) (v 0) ≤ R) (t : Splx n) : dist (straightOther v t) (v 0) ≤ R := by
  have h : straightPoint (fun l => toOther.symm (v l)) t ∈
      Metric.closedBall (toOther.symm (v 0)) R :=
    isStraightConvex_closedBall _ R _ (fun l => by
      rw [Metric.mem_closedBall, toOther.symm.dist_eq]
      exact hR l) t
  rw [Metric.mem_closedBall, ← toOther.dist_eq, IsometryEquiv.apply_symm_apply] at h
  exact h

/-- A point counted by four vertices lies on their straight simplex. -/
theorem exists_straightOther_eq {v : Fin 4 → UpperHalfSpace3} {p : UpperHalfSpace3}
    (h : coneSign (fun l => lorentzPoint (v l)) (lorentzPoint p) ≠ 0) :
    ∃ t, straightOther v t = p := by
  obtain ⟨e, -, he⟩ := exists_coneSign_lorentzPoint
  have h' := he (fun l => toOther.symm (v l)) (toOther.symm p)
  simp only [IsometryEquiv.apply_symm_apply] at h'
  obtain ⟨t, ht⟩ := mem_range_of_orientSign_ne_zero
    fun h0 => h (by rw [h', h0, mul_zero])
  exact ⟨t, (congrArg toOther ht).trans (toOther.apply_symm_apply p)⟩

/-- A map of the simplex meets the translates of a set. -/
def MeetsOrbit (Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)) (C : Set UpperHalfSpace3)
    (σ : C(Splx n, UpperHalfSpace3)) : Prop :=
  ∃ t, ∃ γ ∈ Γ, γ (σ t) ∈ C

/-- Configurations are moved by the group to representatives of their orbits. -/
theorem exists_canonical_configuration (hU : IsUniformizingGroup Γ X) :
    ∃ canon : (Fin (n + 1) → UpperHalfSpace3) → Fin (n + 1) → UpperHalfSpace3,
      (∀ γ ∈ Γ, ∀ u, canon (fun l => γ (u l)) = canon u) ∧
      ∀ u, ∃ γ ∈ Γ, canon u = fun l => γ (u l) := by
  obtain ⟨D₀, -, hD₀⟩ := hU.exists_measurableSet_existsUnique
  choose shift hshiftD hshift using hD₀
  refine ⟨fun u l => shift (u 0) • u l, fun γ hγ u => ?_,
    fun u => ⟨(shift (u 0)).1, (shift (u 0)).2, rfl⟩⟩
  have h : shift (γ (u 0)) * ⟨γ, hγ⟩ = shift (u 0) := hshift _ _ (by
    show _ ∈ D₀
    rw [mul_smul]
    exact hshiftD (γ (u 0)))
  funext l
  show shift (γ (u 0)) • ((⟨γ, hγ⟩ : Γ) • u l) = shift (u 0) • u l
  rw [← mul_smul, h]

variable {s : UpperHalfSpace3 → UpperHalfSpace3}

/-- Every condition on snapped configurations defines a measurable set. -/
theorem IsSnap.measurableSet_setOf (hs : IsSnap Γ s) {k : ℕ}
    (P : (Fin k → UpperHalfSpace3) → Prop) :
    MeasurableSet {v : Fin k → UpperHalfSpace3 | P (s ∘ v)} := by
  have h : {v : Fin k → UpperHalfSpace3 | P (s ∘ v)} =
      (fun v => s ∘ v) ⁻¹' ({u | P u} ∩ univ.pi fun _ => range s) := by
    ext v
    simp [Set.mem_pi]
  rw [h]
  exact ((Set.countable_univ_pi fun _ => hs.countable_range).mono
    inter_subset_right).measurableSet.preimage
      (measurable_pi_lambda _ fun l => hs.measurable.comp (measurable_pi_apply l))

/-- Snapping commutes with the group on configurations. -/
theorem IsSnap.comp_isometryEquiv (hs : IsSnap Γ s) {γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3}
    (hγ : γ ∈ Γ) {k : ℕ} (v : Fin k → UpperHalfSpace3) :
    (s ∘ fun l => γ (v l)) = fun l => γ ((s ∘ v) l) :=
  funext fun l => hs.equivariant γ hγ (v l)

/-- Up to the group, only finitely many of the snapped configurations of small spread give straight
simplices that meet the translates of a compact set. -/
theorem IsSnap.finite_image_meetsOrbit (hs : IsSnap Γ s) {C : Set UpperHalfSpace3}
    (hC : IsCompact C) {canon : (Fin (n + 1) → UpperHalfSpace3) → Fin (n + 1) → UpperHalfSpace3}
    (hinv : ∀ γ ∈ Γ, ∀ u, canon (fun l => γ (u l)) = canon u)
    (hcanon : ∀ u, ∃ γ ∈ Γ, canon u = fun l => γ (u l)) (d : ℝ) :
    {v | ∃ z, (∀ l, dist (z l) (z 0) ≤ d) ∧ canon (s ∘ z) = v ∧
      MeetsOrbit Γ C (straightOther v)}.Finite := by
  refine ((Set.Finite.pi' fun _ => hs.finite_image _
    (hC.cthickening (r := 2 * d + 3))).image canon).subset ?_
  rintro v ⟨z, hz, rfl, t, γ, hγ, hmem⟩
  obtain ⟨ε, hε, he⟩ := hcanon (s ∘ z)
  rw [he, straightOther_isometryEquiv] at hmem
  refine ⟨fun l => (γ * ε) (s (z l)), fun l => ?_, hinv _ (mul_mem hγ hε) (s ∘ z)⟩
  refine ⟨(γ * ε) (z l), ?_, hs.equivariant _ (mul_mem hγ hε) (z l)⟩
  refine Metric.mem_cthickening_of_dist_le ((γ * ε) (z l)) _ _ _ hmem ?_
  rw [show dist ((γ * ε) (z l)) (γ (ε (straightOther (s ∘ z) t))) =
    dist (z l) (straightOther (s ∘ z) t) from (γ * ε).dist_eq _ _]
  have hsz : ∀ j, dist ((s ∘ z) j) ((s ∘ z) 0) ≤ d + 2 := fun j =>
    calc dist (s (z j)) (s (z 0))
        ≤ dist (s (z j)) (z j) + dist (z j) (z 0) + dist (z 0) (s (z 0)) := dist_triangle4 ..
      _ ≤ 1 + d + 1 := by
        rw [dist_comm (z 0)]
        exact add_le_add (add_le_add (hs.dist_le _) (hz j)) (hs.dist_le _)
      _ = d + 2 := by ring
  calc dist (z l) (straightOther (s ∘ z) t)
      ≤ dist (z l) (z 0) + dist (z 0) (s (z 0)) + dist (s (z 0)) (straightOther (s ∘ z) t) :=
        dist_triangle4 ..
    _ ≤ d + 1 + (d + 2) := by
        rw [dist_comm (z 0) (s (z 0)), dist_comm (s (z 0)) (straightOther (s ∘ z) t)]
        exact add_le_add (add_le_add (hz l) (hs.dist_le _)) (dist_straightOther_le _ hsz t)
    _ = _ := by ring

/-- Finitely many straight simplices with weights of small total, cancelling on the faces that
meet the translates of a compact set, and filling sets inside these translates evenly. -/
theorem exists_smeared_tuples (hU : IsUniformizingGroup Γ X) (hD : IsSmearDomain Γ D)
    {C : Set UpperHalfSpace3} (hC : IsCompact C) (x : Fin 4 → UpperHalfSpace3) :
    ∃ (T : Finset (Fin 4 → UpperHalfSpace3)) (w : (Fin 4 → UpperHalfSpace3) → ℝ),
      ∑ v ∈ T, |w v| ≤ 2 * (haar : Measure SL(2, ℂ)).real (orbitWindow D) ∧
      (∀ {α : Type*} [DecidableEq α] (ψ : (Fin 3 → UpperHalfSpace3) → α),
        (∀ γ ∈ Γ, ∀ a, ψ (fun l => γ (a l)) = ψ a) → ∀ τ,
        (∀ a, ψ a = τ → MeetsOrbit Γ C (straightOther a)) → ∀ i : Fin 4,
          ∑ v ∈ T with ψ (v ∘ i.succAbove) = τ, w v = 0) ∧
      ∀ W, MeasurableSet W → (∀ γ ∈ Γ, ∀ p, γ p ∈ W ↔ p ∈ W) →
        (∀ p ∈ W, ∃ γ ∈ Γ, γ p ∈ C) →
        ∑ v ∈ T, cutVolume W v * w v =
          2 * (haar : Measure SL(2, ℂ)).real (orbitWindow (D ∩ W)) *
            straightVolume fun l => lorentzPoint (x l) := by
  classical
  obtain ⟨s, hs⟩ := exists_snap hU
  obtain ⟨canon, hinv, hcanon⟩ := exists_canonical_configuration (n := 3) hU
  set φ : (Fin 4 → UpperHalfSpace3) → (Fin 4 → UpperHalfSpace3) := fun v => canon (s ∘ v)
  have hφ : IsConfigMap Γ φ :=
    ⟨fun w => hs.measurableSet_setOf fun u => canon u = w, fun γ hγ v => by
      show canon _ = canon _
      rw [hs.comp_isometryEquiv hγ v, hinv γ hγ]⟩
  -- the values whose simplices meet the core
  set d : ℝ := ∑ l, dist (x l) (x 0)
  set V : Set (Fin 4 → UpperHalfSpace3) :=
    {v | ∃ z, (∀ l, dist (z l) (z 0) ≤ d) ∧ canon (s ∘ z) = v ∧ MeetsOrbit Γ C (straightOther v)}
  have hV : V.Finite := hs.finite_image_meetsOrbit hC hinv hcanon d
  have hspread : ∀ (g : SL(2, ℂ)), ∀ y ∈ ({x, mirror x} : Set (Fin 4 → UpperHalfSpace3)), ∀ l,
      dist (g • y l) (g • y 0) ≤ d := fun g y hy l => by
    have hd : dist (x l) (x 0) ≤ d := Finset.single_le_sum (f := fun j => dist (x j) (x 0))
      (fun _ _ => dist_nonneg) (Finset.mem_univ l)
    rw [dist_smul]
    rcases hy with rfl | rfl
    · exact hd
    · exact (conjugation.dist_eq _ _).le.trans hd
  refine ⟨hV.toFinset, fun v => smearWeight D φ x v, sum_abs_smearWeight_le hφ hD x _,
    fun ψ hψ τ hτ i => ?_, fun W hW hWΓ hWC => ?_⟩
  · rw [Finset.sum_filter]
    set h : (Fin 3 → UpperHalfSpace3) → ℝ := {a | ψ (s ∘ a) = τ}.indicator fun _ => 1
    have hh : IsConfigObservable Γ h :=
      isConfigObservable_indicator (hs.measurableSet_setOf fun a => ψ a = τ) fun γ hγ a => by
        show ψ _ = τ ↔ ψ _ = τ
        rw [hs.comp_isometryEquiv hγ a, hψ γ hγ]
    have hface : ∀ v, ψ (φ v ∘ i.succAbove) = ψ (s ∘ v ∘ i.succAbove) := fun v => by
      obtain ⟨γ, hγ, he⟩ := hcanon (s ∘ v)
      rw [show φ v = _ from he]
      exact hψ γ hγ (s ∘ v ∘ i.succAbove)
    set ν : (Fin 4 → UpperHalfSpace3) → ℝ := fun v => if ψ (v ∘ i.succAbove) = τ then 1 else 0
    have hsum := sum_smearWeight_mul hφ hD x hV.toFinset ν fun g y hy hnot => by
      refine if_neg fun hτ' => hnot (hV.mem_toFinset.2 ⟨_, hspread g y hy, rfl, ?_⟩)
      obtain ⟨t, γ, hγ, ht⟩ := hτ _ hτ'
      refine ⟨face 2 i t, γ, hγ, ?_⟩
      rwa [← ContinuousMap.comp_apply, straightOther_comp_face]
    have heq : ν ∘ φ = fun v => h (v ∘ i.succAbove) := funext fun v => by
      simp [ν, h, hface v, indicator_apply]
    rw [heq, oddAverage_comp_face hh hD] at hsum
    refine Eq.trans (Finset.sum_congr rfl fun v _ => ?_) hsum
    simp [ν]
  · have hobs := isConfigObservable_cutVolume hD.lift hWΓ
    rw [sum_smearWeight_mul hφ hD x hV.toFinset (cutVolume W) fun g y hy hnot => ?_]
    · rw [show cutVolume W ∘ φ = fun v => cutVolume W (s ∘ v) from funext fun v => by
        obtain ⟨γ, hγ, he⟩ := hcanon (s ∘ v)
        rw [Function.comp_apply, show φ v = _ from he]
        exact hobs.invariant γ hγ (s ∘ v)]
      exact oddAverage_cutVolume_comp hD hW hWΓ hs.measurable hs.equivariant x
    · refine setIntegral_eq_zero_of_forall_eq_zero fun p hp => ?_
      by_contra hne
      obtain ⟨t, ht⟩ := exists_straightOther_eq (fun h0 => hne (by rw [h0]; simp))
      obtain ⟨γ, hγ, hγp⟩ := hWC p hp
      exact hnot (hV.mem_toFinset.2 ⟨_, hspread g y hy, rfl, t, γ, hγ, ht ▸ hγp⟩)

end Manifold3.GromovThurston
