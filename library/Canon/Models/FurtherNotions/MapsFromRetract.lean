/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FoundationalLemmas.FixedPoints.Component
import Canon.Lemmas.FoundationalLemmas.FixedPoints.SlicePairs

/-!
# Maps from a compact neighbourhood retract

Let `K` be a compact Euclidean neighbourhood retract, such as a compact manifold.  A weak homotopy
equivalence `X → Y` is bijective on the homotopy groups of the spaces of maps `K → X` and `K → Y`.
For a map that is bijective on the homotopy groups at one base point, this holds at the constant
maps.

## Main results

* `FurtherNotions.bijective_onMaps`
* `FurtherNotions.bijective_onMaps_onHomotopyGroup`
-/

open Set Topology Function RealAlgebraic FoundationalLemmas.FixedPoints
open scoped unitInterval

noncomputable section

namespace FurtherNotions

universe u v

variable {K : Type v} [TopologicalSpace K]

/-- Coordinates of a Euclidean neighbourhood retract. -/
theorem exists_coordinates (hK : IsEuclideanNeighborhoodRetract K) :
    ∃ (d : ℕ) (φ : K → Fin d → ℝ), Continuous φ ∧ Injective φ ∧ IsNbhdRetract (range φ) := by
  obtain ⟨d, e, he, U, hU, heU, r, hr, hrm, hrid⟩ := hK
  have h1 := PiLp.continuous_toLp 2 fun _ : Fin d => ℝ
  have h2 := PiLp.continuous_ofLp 2 fun _ : Fin d => ℝ
  refine ⟨d, fun x => (e x).ofLp, h2.comp he.continuous,
    (WithLp.ofLp_injective 2).comp he.injective, WithLp.toLp 2 ⁻¹' U, hU.preimage h1, ?_,
    fun v => (r (WithLp.toLp 2 v)).ofLp,
    h2.comp_continuousOn (hr.comp h1.continuousOn fun v hv => hv), fun v hv => ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact heU (mem_range_self x)
  · obtain ⟨x, hx⟩ := hrm hv
    exact ⟨x, congrArg WithLp.ofLp hx⟩
  · rintro _ ⟨x, rfl⟩
    exact congrArg WithLp.ofLp (hrid _ (mem_range_self x))

variable [CompactSpace K]

/-- A weak homotopy equivalence lifts against the product of a cube with a compact Euclidean
neighbourhood retract, relative to the boundary of the cube. -/
theorem liftsUpToHomotopy_cube_prod {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (hK : IsEuclideanNeighborhoodRetract K) (k : ℕ) :
    LiftsUpToHomotopy f ((Fin k → I) × K) {p | p.1 ∈ Cube.boundary (Fin k)} := by
  obtain ⟨d, φ, hφ, hinj, hr⟩ := exists_coordinates hK
  let Q : Set (Fin k → ℝ) := {x | ∀ i, x i ∈ Icc (0 : ℝ) 1}
  let dQ : Set (Fin k → ℝ) := {x | (∀ i, x i ∈ Icc (0 : ℝ) 1) ∧ ∃ i, x i = 0 ∨ x i = 1}
  let B : Set (Fin k ⊕ Fin d → ℝ) := sumSet Q (range φ)
  let A : Set (Fin k ⊕ Fin d → ℝ) := sumSet dQ (range φ)
  have hdQc : IsClosed dQ := by
    rw [show dQ = (⋂ i, {x | x i ∈ Icc (0 : ℝ) 1}) ∩ ⋃ i, {x | x i = 0 ∨ x i = 1} by
      ext; simp [dQ]]
    exact (isClosed_iInter fun i => isClosed_Icc.preimage (continuous_apply i)).inter
      (isClosed_iUnion_of_finite fun i =>
        (isClosed_eq (continuous_apply i) continuous_const).union
          (isClosed_eq (continuous_apply i) continuous_const))
  let e₀ : (Fin k → I) × K → B := fun p =>
    ⟨Sum.elim (fun i => (p.1 i : ℝ)) (φ p.2), ⟨fun i => (p.1 i).2, mem_range_self p.2⟩⟩
  have he₀ : Continuous e₀ := by
    refine Continuous.subtype_mk (continuous_pi fun j => ?_) _
    cases j with
    | inl i => exact continuous_subtype_val.comp ((continuous_apply i).comp continuous_fst)
    | inr i => exact (continuous_apply i).comp (hφ.comp continuous_snd)
  have hbij : Bijective e₀ := by
    refine ⟨fun p q h => ?_, fun ⟨z, hz, x, hzx⟩ => ?_⟩
    · have h' := congrArg Subtype.val h
      exact Prod.ext (funext fun i => Subtype.ext (congrFun h' (Sum.inl i)))
        (hinj (funext fun i => congrFun h' (Sum.inr i)))
    · exact ⟨(fun i => ⟨z (Sum.inl i), hz i⟩, x), Subtype.ext (funext fun j => by
        cases j with
        | inl i => rfl
        | inr i => exact congrFun hzx i)⟩
  let e : (Fin k → I) × K ≃ₜ B := he₀.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ hbij)
  have hBc : IsCompact B := by
    rw [isCompact_iff_compactSpace]
    exact e.compactSpace
  refine LiftsUpToHomotopy.of_homeomorph e (fun p => ?_) (liftsUpToHomotopy_of_isNbhdRetract hf hBc
    (A := A) (isClosed_sumSet hdQc (isCompact_range hφ).isClosed) (fun z hz => ⟨hz.1.1, hz.2⟩)
    (isNbhdRetract_sumSet (isNbhdRetract_unitCube k) hr)
    (isNbhdRetract_sumSet (isNbhdRetract_cubeBoundary k) hr))
  show p.1 ∈ Cube.boundary (Fin k) ↔ (e₀ p).1 ∈ A
  simp only [A, sumSet, mem_ofPred_eq, e₀, Sum.elim_comp_inl, Sum.elim_comp_inr]
  exact ⟨fun ⟨i, hi⟩ => ⟨⟨fun j => (p.1 j).2, i, hi.imp (congrArg Subtype.val)
    (congrArg Subtype.val)⟩, mem_range_self p.2⟩,
    fun ⟨⟨_, i, hi⟩, _⟩ => ⟨i, hi.imp Subtype.ext Subtype.ext⟩⟩

/-- A map that lifts maps of cubes relative to their boundaries up to homotopy is bijective on
homotopy groups. -/
theorem bijective_onHomotopyGroup_of_lifts {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] {f : C(X, Y)}
    (h : ∀ (n : ℕ) (a : C(Cube.boundary (Fin n), X)) (b : C(Fin n → I, Y)),
      (∀ z, f (a z) = b z) → ∃ c : C(Fin n → I, X), (∀ z : Cube.boundary (Fin n), c z = a z) ∧
        (f.comp c).HomotopicRel b (Cube.boundary (Fin n))) (m : ℕ) (x : X) :
    Bijective (f.onHomotopyGroup (Fin m) x) := by
  classical
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn' with
    | h p =>
      induction b using Quotient.inductionOn' with
      | h q =>
        intro hab
        obtain ⟨H⟩ := Quotient.exact hab
        have htail : Continuous fun z : Fin (m + 1) → I => Fin.tail z :=
          continuous_pi fun i => continuous_apply _
        -- the boundary of `I × Iᵐ`
        have hbd : ∀ z ∈ Cube.boundary (Fin (m + 1)), z 0 ≠ 0 →
            z 0 = 1 ∨ Fin.tail z ∈ Cube.boundary (Fin m) := by
          rintro z ⟨i, hi⟩ h0
          induction i using Fin.cases with
          | zero => exact Or.inl (hi.resolve_left h0)
          | succ j => exact Or.inr ⟨j, hi⟩
        let S : Set (Cube.boundary (Fin (m + 1))) := {z | z.1 0 = 0}
        let T : Set (Cube.boundary (Fin (m + 1))) :=
          {z | z.1 0 = 1 ∨ Fin.tail z.1 ∈ Cube.boundary (Fin m)}
        let a : Cube.boundary (Fin (m + 1)) → X := fun z =>
          if z.1 0 = 0 then p (Fin.tail z.1) else q (Fin.tail z.1)
        have haS : ∀ z ∈ S, a z = p (Fin.tail z.1) := fun z hz => if_pos hz
        have haT : ∀ z ∈ T, a z = q (Fin.tail z.1) := fun z hz => by
          by_cases h0 : z.1 0 = 0
          · have hz := hz.resolve_left fun h1 => zero_ne_one (h0.symm.trans h1)
            exact (haS z h0).trans ((p.2 _ hz).trans (q.2 _ hz).symm)
          · exact if_neg h0
        have hc0 : Continuous fun z : Cube.boundary (Fin (m + 1)) => z.1 0 :=
          (continuous_apply 0).comp continuous_subtype_val
        have hct : Continuous fun z : Cube.boundary (Fin (m + 1)) => Fin.tail z.1 :=
          htail.comp continuous_subtype_val
        have ha : Continuous a := by
          have hST : S ∪ T = univ :=
            eq_univ_of_forall fun z => or_iff_not_imp_left.2 (hbd z.1 z.2)
          rw [← continuousOn_univ, ← hST]
          exact ((p.1.continuous.comp hct).continuousOn.congr haS).union_of_isClosed
            ((q.1.continuous.comp hct).continuousOn.congr haT) (isClosed_eq hc0 continuous_const)
            ((isClosed_eq hc0 continuous_const).union
              ((DeltaGeneratedQuillen.isClosed_boundary m).preimage hct))
        have haH (z : Cube.boundary (Fin (m + 1))) : f (a z) = H (z.1 0, Fin.tail z.1) := by
          by_cases h0 : z.1 0 = 0
          · rw [haS z h0, h0]
            exact (H.apply_zero _).symm
          · rcases hbd z.1 z.2 h0 with h1 | ht
            · rw [haT z (Or.inl h1), h1]
              exact (H.apply_one _).symm
            · rw [haT z (Or.inr ht)]
              exact (congrArg f ((q.2 _ ht).trans (p.2 _ ht).symm)).trans (H.eq_fst _ ht).symm
        obtain ⟨c, hc, -⟩ := h (m + 1) ⟨a, ha⟩
          ⟨fun z => H (z 0, Fin.tail z), H.continuous.comp ((continuous_apply 0).prodMk htail)⟩ haH
        exact Quotient.sound
          ⟨{ toFun := fun w => c (Fin.cons w.1 w.2)
             continuous_toFun := c.continuous.comp
              (Continuous.finCons (A := fun _ => I) continuous_fst continuous_snd)
             map_zero_left := fun s => (hc ⟨_, 0, Or.inl rfl⟩).trans (haS _ rfl)
             map_one_left := fun s => (hc ⟨_, 0, Or.inr rfl⟩).trans (haT _ (Or.inl rfl))
             prop' := fun t s hs => by
              let z : Cube.boundary (Fin (m + 1)) := ⟨Fin.cons t s, hs.choose.succ, hs.choose_spec⟩
              exact (hc z).trans ((haT z (Or.inr hs)).trans ((q.2 s hs).trans (p.2 s hs).symm)) }⟩
  · induction b using Quotient.inductionOn' with
    | h q =>
      obtain ⟨c, hc, hH⟩ := h m (ContinuousMap.const _ x) q.1 fun z => (q.2 z z.2).symm
      exact ⟨Quotient.mk' ⟨c, fun s hs => hc ⟨s, hs⟩⟩, Quotient.sound hH⟩

/-- Composition with a continuous map, as a map of spaces of maps. -/
def onMaps (K : Type v) [TopologicalSpace K] {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) : C(C(K, X), C(K, Y)) :=
  ⟨fun g => f.comp g, ContinuousMap.continuous_postcomp f⟩

/-- A compact Euclidean neighbourhood retract is locally compact. -/
theorem locallyCompactSpace_of_retract (hK : IsEuclideanNeighborhoodRetract K) :
    LocallyCompactSpace K := by
  obtain ⟨d, e, he, -⟩ := hK
  have := he.t2Space
  infer_instance

section

variable {K X Y : Type} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace X]
  [TopologicalSpace Y] (hK : IsEuclideanNeighborhoodRetract K)

include hK

/-- **A weak homotopy equivalence is bijective on the homotopy groups of the spaces of maps** from a
compact Euclidean neighbourhood retract. -/
theorem bijective_onMaps {f : C(X, Y)} (hf : f.IsWeakHomotopyEquiv) (m : ℕ) (g : C(K, X)) :
    Bijective ((onMaps K f).onHomotopyGroup (Fin m) g) := by
  have := locallyCompactSpace_of_retract hK
  refine bijective_onHomotopyGroup_of_lifts (fun n a b hab => ?_) m g
  let a' : C({p : (Fin n → I) × K | p.1 ∈ Cube.boundary (Fin n)}, X) :=
    ⟨fun p => a ⟨p.1.1, p.2⟩ p.1.2, (a.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).eval
        (continuous_snd.comp continuous_subtype_val)⟩
  obtain ⟨c, Γ, hc, hΓ0, hΓ1, hΓ⟩ := liftsUpToHomotopy_cube_prod hf hK n a' b.uncurry
    (b.uncurry.comp ⟨fun q => q.1.1, by fun_prop⟩)
    (fun z => (congrArg (fun g : C(K, Y) => g z.1.2) (hab ⟨z.1.1, z.2⟩)).symm) fun z => rfl
  exact ⟨c.curry, fun z => ContinuousMap.ext fun w => hc ⟨(z.1, w), z.2⟩, ⟨{
    toContinuousMap := (Γ.comp ⟨fun q : (I × (Fin n → I)) × K => ((q.1.2, q.2), q.1.1),
      by fun_prop⟩).curry
    map_zero_left := fun y => ContinuousMap.ext fun w => hΓ0 (y, w)
    map_one_left := fun y => ContinuousMap.ext fun w => hΓ1 (y, w)
    prop' := fun t y hy => ContinuousMap.ext fun w => (hΓ ⟨(y, w), hy⟩ t).trans
      ((congrArg (fun g : C(K, Y) => g w) (hab ⟨y, hy⟩)).symm.trans
        (congrArg f (hc ⟨(y, w), hy⟩).symm)) }⟩⟩

omit [CompactSpace K] hK in
/-- Maps to the path component of a point are bijective on the homotopy groups of positive degree at
the constant map. -/
theorem bijective_onMaps_componentIncl (x₀ : X) (m : ℕ) [Nonempty (Fin m)] :
    Bijective ((onMaps K (componentIncl x₀)).onHomotopyGroup (Fin m)
      (ContinuousMap.const K ⟨x₀, mem_pathComponent_self x₀⟩)) := by
  have hI : PathConnectedSpace I := isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, unitInterval.zero_mem⟩)
  have hbd : (0 : Fin m → I) ∈ Cube.boundary (Fin m) := ⟨Classical.arbitrary _, Or.inl rfl⟩
  have key : ∀ {P : Type} [TopologicalSpace P] [PathConnectedSpace P] (g : C(P, C(K, X))) (p₀ : P),
      g p₀ = ContinuousMap.const K x₀ →
      ∃ g' : C(P, C(K, pathComponent x₀)), ∀ p w, ((g' p) w).1 = g p w := fun {P} _ _ g p₀ h => by
    have hg : ∀ p w, g p w ∈ pathComponent x₀ := fun p w => by
      have h1 : Continuous fun p => g p w := (continuous_eval_const w).comp g.continuous
      have h2 := (PathConnectedSpace.joined p₀ p).map h1
      rwa [h] at h2
    refine ⟨⟨fun p => ⟨fun w => ⟨g p w, hg p w⟩, (g p).continuous.subtype_mk _⟩, ?_⟩,
      fun p w => rfl⟩
    rw [(ContinuousMap.isInducing_postcomp ⟨Subtype.val, continuous_subtype_val⟩
      IsInducing.subtypeVal).continuous_iff]
    exact g.continuous
  refine ⟨fun a b => ?_, fun b => ?_⟩
  · induction a using Quotient.inductionOn' with
    | h p =>
      induction b using Quotient.inductionOn' with
      | h q =>
        intro hab
        obtain ⟨H⟩ := Quotient.exact hab
        obtain ⟨H', hH'⟩ := key H.toContinuousMap (0, 0) ((H.apply_zero 0).trans
          (congrArg (onMaps K (componentIncl x₀)) (p.2 0 hbd)))
        exact Quotient.sound
          ⟨{ toContinuousMap := H'
             map_zero_left := fun t => ContinuousMap.ext fun w => Subtype.ext ((hH' _ w).trans
              (congrArg (fun g : C(K, X) => g w) (H.apply_zero t)))
             map_one_left := fun t => ContinuousMap.ext fun w => Subtype.ext ((hH' _ w).trans
              (congrArg (fun g : C(K, X) => g w) (H.apply_one t)))
             prop' := fun t s hs => ContinuousMap.ext fun w => Subtype.ext ((hH' _ w).trans
              (congrArg (fun g : C(K, X) => g w) (H.eq_fst t hs))) }⟩
  · induction b using Quotient.inductionOn' with
    | h q =>
      obtain ⟨q', hq'⟩ := key q.1 0 (q.2 0 hbd)
      exact ⟨Quotient.mk' ⟨q', fun t ht => ContinuousMap.ext fun w => Subtype.ext ((hq' t w).trans
        (congrArg (fun g : C(K, X) => g w) (q.2 t ht)))⟩, congrArg Quotient.mk'
          (GenLoop.ext _ _ fun t => ContinuousMap.ext fun w => hq' t w)⟩

/-- A map that is bijective on the homotopy groups of positive degree at a point `x₀` induces such a
map of the spaces of maps from a compact Euclidean neighbourhood retract, at the constant map. -/
theorem bijective_onMaps_onHomotopyGroup {f : C(X, Y)} {x₀ : X}
    (h : ∀ (m : ℕ) [Nonempty (Fin m)], Bijective (f.onHomotopyGroup (Fin m) x₀)) (m : ℕ)
    [Nonempty (Fin m)] :
    Bijective ((onMaps K f).onHomotopyGroup (Fin m) (ContinuousMap.const K x₀)) := by
  have h1 := bijective_onMaps hK (isWeakHomotopyEquiv_componentMap f x₀ h) m
    (ContinuousMap.const K ⟨x₀, mem_pathComponent_self x₀⟩)
  have h2 := bijective_onMaps_componentIncl (K := K) x₀ m
  have h3 := bijective_onMaps_componentIncl (K := K) (f x₀) m
  refine (Bijective.of_comp_iff _ h2).1 ?_
  have e : (onMaps K f).onHomotopyGroup (Fin m) (ContinuousMap.const K x₀) ∘
      (onMaps K (componentIncl x₀)).onHomotopyGroup (Fin m)
        (ContinuousMap.const K ⟨x₀, mem_pathComponent_self x₀⟩) =
      (onMaps K (componentIncl (f x₀))).onHomotopyGroup (Fin m)
        (ContinuousMap.const K ⟨f x₀, mem_pathComponent_self (f x₀)⟩) ∘
      (onMaps K (componentMap f x₀)).onHomotopyGroup (Fin m)
        (ContinuousMap.const K ⟨x₀, mem_pathComponent_self x₀⟩) := by
    funext a
    induction a using Quotient.inductionOn' with
    | h p => rfl
  exact e ▸ h3.comp h1

end

end FurtherNotions
