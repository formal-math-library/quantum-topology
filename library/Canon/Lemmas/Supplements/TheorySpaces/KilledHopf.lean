import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.Supplements.TheorySpaces.ConicPlane

/-!
# The Hopf map in the Thom spectrum of the lines of a symmetry type

For a symmetry type in dimension one with an element of order two over `-1`, as the group `O(1)`,
the first map of the stabilization sequence (8.1) of Freed–Hopkins takes an element of `π_1` other
than the identity, the class of the Hopf map, to the identity. In terms of manifolds, the circle
with its Lie framing bounds a Möbius band.

## Main results

* `Supplements.TheorySpaces.Conic.exists_ne_one_incl_eq_one`
-/

open StiefelThom Topology Matrix CategoryTheory SymmetryType
open scoped unitInterval

noncomputable section

namespace Supplements.TheorySpaces.Conic

open FurtherProofs.ReflectionComparison

/-- The coordinates of a vector of `ℝ² ⊕ ℝ`, the last one first. -/
def entry (x : Vec) : ℕ → ℝ
  | 0 => x (.inr 0)
  | 1 => x (.inl 0)
  | 2 => x (.inl 1)
  | _ => 0

/-- The coordinates are continuous. -/
theorem continuous_entry (i : ℕ) : Continuous fun x : Vec => entry x i := by
  match i with
  | 0 => exact continuous_apply _
  | 1 => exact continuous_apply _
  | 2 => exact continuous_apply _
  | _ + 3 => exact continuous_const

/-- The map of the sphere to the join of the group `{±1}`: the squares of the coordinates are the
weights, their signs the elements of the group. -/
def sphereJoin (x : UnitVec) : MilnorJoin.Point ℤˣ :=
  .mk (fun i => entry x.1 i ^ 2) (fun i => if entry x.1 i < 0 then -1 else 1)
    (fun i => sq_nonneg _)
    ((Set.finite_lt_nat 3).subset fun i hi => by
      match i with
      | 0 | 1 | 2 => norm_num
      | _ + 3 => exact absurd (zero_pow two_ne_zero) hi)
    (by
      rw [finsum_eq_sum_of_support_subset (s := Finset.range 3) _ fun i hi => by
        match i with
        | 0 | 1 | 2 => norm_num
        | _ + 3 => exact absurd (zero_pow two_ne_zero) hi]
      have h := x.2
      rw [dot_eq] at h
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, entry]
      linear_combination h)
    fun i h => if_neg (by rw [pow_eq_zero_iff two_ne_zero |>.1 h]; exact lt_irrefl _)

/-- The map to the join is continuous. -/
theorem continuous_sphereJoin : Continuous sphereJoin := by
  refine MilnorJoin.continuous_iff.2 fun i => ?_
  have h : Continuous fun x : UnitVec => entry x.1 i :=
    (continuous_entry i).comp continuous_subtype_val
  refine ⟨h.pow 2, fun x hx => ContinuousAt.continuousWithinAt ?_⟩
  have hx0 : entry x.1 i ≠ 0 := fun h0 => hx (by
    change entry x.1 i ^ 2 = 0
    rw [h0, zero_pow two_ne_zero])
  rcases lt_or_gt_of_ne hx0 with h0 | h0
  · exact (continuousAt_const (y := (-1 : ℤˣ))).congr
      ((h.continuousAt.eventually_lt continuousAt_const h0).mono fun y hy => (if_pos hy).symm)
  · exact (continuousAt_const (y := (1 : ℤˣ))).congr
      ((continuousAt_const.eventually_lt h.continuousAt h0).mono fun y hy =>
        (if_neg (not_lt.2 hy.le)).symm)

/-- The coordinates of the opposite vector. -/
theorem entry_neg (x : Vec) (i : ℕ) : entry (-x) i = -entry x i := by
  match i with
  | 0 | 1 | 2 => rfl
  | _ + 3 => exact neg_zero.symm

/-- Opposite vectors go to points that `-1` exchanges. -/
theorem sphereJoin_neg {x y : UnitVec} (h : x.1 = -y.1) :
    sphereJoin x = (-1 : ℤˣ) • sphereJoin y := by
  have h' (i) : entry x.1 i = -entry y.1 i := by rw [h, entry_neg]
  refine MilnorJoin.Point.ext (funext fun i => ?_) (funext fun i => ?_)
  · change entry x.1 i ^ 2 = entry y.1 i ^ 2
    rw [h', neg_sq]
  · by_cases h0 : entry y.1 i = 0
    · rw [MilnorJoin.smul_coord, if_pos (by
        change entry y.1 i ^ 2 = 0
        rw [h0, zero_pow two_ne_zero])]
      change (if entry x.1 i < 0 then (-1 : ℤˣ) else 1) = 1
      rw [h', h0, neg_zero, if_neg (lt_irrefl _)]
    · rw [MilnorJoin.smul_coord_of_ne (x := sphereJoin y) (i := i) (pow_ne_zero 2 h0)]
      change (if entry x.1 i < 0 then (-1 : ℤˣ) else 1) =
        -1 * if entry y.1 i < 0 then (-1 : ℤˣ) else 1
      rw [h']
      rcases lt_or_gt_of_ne h0 with h1 | h1
      · rw [if_neg (by linarith), if_pos h1]
        rfl
      · rw [if_pos (by linarith), if_neg (by linarith)]
        rfl

/-- The last coordinate vector goes to the vertex. -/
theorem sphereJoin_last (h : vec 0 0 1 ⬝ᵥ vec 0 0 1 = 1) :
    sphereJoin ⟨vec 0 0 1, h⟩ = MilnorJoin.vertex 1 := by
  refine MilnorJoin.Point.ext (funext fun i => ?_) (funext fun i => ?_)
  · change entry (vec 0 0 1) i ^ 2 = Pi.single (M := fun _ => ℝ) 0 1 i
    match i with
    | 0 => simp [entry, vec]
    | 1 | 2 => simp [entry, vec]
    | i + 3 => simp [entry]
  · change (if entry (vec 0 0 1) i < 0 then (-1 : ℤˣ) else 1) =
      Pi.mulSingle (M := fun _ => ℤˣ) 0 1 i
    rw [Pi.mulSingle_one, if_neg]
    · rfl
    · match i with
      | 0 => simp [entry, vec]
      | 1 | 2 => simp [entry, vec]
      | i + 3 => simp [entry]

/-- A homomorphism takes the vertex to the vertex. -/
theorem mapFun_vertex {G G' : Type} [Group G] [Group G'] (φ : G →* G') :
    MilnorJoin.mapFun φ (MilnorJoin.vertex 1) = MilnorJoin.vertex 1 := by
  refine MilnorJoin.Point.ext rfl (funext fun i => ?_)
  change φ (Pi.mulSingle (M := fun _ => G) 0 1 i) = Pi.mulSingle (M := fun _ => G') 0 1 i
  rw [Pi.mulSingle_one, Pi.mulSingle_one]
  exact map_one φ

/-- The homomorphism of an element of order two. -/
def involution {G : Type} [Group G] {g : G} (hg : g * g = 1) : ℤˣ →* G where
  toFun s := if s = 1 then 1 else g
  map_one' := if_pos rfl
  map_mul' s t := by
    rcases Int.units_eq_one_or s with rfl | rfl <;> rcases Int.units_eq_one_or t with rfl | rfl <;>
      simp [show (-1 : ℤˣ) ≠ 1 by decide, hg]

/-- The value at `-1`. -/
theorem involution_neg_one {G : Type} [Group G] {g : G} (hg : g * g = 1) :
    involution hg (-1) = g := by
  change (if (-1 : ℤˣ) = 1 then 1 else g) = g
  exact if_neg (by decide)

section Killed

variable {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (0 + 1) H}
  {T : S.Stabilization}

variable (T) in
/-- The map of Thom spectra from a point to `Σ⁰ MTH_0`. -/
def pointInclusion : pointThom ⟶ T.lowerSpectrum 0 :=
  spectrumMap (φ := (1 : Unit →* T.lowerGroup 0))
    (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0))
    (f := fun _ => MilnorJoin.vertex 1) (fun _ _ => (one_smul _ _).symm) continuous_const true

/-- The map from a point is injective on homotopy groups. -/
theorem injective_pointInclusion (n : ℤ) :
    Function.Injective ((pointInclusion T).homotopyGroupMap n) := by
  let g : T.lowerSpectrum 0 ⟶ pointThom :=
    spectrumMap (φ := (1 : T.lowerGroup 0 →* Unit))
      (fun _ => Subtype.ext (Matrix.ext fun i => i.elim0)) (f := fun _ => ()) (fun _ _ => rfl)
      continuous_const true
  have hig : pointInclusion T ≫ g = 𝟙 _ := by
    refine SequentialSpectrum.hom_ext fun q z => ?_
    induction z using Quotient.inductionOn with
    | _ a => rcases a with x | u <;> rfl
  refine Function.LeftInverse.injective (g := g.homotopyGroupMap n) fun z => ?_
  rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp, hig]
  exact SequentialSpectrum.Hom.homotopyGroupMap_id n z

/-- **The Hopf map dies in `Σ MTH_1`** if the group contains an element of order two over `-1`. -/
theorem exists_ne_one_incl_eq_one (L : T.ReflectionLift) {g : T.extendedGroup 0}
    (hg₁ : (T.extendedHom 0 g).1 = 1)
    (hg₂ : ((T.extendedHom 0 g).2 : Matrix (Fin 1) (Fin 1) ℝ) = -1) (hgg : g * g = 1) :
    ∃ t : (L.span 0).boundary.toSequentialSpectrum.homotopyGroup 1, t ≠ 1 ∧
      (L.span 0).incl.hom.homotopyGroupMap 1 t = 1 := by
  let η := pointThom.homotopyGroupOf 1 0 (Quotient.mk _ hopfLoop)
  let ψ : ℤˣ →* T.extendedGroup 1 := (T.extendedEmbedding 0).toMonoidHom.comp (involution hgg)
  let P := ReflectionJoin (sign (T.extendedRep 0)) (T.extendedEmbedding 0).toMonoidHom
  let e : C(UnitVec, P) := ⟨fun x => (MilnorJoin.mapFun ψ (sphereJoin x), 1),
    ((MilnorJoin.continuous_mapFun continuous_of_discreteTopology).comp
      continuous_sphereJoin).prodMk continuous_const⟩
  have he (x y : UnitVec) (h : x.1 = -y.1) : e x = g • e y := by
    refine Prod.ext ?_ ?_
    · change MilnorJoin.mapFun ψ (sphereJoin x) = T.extendedEmbedding 0 g • _
      rw [sphereJoin_neg h, MilnorJoin.mapFun_smul]
      exact congrArg (fun a => T.extendedEmbedding 0 a • _) (involution_neg_one hgg)
    · exact ((mul_one _).trans hg₁).symm
  have hg : (rotation (T.extendedRep 0) g⁻¹ : Matrix (Fin 1) (Fin 1) ℝ) = -1 := by
    rw [inv_eq_of_mul_eq_one_left hgg]
    exact hg₂
  let φ : pointThom ⟶ spectrum (rotation (T.extendedRep 0)) P true 1 :=
    pointInclusion T ≫ L.sheet 0 ≫ (L.span 0).incl.hom
  refine ⟨(L.sheet 0).homotopyGroupMap 1 ((pointInclusion T).homotopyGroupMap 1 η), fun h => ?_, ?_⟩
  · refine homotopyGroupOf_hopfLoop_ne_one (injective_pointInclusion (T := T) 1
      ((L.weakEquivalences_sheet 0 1).1 ?_))
    rw [map_one, map_one]
    exact h
  · have h := homotopyGroupMap_hopfLoop_eq_one_of_neg (e := e) hg he φ
      (p := ((MilnorJoin.vertex 1, 1) : P))
      (fun h => Prod.ext ((congrArg (MilnorJoin.mapFun ψ) (sphereJoin_last h)).trans
        (mapFun_vertex ψ)) rfl) fun x => ?_
    · have h' : φ.homotopyGroupMap 1 η = (L.splitToBulk 0).hom.homotopyGroupMap 1
          ((L.sheet 0).homotopyGroupMap 1 ((pointInclusion T).homotopyGroupMap 1 η)) := by
        rw [← SequentialSpectrum.Hom.homotopyGroupMap_comp,
          ← SequentialSpectrum.Hom.homotopyGroupMap_comp]
        rfl
      exact h'.symm.trans h
    · refine congrArg (Space.mk _) (Subtype.ext (Prod.ext (Prod.ext ?_ rfl) rfl))
      exact (congrArg (MilnorJoin.mapFun _) (mapFun_vertex _)).trans (mapFun_vertex _)

end Killed

end Supplements.TheorySpaces.Conic
