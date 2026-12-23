/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Boundary.PlusNormalHeights
import Canon.Lemmas.Skein.ClosedDomain.NormalMonomials
import Canon.Lemmas.Skein.Closure.ClosedNumbers
import Canon.Lemmas.Skein.Closure.PlusNormalClosure
import Canon.Lemmas.Skein.Closure.SideOrder
import Canon.Lemmas.Skein.MullerBasisProof.Class.Closure
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Closing
import Canon.Lemmas.Skein.MullerBasisProof.Normal.Count

/-!
# The plus normal tangle of a diagram with the states `+`

A vertical diagram of a glued space of ideal triangles with all states `+`, whose ends on every
boundary side are numbered by decreasing height, with no arc homotopic into a boundary side and
no closed curve null-homotopic, has the class of a plus normal tangle with the states `+`: the
part in the surface of the normalised closing, at the heights of a plus normal tangle of the
closure.  The edge numbers of the closure are those of a closure, and the class is a linear image
of the class of a normal multicurve with these numbers.

## Main statements

* `Surface.ClosurePattern.IsClosing.exists_isPlusNormal`: the part in the surface of a normal
  closing is plus normal, at suitable heights.
* `Surface.ClosurePattern.exists_linearMap_forall_exists_isPlusNormal`: the plus normal tangle.
-/

universe u t

open scoped Manifold ContDiff
open Set Skein

noncomputable section

namespace Surface.ClosurePattern

open IdealRealization

variable {F : Type u} {E : Type t} {side₀ : F → Fin 3 → E} [hs₀ : Fact (SideLeTwo side₀)]
  [Finite F]

/-- On a boundary side a higher number means a smaller coordinate in the closure. -/
theorem IsFanInput.sidePos_lt {P : ClosurePattern side₀} {hsurj : ∀ e, ∃ f k, side₀ f k = e}
    {n m : ℕ} {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
    {e : Fin m × Bool ≃ P.End} (h : P.IsFanInput hsurj c γ e) {q q' : Fin m × Bool}
    (hb : (e q).1 = (e q').1) (hlt : ((e q).2 : ℕ) < (e q').2) :
    P.sidePos hsurj (Label.old (side₀ (e q).1.1.1 (e q).1.1.2))
        (P.incl (γ q'.1 (endParam q'.2))) <
      P.sidePos hsurj (Label.old (side₀ (e q).1.1.1 (e q).1.1.2))
        (P.incl (γ q.1 (endParam q.2))) := by
  have hend : ∀ p : Fin m × Bool, IdealTriangulation.arcEnd γ p 0 = γ p.1 (endParam p.2) := by
    rintro ⟨k, b⟩
    cases b <;> simp [IdealTriangulation.arcEnd, endParam]
  obtain ⟨X, hX, hXe⟩ := h.mem_sideSet q
  obtain ⟨X', hX', hXe'⟩ := h.mem_sideSet q'
  rw [← hb] at hX' hXe'
  have hp := h.param_lt q q' X X' hb hlt hX hX' hXe hXe'
  rw [← hend, ← hend, ← hXe, ← hXe', P.sidePos_incl_mk hsurj _ hX, P.sidePos_incl_mk hsurj _ hX']
  exact hp

/-- **The part in the surface of a normal closing is plus normal.**  The numbers of a normal
closing are those of a closure, and if the numbers increase against the direction of the sides,
the curves and arcs in the surface carry, at suitable heights, a plus normal tangle with the
states `+` whose type is read off the numbers of the old labels. -/
theorem IsClosing.exists_isPlusNormal {P : ClosurePattern side₀} {n m N : ℕ}
    {c : Fin n → ℝ → IdealRealization side₀} {γ : Fin m → ℝ → IdealRealization side₀}
    {e : Fin m × Bool ≃ P.End} {U : Fin N → ℝ → IdealRealization P.side}
    {β : P.StrandArc → ℝ → ModelTriangle.{u}} (hC' : P.IsClosing e c γ U β)
    (hsurj : ∀ e, ∃ f k, side₀ f k = e) (hn : (P.triangulation hsurj).IsNormalSystem U)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ)
    (hpos : ∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      P.sidePos hsurj (Label.old (side₀ (e q).1.1.1 (e q).1.1.2))
          (P.incl (γ q'.1 (endParam q'.2))) <
        P.sidePos hsurj (Label.old (side₀ (e q).1.1.1 (e q).1.1.2))
          (P.incl (γ q.1 (endParam q.2)))) :
    P.IsClosed (fun l => (((⋃ i, range (U i)) ∩ (P.triangulation hsurj).edgeSet l).ncard : ℤ)) ∧
    ∃ (ζ : Fin n → ℝ → ℝ) (η : Fin m → ℝ → ℝ), (∀ i, ContDiff ℝ ∞ (ζ i)) ∧
      (∀ i, Function.Periodic (ζ i) 1) ∧ (∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) ∧
      ∃ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
          (fun i => verticalBand (c i) (ζ i) 1) (fun k => verticalBand (γ k) (η k) 1),
        (∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
          η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) ∧
        IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ
          (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ))
          (fun e => (((⋃ i, range (U i)) ∩
            (P.triangulation hsurj).edgeSet (Label.old e)).ncard, 0)) ∧
        (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.2 (-1) = ∅ ∧
        ∃ gC : IdealRealization P.side → ℝ,
          (∀ l, ∀ p ∈ (⋃ i, range (U i)) ∩ (P.triangulation hsurj).edgeSet l,
            ∀ p' ∈ (⋃ i, range (U i)) ∩ (P.triangulation hsurj).edgeSet l,
              P.sidePos hsurj l p < P.sidePos hsurj l p' → gC p + 2 < gC p') ∧
          (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)).1.1 =
            {p | P.incl p.1 ∈ ⋃ i, range (U i) ∧ |p.2 - gC (P.incl p.1)| ≤ 1} := by
  classical
  have := (IdealTriangulation.ofSide side₀ hsurj hs₀.out).t2Space
  have := (P.triangulation hsurj).t2Space
  have := (P.triangulation hsurj).secondCountableTopology
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  have := Fintype.ofFinite P.Face
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  have hχ' := IdealTriangulation.isFaceMapFamily_ofSide.{u}
    (P.side_surjective hsurj) (P.sideLeTwo_side hs₀.out)
  set C := ⋃ i, range (U i) with hCdef
  set k : P.Label → ℕ := fun l => (C ∩ (P.triangulation hsurj).edgeSet l).ncard with hk
  have hnc : (P.triangulation hsurj).IsNormalCurve C fun l => (k l : ℤ) :=
    ⟨N, U, hn, rfl, fun l => rfl⟩
  -- the plus normal tangle of the closure
  have hsimple := hn.toIsCurveSystem.isSmoothSimpleClosedCurve
  have hdisj := hn.toIsCurveSystem.pairwise_disjoint_range
  obtain ⟨L, hL, -⟩ := exists_framedLink_isFramingOf_prod_Icc hsimple hdisj
  obtain ⟨K, hK⟩ := L.exists_statedSurfaceTangle
  obtain ⟨K', g, -, hg, hK', hmono, hplus⟩ := hnc.exists_isotopicB_isPlusNormal_of_injOn hlam hχ'
    (hK.trans hL) (P.sidePos hsurj) (P.injOn_sidePos hsurj)
  simp only [Int.toNat_natCast] at hplus
  -- the numbers are those of a closure
  have hcl : P.IsClosed fun l => (k l : ℤ) :=
    P.isClosed_of_isPlusNormal hsurj hplus (fun y i => hC'.ncard_inter_edgeSet_le hsurj y i)
      fun b => hC'.ncard_inter_edgeSet_old hsurj b
  -- the part in the surface
  have hIb : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endParam]
  have hord' : ∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
      ((g ∘ P.incl) ∘ γ q'.1) (endParam q'.2) + 2 < ((g ∘ P.incl) ∘ γ q.1) (endParam q.2) := by
    intro q q' hb hlt
    have hmem : ∀ p : Fin m × Bool, (e p).1 = (e q).1 →
        P.incl (γ p.1 (endParam p.2)) ∈
          C ∩ (P.triangulation hsurj).edgeSet (Label.old (side₀ (e q).1.1.1 (e q).1.1.2)) := by
      intro p hp
      refine ⟨hC'.preimage_incl.ge (Or.inr (mem_iUnion.2 ⟨p.1, _, hIb p.2, rfl⟩)), ?_⟩
      obtain ⟨X, hX, hXe⟩ := hC'.mem_sideSet p
      rw [hp] at hX hXe
      rw [← hXe]
      exact ⟨Sum.inl (e q).1.1.1, (e q).1.1.2, X, rfl, hX, rfl⟩
    refine hmono _ _ (hmem q' hb.symm) _ (hmem q rfl) ?_
    exact hpos q q' hb hlt
  have hS' := hC'.isLoopArcSystem
  have hsm : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℝ) ∞ (g ∘ P.incl) := hg.comp P.contMDiff_incl
  have hζ' : ∀ i, ContDiff ℝ ∞ ((g ∘ P.incl) ∘ c i) := fun i =>
    contMDiff_iff_contDiff.1 (hsm.comp (hS'.isCurveSystem.contMDiff i))
  have hζp' : ∀ i, Function.Periodic ((g ∘ P.incl) ∘ c i) 1 := fun i x => by
    simp only [Function.comp_apply, hS'.isCurveSystem.periodic i x]
  have hη' : ∀ j, ContDiffOn ℝ ∞ ((g ∘ P.incl) ∘ γ j) (Icc 0 1) := fun j =>
    contMDiffOn_iff_contDiffOn.1 (hsm.comp_contMDiffOn (hS'.contMDiffOn j))
  have hgap : ∀ p q : Fin m × Bool, p ≠ q →
      connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀)) (γ p.1 (endParam p.2)) =
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side₀))
          (γ q.1 (endParam q.2)) →
      2 * (1 : ℝ) < |((g ∘ P.incl) ∘ γ p.1) (endParam p.2) -
        ((g ∘ P.incl) ∘ γ q.1) (endParam q.2)| := by
    intro p q hpq hc
    rw [connectedComponentIn_boundary_eq_sideSet hsurj (hC'.mem_sideSet p),
      connectedComponentIn_boundary_eq_sideSet hsurj (hC'.mem_sideSet q)] at hc
    have hb : (e p).1 = (e q).1 :=
      eq_of_mem_sideSet (hC'.mem_sideSet p) (hc ▸ hC'.mem_sideSet p)
    rcases lt_trichotomy ((e p).2 : ℕ) ((e q).2 : ℕ) with hlt | heq | hlt
    · have := hord' p q hb hlt
      rw [abs_of_pos (by linarith)]
      linarith
    · exact absurd (e.injective (end_ext hb heq)) hpq
    · have := hord' q p hb.symm hlt
      rw [abs_of_neg (by linarith)]
      linarith
  have h' := hS'.isTangleParam one_pos hζ' hζp' hη' hgap
  set X := StatedTangle.ofParam h' fun _ _ => (1 : ℤˣ) with hXdef
  have hXneg : X.1.2 (-1) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.2 fun p hp => ?_
    obtain ⟨j, s, -, (⟨h1, -⟩ | ⟨h1, -⟩)⟩ := hp <;> exact absurd h1 (show (1 : ℤˣ) ≠ -1 by decide)
  have hXpre : X.1.1 = Prod.map P.incl id ⁻¹' K'.1.1 := by
    change bandSystemSet _ _ = _
    rw [hK']
    ext p
    exact hC'.mem_bandSystemSet_incl g p
  -- the type of the part in the surface
  obtain ⟨ν, hν, htot, hsum, hsum'⟩ :=
    P.exists_isPlusNormal_of_eq_preimage_incl hsurj hχ' hχ hplus hXpre
  have hν' : ν = fun e => (k (Label.old e), 0) := by
    funext l
    have h1 : (ν l).1 + (ν l).2 = k (Label.old l) := by simpa using htot l
    have h2 : (ν l).2 = 0 := by
      by_cases hb : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsBoundaryEdge l
      · have h3 := hsum l hb
        rw [hsum' X rfl hXneg l hb] at h3
        omega
      · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, h4⟩ := hν
        exact h4 l hb
    exact Prod.ext (by omega) h2
  subst hν'
  exact ⟨hcl, _, _, hζ', hζp', hη', h',
    fun q q' hb hlt => (lt_add_of_pos_right _ two_pos).trans (hord' q q' hb hlt), hν, hXneg, g,
    hmono, by rw [← hXdef, hXpre, hK']; rfl⟩

/-- Homotopic curves, the second ones in normal position, have one class in the skein algebra. -/
theorem curveClass_eq_of_loopHomotopic {P : ClosurePattern side₀}
    [T2Space (IdealRealization P.side)] {N : ℕ}
    {U U' : Fin N → ℝ → IdealRealization P.side} (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    (hU : IsCurveSystem U) (hn : (P.triangulation hsurj).IsNormalSystem U')
    (hH : ∀ i, LoopHomotopic (U i) (U' i)) (R : Type*) [CommRing R] (A : Rˣ) :
    curveClass (orientation (side := P.side)) R A (⋃ i, range (U i)) =
      curveClass (orientation (side := P.side)) R A (⋃ i, range (U' i)) := by
  have := (P.triangulation hsurj).t2Space
  have := (P.triangulation hsurj).secondCountableTopology
  have : BoundarylessManifold (𝓡∂ 2) (IdealRealization P.side) :=
    ModelWithCorners.Boundaryless.iff_boundary_eq_empty.1 P.boundary_eq_empty
  have := Fintype.ofFinite P.Face
  have hlam := IdealTriangulation.isSmooth_ofSide (side := P.side) (P.side_surjective hsurj)
  have hsimple := hn.toIsCurveSystem.isSmoothSimpleClosedCurve
  have hdisj := hn.toIsCurveSystem.pairwise_disjoint_range
  have hmc : IsSmoothMulticurve (⋃ i, range (U' i)) := ⟨N, fun i => range (U' i), fun i =>
    ⟨hsimple i, hn.not_boundsSmoothDisk_range hlam i⟩, hdisj, rfl⟩
  have hiso := (hn.toIsCurveSystem.smoothIsotopic_of_homotopic (orientation (side := P.side))
    hU hmc fun i => (hH i).symm).2
  exact (curveClass_eq_of_smoothIsotopic _ R A hsimple hdisj hiso).symm

/-- **The class of a diagram with the states `+` is the class of a plus normal tangle.**  There
is a linear map `Φ` from the skein algebra of the thickened closure such that every vertical
diagram over an input of fans, with all states `+`, with the ends numbered by decreasing height on
every boundary side, with no arc homotopic into a boundary side and no null-homotopic closed
curve, has the class of a plus normal tangle `X` with the states `+` of a type `(tot, 0)`, where
`tot` are the values on the old labels of numbers `k` of a closure, and this class is `Φ` of the
class of a normal multicurve with the numbers `k`. -/
theorem exists_linearMap_forall_exists_isPlusNormal (P : ClosurePattern side₀)
    [T2Space (IdealRealization P.side)]
    (hsurj : ∀ e, ∃ f k, side₀ f k = e)
    {χ : F → ModelTriangle.{u} → IdealRealization side₀}
    (hχ : (IdealTriangulation.ofSide side₀ hsurj hs₀.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) (R : Type*) [CommRing R] (r : Rˣ) :
    ∃ Φ : SkeinModule (thickenedOrientation (orientation (side := P.side))) R (r ^ 2) →ₗ[R]
        StatedSkein (orientation (side := side₀)) R r,
      ∀ {n m : ℕ} {c : Fin n → ℝ → IdealRealization side₀}
        {γ : Fin m → ℝ → IdealRealization side₀} {e : Fin m × Bool ≃ P.End},
      P.IsFanInput hsurj c γ e →
      (¬ ∃ (k : Fin m) (b : BoundarySide side₀) (G : ℝ × ℝ → IdealRealization side₀),
        ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1, G (0, x) = γ k x) ∧ (∀ x ∈ Icc (0 : ℝ) 1, G (1, x) ∈ sideSet b) ∧
        ∀ u ∈ Icc (0 : ℝ) 1, G (u, 0) = γ k 0 ∧ G (u, 1) = γ k 1) →
      (¬ ∃ (j : Fin n) (x : IdealRealization side₀), LoopHomotopic (c j) fun _ => x) →
      ∀ {ζ : Fin n → ℝ → ℝ} {η : Fin m → ℝ → ℝ} {ρ : ℝ}, 0 < ρ →
        (∀ i, ContDiff ℝ ∞ (ζ i)) → (∀ i, Function.Periodic (ζ i) 1) →
        (∀ k, ContDiffOn ℝ ∞ (η k) (Icc 0 1)) →
      ∀ h : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side₀))
          (fun i => verticalBand (c i) (ζ i) ρ) (fun k => verticalBand (γ k) (η k) ρ),
        (∀ q q' : Fin m × Bool, (e q).1 = (e q').1 → ((e q).2 : ℕ) < (e q').2 →
          η q'.1 (endParam q'.2) < η q.1 (endParam q.2)) →
        ∃ (X : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side₀))
          (C : Set (IdealRealization P.side)) (k : P.Label → ℕ),
          (P.triangulation hsurj).IsNormalCurve C (fun l => (k l : ℤ)) ∧
          P.IsClosed (fun l => (k l : ℤ)) ∧
          IsPlusNormal (IdealTriangulation.ofSide side₀ hsurj hs₀.out) χ X
            (fun e => (k (Label.old e), 0)) ∧
          X.1.2 (-1) = ∅ ∧
          StatedSkein.mk (orientation (side := side₀)) R r
              (StatedTangle.ofParam h fun _ _ => (1 : ℤˣ)) =
            StatedSkein.mk (orientation (side := side₀)) R r X ∧
          StatedSkein.mk (orientation (side := side₀)) R r X =
            Φ (curveClass (orientation (side := P.side)) R (r ^ 2) C) := by
  obtain ⟨Φ, hΦ⟩ := P.exists_linearMap_forall_mk_eq_apply_curveClass hsurj R r fun _ => 1
  refine ⟨Φ, fun {n m c γ e} hin harc hloop {ζ η ρ} hρ hζ hζp hη h hord => ?_⟩
  obtain ⟨N, U, U', β, c', γ', hC, hC', hn, hH, hend, -⟩ := hin.exists_isClosing_normal harc hloop
  obtain ⟨hcl, ζ', η', hζ', hζp', hη', h', hord', hν, hneg, -⟩ :=
    hC'.exists_isPlusNormal hsurj hn hχ fun q q' hb hlt => by
      rw [hend, hend]
      exact hin.sidePos_lt hb hlt
  have hX := hΦ hC' one_pos hζ' hζp' hη' h' hord'
  refine ⟨_, _, _, ⟨N, U', hn, rfl, fun l => rfl⟩, hcl, hν, hneg, ?_, hX⟩
  rw [hX, hΦ hC hρ hζ hζp hη h hord,
    curveClass_eq_of_loopHomotopic hsurj hC.isCurveSystem hn hH]

end Surface.ClosurePattern
