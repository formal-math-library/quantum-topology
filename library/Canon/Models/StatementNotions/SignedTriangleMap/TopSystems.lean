/-
Systems of orientations of a triple for which two bigons cancel.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath.Sanity
import Canon.Lemmas.StatementNotions.SignedTriangleMap.DataSystems
import Canon.Lemmas.StatementNotions.SignedTriangleMap.PointTwist
import Canon.Models.FurtherTheory.FloerCount.DiskSigns
import Canon.Models.StatementNotions.SignedTriangleMap.BigonPair

/-!
# Systems in which two bigons cancel

The signs of the two discs of a pair of bigons are equal or opposite, and the twist by two points
of which one is in the first bigon alone exchanges these cases.  So a triple with a pair of bigons
has systems of orientations, with one for triangles, in which the two discs cancel.

## Main results

* `StatementNotions.IsBigonPair.diskSign_eq_one_or`: the discs have signs.
* `StatementNotions.exists_systems_middle`, `StatementNotions.exists_systems_first`: the systems, for
  a pair of bigons in the second and in the first place.
-/

open scoped Manifold ContDiff ENNReal
open FarFloer.ContactIndependence FloerTheory FloerAnalysis HeegaardFloer Metric Set
open FarFloer.Signs (offTriple offTriple_subset)
open FloerAnalysis.Orientation (IsTamedPath)

noncomputable section

namespace StatementNotions

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n}

/-- The complex structure is a nearly symmetric path for the data. -/
theorem complexStructurePath_mem_nearlySymmetricFor (i : Fin n) :
    complexStructurePath (SymmetricProductSpace N.Surface N.d) ∈
      nearlySymmetricFor Δ.nearDiagonal Δ.metric :=
  GenericPathSanity.isNearlySymmetricPathFor_complexStructurePath
    (Δ.exists_isNearlySymmetric.imp fun _ h => h i i)

/-- The complex structure is a family over the triangle for the data. -/
theorem isTriangleFamily_complexStructure (i j l : Fin n) :
    IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (complexStructurePath (SymmetricProductSpace N.Surface N.d))
      (complexStructurePath (SymmetricProductSpace N.Surface N.d))
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) 1
      fun _ => complexStructure (SymmetricProductSpace N.Surface N.d) := by
  obtain ⟨_, h⟩ := Δ.exists_isNearlySymmetric
  have hp := complexStructurePath_mem_nearlySymmetricFor Δ i
  exact ⟨(ComplexStructurePath.contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn,
    fun _ _ => ⟨⟨(h i j).1, hp⟩, (h j l).1, hp⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl⟩

variable {Δ} in
/-- The complex structure is regular for two of the families when their discs are transverse. -/
theorem isRegular_complexStructurePath (h : IsTransverseStripFamily (d := N.d)
    (fun _ _ => complexStructure (SymmetricProductSpace N.Surface N.d)) (torus (range ∘ N.curve i))
      (torus (range ∘ N.curve j))) :
    Published2.RegularPath.IsRegular (range ∘ N.curve i) (range ∘ N.curve j) Δ.marked Δ.nearDiagonal
      Δ.metric (complexStructurePath (SymmetricProductSpace N.Surface N.d)) :=
  have ⟨_, hD⟩ := Δ.exists_isNearlySymmetric
  have hJ := complexStructurePath_mem_nearlySymmetricFor Δ i
  ⟨⟨hJ, fun _ _ => ⟨(hD i j).1, hJ⟩⟩, h⟩

variable {z w : N.Surface} {x y : SymmetricProductSpace N.Surface N.d}
  {φ : Bool → WhitneyClass (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) x y}
  {O : Bool → Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}

/-- **The two discs have signs** in every system. -/
theorem IsBigonPair.diskSign_eq_one_or (hij : i ≠ j)
    (P : IsBigonPair (range ∘ N.curve i) (range ∘ N.curve j) z w φ O)
    (o : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    (hx : x ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))
    (hy : y ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j)) (s : Bool) :
    o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ s) (O s) = 1 ∨
      o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
        (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ s) (O s) = -1 := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  exact FurtherTheory.FloerCount.diskSign_eq_one_or_of_isRegularDisc (Δ.pairData i j hij) hp
    (by norm_num) (fun _ h => h) o (complexStructurePath_mem_nearlySymmetricFor Δ i)
    (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (φ := φ s) ((P.index s 1).2 rfl)
    (fun u hu => P.regular s u hu hp (by norm_num)) (P.moduli_eq s ▸ rfl)

/-- **The two discs cancel** in a given system or in its twist by the two points. -/
theorem IsBigonPair.add_eq_zero_or (hij : i ≠ j)
    (hc : CurveFamily.Crosses (N.curve i) (N.curve j))
    (P : IsBigonPair (range ∘ N.curve i) (range ∘ N.curve j) z w φ O)
    (hz : z ∈ offCurves (range ∘ N.curve i) (range ∘ N.curve j))
    (hw : w ∈ offCurves (range ∘ N.curve i) (range ∘ N.curve j))
    (o : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
      (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
    (hx : x ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))
    (hy : y ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j)) :
    ∃ o' ∈ ({o, PointTwist.twist (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) hc hz
        hw o} : Set (CoherentOrientation
          (nearlySymmetricFor Δ.nearDiagonal Δ.metric) (torus (range ∘ N.curve i))
          (torus (range ∘ N.curve j)))),
      o'.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
          (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ true) (O true) +
        o'.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
          (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ false) (O false) = 0 := by
  have hne : ∀ s, o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ s) (O s) ≠ 0 := fun s => by
    rcases P.diskSign_eq_one_or Δ hij o hx hy s with h | h <;> rw [h] <;> norm_num
  have hpar : ∀ s, PointTwist.parity z w (φ s) = bif s then -1 else 1 := fun s => by
    obtain ⟨f, hf⟩ := exists_isDomain (φ s)
    rw [PointTwist.parity_eq hz hw hf, (P.multiplicity s _).1 ((hf z hz _).2 rfl),
      (P.multiplicity' s _).1 ((hf w hw _).2 rfl)]
    cases s <;> rfl
  by_cases h : o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ true) (O true) +
    o.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
      (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ false) (O false) = 0
  · exact ⟨o, Or.inl rfl, h⟩
  refine ⟨_, Or.inr rfl, ?_⟩
  rw [PointTwist.diskSign_twist _ _ _ hz hw (hne true), PointTwist.diskSign_twist _ _ _ hz hw
    (hne false), hpar, hpar]
  rcases P.diskSign_eq_one_or Δ hij o hx hy true with h1 | h1 <;>
    rcases P.diskSign_eq_one_or Δ hij o hx hy false with h2 | h2 <;> simp_all

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  (hz : z ∈ offTriple (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l))
  (hw : w ∈ offTriple (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l))
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}

/-- The twists by the two points have systems for triangles too. -/
theorem HaveTriangles.twist
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
    (hab : CurveFamily.Crosses (N.curve i) (N.curve j))
    (hbc : CurveFamily.Crosses (N.curve j) (N.curve l))
    (hac : CurveFamily.Crosses (N.curve i) (N.curve l)) (h : HaveTriangles Δ oab obc oac) :
    HaveTriangles Δ
      (PointTwist.twist (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) hab
        (offTriple_subset.1 hz) (offTriple_subset.1 hw) oab)
      (PointTwist.twist (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) hbc
        (offTriple_subset.2.1 hz) (offTriple_subset.2.1 hw) obc)
      (PointTwist.twist (N.isCurveFamily_curve i) (N.isCurveFamily_curve l) hac
        (offTriple_subset.2.2 hz) (offTriple_subset.2.2 hw) oac) :=
  fun Jab hJab Jbc hJbc Jac G hG => (h Jab hJab Jbc hJbc Jac G hG).elim
    (nonempty_triangleOrientation_twist _ _ _ hab hbc hac hz hw)

include hij hjl hil hz hw in
/-- **Systems in which the bigons of the second pair cancel.** -/
theorem exists_systems_middle
    (hab : ∀ J ∈ 𝒥ab, IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)) J)
    (hac : ∀ J ∈ 𝒥ac, IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J)
    {φ : Bool → WhitneyClass (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) x y}
    (P : IsBigonPair (range ∘ N.curve j) (range ∘ N.curve l) z w φ O)
    (hx : x ∈ torus (range ∘ N.curve j) ∩ torus (range ∘ N.curve l))
    (hy : y ∈ torus (range ∘ N.curve j) ∩ torus (range ∘ N.curve l)) :
    ∃ (oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
        (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))),
      HaveTriangles Δ oab obc oac ∧
        obc.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
            (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ true) (O true) +
          obc.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
            (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ false) (O false) = 0 :=
      by
  obtain ⟨oab, obc, oac, h⟩ := exists_systems_of_data Δ hij hjl hil hab
    (fun _ => isTamedPath_of_mem Δ hjl) hac
  obtain ⟨o', rfl | rfl, hs⟩ := P.add_eq_zero_or Δ hjl (N.transverse j l hjl)
    (offTriple_subset.2.1 hz) (offTriple_subset.2.1 hw) obc hx hy
  · exact ⟨oab, _, oac, h, hs⟩
  · exact ⟨_, _, _, h.twist Δ hz hw (N.transverse i j hij) (N.transverse j l hjl)
      (N.transverse i l hil), hs⟩

include hij hjl hil hz hw in
/-- **Systems in which the bigons of the first pair cancel.** -/
theorem exists_systems_first
    (hbc : ∀ J ∈ 𝒥bc, IsTamedPath (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)) J)
    (hac : ∀ J ∈ 𝒥ac, IsTamedPath (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l)) J)
    (P : IsBigonPair (range ∘ N.curve i) (range ∘ N.curve j) z w φ O)
    (hx : x ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j))
    (hy : y ∈ torus (range ∘ N.curve i) ∩ torus (range ∘ N.curve j)) :
    ∃ (oab : CoherentOrientation (nearlySymmetricFor Δ.nearDiagonal Δ.metric)
        (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j)))
      (obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l)))
      (oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))),
      HaveTriangles Δ oab obc oac ∧
        oab.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
            (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ true) (O true) +
          oab.diskSign (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)
            (complexStructurePath (SymmetricProductSpace N.Surface N.d)) (φ false) (O false) = 0 :=
      by
  obtain ⟨oab, obc, oac, h⟩ := exists_systems_of_data Δ hij hjl hil
    (fun _ => isTamedPath_of_mem Δ hij) hbc hac
  obtain ⟨o', rfl | rfl, hs⟩ := P.add_eq_zero_or Δ hij (N.transverse i j hij)
    (offTriple_subset.1 hz) (offTriple_subset.1 hw) oab hx hy
  · exact ⟨_, obc, oac, h, hs⟩
  · exact ⟨_, _, _, h.twist Δ hz hw (N.transverse i j hij) (N.transverse j l hjl)
      (N.transverse i l hil), hs⟩

end StatementNotions

end
