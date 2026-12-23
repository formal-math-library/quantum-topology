/-
The sign of the triangle of a thin triple of circles.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteLaws
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.FactorSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.NeckFamilies
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.RigidRepresentatives
import Canon.Lemmas.FurtherNotions.TriangleIndex.GaugeIndex
import Canon.Lemmas.FurtherProofs.FloerNaturality.CyclicSymmetry.TurnedLevels
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinTriples

/-!
# The triangle of the torus

The triangle of the circles of a thin triple is rigid.  The thin circle crosses the third one in the
negative direction, so the gauges along the triangle do not turn the last corner.  Hence the
triangle, as a factor, changes signs by one sign and those of its corners.  The same holds for the
rotated triangles and the circles in the cyclic orders.

## Main definitions

* `RefinedNotions.SignedNecks.circleTriple`: the frames of the circles, in any order.
* `RefinedNotions.SignedNecks.IsTorusFactor`: the triangles.

## Main results

* `RefinedNotions.SignedNecks.eq_zero_of_isTriangleGauge`: the turns of the gauges.
* `RefinedNotions.SignedNecks.exists_torusFactor`: the sign of a triangle of the torus.
* `RefinedNotions.SignedNecks.IsTorusFactor.rotate`: the rotated triangles.
* `RefinedNotions.SignedNecks.isTorusFactor`: the triangles of a thin triple.
-/

open Set Metric HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Stab
open FarFloer.Signs FurtherProofs.NeckTriangles RefinedNotions.SignedNaturality
open FloerAnalysis.Orientation (IsGeneric gaugePotential shiftEnd)
open FarFloer.ContactIndependence (IsOverTriangle IsTriangleLinearization)
open FloerTheory.TorusTwist (pointDiffeo)
open Supplements.ContactIndependence (withAngle)
open FurtherTheory.FloerNaturality (injective_three)
open scoped Manifold ContDiff ENNReal Real

noncomputable section

namespace RefinedNotions.SignedNecks

/-- The half turn of the argument of a number off the real axis. -/
theorem floor_arg_div_pi {z : ℂ} (hz : z.im ≠ 0) :
    ⌊Complex.arg z / π⌋ = if z.im < 0 then -1 else 0 := by
  have hπ := Real.pi_pos
  split_ifs with h
  · refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hπ]
      push_cast
      linarith [Complex.neg_pi_lt_arg z]
    · rw [div_lt_iff₀ hπ]
      push_cast
      linarith [Complex.arg_neg_iff.2 h]
  · refine Int.floor_eq_iff.2 ⟨?_, ?_⟩
    · rw [le_div_iff₀ hπ]
      push_cast
      linarith [Complex.arg_nonneg_iff.2 (not_lt.1 h)]
    · rw [div_lt_iff₀ hπ]
      push_cast
      linarith [Complex.arg_lt_pi_iff.2 (Or.inr hz)]

/-- The angle at a common point of two circles. -/
theorem crossingFrame_one {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    (a b : Fin 1 → Circle → S) (x : SymmetricProductSpace S 1) (k : Fin 1) :
    (crossingFrame a b x).1 k = Complex.arg (crossingRatio a b x k) := by
  show Complex.arg (evenSign _ k * _) = _
  rw [evenSign, Subsingleton.elim (crossingPerm a b x) 1]
  simp

/-- **Rotated regular triangles** of the complex structure are regular. -/
theorem isRegularTriangle_rotate_complexStructure {n : ℕ} {D : MultiDiagram n}
    (Δ : MultiAnalyticData D) {i j l : Fin n} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {x y v : SymmetricProductSpace D.Surface D.d}
    {ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v}
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hψ : w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) ψ)
    (hreg : IsRegularTriangle p
      (fun _ => complexStructure (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x y v w) :
    IsRegularTriangle p
      (fun _ => complexStructure (d := D.d) (SymmetricProductSpace D.Surface D.d))
      (torus (range ∘ D.curve l)) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) v x y
      (rotateTriangle w) := by
  have hcs := Δ.isNearlySymmetricPathFor_complexStructurePath
  have hfam := Δ.isTriangleFamily_complexStructure i j l
  have hfam' := Δ.isTriangleFamily_complexStructure l i j
  have hsq := fun z (_ : z ∈ ball (0 : ℂ) 1) => hcs.1.1 0 (left_mem_Icc.2 zero_le_one)
  obtain ⟨Φ', Ψ', V', W', ρ', S', h', ξ', hξ'⟩ := Δ.hasTriangleCharts hil.symm hij hjl.symm hcs hcs
    hcs hp' 1 ⟨_, hfam'⟩ v x y _ (Δ.isSmoothTriangle_of_mem hil.symm hij hjl.symm hcs hcs hcs
      (J := ⟨_, hfam'⟩) (rotateTriangle_mem_triangleModuli hsq hψ))
  exact isRegularTriangle_rotateTriangle (J₀ := fun _ => complexStructure _) hp hp' hsq
    (hasFamilyCoefficients Δ hij hjl hfam x y v) (hasFamilyCoefficients Δ hil.symm hij hfam' v x y)
      hψ.2.2.1 hreg h' hξ'

section Gauges

variable (T : MarkedCircles) {i j l : Fin 3} (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)

/-- The framed triple of the three circles of the torus, in any order. -/
def circleTriple : FramedTriple (d := 1) (torus (range ∘ fun _ : Fin 1 => T.circle i))
    (torus (range ∘ fun _ : Fin 1 => T.circle j)) (torus (range ∘ fun _ : Fin 1 => T.circle l)) :=
  (areCrossing_comp_curve (D := torusMultiDiagram (by norm_num) T.isTorusSystem)
    (injective_three hij hjl hil)).triple (i := 0) (j := 1) (l := 2) (by decide) (by decide)

/-- A regular holomorphic triangle of index zero of three circles of the torus, in the first
symmetric product, such that not only its last corner is negative. -/
structure IsTorusFactor (i j l : Fin 3) (x y v : SymmetricProductSpace AngleTorus 1)
    (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)) : Prop where
  exists_class : ∃ ψ : TriangleClass (torus (range ∘ fun _ : Fin 1 => T.circle i))
      (torus (range ∘ fun _ : Fin 1 => T.circle j)) (torus (range ∘ fun _ : Fin 1 => T.circle l))
      x y v,
    w ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ ∧
    IsTriangleIndex (range ∘ fun _ : Fin 1 => T.circle i) (range ∘ fun _ : Fin 1 => T.circle j)
      (range ∘ fun _ : Fin 1 => T.circle l) ψ 0
  isRegularTriangle : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    IsRegularTriangle 3 (fun _ => complexStructure (d := 1) (SymmetricProductSpace AngleTorus 1))
      (torus (range ∘ fun _ : Fin 1 => T.circle i)) (torus (range ∘ fun _ : Fin 1 => T.circle j))
      (torus (range ∘ fun _ : Fin 1 => T.circle l)) x y v w
  im_crossingRatio :
    (crossingRatio (fun _ : Fin 1 => T.circle i) (fun _ => T.circle j) x 0).im < 0 ∨
    (crossingRatio (fun _ : Fin 1 => T.circle j) (fun _ => T.circle l) y 0).im < 0 ∨
    0 < (crossingRatio (fun _ : Fin 1 => T.circle i) (fun _ => T.circle l) v 0).im

variable {T} {x y v : SymmetricProductSpace AngleTorus 1}
  {ψ : TriangleClass (torus (range ∘ fun _ : Fin 1 => T.circle i))
    (torus (range ∘ fun _ : Fin 1 => T.circle j)) (torus (range ∘ fun _ : Fin 1 => T.circle l))
    x y v}

/-- **The gauges along a triangle of index zero** do not turn the last corner, unless only this
corner is negative. -/
theorem eq_zero_of_isTriangleGauge {r : StripRep 1 (SymmetricProductSpace AngleTorus 1)}
    {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)}
    (hK : IsComplexFamily K) (hr : IsOverTriangle r K ψ)
    (hμ : IsTriangleIndex (range ∘ fun _ : Fin 1 => T.circle i)
      (range ∘ fun _ : Fin 1 => T.circle j) (range ∘ fun _ : Fin 1 => T.circle l) ψ 0)
    (hs : (crossingRatio (fun _ : Fin 1 => T.circle i) (fun _ => T.circle j) x 0).im < 0 ∨
      (crossingRatio (fun _ : Fin 1 => T.circle j) (fun _ => T.circle l) y 0).im < 0 ∨
      0 < (crossingRatio (fun _ : Fin 1 => T.circle i) (fun _ => T.circle l) v 0).im) {k : ℤ}
    {G : ℝ × ℝ → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hG : IsTriangleGauge (circleTriple T hij hjl hil) r x y v k G) : k = 0 := by
  set T₁ := torusMultiDiagram (by norm_num) T.isTorusSystem
  have A := areCrossing_curve T₁
  obtain ⟨mx, my, mv⟩ := mem_inter_of_isOverTriangle hr
  have key := FurtherNotions.TriangleIndex.triangleIndex_eq_floor (A.isSmoothFamily i).1
    (A.isSmoothFamily j).1 (A.isSmoothFamily l).1 (T₁.transverse i j hij) (T₁.transverse j l hjl)
    (T₁.transverse i l hil) (A.isSmoothFamily i).2 (A.isSmoothFamily j).2 (A.isSmoothFamily l).2 hr
    hK hG hμ
  have hx := im_crossingRatio_ne_zero (A.isSmoothFamily i).1 (A.isSmoothFamily j).1
    (T₁.transverse i j hij) mx 0
  have hy := im_crossingRatio_ne_zero (A.isSmoothFamily j).1 (A.isSmoothFamily l).1
    (T₁.transverse j l hjl) my 0
  have hv := im_crossingRatio_ne_zero (A.isSmoothFamily i).1 (A.isSmoothFamily l).1
    (T₁.transverse i l hil) mv 0
  have ex := floor_arg_div_pi hx
  have ey := floor_arg_div_pi hy
  have ev := floor_arg_div_pi hv
  rw [← crossingFrame_one] at ex ey ev
  have es (a : Fin 1 → ℝ) : ⌊shiftEnd k a 0 / π⌋ = ⌊a 0 / π⌋ + 2 * k := by
    have hπ := Real.pi_ne_zero
    have : shiftEnd k a 0 / π = a 0 / π + (2 * k : ℤ) := by
      simp only [shiftEnd, Fin.val_zero, if_true]
      push_cast
      field_simp
    rw [this, Int.floor_add_intCast]
  rw [Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one, es] at key
  have key' : (0 : ℤ) = ⌊(crossingFrame (T₁.curve i) (T₁.curve l) v).1 0 / π⌋ + 2 * k -
      ⌊(crossingFrame (T₁.curve i) (T₁.curve j) x).1 0 / π⌋ -
        ⌊(crossingFrame (T₁.curve j) (T₁.curve l) y).1 0 / π⌋ - 1 := by
    exact_mod_cast key
  rw [ex, ey, ev] at key'
  rcases hs with h | h | h
  · rw [if_pos h] at key'
    split_ifs at key' <;> omega
  · rw [if_pos h] at key'
    split_ifs at key' <;> omega
  · rw [if_neg h.le.not_gt] at key'
    split_ifs at key' <;> omega

variable {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}

/-- **The sign of a triangle of the torus** as a factor. -/
theorem exists_torusFactor (d : ℕ) [NeZero d] (hw : IsTorusFactor T i j l x y v w) :
    ∃ (ψ : TriangleClass (torus (range ∘ fun _ : Fin 1 => T.circle i))
        (torus (range ∘ fun _ : Fin 1 => T.circle j)) (torus (range ∘ fun _ : Fin 1 => T.circle l))
        x y v) (κ : ℤˣ),
      w ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ)
        (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ ∧
      IsTriangleIndex (range ∘ fun _ : Fin 1 => T.circle i) (range ∘ fun _ : Fin 1 => T.circle j)
        (range ∘ fun _ : Fin 1 => T.circle l) ψ 0 ∧
      ∀ r, IsOverTriangle r (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) ψ →
        IsTriangleLinearization r (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1)) →
        (∀ a ∈ triangleStrip, r.map a = diskExtension w (stripPoint a)) →
        ∃ G, IsTriangleGauge (circleTriple T hij hjl hil) r x y v 0 G ∧
          ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S g,
            IsTrianglePotential a b c S → IsTriangleFraming g S →
              triangleSigns (d + 1) (withAngle ((circleTriple T hij hjl hil).ab.angle x 0) a)
                  (withAngle ((circleTriple T hij hjl hil).bc.angle y 0) b)
                  (withAngle ((circleTriple T hij hjl hil).ac.angle v 0) c)
                  (joinPotential S (gaugePotential r G)) (liftBorder (lastSplitting d) g) =
                κ * factorSign d x y v (circleTriple T hij hjl hil) a b c *
                  triangleSigns d a b c S g := by
  obtain ⟨⟨ψ, hψ, hμ⟩, ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ, hreg⟩, hs⟩ := hw
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  set T₁ := torusMultiDiagram (by norm_num) T.isTorusSystem
  obtain ⟨Δ₁⟩ := T₁.nonempty_multiAnalyticData
  have A := areCrossing_curve T₁
  obtain ⟨hW, -, -⟩ := id hψ
  obtain ⟨mx, my, mv⟩ := hW.vertices_mem_inter
  have hcs := Δ₁.isNearlySymmetricPathFor_complexStructurePath
  have hfam := Δ₁.isTriangleFamily_complexStructure i j l
  obtain ⟨-, hr, hl, hb⟩ := isOverTriangle_of_moduli Δ₁ hij hjl hil hcs hcs hcs hfam
    (x := ⟨_, mx⟩) (y := ⟨_, my⟩) (v := ⟨_, mv⟩) hψ hΦ (by norm_num) ENNReal.ofNat_ne_top hξ
  have hI : IsComplexFamily (fun _ => complexStructure (d := 1)
      (SymmetricProductSpace AngleTorus 1)) := fun _ _ _ _ => rfl
  have hK := isTamedTriangleFamily_of_isTriangleFamily (A.isSmoothFamily i).1
    (A.isSmoothFamily j).1 (A.isSmoothFamily l).1 (A.isSmoothFamily i).2 (A.isSmoothFamily j).2
    (A.isSmoothFamily l).2 hfam
  obtain ⟨κ, hκ⟩ := exists_factorSign (d := d) (F := circleTriple T hij hjl hil)
    (AreCrossing.extendsLocally_triple _ _ _) hI hK hr hl (hb hμ hreg)
    fun k G hG => eq_zero_of_isTriangleGauge hij hjl hil hI hr hμ hs hG
  exact ⟨ψ, κ, hψ, hμ, fun r hr' hl' hm => hκ r hr' hl' fun a ha =>
    (hm a ha).trans (map_triangleRep hξ ha).symm⟩

/-- The ratio at a crossing for the circles in the other order. -/
theorem crossingRatio_swap_one (a b : Circle → AngleTorus)
    (x : SymmetricProductSpace AngleTorus 1) : crossingRatio (fun _ : Fin 1 => b) (fun _ => a) x 0 =
      (crossingRatio (fun _ : Fin 1 => a) (fun _ => b) x 0)⁻¹ := by
  rw [crossingRatio, crossingRatio, inv_div]
  congr <;> exact Subsingleton.elim _ _

include hij hjl hil in
/-- **The rotated triangle** is one for the circles in the cyclic order. -/
theorem IsTorusFactor.rotate (hw : IsTorusFactor T i j l x y v w) :
    IsTorusFactor T l i j v x y (rotateTriangle w) := by
  obtain ⟨⟨ψ, hψ, hμ⟩, hreg, hs⟩ := hw
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  set T₁ := torusMultiDiagram (by norm_num) T.isTorusSystem
  obtain ⟨Δ₁⟩ := T₁.nonempty_multiAnalyticData
  have hcs := Δ₁.isNearlySymmetricPathFor_complexStructurePath
  refine ⟨⟨rotateClass ψ, rotateTriangle_mem_triangleModuli (fun _ _ =>
    hcs.1.1 0 (left_mem_Icc.2 zero_le_one)) hψ,
    (FurtherProofs.FloerNaturality.isTriangleIndex_rotateClass_iff (T₁.isCurveFamily_curve i)
      (T₁.isCurveFamily_curve j) (T₁.isCurveFamily_curve l) (T₁.transverse i j hij)
      (T₁.transverse i l hil) (T₁.transverse j l hjl)).2 hμ⟩,
    isRegularTriangle_rotate_complexStructure Δ₁ hij hjl hil (by norm_num) ENNReal.ofNat_ne_top hψ
      hreg, ?_⟩
  have him {z : ℂ} (h : 0 < z.im) : z⁻¹.im < 0 := by
    rw [Complex.inv_im]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 h) (Complex.normSq_pos.2 fun h0 => by simp [h0] at h)
  have him' {z : ℂ} (h : z.im < 0) : 0 < z⁻¹.im := by
    rw [Complex.inv_im]
    exact div_pos (neg_pos.2 h) (Complex.normSq_pos.2 fun h0 => by simp [h0] at h)
  rw [crossingRatio_swap_one (T.circle i) (T.circle l), crossingRatio_swap_one (T.circle j)
    (T.circle l)]
  rcases hs with h | h | h
  exacts [Or.inr (Or.inl h), Or.inr (Or.inr (him' h)), Or.inl (him h)]

end Gauges

/-- **The triangles of the circles of a thin triple** are such triangles. -/
theorem isTorusFactor {T : MarkedCircles} (hT : T.IsThinTriple) {p q s : AngleTorus}
    {e : C(closedBall (0 : ℂ) 1, AngleTorus)} (he : e ∈ T.triangles p q s)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)}
    (hw : ∀ z, w z = pointDiffeo.symm (e z)) :
    IsTorusFactor T 0 1 2 (pointDiffeo.symm p) (pointDiffeo.symm q) (pointDiffeo.symm s) w := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  refine ⟨?_, hT.hasRegularTriangles.isRegularTriangle p q s e he w hw, Or.inr (Or.inl ?_)⟩ <;>
    obtain ⟨h, R, q', h0, h1, hq, rfl⟩ := hT.exists_eq
  · obtain ⟨hthin, rfl, rfl, rfl⟩ := isThinTriangle_of_mem_triangles h0 h1 hq he
    obtain ⟨hW, -, -, -, -, -, hμ⟩ := exists_lift_thinTriangle h0 (h1.trans (by norm_num)) hthin hw
    obtain ⟨hs, -, hI⟩ := torusDisc_equation hthin.2 hw
    exact ⟨Quot.mk _ ⟨w, hW⟩, ⟨hW, rfl, fun z hz => (hs z hz).contMDiffWithinAt, hI⟩, hμ⟩
  · have e (s t : Circle) : (velocity (thinLower h) s / velocity torusUpper t).im = -1 := by
      rw [velocity_thinLower, show velocity torusUpper t = Complex.I from
        AngleTorus.deriv_chartAt_snd 1 t]
      simp
    exact (e _ _).trans_lt (by norm_num)

end RefinedNotions.SignedNecks

end
