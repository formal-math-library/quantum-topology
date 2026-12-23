/-
Solutions that pass a page outside the plug, compared with others.
-/
import Canon.Lemmas.MonopoleFloer.Lines.LabelLimits
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageClocks
import Canon.Lemmas.SeibergWitten.VortexSurface.PassageLine
import Canon.Lemmas.SeibergWitten.VortexSurface.ReversedEnds

/-!
# Solutions that pass a page

A solution of the Seiberg-Witten equations passes a page outside a plug. We compare it with other
solutions: three clocks say where a component of their spinors vanishes in a disc across the pages,
and solutions with the same clocks are gauge transforms of each other. Read backwards it is a rigid
trajectory that passes a point.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc.Clocks.IsPassage`: such a solution.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.PageDisc.Clocks.IsPassage.nonempty_passageLine`: the rigid
  trajectory.
-/

open Complex EmbeddedContact.Ends Manifold MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.VortexSurface
open SeibergWitten.MovingPath (contMDiff_gradientForm gradientForm)
open scoped ContDiff Manifold Quaternion Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField.PageDisc.Clocks

section

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {X : F.PageDisc} {O : Set (ℝ × M)} (Z : X.Clocks O)
  {e : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (y : M) → TangentSpace (𝓡 3) y)

/-- The clocks of the path `z`. -/
def mean (z : ℝ → MonopoleFloer.Field M) (i : Fin 3) : ℝ :=
  curvatureMean he u (Z.weight i).1 (gradientForm e (Z.factor i) Z.primitive) z

/-- The solution `s` passes the page in the middle of the disc `X`. Its component in the direction
`ψ` turns once along the circle of radius `ρ`. Where this component vanishes for a solution in `J`,
the last clock is not far behind that of `s`, and the first two say in which direction from the
middle this is. The solutions in `J` whose first two clocks are those of `s` and whose last clock is
not far behind are gauge transforms of `s`. -/
structure IsPassage (ρ : ℝ) (ψ ψ' : ℍ[ℝ]) (J : Set (ℝ → MonopoleFloer.Field M))
    (s : ℝ → MonopoleFloer.Field M) : Prop where
  hasWinding : HasWinding (fun t => let y := X.point (ρ * exp (2 * π * t * I))
    spinorInner (direction he u y) ((s 0).2 y) ψ) 1 1
  lt_of_eq_zero {z : ℝ → MonopoleFloer.Field M} (hz : z ∈ J) (w : ℂ) (hw : ‖w‖ ≤ ρ)
    (h0 : spinorInner (direction he u (X.point w)) ((z 0).2 (X.point w)) ψ = 0) :
    Z.mean he u s 2 - 2 * π < Z.mean he u z 2 ∧ (ρ / 2 ≤ ‖w‖ →
      0 < w.re * (Z.mean he u z 0 - Z.mean he u s 0) + w.im * (Z.mean he u z 1 - Z.mean he u s 1))
  back_ne_zero {z : ℝ → MonopoleFloer.Field M} (hz : z ∈ J) :
    spinorInner (direction he u (F.back (0, 5))) ((z 0).2 (F.back (0, 5))) ψ' ≠ 0
  exists_gaugeField {z : ℝ → MonopoleFloer.Field M} (hz : z ∈ J)
    (h2 : Z.mean he u s 2 - 2 * π ≤ Z.mean he u z 2) (h0 : Z.mean he u z 0 = Z.mean he u s 0)
    (h1 : Z.mean he u z 1 = Z.mean he u s 1) :
    ∃ γ ∈ gaugeGroup M, ∀ t, gaugeField he u γ (z t) = s t

end

variable {D : SliceDatum} {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) D.Slice} {ι : S → D.Slice} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ} {F : PlugField o ι a b c thin T L}
  {X : F.PageDisc} {O : Set (ℝ × D.Slice)} {Z : X.Clocks O}
  {e : Fin 3 → (y : D.Slice) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : D.Slice) → TangentSpace (𝓡 3) y} {ρ : ℝ} {ψ ψ' : ℍ[ℝ]} {ξ : D.Slice → Fin 3 → ℝ}
  {N : Set (ℝ → MonopoleFloer.Field D.Slice)} {x₁ x₂ : MonopoleFloer.Field D.Slice}
  {s : ℝ → MonopoleFloer.Field D.Slice}

/-- **A rigid trajectory that passes a point**: this is the solution `s`, read backwards in the
opposite frame. All trajectories whose component vanishes in the disc, or whose last clock is not
far behind, lead from a label to the one with one point less, and those with the labels of `s` are
in `N`. -/
theorem IsPassage.nonempty_passageLine (ho : AreOpposite e D.frame u D.field 0 0)
    (hs : IsMovingLine he u (fun _ => exactForm D.isLocalFrameOn ξ) x₁ x₂ s)
    (hp : Z.IsPassage he u ρ ψ ψ' {z | z ∈ N ∧
      ∃ y, IsMovingLine he u (fun _ => exactForm D.isLocalFrameOn ξ) y x₂ z ∧
        ∃ γ ∈ gaugeGroup D.Slice, gaugeField he u γ y = x₁} s) (hρ : 0 < ρ)
    (hP : ∃ (P : PhaseAtlas D.frame) (i : Fin P.card), ∀ w, ‖w‖ ≤ ρ → P.weight i (X.point w) ≠ 0)
    {J : Type*} {A : J → ℝ} {lab : GradedLabel (fun l : J × ℕ => A l.1 + l.2) →
      Set (MonopoleFloer.Field D.Slice)} {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {β : ℝ → ℝ}
    {a' δ E : ℝ} (hlab : D.IsClusterLabelling lab w κ β a' δ E) {t : ℝ} (ht : t ∈ Icc 0 1)
    (hw : w t = exactForm D.isLocalFrameOn ξ)
    (hE : ∀ a b, a ≤ b → ∫ t in a..b, fieldNorm e 0 (MonopoleFloer.timeDeriv 1 s t) ^ 2 ≤ E)
    {x : J} {k : ℕ} {d : ℤ} {left right : MonopoleFloer.Field D.Slice}
    (hl : D.IsOnlyPair lab ⟨(x, k + 1), d + 2⟩ ξ left) (hr : D.IsOnlyPair lab ⟨(x, k), d⟩ ξ right)
    {S : ℝ} (hrigid : D.IsRigidLine (fun _ => exactForm D.isLocalFrameOn ξ) S
      (fun (i : Fin 2) t => (Z.weight i.castSucc).1 (-t))
      (fun i => gradientForm e (Z.factor i.castSucc) Z.primitive) left right (reverseField s))
    (hN : ∀ {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2} {v : ℝ → MonopoleFloer.Field D.Slice},
      D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l m v →
      l.degree ≤ m.degree + 2 → (∃ w, ‖w‖ ≤ ρ ∧ D.component ψ (v 0) (X.point w) = 0) ∨
        Z.mean he u s 2 - 2 * π ≤ Z.mean he u (reverseField v) 2 →
      l.label = (m.label.1, m.label.2 + 1) ∧ l.degree = m.degree + 2 ∧
        (m.label = (x, k) → reverseField v ∈ N)) :
    Nonempty (D.PassageLine lab E (X.point 0) ψ ξ x k) := by
  let weight (i : Fin 3) : Weight := ⟨fun t => (Z.weight i).1 (-t),
    (Z.weight i).2.1.comp contDiff_neg, (Z.weight i).2.2.comp_homeomorph (.neg ℝ)⟩
  let test (i : Fin 3) : D.Slice → Fin 3 → ℝ := gradientForm e (Z.factor i) Z.primitive
  have hrev (v : ℝ → MonopoleFloer.Field D.Slice) : reverseField (reverseField v) = v :=
    funext fun t => by simp [reverseField]
  have hT (v : ℝ → MonopoleFloer.Field D.Slice) :
      D.curvatureMeans weight test v = Z.mean he u (reverseField v) := funext fun i => by
    have h1 := curvatureMean_reverseField (he := D.isLocalFrameOn) (he' := he) (z := v)
      ho.symm (weight i).1 (test i)
    simp only [weight, neg_neg] at h1
    exact h1.symm
  have hs' : D.curvatureMeans weight test (reverseField s) = Z.mean he u s := by rw [hT, hrev]
  have hdir : direction D.isLocalFrameOn D.field = direction he u :=
    ho.direction he D.isLocalFrameOn
  have hcomp (v : ℝ → MonopoleFloer.Field D.Slice) (φ : ℍ[ℝ]) (y : D.Slice) :
      D.component φ (v 0) y = spinorInner (direction he u y) ((reverseField v 0).2 y) φ := by
    rw [SliceDatum.component, hdir, reverseField, neg_zero]
    rfl
  -- trajectories with the labels of `s`
  have key {l m : GradedLabel fun l : J × ℕ => A l.1 + l.2} {v : ℝ → MonopoleFloer.Field D.Slice}
      (hv : D.IsLabelledFlow lab (exactPerturbation D.isLocalFrameOn ξ) E l m v)
      (hl' : l.label = (x, k + 1)) (hm' : m.label = (x, k)) (hN : reverseField v ∈ N) :=
    (⟨hN, hrigid.exists_isMovingLine_reverseField ho hs hlab ht hw hl hr hl' hm' hv⟩ :
      reverseField v ∈ {z | z ∈ N ∧ ∃ y,
        IsMovingLine he u (fun _ => exactForm D.isLocalFrameOn ξ) y x₂ z ∧
          ∃ γ ∈ gaugeGroup D.Slice, gaugeField he u γ y = x₁})
  exact ⟨{
    degree := d
    left := left
    right := right
    path := reverseField s
    isOnlyPair_left := hl
    isOnlyPair_right := hr
    isLabelledFlow := ⟨⟨hrigid.isMovingLine.smooth, fun t _ => hrigid.isMovingLine.flow t⟩,
      fun a b hab => (integral_timeDeriv_reverseField (he := he) ho a b).trans_le
        (hE _ _ (neg_le_neg hab)), hlab.isLabelling.eventually_mem hrigid.isMovingLine.smooth
          hrigid.isNondegenerate_left.1.smooth hrigid.isMovingLine.tendsto_atBot hl.mem,
      hlab.isLabelling.eventually_mem hrigid.isMovingLine.smooth
        hrigid.isNondegenerate_right.1.smooth hrigid.tendsto_atTop hr.mem⟩
    weight := weight
    test := test
    contMDiff_test := fun i =>
      contMDiff_gradientForm (Z.contMDiff_factor i) Z.contMDiff_primitive he
    isRigidLine := { hrigid with
      neg_half_le := le_rfl
      eq_left := fun _ => rfl
      eq_right := fun _ => rfl
      isNondegenerate_left := hrigid.isNondegenerate_left
      isNondegenerate_right := hrigid.isNondegenerate_right }
    level := Z.mean he u s 2 - 2 * π
    level_lt := by
      rw [hs']
      linarith [Real.pi_pos]
    point := X.point
    continuous_point := X.continuous_point
    point_zero := rfl
    inner := ρ / 2
    outer := ρ
    inner_pos := half_pos hρ
    inner_lt := half_lt_self hρ
    exists_weight_ne_zero := hP
    hasWinding := by
      simp only [hcomp, hrev]
      exact hp.hasWinding
    label_eq := fun {l m v} hv hlm h => by
      rw [hT] at h
      obtain ⟨h1, h2, -⟩ := hN hv hlm h
      exact ⟨h1, h2⟩
    lt_of_eq_zero := fun {l m v} hv hl' hm' hlm w hw h0 => by
      obtain ⟨-, -, h1⟩ := hN hv hlm.le (.inl ⟨w, hw, h0⟩)
      simp only [hs', hT]
      exact hp.lt_of_eq_zero (key hv hl' hm' (h1 hm')) w hw (by rwa [← hcomp])
    other := F.back (0, 5)
    unit := ψ'
    exists_eq := fun {l m v} hv hl' hm' hlm h => by
      rw [hT] at h
      obtain ⟨-, -, h1⟩ := hN hv hlm.le (.inr h)
      simp only [hs', hT, hcomp]
      refine ⟨hp.back_ne_zero (key hv hl' hm' (h1 hm')), fun h2 h3 => ?_⟩
      obtain ⟨γ, hγ, h4⟩ := hp.exists_gaugeField (key hv hl' hm' (h1 hm')) h h2 h3
      refine ⟨γ, hγ, fun t => ?_⟩
      rw [← congrFun (hrev v) t, reverseField, ho.gaugeField he D.isLocalFrameOn, h4]
      rfl }⟩

end SeibergWitten.HeegaardPlug.PlugField.PageDisc.Clocks
