/-
Rigid solutions near the surfaces of the rigid discs of a generic Heegaard diagram.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExistsLines
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.StillReferences
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.SurfaceEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Proofs.UniformDiscSurfaces
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SurfaceLine

/-!
# Rigid solutions for the rigid discs

For all fine fields there is a moving field that follows a given rigid disc of a generic Heegaard
diagram, and there are solutions near the surface of the disc for large multiples of this field.
They lead from the label of one end of the disc to that of the other one, and the degree falls by
one.

## Main results

* `SeibergWitten.HeegaardPlug.exists_holds_exists_areLines`: the surfaces and the solutions.
* `SeibergWitten.HeegaardPlug.exists_holds_exists_label`: the labels of the solutions.
-/

open ContinuousLog Filter FloerAnalysis FloerAnalysis.Duality FloerAnalysis.GenericCurves
open HeegaardFloer Manifold Metric MonopoleFloer FurtherProofs.MonopoleKnot Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff ENNReal Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {E : HeegaardFloer.AnalyticDiagram o} {c : OpenPartialHomeomorph E.Surface ℂ} {T L : ℝ}
  (hE : IsGenericDiagram E) (hD : IsPlugDiagram E.upper E.lower c T)
  (hz : c.symm 0 = E.basepoint) {thin : ℕ → Set (E.Surface × ℝ)}
  {F : ∀ n, PlugField (-o) E.inclusion E.upper E.lower c (thin n) T L} (hF : IsThinning F)
  (hcl : ∀ n, (F n).HasClasses E.upperBody E.lowerBody) (ht : (F 0).HasTime)
  (hv : ∀ᶠ n in atTop, (F n).IsVariant (F n).handles (F n).toExactField L 0)
  (hwind : ∀ y ∈ (F 0).short.image (F 0).short.radius, ‖(F 0).winding y‖ < 1 / 2)
  {m : Y → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm1 : ∀ y, m y ⬝ᵥ m y = 1)
  {w : ℝ} (hw : 0 < w)
  {A : ℕ → Set Y} {P : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ → E.Surface}
  {ν : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ₀ : ℝ}
  (hA : IsAligning F w A P ν ε δ δ₀)
  {x' : E.spinGenerators s → Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ}
  (hx' : ∀ x j, P j (x' x j) ∈ SymmetricProductSpace.points x.1.1)
include hE hD hz hF hcl ht hv hwind hm hm1 hw hA hx'

/-- **The solutions near the surface of a rigid disc** exist for all fine fields. -/
theorem exists_holds_exists_areLines {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    {x y : E.spinGenerators s} {i : ℤ} {u : C(closedBall (0 : ℂ) 1, E.SymProduct)}
    (hu : IsRigidDisc E.upper E.lower E.basepoint x.1.1 y.1.1 i u) :
    ∃ (j : ℕ) (D : RegularDisc p E.upper E.lower (c.symm 0) x.1.1 y.1.1 u 1)
      (H : Fin 1 → StripClock (fun ζ => stripForm u (ζ.re, ζ.im)) (c.symm '' closedBall 0 1))
      (κ ℓ δ₁ η₁ : ℝ) (C : ℕ → ℝ) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ)
      (K : ℝ → (ℝ → ℝ) → (ℝ → ℝ) → ℝ), j = i ∧ D.AreClocks H ∧ 0 < κ ∧ 0 < ℓ ∧ δ₁ ≤ 1 / 10 ∧
      η₁ ≤ 1 / 4 ∧ (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) ∧
      ∀ ρ, (F 0).IsFine ρ → HoldsForFineFields F w A P ν ε δ fun {n d H' _ _} η N => ∀ G G₀ Q,
        N.IsStar η x' G G₀ Q → Q.direction = m →
        (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) → ∃ G₂ v, N.IsStill η y' G₂ ∧
          ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
            (fun y => (⟨y, v y⟩ : TangentBundle (𝓡 3) Y)) ∧ (∀ y, v y ≠ 0) ∧
          direction N.isFrame v = m ∧ ∀ k : ℕ, (k + j : ℕ) < T →
            ∃ (R : N.RigidSurface (K d H'.stretch H'.radius) κ ℓ C η
                (fun ζ => stripForm u (ζ.re, ζ.im)) v (G x) G₂ x.1.1 k (k + j) 1 δ₁ η₁)
              (x₁ x₂ : ℝ → MonopoleFloer.Field Y) (z : ℝ → ℝ → MonopoleFloer.Field Y),
                R.HasClocks H ∧ R.still.IsRigidSurface R.cutoff R.unit
                  (fun _ : Unit => R.tube) (fun _ => k) (fun _ => k) (fun _ => k + j)
                  (fun _ => (F n).short.rotation 0) R.ends
                  (N.surface (fun ζ => stripForm u (ζ.re, ζ.im)) R.curve) R.σ R.weight R.test ∧
                R.HasEnds y.1.1 ∧ R.AreLines y.1.1 ρ x₁ x₂ z := by
  have : CompactSpace E.Surface := INV.compactSpace_surface E.isDiagram
  have : ConnectedSpace E.Surface := connectedSpace_iff_univ.2
    ((dense_compl_iUnion_range hD.isCurveFamily_lower).closure_eq ▸ hD.isConnected_lower.closure)
  have hgen (x : E.spinGenerators s) :
      x.1.1 ∈ (torus fun j => range (E.upper j)) ∩ torus fun j => range (E.lower j) :=
    ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨δ₁, η₁, hδ₁, hη₁, hlines⟩ := exists_areLines (o := -o) (ι := E.inclusion) (L := L) hD
    (by simpa using hE.genus_pos)
  obtain ⟨j, D, H, κ, ℓ, C, _, y', K, hj, hH, hκ, hℓ, -, hy', -, hsurf⟩ :=
    exists_holds_exists_uniformSurface hE hD hz hF hcl hv hwind hw hA hx' hp hp' hu
      (lt_min hδ₁ (by norm_num : (0 : ℝ) < 1 / 10)) (lt_min hη₁ (by norm_num : (0 : ℝ) < 1 / 4))
  have hends := hA.holds_hasEnds hF hD ht hv hw D.isWhitneyDisk D.hasExponentialEnds hκ hℓ (hx' x)
    hy' hm hm1
  refine ⟨j, D, H, κ, ℓ, min δ₁ (1 / 10), min η₁ (1 / 4), C, y', K, hj, hH, hκ, hℓ,
    min_le_right _ _, min_le_right _ _, hy', fun ρ hρ => ?_⟩
  refine ((hsurf.exists_scale.and hends).and
    (hA.holds_exists_page_eq hF hD hw (hgen x) (hx' x))).mono
      fun {n d H' μ B} η N _ ⟨⟨⟨_, hsurf⟩, hends⟩, hd, hμ0, hB, _⟩ G G₀ Q hG hQm hs => ?_
  have hcore : H'.core < B := by
    linarith [H'.le_radius 0 le_rfl, H'.strictMono_radius.monotone (by linarith : 0 ≤ d + 1)]
  obtain ⟨⟨G₂, hG₂⟩, v, hv, hv0, hvm, -, hR⟩ := hsurf G G₀ Q hG hs
  refine ⟨G₂, v, hG₂, hv, hv0, hvm.trans hQm, fun k hk => ?_⟩
  obtain ⟨R, hRH, hRR, -⟩ := hR G₂ hG₂ k hk
  have hRe := hends R (hvm.trans hQm) (hG.isStill x) hG₂
  obtain ⟨H₁, h1, h2, h3⟩ := hRe 0
  obtain ⟨H₂, h4, h5, h6⟩ := hRe 1
  obtain ⟨x₁, x₂, z, h⟩ := hlines R (min_le_left _ _) (min_le_left _ _) hw hμ0 hcore hv0 hv
    ((hF.isFine_iff n).2 hρ) ⟨h1, h2⟩ ⟨h4, h5⟩ (by
      rintro p (rfl | rfl)
      exacts [⟨h3.1, hgen x, h3.2⟩, ⟨h6.1, hgen y, h6.2⟩])
  exact ⟨R, x₁, x₂, z, hRH, hRR, hRe, h⟩

/-- **The solutions near the surfaces of discs** lead from the label of the late end of the surface
to that of the early end, and the degree falls by the number of clocks. -/
theorem exists_holds_exists_label (hshort : ∀ t, (F 0).density ((F 0).short (t, 0)) = 1)
    (hL : ∀ x : E.spinGenerators s, (F 0).action x.1.1 < L) (hLT : L ≤ T) :
    ∃ ε₀ > 0, ∀ ρ < ε₀, (F 0).IsFine ρ → ∀ Z : Set E.Surface, IsClosed Z →
    Disjoint Z (c.symm '' closedBall 0 1) →
    (∀ p ∈ Manifold3.circleSet E.upper ∩ Manifold3.circleSet E.lower, Disjoint Z (chartDisc p ρ)) →
    (∀ f : E.Surface → ℂ, Continuous f → (∀ p, f p ≠ 0) → HasLogOn f Z → HasLogOn f univ) →
    ∀ (x y : E.spinGenerators s) (y' : Fin (E.genus + 1 - 1) ⊕ Fin (E.genus + 1 - 1) → ℝ),
    (∀ j, P j (y' j) ∈ SymmetricProductSpace.points y.1.1) →
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ _} η N => ∀ G G₀ Q, N.IsStar η x' G G₀ Q →
      Q.direction = m → (Q.opposite.datum 0).IsOver o s (.refl (𝓡 3) Y ∞) →
      ∀ {K κ ℓ δ₁ η₁ : ℝ} {C : ℕ → ℝ} {q : ℂ → E.SymProduct} {v : (y : Y) → TangentSpace (𝓡 3) y}
        {G₂ : ExactField (-o)} {k l i : ℕ}
        (R : N.RigidSurface K κ ℓ C η q v (G x) G₂ x.1.1 k l i δ₁ η₁),
        direction N.isFrame v = m → N.IsStill η y' G₂ → k < T → l < T →
        ∀ {x₁ x₂ : ℝ → MonopoleFloer.Field Y} {z : ℝ → ℝ → MonopoleFloer.Field Y},
        R.AreLines y.1.1 ρ x₁ x₂ z → ∀ a : ℝ, (F n).action x.1.1 + k ≤ a →
        (F n).action y.1.1 + l ≤ a → ∀ᶠ r in atTop, ∀ D,
          (F n).HasLabelDegrees Q (fun x : E.spinGenerators s => x.1.1) (fun x => (G x).field) ρ r Z
            D →
          let lab := (F n).gradedSet m ρ r a D fun x : E.spinGenerators s => x.1.1
          let B := Q.opposite.datum r
          ∃ (left right : MonopoleFloer.Field Y)
            (l' : Fin 2 → GradedLabel fun l : E.spinGenerators s × ℕ => (F n).action l.1.1.1 + l.2),
            (l' 0).label = (y, l) ∧ (l' 1).label = (x, k) ∧ left ∈ lab (l' 0) ∧
            right ∈ lab (l' 1) ∧ (l' 0).degree = (l' 1).degree + i ∧
            B.IsRigidLine (fun t => R.perturbation r (-t)) (Real.log r ^ 2 + 23)
              (fun i t => R.weight i (-t)) R.test left right (reverseField (z r)) := by
  have hgen (x : E.spinGenerators s) :
      x.1.1 ∈ (torus fun j => range (E.upper j)) ∩ torus fun j => range (E.lower j) :=
    ⟨x.1.2.2, x.1.2.1⟩
  obtain ⟨ε₀, hε₀, hstill⟩ := exists_holds_exists_isReference_still (s := s) hE hD hz hF hcl ht hv
    hwind hshort hL hLT hm hm1 hw hA
  refine ⟨ε₀, hε₀, fun ρ hρ hfine Z hZ hZ1 hZ2 hZ3 x y y' hy' => ?_⟩
  refine ((hstill ρ hρ hfine Z hZ hZ1 hZ2 hZ3 y (x' y) y' (hx' y) hy').and
    (.of_eventually (Q := fun {n _ _ _ _} _ _ => (F n).IsThin)
      ((hF.eventually_isThin hD.lt).mono fun n hn _ => hn))).mono ?_
  rintro n d H μ B η N - ⟨hstill, hthin⟩ G G₀ Q hG rfl hs K κ ℓ δ₁ η₁ C q v G₂ k l i R hv hG₂ hk hl
    x₁ x₂ z hR a hka hla
  filter_upwards [hR.eventually_exists_label (gen := fun x : E.spinGenerators s => x.1.1) hm1
    hka hla hG.isFieldPath hG.frame_eq hv, hstill (G y) G₂ G₀ Q (hG.isStill y) hG₂ hG.frame_eq
      hG.form_eq hG.isFieldPath hG.isFitting rfl hs (fun x => (G x).field) (fun _ => G₂.field) rfl
        rfl] with r h1 h2 D hD
  exact h1 D (hD.isGraded hm1 hthin ((hF.isFine_iff n).2 hfine) hZ1 hZ2 hgen x hk a)
    (hD.isGraded_of_isReference hm1 ((hF.isFine_iff n).2 hfine) hZ1 hZ2 hgen
      (v' := fun _ => G₂.field) hl (fun z i h => h2 l z i h) a)

end SeibergWitten.HeegaardPlug
