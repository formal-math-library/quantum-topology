/-
Immersed triangles of index zero have a sign.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.ModuliSpace
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.RigidTriangle
import Canon.Lemmas.FloerAnalysis.HS.ProductRegular
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.TRI.DiagramTriangleCharts
import Canon.Lemmas.FloerAnalysis.TRI.RegularTriangleModuli
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularOpen

/-!
# Immersed triangles have signs

A holomorphic triangle of a triple diagram that is immersed in coordinates of the surface, with
corners whose turns add up, has index zero and no infinitesimal deformation.  So it is cut out
transversally, and every coherent system of orientations gives it a sign.

## Main results

* `StatementNotions.exists_hasTriangleSign_of_immersed`: the sign.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Complex HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open HeegaardFloer.ClassMaslov (turn)

noncomputable section

namespace StatementNotions

variable {n : ℕ} {N : MultiDiagram n} (Δ : MultiAnalyticData N) {i j l : Fin n} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l)
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d)}
  (hab : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jab)
  (hbc : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jbc)
  (hac : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric Jac)
  {T : ℝ}
  (hfam : IsTriangleFamily (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric Jab Jbc Jac T fun _ =>
      complexStructure (SymmetricProductSpace N.Surface N.d))
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ N.curve j)) (torus (range ∘ N.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ N.curve i)) (torus (range ∘ N.curve l))}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin N.d → ℂ) (SymmetricProductSpace N.Surface N.d))}
  {G : Set (N.Generator i j)} (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
  (hK : (fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) ∈ 𝒦)
  {x : N.Generator i j} {y : N.Generator j l} {v : N.Generator i l} {ψ : N.TriClass x y v}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace N.Surface N.d)}
  (hu : u ∈ triangleModuli 𝓘(ℝ, Fin N.d → ℂ)
    (fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) ψ)

include hij hjl hil hab hbc hac hfam hK hu in
/-- **An immersed triangle whose corners add up has a sign** in every coherent system. -/
theorem exists_hasTriangleSign_of_immersed {h : Fin N.d → ℂ → N.Surface} {O : Fin N.d → Set ℂ}
    {χ : Fin N.d → ℂ → OpenPartialHomeomorph N.Surface ℂ} {w : Fin N.d → ℂ → ℂ}
    (hχ : ∀ k, IsImmersedChart (h k) (O k) (χ k))
    (hwc : ∀ k, ContinuousOn (w k) (closedBall 0 1))
    (hwO : ∀ k, MapsTo (w k) (closedBall 0 1) (O k))
    (hdisj : Pairwise (Function.onFun Disjoint fun k => (h k ∘ w k) '' closedBall 0 1))
    (huw : ∀ z, u z = SymmetricProductSpace.mk fun k => h k (w k z))
    {σa σb σc : ℝ → Fin N.d → Circle} {La Lb Lc : ℝ → Fin N.d → ℝ}
    (hσa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k, N.curve i k (σa t k) = h k (w k (exp (t * I))))
    (hσc : ∀ t ∈ Icc (π / 2) π, ∀ k, N.curve l k (σc t k) = h k (w k (exp (t * I))))
    (hσb : ∀ t ∈ Icc π (3 * π / 2), ∀ k, N.curve j k (σb t k) = h k (w k (exp (t * I))))
    (hLac : ∀ k, ContinuousOn (fun t => La t k) (Icc (-(π / 2)) (π / 2)))
    (hLcc : ∀ k, ContinuousOn (fun t => Lc t k) (Icc (π / 2) π))
    (hLbc : ∀ k, ContinuousOn (fun t => Lb t k) (Icc π (3 * π / 2)))
    (hLa : ∀ t ∈ Icc (-(π / 2)) (π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (N.curve i k) (σa t k)) =
        exp ((2 * La t k : ℝ) * I))
    (hLc : ∀ t ∈ Icc (π / 2) π, ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (N.curve l k) (σc t k)) =
        exp ((2 * Lc t k : ℝ) * I))
    (hLb : ∀ t ∈ Icc π (3 * π / 2), ∀ k,
      turn (chartVelocity (χ k (w k (exp (t * I)))) (N.curve j k) (σb t k)) =
        exp ((2 * Lb t k : ℝ) * I))
    {mx my mv : Fin N.d → ℤ}
    (hmx : ∀ k, Lb (3 * π / 2) k - La (-(π / 2)) k + mx k * π ∈ Ioo 0 π)
    (hmy : ∀ k, Lc π k - Lb π k + my k * π ∈ Ioo 0 π)
    (hmv : ∀ k, Lc (π / 2) k - La (π / 2) k + mv k * π ∈ Ioo 0 π)
    (hm : ∀ k, mv k = mx k + my k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      o.HasTriangleSign (fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) ψ u ε ∧
        o.triangleSign (fun _ => complexStructure (SymmetricProductSpace N.Surface N.d)) ψ u = ε :=
      by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  obtain ⟨m, e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace N.Surface N.d) :=
    (he i j hij).isClosedEmbedding.isEmbedding.comapMetricSpace e
  set J₀ : TriangleFamilySpace (range ∘ N.curve i) (range ∘ N.curve j) (range ∘ N.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T := ⟨_, hfam⟩
  have hS : FarFloer.Signs.IsTriangleSetting (torus (range ∘ N.curve i)) (torus (range ∘ N.curve j))
      (torus (range ∘ N.curve l)) x.1 y.1 v.1 Jab Jbc Jac fun _ =>
        complexStructure (SymmetricProductSpace N.Surface N.d) :=
    FarFloer.Signs.isTriangleSetting_of_ends x.2 y.2 v.2 hab.1 hbc.1 hac.1 hfam.1
      (fun z hz => (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩)
      hfam.2.2.1 hfam.2.2.2.1 hfam.2.2.2.2 fun _ _ _ _ _ _ hc =>
        (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hc J₀ 0
  have hW := hu.1
  have hsm := Δ.isSmoothTriangle_of_mem hij hjl hil hab hbc hac (J := J₀) hu
  obtain ⟨Φ, Ψ, V, W, ρ, R, hΦ, ξ, hξ⟩ := Δ.hasTriangleCharts hij hjl hil hab hbc hac hp' T J₀
    _ _ _ u hsm
  obtain ⟨_, hco⟩ := (Δ.hasTriangleCoefficients hij hjl _ _ _ T).exists_const hΦ J₀ 0
  have hsq : ∀ z ∈ puncturedTriangle, ∀ (q : SymmetricProductSpace N.Surface N.d)
      (v : TangentSpace 𝓘(ℝ, Fin N.d → ℂ) q), J₀.1 z q (J₀.1 z q v) = -v := fun z hz =>
    (hfam.2.1 z hz).1.2.1.1 0 ⟨le_rfl, zero_le_one⟩
  have hball : ball (0 : ℂ) 1 ⊆ puncturedTriangle := fun z hz =>
    ⟨ball_subset_closedBall hz, fun h => by rcases h with rfl | rfl | rfl <;> simp at hz⟩
  have hzero := puncturedMap_eq_zero_of_section hΦ (J := fun _ : EuclideanSpace ℝ (Fin 0) => J₀.1)
    (c := 0) (fun z hz => hsq z (hball hz)) hsm.2.1 hsm.2.2 hξ
  have hd₀ := ((Punctured.contDiffOn_puncturedMap hp hp' hco).contDiffAt
    ((Punctured.isOpen_puncturedDomain hp hp' isOpen_univ ρ).mem_nhds
      (mem_puncturedDomain_of_isTriangleSection hΦ.radius_pos
        (mem_univ (0 : EuclideanSpace ℝ (Fin 0))) hξ))).differentiableAt (by simp)
  have hindex := isTriangleIndex_immersedTriangle hχ hwc hwO hdisj huw hW (N.isCurveFamily_curve i)
    (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) 1 1 1 hσa hσc hσb hLac hLcc hLbc hLa hLc hLb
    hmx hmy hmv hm
  have hFred := Δ.hasTriangleFredholm hij hjl hil hab hbc hac hp hp' T J₀ _ _ _ u hsm Φ Ψ V W ρ R
    hΦ ξ hξ
  have hInd := Δ.hasTriangleFredholmIndex hij hjl hil hab hbc hac hp hp' T J₀ _ _ _ u hsm hW 0
    hindex Φ Ψ V W ρ R hΦ ξ hξ
  have hsl := fderiv_comp_inr_eq_slice hd₀
  rw [hsl] at hFred hInd
  have hbij := bijective_fderiv_slice_productTriangle hp hp' hχ hwc hwO hdisj
    (N.isCurveFamily_curve i) (N.isCurveFamily_curve j) (N.isCurveFamily_curve l) 1 1 1 hσa hσc hσb
    hLac hLcc hLbc hLa hLc hLb hmx hmy hmv hm hΦ hco huw hξ hzero hFred hInd
  exact FarFloer.Signs.exists_hasTriangleSign_of_bijective o hS hK hp hp' hu hΦ hξ
    ⟨FarFloer.Signs.rep_mem_triangleSections_of_moduli Δ hij hjl hil hab hbc hac hfam hu hΦ hξ,
      hzero⟩ hbij

end StatementNotions

end
