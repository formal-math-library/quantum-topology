/-
Framed representatives of triangles exist.
-/
import Canon.FloerAnalysis.MultiDiagram
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FramedTriple
import Canon.Lemmas.FloerAnalysis.TRI.ComplexStructureFamily
import Canon.Lemmas.RefinedNotions.SignedNaturality.JoinedTriangles.StaticTriangles
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.TriangleFrames

/-!
# Framed representatives of triangles exist

In coordinates along a triangle the zero section has a representative that stands still near the
three corners.  A gauge of it stands still there, too, so the frame in the gauge is there its limit,
and with a potential of the speeds of the crossings the representative is framed.

## Main results

* `RefinedNotions.isFramedTriangle_withFrame`: a representative in a gauge that stands still.
* `RefinedNotions.exists_isFramedTriangle`: every class of triangles has a framed representative.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.Orientation FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint cornerRep IsOverTriangle
  IsTriangleStatic)

noncomputable section

namespace RefinedNotions

section Manifold

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {r : StripRep d X} {k : ℤ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {G S : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {R R' M : ℝ}

/-- **A representative in a gauge** is framed if both stand still near the three corners. -/
theorem isFramedTriangle_withFrame (hr : IsOverTriangle r K ψ)
    (hst : IsTriangleStatic r K Jab Jbc Jac R) (hG : IsTriangleGauge F r x y v k G)
    (hGst : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ≤ -R', G (s, t) = G (s, -R') ∧ G (s, -t) = G (s, R') ∧
      G (cornerPoint (s, t)) = G (cornerPoint (s, -R'))) (hR : R ≤ M) (hR' : R' ≤ M) :
    IsFramedTriangle F (withFrame r G S) x y v k M := by
  obtain ⟨-, -, -, -, -, hx, hv, hy⟩ := hr
  have key : ∀ {q : StripRep d X} {H : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {z : X} {σ : ℤˣ}
      {L : ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}, q.HasEnd z σ →
      ConvergesAtEnd (fun p => (q.frameInChart z p).comp (H p)) L σ →
      (∀ s ∈ Icc (0 : ℝ) 1, ∃ a b, ∀ t, M ≤ ((σ : ℤ) : ℝ) * t → q.map (s, t) = q.map (s, a) ∧
        q.frame (s, t) = q.frame (s, a) ∧ H (s, t) = H (s, b)) →
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t, M ≤ ((σ : ℤ) : ℝ) * t →
        q.map (s, t) = z ∧ q.frame (s, t) * H (s, t) = L s := by
    intro q H z σ L hq hL h s hs t ht
    obtain ⟨a, b, hab⟩ := h s hs
    obtain ⟨e1, e2, e3⟩ := hab t ht
    obtain ⟨f1, f2⟩ := IsGauge.mul_eq_of_static hq hL hs ht fun t' ht' =>
      ⟨(hab t' ht').1.trans e1.symm, (hab t' ht').2.1.trans e2.symm,
        (hab t' ht').2.2.trans e3.symm⟩
    refine ⟨f1, ?_⟩
    rwa [frameInChart_eq, f1, chartDeriv_self, ContinuousLinearMap.one_def,
      ContinuousLinearMap.id_comp] at f2
  have hneg : ∀ {t : ℝ}, M ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * t ↔ t ≤ -M := fun {t} => by
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
    exact le_neg
  refine ⟨hst.1.trans hR, hG.map_smul_I, hG.edge_one, hG.edge_lower, hG.edge_upper,
    fun s hs t ht => ?_, fun s hs t ht => ?_, fun s hs t ht => ?_⟩
  · refine key hx hG.left (fun s hs => ⟨-R, -R', fun t ht => ?_⟩) s hs t (hneg.2 ht)
    have ht' := hneg.1 ht
    obtain ⟨⟨e1, e2, -⟩, -⟩ := hst.2 s hs t (by linarith)
    exact ⟨e1, e2, (hGst s hs t (by linarith)).1⟩
  · refine key (q := cornerRep r K) (H := G ∘ cornerPoint) hy hG.corner
      (fun s hs => ⟨-R, -R', fun t ht => ?_⟩) s hs t (hneg.2 ht)
    have ht' := hneg.1 ht
    obtain ⟨-, -, e1, e2, -⟩ := hst.2 s hs t (by linarith)
    exact ⟨e1, e2, (hGst s hs t (by linarith)).2.2⟩
  · refine key hv hG.right (fun s hs => ⟨R, R', fun t ht => ?_⟩) s hs t (by simpa using ht)
    have ht' : M ≤ t := by simpa using ht
    obtain ⟨-, ⟨e1, e2, -⟩, -⟩ := hst.2 s hs (-t) (by linarith)
    have e3 := (hGst s hs (-t) (by linarith)).2.1
    rw [neg_neg] at e1 e2 e3
    exact ⟨e1, e2, e3⟩

end Manifold

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D) {i j l : Fin n}

include Δ in
/-- **Framed representatives exist** over every class of triangles. -/
theorem exists_isFramedTriangle (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {F : FramedTriple (d := D.d) (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l))} (hF : F.ExtendsLocally)
    {x y v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x y v) :
    ∃ (k : ℤ) (R : ℝ) (r : StripRep D.d (SymmetricProductSpace D.Surface D.d)),
      IsFramedTriangle F r x y v k R ∧ ∀ K, IsComplexFamily K → IsOverTriangle r K ψ := by
  have hK := Δ.isTriangleFamily_complexStructure i j l
  have hsm : ∀ m c, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => D.curve m c (Circle.exp θ) :=
    fun m c => (D.curve_isSmoothEmbedding m c).contMDiff.comp contMDiff_circleExp
  obtain ⟨r, R, h₀, hst⟩ := exists_isTriangleStatic (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.isCurveFamily_curve l) (hsm i) (hsm j) (hsm l) hK
    (D.transverse i j hij) (D.transverse j l hjl) (D.transverse i l hil)
    (torus_inter_inter_eq_empty D.d_pos (D.no_triple_point i j l hij hjl hil)) ψ
  obtain ⟨k, G, hG, hGst⟩ := exists_triangle_gauge hF h₀ fun _ _ _ _ => rfl
  obtain ⟨R₁, hR₁⟩ := hGst _ (hst R le_rfl)
  obtain ⟨R₂, S, hS, hSs⟩ :=
    exists_static_trianglePotential (F.ab.angle x) (F.bc.angle y) (shiftEnd k (F.ac.angle v))
  have hfr := isFramedTriangle_withFrame (S := S) h₀ (hst R le_rfl) hG hR₁
    ((le_max_left _ R₁).trans (le_max_left _ R₂)) ((le_max_right _ R₁).trans (le_max_left _ R₂))
  exact ⟨k, _, _, hfr, fun K hK => hfr.isOverTriangle h₀ hG.contDiffOn (fun p hp => hG.isUnit hp)
    hS.contDiffOn (hSs.mono (le_max_right _ _)) hK⟩

end RefinedNotions
