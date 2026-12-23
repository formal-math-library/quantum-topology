/-
The product of the shear-bend parameters of the edges round a cusp.
-/
import Canon.Hyperbolic.EnhancedHom
import Canon.Lemmas.Hyperbolic.CrossRatioExchange
import Canon.Lemmas.QuantumTeichmuller.PuncturedBridge.Vertices
import Canon.Lemmas.Surface.VertexCycle

/-!
# The product of the parameters round a cusp

Let `z` send the cusps of a lifted triangulation of a punctured surface to points of `ℂ ∪ {∞}`,
equivariantly for a homomorphism to `PSL(2, ℂ)` under which the stabilisers of cusps have squared
trace `4`.  Then the product of the shear-bend parameters of the edges, each as often as it has
ends at a given vertex, is `1` (Bonahon–Liu, Lemma 39).

## Main results

* `FareySet.IdealTriangulation.IsPatternUnder.prod_squareRatio_zpow_eq_one`.
-/

open Hyperbolic
open Surface (CornerGlued)
open Surface.IdealRealization
open scoped MatrixGroups

namespace FareySet

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] {n : ℕ}
  {T : IdealTriangulation G p cusp ι} {T₀ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3} {vtx : C → Quot (CornerGlued T₀.side)}
  {z : C → OnePoint ℂ} {x : ι → ℂ}

open scoped Classical in
/-- **The product round a cusp.** -/
theorem IsPatternUnder.prod_squareRatio_zpow_eq_one (h : T.IsPatternUnder T₀ π)
    (hvtx : ∀ v x y, IsCorner T.label v x y → vtx v = Quot.mk _ (π (v, x, y)))
    {r : G →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ}
    (hz : ∀ g c, z (g • c) = pslBoundary (r g) (z c)) (hinj : Function.Injective z)
    (hpar : ∀ (c : C) (g : G), g • c = c → ∀ A : SL(2, ℂ),
      QuotientGroup.mk A = r g → (A 0 0 + A 1 1) ^ 2 = 4)
    (hx : ∀ (e : ι) (v₁ v₂ v₃ v₄ : C), T.IsLiftedSquare v₁ v₂ v₃ v₄ →
      T.label s(v₂, v₄) = some e → x e = shearBendRatio (z v₂) (z v₄) (z v₁) (z v₃))
    (hx0 : ∀ e, x e ≠ 0) (w₀ : Quot (CornerGlued T₀.side)) {K : ι → ℤ}
    (hK : ∀ (a b : C) (e : ι), T.label s(a, b) = some e →
      K e = (if vtx a = w₀ then 1 else 0) + (if vtx b = w₀ then 1 else 0)) :
    ∏ e, x e ^ K e = 1 := by
  have := T.isFareyAction
  have hKs : ∀ (f : Fin n) (j : Fin 3), K (T₀.side f j) =
      (if Quot.mk (CornerGlued T₀.side) (f, j) = w₀ then 1 else 0) +
        (if Quot.mk (CornerGlued T₀.side) (f, j + 1) = w₀ then 1 else 0) := by
    intro f j
    obtain ⟨v, a, b, hc, hq⟩ := h.surjective (f, j)
    have hl := h.label_eq v a b hc
    rw [hq] at hl
    rw [hK v a _ hl, hvtx v a b hc, hvtx a b v hc.rotate, h.map_rotate v a b hc, hq]
  obtain ⟨c₀, rfl⟩ := Quot.exists_rep w₀
  obtain ⟨v, a, b, hc, hq⟩ := h.surjective c₀
  obtain ⟨w, g, -, -, hgv, hw, hπ, hper⟩ := h.exists_periodic_fan hc
  rw [hq] at hπ hper
  set σ := cornerPerm T₀.side_le_two h.not_isBoundarySide
  set m := Function.minimalPeriod σ c₀ with hm
  obtain ⟨A, hA⟩ := QuotientGroup.mk_surjective (r g)
  have hsmul : ∀ c, z (g • c) = Matrix.SpecialLinearGroup.toGL A • z c := fun c => by
    rw [hz, ← hA]
    rfl
  have hne : ∀ i, v ≠ w i ∧ w i ≠ w (i + 1) := fun i => by
    obtain ⟨-, e1, e2, -⟩ := hw i
    exact ⟨(show T.IsEdge s(v, w i) from e1).ne, (show T.IsEdge s(w i, w (i + 1)) from e2).ne⟩
  have hsq : ∀ i, x (T₀.side (σ^[i + 1] c₀).1 (σ^[i + 1] c₀).2) =
      shearBendRatio (z v) (z (w (i + 1))) (z (w (i + 2))) (z (w i)) := by
    intro i
    obtain ⟨s1, e1, e2, e3⟩ := hw i
    obtain ⟨s2, e4, e5, e6⟩ := hw (i + 1)
    have hl := h.label_eq v (w (i + 1)) (w (i + 2)) (hw (i + 1))
    rw [hπ (i + 1)] at hl
    refine hx _ (w (i + 2)) v (w i) (w (i + 1)) ⟨?_, ?_, e6, e1, e2, e5, e4⟩ hl
    · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have b1 := hbot (w i)
      have b2 := hbot (w (i + 1))
      have b3 := hbot (w (i + 2))
      simp only [hL] at *
      grind
    · obtain ⟨L, hbot, hL⟩ := exists_linearOrder_sbtw v
      have b1 := hbot (w i)
      have b2 := hbot (w (i + 1))
      have b3 := hbot (w (i + 2))
      simp only [hL] at *
      grind
  have hprod : ∏ i ∈ Finset.range m, x (T₀.side (σ^[i + 1] c₀).1 (σ^[i + 1] c₀).2) = 1 := by
    rw [Finset.prod_congr rfl fun i _ => hsq i]
    refine prod_shearBendRatio_eq_one_of_parabolic (g := A) (hpar v g hgv A hA)
      (P := z v) (w := fun i => z (w i)) (by rw [← hsmul, hgv])
      (fun i e => (hne i).1 (hinj e).symm) (fun i e => (hne i).2 (hinj e).symm) fun i hi => ?_
    rw [hper i hi, hsmul]
  let X : ι → ℂˣ := fun e => Units.mk0 (x e) (hx0 e)
  have hcycle := Surface.prod_range_cornerPerm_eq T₀.side_le_two h.not_isBoundarySide c₀
    fun q => X (T₀.side q.1 q.2)
  have hends := Surface.prod_corners_eq_prod_ends T₀.side_le_two h.not_isBoundarySide
    T₀.side_surjective hKs X
  have hshift : ∏ i ∈ Finset.range m, X (T₀.side (σ^[i + 1] c₀).1 (σ^[i + 1] c₀).2) =
      ∏ i ∈ Finset.range m, X (T₀.side (σ^[i] c₀).1 (σ^[i] c₀).2) := by
    have h1 := Finset.prod_range_succ (fun i => X (T₀.side (σ^[i] c₀).1 (σ^[i] c₀).2)) m
    rw [Finset.prod_range_succ'] at h1
    simp only [hm, Function.iterate_minimalPeriod, Function.iterate_zero_apply] at h1
    rw [hm]
    exact mul_right_cancel h1
  have h1 : ∏ i ∈ Finset.range m, X (T₀.side (σ^[i + 1] c₀).1 (σ^[i + 1] c₀).2) = 1 := by
    apply Units.ext
    rw [Units.coe_prod, Units.val_one]
    exact hprod
  rw [hshift, hcycle, hends] at h1
  have h2 := congrArg Units.val h1
  rw [Units.coe_prod, Units.val_one] at h2
  simpa [X] using h2

end IdealTriangulation

end FareySet
