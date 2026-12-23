import Canon.Tangle.Higher.TangSimplex
import Canon.Lemmas.Bordism.Higher.PBordSimplex
import Canon.Lemmas.Tangle.Higher.LinearSlice
import Canon.Lemmas.Tangle.Higher.Framing

/-!
# Lemmas on the simplices of the spaces of framed tangles

Extensionality for framings and for the simplices `HigherTangle.TangSimplex`.
-/

open scoped Manifold ContDiff

namespace HigherTangle

open HigherBord

/-- Two framings of the same submanifold with the same homotopy are equal. -/
theorem Framing.ext_toFun {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {τ : StableFraming I X W V} {c : ℕ} {M₀ : Set X} {P₀ : Submodule ℝ V}
    {F G : Framing τ c M₀ P₀} (h : ∀ x t, F.toFun x t = G.toFun x t) : F = G := by
  cases F
  cases G
  congr
  funext x t
  exact h x t

variable {r e n l : ℕ} {k : Fin (e + n) → ℕ}

/-- Two simplices of framed tangles are equal when their underlying families of bordisms are
equal and their homotopies agree at every point of every fibre. -/
theorem TangSimplex.ext_framing {σ τ : TangSimplex r e n k l}
    (h : σ.toPBordSimplex = τ.toPBordSimplex)
    (hH : ∀ s v (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre τ.M s) t,
      (σ.framing s).toFun ⟨v, hv⟩ t = (τ.framing s).toFun ⟨v, hv'⟩ t) : σ = τ := by
  obtain ⟨σ₀, F, hF⟩ := σ
  obtain ⟨τ₀, G, hG⟩ := τ
  obtain rfl : σ₀ = τ₀ := h
  have hFG : F = G := funext fun s => Framing.ext_toFun fun x t => hH s x.1 x.2 x.2 t
  subst hFG
  rfl

/-- The homotopy of a simplex of framed tangles may be evaluated at equal parameters. -/
theorem TangSimplex.framing_congr (σ : TangSimplex r e n k l) {s s' : ExtSimplex l} (h : s = s')
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre σ.M s) (hv' : v ∈ fibre σ.M s')
    (t : unitInterval) : (σ.framing s).toFun ⟨v, hv⟩ t = (σ.framing s').toFun ⟨v, hv'⟩ t := by
  subst h
  rfl

/-- The homotopies of equal simplices of framed tangles agree. -/
theorem TangSimplex.framing_congr_simplex {ρ ρ' : TangSimplex r e n k l} (h : ρ = ρ')
    (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : v ∈ fibre ρ.M s)
    (hv' : v ∈ fibre ρ'.M s) (t : unitInterval) :
    (ρ.framing s).toFun ⟨v, hv⟩ t = (ρ'.framing s).toFun ⟨v, hv'⟩ t := by
  subst h
  rfl

/-- The homotopy of a simplex of framed tangles may be evaluated at equal points. -/
theorem TangSimplex.framing_congr_point (σ : TangSimplex r e n k l) (s : ExtSimplex l)
    {v v' : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))} (h : v = v') (hv : v ∈ fibre σ.M s)
    (hv' : v' ∈ fibre σ.M s) (t : unitInterval) :
    (σ.framing s).toFun ⟨v, hv⟩ t = (σ.framing s).toFun ⟨v', hv'⟩ t := by
  subst h
  rfl

end HigherTangle
