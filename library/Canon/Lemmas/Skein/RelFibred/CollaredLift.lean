/-
The collared universal property of the relative skein module over standard ends.
-/
import Canon.Lemmas.Skein.RelFibred.CollaredForm
import Canon.Lemmas.Skein.Relative.EndNormal.AllEnds

/-!
# Functions of collared links over standard ends

Let `p : W → F` be a bundle of intervals with zero section `s` over a surface with boundary and
let the framed points `ξ i` be in standard position with respect to half-plane charts `χ i` of
the surface, so small that the zero section over the domain of each `χ i` lies in the domain of
one chart of `W`.  A function of subsets which is constant along the families of collared
relative framed links (`Skein.RelFibred.IsCollared`) and satisfies the two skein relations for
collared links is induced by a linear map on the relative skein module
(`Skein.RelFibred.exists_linearMap_of_isCollared`).  So an invariant of relative framed links
need only be defined, and its properties shown, for links which are flat collar bands near all
their ends.

This is `Skein.exists_linearMap_of_isCollaredBelow` for the collar bands of the charts, which
are collars of the whole framed points (`Skein.RelFibred.IsStandardEnds.isChartCollar_flatCollar`).
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **The collared universal property over standard ends.**  Let the framed points be in
standard position, with charts `χ i` so small that the zero section over the domain of each of
them lies in the domain of one chart of `W`.  Let `Φ` be a function of subsets with values in a
module which is constant along the families of collared relative framed links and satisfies
the two skein relations for collared links: for a collared link with a crossing in an oriented
ball and two collared links which are its smoothings, and for a collared link and a collared
link which is its union with a trivial component.  Then a linear map on the relative skein
module takes the value `Φ L` at the class of every collared link `L`. -/
theorem exists_linearMap_of_isCollared (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s)
    (hξ : IsFramedPoints I univ ξ) (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) {R : Type*} [CommRing R] (A : Rˣ) {M : Type*}
    [AddCommGroup M] [Module R M] (Φ : Set W → M)
    (hiso : ∀ (δ : ℝ) (n m : ℕ) (b : ℝ → Fin n → ℝ × ℝ → W) (a : ℝ → Fin m → ℝ × ℝ → W),
      IsRelFamily I univ ξ b a → (∀ u ∈ Icc (0 : ℝ) 1, IsCollared s χ δ (a u)) →
      Φ (bandSet (b 0) ∪ arcSet (a 0)) = Φ (bandSet (b 1) ∪ arcSet (a 1)))
    (htriple : ∀ (δ : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → W), IsOrientedBall o φ →
      ∀ (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
      (IsCrossStrip b φ overStrip ∨ IsArcCrossStrip a φ overStrip) →
      (IsCrossStrip b φ underStrip ∨ IsArcCrossStrip a φ underStrip) →
      ∀ (n₀ m₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → W) (a₀ : Fin m₀ → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b₀ a₀ → IsCollared s χ δ a₀ →
      ∀ (n₁ m₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → W) (a₁ : Fin m₁ → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b₁ a₁ → IsCollared s χ δ a₁ →
      (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) →
      (bandSet b₀ ∪ arcSet a₀) ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall) →
      (bandSet b₁ ∪ arcSet a₁) ∩ φ '' standardBall =
        φ '' (inftySmoothing ∩ standardBall) →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b₀ ∪ arcSet a₀) \ φ '' standardBall →
      (bandSet b ∪ arcSet a) \ φ '' standardBall =
        (bandSet b₁ ∪ arcSet a₁) \ φ '' standardBall →
      Φ (bandSet b ∪ arcSet a) = (A : R) • Φ (bandSet b₀ ∪ arcSet a₀) +
        ((A⁻¹ : Rˣ) : R) • Φ (bandSet b₁ ∪ arcSet a₁))
    (hunion : ∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
      ∀ (n' m' : ℕ) (b' : Fin n' → ℝ × ℝ → W) (a' : Fin m' → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b' a' → IsCollared s χ δ a' →
      Directed.IsRelTrivialUnion o univ ξ (bandSet b ∪ arcSet a) (bandSet b' ∪ arcSet a') →
      Φ (bandSet b' ∪ arcSet a') = -(((A : R) * (A : R) +
        ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • Φ (bandSet b ∪ arcSet a))) :
    ∃ f : Directed.RelSkeinModule o univ ξ R A →ₗ[R] M,
      ∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
      f (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
        Φ (bandSet b ∪ arcSet a) := by
  choose x₀ hx₀ using hsrc
  -- rectangles which are collared at all the framed points are collared
  have key : ∀ {ε : ℝ}, 0 < ε → ∀ {n m : ℕ} {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W},
      IsRelLinkParam I univ ξ b a →
      IsCollaredBelow ξ (fun i => collarMap I (x₀ i) fun q =>
        extChartAt I (x₀ i) (flatCollar s (χ i) 1 q)) k ε m a →
      IsCollared s χ (min ε (1 / 4)) a := fun hε _ _ _ _ hp hq =>
    isCollared_of_isCollarEnd hst hx₀ hp hε fun i j e hje => hq i i.2 j e hje
  obtain ⟨f, hf⟩ := exists_linearMap_of_isCollaredBelow o hξ
    (fun i => hst.isChartCollar_flatCollar hE i (hx₀ i)) A le_rfl Φ
    (fun ε hε n m b a hba h => hiso _ n m b a hba fun u hu => key hε (hba.2.2 u hu) (h u hu))
    (fun ε hε φ hφ n m b a hp hq ho hu n₀ m₀ b₀ a₀ hp₀ hq₀ n₁ m₁ b₁ a₁ hp₁ hq₁ g1 g2 g3 g4 g5 =>
      htriple _ φ hφ n m b a hp (key hε hp hq) ho hu n₀ m₀ b₀ a₀ hp₀ (key hε hp₀ hq₀)
        n₁ m₁ b₁ a₁ hp₁ (key hε hp₁ hq₁) g1 g2 g3 g4 g5)
    (fun ε hε n m b a hp hq n' m' b' a' hp' hq' hu =>
      hunion _ n m b a hp (key hε hp hq) n' m' b' a' hp' (key hε hp' hq') hu)
  exact ⟨f, fun δ n m b a hp hcol => hf δ hcol.1 n m b a hp fun i _ j e hje =>
    hcol.isCollarEnd hξ hst hx₀ hje⟩

end Skein.RelFibred
