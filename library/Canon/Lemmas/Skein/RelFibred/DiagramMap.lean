/-
The diagram map of a bundle of intervals with framed points on its boundary.
-/
import Canon.Lemmas.Skein.Fibred.SmoothlyFibred
import Canon.Lemmas.Skein.RelFibred.CollaredFraming
import Canon.Lemmas.Skein.RelFibred.CollaredLift
import Canon.Lemmas.Skein.RelFibred.FramingValue
import Canon.Lemmas.Skein.RelFibred.SkeinRelation
import Canon.Lemmas.Skein.RelFibred.TrivialUnion
import Canon.Lemmas.SurfaceDiagram.SmoothRelMulticurve

/-!
# The relative diagram map

Let `p : W → F` and `s : F → W` form a smooth bundle of intervals with zero section over a
surface with boundary, `W` an oriented three-manifold, with framed points `ξ i` on the boundary
of `W` in standard position with respect to half-plane charts `χ i` of `F`
(`Skein.RelFibred.IsStandardEnds`).  The value of relative framed links
(`Skein.RelFibred.IsRelLinkValue`) is the same at the two ends of a family of links with
collared rectangles, satisfies the Kauffman relation on skein triples of such links and is
multiplied by `-(A² + A⁻²)` when a trivial component is added.  It therefore defines a linear
map from the relative skein module of `W` to the module of link diagrams of the surface, marked
on its boundary away from the shadows of the centres of the framed points.  This map sends the
class of a framing of the part of the zero section over a smooth relative multicurve to a power
of `-A³` times the class of the multicurve, read as a link diagram without crossings.

## Main results

* `Skein.RelFibred.exists_linearMap_of_isRelLinkValue`: the relative diagram map with given values
  at the links with collared rectangles.
* `Skein.RelFibred.exists_linearMap_relShadow`: the relative diagram map.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred SurfaceDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] [T2Space W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]
  {p : W → F} {s : F → W} {k : ℕ} {ξ : Fin k → ℝ → W}
  {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- **The relative diagram map of a choice of values.**  Let `p : W → F` and `s : F → W` form a
smooth bundle of intervals with zero section over a surface with boundary, `W` an oriented
three-manifold with framed points in standard position on its boundary.  Let `V` be a function of
subsets whose value at every relative framed link with collared rectangles is the value of this
link.  Then there is a linear map from the relative skein module of `W` to the module of link
diagrams of `F`, marked by the boundary points which are not shadows of the centres of the framed
points, which takes the value `V L` at the class of every such link `L`, and which sends the class
of every framing of the part of the zero section over a smooth relative multicurve `C` to a power of
`-A³` times the class of any link diagram without crossings whose curves are those of `C`. -/
theorem exists_linearMap_of_isRelLinkValue (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) {R : Type*} [CommRing R] {A : Rˣ} {Bd : Set F}
    (hBd : Bd = (𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0})
    (V : Set W → LoopSkein Surface.BoundsSmoothDisk R A Bd)
    (hV : ∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
      IsRelLinkValue I R A Surface.BoundsSmoothDisk o p s ξ χ (bandSet b ∪ arcSet a)
        (V (bandSet b ∪ arcSet a))) :
    ∃ Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R] LoopSkein Surface.BoundsSmoothDisk R A Bd,
      (∀ (δ : ℝ) (n m : ℕ) (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
        IsRelLinkParam I univ ξ b a → IsCollared s χ δ a →
        Φ (Directed.RelSkeinModule.mk o univ ξ R A (bandSet b ∪ arcSet a)) =
          V (bandSet b ∪ arcSet a)) ∧
      ∀ (C : Set F) (L : Set W), Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
        Directed.IsRelFramingOf I univ ξ L (s '' C) →
        ∀ D : SurfaceDiagram Bd, D.carrier = C → D.crossings = ∅ →
          ∃ m : ℤ, Φ (Directed.RelSkeinModule.mk o univ ξ R A L) =
            (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk Surface.BoundsSmoothDisk R A D := by
  subst hBd
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hps : IsSectioned I (𝓡∂ 2) p s := hE.isSectioned
  have hT : ∀ C : Set F, Surface.BoundsSmoothDisk C → Surface.BoundsSmoothDisk C := fun _ h => h
  obtain ⟨f, hf⟩ := exists_linearMap_of_isCollared hE hξ hst hsrc o A V
    (fun δ n m b a hba hcol => hba.isRelLinkValue_eq hp hps hst hT hcol
      (hV δ n m _ _ (hba.2.2 0 ⟨le_rfl, zero_le_one⟩) (hcol 0 ⟨le_rfl, zero_le_one⟩))
      (hV δ n m _ _ (hba.2.2 1 ⟨zero_le_one, le_rfl⟩) (hcol 1 ⟨zero_le_one, le_rfl⟩)))
    (fun δ φ hφ n m b a h hc hover hunder n₀ m₀ b₀ a₀ h₀ hc₀ n₁ m₁ b₁ a₁ h₁ hc₁ e1 e2 e3 e4
        e5 => IsRelLinkValue.eq_of_crossing hp hps hst hξ hφ h hc hover hunder
      ⟨n₀, m₀, b₀, a₀, h₀, rfl⟩ ⟨n₁, m₁, b₁, a₁, h₁, rfl⟩ e1 e2 e3 e4 e5 (hV δ n m b a h hc)
      (hV δ n₀ m₀ b₀ a₀ h₀ hc₀) (hV δ n₁ m₁ b₁ a₁ h₁ hc₁))
    (fun δ n m b a h hc n' m' b' a' h' hc' hU =>
      IsRelLinkValue.eq_of_trivialUnion hp hps hst hT h hc hU (hV δ n m b a h hc)
        (hV δ n' m' b' a' h' hc'))
  refine ⟨f, hf, fun C L hC hL D hD h0 => ?_⟩
  obtain ⟨C', δ, n, m, b, a, hiso, hpar, hcol, hcore, hmk⟩ :=
    exists_collared_framing hE hξ hst hsrc o R A hC hL
  have hC' := hiso.isSmoothRelMulticurve hC
  obtain ⟨D', hD', h0'⟩ := SurfaceDiagram.exists_carrier_eq_of_isSmoothRelMulticurve hC'
  obtain ⟨k', hk'⟩ := IsRelLinkValue.exists_zpow_smul_of_framing hp hps hst hT hpar hcol
    hcore hD' (hV δ n m b a hpar hcol)
  have hDD : D.IsotopicB D' := by
    rw [isotopicB_iff_smoothIsotopicRelBoundary hC.even_ncard.1 h0 h0', hD, hD']
    exact hiso
  refine ⟨k', ?_⟩
  rw [hmk, hf δ n m b a hpar hcol, hk', LoopSkein.mk_eq_of_isotopic _ R A hDD]

/-- **The relative diagram map.**  Let `p : W → F` and `s : F → W` form a smooth bundle of
intervals with zero section over a surface with boundary, `W` an oriented three-manifold with
framed points in standard position on its boundary.  There is a linear map from the relative
skein module of `W` to the module of link diagrams of `F` which sends the class of every framing
of the part of the zero section over a smooth relative multicurve `C` to a power of `-A³` times
the class of any link diagram without crossings whose curves are those of `C`. -/
theorem exists_linearMap_relShadow (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ Φ : Directed.RelSkeinModule o univ ξ R A →ₗ[R] LoopSkein Surface.BoundsSmoothDisk R A
        ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
      ∀ (C : Set F) (L : Set W), Surface.IsSmoothRelMulticurve {x : F | ∃ i, s x = ξ i 0} C →
        Directed.IsRelFramingOf I univ ξ L (s '' C) →
        ∀ D : SurfaceDiagram ((𝓡∂ 2).boundary F \ {x : F | ∃ i, s x = ξ i 0}),
          D.carrier = C → D.crossings = ∅ →
          ∃ m : ℤ, Φ (Directed.RelSkeinModule.mk o univ ξ R A L) =
            (((-(A ^ 3)) ^ m : Rˣ) : R) • LoopSkein.mk Surface.BoundsSmoothDisk R A D := by
  classical
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hT : ∀ C : Set F, Surface.BoundsSmoothDisk C → Surface.BoundsSmoothDisk C := fun _ h => h
  obtain ⟨Φ, -, hΦ⟩ := exists_linearMap_of_isRelLinkValue hI hE hξ hst hsrc o (A := A) rfl
    (fun L => if h : ∃ x, IsRelLinkValue I R A Surface.BoundsSmoothDisk o p s ξ χ L x then
      h.choose else 0)
    fun δ n m b a h hc => by
      have hex := exists_isRelLinkValue (R := R) (A := A) hp hE.isSectioned hst hT hξ h hc
      simp only [dif_pos hex]
      exact hex.choose_spec
  exact ⟨Φ, hΦ⟩

end Skein.RelFibred
