/-
The rigid triangles of bounded multiplicity and their signs are those of the limit.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.LevelLimit
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.LimitSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.WeightedContinuation

/-!
# Signed triangles in the limit

Let families over the triangle for nearby surfaces have a limit, as for the count of rigid triangles
of bounded multiplicities.  Eventually there are bijections between the rigid triangles of the limit
and those of the families that keep the signs.

## Main results

* `RefinedNotions.eventually_exists_bijOn_of_le`, `RefinedNotions.eventually_exists_bijOn`: the
  bijections.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsTamedTriangleFamily)

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {Δ : MultiAnalyticData D} {i j l : Fin N}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac {K | IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)]
  {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} {p : ℝ≥0∞} [Fact (1 ≤ p)] {R : ℝ}
  {ι : Type*} {𝔩 : Filter ι} [𝔩.IsCountablyGenerated] {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hσ : ∀ x, h a₀ x = σ x)
  (hWV : W ⊆ Δ.nearDiagonal) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
  (hC : HasPositiveIndexOn D (J₀ 2) C) {M : ℕ}
  (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ →
    0 ≤ μ ∧ (μ = 0 → IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1 u))
include hlim hF hσ hWV hij hjl hil hp hp' m₀ hA hB hC h0

/-- **Bijections that keep the signs.**  Eventually, in each class of index zero of bounded
multiplicities, the triangles of the families are in bijection with those of the limit. -/
theorem eventually_exists_bijOn_of_le :
    ∀ᶠ n in 𝔩, ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign (K n) ψ (e u) = o.triangleSign K₀ ψ u := by
  rcases 𝔩.eq_or_neBot with rfl | _
  · exact eventually_bot
  obtain ⟨o₀, ho₀⟩ := ((hlim.const 𝔩).eventually_ncard_eq_of_le hF hσ hWV hij hjl hil hp hp' m₀ hA
    hB hC h0).exists
  have key : ∀ (x : A) (y : B) (v : C), ∀ᶠ n in 𝔩, ∀ ψ ∈ {ψ : D.TriClass x.1 y.1 v.1 |
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0},
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign (K n) ψ (e u) = o.triangleSign K₀ ψ u := fun x y v => by
    refine eventually_exists_bijOn_triangleModuli Δ hij (s := fun n => o.triangleSign (K n))
      (s₀ := o.triangleSign K₀) (fun ψ hψ => (ho₀ x x.2 y y.2 v v.2 ψ hψ.1 hψ.2).1)
      (fun ψ hψ u hu => exists_tendsto_triangleSign_eq o hlim hF hσ hWV hij hjl hil hp hp' hψ.2
        hu ((h0 x x.2 y y.2 v v.2 ψ hψ.1 u hu 0 hψ.2).2 rfl)) fun o c u ho hc => ?_
    obtain ⟨φ, hφ, c₀, hev, w, hw, ht⟩ := hlim.exists_subseq_tendsto_triangle hF hσ hWV hij hjl hil
      m₀ hA hB hC (fun x hx y hy v hv ψ ⟨u, hu⟩ hle μ hμ => (h0 x hx y hy v hv ψ hle u hu μ hμ).1)
      x.2 y.2 v.2 (fun n => (hc n).1.1) ho (fun n => (hc n).2) fun n => ⟨0, le_rfl, (hc n).1.2⟩
    obtain ⟨n, rfl⟩ := hev.exists
    exact ⟨φ, hφ, _, (hc (φ n)).1, w, hw, ht⟩
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  filter_upwards [eventually_all.2 fun x => eventually_all.2 fun y => eventually_all.2 (key x y)]
    with n hn x hx y hy v hv ψ hψ hψ0
  exact hn ⟨x, hx⟩ ⟨y, hy⟩ ⟨v, hv⟩ ψ ⟨hψ, hψ0⟩

/-- **Bijections at a bounded multiplicity.**  Let `M` bound the classes of index zero through the
corners in `B'` that are nowhere negative and have a multiplicity in `Λ` at `q`.  Eventually, in
each class of index zero with a multiplicity in `Λ`, the triangles of the families are in bijection
with those of the limit, with the same signs. -/
theorem eventually_exists_bijOn {q : D.Surface} {Λ : Set ℤ} {B' : Set (D.Generator j l)}
    (hM : ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))
    (hB' : B' ⊆ B := by exact subset_rfl) :
    ∀ᶠ s in 𝔩, ∀ x ∈ A, ∀ y ∈ B', ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      (∃ n ∈ Λ, IsTriangleMultiplicity q ψ n) →
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K s) ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign (K s) ψ (e u) = o.triangleSign K₀ ψ u := by
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hF.isOpen_params a₀ hF.base_mem
  filter_upwards [eventually_exists_bijOn_of_le o hlim hF hσ hWV hij hjl hil hp hp' m₀ hA hB hC h0,
    hlim.tendsto_param.eventually (ball_mem_nhds a₀ hr), hlim.family]
    with s hs hsr hK x hx y hy v hv ψ hψ hn
  by_cases hψM : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
  · exact hs x hx y (hB' hy) v hv ψ hψM hψ
  · -- a class with a triangle is nowhere negative, hence bounded
    have hempty : ∀ {a J₁ J₂ J₃ L}, a ∈ ball a₀ r →
        IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric J₁ J₂ J₃ R L →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ = ∅ := fun ha hL =>
      eq_empty_iff_forall_notMem.2 fun u hu => hψM (hM x hx y hy v hv ψ hψ hn fun z hz k hk =>
        (multiplicity_nonneg hF hWV hrU ha hL hu (Δ.marked_finite_and_off.2 z hz) hk).1)
    rw [hempty hsr hK, hempty (mem_ball_self hr) hlim.base_family]
    exact ⟨id, bijOn_id ∅, fun _ hu => hu.elim⟩

end RefinedNotions
