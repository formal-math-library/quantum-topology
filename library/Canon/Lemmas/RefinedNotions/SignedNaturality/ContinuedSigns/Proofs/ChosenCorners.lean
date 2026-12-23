/-
Regular families near one whose rigid triangles are regular at some corners only, with signs.
-/
import Canon.Lemmas.FloerTheory.SignedRectangles.Configurations
import Canon.Lemmas.FloerAnalysis.SURG.Plus.WeightedSums
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.LimitSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.WeightedContinuation
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.ClassCharacter
import Canon.Lemmas.RefinedNotions.SignedNaturality.HatCounts.Proofs.AbsoluteRule
import Canon.Lemmas.FurtherProofs.FloerNaturality.ChosenCorners.Proofs.NearbyFamilies

/-!
# Signed triangles at chosen corners

On a diagram with one basepoint let a family over the triangle have no triangles of negative index
and bounded multiplicities, and let those of index zero be regular at some triples of corners, where
the classes of index zero that avoid the basepoint and are nowhere negative are bounded.  Then for
all paths near those at the vertices every generic property holds for a family with these paths that
has the rigid triangles of the given one at these corners that avoid the basepoint, with the same
classes and the same signs.

## Main definitions

* `RefinedNotions.HaveSameTriangles`: families with the same signed triangles at some corners.

## Main results

* `RefinedNotions.HaveSameTriangles.levelCount_eq`: their weighted numbers of triangles.
* `RefinedNotions.eventually_haveSameTriangles`: families with a limit.
* `RefinedNotions.exists_nhds_generic_haveSameTriangles`: generic families near a given one.
* `RefinedNotions.exists_nhds_generic_triangles_eq`: their numbers of triangles with absolute signs.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsTamedTriangleFamily)
open FloerTheory.SignedRectangles (levelCount)
open FloerAnalysis.Orientation (IsTamedPath isTamedPath_of_isNearlySymmetricPathFor)
open RefinedNotions.SignedNaturality (AreCrossing ClassCharacter SignRule absoluteRule
  triangleOrientation)
open FurtherProofs.FloerNaturality (isNearlySymmetricThrough_refl isTriangleFamilyThrough_refl
  isTriangleFamily_of_refl)

noncomputable section

namespace RefinedNotions

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac {K | IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)
  (E : Set (D.Generator i j × D.Generator j l × D.Generator i l)) (m : Fin D.k)

/-- The rigid triangles of the families `K₀` and `K` at the corners in `E` that avoid the basepoint
are in bijection, with the same classes and the same signs. -/
def HaveSameTriangles
    (K₀ K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ c ∈ E, ∀ ψ : D.TriClass c.1 c.2.1 c.2.2,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    IsTriangleMultiplicity (D.w m) ψ 0 →
    ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ) (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ) ∧
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, o.triangleSign K ψ (e u) = o.triangleSign K₀ ψ u

variable {o E m}

/-- **Equal signed numbers of triangles** that avoid the basepoint, with any weights of the
classes. -/
theorem HaveSameTriangles.levelCount_eq
    {K₀ K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (h : HaveSameTriangles o E m K₀ K) {x : D.Generator i j} {y : D.Generator j l}
    {v : D.Generator i l} (hE : (x, y, v) ∈ E) (w : D.TriClass x y v → ℤ) :
    levelCount (fun t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K x y v =>
        w t.1.1 * o.triangleSign K t.1.1 t.2.1) (fun t => IsTriangleMultiplicity (D.w m) t.1.1) 0 =
      levelCount (fun t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) K₀ x y v =>
        w t.1.1 * o.triangleSign K₀ t.1.1 t.2.1)
          (fun t => IsTriangleMultiplicity (D.w m) t.1.1) 0 :=
  finsum_rigidTriangles_eq (P := fun ψ => IsTriangleMultiplicity (D.w m) ψ 0)
    (s₀ := fun ψ u => w ψ * o.triangleSign K₀ ψ u) (s := fun ψ u => w ψ * o.triangleSign K ψ u)
    fun ψ hψ hn => (h _ hE ψ hψ hn).imp fun _ he => ⟨he.1, fun u hu => congrArg (w ψ * ·)
      (he.2 u hu)⟩

variable (o) (Δ : MultiAnalyticData D) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
  [Subsingleton (Fin D.k)] (m₀ : Fin D.k) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {A : Set (D.Generator i j)} {B : Set (D.Generator j l)} {C : Set (D.Generator i l)}
  (hA : HasPositiveIndexOn D (J₀ 0) A) (hB : HasPositiveIndexOn D (J₀ 1) B)
  (hC : HasPositiveIndexOn D (J₀ 2) C) {R : ℝ}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
  {M : ℕ} (h0 : ∀ x ∈ A, ∀ y ∈ B, ∀ v ∈ C, ∀ ψ : D.TriClass x y v,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, ∀ μ,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ)
  (hE : E ⊆ A ×ˢ B ×ˢ C)
  (hreg : ∀ c ∈ E, ∀ ψ : D.TriClass c.1 c.2.1 c.2.2,
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) →
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ, IsRegularTriangle p K₀ (torus (range ∘ D.curve i))
      (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) c.1.1 c.2.1.1 c.2.2.1 u)
  (hM : ∀ c ∈ E, ∀ ψ : D.TriClass c.1 c.2.1 c.2.2,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    IsTriangleMultiplicity (D.w m₀) ψ 0 →
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
    ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ))

include hij hjl hil hJ₀ m₀ hp hp' hA hB hC hK₀ h0 hE hreg hM

omit hJ₀ hK₀ in
/-- **Families with a limit** are eventually tamed and have the rigid triangles of the limit at the
chosen corners. -/
theorem eventually_haveSameTriangles {τ : ℕ → ℝ}
    {J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {K : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hlim : IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric R atTop τ J K 0 J₀ K₀) :
    ∀ᶠ n in atTop, IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (K n) ∧ HaveSameTriangles o E m₀ K₀ (K n) := by
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  let T : ∀ c : E, Set (D.TriClass c.1.1 c.1.2.1 c.1.2.2) := fun c =>
    {ψ | (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)) ∧
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0}
  -- triangles in bounded classes at the chosen corners subconverge
  have hcpt : ∀ (c : E) {τ : ℕ → ℝ} {J : ℕ → Fin 3 → _} {K : ℕ → _},
      IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric R atTop τ J K 0 J₀ K₀ →
      ∀ (φ : ℕ → ℕ) (ψ : ℕ → D.TriClass c.1.1 c.1.2.1 c.1.2.2) (u : ℕ → _), Tendsto φ atTop atTop →
        (∀ n, ψ n ∈ T c ∧ u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K (φ n)) (ψ n)) →
        ∃ θ : ℕ → ℕ, StrictMono θ ∧ ∃ ψ₀ ∈ T c, ∃ w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ₀,
          Tendsto (u ∘ θ) atTop (𝓝 w) := fun ⟨c, hc⟩ τ J K hlim φ ψ u hφ hψ => by
    obtain ⟨hx, hy, hv⟩ := hE hc
    obtain ⟨θ, hθ, c₀, hev, w, hw, ht⟩ := hlim.exists_subseq_tendsto_triangle
      (T := fun _ : ℝ => D.Surface) (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hF
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil m₀ hA hB
      hC (fun x hx y hy v hv ψ ⟨u, hu⟩ hle μ hμ => h0 x hx y hy v hv ψ hle u hu μ hμ) hx hy hv
      (fun n => (hψ n).1.1) hφ (fun n => (hψ n).2) fun n => ⟨0, le_rfl, (hψ n).1.2⟩
    obtain ⟨n, rfl⟩ := hev.exists
    exact ⟨θ, hθ, _, (hψ (θ n)).1, w, hw, ht⟩
  have key : ∀ c : E, ∀ᶠ n in atTop, ∀ ψ ∈ T c,
      ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ ψ,
          o.triangleSign (K n) ψ (e u) = o.triangleSign K₀ ψ u := fun c => by
    obtain ⟨n₀, hn₀⟩ := ((hlim.const atTop).eventually_ncard_eq (T := fun _ : ℝ => D.Surface)
      (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞) hF
      (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) (fun _ => rfl) (empty_subset _) hij hjl hil hp hp'
      (fun ψ hψ => hψ.2) (fun ψ hψ => hreg c c.2 ψ hψ.1 hψ.2) (hcpt c (hlim.const atTop))).exists
    exact eventually_exists_bijOn_triangleModuli Δ hij (fun ψ hψ => (hn₀ ψ hψ).1)
      (fun ψ hψ u hu => exists_tendsto_triangleSign_eq (T := fun _ : ℝ => D.Surface)
        (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
        (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) o hlim hF (fun _ => rfl) (empty_subset _) hij hjl
        hil hp hp' hψ.2 hu (hreg c c.2 ψ hψ.1 hψ.2 u hu)) (hcpt c hlim)
  filter_upwards [eventually_all.2 key, hlim.family, eventually_isTamedTriangleFamily
    (T := fun _ : ℝ => D.Surface) (h := fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
    (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface _) hlim hF (fun _ => rfl) i j l] with n hn hK hT
  refine ⟨hT, fun c hc ψ hψ hw => ?_⟩
  by_cases hψM : ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (M : ℤ)
  · exact hn ⟨c, hc⟩ ψ ⟨hψM, hψ⟩
  · -- unbounded classes have no triangles
    have hemp : ∀ {J₁ J₂ J₃ L}, IsTriangleFamilyThrough (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric J₁ J₂ J₃ R L →
        triangleModuli 𝓘(ℝ, Fin D.d → ℂ) L ψ = ∅ := fun hL =>
      eq_empty_iff_forall_notMem.2 fun u hu => hψM (hM c hc ψ hψ hw
        (Δ.multiplicity_nonneg_of_trianglePoint (isTriangleFamily_of_refl Δ hL) ψ ⟨⟨u, hu⟩⟩))
    rw [hemp hK, hemp hlim.base_family]
    exact ⟨id, bijOn_id ∅, fun _ hu => hu.elim⟩

/-- **Generic families near a given one** have its rigid triangles at the chosen corners that avoid
the basepoint, with the same classes and the same signs. -/
theorem exists_nhds_generic_haveSameTriangles (hR : 1 ≤ R) :
    ∃ O : Fin 3 → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ k, O k ∈ 𝓝 (J₀ k)) ∧
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k)) →
        (∀ k, J k ∈ O k) → ∀ Q, HoldsForGenericTriangleFamily (range ∘ D.curve i)
            (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1)
            (J 2) Q →
          ∃ K, Q K ∧ IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
            (torus (range ∘ D.curve l)) K ∧ HaveSameTriangles o E m₀ K₀ K := by
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  obtain ⟨O₀, hO₀, O, hO, h⟩ := exists_nhds_forall_generic hF (empty_subset _) i j l hR
    (fun k => isNearlySymmetricThrough_refl Δ (hJ₀ k)) (isTriangleFamilyThrough_refl Δ hK₀)
    (Z := fun K => IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K ∧ HaveSameTriangles o E m₀ K₀ K)
    (eventually_haveSameTriangles o Δ hij hjl hil m₀ hp hp' hA hB hC h0 hE hreg hM)
  have hV : (dataAt hF (mem_univ 0) (empty_subset _)).nearDiagonal = Δ.nearDiagonal := image_id _
  have hB' : (dataAt hF (mem_univ 0) (empty_subset _)).marked = Δ.marked := image_id _
  refine ⟨O, hO, fun J hJ hJO Q hQ => ?_⟩
  obtain ⟨K, hK, hcount⟩ := h 0 (mem_of_mem_nhds hO₀) (mem_univ _) J
    (fun k => by rw [hV]; exact hJ k) (fun k => by rw [pullbackPath_refl]; exact hJO k) Q
    (by rw [hV, hB']; exact hQ)
  have hpull : pullbackFamily (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) K = K :=
    funext fun z => congrFun (pullbackPath_refl fun _ => K z) 0
  rw [hpull] at hcount
  exact ⟨K, hK, hcount⟩

/-- **Generic families near a given one** have its numbers of rigid triangles that avoid the
basepoint at the chosen corners, with their absolute signs twisted by a character of classes. -/
theorem exists_nhds_generic_triangles_eq (hR : 1 ≤ R)
    (hc : AreCrossing ![D.curve i, D.curve j, D.curve l]) (χ : ClassCharacter D.Surface D.d) :
    ∃ O : Fin 3 → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ k, O k ∈ 𝓝 (J₀ k)) ∧
      ∀ J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J k)) →
        (∀ k, J k ∈ O k) → ∀ Q, HoldsForGenericTriangleFamily (range ∘ D.curve i)
            (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1)
            (J 2) Q →
          ∃ K, Q K ∧ ∀ c ∈ E, ∀ m,
            ((absoluteRule D.Surface D.d).twist χ).triangles m K c.1 c.2.1 c.2.2 =
              ((absoluteRule D.Surface D.d).twist χ).triangles m K₀ c.1 c.2.1 c.2.2 := by
  obtain ⟨I, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := (Δ.pairData i j hij).exists_isNearlySymmetric
  have hex : AreCrossing ![D.curve i, D.curve j, D.curve l] ∧
      ∃ J, IsTamedPath (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) J :=
    ⟨hc, J₀ 0, isTamedPath_of_isNearlySymmetricPathFor hdiag hg (hc.isSmoothFamily 0).1
      (hc.isSmoothFamily 1).1 (hc.isSmoothFamily 0).2 (hc.isSmoothFamily 1).2 hVT (hJ₀ 0)⟩
  obtain ⟨O, hO, h⟩ := exists_nhds_generic_haveSameTriangles (triangleOrientation hex.1
    hex.2.choose_spec hex.2.choose hex.2.choose) Δ hij hjl hil hJ₀ m₀ hp hp' hA hB hC hK₀ h0 hE hreg
    hM hR
  refine ⟨O, hO, fun J hJ hJO Q hQ => ?_⟩
  obtain ⟨K, hK, -, hs⟩ := h J hJ hJO Q hQ
  refine ⟨K, hK, fun c hcE m => ?_⟩
  obtain rfl : m = m₀ := Subsingleton.elim _ _
  -- the numbers of the rule are those of the orientation
  have e (L : D.FamilyOn) : ((absoluteRule D.Surface D.d).twist χ).triangles m L c.1 c.2.1 c.2.2 =
      levelCount (fun t : Weighted.Triangle (D.curve i) (D.curve j) (D.curve l) L c.1 c.2.1 c.2.2 =>
        χ.triangle t.1.1 * (triangleOrientation hex.1 hex.2.choose_spec hex.2.choose
          hex.2.choose).triangleSign L t.1.1 t.2.1)
        (fun t => IsTriangleMultiplicity (D.w m) t.1.1) 0 :=
    finsum_congr fun t => congrArg (_ * ·) (dif_pos hex)
  exact (e K).trans ((hs.levelCount_eq hcE fun ψ => χ.triangle ψ).trans (e K₀).symm)

end RefinedNotions
