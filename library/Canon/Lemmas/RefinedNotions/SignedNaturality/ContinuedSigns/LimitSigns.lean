/-
The continuation of a rigid triangle to nearby surfaces has its sign.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.ContinuedSign
import Canon.Lemmas.RefinedNotions.SignedNaturality.ContinuedSigns.JointTaming

/-!
# Signs of triangles in the limit

Let families over the triangle for nearby surfaces have a limit for the surface of the data.  They
are eventually tamed, and near a regular triangle of index zero of the limit there is eventually
exactly one triangle of its class, which has its sign.

## Main results

* `RefinedNotions.eventually_triangleSign_eq_of_regular`: signs near a regular triangle.
* `RefinedNotions.eventually_isTamedTriangleFamily`: the families are tamed.
* `RefinedNotions.exists_tendsto_triangleSign_eq`: the continuation has the same sign.
-/

open scoped Manifold ContDiff Topology ENNReal
open Metric Set Function Filter FloerAnalysis HeegaardFloer FurtherTheory.FloerNaturality
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsTamedTriangleFamily)
open Supplements.TriangleRatio (Settles)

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
  {J₀ : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {K₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {R : ℝ}
  {ι : Type*} {𝔩 : Filter ι}
  {K : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {T : P → Type}
  [∀ a, TopologicalSpace (T a)] [∀ a, ChartedSpace ℂ (T a)] [∀ a, RiemannSurface (T a)]
  [∀ a, Nonempty (T a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ T a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ), 𝓘(ℝ, Fin D.d → ℂ)⟯
    SymmetricProductSpace (T a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : T a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set P} {a₀ : P} {W : Set (SymmetricProductSpace D.Surface D.d)}
  {σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ T a₀} {τ : ι → P}
  {J : ι → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hlim : IsTriangleFamilyLimit Φ Δ.nearDiagonal Δ.metric R 𝔩 τ J K a₀ J₀ K₀)
  (hF : IsTrivialisedFamily h Φ Δ.metric g' U a₀ W) (hσ : ∀ x, h a₀ x = σ x)
  (hWV : W ⊆ Δ.nearDiagonal)
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {c : D.TriClass x y v}
  (hc0 : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c 0)
  {u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  (hu₀ : u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K₀ c)
  (hreg : IsRegularTriangle p K₀ (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
    (torus (range ∘ D.curve l)) x.1 y.1 v.1 u₀)

include hij hjl hil hp hp' hc0 hu₀ hreg in
/-- **Signs near a regular triangle.**  Triangles that tend to a regular one of index zero, for
families tamed together with its own that converge to it, have eventually its sign. -/
theorem eventually_triangleSign_eq_of_regular
    (hJ₀ : ∀ k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J₀ k))
    (hK₀ : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J₀ 0) (J₀ 1) (J₀ 2) R K₀)
    (h : ∀ n, AreTamedTogether (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) K₀ (K n))
    (hlim : ComeTogether (𝔩 ×ˢ 𝓟 puncturedTriangle) (fun k => K k.1 k.2) fun k => K₀ k.2)
    {u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : Tendsto u 𝔩 (𝓝 u₀)) (hmem : ∀ᶠ n in 𝔩, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c ∧
      Settles (E := Fin D.d → ℂ) x.1 y.1 v.1 (u n)) :
    ∀ᶠ n in 𝔩, o.triangleSign (K n) c (u n) = o.triangleSign K₀ c u₀ := by
  obtain ⟨Φ, Ψ, V, W, ρ, R', hΦ, ξ, hξ, hzero, hbij⟩ := exists_chart_bijective Δ hij hjl hil hp hp'
    (hJ₀ 0) (hJ₀ 1) (hJ₀ 2) hK₀ hc0 hu₀ hreg
  obtain ⟨N', e, he⟩ := Δ.exists_isStripTarget
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) :=
    (he j i hij.symm).isClosedEmbedding.isEmbedding.comapMetricSpace e
  exact eventually_triangleSign_eq hp hp' hΦ (fun T hT q hq =>
    ⟨_, Δ.exists_straightening hij hjl (hJ₀ 0) hT hq⟩) h hlim hξ hbij o x.2 y.2 v.2
    (he j i hij.symm) hu₀ (Δ.triangle_regularity hij hjl hil (hJ₀ 0) (hJ₀ 1) (hJ₀ 2) hK₀ hu₀) hzero
    hu hmem

include hlim hF hσ

/-- **The families are eventually tamed** for the three tori. -/
theorem eventually_isTamedTriangleFamily (i j l : Fin N) :
    ∀ᶠ n in 𝔩, IsTamedTriangleFamily (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) (K n) := by
  filter_upwards [hlim.family, hlim.tendsto_param.eventually
    (eventually_areTamedTogether (i := i) (j := j) (l := l) (R := R) hF hσ)] with n hn ha
  have := (ha _ _ _ _ hlim.base_family hn).isTamedTriangleFamily 1
  rwa [mixedFamily_of_one_le le_rfl] at this

include hWV hij hjl hil hp hp' hc0 hu₀ hreg in
/-- **The continuation of a rigid triangle has its sign.** -/
theorem exists_tendsto_triangleSign_eq :
    ∃ O ∈ 𝓝 u₀, ∃ u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
      Tendsto u 𝔩 (𝓝 u₀) ∧ ∀ᶠ n in 𝔩, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c ∧
        o.triangleSign (K n) c (u n) = o.triangleSign K₀ c u₀ ∧
        ∀ w ∈ O, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (K n) c → w = u n := by
  obtain ⟨O, hO, u, hu, hev⟩ :=
    hlim.exists_tendsto_unique_triangle hF hσ hWV hij hjl hil hp hp' hc0 hu₀ hreg
  obtain ⟨τ', J', K', hall, hJ', hK'⟩ := hlim.exists_forall (inter_mem (hF.isOpen_params.mem_nhds
    hF.base_mem) (eventually_areTamedTogether (i := i) (j := j) (l := l) (R := R) hF hσ))
  have hsm := fun n => contDiffOn_coefficients_family (hall n).2.2.contMDiffOn
  have hend : ∀ {Q : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}
      {L : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a : P},
      IsTriangleFamilyThrough (Φ a) Δ.nearDiagonal Δ.metric (Q 0) (Q 1) (Q 2) R L →
      IsPathsInEnds R Q L := fun hL z hz => ⟨hL.incoming z hz, hL.corner z hz, hL.outgoing z hz⟩
  have hsign := eventually_triangleSign_eq_of_regular o hij hjl hil hp hp' hc0 hu₀ hreg (𝔩 := 𝔩)
    (K := K') (fun k => isNearlySymmetricPathFor_of_base hF hσ (hlim.base_path k))
    (isTriangleFamily_of_base hF hσ i j l hlim.base_family)
    (fun n => (hall n).1.2 _ _ _ _ hlim.base_family (hall n).2.2)
    (comeTogether_of_ends (P := J') (P₀ := J₀)
      (fun n k => PathCoefficients.contDiffOn_coefficients ((hall n).2.1 k).isAlmostComplexPath.2)
      (fun k => PathCoefficients.contDiffOn_coefficients (hlim.base_path k).isAlmostComplexPath.2)
      (fun k => (hlim.tendsto_path k).congr' (hJ'.mono fun n hn => (congrFun hn k).symm)) hsm
      (contDiffOn_coefficients_family hlim.base_family.contMDiffOn)
      (hlim.tendsto_family.congr' (hK'.mono fun n hn => hn.symm))
      (fun n => hend (hall n).2.2) (hend hlim.base_family)) hu
    ((hev.and hK').mono fun n hn => by
      have hw := hn.1.1
      rw [← hn.2] at hw
      exact ⟨hw, triangle_regularity hF (hall n).1.1 hWV hij hjl hil ((hall n).2.1 0)
        ((hall n).2.1 1) ((hall n).2.1 2) (hall n).2.2 hw⟩)
  refine ⟨O, hO, u, hu, ((hev.and hK').and hsign).mono fun n hn => ⟨hn.1.1.1, ?_, hn.1.1.2.2⟩⟩
  rw [← hn.1.2]
  exact hn.2

end RefinedNotions
