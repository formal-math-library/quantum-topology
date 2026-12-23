/-
Smooth families of maps of representations induce smooth families of maps of their classes.
-/
import Canon.Lemmas.SU2Rep.LocusMap

/-!
# The maps of classes induced by a smooth family

Let `f t` be a family of maps from `Hom(G, SU(2))` to `Hom(Γ, SU(2))` that is smooth in `t` and in
the matrix entries.  If the class of `f t σ` depends only on `t` and on the class of the irreducible
representation `σ`, and is irreducible, it depends smoothly on them.

## Main results

* `ComparisonTheorems.Walker.contDiffOn_smoothFamily`: such a family is smooth along smooth families.
* `ComparisonTheorems.Walker.contMDiff_classes`: it induces a smooth map of classes.
-/

open Matrix SU2Rep
open scoped Manifold ContDiff

namespace ComparisonTheorems.Walker

variable {Γ G : Type*} [Group Γ] [Group G]
  {f : ℝ → (G →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}

/-- A family of maps of representations that is smooth in the time and in the matrix entries,
applied to a smooth family of representations, has smooth entries. -/
theorem contDiffOn_smoothFamily
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E} {τ : E → ℝ}
    (hτ : ContDiffOn ℝ ∞ τ S) {σ : E → G →* specialUnitaryGroup (Fin 2) ℂ}
    (hσ : ∀ (δ : G) (p q : Fin 2), ContDiffOn ℝ ∞ (fun z => (σ z δ).1 p q) S)
    (γ : Γ) (p q : Fin 2) : ContDiffOn ℝ ∞ (fun z => (f (τ z) (σ z) γ).1 p q) S := by
  obtain ⟨k, δ, F, hF, h⟩ := hf γ
  have hc : ContDiffOn ℝ ∞ (fun z => F (τ z, fun i p q => (σ z (δ i)).1 p q)) S :=
    hF.comp_contDiffOn (hτ.prodMk (contDiffOn_pi.2 fun i => contDiffOn_pi.2 fun p =>
      contDiffOn_pi.2 fun q => hσ (δ i) p q))
  simp only [h] at hc
  exact contDiffOn_pi.1 (contDiffOn_pi.1 hc p) q

/-- **Smoothness on classes.**  The classes of the images `f t σ` under a family of maps of
representations that is smooth in the time and in the matrix entries depend smoothly on `t` and on
the class of `σ`. -/
theorem contMDiff_classes {m n : ℕ} [HasTraceCharts G m] [HasTraceCharts Γ n]
    (hG : HasTangentCharts G m)
    (hf : ∀ γ : Γ, ∃ (k : ℕ) (δ : Fin k → G)
      (F : ℝ × (Fin k → Fin 2 → Fin 2 → ℂ) → Fin 2 → Fin 2 → ℂ),
      ContDiff ℝ ∞ F ∧ ∀ t σ, F (t, fun i p q => (σ (δ i)).1 p q) = fun p q => (f t σ γ).1 p q)
    {R : ℝ × irreducibleLocus G → irreducibleLocus Γ}
    (hR : ∀ t σ (hσ : RepSpace.mk σ ∈ irreducibleLocus G),
      (R (t, ⟨RepSpace.mk σ, hσ⟩)).1 = RepSpace.mk (f t σ)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) (𝓡 n) ∞ R := by
  classical
  rintro ⟨t₀, x₀⟩
  obtain ⟨c, hc⟩ := hG.exists_chart x₀.1 x₀.2
  have hmem : ∀ y ∈ c.V, RepSpace.mk (c.σ y) ∈ irreducibleLocus G := fun y hy =>
    ⟨_, rfl, c.isIrreducible y hy⟩
  let S : Set (ℝ × EuclideanSpace ℝ (Fin m)) := Set.univ ×ˢ c.V
  have hS : IsOpen S := isOpen_univ.prod c.isOpen_V
  let F : ℝ × EuclideanSpace ℝ (Fin m) → irreducibleLocus Γ := fun z =>
    R (z.1, if h : z.2 ∈ c.V then ⟨RepSpace.mk (c.σ z.2), hmem _ h⟩ else x₀)
  have hF : ∀ z ∈ S, (F z).1 = RepSpace.mk (f z.1 (c.σ z.2)) := by
    intro z hz
    simp only [F, dif_pos hz.2, hR]
  have hs : ContMDiffAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) (𝓡 n) ∞ F (t₀, c.coord x₀.1) :=
    contMDiffAt_of_family (n := n) (σ := fun z => f z.1 (c.σ z.2)) hS
      (contDiffOn_smoothFamily hf contDiff_fst.contDiffOn fun δ p q =>
        (c.contDiffOn δ p q).comp contDiff_snd.contDiffOn fun z hz => hz.2)
      hF ⟨trivial, c.coord_mem hc⟩
  have hcoord : ContMDiff (𝓡 m) (𝓡 m) ∞ fun x : irreducibleLocus G => c.coord x.1 :=
    contMDiff_traceCoord_locus c.γ
  have hpair : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 m)) 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin m)) ∞
      fun z : ℝ × irreducibleLocus G => (z.1, c.coord z.2.1) :=
    contMDiff_fst.prodMk_space (hcoord.comp contMDiff_snd)
  refine (hs.comp (t₀, x₀) hpair.contMDiffAt).congr_of_eventuallyEq ?_
  have hopen : IsOpen {z : ℝ × irreducibleLocus G | z.2.1 ∈ c.image} :=
    c.isOpen_image.preimage (continuous_subtype_val.comp continuous_snd)
  filter_upwards [hopen.mem_nhds hc] with z hz
  simp only [Function.comp_apply, F, dif_pos (c.coord_mem hz)]
  exact congrArg R (Prod.ext rfl (Subtype.ext (c.mk_coord hz).symm))

end ComparisonTheorems.Walker
