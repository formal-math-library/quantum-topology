/-
Triangles that continue uniquely with their weights are in a bijection that keeps these.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.TriangleCount
import Canon.Lemmas.FloerAnalysis.MINUS.Triangle.Map

/-!
# Unique continuation with weights

Let every triangle of a family in some classes continue uniquely to families that converge to it,
its continuation having eventually its weight.  By compactness the triangles of the families in
these classes are then eventually in bijection with those of the limit, with the same weights.

## Main results

* `RefinedNotions.eventually_exists_bijOn_triangleModuli`: the bijections.
* `RefinedNotions.finsum_rigidTriangles_eq_of_bijective`, `RefinedNotions.finsum_rigidTriangles_eq`: the
  sums of the weights.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter FloerAnalysis HeegaardFloer
open FurtherTheory.FloerNaturality (eventually_ncard_triangleModuli_eq)

noncomputable section

namespace RefinedNotions

/-- **The bijections.** -/
theorem eventually_exists_bijOn_triangleModuli {N : ℕ} {D : MultiDiagram N}
    (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j) {ι : Type*} {𝔩 : Filter ι}
    [𝔩.IsCountablyGenerated]
    {F : ι → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {F₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {G : Set (D.TriClass x y v)}
    {R : Type*} {s : ι → D.TriClass x y v →
      C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → R}
    {s₀ : D.TriClass x y v → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → R}
    (hfin : ∀ c ∈ G, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c).Finite)
    (hcont : ∀ c ∈ G, ∀ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c, ∃ O ∈ 𝓝 u₀,
      ∃ u : ι → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d),
        Tendsto u 𝔩 (𝓝 u₀) ∧ ∀ᶠ n in 𝔩, u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c ∧
          s n c (u n) = s₀ c u₀ ∧
          ∀ w ∈ O, w ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c → w = u n)
    (hcompact : ∀ (φ : ℕ → ι) (c : ℕ → D.TriClass x y v)
      (u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), Tendsto φ atTop 𝔩 →
      (∀ n, c n ∈ G ∧ u n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F (φ n)) (c n)) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ c₀ ∈ G, ∃ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c₀,
        Tendsto (u ∘ ψ) atTop (𝓝 u₀)) :
    ∀ᶠ n in 𝔩, ∀ c ∈ G, ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c)
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c) ∧
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c, s n c (e u) = s₀ c u := by
  have : Nonempty C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) :=
    ⟨ContinuousMap.const _ x.1⟩
  choose! O hO r hr hev using hcont
  filter_upwards [eventually_ncard_triangleModuli_eq Δ hij (F := F)
    (Q := fun n u => ∃ c ∈ G, u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c ∧
      ∃ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c, r c u₀ n = u ∧ s n c u = s₀ c u₀)
    (fun c hc u₀ hu₀ => ⟨O c u₀, hO c hc u₀ hu₀, r c u₀, hr c hc u₀ hu₀, (hev c hc u₀ hu₀).mono
      fun n hn => ⟨hn.1, ⟨c, hc, hn.1, u₀, hu₀, rfl, hn.2.1⟩, hn.2.2⟩⟩) hcompact] with n hn c hc
  obtain ⟨hf, hcard, hQ⟩ := hn c hc
  have hsurj : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c,
      ∃ u₀ ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c, r c u₀ n = u ∧ s n c u = s₀ c u₀ :=
    fun u hu => by
      obtain ⟨c', -, hu', h⟩ := hQ u hu
      obtain rfl : c' = c := hu'.2.1.symm.trans hu.2.1
      exact h
  -- a surjection between finite sets of the same size
  have hsub : triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) c ⊆
      (fun u₀ => r c u₀ n) '' triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c := fun u hu =>
    (hsurj u hu).imp fun u₀ h => ⟨h.1, h.2.1⟩
  have himage := eq_of_subset_of_ncard_le hsub
    ((ncard_image_le (hfin c hc)).trans hcard.ge) ((hfin c hc).image _)
  have hinj : InjOn (fun u₀ => r c u₀ n) (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ c) :=
    injOn_of_ncard_image_eq (by rw [← himage, hcard]) (hfin c hc)
  refine ⟨fun u₀ => r c u₀ n, ⟨fun u₀ hu₀ => himage ▸ mem_image_of_mem _ hu₀, hinj, hsub⟩,
    fun u₀ hu₀ => ?_⟩
  obtain ⟨u₁, hu₁, he, hs⟩ := hsurj _ (himage ▸ mem_image_of_mem (fun u₀ => r c u₀ n) hu₀)
  rw [hs, hinj hu₁ hu₀ he]

/-- **The sums of the weights** of the rigid triangles whose classes have a property agree when
classes correspond, with their indices, and in those with the property a bijection keeps the
weights. -/
theorem finsum_rigidTriangles_eq_of_bijective {N : ℕ} {D : MultiDiagram N} {i j l i' j' l' : Fin N}
    {F₀ F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {x' : D.Generator i' j'}
    {y' : D.Generator j' l'} {v' : D.Generator i' l'} {f : D.TriClass x y v → D.TriClass x' y' v'}
    (hf : Function.Bijective f)
    (hμ : ∀ ψ, IsTriangleIndex (range ∘ D.curve i') (range ∘ D.curve j') (range ∘ D.curve l') (f ψ)
      0 ↔ IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0)
    {P : D.TriClass x y v → Prop} {P' : D.TriClass x' y' v' → Prop} (hP : ∀ ψ, P' (f ψ) ↔ P ψ)
    {R : Type*} [AddCommMonoid R]
    {s₀ : D.TriClass x y v → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → R}
    {s : D.TriClass x' y' v' → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → R}
    (h : ∀ ψ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      P ψ → ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F (f ψ)) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ ψ, s (f ψ) (e u) = s₀ ψ u) :
    ∑ᶠ t : {t : MinusTriangle.RigidTriangles (range ∘ D.curve i') (range ∘ D.curve j')
        (range ∘ D.curve l') F x'.1 y'.1 v'.1 // P' t.1.1}, s t.1.1.1 t.1.2.1 =
      ∑ᶠ t : {t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) F₀ x.1 y.1 v.1 // P t.1.1}, s₀ t.1.1.1 t.1.2.1 := by
  choose e he hs using fun ψ : {ψ : D.TriClass x y v //
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 ∧ P ψ} =>
      h ψ.1 ψ.2.1 ψ.2.2
  refine (finsum_eq_of_bijective (fun t => ⟨⟨⟨f t.1.1.1, (hμ _).2 t.1.1.2⟩,
    e ⟨t.1.1.1, t.1.1.2, t.2⟩ t.1.2.1, (he _).mapsTo t.1.2.2⟩, (hP _).2 t.2⟩) ⟨?_, ?_⟩ fun t =>
      (hs ⟨t.1.1.1, t.1.1.2, t.2⟩ _ t.1.2.2).symm).symm
  · rintro ⟨⟨⟨ψ, hψ⟩, u, hu⟩, hQ⟩ ⟨⟨⟨ψ', hψ'⟩, u', hu'⟩, hQ'⟩ h
    obtain ⟨h₁, h₂⟩ := Sigma.mk.inj_iff.1 (congrArg Subtype.val h)
    obtain rfl := hf.1 (congrArg Subtype.val h₁)
    obtain rfl := (he _).injOn hu hu' (congrArg Subtype.val (eq_of_heq h₂))
    rfl
  · rintro ⟨⟨⟨ψ, hψ⟩, u, hu⟩, hQ : P' ψ⟩
    obtain ⟨ψ, rfl⟩ := hf.2 ψ
    obtain ⟨u₀, hu₀, rfl⟩ := (he ⟨ψ, (hμ ψ).1 hψ, (hP ψ).1 hQ⟩).surjOn hu
    exact ⟨⟨⟨⟨ψ, (hμ ψ).1 hψ⟩, u₀, hu₀⟩, (hP ψ).1 hQ⟩, rfl⟩

/-- In particular the sums agree when in each of these classes a bijection keeps the weights. -/
theorem finsum_rigidTriangles_eq {N : ℕ} {D : MultiDiagram N} {i j l : Fin N}
    {F₀ F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {P : D.TriClass x y v → Prop}
    {R : Type*} [AddCommMonoid R]
    {s₀ s : D.TriClass x y v → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) → R}
    (h : ∀ ψ, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
      P ψ → ∃ e, BijOn e (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ ψ)
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F ψ) ∧
        ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F₀ ψ, s ψ (e u) = s₀ ψ u) :
    ∑ᶠ t : {t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) F x.1 y.1 v.1 // P t.1.1}, s t.1.1.1 t.1.2.1 =
      ∑ᶠ t : {t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) F₀ x.1 y.1 v.1 // P t.1.1}, s₀ t.1.1.1 t.1.2.1 :=
  finsum_rigidTriangles_eq_of_bijective Function.bijective_id (fun _ => Iff.rfl) (fun _ => Iff.rfl)
    h

end RefinedNotions
