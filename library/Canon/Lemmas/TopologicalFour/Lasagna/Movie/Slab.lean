/-
The movie of an embedded Morse surface bounded by several circles.
-/
import Canon.Lemmas.Bordism.MorseSurfaceChain
import Canon.Lemmas.TopologicalFour.Lasagna.Movie.RegularLevels
import Canon.Lemmas.TopologicalFour.Lasagna.Movie.Top

/-!
# The movie of an embedded Morse surface bounded by several circles

A connected surface of genus `g` in `ℝ³ × ℝ` with `n` boundary circles at the top, on which the
height is a Morse function, gives a connected movie of plane diagrams from a diagram without
crossings to a diagram of the boundary link, with Euler characteristic `1 - 2 g - n`.

## Main result

* `TopologicalFour.Lasagna.exists_planeMovie_of_isMorseEmbedding`: this movie.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace TopologicalFour.Lasagna

open BordismB Knot

variable {n : ℕ}

/-- **The movie of an embedded Morse surface bounded by `n` circles.**  Let the levels of the
collar near the top be isotopic to the link `k`.  Then a movie leads from a diagram without
crossings to a diagram of a renumbering of `k`, with Euler characteristic `1 - 2 g - n`, and a
choice of components respected by its steps is constant. -/
theorem exists_planeMovie_of_isMorseEmbedding [NeZero n]
    {W : BordismB (ClosedOrientedManifold.empty 1) (circles n)} {f : W.carrier → ℝ}
    {Φ : W.carrier → EuclideanSpace ℝ (Fin 3)} (h : W.IsMorseEmbedding f Φ)
    [ConnectedSpace W.carrier]
    (k : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)
    (hk : ∃ δ > 0, ∀ t ∈ Ioo (1 - δ) 1,
      ∃ K : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n,
        (∀ j θ, K j θ = Φ (collarPath W j (θ, t))) ∧ K.IsotopicB k)
    (x : W.carrier) :
    ∃ (σ : Equiv.Perm (Fin n)) (M : Diagram.PlaneMovie) (D₀ : Diagram.PlaneDiagram 1)
      (D₁ : Diagram.PlaneDiagram n),
      D₁.IsDiagramOf (k.sublink σ.toEmbedding) ∧ D₀.crossings = ∅ ∧
      M.level 0 = ⟨1, D₀⟩ ∧ M.level (Fin.last M.length) = ⟨n, D₁⟩ ∧
      M.euler = 1 - 2 * (genus W (ConnectedComponents.mk x) : ℤ) - n ∧
      ∀ T : ∀ i, Fin (M.level i).1 → Bool,
        (∀ (i : Fin M.length) a b, (M.step i).Rel a b → T i.castSucc a = T i.succ b) →
        ∀ i a j b, T i a = T j b := by
  have hf := h.isMorseOn
  obtain ⟨p₀, hp₀, hmin, hlev⟩ := exists_regular_levels_of_nonempty hf h.injOn x
  obtain ⟨ε, hε, hbot⟩ := hf.exists_forall_crossings_eq_empty h.injOn h.contMDiff
    h.injective_mfderiv hp₀ hmin
  obtain ⟨δ, hδ, htop⟩ := exists_equiv_isotopic_outCollar h
  obtain ⟨δ', hδ', hk'⟩ := hk
  obtain ⟨N, t, z, η, ht, ht0, htN, hη, hp₀t, htN1, hreg, hslab, heuler, hjoin⟩ :=
    hlev ε hε (min δ δ') (lt_min hδ hδ')
  have hp₀0 : 0 < f p₀ := (hf.mem_Ioo p₀ (hf.not_mem_boundary_of_mem_criticalSet hp₀)).1
  have hval : ∀ v : ℝ, v ∈ Icc (t 0 - η) (t (Fin.last N) + η) → ∃ y, f y = v := by
    intro v hv
    have h1 := intermediate_value_univ p₀
      (W.outCollar (Manifold.halfLineMk 0, circlePoint 0 1)) hf.contMDiff.continuous
    rw [hf.apply_outCollar_zero] at h1
    exact h1 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  obtain ⟨G, S, c, hchain, hlinks, hcarrier, hcharts, heuler', -, hjoined⟩ :=
    h.exists_isSlabChain_of_levels ht hη (by linarith) htN1 hval hreg hslab hjoin
  -- the first level
  obtain ⟨m, L, γ, hL⟩ := hlinks 0
  obtain ⟨e, D₀, hD₀, hcross⟩ := hbot (t 0) ⟨by linarith, ht0⟩ m L (hcarrier 0 m L γ hL)
  obtain ⟨M, Y, hM0, hM1, hMe, -, hMc⟩ := hchain.exists_planeMovie
    ⟨1, L.sublink e.toEmbedding, fun j => γ (e j), D₀, hL.sublink e, hD₀⟩ hjoined
  -- the last level
  obtain ⟨σ, D₁, hY, hD₁⟩ : ∃ (σ : Equiv.Perm (Fin n)) (D₁ : Diagram.PlaneDiagram n),
      (⟨Y.n, Y.diagram⟩ : Diagram.PlaneLevel) = ⟨n, D₁⟩ ∧
        D₁.IsDiagramOf (k.sublink σ.toEmbedding) := by
    obtain ⟨m', L', γ', D, hL', hD⟩ := Y
    obtain ⟨a, b, g, ψ, hc, hab, hG2, hG1⟩ := hcharts (Fin.last N)
    obtain ⟨K, hK, hKk⟩ := hk' (t (Fin.last N))
      ⟨by linarith [min_le_right δ δ'], by linarith⟩
    obtain ⟨e', hiso⟩ := htop (t (Fin.last N)) ⟨by linarith [min_le_left δ δ'], by linarith⟩
      a b g ψ (G (Fin.last N)) hc hab hG2 hG1 m' L' γ' hL' K hK
    have hm : m' = n := by simpa using (Fintype.card_congr e').symm
    subst hm
    refine ⟨e'.symm, D, rfl, hD.of_isotopic ?_⟩
    have h1 := (hiso.trans hKk).sublink e'.symm.toEmbedding
    have h2 : (L'.sublink e'.toEmbedding).sublink e'.symm.toEmbedding = L' := by
      ext i s
      simp
    rwa [h2] at h1
  refine ⟨σ, M, D₀, D₁, hD₁, hcross, hM0, hM1.trans hY,
    hMe.trans (heuler'.trans (heuler.trans ?_)), hMc⟩
  rw [card_connectedComponents_circles]

end TopologicalFour.Lasagna
