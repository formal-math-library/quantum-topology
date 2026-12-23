/-
A triple point of the shadows of a family of band germs is a third Reidemeister move.
-/
import Canon.Lemmas.Skein.Fibred.EventHybrid
import Canon.Lemmas.Skein.Fibred.TripleLocal
import Canon.Lemmas.SurfaceDiagram.LocalEqMoves
import Canon.Lemmas.SurfaceDiagram.TripleGraphs

/-!
# A triple point of the shadows is a third Reidemeister move

* `Skein.Fibred.localEq_of_isTripleEvent`: let a smooth family of band germs move only over a
  disc of the base chart of a fibre chart, with regular shadows of the cores at all times of
  `[a, b]` except one time, at which the shadows have one nondegenerate triple point.  Then
  shadow diagrams of the cores at the times `a` and `b` are locally equal in the domain of the
  chart, with factor `1`.
* `Skein.Fibred.mk_eq_of_isTripleEvent`: so they have the same class in the skein module of link
  diagrams.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **A triple point of the shadows is a third Reidemeister move.**  Let a smooth
family of band germs move only over a disc of the base chart of a fibre chart, with regular
shadows of the cores at all times of `[a, b]` except one time `c` strictly in between, at which
the shadows have one nondegenerate triple point.  Then shadow diagrams of the cores at the times
`a` and `b` are locally equal in the domain of the chart, with factor `1`, for the diagrams of
every marked surface `(F, B)`. -/
theorem localEq_of_isTripleEvent [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {B : Set F} (hB : B ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {i j k : Fin n} {s₁ s₂ s₃ : ℝ}
    (hev : IsTripleEvent o p e (fun u i s => G u i (s, 0)) c i j k s₁ s₂ s₃)
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (fun i s => G a i (s, 0)) Da)
    (hDb : IsShadowDiagram o p (fun i s => G b i (s, 0)) Db) :
    LocalEq T R A B e.source 0 Da Db := by
  have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  -- the window picture of the triple point
  obtain ⟨ρ₀, hρ₀, hwindow⟩ := hev.exists_isTripleCrossing_hybrid hp hψ hG hloc hc01
  -- the hybrid germ
  have hx₀ : e.symm (e (p (G c i (s₁, 0)))) = p (G c i (s₁, 0)) := e.left_inv hev.mem_source
  have hregc : IsRegularOver o p (fun i s => G c i (s, 0))
      {e.symm (e (p (G c i (s₁, 0))))}ᶜ := by
    rw [hx₀]
    exact hev.isRegularOver
  obtain ⟨σ, δ, hδ, hσsm, hσper, hσ01, hσ1, hσ0, hhyb⟩ :=
    hloc.exists_hybrid_localEq (R := R) (A := A) (T := T) hp hB hψ hG ha hac hcb hb hreg hregc
      hρ₀
  obtain ⟨δ', hδ', htri⟩ := hwindow σ hσsm hσper hσ01 hσ0
  set η : ℝ := min δ δ' / 2 with hη
  have hηpos : 0 < η := by
    have := lt_min hδ hδ'
    rw [hη]
    linarith
  have hηδ : η < δ := by
    have := min_le_left δ δ'
    rw [hη]
    linarith [lt_min hδ hδ']
  have hηδ' : η < δ' := by
    have := min_le_right δ δ'
    rw [hη]
    linarith [lt_min hδ hδ']
  obtain ⟨haa', hb'b, hBG, hregH, hmka, hmkb⟩ :=
    hhyb (c - η) (c + η) (by linarith) (by linarith) (by linarith) (by linarith)
  have hrega' : IsRegularOver o p (fun l s => G (c - η) l (s, 0)) Set.univ :=
    hreg (c - η) ⟨haa', by linarith⟩ (by linarith)
  have ha'01 : c - η ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  obtain ⟨Da', hDa'⟩ := exists_isShadowDiagram hp (hG.2 (c - η) ha'01).isCoreSystem hrega'
  obtain ⟨DH, hDH⟩ := exists_isShadowDiagram hp hBG.isCoreSystem hregH
  -- the third Reidemeister move in the window
  obtain ⟨e', z₀, r₀, r₁, r₂, f, g, d, a₀₁, a₀₂, a₁₂, b₀₁, b₀₂, b₁₂, he', hsrc, hr, hW, hGPa, hGPH,
    hoff, hside, htcf, htcg, ha₀, hb₀, hd, hdc⟩ :=
    htri (c - η) (c + η) (by linarith) (by linarith) (by linarith) (by linarith) hrega' hBG
      hregH Da' DH hDa' hDH
  have hmove : LocalEq T R A B e.source 0 Da' DH :=
    LocalEq.of_isTripleCrossing hB hT he' hr hW hsrc.le hGPa hGPH hoff hside htcf htcg ha₀ hb₀ hd
      hdc
  exact (((hmka Da Da' hDa hDa').trans e.open_source hmove).trans e.open_source
    (hmkb DH Db hDH hDb)).congr (by norm_num)

/-- **A triple point of the shadows is a third Reidemeister move.**  Let a smooth
family of band germs move only over a disc of the base chart of a fibre chart, with regular
shadows of the cores at all times of `[a, b]` except one time `c` strictly in between, at which
the shadows have one nondegenerate triple point.  Then shadow diagrams of the cores at the times
`a` and `b` have the same class. -/
theorem mk_eq_of_isTripleEvent [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) (hT : ∀ C, Surface.BoundsSmoothDisk C → T C)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {a b c : ℝ} (ha : 0 ≤ a) (hac : a < c) (hcb : c < b) (hb : b ≤ 1)
    (hreg : ∀ u ∈ Set.Icc a b, u ≠ c → IsRegularOver o p (fun i s => G u i (s, 0)) Set.univ)
    {i j k : Fin n} {s₁ s₂ s₃ : ℝ}
    (hev : IsTripleEvent o p e (fun u i s => G u i (s, 0)) c i j k s₁ s₂ s₃)
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (fun i s => G a i (s, 0)) Da)
    (hDb : IsShadowDiagram o p (fun i s => G b i (s, 0)) Db) :
    LoopSkein.mk T R A Da = LoopSkein.mk T R A Db := by
  have h := (localEq_of_isTripleEvent (T := T) (R := R) (A := A) hp hT (empty_subset _) hψ hG
    hloc ha hac hcb hb hreg hev hDa hDb).mk_eq
  rwa [zpow_zero, Units.val_one, one_smul] at h

end Skein.Fibred
