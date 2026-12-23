/-
Systems of windows of a family of bands realising a marked diagram.
-/
import Canon.Lemmas.Manifold.CurveCrossings
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.BandChart
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Window

/-!
# Systems of windows with any number of windows on each band

A family of bands realising a marked diagram on a surface has a system of windows
(`Skein.FramedKink.IsWindowSystem`) with any prescribed number of windows on each band.  Only
finitely many parameters in a period are parameters of a vertex of the diagram, so the middles
of the windows can be chosen away from the vertices and pairwise different; their points on the
surface are then pairwise different and have pairwise disjoint open neighbourhoods, and the band
chart at each middle (`Skein.FramedKink.exists_bandChart`), taken inside the neighbourhood and
with a small scale, is a window.

## Main results

* `Diagram.MarkedDiagram.finite_vertexParams`: finitely many parameters in a period are
  parameters of a vertex.
* `Diagram.MarkedDiagram.exists_windows`: the middles of the windows and their neighbourhoods.
* `Skein.FramedKink.exists_isWindowSystem`: a system of windows with `m i` windows on the
  `i`-th band.
-/

open scoped Manifold ContDiff Topology

open Set

namespace Diagram.MarkedDiagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F] {n : ℕ}

/-- The parameters between `0` and `2π` at which some curve of a marked diagram on a Hausdorff
surface passes through a vertex form a finite set. -/
theorem finite_vertexParams [T2Space F] (D : MarkedDiagram J F n) :
    {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
      ∃ i j t, D i s = D j t ∧ ¬ SameParam i j s t}.Finite := by
  have hfin := Manifold.finite_crossingParams Real.two_pi_pos (n := ∞) (by simp) D.toFun
    D.contMDiff' D.periodic' D.mfderiv_ne_zero' (fun i j s t h hn => D.transversal' i j s t h hn)
  refine (hfin.image Prod.snd).subset ?_
  rintro s ⟨hs, i, j, t, hst, hne⟩
  exact ⟨(i, s), ⟨hs, j, t, hst, hne⟩, rfl⟩

/-- On a Hausdorff surface, for every finite family of curves of a marked diagram (the curve
`comp w` for the index `w`) there are parameters `s w` strictly between `0` and `2π` at which
the curves do not pass through a vertex, and pairwise disjoint open sets `U w` of the surface
with the point of the parameter `s w` in `U w`. -/
theorem exists_windows [T2Space F] (D : MarkedDiagram J F n) {W : Type*} [Finite W]
    (comp : W → Fin n) :
    ∃ (s : W → ℝ) (U : W → Set F), (∀ w, s w ∈ Ioo 0 (2 * Real.pi)) ∧
      (∀ w j t, D j t = D (comp w) (s w) → SameParam j (comp w) t (s w)) ∧
      (∀ w, IsOpen (U w)) ∧ (∀ w, D (comp w) (s w) ∈ U w) ∧
      Pairwise fun w w' => Disjoint (U w) (U w') := by
  classical
  have hpi := Real.pi_pos
  -- the parameters which are not parameters of a vertex
  set G : Set ℝ := Ioo 0 (2 * Real.pi) \ {s : ℝ | s ∈ Ico 0 (2 * Real.pi) ∧
    ∃ i j t, D i s = D j t ∧ ¬ SameParam i j s t} with hG
  have hGinf : G.Infinite := (Ioo_infinite (by positivity)).sdiff D.finite_vertexParams
  obtain ⟨f⟩ : Nonempty (W ↪ G) := by
    have e : W ≃ Fin (Nat.card W) := Finite.equivFin W
    exact ⟨e.toEmbedding.trans ((Fin.valEmbedding).trans hGinf.natEmbedding)⟩
  set s : W → ℝ := fun w => (f w : ℝ) with hs
  have hsinj : Function.Injective s := fun w w' h => f.injective (Subtype.ext h)
  have hsmem : ∀ w, s w ∈ Ioo 0 (2 * Real.pi) := fun w => (f w).2.1
  have hsreg : ∀ w j t, D (comp w) (s w) = D j t → SameParam (comp w) j (s w) t := by
    intro w j t hjt
    by_contra hne
    exact (f w).2.2 ⟨Ioo_subset_Ico_self (hsmem w), comp w, j, t, hjt, hne⟩
  -- the points of the windows are pairwise different
  have hne : ∀ w w', w ≠ w' → D (comp w) (s w) ≠ D (comp w') (s w') := by
    intro w w' hww' heq
    obtain ⟨-, k, hk⟩ := hsreg w (comp w') (s w') heq
    have h1 := hsmem w
    have h2 := hsmem w'
    have hk0 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h3 | h3
      · have h4 : (k : ℝ) ≤ -1 := by
          have : k ≤ -1 := by omega
          exact_mod_cast this
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      · have h4 : (1 : ℝ) ≤ k := by
          have : 1 ≤ k := by omega
          exact_mod_cast this
        nlinarith [h1.1, h1.2, h2.1, h2.2]
    rw [hk0] at hk
    exact hww' (hsinj (by simpa [sub_eq_zero] using hk))
  obtain ⟨V, hV, hVd⟩ := (Set.finite_range fun w => D (comp w) (s w)).t2_separation
  refine ⟨s, fun w => V (D (comp w) (s w)), hsmem, fun w j t hjt => ?_, fun w => (hV _).2,
    fun w => (hV _).1, fun w w' hww' => ?_⟩
  · obtain ⟨hij, k, hk⟩ := hsreg w j t hjt.symm
    exact ⟨hij.symm, -k, by push_cast; linarith⟩
  · exact hVd (mem_range_self w) (mem_range_self w') (hne w w' hww')

end Diagram.MarkedDiagram

namespace Skein.FramedKink

open Diagram Diagram.MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}

/-- **Systems of windows.**  A family of bands `b` realising the marked diagram `D` has a system
of windows with `m i` windows on the `i`-th band, for any numbers `m i`: the windows are indexed
by the pairs of a band `i` and a number below `m i`, and the window of such a pair lies on the
band `i`. -/
theorem exists_isWindowSystem (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 2)
    (o : Manifold.Orientation I M) {p : M → F} {s : F → M}
    (hps : Manifold.IsIBundleWithZeroSection I J p s) {D : MarkedDiagram J F n}
    {b : Fin n → ℝ × ℝ → M} (hb : IsRealizationBand D o p b) (m : Fin n → ℕ) :
    ∃ win : (Σ i, Fin (m i)) → Window n M F, IsWindowSystem o p b win ∧
      ∀ w, (win w).comp = w.1 := by
  obtain ⟨σ, U, hσmem, hσreg, hUo, hσU, hUd⟩ :=
    D.exists_windows (fun w : Σ i, Fin (m i) => w.1)
  have hδ : ∀ w, 0 < min (σ w) (2 * Real.pi - σ w) / 2 := fun w =>
    half_pos (lt_min (hσmem w).1 (sub_pos.2 (hσmem w).2))
  choose e ψ a τ hfc ha haδ hτ hband hU' hcol using fun w : Σ i, Fin (m i) =>
    exists_bandChart hE hE' o hps hb w.1 (hσreg w) (hUo w) (hσU w) (hδ w)
  refine ⟨fun w => ⟨w.1, σ w, a w, τ w, e w, ψ w⟩,
    ⟨hfc, ha, hτ, fun w => ?_, hband, hcol, fun w w' hww' q q' h0 h1 h0' h1' heq => ?_⟩,
    fun w => rfl⟩
  · have h1 := haδ w
    have h2 := min_le_left (σ w) (2 * Real.pi - σ w)
    have h3 := min_le_right (σ w) (2 * Real.pi - σ w)
    constructor <;> dsimp only <;> linarith
  · exact Set.disjoint_left.1 (hUd hww') (hU' w q h0 h1) (heq ▸ hU' w' q' h0' h1')

end Skein.FramedKink
