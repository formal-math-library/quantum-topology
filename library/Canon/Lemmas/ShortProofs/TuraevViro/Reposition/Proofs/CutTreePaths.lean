/-
The paths of the seamed trees on cut pants and cut cylinders.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.Proofs.CutArc
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.TreeSpine

/-!
# Cut pieces have the paths of the trees

The first two arcs of a pair of pants cut for the braiding, and the first arc of a cylinder cut
for the twist, read from the outgoing end, are the paths from which those of the seamed trees are
glued.

## Main results

* `isPantsPaths_cut`, `isAxisPath_cut`: the paths of the cut pieces.
-/

open Set Function Manifold BordismB Oriented AbstractSimplicialComplex TuraevViro
open TuraevViro.Surfaces ShortProofs.TuraevViro DefectTQFT BordismPresentation.Model
open scoped Manifold ContDiff

noncomputable section

namespace ShortProofs.TuraevViroExtended

private theorem halfSpace_zero :
    (⟨0, le_rfl⟩ : EuclideanHalfSpace 1) = halfLineMk 0 := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  fin_cases i
  simp [halfLineMk]

variable {κ : Type} {N : ℕ}

/-- **The first two arcs of cut pants** are the paths of a pair of pants in a tree. -/
theorem isPantsPaths_cut {f : BordismB (circle.sum circle) circle}
    {q : κ → (circle.sum (circle.sum circle).reverse).carrier}
    {U : SurfaceTriangulation false f.bendIn q} {γ : Fin 3 → ℝ → f.bendIn.carrier}
    {φ : Fin (3 * N) → Fin U.triangulation.numVertices}
    {v : Fin 3 → ℕ → Fin U.triangulation.numVertices} {ι : f.carrier → ℂ}
    (hι : IsStandardPants f ι) (hN : 0 < N) (hcut : IsCutThrough U pantsLoops γ N φ v)
    (hγ : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, braidArc i t = ι (γ i t))
    (hend : ∀ i, γ i 0 = f.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops 0 0) ∧
      γ i 1 = f.bendIn.outCollar (⟨0, le_rfl⟩, pantsLoops (![2, 1, 2] i) 0)) :
    IsPantsPaths (m := f) ι (U.triangulation : TriangulationB f.carrier)
      fun i (c : Fin (N + 1)) => v i.castSucc c := by
  have h₀ : ∀ i : Fin 3, (γ i 0 : f.carrier) = f.outCollar (halfLineMk 0, (1 : Circle)) :=
    fun i => (hend i).1.trans (by
      show f.outCollar (⟨0, le_rfl⟩, Circle.exp (2 * Real.pi * 0)) = _
      rw [mul_zero, Circle.exp_zero, halfSpace_zero])
  have h₁ : ∀ i : Fin 2, (γ i.castSucc 1 : f.carrier) =
      f.inCollar (halfLineMk 0, ![Sum.inr (1 : Circle), Sum.inl (1 : Circle)] i) := fun i =>
    (hend _).2.trans (by
      fin_cases i
      · show f.inCollar (⟨0, le_rfl⟩, Sum.inr (Circle.exp (2 * Real.pi * 0))) = _
        rw [mul_zero, Circle.exp_zero, halfSpace_zero]
        rfl
      · show f.inCollar (⟨0, le_rfl⟩, Sum.inl (Circle.exp (2 * Real.pi * 0))) = _
        rw [mul_zero, Circle.exp_zero, halfSpace_zero]
        rfl)
  have hne : ∀ i : Fin 2, i.castSucc ≠ (2 : Fin 3) := fun i => by fin_cases i <;> decide
  have hpt : ∀ i (c : Fin (N + 1)),
      ∃ hy : Pi.single (v i c) (1 : ℝ) ∈ U.triangulation.complex.stdRealization,
        U.triangulation.toHomeomorph ⟨_, hy⟩ = γ i ((c : ℕ) / N) := fun i c =>
    cutPath_vertex hcut hN i (Nat.lt_succ_iff.1 c.isLt)
  have hmem : ∀ c : Fin (N + 1), ((c : ℕ) : ℝ) / N ∈ Icc (0 : ℝ) 1 := fun c =>
    ⟨by positivity, (div_le_one (by exact_mod_cast hN)).2
      (by exact_mod_cast Nat.lt_succ_iff.1 c.isLt)⟩
  have heq : ∀ {i j : Fin 3} {c d : Fin (N + 1)}, v i c = v j d →
      γ i ((c : ℕ) / N) = γ j ((d : ℕ) / N) := fun {i j c d} h => by
    obtain ⟨h₁, e₁⟩ := hpt i c
    obtain ⟨h₂, e₂⟩ := hpt j d
    exact e₁.symm.trans ((congrArg U.triangulation.toHomeomorph
      (Subtype.ext (congrArg (fun w => Pi.single w (1 : ℝ)) h))).trans e₂)
  have hstart : v (1 : Fin 3) 0 = v (0 : Fin 3) 0 := by
    obtain ⟨h₁', e₁⟩ := hpt 1 0
    obtain ⟨h₂', e₂⟩ := hpt 0 0
    have e : (Pi.single (v (1 : Fin 3) 0) 1 : Fin U.triangulation.numVertices → ℝ) =
        Pi.single (v (0 : Fin 3) 0) 1 := by
      have := e₁.trans (((by simp [(hend 1).1, (hend 0).1] :
        γ 1 (((0 : Fin (N + 1)) : ℕ) / N) = γ 0 (((0 : Fin (N + 1)) : ℕ) / N))).trans e₂.symm)
      simpa using congrArg Subtype.val (U.triangulation.toHomeomorph.injective this)
    have := congrFun e (v (1 : Fin 3) 0)
    by_contra hv
    simp [hv] at this
  refine ⟨hN, fun i => cutPath_injective hcut hN (injOn_cutArc hγ _),
    fun i d => cutPath_mem_faces hcut _ d, hstart, fun c d h => ?_, fun i d u hu hU => ?_,
    fun hu => ?_, fun i hu => ?_⟩
  · have e := heq (i := 0) (j := 1) h
    have e' : braidArc 0 ((c : ℕ) / N) = braidArc 1 ((d : ℕ) / N) := by
      rw [hγ _ _ (hmem c), hγ _ _ (hmem d), e]
    obtain ⟨hcd, hs | hs⟩ := braidArc_eq_imp (hmem c) (hmem d) (by decide) e'
    · have hN' : (N : ℝ) ≠ 0 := by positivity
      rw [hs] at hcd
      exact ⟨Fin.ext (by simpa [hN'] using hs), Fin.ext (by simpa [hN'] using hcd.symm)⟩
    · rw [← hcd, hs, braidArc_end, braidArc_end] at e'
      norm_num at e'
  · exact cutArc_lower hι hcut hγ (hne i) ⟨_, h₁ i⟩ ⟨_, h₀ _⟩ hu hU
  · obtain ⟨hy, e⟩ := hpt 0 0
    refine e.trans ?_
    rw [show (((0 : Fin (N + 1)) : ℕ) : ℝ) / N = 0 by simp]
    exact h₀ 0
  · obtain ⟨hy, e⟩ := hpt i.castSucc (Fin.last N)
    refine e.trans ?_
    rw [show (((Fin.last N : Fin (N + 1)) : ℕ) : ℝ) / N = 1 by
      rw [Fin.val_last]; exact div_self (by positivity)]
    exact h₁ i

/-- **The first arc of a cut cylinder**, read from the outgoing end, is the path of a cylinder in a
tree. -/
theorem isAxisPath_cut {p : κ → (circle.sum circle.reverse).carrier}
    {U : SurfaceTriangulation false (cylinder circle).bendIn p}
    {γ : Fin 2 → ℝ → (cylinder circle).bendIn.carrier}
    {φ : Fin (2 * N) → Fin U.triangulation.numVertices}
    {v : Fin 2 → ℕ → Fin U.triangulation.numVertices} (hN : 0 < N)
    (hcut : IsCutThrough U annulusLoops γ N φ v)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, twistArc 0 t =
      annulusModel (S := cylinder circle) (cylinderDiffeomorph circle).symm (γ 0 t))
    (hend : γ 0 0 = (cylinder circle).bendIn.outCollar (⟨0, le_rfl⟩, annulusLoops 1 0)) :
    IsAxisPath (U.triangulation : TriangulationB (cylinder circle).carrier)
      fun c : Fin (N + 1) => v 0 (N - (c : ℕ)) := by
  have hinj := cutPath_injective hcut hN (injOn_cutAxis hγ)
  have hlast : v 0 (N - (Fin.last N : ℕ)) = v 0 0 := by simp
  have hstep : ∀ d : Fin N, ({v 0 (N - (d.castSucc : ℕ)), v 0 (N - (d.succ : ℕ))} : Finset _) =
      {v 0 ((⟨N - 1 - d, by omega⟩ : Fin N).castSucc : ℕ),
        v 0 ((⟨N - 1 - d, by omega⟩ : Fin N).succ : ℕ)} := fun d => by
    have := d.isLt
    simp only [Fin.val_castSucc, Fin.val_succ]
    rw [Finset.pair_comm, show N - ((d : ℕ) + 1) = N - 1 - d by omega,
      show N - (d : ℕ) = N - 1 - d + 1 by omega]
  refine ⟨fun c c' h => ?_, fun d => ?_, fun d u hu hU => ?_, fun hu => ?_⟩
  · have := congrArg Fin.val (@hinj ⟨N - c, by omega⟩ ⟨N - c', by omega⟩ h)
    simp only at this
    exact Fin.ext (by omega)
  · exact hstep d ▸ cutPath_mem_faces hcut 0 _
  · rw [hstep d] at hu
    obtain ⟨e₁, e₂⟩ := cutAxis_lower hcut hγ hu hU
    exact ⟨e₁, fun hne => e₂ (hlast ▸ hne)⟩
  · obtain ⟨hy, e⟩ := cutPath_vertex hcut hN 0 (Nat.zero_le N)
    refine ((congrArg U.triangulation.toHomeomorph
      (Subtype.ext (congrArg (fun w => Pi.single w (1 : ℝ)) hlast))).trans e).trans ?_
    rw [Nat.cast_zero, zero_div]
    refine hend.trans ?_
    show (cylinder circle).inCollar (⟨0, le_rfl⟩, Circle.exp (2 * Real.pi * 0)) = _
    rw [mul_zero, Circle.exp_zero, halfSpace_zero]

end ShortProofs.TuraevViroExtended
