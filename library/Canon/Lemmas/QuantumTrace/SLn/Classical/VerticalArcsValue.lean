/-
The value at q = 1 of height-separated upward arcs in disjoint triangles.
-/
import Canon.Lemmas.QuantumTrace.Lead.SwapChartDefs
import Canon.Lemmas.QuantumTrace.SLn.Classical.CornerArcValue
import Canon.Lemmas.QuantumTrace.SLn.Classical.SeparatedPeel
import Canon.Lemmas.Skein.StripGluing
import Canon.QuantumTrace.SLn.Trace

/-!
# The value of upward arcs in disjoint triangles

At `q = 1` the trace of upward arcs in disjoint triangles, two arcs which meet lying wholly above
one another, is the product of the entries of the matrices of the pieces at their states.

## Main statement

* `Skein.eval_mk_verticalArcs_of_exchange`: the product, given the exchange of ends and the value
  of a returning arc.
-/

open scoped Manifold ContDiff
open Set Surface Surface.IdealTriangulation Skein.RiseArcs

noncomputable section

namespace Skein

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {n : ℕ}

/-- An arc which leaves the boundary transversally at both ends. -/
def IsTransverseArc (γ : ℝ → D) : Prop :=
  ∀ b : Bool, IsTransverseEnd γ (endTime b)

variable {oD : Manifold.Orientation (𝓡∂ 2) D} {F E : Type*} [Fintype F] {R : Type*} [CommRing R]
  {τ : IdealTriangulation D F E}
  {φ : StatedSLnSkein n oD R ((1 : Rˣ) ^ n) →ₐ[R] FockGoncharovTorus R (1 : Rˣ) τ n}

variable (oD R τ n) in
/-- At `q = 1` one returning upward arc is the scalar entry of the matrix of its piece, which
does not depend on the roots `y`. -/
def HasTurnValue (y : τ.smallVertices n → Rˣ) : Prop :=
  ∀ {γ : Fin 1 → ℝ → D} {η : Fin 1 → ℝ → ℝ} {above : Fin 1 → Fin 1 → Prop}
    (hγ : IsArcs (𝓡∂ 2) γ) (h : IsSeparated (𝓡∂ 2) γ η above) (s : Fin 1 → Bool → Fin n)
    (f : F) (a : Fin 3) (u v : ℝ), IsTransverseArc (γ 0) → τ.IsSidePoint f a u (γ 0 0) →
    τ.IsSidePoint f a v (γ 0 1) →
      StatedSLnSkein.mk oD R ((1 : Rˣ) ^ n) (riseWeb hγ h s) =
        (SnakePaths.pieceMatrix (fun f b => y (τ.smallVertex f b))
          (((f, a), u), ((f, a), v)) (s 0 false) (s 0 true) : R) • 1

/-- **The value of upward arcs in disjoint triangles**, given the exchange of consecutive ends and
the value of a returning arc. -/
theorem eval_mk_verticalArcs_of_exchange
    (hsep : Function.Injective fun p : F × Fin 3 => τ.side p.1 p.2)
    (hφ : ∀ f, IsSLnTriangleMap (1 : Rˣ) τ f φ) (y : τ.smallVertices n → Rˣ)
    (hX : HasEndExchange n oD R ((1 : Rˣ) ^ n) (IsTransverseArc (D := D)))
    (hT : HasTurnValue n oD R τ y)
    {m : ℕ} (f : Fin m → F) (a b : Fin m → Fin 3) (u v : Fin m → ℝ) {γ : Fin m → ℝ → D}
    (hγ : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (γ j) (Icc 0 1))
    (hγ' : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, mfderivWithin 𝓘(ℝ, ℝ) (𝓡∂ 2) (γ j) (Icc 0 1) t ≠ 0)
    (hinj : ∀ j, InjOn (γ j) (Icc 0 1))
    (hint : ∀ j, ∀ t ∈ Ioo (0 : ℝ) 1, γ j t ∈ (𝓡∂ 2).interior D)
    (h0 : ∀ j, τ.IsSidePoint (f j) (a j) (u j) (γ j 0))
    (h1 : ∀ j, τ.IsSidePoint (f j) (b j) (v j) (γ j 1))
    (htr : ∀ j, IsTransverseArc (γ j))
    {η : Fin m → ℝ → ℝ} (hη : ∀ j, ContDiff ℝ ∞ (η j))
    (hmeet : ∀ j j', j ≠ j' → ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, γ j t = γ j' t' →
      (∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, η j' r' < η j r) ∨
        ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, η j r < η j' r')
    (hends : ∀ p q : Fin m × Bool, p ≠ q →
      (f p.1, (bif p.2 then b p.1 else a p.1)) = (f q.1, (bif q.2 then b q.1 else a q.1)) →
      η p.1 (endTime p.2) ≠ η q.1 (endTime q.2))
    (s : Fin m → Bool → Fin n) (U : FramedWeb (𝓡∂ 2) D n)
    (hf : U.frames = webFrames (Fin.elim0 : Fin 0 → _)
      fun j => verticalCurve (𝓡∂ 2) (γ j) (η j))
    (hv : U.vertices = ∅)
    (hs : U.states = webStates (fun j => verticalCurve (𝓡∂ 2) (γ j) (η j)) s) :
    FockGoncharovTorus.eval y (φ (StatedSLnSkein.mk oD R ((1 : Rˣ) ^ n) U)) =
      ∏ j, SnakePaths.pieceMatrix (fun f b => y (τ.smallVertex f b))
        (((f j, a j), u j), ((f j, b j), v j)) (s j false) (s j true) := by
  have hbd : ∀ g k, τ.IsBoundaryEdge (τ.side g k) := fun g k =>
    ⟨(g, k), rfl, fun q hq => hsep hq⟩
  have hside : ∀ p : Fin m × Bool, γ p.1 (endTime p.2) ∈
      τ.edgeSet (τ.side (f p.1) (bif p.2 then b p.1 else a p.1)) := by
    rintro ⟨j, e⟩
    cases e
    · obtain ⟨x, hx, -, hxe⟩ := h0 j
      exact hxe ▸ τ.faceMap_mem_edgeSet hx
    · obtain ⟨x, hx, -, hxe⟩ := h1 j
      exact hxe ▸ τ.faceMap_mem_edgeSet hx
  have hA : IsArcs (𝓡∂ 2) γ := ⟨hγ, hγ', hinj, fun j t ht => by
    constructor
    · intro hb
      by_contra hne
      push Not at hne
      have hi := hint j t ⟨lt_of_le_of_ne ht.1 (Ne.symm hne.1), lt_of_le_of_ne ht.2 hne.2⟩
      rw [← (𝓡∂ 2).compl_boundary] at hi
      exact hi hb
    · rintro (rfl | rfl)
      · exact edgeSet_subset_boundary (hbd _ _) (hside (j, false))
      · exact edgeSet_subset_boundary (hbd _ _) (hside (j, true))⟩
  have hS : IsSeparated (𝓡∂ 2) γ η fun j j' =>
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ r' ∈ Icc (0 : ℝ) 1, η j' r' < η j r := by
    refine ⟨fun j => (hη j).contDiffOn, fun j j' hne t ht t' ht' e => ?_, fun j j' h => h,
      fun p q hpq hw => hends p q hpq ?_⟩
    · exact (hmeet j j' hne t ht t' ht' e).imp_right fun h r hr r' hr' => h r' hr' r hr
    · rw [connectedComponentIn_boundary_eq (hbd _ _) (hside p),
        connectedComponentIn_boundary_eq (hbd _ _) (hside q)] at hw
      refine hsep (?_ : τ.side (f p.1) _ = τ.side (f q.1) _)
      by_contra hne
      exact Set.disjoint_left.1 (τ.edgeSet_disjoint hne) (hside p) (hw ▸ hside p)
  have hU : U = riseWeb hA hS s := by
    refine FramedWeb.ext hf (hv.trans ?_) hs
    refine (Set.eq_empty_iff_forall_notMem.2 fun z hz => ?_).symm
    obtain ⟨hzi, x, hx⟩ := hz
    have hb : γ x.1 (endTime x.2) ∈ (𝓡∂ 2).boundary D :=
      edgeSet_subset_boundary (hbd _ _) (hside x)
    rw [← (𝓡∂ 2).compl_boundary] at hzi
    exact hzi (congrArg Prod.fst hx ▸ hb)
  rw [hU]
  refine (map_mk_riseWeb_eq_prod hX
    ((FockGoncharovTorus.eval y).comp φ : _ →ₐ[R] R).toRingHom.toMonoidHom htr hA hS s).trans
    (Finset.prod_congr rfl fun j _ => ?_)
  have hcases : ∀ a b : Fin 3, b = a ∨ b = exitSide a false ∨ b = exitSide a true := by decide
  rcases hcases (a j) (b j) with hb | hb | hb
  · rw [hb]
    rw [hT _ _ _ (f j) (a j) (u j) (v j) (htr j) (h0 j) (hb ▸ h1 j)]
    simp
  all_goals
    rw [hb]
    exact eval_mk_riseWeb_corner (hφ (f j)) y _ _ _ (a j) _ (h0 j) (hb ▸ h1 j)

end Skein
