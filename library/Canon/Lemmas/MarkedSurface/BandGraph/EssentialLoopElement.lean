/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.BandGraph.LoopElementCases
import Canon.Lemmas.MarkedSurface.BandGraph.LoopValue
import Canon.Lemmas.MarkedSurface.BandGraph.LoopPathExists
import Canon.Lemmas.MarkedSurface.SnakeGraph.RealisationChart
import Canon.Lemmas.MarkedSurface.TaggedArc.CuspPuncture
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary
import Canon.MarkedSurface.BandGraph.LoopElement

/-!
# Loop elements of unpunctured surfaces

Every essential loop runs around a closed path, and the good matchings of every such path, of
least length or not, give the same element, so every essential loop has exactly one.

## Main results

* `MarkedSurface.existsUnique_isLoopElement`: existence and uniqueness.
* `MarkedSurface.EssentialLoop.exists_runsAround`: every loop runs around a closed path.
* `MarkedSurface.IsLoopElement.sum_goodMatchings_eq`: the matchings of any path of the loop.
-/

open Set Function Cluster ClusterAlgebra
open scoped Manifold ContDiff Classical

noncomputable section

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {n : ℕ} {T : Fin n → Arc (𝓡∂ 2) M}
  {P F : Type*} [CoefficientSemifield P] [Field F] [Algebra (MonoidAlgebra ℤ P) F]
  {S₀ : SemifieldSeed P F (Fin n)}

/-- The value of a loop: one element satisfies the equation of the good matchings of every closed
path around which a representative runs. -/
theorem exists_forall_sum_goodMatchings_eq (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    {d₀ : ℕ} {c₀ : CrossingPath R.triangulation.side d₀} {ℓ : EssentialLoop (𝓡∂ 2) M}
    (hc₀ : c₀.RunsAround ℓ) :
    ∃ z : F, ∀ (d : ℕ) (c : CrossingPath R.triangulation.side d) (hc : c.RunsAround ℓ),
      ∀ (Pmin : Finset c.SnakeEdge) (J : Finset c.SnakeEdge → Finset (Fin d)),
        c.IsMinimalMatching Pmin → (∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) →
        ∃ s : P,
          (s : WithZero P) =
            ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) ≠ 0 ∧
          SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
            ∑ Q ∈ c.goodMatchings,
              SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.1 S₀.x Q := by
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, L, π, hlift, hπ, hL, hV, hedge⟩ :=
    R.exists_lift_arcsAt
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  have hB := (hlift.isSignedAdjacencyMatrix_iff hT hTri S₀.B).1 ⟨R, hB₀.symm⟩
  have hY : (L.arcSystem hι).IsTriangulation (range fun i => arcOrbit L (T i)) := by
    have h := (isTriangulation_arcOrbit_iff L hι _).2 hTri
    rwa [← range_comp] at h
  obtain ⟨Mod, Ev, hco, -, -, -, hx, hy⟩ := Farey.exists_start_at hι
    ((arcOrbit_injective L).comp hT) hY hB hV (edge := Sum.elim some fun _ => none)
    (fun i => rfl) hedge
    (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) hπ
  -- no arc encloses another one
  have hloop : ∀ (l a : FareySet.ArcOrbit C G) (q : FareySet.CuspOrbit C G),
      ¬ FareySet.IsLoopAround l a q := fun l a q ⟨b, u, g, hbq, hg, _, _, _⟩ => by
    have hq := (isPuncture_markedPoint_iff L q).2 ⟨b, hbq, hg.isPunctureCusp⟩
    exact (𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _ |>.1 hq.2 (hbd _ hq.1)
  have hxv : ∀ e, Ev.toF ((Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).x e) =
      Sum.elim S₀.x (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    have h := hx e
    simp only [Farey.Chart.Evaluation.normalized, Ev.toP_x, map_one, div_one] at h
    refine h.trans ?_
    rcases R.triangulation.side e.1 e.2 with i | i
    · show S₀.x i * _ = _
      rw [Finset.prod_eq_one fun b hb => ?_, mul_one]
      · rfl
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hb).2
        exact absurd hq (hloop _ _ q)
    · rfl
  have hyv : ∀ e, Ev.toP ((Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).y e) =
      Sum.elim S₀.y (fun _ => 1) (R.triangulation.side e.1 e.2) := fun e => by
    refine (hy e).trans ?_
    rcases R.triangulation.side e.1 e.2 with i | i
    · show S₀.y i / _ = _
      rw [Finset.prod_eq_one fun b hb => ?_, div_one]
      · rfl
      · obtain ⟨q, hq⟩ := (Finset.mem_filter.1 hb).2
        exact absurd hq (hloop _ _ q)
    · rfl
  have hglue : ∀ {d : ℕ} (c : CrossingPath R.triangulation.side d) j,
      (Farey.sideChart (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      (Sum.elim some fun _ => none)).glue (c.exitDart j) = c.entryDart j := fun c j =>
    Farey.partner_eq_of_glued (R.triangulation :
      Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side_le_two
      ⟨(c.side_exit j).trans (c.side_entry j).symm, c.exit_ne_entry j⟩
  refine ⟨c₀.loopVar Ev hc₀.1.1, fun d c hc Pmin J hmin hJ => ?_⟩
  obtain ⟨s, hs, hsum⟩ :=
    c.exists_sum_eq_mul_loopVar Ev hc.1 hc.1.1 rfl (hglue c) hxv hyv hmin J hJ
  rw [hco, hc₀.loopVar_eq Ev hc hc₀.1.1 hc.1.1 rfl (hglue c₀) (hglue c) hπ hL Mod] at hsum
  refine ⟨s, hs, mul_ne_zero ?_ (Finset.prod_ne_zero_iff.2 fun j _ => ?_), hsum⟩
  · rw [← hco]
    exact Ev.coeff_ne_zero s
  · have h := hxv (c.entryDart j)
    rw [show R.triangulation.side (c.entryDart j).1 (c.entryDart j).2 = Sum.inl (c.label j) from
      c.side_entry j] at h
    exact fun h0 => Ev.toF_ne_zero (Farey.Chart.x_mem _ _) (h.trans h0)

/-- **An essential loop with a closed path has exactly one loop element.** -/
theorem existsUnique_isLoopElement (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (R : Realisation o T) (hB₀ : S₀.B = R.matrix)
    {d₀ : ℕ} {c₀ : CrossingPath R.triangulation.side d₀} {ℓ : EssentialLoop (𝓡∂ 2) M}
    (hc₀ : c₀.RunsAround ℓ) :
    ∃! z : F, ∃ ζ, ℓ.IsParametrisation ζ ∧ IsLoopElement R S₀ ζ 0 z := by
  obtain ⟨z, hz⟩ := exists_forall_sum_goodMatchings_eq (S₀ := S₀) hS hbd hT hTri R hB₀ hc₀
  have hex : ∃ d, ∃ c : CrossingPath R.triangulation.side d, c.RunsAround ℓ := ⟨d₀, c₀, hc₀⟩
  obtain ⟨c, hc⟩ := Nat.find_spec hex
  obtain ⟨Pmin, hmin, -⟩ := c.existsUnique_isMinimalMatching hc.1.1
  choose! J hJ using fun Q (hQ : Q ∈ c.goodMatchings) =>
    (c.existsUnique_isHeightSet hmin (show c.IsPerfectMatching Q by
      simpa [CrossingPath.perfectMatchings] using (Finset.mem_filter.1 hQ).1)).exists
  obtain ⟨s, hs, -, hsum⟩ := hz _ c hc Pmin J hmin hJ
  obtain ⟨hcl, ζ, hζ, hcζ⟩ := hc
  refine ⟨z, ⟨ζ, hζ, (hζ.isLoopElement_iff hbd z).2 ⟨_, c, Pmin, J, s,
    ⟨hcζ, fun d' c' h => Nat.find_min' hex ⟨c', h.elim fun _ h => h.2.1, ζ, hζ, h⟩⟩, hmin, hJ, hs, hsum⟩⟩, ?_⟩
  rintro z' ⟨ζ', hζ', h'⟩
  obtain ⟨d', c', Pmin', J', s', hc', hmin', hJ', hs', hsum'⟩ := (hζ'.isLoopElement_iff hbd z').1 h'
  obtain ⟨s'', hs'', hne, hsum''⟩ := hz d' c' ⟨hc'.isClosed, ζ', hζ', hc'.1⟩ Pmin' J' hmin' hJ'
  obtain rfl : s' = s'' := WithZero.coe_inj.1 (hs'.trans hs''.symm)
  exact mul_left_cancel₀ hne (hsum'.trans hsum''.symm)

/-- **The good matchings of every closed path of a loop give its element.** -/
theorem IsLoopElement.sum_goodMatchings_eq {ℓ : EssentialLoop (𝓡∂ 2) M} {R : Realisation o T}
    {ζ : C(Circle, {x : S // x ∉ (↑M : Set S)})} (hζ : ℓ.IsParametrisation ζ)
    {z : F} (h : IsLoopElement R S₀ ζ 0 z) (hS : IsBordered o M)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) (hT : Injective T)
    (hTri : IsIdealTriangulation (range T)) (hB₀ : S₀.B = R.matrix) {d : ℕ}
    {c : CrossingPath R.triangulation.side d} (hc : c.RunsAround ℓ) {Pmin : Finset c.SnakeEdge}
    (hmin : c.IsMinimalMatching Pmin) {J : Finset c.SnakeEdge → Finset (Fin d)}
    (hJ : ∀ Q ∈ c.goodMatchings, c.IsHeightSet Pmin Q (J Q)) :
    ∃ s : P,
      (s : WithZero P) =
        ∑ Q ∈ c.goodMatchings, ((∏ j ∈ J Q, S₀.y (c.label j) : P) : WithZero P) ∧
      SemifieldSeed.coeff s * (∏ j, S₀.x (c.label j)) * z =
        ∑ Q ∈ c.goodMatchings,
          SemifieldSeed.coeff (∏ j ∈ J Q, S₀.y (c.label j)) * c.goodWeight hc.1 S₀.x Q := by
  obtain ⟨z₀, hz⟩ := exists_forall_sum_goodMatchings_eq (S₀ := S₀) hS hbd hT hTri R hB₀ hc
  obtain ⟨d', c', Pmin', J', s', hc', hmin', hJ', hs', hsum'⟩ := (hζ.isLoopElement_iff hbd z).1 h
  obtain ⟨s'', hs'', hne, hsum''⟩ := hz d' c' ⟨hc'.isClosed, ζ, hζ, hc'.1⟩ Pmin' J' hmin' hJ'
  obtain rfl : s' = s'' := WithZero.coe_inj.1 (hs'.trans hs''.symm)
  obtain rfl : z = z₀ := mul_left_cancel₀ hne (hsum'.trans hsum''.symm)
  obtain ⟨s, hs, -, hsum⟩ := hz d c hc Pmin J hmin hJ
  exact ⟨s, hs, hsum⟩

omit [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] [T2Space S] in
/-- Every essential loop has a parametrisation. -/
theorem EssentialLoop.exists_isParametrisation (ℓ : EssentialLoop (𝓡∂ 2) M) :
    ∃ ζ, ℓ.IsParametrisation ζ := by
  obtain ⟨⟨L, hL⟩, rfl⟩ := Quot.exists_rep ℓ
  obtain ⟨f, hinj, hr, hoff, -⟩ := id hL
  refine ⟨⟨fun z => ⟨f z, (hoff z).1⟩, f.continuous.subtype_mk _⟩,
    fun z w e => hinj (congrArg Subtype.val e), ?_⟩
  show EssentialLoop.IsRepresentative _ (range fun z => f z)
  rw [hr]
  exact ⟨hL, rfl⟩

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- **Every essential loop runs around a closed path of triangles.** -/
theorem EssentialLoop.exists_runsAround (R : Realisation o T) (ℓ : EssentialLoop (𝓡∂ 2) M) :
    ∃ (d : ℕ) (c : CrossingPath R.triangulation.side d), c.RunsAround ℓ := by
  obtain ⟨ζ, hζ⟩ := ℓ.exists_isParametrisation
  obtain ⟨d, c, η, hη, hc⟩ := R.exists_followsLoop_of_not_nullhomotopic hζ.not_nullhomotopic
  exact ⟨d, c, hc.1, ζ, hζ, η, hη, hc⟩

end MarkedSurface
