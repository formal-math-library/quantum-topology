/-
Lemmas only: the local term of a hyperbolic crossing from the boundary classes.
-/
import Canon.Lemmas.Homfly.FramedSkein.WindowTurns
import Canon.Lemmas.SkeinCount.Invariance.Nodal
import Canon.Lemmas.SkeinCount.Invariance.Relation
import Canon.Lemmas.SkeinCount.Walls.Hyperbolic.Linking

/-!
# The local term at a hyperbolic crossing

On the side `g < 0` a curve passes with the positive crossing as boundary, on the side `0 < g` one
with the negative crossing.  On one of the sides there is also the smoothed curve, of Euler
characteristic one less, with the oriented smoothing: on the side of the negative crossing it has
the weight of the others, on that of the positive crossing the opposite weight.  By the crossing
relation the contributions agree modulo the relations
(`SkeinsOnBranes.HyperbolicData.exists_hasLocalTerm`).
-/

open Set Filter Topology Skein Module
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [T2Space X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ConnectedSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M}
  {S : WeightedScheme B} {γ : ℝ → S.Param} {t₀ : ℝ} {c : S.Point}

namespace HyperbolicData

variable (d : HyperbolicData S γ t₀ c)

/-- **The local term at a hyperbolic crossing.**  When the classes of the nearby framed boundaries
are those of a crossing relation, the hyperbolic crossing has a local term. -/
theorem exists_hasLocalTerm (h : IsHyperbolicCrossing B S.time S.curve S.moduli S.weight γ t₀ c)
    (hdim : finrank ℝ E = 6) (hγ : Continuous γ)
    (hclass : ∃ Lp Lm L₀ : OrientedLinkClass IM M,
      Homfly.FramedSkein.ofClass B.orientation (framingVar M) (genusVar M) (unknotValue M) Lp -
          Homfly.FramedSkein.ofClass B.orientation (framingVar M) (genusVar M) (unknotValue M) Lm =
        genusVar M • Homfly.FramedSkein.ofClass B.orientation (framingVar M) (genusVar M)
        (unknotValue M) L₀ ∧
      ∀ᶠ t in 𝓝[d.times \ {t₀}] t₀,
        ((S.curve (d.curveAt t)).IsEmbedded →
          (S.curve (d.curveAt t)).IsTransverse B (S.time (γ t)) →
          ∀ L, (S.curve (d.curveAt t)).HasLink B (S.time (γ t)) L →
            (d.param t < 0 → L = Lp) ∧ (0 < d.param t → L = Lm)) ∧
        (0 < d.smoothParam t → (S.curve (d.smoothAt t)).IsEmbedded →
          (S.curve (d.smoothAt t)).IsTransverse B (S.time (γ t)) →
          ∀ L, (S.curve (d.smoothAt t)).HasLink B (S.time (γ t)) L → L = L₀)) :
    ∃ P, S.HasLocalTerm γ (Icc 0 1 \ {t₀}) t₀ (insert c (S.nodalOver (γ t₀) c)) P := by
  obtain ⟨k, hk⟩ := d.exists_eventually_chainNumber hdim hγ
  obtain ⟨Lp, Lm, L₀, hrel, hL⟩ := hclass
  have hmem : Finsupp.single Lp (1 : Scalars M) - Finsupp.single Lm 1 -
      genusVar M • Finsupp.single L₀ 1 ∈ Submodule.span (Scalars M)
        (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)) := by
    exact (Submodule.Quotient.mk_eq_zero _).1 (sub_eq_zero.2 hrel :)
  -- the node has a boundary point
  obtain ⟨p, q, -, hp, hq, hpq, -⟩ := h.2.2.2
  have hbdry : d.branch false 0 ∈ (𝓡∂ 2).boundary (S.curve c).carrier := by
    rcases Sym2.eq_iff.1 (((hpq _ _).1 d.toFun_branch_zero_true.symm).resolve_left
      d.branch_zero_ne) with ⟨hx, -⟩ | ⟨hx, -⟩
    · exact hx ▸ hp
    · exact hx ▸ hq
  have hχ := NodalMap.IsomorphicWithNodes.smoothedEuler_eq_sub_one d.nodes_eq d.isomorphic
    (Or.inr ⟨_, Sym2.mem_mk_left _ _, hbdry⟩)
  have hne : c ≠ d.nodal := fun he => by
    rw [← he] at hχ
    omega
  rw [S.nodalOver_eq_singleton_of_doublePoint d.nodes_eq d.isTransverse
    (fun x y => (d.eq_iff x y).1) (d.inter_nodal_zero.ge rfl).2 d.isomorphic]
  -- the class `L₁` on the side without smoothed curves and `L₂` on the other side
  obtain ⟨L₁, L₂, h₁, h₂, hadd⟩ : ∃ L₁ L₂ : OrientedLinkClass IM M,
      (∀ t L, d.smoothParam t < 0 → (d.param t < 0 → L = Lp) ∧ (0 < d.param t → L = Lm) → L = L₁) ∧
      (∀ t L, 0 < d.smoothParam t → (d.param t < 0 → L = Lp) ∧ (0 < d.param t → L = Lm) → L = L₂) ∧
      ∀ n, Finsupp.single L₂ (HahnSeries.single n (d.weight • framing M k)) +
          Finsupp.single L₀ (HahnSeries.single (n + 1) (d.smoothWeight • framing M k)) -
          Finsupp.single L₁ (HahnSeries.single n (d.weight • framing M k)) ∈
        Submodule.span (Scalars M)
          (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M)) := by
    rcases d.smoothSide with ⟨hp, hw⟩ | ⟨hp, hw⟩ <;> rw [hp, hw]
    · exact ⟨Lp, Lm, fun t L ht h => h.1 ht, fun t L ht h => h.2 ht,
        fun n => single_add_single_sub_mem_of_triple hmem n _⟩
    · exact ⟨Lm, Lp, fun t L ht h => h.2 (neg_lt_zero.1 ht), fun t L ht h => h.1 (neg_pos.1 ht),
        fun n => single_add_single_neg_sub_mem (single_add_single_sub_mem_of_triple hmem n _)⟩
  refine ⟨Finsupp.single L₁
    (HahnSeries.single (-(S.curve c).smoothedEuler) (d.weight • framing M k)),
    S.hasLocalTerm_of_degeneration (c := c) (cv := d.nodal) hne hχ d.isOpen_near d.mem_near
      d.isOpen_nearNodal d.mem_nearNodal d.times_mem d.mem_times d.smoothParam_mono
      d.smoothParam_zero d.eventually_near d.eventually_nearNodal (fun t ht => ⟨⟨_,
        d.inter_moduli t ht, d.weight_eq t ht⟩, d.inter_nodal_of_neg t ht,
        fun hg => ⟨_, d.inter_nodal_of_pos t ht hg, d.weight_smooth t ht hg⟩⟩) ?_ ?_⟩
  all_goals
    have hle : 𝓝[Icc 0 1 \ {t₀}] t₀ ≤ 𝓝[d.times \ {t₀}] t₀ := nhdsWithin_le_iff.2 <| inter_mem
      (nhdsWithin_mono t₀ sdiff_subset d.times_mem)
      (mem_of_superset self_mem_nhdsWithin fun _ h => h.2)
    filter_upwards [(hk.filter_mono (nhdsWithin_mono _ sdiff_subset)).filter_mono hle,
      hL.filter_mono hle, hle self_mem_nhdsWithin] with t htk htL htT hg
  · intro x hx he htr L hLx
    obtain rfl : x = d.curveAt t :=
      singleton_eq_singleton_iff.1 (hx.symm.trans (d.inter_moduli t htT.1))
    rw [h₁ t L hg (htL.1 he htr L hLx), htk.1 htr]
    convert Submodule.zero_mem (Submodule.span (Scalars M)
      (Homfly.framedRelators B.orientation (framingVar M) (genusVar M) (unknotValue M))) using 1
    exact Finsupp.ext fun i => sub_self _
  · intro x y hx hy he htr he' htr' L hLx L' hLy
    obtain rfl : x = d.curveAt t :=
      singleton_eq_singleton_iff.1 (hx.symm.trans (d.inter_moduli t htT.1))
    obtain rfl : y = d.smoothAt t :=
      singleton_eq_singleton_iff.1 (hy.symm.trans (d.inter_nodal_of_pos t htT.1 hg))
    rw [h₂ t L hg (htL.1 he htr L hLx), htk.1 htr, htL.2 hg he' htr' L' hLy, htk.2 hg htr']
    exact hadd _

end HyperbolicData

end SkeinsOnBranes

end
