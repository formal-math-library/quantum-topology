/-
A piece of a crossing surface that returns to the same edge of the tree lies on one side.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Piece
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.ExtremalPiece
import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.PieceMap

/-!
# A returning piece is one-sided

Let a surface cross a collared set, and let a piece of it off the set have the paths in its
closure between rim points homotopic into the set.  In the tree of the set all these rim points
then give one edge, and the piece is at one of its ends, so along its rim the piece is on one
side of the set: no separation or orientation hypothesis is needed.

## Main results

* `NormalSurfaces.TorusPosition.exists_rim_segment`: from a point of the piece near the rim a
  short path in its closure leads to the rim.
* `NormalSurfaces.TorusPosition.isOneSided_of_returning`
-/

noncomputable section

open Set Topology Filter Canon
open Path.Homotopic.Quotient renaming mk → qmk
open Path.Homotopic (Quotient)
open scoped unitInterval

namespace NormalSurfaces.TorusPosition

variable {M : Type*} [TopologicalSpace M] [LocallyPathConnectedSpace M]

/-- Near a point of the rim every point of a piece off `S` is joined to a point of the rim by a
short path in the closure of the piece. -/
theorem exists_rim_segment {S T E : Set M} (C : SideCrossing S T E) {y₀ : M} (p : ↥(S ∩ T))
    {O : Set M} (hO : O ∈ 𝓝 (p : M)) :
    ∀ᶠ y in 𝓝 (p : M), y ∈ pathComponentIn (T \ S) y₀ →
      ∃ (z : M) (_ : z ∈ closure (pathComponentIn (T \ S) y₀) ∩ S) (η : Path z y),
        ∀ t, η t ∈ closure (pathComponentIn (T \ S) y₀) ∩ O := by
  obtain ⟨G, hG, hGc, -, ε, hε, hε1, hnhds, hsub⟩ := C.exists_box p hO
  filter_upwards [hnhds] with y hyB hyP
  obtain ⟨q, ⟨hqG, ⟨hq1, hq2⟩⟩, rfl⟩ := hyB
  obtain ⟨hyT, hyS⟩ := pathComponentIn_subset hyP
  have hb : q.1.2.2 = 0 := (C.mem_right q).1 hyT
  have ha : q.1.2.1 ≠ 0 := fun h => hyS ((C.mem_left q).2 h)
  have hdom : ∀ t : I, |(t : ℝ) * q.1.2.1| < 1 ∧ |(0 : ℝ)| < 1 ∧
      ((q.1.1 : M) ∈ E → 0 ≤ (t : ℝ) * q.1.2.1 + 0) := fun t => by
    refine ⟨?_, by simp, fun h => ?_⟩
    · rw [abs_mul]
      refine lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) ?_) q.2.1
      rw [abs_of_nonneg t.2.1]
      exact t.2.2
    · have h0 := q.2.2.2 h
      rw [hb] at h0
      rw [add_zero] at h0 ⊢
      exact mul_nonneg t.2.1 h0
  let γ : C(I, M) := ⟨fun t => C.tube ⟨(q.1.1, (t : ℝ) * q.1.2.1, 0), hdom t⟩,
    C.isOpenEmbedding_tube.continuous.comp ((continuous_const.prodMk
      ((continuous_subtype_val.mul continuous_const).prodMk continuous_const)).subtype_mk _)⟩
  have h1 : γ 1 = C.tube q := congrArg C.tube (Subtype.ext
    (Prod.ext rfl (Prod.ext (one_mul _) hb.symm)))
  have h0 : γ 0 = (q.1.1 : M) := by
    refine (congrArg C.tube ?_).trans (C.tube_zero q.1.1)
    exact Subtype.ext (Prod.ext rfl (Prod.ext (by simp) rfl))
  -- off the set the path stays in the piece
  have hpos : ∀ t : I, 0 < (t : ℝ) → γ t ∈ pathComponentIn (T \ S) y₀ := fun t ht => by
    let δ : C(I, I) := ⟨fun u => ⟨1 - (1 - (t : ℝ)) * u,
      by nlinarith [t.2.1, t.2.2, u.2.1, u.2.2], by nlinarith [t.2.1, t.2.2, u.2.1, u.2.2]⟩,
      by fun_prop⟩
    refine (pathComponentIn_congr hyP).le ⟨⟨γ.comp δ, ?_, ?_⟩, fun u => ?_⟩
    · exact (congrArg γ (Subtype.ext (by simp [δ]) : δ 0 = 1)).trans h1
    · exact congrArg γ (Subtype.ext (by simp [δ]))
    · refine ⟨(C.mem_right _).2 rfl, fun hS => ?_⟩
      have h : (1 - (1 - (t : ℝ)) * u) * q.1.2.1 = 0 := (C.mem_left _).1 hS
      rcases mul_eq_zero.1 h with h | h
      · nlinarith [t.2.2, u.2.1, u.2.2]
      · exact ha h
  have hmem : ∀ t, γ t ∈ closure (pathComponentIn (T \ S) y₀) := fun t => by
    rcases t.2.1.eq_or_lt with h | h
    · have hc := γ.continuous.continuousWithinAt.mem_closure_image (x := (0 : I))
        (s := {u : I | 0 < (u : ℝ)}) ?_
      · rw [show t = 0 from Subtype.ext h.symm]
        exact closure_mono (by rintro _ ⟨u, hu, rfl⟩; exact hpos u hu) hc
      · rw [mem_closure_iff_nhds]
        intro U hU
        obtain ⟨r, hr, hrU⟩ := Metric.mem_nhds_iff.1 hU
        refine ⟨⟨min (r / 2) 1, le_min (half_pos hr).le zero_le_one, min_le_right _ _⟩,
          hrU ?_, lt_min (half_pos hr) one_pos⟩
        rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
          abs_of_nonneg (le_min (half_pos hr).le zero_le_one)]
        exact (min_le_left _ _).trans_lt (half_lt_self hr)
    · exact subset_closure (hpos t h)
  refine ⟨q.1.1, ⟨h0 ▸ hmem 0, q.1.1.2.1⟩, ⟨γ, h0, h1⟩, fun t => ⟨hmem t, hsub ?_⟩⟩
  refine ⟨⟨(q.1.1, (t : ℝ) * q.1.2.1, 0), hdom t⟩, ⟨hqG, ⟨?_, neg_neg_of_pos hε, hε⟩⟩, rfl⟩
  obtain ⟨hl, hr⟩ := hq1
  constructor <;> nlinarith [t.2.1, t.2.2]

/-- A piece whose paths between rim points are homotopic into the collared set is on one side of
it along its rim. -/
theorem isOneSided_of_returning [T2Space M] [PathConnectedSpace M]
    (hloc : ∀ x : M, ∃ N ∈ 𝓝 x, ∀ (a : M) (l : Path a a), range l ⊆ N →
      l.Homotopic (Path.refl a))
    {D : TwoSidedCut M} {T E : Set M} (C : SideCrossing D.surface T E) {y₀ : M}
    (hpaths : ∀ z ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface,
      ∀ z' ∈ closure (pathComponentIn (T \ D.surface) y₀) ∩ D.surface, ∀ θ : Path z z',
        (∀ t, θ t ∈ closure (pathComponentIn (T \ D.surface) y₀)) →
        ∃ η : Path z z', (∀ t, η t ∈ D.surface) ∧ θ.Homotopic η) :
    ∃ a : ℝ, a ≠ 0 ∧ ∀ p ∈ C.rim (pathComponentIn (T \ D.surface) y₀), ∀ᶠ y in 𝓝 (p : M),
      y ∈ pathComponentIn (T \ D.surface) y₀ →
        ∀ h : y ∈ range D.collar, 0 < a * (D.coord ⟨y, h⟩).2 := by
  set S := D.surface
  set P := pathComponentIn (T \ S) y₀
  have hPS : ∀ y ∈ P, y ∈ Sᶜ := fun y hy => (pathComponentIn_subset hy).2
  have hcoord : ∀ {y}, y ∈ P → ∀ h : y ∈ range D.collar, (D.coord ⟨y, h⟩).2 ≠ 0 :=
    fun {y} hy h h0 => hPS y hy (by
      rw [← show _ = y from D.collar_coord ⟨y, h⟩, ← Prod.mk.eta (p := D.coord ⟨y, h⟩)]
      exact D.collar_mem_surface_iff.2 h0)
  -- two points of the piece near the rim have the same sign
  have hsame : ∀ {y y' z z'} (_ : z ∈ closure P ∩ S) (_ : z' ∈ closure P ∩ S) (η : Path z y)
      (η' : Path z' y'), (∀ t, η t ∈ closure P ∩ range D.collar) →
      (∀ t, η' t ∈ closure P ∩ range D.collar) → y ∈ P → y' ∈ P →
      ∀ (h : y ∈ range D.collar) (h' : y' ∈ range D.collar),
        0 < (D.coord ⟨y, h⟩).2 * (D.coord ⟨y', h'⟩).2 := by
    intro y y' z z' hz hz' η η' hη hη' hy hy' h h'
    obtain ⟨ρ, hρ⟩ := ((pathComponentIn_congr hy).ge hy' : JoinedIn (T \ S) y y')
    have hρP : ∀ t, ρ t ∈ P := fun t => by
      refine (pathComponentIn_congr hy).le ⟨(ρ.subpath 0 t).cast ρ.source.symm rfl, fun u => ?_⟩
      obtain ⟨r, -, hr⟩ := (Path.range_subpath ρ 0 t) ▸ mem_range_self (f := ρ.subpath 0 t) u
      exact hr ▸ hρ r
    obtain ⟨κ, hκ, hh⟩ := hpaths z hz z' hz' ((η.trans ρ).trans η'.symm) fun t => by
      simp only [Path.trans_apply, Path.symm_apply, Function.comp_apply]
      split_ifs
      exacts [(hη _).1, subset_closure (hρP _), (hη' _).1]
    have hend : ∀ {u : M} {w : M} (hu : u ∈ P) (hR : u ∈ range D.collar) (hw : w ∈ S)
        (ζ : Path w u), (∀ t, ζ t ∈ range D.collar) → ∀ q : Quotient z w,
        Piece.of (W := Sᶜ) (hPS u hu) (q.trans (qmk ζ)) =
          D.side (hcoord hu hR) (Piece.of hw q) := by
      intro u w hu hR hw ζ hζ q
      have key : ∀ {v : M} (hv : v ∈ Sᶜ) (he : v = D.collar ((D.coord ⟨u, hR⟩).1,
          (D.coord ⟨u, hR⟩).2)) (ζ : Path w v), (∀ t, ζ t ∈ range D.collar) →
          Piece.of hv (q.trans (qmk ζ)) = D.side (hcoord hu hR) (Piece.of hw q) := by
        rintro _ hv rfl ζ hζ
        exact D.of_trans_collar hw _ (hcoord hu hR) (mul_self_pos.2 (hcoord hu hR)) ζ hζ q
      exact key _ (D.collar_coord ⟨u, hR⟩).symm ζ hζ
    have he : Piece.of hz'.2 (qmk κ) = Piece.of hz.2 (qmk (Path.refl z)) := by
      refine Eq.trans ?_ (Piece.of_trans hz.2 hz'.2 (qmk (Path.refl z)) κ hκ)
      rw [Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans]
    have hv : Piece.of (W := Sᶜ) (hPS y' hy') ((qmk κ).trans (qmk η')) =
        Piece.of (W := Sᶜ) (hPS y hy) ((qmk (Path.refl z)).trans (qmk η)) := by
      refine Eq.trans ?_ (Piece.of_trans (W := Sᶜ) (hPS y hy) (hPS y' hy')
        ((qmk (Path.refl z)).trans (qmk η)) ρ fun t => hPS _ (hρP t))
      congr 1
      rw [← Path.Homotopic.Quotient.eq.2 hh, Path.Homotopic.Quotient.mk_refl,
        Path.Homotopic.Quotient.refl_trans]
      simp [Path.Homotopic.Quotient.trans_assoc]
    rw [hend hy' h' hz'.2 η' fun t => (hη' t).2, he, hend hy h hz.2 η fun t => (hη t).2] at hv
    by_contra! hle
    have hlt := hle.lt_of_ne (mul_ne_zero (hcoord hy h) (hcoord hy' h'))
    rcases (hcoord hy h).lt_or_gt with hs | hs
    · rw [D.side_eq_side (hcoord hy h) (neg_ne_zero.2 one_ne_zero) (by linarith),
        D.side_eq_side (hcoord hy' h') one_ne_zero (by nlinarith)] at hv
      exact D.minus_ne_plus_self hloc _ hv.symm
    · rw [D.side_eq_side (hcoord hy h) one_ne_zero (by linarith),
        D.side_eq_side (hcoord hy' h') (neg_ne_zero.2 one_ne_zero) (by nlinarith)] at hv
      exact D.minus_ne_plus_self hloc _ hv
  by_cases hex : ∃ (y : M) (z : M) (_ : z ∈ closure P ∩ S) (η : Path z y),
      (∀ t, η t ∈ closure P ∩ range D.collar) ∧ y ∈ P
  · obtain ⟨y, z, hz, η, hη, hy⟩ := hex
    have hR : y ∈ range D.collar := η.target ▸ (hη 1).2
    refine ⟨(D.coord ⟨y, hR⟩).2, hcoord hy hR, fun p _ => ?_⟩
    filter_upwards [exists_rim_segment C p
      (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range p.2.1))] with y' hy' hy'P h'
    obtain ⟨z', hz', η', hη'⟩ := hy' hy'P
    exact hsame hz hz' η η' hη hη' hy hy'P hR h'
  · refine ⟨1, one_ne_zero, fun p _ => ?_⟩
    filter_upwards [exists_rim_segment C p
      (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range p.2.1))] with y' hy' hy'P _
    obtain ⟨z', hz', η', hη'⟩ := hy' hy'P
    exact absurd ⟨y', z', hz', η', hη', hy'P⟩ hex

end NormalSurfaces.TorusPosition

end
