/-
The signed count of self plumbings is the self-intersection number.
-/
import Canon.Lemmas.DiscEmbedding.Dual.PairSum
import Canon.Lemmas.DiscEmbedding.Dual.SignChart
import Canon.Lemmas.DiscEmbedding.Grope.FingerCommute.Step.SelfCount
import Canon.Lemmas.Links3.Proofs.TopologicalFour.PlumbedDiscs
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.TopologicalFour.Immersion.SelfIntersection

/-!
# The self-intersection number of a plumbed disc

For plumbed discs whose thickenings preserve the orientation of the 4-manifold, positive minus
negative self plumbings of a disc is its self-intersection number
`TopologicalFour.selfIntersectionNumber`.

## Main results

* `Published3.Links.PlumbedDiscs.selfIntersectionNumber_eq_selfCount`: the equality.
-/

open Set Metric Function Module
open scoped Manifold ContDiff
open DiscEmbedding (PlumbedDiscs)
open TopologicalFour (ClosedDisc selfIntersectionNumber)
open Manifold (intersectionSign)

noncomputable section

namespace Published3.Links.PlumbedDiscs

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 4) M]
  [IsManifold (𝓡∂ 4) 1 M] {ι : Type*} {o : Manifold.Orientation (𝓡∂ 4) M}
  {oc : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ))} {D : PlumbedDiscs (𝓡∂ 4) M ι}

/-- The disc `i` of a family. -/
def core (D : PlumbedDiscs (𝓡∂ 4) M ι) (i : ι) (x : ClosedDisc) : M := D.toFun i (x.val, 0)

/-- The sign of a self plumbing is the sign of the double point. -/
theorem intersectionSign_core (hD : D.PreservesOrientation (_root_.Orientation.prod oc oc) o)
    {i : ι} {z : (ι × ℂ) × (ι × ℂ)} (hz : z ∈ D.pairs) (h1 : z.1.1 = i) (h2 : z.2.1 = i)
    {x y : ClosedDisc} (hx : x.val = z.1.2) (hy : y.val = z.2.2) :
    intersectionSign ClosedDisc.orientation ClosedDisc.orientation o (core D i) (core D i) x y =
      if D.sign z then 1 else -1 := by
  set oc' : _root_.Orientation ℝ ℂ (Fin (finrank ℝ ℂ)) :=
    _root_.Orientation.reindex ℝ ℂ (finCongr Complex.finrank_real_complex.symm)
      Complex.orientation
  have hoc : _root_.Orientation.prod oc oc = _root_.Orientation.prod oc' oc' := by
    rcases _root_.Orientation.eq_or_eq_neg oc oc' (by simp) with h | h
    · rw [h]
    · rw [h, _root_.Orientation.prod_neg_neg]
  rw [hoc] at hD
  have hn := D.norm_pairs z hz
  have hd : ∀ {c : ℂ}, ‖c‖ + D.radius < 1 →
      MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡∂ 4) (fun u : ℂ => D.toFun i (u, 0)) c := fun {c} hc => by
    have h3 : (c, (0 : ℂ)) ∈ ball (0 : ℂ) 2 ×ˢ ball (0 : ℂ) D.radius :=
      ⟨mem_ball_zero_iff.2 (by linarith [D.radius_pos]), mem_ball_self D.radius_pos⟩
    have h4 : MDifferentiableAt 𝓘(ℝ, ℂ × ℂ) (𝓡∂ 4) (D.toFun i) (c, 0) :=
      ((D.contMDiffOn i).contMDiffAt
        ((isOpen_ball.prod isOpen_ball).mem_nhds h3)).mdifferentiableAt (by simp)
    exact h4.comp c (differentiableAt_id.prodMk (differentiableAt_const 0)).mdifferentiableAt
  have hv : ∀ w : ClosedDisc, MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ClosedDisc.val w := fun w =>
    ClosedDisc.contMDiff_val.mdifferentiableAt (by simp)
  have ho : ClosedDisc.orientation.Preserves Surface.CircleDomain.planeOrientation ClosedDisc.val :=
    Manifold.Orientation.preserves_comap _ ClosedDisc.val
      (ClosedDisc.contMDiff_val.of_le (by simp)) ClosedDisc.bijective_mfderiv_val
  have h := DiscEmbedding.intersectionSign_comp o (ho x) (ho y) (hv x) (hv y)
    (hx ▸ hd hn.1) (hy ▸ hd hn.2)
  have h' := DiscEmbedding.intersectionSign_pair D o oc' hz (hD _ _
    ⟨mem_ball_zero_iff.2 (by linarith [D.radius_pos]), mem_ball_self D.radius_pos⟩)
  rw [h1, h2, ← hx, ← hy] at h'
  exact h.trans h'

omit [IsManifold (𝓡∂ 4) 1 M] in
/-- Two points of one disc with the same image are equal or the two preimages of a self
plumbing. -/
theorem eq_or_exists_pair {i : ι} {x y : ClosedDisc} (h : core D i x = core D i y) :
    x = y ∨ ∃ z ∈ D.pairs, ∃ b, z.1.1 = i ∧ z.2.1 = i ∧
      x.val = (pairPoint z b).2 ∧ y.val = (pairPoint z (!b)).2 := by
  have hx := fun x : ClosedDisc => mem_closedBall_zero_iff.2 x.norm_val_le
  rcases D.eq_cases (hx x) (hx y) (v := 0) (w := 0) (by simpa using D.radius_pos)
    (by simpa using D.radius_pos) h with ⟨-, h1, -⟩ | ⟨z, hz, ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩⟩
  · exact Or.inl (ClosedDisc.ext h1)
  all_goals rw [DiscEmbedding.sheetFlip_zero, add_zero] at h3 h4
  · exact Or.inr ⟨z, hz, false, h1, h2, h3, h4⟩
  · exact Or.inr ⟨z, hz, true, h2, h1, h4, h3⟩

/-- **The self count is the self-intersection number.**  If the thickened discs preserve
orientation, `ℂ × ℂ` carrying the square of an orientation of `ℂ`, positive minus negative self
plumbings of the disc `i` is the self-intersection number of that disc. -/
theorem selfIntersectionNumber_eq_selfCount
    (hD : D.PreservesOrientation (_root_.Orientation.prod oc oc) o) (i : ι) :
    selfIntersectionNumber ClosedDisc.orientation o (fun x => D.toFun i (x.val, 0)) =
      D.selfCount i := by
  classical
  set F : ClosedDisc × ClosedDisc → ℤ := fun p =>
    intersectionSign ClosedDisc.orientation ClosedDisc.orientation o (core D i) (core D i) p.1 p.2
    with hFdef
  have hdiag : ∀ p, F p ≠ 0 → core D i p.1 = core D i p.2 ∧ p.1 ≠ p.2 := fun p hp =>
    ⟨(Manifold.intersectionSign_ne_zero_iff.1 hp).1, fun h => hp (by
      rw [hFdef]
      dsimp only
      rw [h]
      exact DiscEmbedding.intersectionSign_diag _ _)⟩
  have hF : ∑ᶠ p : {p : ClosedDisc × ClosedDisc // p.1 ≠ p.2}, F p.1 = ∑ᶠ p, F p := by
    rw [finsum_subtype_eq_finsum_cond (fun p : ClosedDisc × ClosedDisc => p.1 ≠ p.2)]
    refine finsum_congr fun p => ?_
    rw [finsum_eq_if]
    split_ifs with h
    · rfl
    · by_contra h'
      exact h (hdiag p (Ne.symm h')).2
  have hmem : ∀ z ∈ D.pairs, ∀ b, ‖(pairPoint z b).2‖ ≤ 1 := fun z hz b => by
    have := D.norm_pairs z hz
    have := D.radius_pos
    cases b
    exacts [by show ‖z.1.2‖ ≤ 1; linarith, by show ‖z.2.2‖ ≤ 1; linarith]
  let pt : ℂ → ClosedDisc := fun c => if h : ‖c‖ ≤ 1 then ClosedDisc.mk c h else
    ClosedDisc.mk 0 (by simp)
  have hpt : ∀ {c}, ‖c‖ ≤ 1 → (pt c).val = c := fun {c} h => by simp [pt, h]
  set S := D.pairs.filter fun z => z.1.1 = i ∧ z.2.1 = i with hS
  let T : ((ι × ℂ) × (ι × ℂ)) × Bool → ClosedDisc × ClosedDisc := fun q =>
    (pt (pairPoint q.1 q.2).2, pt (pairPoint q.1 (!q.2)).2)
  have hsupp : support F ⊆ ((S ×ˢ Finset.univ).image T : Finset _) := fun p hp => by
    obtain ⟨h1, h2⟩ := hdiag p hp
    obtain ⟨z, hz, b, hz1, hz2, hx, hy⟩ := (eq_or_exists_pair h1).resolve_left h2
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(z, b), Finset.mem_product.2
      ⟨Finset.mem_filter.2 ⟨hz, hz1, hz2⟩, Finset.mem_univ _⟩, Prod.ext ?_ ?_⟩)
    · exact ClosedDisc.ext ((hpt (hmem z hz b)).trans hx.symm)
    · exact ClosedDisc.ext ((hpt (hmem z hz (!b))).trans hy.symm)
  have hT : InjOn T (S ×ˢ (Finset.univ : Finset Bool) : Finset _) := by
    rintro ⟨z, b⟩ hz ⟨z', b'⟩ hz' h
    obtain ⟨hz, hz1, hz2⟩ : z ∈ D.pairs ∧ z.1.1 = i ∧ z.2.1 = i :=
      Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hz)).1
    obtain ⟨hz', hz1', hz2'⟩ : z' ∈ D.pairs ∧ z'.1.1 = i ∧ z'.2.1 = i :=
      Finset.mem_filter.1 (Finset.mem_product.1 (Finset.mem_coe.1 hz')).1
    by_contra hne
    have h1 := separated D hz hz' hne (by cases b <;> cases b' <;> simp [pairPoint, *])
    have h2 := congrArg ClosedDisc.val (Prod.ext_iff.1 h).1
    simp only [T, hpt (hmem z hz b), hpt (hmem z' hz' b')] at h2
    rw [h2, sub_self, norm_zero] at h1
    linarith [D.radius_pos]
  have hsum : ∑ᶠ p, F p = 2 * D.selfCount i := by
    rw [finsum_eq_sum_of_support_subset F hsupp, Finset.sum_image hT, Finset.sum_product,
      PlumbedDiscs.selfCount, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    obtain ⟨hz, hz1, hz2⟩ := Finset.mem_filter.1 hz
    have h1 : F (T (z, false)) = if D.sign z then 1 else -1 :=
      intersectionSign_core hD hz hz1 hz2 (hpt (hmem z hz false)) (hpt (hmem z hz true))
    have h2 : F (T (z, true)) = F (T (z, false)) :=
      Manifold.intersectionSign_symm_of_finrank_eq_two (by simp) _ _ _ _ _
    rw [Fintype.sum_bool, h2, h1, two_mul]
  show (∑ᶠ p : {p : ClosedDisc × ClosedDisc // p.1 ≠ p.2}, F p.1) / 2 = _
  rw [hF, hsum]
  simp

end Published3.Links.PlumbedDiscs
