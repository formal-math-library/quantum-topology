import Canon.Other.Proofs.Lemmas.FiniteType.BraidBox.LinkInvariant
import Canon.Other.Proofs.Lemmas.FiniteType.ClaspLinking
import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Closure
import Canon.Other.Proofs.Lemmas.Skein.SpaceWindow
import Canon.Other.Proofs.Skein.SkeinModule

/-!
# The linking number of a two-component link in space

It is an isotopy invariant, does not see a pure braid without winding put in a ball, is nonzero
for the closure of a clasp and changes sign with the direction of one circle.
-/

noncomputable section

open scoped Manifold ContDiff
open Module Function
open Canon.BraidGroup (ofWord)

namespace Canon.PureBraidClosure

/-- The Gauss integral of the two circles. -/
def linking (L : ProperLink (𝓡 3) Space 2 0) : ℝ :=
  gaussLinkingIntegral (L.circle 0) (L.circle 1)

lemma contDiff_circle {n : ℕ} (L : ProperLink (𝓡 3) Space n 0) (i : Fin n) :
    ContDiff ℝ ∞ (L.circle i) :=
  contMDiff_iff_contDiff.1 (L.isProperLinkFamily.circle_smooth i)

lemma areDisjointLoops_circle (L : ProperLink (𝓡 3) Space 2 0) :
    AreDisjointLoops (L.circle 0) (L.circle 1) :=
  ⟨(contDiff_circle L 0).of_le (by simp), (contDiff_circle L 1).of_le (by simp),
    L.isProperLinkFamily.circle_periodic 0, L.isProperLinkFamily.circle_periodic 1,
    fun s t h => absurd (L.isProperLinkFamily.circle_injective 0 1 s t h).1 (by decide)⟩

lemma linking_of_isIsotopic {L L' : ProperLink (𝓡 3) Space 2 0} (h : L.IsIsotopic L') :
    linking L = linking L' := by
  induction h with
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel K K' h =>
    obtain ⟨Φ, Ψ, hΦ, -, hfam, -, hends, -⟩ := h
    have hc : ∀ i, ContDiff ℝ ∞ (uncurry fun u t => Φ i (u, t)) := fun i =>
      contMDiff_iff_contDiff.1 (hΦ i)
    have key := gaussLinkingIntegral_eq_of_homotopy (X := ℝ)
      (Γ := fun u t => Φ 0 (u, t)) (Δ := fun u t => Φ 1 (u, t))
      (hc 0).continuous (contDiff_deriv_snd (hc 0)).continuous
      (hc 1).continuous (contDiff_deriv_snd (hc 1)).continuous
      (fun u => areDisjointLoops_circle
        ⟨fun i t => Φ i (u, t), fun i t => Ψ i (u, t), hfam u⟩) 0 1
    simpa [linking, fun i => funext fun t => (hends i t).1, fun i => funext fun t => (hends i t).2]
      using key

lemma fderiv_injective_of_isPositiveEmbedding {e : Space → Space}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e) (x : Space) :
    Function.Injective (fderiv ℝ e x) := by
  obtain ⟨-, -, h3, hf⟩ := he
  obtain ⟨f, -, -, hpos⟩ := hf x
  simp only [Skein.Closure.differential_eq_fderiv] at hpos
  set A := fderiv ℝ e x
  have hli : LinearIndependent ℝ fun i =>
      A (EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ)) := by
    by_contra hdep
    exact hpos.ne' (f.map_linearDependent _ hdep)
  refine (injective_iff_map_eq_zero A).2 fun v hv => ?_
  have hsum : ∑ i, v (Fin.cast h3 i) • A (EuclideanSpace.single (Fin.cast h3 i) (1 : ℝ)) = 0 := by
    simp only [← map_smul, ← map_sum]
    rw [← hv]
    congr 1
    refine (Fintype.sum_equiv (finCongr h3) _
      (fun j => v j • EuclideanSpace.single j (1 : ℝ)) fun i => rfl).trans ?_
    simpa [EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
  ext j
  simpa using Fintype.linearIndependent_iff.1 hli _ hsum (Fin.cast h3.symm j)

/-- A pure braid without winding in a ball, against straight strands there, leaves the linking
number unchanged. -/
theorem linking_eq_of_braid {m : ℕ} {w : BraidWord m} {e : Space → Space}
    (he : Skein.IsPositiveEmbedding (standardOrientation 3) e)
    (hw : BraidGroup.toPerm (ofWord w) = 1) (ht : BraidGroup.pairTurn (ofWord w) = 1)
    {g g' : ProperLink (𝓡 3) Space 2 0}
    (hg : g.image ∩ e '' BraidWord.box m = e '' BraidWord.geometricBraid w)
    (hg' : g'.image ∩ e '' BraidWord.box m = e '' BraidWord.geometricBraid ([] : BraidWord m))
    (hag : ∀ i, Set.range (g.circle i) \ e '' BraidWord.box m =
        Set.range (g'.circle i) \ e '' BraidWord.box m ∧
      ∀ s t, g.circle i s = g'.circle i t → g.circle i s ∉ e '' BraidWord.box m →
        SameRay ℝ (deriv (g.circle i) s) (deriv (g'.circle i) t)) :
    linking g = linking g' := by
  have see : ∀ (v : BraidWord m) (L : ProperLink (𝓡 3) Space 2 0),
      BraidGroup.toPerm (ofWord v) = 1 →
      L.image ∩ e '' BraidWord.box m = e '' BraidWord.geometricBraid v →
      BraidWord.SeesBraid e v L.circle := fun v L hv hL =>
    { isOpenEmbedding := he.1
      contDiff_map := contMDiff_iff_contDiff.1 he.2.1
      fderiv_injective := fderiv_injective_of_isPositiveEmbedding he
      isPure := hv
      contDiff := contDiff_circle L
      periodic := L.isProperLinkFamily.circle_periodic
      deriv_ne_zero := fun i t h =>
        L.isProperLinkFamily.circle_velocity i t ((curveVelocity_eq_deriv _ _).trans h)
      injective := L.isProperLinkFamily.circle_injective
      inter_box := by simpa [ProperLink.image] using hL }
  refine (see w g hw hg).gaussLinkingIntegral_eq (see [] g' (by simp [ofWord]) hg') ht
    hag (by decide)

/-- The second circle run backwards. -/
def reversed (L : ProperLink (𝓡 3) Space 2 0) : ProperLink (𝓡 3) Space 2 0 :=
  ofCurves (fun p t => L.circle p (if p = 1 then -t else t))
    (fun p => by
      split_ifs
      · exact (contDiff_circle L p).comp contDiff_neg
      · exact contDiff_circle L p)
    (fun p t => by
      dsimp only
      split_ifs
      · rw [neg_add, ← sub_eq_add_neg]
        exact (L.isProperLinkFamily.circle_periodic p).sub_eq (-t)
      · exact L.isProperLinkFamily.circle_periodic p t)
    (fun p t h => by
      split_ifs at h
      · rw [deriv_comp_neg, neg_eq_zero] at h
        exact L.isProperLinkFamily.circle_velocity p _ ((curveVelocity_eq_deriv _ _).trans h)
      · exact L.isProperLinkFamily.circle_velocity p _ ((curveVelocity_eq_deriv _ _).trans h))
    fun p q s t h => by
      obtain ⟨rfl, k, hk⟩ := L.isProperLinkFamily.circle_injective p q _ _ h
      refine ⟨rfl, ?_⟩
      split_ifs at hk
      · exact ⟨-k, by push_cast; linarith⟩
      · exact ⟨k, hk⟩

lemma linking_reversed (L : ProperLink (𝓡 3) Space 2 0) : linking (reversed L) = -linking L :=
  gaussLinkingIntegral_comp_neg_right (areDisjointLoops_circle L)

/-- The closure of a clasp. -/
def claspLink : ProperLink (𝓡 3) Space 2 0 :=
  closureLink BraidWord.PureLoop.clasp BraidWord.PureLoop.toPerm_clasp

lemma linking_trivialLink : linking (trivialLink 2) = 0 :=
  BraidWord.PureLoop.gaussLinkingIntegral_nil

lemma linking_claspLink : linking claspLink ≠ 0 :=
  BraidWord.PureLoop.gaussLinkingIntegral_clasp_ne_zero

end Canon.PureBraidClosure
