/-
Frames for winding the triple of an open book in all directions.
-/
import Canon.Lemmas.FloerTheory.TorsionNonvanishing.Proofs.VectorFrame
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.AdaptedBasis
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ChernNumbers
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.DualSlides
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SlidCores

/-!
# Winding the triple of an open book

The wound triple of an open book is wound further, in the directions of all periodic domains of the
surgered manifold.  The wound family slides off the meridian to circles for which the page and some
domains without the wound longitude are a basis.  These domains are common to the two manifolds of
the triple, and the canonical class and the class of the contact structure have the same values on
them.  So one point serves the diagrams of both manifolds (Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Section 10).

## Main result

* `RefinedNotions.OpenBookClass.exists_windFrame_of_book`: the frame and the point.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer Manifold3 FloerAnalysis FloerAnalysis.Surgery
open FloerTheory.TorsionNonvanishing FloerTheory.TwistedInfinity FurtherProofs.ContactClass
open FloerAnalysis.Surgery.WindingFrame
open FloerAnalysis.MOV (BoundsDiscIn)

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {S : BindingSurgery X K ρ} {B : BookFrame S} {F : WindingFrame B.Surface (B.number + 1)}

/-- **A frame over the wound triple of an open book** and a joined point, where the periodic domains
have the Chern numbers of the canonical class as values, up to sign.  But for the last, they have
those of the contact structure, too. -/
theorem exists_windFrame_of_book (hK : IsSupportingOpenBook X.orientation α K ρ) [NeZero B.number]
    (hF : B.IsFrame F) {N : ℕ} (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N)
    {A : C(B.Surface, Circle)} (hA : IsFrameAngle F (Fin.last B.number) A) {n : ℕ} (hn : 1 + 1 < n)
    {hw : F.bumpPoint n 1 ∉
      circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪ circleSet F.core}
    (hgen : IsGeneric (F.bumpTriple n hw) (.refl _)) (Δ : MultiAnalyticData (F.bumpTriple n hw))
    {s : X.SpinClass} (hs : IsContactSpinClass X.orientation α s)
    {v₀ v : Fin (B.number + 1) → ℤ}
    (hv₀ : IsChernVector (woundDiagram hF htip hN hA one_pos hn hgen Δ) S.canonicalClass v₀)
    (hv : IsChernVector (coreDiagram hF htip hN hA one_pos hn hgen Δ) s v) :
    ∃ (k : ℕ) (W : WindFrame B.Surface (B.number + 1) (k + 1)) (w : B.Surface),
      W.lower = F.lower ∧ W.IsJoined w ∧
      (∀ q x, (∀ i θ, W.lower i (Circle.exp θ) ∉ circleSet W.core →
        HasJump (W.periodic q) (W.lower i) θ (x i)) → W.periodic q w = -(x ⬝ᵥ v₀)) ∧
      (∀ (q : Fin k) x, (∀ i θ, W.lower i (Circle.exp θ) ∉ circleSet W.core →
        HasJump (W.periodic q.castSucc) (W.lower i) θ (x i)) → x ⬝ᵥ v₀ = x ⬝ᵥ v) ∧
      (∀ j, BoundsDiscIn B.upperBodyᶜᶜ (B.placed ∘ W.core j)) ∧
      (∀ j ≠ W.idx (Fin.last k), BoundsDiscIn ((B.dual.toBase '' B.upperBodyᶜ)ᶜ \ range (K 0))
        (B.dual.toBase ∘ B.placed ∘ W.core j)) ∧
      HasCoreDisc (B.dual.toBase '' B.upperBodyᶜ)ᶜ
        (B.dual.toBase ∘ B.placed ∘ F.core (Fin.last B.number)) (range (K 0)) ∧
      ∃ f : B.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ B.Surface, Manifold.IsSmoothlyIsotopicRefl f ∧
        f '' range (F.core (Fin.last B.number)) =
          range fun s => W.dual (Fin.last k) (s, -3 / 4) := by
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hK.2.1.1 x hx).1.contMDiffWithinAt
  obtain ⟨h₁, h₂, h₃, -, -⟩ := hF.isTurnedTriple_bump htip hN hA one_pos hn hw
  have hT : IsPointedTriple F.lower (F.wound (bumpShift n)) F.core (F.bumpPoint n 1) :=
    FurtherTheory.FloerNaturality.isPointedTriple_curve (D := F.bumpTriple n hw) (i := 0) (j := 1)
      (l := 2) rfl (0 : Fin 1) (by decide) (by decide) (by decide)
  obtain ⟨hS, ha, hb, hc, hab, -, hbc, h0⟩ := id hT
  have := hS.compactSpace
  obtain ⟨_, _, hTF⟩ := hF.exists_isTubeFrame
  have hμ : F.μ = Fin.last B.number := hTF.index_eq
  -- the page
  obtain ⟨A', _, hAρ, hA'⟩ := B.exists_angle hρ
  obtain ⟨_, hσ⟩ := hF.exists_isBandAngle hρ hAρ
  obtain ⟨_, f, hf⟩ := hσ.exists_isFibreFunction (hA' F hF).1 (isShift_bumpShift n) fun t ht =>
    bumpShift_eq_zero n ht
  obtain ⟨-, -, hjump⟩ := exists_isNullCombination_fibre (by omega) hT (hA' F hF).1 hf
  -- the slides off the meridian
  obtain ⟨U, k, e, hU, hUm, hU0, hem, H⟩ := exists_adaptedBasis hS ha hb hab
    (hf.isPeriodicDomain (hA' F hF).1 _) hjump v₀
  have hone : ∃ p, range (F.wound (bumpShift n) F.μ) ∩ range (F.core F.μ) = {p} :=
    ⟨_, (inter_comm _ _).trans (F.range_core_inter_wound_self (isShift_bumpShift n))⟩
  obtain ⟨b', hb', s', hab', hs', hd'⟩ := exists_isSlid_of_dual hS (fun i => (ha.1 i).contMDiff) hb
    (fun i => hab i _) (hc.1 F.μ) hone (hbc _ _) (fun j hj => disjoint_left.2 (by
      rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
      exact hj (wound_core_cases (isShift_bumpShift n) hv.symm).1)) hU hUm hU0
  obtain ⟨P, c', hP, hPj, hspan, hc', hcv⟩ := H b' hb'.1 s' hab' hs' hd'
  have hlast : b' F.μ = F.wound (bumpShift n) F.μ :=
    hb'.eq _ fun ⟨i, hi⟩ => Fin.succAbove_ne _ i hi
  have hoff (j) (hj : j ≠ F.μ) : Disjoint (range (b' j)) (range (F.core F.μ)) := by
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
    exact (hb'.disjoint i).mono_right subset_union_right
  -- the dual circles and the frame
  obtain ⟨ν, hν, hν₁, hν₂, hν₃, hν₄, hν₅⟩ := exists_dualCircles hS hb'.1 (hc.1 F.μ)
    (fun h => hc.2.2.2 (mem_iUnion.2 ⟨_, h⟩)) (hlast ▸ hone)
    (fun s t h => by rw [hlast] at h ⊢; exact hbc _ _ s t h) hoff
    (finite_curves_inter ha.isCurveFamily hb'.1.isCurveFamily hab'.crosses)
    (disjoint_left.2 fun x hx hxc => by
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx.2
      rcases eq_or_ne j F.μ with rfl | hjl
      · exact h0.subset ⟨⟨hx.1, mem_iUnion.2 ⟨_, hlast ▸ hj⟩⟩, mem_iUnion.2 ⟨_, hxc⟩⟩
      · exact disjoint_left.1 (hoff j hjl) hj hxc)
  have hνe : circleSet (ν ∘ e) ⊆ circleSet ν :=
    iUnion_subset fun i => subset_iUnion (fun j => range (ν j)) (e i)
  obtain ⟨W, w, hWl, hWi, hWj, hWv, hWd, f, hf, hfr⟩ := exists_windFrame_of_vector hS ha hb'.1 hab'
    e hP hPj hspan (μ := ν ∘ e) (fun i => hν₁ _) (fun i j hij => hν₂ (e.injective.ne hij))
    ⟨fun i j hij => hν₃.disjoint _ _ (e.injective.ne hij), fun i => hν₃.meet_once _,
      fun i j => hν₃.transverse _ _⟩ (fun i j hj => hν₃.disjoint _ _ fun h => hj ⟨i, h.symm⟩)
    (fun h => hν₄ (hνe h)) (hν₅.mono_right hνe) hc' hcv
  have hidx : W.idx (Fin.last k) = F.μ := by rw [hWi, hem]
  -- the discs on both sides
  have hι : Topology.IsEmbedding B.placed := h₁.placed.isEmbedding
  have hsub (x) : B.placed x ∈ B.upperBodyᶜᶜ := ((BP.isOpen_of_isSide h₂).frontier_eq.subset
    (h₁.placed.range_eq.subset (mem_range_self x))).2
  have hd₀ (j) : BoundsDiscIn B.upperBodyᶜᶜ (B.placed ∘ W.core j) :=
    hWd _ _ _ hι (range_subset_iff.2 hsub) j (exists_disc_of_systemsJoined
      (o := S.result.orientation) hι hsub hb'.joined (fun i => (h₁.placed.upper_null i).imp
        fun _ h => ⟨h.1.trans sdiff_subset, h.2⟩) j)
  have hd₁ (j) (hj : j ≠ F.μ) : BoundsDiscIn ((B.dual.toBase '' B.upperBodyᶜ)ᶜ \ range (K 0))
      ((B.dual.toBase ∘ B.placed) ∘ W.core j) := by
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (hμ ▸ hj)
    refine hWd _ _ _ h₁.placed_base.isEmbedding
      (range_subset_iff.2 fun x => toBase_mem_of_isTurnedTriple h₁ h₃ x) _
      (boundsDiscIn_of_systemsJoined hF h₁ h₃ (c := fun i => b' i.castSucc)
        (z := F.bumpPoint n 1) ?_ i)
    simpa only [comp_def, Fin.succAboveEmb_apply, hμ, Fin.succAbove_last_apply] using
      hb'.joined_comp.mono subset_union_left
  refine ⟨k, W, w, hWl, hWj, hWv, fun q x hx => ?_, hd₀, hidx ▸ hd₁,
    hasCoreDisc_core_last hF h₁.placed_base.isEmbedding, f, hf, ?_⟩
  · obtain ⟨-, y, -, -, hy, hyi⟩ := W.exists_frame_jumps
    obtain ⟨hWc, hWlc⟩ := W.isAttachingFamily_core
    have hWa := W.isAttachingFamily_lower W.z_notMem_lower
    have hP := W.isPeriodicDomain q.castSucc
    rw [hWl] at hx hWlc hWa hP
    refine dotProduct_eq_of_book hK hF htip hN hA hn hgen Δ hs hv₀ hv hWa hWc hWlc (m := F.μ)
      (fun j _ => hd₀ j) (fun j hj => (hd₁ j hj).imp fun _ h => ⟨h.1.trans sdiff_subset, h.2⟩) hP
      (fun θ hθ => ?_) hx
    have := hy q.castSucc (W.idx (Fin.last k)) θ
    rw [hyi, if_neg (Fin.castSucc_ne_last q).symm, hidx, hWl] at this
    exact this hθ
  · rw [← hfr, comp_apply, hem, hν, hμ]

end RefinedNotions.OpenBookClass

end
