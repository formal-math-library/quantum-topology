/-
The contact class of an open book from that of the book with one more twist.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.BindingSquare
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.InfiniteCores
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ThinSurgery
import Canon.Lemmas.RefinedNotions.ClosedTwist.TwistCore
import Canon.Lemmas.RefinedNotions.OpenBookClass.BasepointPage
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LeastClass
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.TwistRecord
import Canon.Lemmas.RefinedNotions.OpenBookClass.Retwist

/-!
# Taking a twist away from an open book

Surgery along a curve of a page takes a twist of the monodromy away.  It commutes with the surgery
on the binding.  It carries contact classes to each other, and fundamental classes of the manifolds
fibred by the capped pages, too.  So if surgery on the binding carries the fundamental class to the
contact class for the open book with the twist, it does so for the one without.

## Main result

* `RefinedNotions.ClosedTwist.hasValue_of_isUntwisted`: the open book without the twist.
-/

noncomputable section

open Set Function FloerAnalysis HeegaardFloer Manifold3 Knot FurtherProofs.ContactClass
open FurtherTheory.FloerNaturality GaugeAnalysis.KnotExterior RefinedNotions.OpenBookClass
open FloerTheory.NegativeDefinite SingularHomology
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open scoped Manifold ContDiff Real Topology

namespace RefinedNotions.ClosedTwist

variable {X X' : BasedThreeManifold} {K : Link (𝓡 3) X.carrier 1} {T : Tube K}
  {ρ : X.carrier → ℂ} {H : ℝ → X.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X.carrier}
  {K' : Link (𝓡 3) X'.carrier 1} {T' : Tube K'} {ρ' : X'.carrier → ℂ}
  {H' : ℝ → X'.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ X'.carrier} {A : ℂ → X.carrier} {ι : X.carrier → X'.carrier}
  {c : C(Circle, X'.carrier)} {g : ℕ} {C : ContactClasses}

/-- **Taking a twist away** along a curve of infinite order in the first homology: surgery on the
binding of the open book without the twist carries the fundamental class to the contact class, if it
does so for all contact forms and surgeries of the book with the twist. -/
theorem hasValue_of_isUntwisted (hC : C.IsCompatible) (h : IsTurnedBook X.orientation T ρ H)
    (hA : IsTwistAnnulus X.orientation K ρ A) (h' : IsTurnedBook X'.orientation T' ρ' H')
    (hR : IsUntwisted X.orientation T ρ H X'.orientation T' ρ' H' A ι)
    (hι : ι X.basepoint = X'.basepoint)
    (hw : ∀ t, |t| ≤ 2 * π → ∀ z ∈ ring, H' t (ι (A z)) ≠ X'.basepoint)
    (hc : ∀ u : Circle, c u = ι (A (3 / 2 * u)))
    (hcf : ¬IsOfFinAddOrder (integralH1.map c windingOne)) (hg : 3 ≤ g)
    (hρ : Surface.IsOfType ↥({q | ρ q = 1} \ K.carrier) g 0 1)
    (hP : ∀ α, IsSupportingOpenBook X.orientation α K ρ →
      ∀ S : BindingSurgery X K ρ, C.HasValue S α)
    {α' : (x : X'.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hα' : IsSupportingOpenBook X'.orientation α' K' ρ') (S' : BindingSurgery X' K' ρ') :
    C.HasValue S' α' := by
  have hoff : ∀ {Y : BasedThreeManifold} {L : Link (𝓡 3) Y.carrier 1} {θ : Y.carrier → ℂ},
      BindingSurgery Y L θ → Y.basepoint ∉ L.carrier := fun {Y L θ} S hx =>
    S.isTwoHandle.2.1 (DualTube.range_subset_closedTube _ (iUnion_range_knot L ▸ hx))
  have hwK : X.basepoint ∉ K.carrier := fun hx => by
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hx
    refine hoff S' (mem_iUnion.2 ⟨i, t, ?_⟩)
    rw [← hι, ← ht, ← T'.core, ← T.core, hR.tube_apply]
  -- the books are turned until the basepoint lies in the page of the annulus
  obtain ⟨a, T₁, T₁', hT₁, hT₁', h₁, hA₁, h₁', hR₁, hwρ, hwι, hwA⟩ :=
    exists_isUntwisted_page h hA h' hR hwK (hι ▸ hw)
  set u : Circle := Circle.exp (-a)
  have hB := h.isOpenBook
  obtain ⟨α, hα, hαρ⟩ := exists_isSupportingOpenBook hB
  have hα₁ := isSupportingOpenBook_rotate hαρ u
  have hα₁' := isSupportingOpenBook_rotate hα' u
  obtain ⟨C₀, P, E₂, V, hV, hEV, hEι, -, hcore, hPρ, hrec⟩ := exists_twistRecord h₁ hA₁ h₁' hR₁
    hα₁ hα₁' (hwι.trans hι) hwK hwρ fun z h1 h2 => hwA z ⟨by linarith, by linarith⟩
  have hcon : CarriesContactClass E₂ α α' := hrec
  have hwS : X.basepoint ∉ sweep H (H a ∘ A) '' (Ioo (-π) 0 ×ˢ ring) := by
    rintro ⟨⟨t, z⟩, ⟨ht, hz⟩, he⟩
    have h1 := hA₁.angle_sweep h₁.isPageTurn (p := (t, z)) hz
    rw [he, hwρ, neg_inj, Circle.coe_exp] at h1
    have h2 := congrArg Complex.re h1
    rw [Complex.exp_ofReal_mul_I_re, Complex.one_re, eq_comm, Real.cos_eq_one_iff_of_lt_of_lt
      (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])] at h2
    exact ht.2.ne h2
  obtain ⟨hwP, U', hU', hsq⟩ := exists_bindingSquare h₁ hA₁ h₁' hR₁ hwS E₂ hV hEV hEι hcore hPρ
    (U := univ) Filter.univ_mem
  -- the types of the pages and of the fibres
  have hB₁ := h₁.isOpenBook
  have hB' := h'.isOpenBook
  have hB₁' := h₁'.isOpenBook
  have hK : K.carrier = range (K 0) := iUnion_range_knot K
  have hK' : K'.carrier = range (K' 0) := iUnion_range_knot K'
  have hρ₁ := isOfType_turnedPage hB hρ u
  have hρ' := isOfType_retwistedPage hR h hA hρ
  have hρ₁' := isOfType_turnedPage hB' hρ' u
  rw [hK] at hρ hρ₁
  rw [hK'] at hρ' hρ₁' hU'
  have hS' := isOfType_fibration hB' hρ' S'
  -- the tube of the surgery is thinned
  obtain ⟨S₁, hS₁U, hS₁v⟩ := exists_thinSurgery S' (by omega) hS' (c := u) (fun _ => rfl) hB₁' hρ₁'
    (hasCyclicPlusGroup hB' S' ⟨g, by omega, hS'⟩) (fun S₁ => hasCyclicPlusGroup hB₁' S₁
      ⟨g, by omega, isOfType_fibration hB₁' hρ₁' S₁⟩) isOpen_interior
    (subset_interior_iff_mem_nhdsSet.2 hU')
  refine hS₁v fun E₁ hE₁ k hk s b c' hb hc' W' hW' => ?_
  subst hk
  obtain ⟨S, E₄, C₁, P₁, E₃, -, hdis, Q, hE₄, hP₁, hwP₁, hP₁ρ, hconn, v, hv, hSv⟩ :=
    hsq S₁ E₁ (hS₁U.trans interior_subset) hE₁
  have hS := isOfType_fibration hB₁ hρ₁ S
  have hS₁ := isOfType_fibration hB₁' hρ₁' S₁
  have hwT := S₁.isTwoHandle.2.1
  have hC₀ : HasInfiniteCore C₀ := hasInfiniteCore_of_turn h' hcf (t₀ := -(π / 2) + a) fun t => by
    rw [hcore, hc, h'.map_add, comp_apply, comp_apply, comp_apply, ← h.map_add, neg_add_cancel,
      h.turn_zero]
  have hC₁ : HasInfiniteCore C₁ := hC₀.of_bindingSurgery S₁ E₁ hE₁
    (fun t => by rw [← P₁.core, hP₁, P.core]) fun t ht => disjoint_left.1 hdis
      (DualTube.range_subset_closedTube _ ht) (closedTube_backTurn P ▸
        DualTube.range_subset_closedTube P (mem_range_self t))
  -- the surgery on the book with the twist
  obtain ⟨S₀, -, hS₀v⟩ := exists_thinSurgery S (by omega) hS (c := u⁻¹)
    (fun x => by rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]) hB hρ
    (hasCyclicPlusGroup hB₁ S ⟨g, by omega, hS⟩) (fun S₀ => hasCyclicPlusGroup hB S₀
      ⟨g, by omega, isOfType_fibration hB hρ S₀⟩) isOpen_univ (subset_univ _)
  obtain ⟨a₀, ha₀⟩ := hC.exists_isFundamental hB₁ S ⟨g, by omega, hS⟩
  obtain ⟨t, c₀, hc₀⟩ := hC.exists_isContact hα
  -- a side below both tubes
  have hedge : ∀ {L : Link (𝓡 3) X'.carrier 1} {R : Tube L} {f q : X'.carrier → ℝ},
      (∀ x, levelFn R x = 0 → q =ᶠ[𝓝 x] fun y => levelFn R y - 1) →
      (∀ x ∈ R.closedTube, f =ᶠ[𝓝 x] fun y => -q y) →
      ∀ x, levelFn R x = 0 → f =ᶠ[𝓝 x] fun y => 1 - levelFn R y := fun hq hf x hx =>
    (hf x ((mem_closedTube_iff_levelFn x).2 hx.le)).trans
      ((hq x hx).mono fun y hy => (congrArg (-·) hy).trans (neg_sub _ _))
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction S₁.tube.1
  obtain ⟨r, hr, hr0, hrP⟩ := exists_tubeFunction (backTurn P)
  obtain ⟨D, f, hD, hfT, hfP⟩ := exists_linkSide hdis hwT hwP hq hq0 hqT hr hr0 hrP
  replace hfT := hedge hq0 hfT
  replace hfP := hedge hr0 hfP
  obtain ⟨hDT, hDP⟩ : IsTubeSide S₁.tube.1 D.side ∧ IsTubeSide (backTurn P) D.side := by
    obtain ⟨l, hl, hlf, hls, hln⟩ := hD
    exact ⟨⟨f, hfT, l, hl, fun x hx => hlf x (Or.inl hx), hls, fun x hx => hln x (Or.inl hx)⟩,
      f, hfP, l, hl, fun x hx => hlf x (Or.inr hx), hls, fun x hx => hln x (Or.inr hx)⟩
  obtain ⟨W₁, hW₁, hW₁P⟩ : ∃ W₁ : BasedSide S₁.result,
      W₁.carrier = E₁.toBase ⁻¹' D.side.carrier ∧ IsTubeSide (backTurn P₁) W₁ := by
    obtain ⟨W, hW, -⟩ := DualTube.exists_side_isBelow E₁ hfT hwT hdis hD
    obtain ⟨h1, -, h2⟩ := isBelow_of_toBase E₁ Q.toBase_second hdis hfT hfP hwT hwP hD hW
    exact ⟨W, hW, _, h1, h2⟩
  obtain ⟨W₂, hW₂, hW₂P⟩ : ∃ W₂ : BasedSide X,
      W₂.carrier = E₂.toBase ⁻¹' D.side.carrier ∧ IsTubeSide S.tube.1 W₂ := by
    have hD' := union_comm S₁.tube.1.closedTube _ ▸ hD
    obtain ⟨W, hW, -⟩ := DualTube.exists_side_isBelow E₂ hfP hwP hdis.symm hD'
    obtain ⟨h1, -, h2⟩ := isBelow_of_toBase E₂ Q.toBase_first hdis.symm hfP hfT hwP hwT hD' hW
    exact ⟨W, hW, _, h1, h2⟩
  have hCr := hC₀.reverse
  obtain ⟨W, hW, hcc⟩ := hC.goesTo_contact hcon hCr hwP hc₀ hc'
  exact hC.goesTo_binding hB₁' S₁ E₁ hE₁ hDT hW' (Q.goesTo D hD hfT hfP hwT hwP hW₁ hW₂
    (hC.hasTotals Q hB₁' S₁.tube.2 hB₁ S.tube.2 hCr D hD hfT hfP hwT hwP)
    (hC.goesTo_fibred hB₁ hB₁' S S₁ E₃ hP₁ρ hconn hC₁ hwP₁ hv hSv hg hS hS₁ ha₀ hb hW₁P)
    (hS₀v (hP α hαρ S₀) E₄ hE₄ rfl ha₀ hc₀ W₂ hW₂P) (hC.goesTo_core E₂ hCr hwP hW hDP hcc))

end RefinedNotions.ClosedTwist

end
