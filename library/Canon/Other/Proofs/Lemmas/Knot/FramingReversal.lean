import Canon.Other.Proofs.Lemmas.Knot.FramingNumber

/-!
# Framing numbers do not depend on the direction of the components

Reversing a component reverses its shift along the framing too, so the Gauss integral of the two
is unchanged, and unoriented isotopy preserves framing numbers.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Canon

variable {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)}

lemma AreDisjointLoops.gaussLinkingIntegral_comp_neg (h : AreDisjointLoops γ δ) :
    gaussLinkingIntegral (fun t => γ (-t)) (fun t => δ (-t)) = gaussLinkingIntegral γ δ := by
  have h' := h.comp_neg_right.symm
  rw [gaussLinkingIntegral_comm h'.comp_neg_right, gaussLinkingIntegral_comp_neg_right h',
    gaussLinkingIntegral_comm h.comp_neg_right, gaussLinkingIntegral_comp_neg_right h, neg_neg]

lemma HasPushOffLinking.comp_neg {v : ℝ → EuclideanSpace ℝ (Fin 3)} {k : ℤ}
    (hd : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AreDisjointLoops γ fun t => γ t + ε • v t)
    (h : HasPushOffLinking γ v k) :
    HasPushOffLinking (fun t => γ (-t)) (fun t => v (-t)) k := by
  filter_upwards [h, hd] with ε hε hdε
  exact hdε.gaussLinkingIntegral_comp_neg.trans hε

namespace SpatialFramedLink

/-- Every framed link is isotopic to itself as an unoriented one. -/
lemma isIsotopicUnoriented_refl (L : SpatialFramedLink) : L.IsIsotopicUnoriented L :=
  ⟨fun _ => false, Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => by
    simp [AmbientIsotopy.refl, CircleReparam.id, SpatialFramedLink.reverseComponents,
      Link.reverseComponents]
    exact (L.isFraming i).homotopic_refl⟩

lemma eventually_areDisjointLoops_pushOff_framing (F : SpatialFramedLink)
    (i : Fin F.numComponents) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AreDisjointLoops (F.curve i) fun t => F.curve i t + ε • F.framing i t :=
  ((Canon.eventually_areDisjointLoops_pushOff (Γ := fun _ => F.curve i)
    (W := fun _ => F.framing i) ((F.smooth i).comp contDiff_snd)
    ((F.isFraming i).smooth.comp contDiff_snd) (fun _ => F.periodic i)
    (fun _ => (F.isFraming i).periodic) (fun _ s t e => (F.eq_imp i i s t e).2)
    (fun _ => F.deriv_ne_zero i) fun _ => (F.isFraming i).ne_smul_deriv).filter_mono
      (nhdsWithin_mono _ fun _ => ne_of_gt)).mono fun _ h => h 0 (Set.left_mem_Icc.2 zero_le_one)

/-- Reversing components keeps every framing number. -/
theorem framingNumber_reverseComponents (F : SpatialFramedLink)
    (r : Fin F.numComponents → Bool) (i : Fin F.numComponents) :
    (F.reverseComponents r).framingNumber i = F.framingNumber i := by
  refine (F.reverseComponents r).framingNumber_eq_of_hasPushOffLinking i ?_
  show HasPushOffLinking (fun t => if r i then F.curve i (-t) else F.curve i t)
    (fun t => if r i then F.framing i (-t) else F.framing i t) (F.framingNumber i)
  cases r i
  · simpa using F.hasPushOffLinking_framingNumber i
  · simpa using (F.hasPushOffLinking_framingNumber i).comp_neg
      (F.eventually_areDisjointLoops_pushOff_framing i)

/-- Reversing components multiplies the linking number of two of them by one sign for each. -/
theorem linkingNumber_reverseComponents (F : SpatialFramedLink) (r : Fin F.numComponents → Bool)
    {i k : Fin F.numComponents} (h : i ≠ k) :
    (F.reverseComponents r).toLink.linkingNumber h =
      (((if r k then -1 else 1) * (if r i then -1 else 1) : ℤˣ) : ℤ) *
        F.toLink.linkingNumber h := by
  set D := F.toLink.areDisjointLoops h
  have key : ∀ {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hd : AreDisjointLoops α β) (b : Bool)
      (hd' : AreDisjointLoops α fun t => if b then β (-t) else β t),
      linkingNumber hd' = ((if b then -1 else 1 : ℤˣ) : ℤ) * linkingNumber hd := by
    intro α β hd b hd'
    cases b
    · simp only [Bool.false_eq_true, if_false, Units.val_one, one_mul]
    · simp only [if_true, Units.val_neg, Units.val_one, neg_one_mul]
      exact linkingNumber_comp_neg_right hd
  have D₁ : AreDisjointLoops (F.curve k) fun t => if r i then F.curve i (-t) else F.curve i t := by
    cases r i
    · exact D.symm
    · exact D.symm.comp_neg_right
  have D₂ : AreDisjointLoops (fun t => if r i then F.curve i (-t) else F.curve i t)
      fun t => if r k then F.curve k (-t) else F.curve k t := by
    cases r k
    · exact D₁.symm
    · exact D₁.symm.comp_neg_right
  have e₂ := key D₁.symm (r k) D₂
  rw [linkingNumber_comm D₁, key D.symm (r i) D₁, linkingNumber_comm D] at e₂
  exact e₂.trans (by rw [Units.val_mul, mul_assoc]; rfl)

/-- Unoriented isotopy keeps the framing numbers. -/
theorem IsIsotopicUnoriented.exists_framingNumber_eq {F G : SpatialFramedLink}
    (h : F.IsIsotopicUnoriented G) : ∃ e : Fin F.numComponents ≃ Fin G.numComponents,
      ∀ i, G.framingNumber (e i) = F.framingNumber i := by
  obtain ⟨r, hr⟩ := h
  obtain ⟨e, he⟩ := hr.exists_framingNumber_eq
  exact ⟨e, fun i => (he i).trans (F.framingNumber_reverseComponents r i)⟩

end SpatialFramedLink

end Canon
