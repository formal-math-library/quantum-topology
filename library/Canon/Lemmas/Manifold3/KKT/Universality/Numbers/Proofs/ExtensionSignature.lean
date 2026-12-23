/-
The signature of two fillings joined by cobordisms without classes of degree two between the ends.
-/
import Canon.Lemmas.BordismPresentation.Signature.FourBound.ExtensionIso
import Canon.Lemmas.BordismPresentation.Signature.FourBound.InteriorSignature
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds
import Canon.Lemmas.BordismPresentation.Signature.Proofs.ThreeBound
import Canon.Lemmas.CassonGordon.StarFilling.Transfer
import Canon.Lemmas.Manifold.Pontryagin.Proofs.FramingNumberExists

/-!
# Signatures across cobordisms

Interiors of bounding manifolds joined by a cobordism, on which a rational cocycle of degree two
exact at both ends is exact, form a closed manifold whose signature is the difference of those of
the bounding manifolds: the classes supported in the two interiors contain their orthogonal. For
two such cobordisms in a row a bounding manifold of the middle manifold reduces this to the case
of one.

## Main results

* `Manifold3.KKT.signatureHom_delta_extend_eq_sub`: one cobordism.
* `Manifold3.KKT.signatureHom_delta_extend_extend_eq_sub`: two cobordisms.
* `Manifold3.KKT.disjoint_inMap_outMap_handleCobordism`: the ends of the handles.
-/

open scoped Manifold ContDiff Topology
open Set Function Module TopologicalSpace AlgebraicTopology
open BordismB (ClosedOrientedManifold Bounding)
open BordismPresentation.Signature
open BordismPresentation.SignatureLayer (signatureIn signatureIn_univ sigPos_sub_sigNeg_restrict_eq)

noncomputable section

namespace Manifold3.KKT

/-- A cochain exact on a set pulls back to one exact on every set mapped into it. -/
theorem singularCochainMap_mem_coboundariesOn {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    (f : C(Z, X)) {S : Set Z} {T : Set X} (hS : MapsTo f S T) {k : ℕ}
    {φ : singularCochain X ℚ (k + 1)} (hφ : φ ∈ coboundariesOn T (k + 1)) :
    singularCochainMap ℚ ℚ (k + 1) f φ ∈ coboundariesOn S (k + 1) := by
  obtain ⟨β, hβ⟩ := mem_coboundariesOn_succ.1 hφ
  refine mem_coboundariesOn_succ.2 ⟨singularCochainMap ℚ ℚ k f β, ?_⟩
  rw [← singularCochainMap_singularCoboundary, ← map_sub]
  exact (hβ.singularCochainMap ℚ f).mono hS

variable {Y Y' : ClosedOrientedManifold 3} [Nonempty Y.carrier] [Nonempty Y'.carrier]

/-- The two interiors and the cobordism between them: the signature of the closed manifold. -/
theorem signature_double_extend_eq_sub (H : EndCobordism Y Y')
    (hdisj : Disjoint (H.inMap '' {p | p.1 < 0}) (H.outMap '' {p | 0 < p.1}))
    (hexact : ∀ φ ∈ singularCocyclesB ℚ H.carrier ℚ 2,
      φ ∈ coboundariesOn (H.inMap '' {p | p.1 < 0}) 2 →
      φ ∈ coboundariesOn (H.outMap '' {p | 0 < p.1}) 2 → φ ∈ coboundariesOn univ 2)
    {W : Bounding (𝓡 3) Y.carrier Y.orientation} {W' : Bounding (𝓡 3) Y'.carrier Y'.orientation}
    {A : Filling Y} {B : Filling Y'} {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier}
    (hA : IsInterior W univ id A j) (hB : IsInterior W' univ id B j') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s) (hs' : Manifold.IsSignature 1 W'.orientation s') :
    signature ((A.extend H).double B) = s - s' := by
  let A' := A.extend H
  let M := A'.double B
  let D := A'.doubleGluing B
  let E := A.extendGluing H
  have hdE : ∀ a, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ E.inl a :=
    Manifold.OpenGluing.isLocalDiffeomorphAt_inl (A.isSmooth_extendGluing H)
  have hdA : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ (D.inl ∘ E.inl) := fun a =>
    IsLocalDiffeomorphAt.comp (𝓡 4) M.carrier (hdE a) (A'.isLocalDiffeomorph_inl_double B _)
  have hoA : A.orientation.Preserves M.orientation (D.inl ∘ E.inl) := fun a =>
    (A'.preserves_inl_double B _).comp (A.preserves_inl_extend H a)
      ((A'.isLocalDiffeomorph_inl_double B _).mdifferentiableAt (by simp))
      ((hdE a).mdifferentiableAt (by simp))
  set O := isOrientation_four M
  have h₁ := signature_eq_signatureIn_image finrank_euclideanSpace_fin surjective_id
    hA.isLocalDiffeomorph hA.injective hA.preserves
    (hA.range_eq.trans (compl_eq_univ_sdiff _).symm) hA.apply_endMap hdA
    (D.inl_injective.comp E.inl_injective) hoA (.inl rfl) hs
  have h₂ := signature_eq_signatureIn_image finrank_euclideanSpace_fin surjective_id
    hB.isLocalDiffeomorph hB.injective
    (Manifold.Orientation.preserves_neg_neg_iff.2 hB.preserves)
    (hB.range_eq.trans (compl_eq_univ_sdiff _).symm) hB.apply_endMap
    (A'.isLocalDiffeomorph_inr_double B) D.inr_injective (A'.preserves_inr_double B) (.inr rfl)
    hs'.neg_orientation
  let UA : Set M.carrier := (D.inl ∘ E.inl) '' (A.endMap '' {p | 0 ≤ p.1})ᶜ
  let UB : Set M.carrier := D.inr '' (B.endMap '' {p | 0 ≤ p.1})ᶜ
  have hUA : IsOpen UA := (D.isOpenEmbedding_inl.comp E.isOpenEmbedding_inl).isOpenMap _
    (A.isClosed_image_ge 0).isOpen_compl
  have hUB : IsOpen UB :=
    D.isOpenEmbedding_inr.isOpenMap _ (B.isClosed_image_ge 0).isOpen_compl
  let iH : C(H.carrier, M.carrier) :=
    ⟨D.inl ∘ E.inr, D.continuous_inl.comp E.continuous_inr⟩
  have hiH : Topology.IsOpenEmbedding iH := D.isOpenEmbedding_inl.comp E.isOpenEmbedding_inr
  have hin : ∀ p, D.inl (E.inl (A.endMap p)) = iH (H.inMap p) := fun p =>
    congrArg D.inl (A.inr_inMap H p).symm
  have hout : ∀ t y, D.inr (B.endMap (t, y)) = iH (H.outMap (-t, y)) := fun t y => by
    have h := A'.inr_endMap B (-t) y
    rwa [neg_neg] at h
  have hUd : Disjoint UA UB := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    obtain ⟨⟨⟨t, y⟩, hty⟩, hσ⟩ := D.inl_eq_inr_iff.1 hab.symm
    obtain rfl : b = B.endMap (-t, y) :=
      hσ.symm.trans ((congrArg D.σ hty.symm).trans (A'.flipMap_endMap B t y))
    obtain ⟨p, rfl, hp⟩ := (A.inl_eq_inr_extend_iff H).1 hty.symm
    have hp0 : p.1 < 0 := not_le.1 fun h => ha ⟨p, h, rfl⟩
    have ht0 : 0 < t := neg_lt_zero.1 (not_le.1 fun h => hb ⟨(-t, y), h, rfl⟩)
    exact Set.disjoint_left.1 hdisj ⟨p, hp0, rfl⟩ ⟨(t, y), ht0, hp.symm⟩
  have hcov : UA ∪ UB ∪ range iH = univ := eq_univ_of_forall fun x => by
    obtain ⟨a | b, rfl⟩ := D.surjective_proj x
    · obtain ⟨a | z, rfl⟩ := E.surjective_proj a
      · by_cases h : a ∈ range A.endMap
        · obtain ⟨p, rfl⟩ := h
          exact .inr ⟨H.inMap p, (hin p).symm⟩
        · exact .inl (.inl ⟨a, fun ⟨p, _, hp⟩ => h ⟨p, hp⟩, rfl⟩)
      · exact .inr ⟨z, rfl⟩
    · by_cases h : b ∈ range B.endMap
      · obtain ⟨⟨t, y⟩, rfl⟩ := h
        exact .inr ⟨_, (hout t y).symm⟩
      · exact .inl (.inr ⟨b, fun ⟨p, _, hp⟩ => h ⟨p, hp⟩, rfl⟩)
  have hext : ∀ b ∈ singularCocyclesB ℚ M.carrier ℚ 2,
      b ∈ coboundariesOn UA 2 → b ∈ coboundariesOn UB 2 → b ∈ coboundariesOn (range iH) 2 := by
    intro b hb hbA hbB
    have hpull := hexact (singularCochainMap ℚ ℚ 2 iH b)
      (CassonGordon.singularCochainMap_mem_cocyclesB iH (fun _ => mem_univ _)
        ((cocyclesOn_univ 2).ge hb))
      (singularCochainMap_mem_coboundariesOn iH ?_ hbA)
      (singularCochainMap_mem_coboundariesOn iH ?_ hbB)
    · rw [← image_univ]
      exact CassonGordon.mem_coboundariesOn_image_of_isEmbedding iH hiH.isEmbedding hpull
    · rintro _ ⟨p, hp, rfl⟩
      refine ⟨A.endMap p, ?_, hin p⟩
      rintro ⟨q, hq, he⟩
      rw [A.injective_endMap he] at hq
      exact absurd (show 0 ≤ p.1 from hq) (not_le.2 hp)
    · rintro _ ⟨⟨t, y⟩, ht, rfl⟩
      refine ⟨B.endMap (-t, y), ?_, (hout (-t) y).trans (by rw [neg_neg])⟩
      rintro ⟨q, hq, he⟩
      rw [B.injective_endMap he] at hq
      exact absurd (show (0 : ℝ) ≤ -t from hq) (not_le.2 (neg_lt_zero.2 ht))
  have := Oriented.finiteDimensional_middle O (by norm_num) (k := 1 + 1) rfl
  have horth := Oriented.orthogonal_classesIn_le O (by norm_num) (k := 1 + 1) rfl even_two hUA hUB
    hiH.isOpen_range hcov hUd hext
  have hsum := sigPos_sub_sigNeg_restrict_eq _ (Oriented.selfPairing_isSymm O rfl even_two)
    (Oriented.selfPairing_nondegenerate O (by norm_num) rfl even_two) _ horth
  obtain ⟨hp, hq⟩ := LinearMap.BilinForm.sigPos_restrict_sup _
    (Oriented.selfPairing_isSymm O (k := 1 + 1) rfl even_two) (classesIn UA (1 + 1))
    (classesIn UB (1 + 1))
    fun x hx y hy => Oriented.selfPairing_eq_zero_of_disjoint O rfl hUB hUd hx hy
  rw [hp, hq] at hsum
  push_cast at hsum
  unfold signatureIn at h₁ h₂
  have hM := signature_eq_sigPos_sub_sigNeg M
  simp only [fourForm] at hM
  linarith

/-- **Interiors joined by a cobordism**, on which cocycles of degree two exact at both ends are
exact, differ by a class whose signature is the difference of the signatures. -/
theorem signatureHom_delta_extend_eq_sub (H : EndCobordism Y Y')
    (hdisj : Disjoint (H.inMap '' {p | p.1 < 0}) (H.outMap '' {p | 0 < p.1}))
    (hexact : ∀ φ ∈ singularCocyclesB ℚ H.carrier ℚ 2,
      φ ∈ coboundariesOn (H.inMap '' {p | p.1 < 0}) 2 →
      φ ∈ coboundariesOn (H.outMap '' {p | 0 < p.1}) 2 → φ ∈ coboundariesOn univ 2)
    {W : Bounding (𝓡 3) Y.carrier Y.orientation} {W' : Bounding (𝓡 3) Y'.carrier Y'.orientation}
    {A : Filling Y} {B : Filling Y'} {j : A.carrier → W.carrier} {j' : B.carrier → W'.carrier}
    (hA : IsInterior W univ id A j) (hB : IsInterior W' univ id B j') {s s' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s) (hs' : Manifold.IsSignature 1 W'.orientation s') :
    signatureHom ((A.extend H).delta B) = s - s' :=
  (signatureHom_mk _).trans (signature_double_extend_eq_sub H hdisj hexact hA hB hs hs')

variable {Y'' : ClosedOrientedManifold 3} [Nonempty Y''.carrier]

/-- **Two cobordisms in a row**, each without classes of degree two between its ends: the signature
is again the difference. -/
theorem signatureHom_delta_extend_extend_eq_sub (H₁ : EndCobordism Y Y') (H₂ : EndCobordism Y' Y'')
    (hdisj₁ : Disjoint (H₁.inMap '' {p | p.1 < 0}) (H₁.outMap '' {p | 0 < p.1}))
    (hexact₁ : ∀ φ ∈ singularCocyclesB ℚ H₁.carrier ℚ 2,
      φ ∈ coboundariesOn (H₁.inMap '' {p | p.1 < 0}) 2 →
      φ ∈ coboundariesOn (H₁.outMap '' {p | 0 < p.1}) 2 → φ ∈ coboundariesOn univ 2)
    (hdisj₂ : Disjoint (H₂.inMap '' {p | p.1 < 0}) (H₂.outMap '' {p | 0 < p.1}))
    (hexact₂ : ∀ φ ∈ singularCocyclesB ℚ H₂.carrier ℚ 2,
      φ ∈ coboundariesOn (H₂.inMap '' {p | p.1 < 0}) 2 →
      φ ∈ coboundariesOn (H₂.outMap '' {p | 0 < p.1}) 2 → φ ∈ coboundariesOn univ 2)
    {W : Bounding (𝓡 3) Y.carrier Y.orientation}
    {W'' : Bounding (𝓡 3) Y''.carrier Y''.orientation}
    {A : Filling Y} {B : Filling Y''} {j : A.carrier → W.carrier} {j'' : B.carrier → W''.carrier}
    (hA : IsInterior W univ id A j) (hB : IsInterior W'' univ id B j'') {s s'' : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s)
    (hs'' : Manifold.IsSignature 1 W''.orientation s'') :
    signatureHom (((A.extend H₁).extend H₂).delta B) = s - s'' := by
  obtain ⟨W', -⟩ := Y'.exists_componentwise_bounding
  obtain ⟨s', hs'⟩ := Manifold.exists_isSignature_bounding W'
  obtain ⟨C, j', hC⟩ := exists_isInterior (Y := Y') (W := W') (U := ⊤) finrank_euclideanSpace_fin
    (Diffeomorph.refl (𝓡 3) Y'.carrier ∞).isLocalDiffeomorph injective_id
    (Manifold.Orientation.Preserves.id _) isClosed_univ
    fun x => by simp [BordismB.Bounding.boundaryPart]
  rw [← Filling.delta_add _ (C.extend H₂) B, map_add, Filling.delta_extend,
    signatureHom_delta_extend_eq_sub H₁ hdisj₁ hexact₁ hA hC hs hs',
    signatureHom_delta_extend_eq_sub H₂ hdisj₂ hexact₂ hC hB hs' hs'']
  ring

/-- The negative part of the incoming end of the handles misses the positive part of the outgoing
one. -/
theorem disjoint_inMap_outMap_handleCobordism {N N' : ClosedOrientedManifold 3}
    [Nonempty N.carrier] {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
    {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
    (g : Canon.IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ) :
    Disjoint ((handleCobordism g).inMap '' {p | p.1 < 0})
      ((handleCobordism g).outMap '' {p | 0 < p.1}) := by
  rw [Set.disjoint_left]
  rintro _ ⟨q, -, rfl⟩ ⟨q', -, h⟩
  have h := congrArg (HandleCobordism.height g) h
  have hpos := isEndProfile_endProfile.pos q'.1
  simp only [handleCobordism, HandleCobordism.outPoint, HandleCobordism.inPoint] at h
  rw [HandleCobordism.height_topPoint g hpos,
    HandleCobordism.height_level g (HandleCobordism.inPoint_mem g q)] at h
  linarith [isEndProfile_endProfile.pos (-q.1)]

end Manifold3.KKT
