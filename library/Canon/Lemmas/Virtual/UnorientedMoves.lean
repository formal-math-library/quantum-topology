/-
The moves of links as subsets of thickened surfaces, through the moves of oriented links.
-/
import Canon.Lemmas.Knot.CompactCarrier
import Canon.Lemmas.Knot.SphereCarrier
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Canon.Lemmas.Virtual.CollarRigidity
import Canon.Lemmas.Virtual.SmoothIsotopyExtension
import Canon.Lemmas.Virtual.ThickenedBoundary

/-!
# The moves of unoriented links in thickened surfaces

The moves of oriented links in thickened surfaces are moves of links as subsets.  Conversely, a
destabilisation along an annulus isotopic to a vertical one is, up to reversals of components, an
isotopy followed by a vertical destabilisation, and an isomorphism of pairs is a diffeomorphism of
product form followed by an isotopy.

## Main results

* `Virtual.SurfaceLink.OrientedStablyEquivalent.stablyEquivalent`.
* `Virtual.SurfaceLink.IsIsotopic.isDestabilisation`: destabilisations pass back along isotopies.
* `Virtual.SurfaceLink.exists_isIsotopic_mapDiffeo`: the link moved back along an isotopy.
* `Virtual.SurfaceLink.IsDestabilisation.exists_isVerticalDestabilisation_reorient`.
* `Virtual.SurfaceLink.StablyEquivalent.exists_orientedStablyEquivalent`: stably equivalent links
  become stably equivalent as oriented links after reversing some components of the first.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Virtual.SurfaceLink

variable {P Q R : SurfaceLink}

/-! ### Meeting every component -/

/-- A link isotopic to one which meets every component of the ambient space meets every one. -/
theorem exists_mem_connectedComponent_of_isotopicB {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {n : ℕ} {L L' : Knot.Link I M n} (h : L.IsotopicB L')
    (hL : ∀ x, ∃ i t, L i t ∈ connectedComponent x) (x : M) :
    ∃ i t, L' i t ∈ connectedComponent x := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  obtain ⟨i, t, hit⟩ := hL x
  refine ⟨i, t, connectedComponent_eq hit ▸ ?_⟩
  exact (isPreconnected_range
    ((hF i).continuous.comp (continuous_id.prodMk continuous_const))).subset_connectedComponent
    (Set.mem_range_self (0 : ℝ)) (Set.mem_range_self (1 : ℝ))

/-! ### Moves of oriented links as moves of subsets -/

/-- Equivalent links in the interior of a thickened surface are carried one onto the other by a
smooth ambient isotopy which starts at the identity. -/
theorem exists_ambientIsotopy_carrier (P : SurfaceLink) {m : ℕ}
    {L L' : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) m}
    (hL : ∀ i t, ((L i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1) (hL' : ∀ i t, ((L' i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (h : L.Equivalent L') :
    ∃ ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
        (P.S × unitInterval),
      ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
          (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2) ∧
        ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞ ∧
        ψ 1 '' L.carrier = L'.carrier := by
  obtain ⟨σ, h⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, -⟩ :=
    Knot.Link.exists_ambient_isotopy_of_isotopicB (fun i t => hL (σ i) t) hL' h
  refine ⟨ψ, hψ, hψ0, ?_⟩
  rw [← Knot.Link.carrier_reindex L σ]
  simp only [Knot.Link.carrier, Set.image_iUnion, ← Set.range_comp]
  exact Set.iUnion_congr fun i => congrArg Set.range (funext (hψ1 i))

/-- Isotopic links in a thickened surface are isomorphic pairs. -/
theorem IsIsotopic.isIsomorphic (h : P.IsIsotopic Q) : IsIsomorphic P Q := by
  obtain ⟨L, h₁, h₂, h, rfl⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := exists_ambientIsotopy_carrier P P.mem_interior h₁ h
  exact ⟨ψ 1, preserves_of_isotopy P ψ hψ hψ0 1, lower_of_isotopy P ψ hψ.continuous hψ0 1, hψ1⟩

/-- The links of two pairs related componentwise by a map have their images related by it. -/
theorem image_carrier_of_forall (hn : P.n = Q.n) {u : P.S × unitInterval → Q.S × unitInterval}
    (h : ∀ i t, Q.link (Fin.cast hn i) t = u (P.link i t)) :
    u '' P.link.carrier = Q.link.carrier := by
  simp only [Knot.Link.carrier, Set.image_iUnion, ← Set.range_comp]
  exact ((finCongr hn).surjective.iUnion_comp fun j => Set.range (Q.link j)).symm.trans
    (Set.iUnion_congr fun i => congrArg Set.range (funext (h i))) |>.symm

/-- A diffeomorphism of product form is an isomorphism. -/
theorem IsProductIsomorphic.isIsomorphic (h : IsProductIsomorphic P Q) : IsIsomorphic P Q := by
  obtain ⟨f, hn, hf, hlink⟩ := h
  exact ⟨f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞),
    hf.prodMap (Manifold.Orientation.preserves_diffeomorph_refl _) (f.mdifferentiable (by simp))
      mdifferentiable_id, fun _ => Iff.rfl, image_carrier_of_forall hn hlink⟩

/-- A vertical destabilisation is a destabilisation. -/
theorem IsVerticalDestabilisation.isDestabilisation (h : IsVerticalDestabilisation P Q) :
    IsDestabilisation P Q := by
  obtain ⟨c, g, hn, hcut, hmiss, hlink⟩ := h
  refine ⟨c, fun _ => Diffeomorph.refl _ _ _, g, contMDiff_snd, rfl, ?_, hcut, ?_⟩
  · rw [Diffeomorph.coe_refl, Set.image_id, Set.disjoint_right]
    intro _ hp hc
    obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hp
    exact hmiss i t hc.1
  · rw [Diffeomorph.symm_refl, Diffeomorph.coe_refl, Set.image_id]
    exact image_carrier_of_forall hn hlink

/-- Stably equivalent oriented links are stably equivalent as subsets. -/
theorem OrientedStablyEquivalent.stablyEquivalent (h : OrientedStablyEquivalent P Q) :
    StablyEquivalent P Q := by
  induction h with
  | rel P Q h =>
    rcases h with h | h | h
    · exact .rel _ _ (.inl h.isIsomorphic)
    · exact .rel _ _ (.inl h.isIsomorphic)
    · exact .rel _ _ (.inr h.isDestabilisation)
  | refl P => exact .refl P
  | symm P Q _ ih => exact .symm _ _ ih
  | trans P Q R _ _ ih ih' => exact .trans _ _ _ ih ih'

/-- Isomorphisms of pairs compose. -/
theorem IsIsomorphic.comp (h' : IsIsomorphic Q R) (h : IsIsomorphic P Q) : IsIsomorphic P R := by
  obtain ⟨Φ, hΦ, hbot, hlink⟩ := h
  obtain ⟨Φ', hΦ', hbot', hlink'⟩ := h'
  refine ⟨Φ.trans Φ', hΦ.diffeomorph_trans hΦ', fun p => (hbot' (Φ p)).trans (hbot p), ?_⟩
  rw [Diffeomorph.coe_trans, Set.image_comp, hlink, hlink']

/-- A destabilisation of an isotopic link is one of the link. -/
theorem IsIsotopic.isDestabilisation (h : P.IsIsotopic Q) (hd : IsDestabilisation Q R) :
    IsDestabilisation P R := by
  obtain ⟨L, h₁, h₂, he, rfl⟩ := h
  obtain ⟨c, ψ, g, hψ, hψ0, hdisj, hcut, hlink⟩ := hd
  obtain ⟨φ, hφ, hφ0, hφ1⟩ := exists_ambientIsotopy_carrier P h₁ P.mem_interior he.symm
  refine ⟨c, fun u => (ψ u).trans (φ u), g, hφ.comp (contMDiff_fst.prodMk hψ),
    Diffeomorph.ext fun x => (congrArg (fun e => e (ψ 0 x)) hφ0).trans
      (congrArg (fun e => e x) hψ0), ?_, hcut, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨y, hy, rfl⟩ hp
    obtain ⟨z, hz, hzy⟩ := hφ1.ge hp
    exact Set.disjoint_left.1 hdisj ⟨y, hy, rfl⟩ ((φ 1).injective hzy ▸ hz)
  · refine Eq.trans (congrArg _ ?_) hlink
    show (fun x => (ψ 1).symm ((φ 1).symm x)) '' P.link.carrier = (ψ 1).symm '' L.carrier
    rw [← hφ1, Set.image_image]
    exact Set.image_congr fun x _ => congrArg _ ((φ 1).symm_apply_apply x)

/-! ### Reversing components -/

/-- The pair with some of the components of the link reversed. -/
def reorient (P : SurfaceLink) (ε : Fin P.n → Bool) : SurfaceLink :=
  P.withLink (P.link.reorient ε) (fun i _ => P.mem_interior i _) fun x =>
    let ⟨i, t, h⟩ := P.meets x
    ⟨i, Knot.Link.flip (ε i) t, by rwa [Knot.Link.reorient_apply, Knot.Link.flip_flip]⟩

/-- Two pairs in one thickened surface with the same link are equal. -/
theorem withLink_congr {L L' : Knot.Link (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) P.n}
    (h : L = L') {h₁ h₁'} {h₂ h₂'} : P.withLink L h₁ h₂ = P.withLink L' h₁' h₂' := by
  subst h
  rfl

/-- Reversing twice reverses the components on which the choices differ. -/
theorem reorient_reorient (P : SurfaceLink) (ε ε' : Fin P.n → Bool) :
    (P.reorient ε).reorient ε' = P.reorient fun i => xor (ε i) (ε' i) :=
  withLink_congr (Knot.Link.reorient_reorient P.link ε ε')

/-- Reversing twice the same components gives the pair back. -/
theorem reorient_reorient_self (P : SurfaceLink) (ε : Fin P.n → Bool) :
    (P.reorient ε).reorient ε = P :=
  (withLink_congr (Knot.Link.reorient_reorient_self P.link ε) (h₁' := P.mem_interior)
    (h₂' := P.meets)).trans rfl

/-- A reversal can be carried along an isotopy. -/
theorem IsIsotopic.exists_reorient (h : P.IsIsotopic Q) :
    ∃ τ : Fin Q.n ≃ Fin P.n, ∀ ε : Fin P.n → Bool,
      (P.reorient ε).IsIsotopic (Q.reorient (ε ∘ τ)) := by
  obtain ⟨L, h₁, h₂, ⟨σ, hiso⟩, rfl⟩ := h
  refine ⟨σ, fun ε => ⟨L.reorient (ε ∘ σ), _, _, ⟨σ, ?_⟩, rfl⟩⟩
  have h := hiso.reorient (ε ∘ σ)
  rw [Knot.Link.reindex_reorient] at h
  have key : ((P.link.reorient ε).reindex σ).IsotopicB (L.reorient (ε ∘ σ)) := by
    simpa [Function.comp_def] using h
  exact key

/-- A reversal can be carried along a diffeomorphism of product form. -/
theorem IsProductIsomorphic.reorient (h : IsProductIsomorphic P Q) (hn : P.n = Q.n)
    (ε : Fin P.n → Bool) :
    IsProductIsomorphic (P.reorient ε) (Q.reorient (ε ∘ Fin.cast hn.symm)) := by
  obtain ⟨f, hn', hf, hlink⟩ := h
  refine ⟨f, hn', hf, fun i t => ?_⟩
  exact hlink i (Knot.Link.flip (ε i) t)

/-- A reversal can be carried along a vertical destabilisation. -/
theorem IsVerticalDestabilisation.reorient (h : IsVerticalDestabilisation P Q) (hn : P.n = Q.n)
    (ε : Fin P.n → Bool) :
    IsVerticalDestabilisation (P.reorient ε) (Q.reorient (ε ∘ Fin.cast hn.symm)) := by
  obtain ⟨c, g, hn', hcut, hmiss, hlink⟩ := h
  refine ⟨c, g, hn', hcut, fun i t => hmiss i _, fun i t => ?_⟩
  exact hlink i (Knot.Link.flip (ε i) t)

/-- Reversals can be carried along a stable equivalence of oriented links, in both directions. -/
theorem OrientedStablyEquivalent.exists_reorient (h : OrientedStablyEquivalent P Q) :
    (∀ ε, ∃ ε', OrientedStablyEquivalent (P.reorient ε) (Q.reorient ε')) ∧
      ∀ ε', ∃ ε, OrientedStablyEquivalent (P.reorient ε) (Q.reorient ε') := by
  induction h with
  | rel P Q h =>
    obtain ⟨τ, hτ⟩ : ∃ τ : Fin Q.n ≃ Fin P.n, ∀ ε : Fin P.n → Bool,
        OrientedStablyEquivalent (P.reorient ε) (Q.reorient (ε ∘ τ)) := by
      rcases h with h | h | h
      · obtain ⟨τ, hτ⟩ := h.exists_reorient
        exact ⟨τ, fun ε => .rel _ _ (.inl (hτ ε))⟩
      · obtain ⟨-, hn, -⟩ := id h
        exact ⟨finCongr hn.symm, fun ε => .rel _ _ (.inr (.inl (h.reorient hn ε)))⟩
      · obtain ⟨-, -, hn, -⟩ := id h
        exact ⟨finCongr hn.symm, fun ε => .rel _ _ (.inr (.inr (h.reorient hn ε)))⟩
    refine ⟨fun ε => ⟨_, hτ ε⟩, fun ε' => ⟨ε' ∘ τ.symm, ?_⟩⟩
    simpa [Function.comp_def] using hτ (ε' ∘ τ.symm)
  | refl P => exact ⟨fun ε => ⟨ε, .refl _⟩, fun ε => ⟨ε, .refl _⟩⟩
  | symm P Q _ ih =>
    refine ⟨fun ε => ?_, fun ε' => ?_⟩
    · obtain ⟨ε', h⟩ := ih.2 ε
      exact ⟨ε', .symm _ _ h⟩
    · obtain ⟨ε, h⟩ := ih.1 ε'
      exact ⟨ε, .symm _ _ h⟩
  | trans P Q R _ _ ih ih' =>
    refine ⟨fun ε => ?_, fun ε' => ?_⟩
    · obtain ⟨δ, h⟩ := ih.1 ε
      obtain ⟨ε', h'⟩ := ih'.1 δ
      exact ⟨ε', .trans _ _ _ h h'⟩
    · obtain ⟨δ, h'⟩ := ih'.2 ε'
      obtain ⟨ε, h⟩ := ih.2 δ
      exact ⟨ε, .trans _ _ _ h h'⟩

/-- Stable equivalence after a reversal is symmetric. -/
theorem exists_orientedStablyEquivalent_symm
    (h : ∃ ε, OrientedStablyEquivalent (P.reorient ε) Q) :
    ∃ ε, OrientedStablyEquivalent (Q.reorient ε) P := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨ε', h'⟩ := h.exists_reorient.1 ε
  rw [reorient_reorient_self] at h'
  exact ⟨ε', .symm _ _ h'⟩

/-- Stable equivalence after a reversal is transitive. -/
theorem exists_orientedStablyEquivalent_trans
    (h : ∃ ε, OrientedStablyEquivalent (P.reorient ε) Q)
    (h' : ∃ ε, OrientedStablyEquivalent (Q.reorient ε) R) :
    ∃ ε, OrientedStablyEquivalent (P.reorient ε) R := by
  obtain ⟨ε, h⟩ := h
  obtain ⟨δ, h'⟩ := h'
  obtain ⟨δ', h''⟩ := h.exists_reorient.2 δ
  exact ⟨fun i => xor (ε i) (δ' i), .trans _ _ _ (reorient_reorient P ε δ' ▸ h'') h'⟩

/-- Irreducibility depends only on the image of the link. -/
theorem IsIrreducible.reorient (h : IsIrreducible P) (ε : Fin P.n → Bool) :
    IsIrreducible (P.reorient ε) := fun ⟨R, c, ψ, g, hψ, hψ0, hdisj, hcut, hlink⟩ =>
  h ⟨R, c, ψ, g, hψ, hψ0, (Knot.Link.carrier_reorient P.link ε) ▸ hdisj, hcut,
    (Knot.Link.carrier_reorient P.link ε) ▸ hlink⟩

/-- Reversing components does not change the pair up to isomorphism. -/
theorem isIsomorphic_reorient (P : SurfaceLink) (ε : Fin P.n → Bool) :
    IsIsomorphic P (P.reorient ε) :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, fun _ => Iff.rfl,
    (Set.image_id _).trans (Knot.Link.carrier_reorient P.link ε).symm⟩

/-! ### Moves of subsets as moves of oriented links -/

/-- A link with the same image as the link of a pair lies in the interior. -/
theorem mem_interior_of_carrier_eq (Q : SurfaceLink) {m : ℕ}
    {K : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) m} (h : K.carrier = Q.link.carrier)
    (i : Fin m) (t : ℝ) : ((K i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨j, s, hjs⟩ := Knot.Link.mem_carrier.1 (h ▸ K.apply_mem_carrier i t)
  exact hjs ▸ Q.mem_interior j s

/-- A link with the same image as the link of a pair meets every component. -/
theorem meets_of_carrier_eq (Q : SurfaceLink) {m : ℕ}
    {K : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) m} (h : K.carrier = Q.link.carrier)
    (x : Q.S × unitInterval) : ∃ i t, K i t ∈ connectedComponent x := by
  obtain ⟨j, s, hjs⟩ := Q.meets x
  obtain ⟨i, t, hit⟩ := Knot.Link.mem_carrier.1 (h.symm ▸ Q.link.apply_mem_carrier j s)
  exact ⟨i, t, hit ▸ hjs⟩

/-- Two links with one image in a thickened surface are isotopic after reversals. -/
theorem exists_reorient_of_carrier_eq (Q : SurfaceLink) {m : ℕ}
    (K : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) m)
    (h : K.carrier = Q.link.carrier) :
    ∃ ε, OrientedStablyEquivalent (SurfaceLink.reorient
      { Q with n := m, link := K, mem_interior := mem_interior_of_carrier_eq Q h,
               meets := meets_of_carrier_eq Q h } ε) Q := by
  obtain rfl := Knot.Link.eq_of_carrier_eq K Q.link h
  obtain ⟨σ, ε, hiso⟩ := Knot.Link.unorientedEquivalent_of_carrier_eq_of_compactSpace K Q.link h
  refine ⟨fun i => ε (σ.symm i), .rel _ _ (.inl ⟨Q.link, Q.mem_interior, Q.meets, ⟨σ, ?_⟩, rfl⟩)⟩
  rw [Knot.Link.reindex_reorient] at hiso
  exact hiso

/-- Moving the link back along a smooth ambient isotopy which starts at the identity gives an
isotopic pair. -/
theorem exists_isIsotopic_mapDiffeo (P : SurfaceLink)
    {ψ : ℝ → (P.S × unitInterval) ≃ₘ⟮P.model.prod (𝓡∂ 1), P.model.prod (𝓡∂ 1)⟯
      (P.S × unitInterval)}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (P.model.prod (𝓡∂ 1))) (P.model.prod (𝓡∂ 1)) ∞
      (fun p : ℝ × (P.S × unitInterval) => ψ p.1 p.2))
    (hψ0 : ψ 0 = Diffeomorph.refl (P.model.prod (𝓡∂ 1)) (P.S × unitInterval) ∞) :
    ∃ h₁ h₂, P.IsIsotopic (P.withLink (P.link.mapDiffeo (ψ 1).symm) h₁ h₂) := by
  -- the link moved back is reached through the family `(ψ 1)⁻¹ ∘ ψ u`
  have hiso : P.link.IsotopicB (P.link.mapDiffeo (ψ 1).symm) := by
    refine (Knot.Link.IsotopicB.symm
      ⟨fun u => P.link.mapDiffeo ((ψ u).trans (ψ 1).symm), fun i => ?_, ?_, ?_⟩ :)
    · exact (ψ 1).symm.contMDiff.comp
        (hψ.comp (contMDiff_fst.prodMk ((P.link.contMDiff i).comp contMDiff_snd)))
    · exact Knot.Link.ext fun i t => by simp [hψ0]
    · exact Knot.Link.ext fun i t => by simp
  refine ⟨fun i t => ?_, exists_mem_connectedComponent_of_isotopicB hiso P.meets, _, _, _,
    hiso.equivalent, rfl⟩
  have hn : ¬ ((ψ 1).symm (P.link i t)).2 = 0 ∧ ¬ ((ψ 1).symm (P.link i t)).2 = 1 :=
    not_or.1 fun h' => ((snd_diffeomorph_mem_iff (ψ 1).symm _).1 h').elim
      (fun h0 => (P.mem_interior i t).1.ne' (congrArg Subtype.val h0))
      (fun h1 => (P.mem_interior i t).2.ne (congrArg Subtype.val h1))
  exact ⟨lt_of_le_of_ne ((ψ 1).symm (P.link i t)).2.2.1 fun h0 => hn.1 (Subtype.ext h0.symm),
    lt_of_le_of_ne ((ψ 1).symm (P.link i t)).2.2.2 fun h0 => hn.2 (Subtype.ext h0)⟩

/-- A destabilisation is an isotopy followed by a vertical destabilisation, up to reversals. -/
theorem IsDestabilisation.exists_isVerticalDestabilisation_reorient (h : IsDestabilisation P Q) :
    ∃ P' Q', P.IsIsotopic P' ∧ IsVerticalDestabilisation P' Q' ∧
      ∃ ε, OrientedStablyEquivalent (Q'.reorient ε) Q := by
  obtain ⟨c, ψ, g, hψ, hψ0, hdisj, hcut, hlink⟩ := h
  obtain ⟨hgs, -, -⟩ := id hcut
  obtain ⟨h₁, h₂, hiso⟩ := P.exists_isIsotopic_mapDiffeo hψ hψ0
  let L := P.link.mapDiffeo (ψ 1).symm
  have hmiss : ∀ i t, (L i t).1 ∈ g.source := fun i t => by
    rw [hgs]
    intro hc
    exact Set.disjoint_left.1 hdisj ⟨L i t, ⟨hc, Set.mem_univ _⟩, (ψ 1).apply_symm_apply _⟩
      (P.link.apply_mem_carrier i t)
  -- the link carried along by the cut
  let k : Fin P.n → ℝ → Q.S × unitInterval := fun i t => (g (L i t).1, (L i t).2)
  have hk : ∀ i, ContMDiff 𝓘(ℝ) (Q.model.prod (𝓡∂ 1)) ∞ (k i) := fun i =>
    (g.contMDiffOn.comp_contMDiff (contMDiff_fst.comp (L.contMDiff i)) (hmiss i)).prodMk
      (contMDiff_snd.comp (L.contMDiff i))
  let K : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) P.n :=
    { toFun := k
      contMDiff' := hk
      periodic' := fun i t => by simp only [k, L.periodic i t]
      mfderiv_ne_zero' := fun i t h0 => L.mfderiv_ne_zero i t (by
        have hl : (fun p : Q.S × unitInterval => (g.symm p.1, p.2)) ∘ k i = L i :=
          funext fun s => Prod.ext (g.left_inv (hmiss i s)) rfl
        have hG : MDifferentiableAt (Q.model.prod (𝓡∂ 1)) (P.model.prod (𝓡∂ 1))
            (fun p : Q.S × unitInterval => (g.symm p.1, p.2)) (k i t) :=
          (((g.symm.contMDiffOn.contMDiffAt (g.open_target.mem_nhds
            (g.map_source (hmiss i t)))).mdifferentiableAt (by simp)).comp (k i t)
              mdifferentiableAt_fst).prodMk mdifferentiableAt_snd
        rw [← hl, mfderiv_comp t hG ((hk i).mdifferentiableAt (by simp)), h0]
        exact ContinuousLinearMap.comp_zero _)
      injective' := fun i j s t e => L.injective (Prod.ext
        (g.toPartialEquiv.injOn (hmiss i s) (hmiss j t) (congrArg Prod.fst e))
        (congrArg Prod.snd e :)) }
  have hK : K.carrier = Q.link.carrier := by
    rw [← hlink, ← Knot.Link.carrier_mapDiffeo]
    simp only [Knot.Link.carrier, Set.image_iUnion, ← Set.range_comp]
    rfl
  exact ⟨P.withLink L h₁ h₂, { Q with
      n := P.n, link := K, mem_interior := mem_interior_of_carrier_eq Q hK,
      meets := meets_of_carrier_eq Q hK },
    hiso, ⟨c, g, rfl, hcut, fun i t => hgs.subset (hmiss i t), fun _ _ => rfl⟩,
    exists_reorient_of_carrier_eq Q K hK⟩

/-- Isomorphic pairs are stably equivalent as oriented links after reversals. -/
theorem IsIsomorphic.exists_orientedStablyEquivalent (h : IsIsomorphic P Q) :
    ∃ ε, OrientedStablyEquivalent (P.reorient ε) Q := by
  obtain ⟨Φ, hΦ, hbot, hlink⟩ := h
  obtain ⟨f, hf, hiso⟩ :=
    Knot.Link.exists_diffeomorph_isotopicB_mapDiffeo Φ hΦ hbot P.link P.mem_interior
  let F := f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)
  have hK : (P.link.mapDiffeo Φ).carrier = Q.link.carrier :=
    (Knot.Link.carrier_mapDiffeo _ _).trans hlink
  have h₂ : ∀ x : Q.S × unitInterval, ∃ i t, P.link.mapDiffeo F i t ∈ connectedComponent x :=
    fun x => by
      obtain ⟨i, t, hit⟩ := P.meets (F.symm x)
      exact ⟨i, t, (isPreconnected_connectedComponent.image F F.continuous.continuousOn
        ).subset_connectedComponent ⟨F.symm x, mem_connectedComponent, F.apply_symm_apply x⟩
          ⟨_, hit, rfl⟩⟩
  let Q' : SurfaceLink := { Q with
    n := P.n, link := P.link.mapDiffeo F, mem_interior := fun i t => P.mem_interior i t,
    meets := h₂ }
  have h1 : OrientedStablyEquivalent P
      { Q with n := P.n, link := P.link.mapDiffeo Φ,
               mem_interior := mem_interior_of_carrier_eq Q hK,
               meets := meets_of_carrier_eq Q hK } :=
    .trans _ Q' _ (.rel _ _ (.inr (.inl ⟨f, rfl, hf, fun _ _ => rfl⟩)))
      (.rel _ _ (.inl ⟨P.link.mapDiffeo Φ, _, _, hiso.symm.equivalent, rfl⟩))
  exact exists_orientedStablyEquivalent_trans ⟨fun _ => false, h1⟩
    (exists_reorient_of_carrier_eq Q _ hK)

/-- Stably equivalent links become stably equivalent as oriented links after reversing some
components of the first. -/
theorem StablyEquivalent.exists_orientedStablyEquivalent (h : StablyEquivalent P Q) :
    ∃ ε, OrientedStablyEquivalent (P.reorient ε) Q := by
  induction h with
  | rel P Q h =>
    rcases h with h | h
    · exact h.exists_orientedStablyEquivalent
    · obtain ⟨P', Q', hP, hQ, hU⟩ := h.exists_isVerticalDestabilisation_reorient
      exact exists_orientedStablyEquivalent_trans ⟨fun _ => false,
        .trans _ _ _ (.rel _ _ (.inl hP)) (.rel _ _ (.inr (.inr hQ)))⟩ hU
  | refl P => exact ⟨fun _ => false, .refl P⟩
  | symm P Q _ ih => exact exists_orientedStablyEquivalent_symm ih
  | trans P Q R _ _ ih ih' => exact exists_orientedStablyEquivalent_trans ih ih'

end Virtual.SurfaceLink

end
