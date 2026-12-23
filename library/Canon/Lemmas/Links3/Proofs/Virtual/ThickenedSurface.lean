import Canon.Bridge.Proofs.Virtual.Irreducible
import Canon.Topology.Knot.Virtual.ThickenedSurface

/-!
# Links in thickened surfaces

Some proofs use links `Canon.LinkInThickenedSurface` in `S × (0, 1)` with components of period one.
Each of them has an official form `official L`, a `Virtual.SurfaceLink`: the same link in the same
oriented surface, in `S × [0, 1]`, with components of period `2π`. Up to diffeomorphisms of the
surfaces every official link is obtained. Under this correspondence

* projections in general position are regular projections,
* irreducible links are irreducible links,
* isotopic links are isotopic links,
* isomorphic links are isomorphic links, where the official isomorphisms compare the links as
  subsets, so that components may be reversed.
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Virtual

namespace Published3.Links.ThickenedSurface

variable (L M : Canon.LinkInThickenedSurface)

/-- The components of a link in a thickened surface, read as curves of period `2π` in
`S × [0, 1]`, form an official link. -/
theorem exists_link : ∃ K : Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (L.surface.carrier × unitInterval)
    L.link.numComponents, ∀ i t, (K i t).1 = (L.link.curve i ((2 * π)⁻¹ * t)).1 ∧
      ((K i t).2 : ℝ) = (L.link.curve i ((2 * π)⁻¹ * t)).2 := by
  obtain ⟨P, e, -, hn, hl⟩ := SurfaceLink.exists_models L
  refine ⟨(P.link.sublink (finCongr hn.symm).toEmbedding).mapDiffeo
    (e.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞)), fun i t => ?_⟩
  obtain ⟨a, b⟩ := hl (Fin.cast hn.symm i) ((2 * π)⁻¹ * t)
  rw [mul_inv_cancel_left₀ (by positivity : (2 * π) ≠ 0)] at a b
  exact ⟨a.symm, b.symm⟩

/-- The official form of a link in a thickened surface: the same link in the same surface, in the
closed instead of the open thickening, with components of period `2π` instead of one. -/
def official : SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := L.surface.carrier
  orientation := Manifold.Orientation.ofOther L.surface.orientation
  n := L.link.numComponents
  link := (exists_link L).choose
  mem_interior i t := by
    rw [((exists_link L).choose_spec i t).2]
    exact (L.link.curve i _).2.2
  meets x := by
    obtain ⟨i, t, hit⟩ := L.meets_component x.1
    refine ⟨i, 2 * π * t, (isPreconnected_connectedComponent.prod
      isPreconnected_univ).subset_connectedComponent (x := x)
      ⟨mem_connectedComponent, mem_univ _⟩ ⟨?_, mem_univ _⟩⟩
    rwa [((exists_link L).choose_spec i _).1, inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)]

variable {L M}

/-- The value of the official form: the same point, at `2π` times the parameter. -/
theorem official_link_apply (i : Fin L.link.numComponents) (t : ℝ) :
    ((official L).link i (2 * π * t)).1 = (L.link.curve i t).1 ∧
      (((official L).link i (2 * π * t)).2 : ℝ) = (L.link.curve i t).2 := by
  obtain ⟨a, b⟩ := (exists_link L).choose_spec i (2 * π * t)
  rw [inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)] at a b
  exact ⟨a, b⟩

/-- The official form is the same link, read through the identity of the surface. -/
theorem official_isModelledBy (L : Canon.LinkInThickenedSurface) :
    (official L).IsModelledBy L :=
  ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, rfl, fun i t =>
    ⟨(official_link_apply i t).1.symm, (official_link_apply i t).2.symm⟩⟩

/-! ### Isotopy -/

/-- Isotopic links in one thickened surface have isotopic official forms. -/
theorem isIsotopic_official (h : L.IsIsotopic M) : (official L).IsIsotopic (official M) := by
  obtain ⟨S, ⟨n, c, hc⟩, hL⟩ := L
  obtain ⟨S', ⟨m, d, hd⟩, hM⟩ := M
  obtain ⟨hS, h⟩ := h
  obtain rfl : S = S' := hS
  obtain ⟨ε, r, Φ, hΦ, hfam, hΦ0, hΦ1⟩ :
    (⟨n, c, hc⟩ : Canon.SurfaceLink S).IsIsotopic ⟨m, d, hd⟩ := h
  obtain rfl : n = m := by simpa using Fintype.card_congr ε
  set P := official ⟨S, ⟨n, c, hc⟩, hL⟩
  set Q := official ⟨S, ⟨n, d, hd⟩, hM⟩
  have hr : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  -- the family, with the change of parameter at its end undone step by step
  let γ : Fin n → ℝ × ℝ → Canon.ThickenedSurface S := fun j z =>
    Φ (ε.symm j) (Real.smoothTransition z.1,
      (reparamSegment (r (ε.symm j)).symm _ (hr z.1)).toFun z.2)
  have hγ : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) Canon.thickenedModel ∞ (γ j) := fun j =>
    (hΦ (ε.symm j)).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk
      (((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
        contDiff_snd).add ((Real.smoothTransition.contDiff.comp contDiff_fst).mul
        ((r (ε.symm j)).symm.smooth.comp contDiff_snd)))).contMDiff
  refine ⟨Q.link, Q.mem_interior, Q.meets, ⟨ε.symm, ?_⟩, rfl⟩
  refine P.isotopicB_of_family (Diffeomorph.refl (𝓡 2) S.carrier ∞) γ hγ
    (fun s => (hfam (Real.smoothTransition s)).reparam ε.symm
      fun j => reparamSegment (r (ε.symm j)).symm _ (hr s)) (fun j t => ?_) fun j t => ?_
  all_goals have e1 : 2 * π * ((2 * π)⁻¹ * t) = t := mul_inv_cancel_left₀ (by positivity) t
  · have h1 := official_link_apply (L := ⟨S, ⟨n, c, hc⟩, hL⟩) (ε.symm j) ((2 * π)⁻¹ * t)
    have e2 : γ j (0, (2 * π)⁻¹ * t) = c (ε.symm j) ((2 * π)⁻¹ * t) := by
      show Φ (ε.symm j) _ = _
      simp only [reparamSegment, Real.smoothTransition.zero, sub_zero, one_mul, zero_mul,
        add_zero]
      exact hΦ0 _ _
    rw [e1] at h1
    rw [e2]
    exact h1
  · have h1 := official_link_apply (L := ⟨S, ⟨n, d, hd⟩, hM⟩) j ((2 * π)⁻¹ * t)
    have e2 : γ j (1, (2 * π)⁻¹ * t) = d j ((2 * π)⁻¹ * t) := by
      show Φ (ε.symm j) _ = _
      simp only [reparamSegment, Real.smoothTransition.one, sub_self, zero_mul, one_mul,
        zero_add]
      exact (hΦ1 _ _).trans
        (congrArg₂ d (ε.apply_symm_apply j) ((r (ε.symm j)).toFun_symm _))
    rw [e1] at h1
    rw [e2]
    exact h1

/-- Links with as many components in one thickened surface are isotopic when the links of their
official forms are equivalent. -/
theorem isIsotopic_of_equivalent {S : Canon.ClosedOrientedManifold 2} {n : ℕ}
    {c d : Fin n → ℝ → Canon.ThickenedSurface S} {hc : Canon.IsSurfaceLinkFamily c}
    {hd : Canon.IsSurfaceLinkFamily d} {hL hM}
    (h : (official ⟨S, ⟨n, c, hc⟩, hL⟩).link.Equivalent (official ⟨S, ⟨n, d, hd⟩, hM⟩).link) :
    (⟨n, c, hc⟩ : Canon.SurfaceLink S).IsIsotopic ⟨n, d, hd⟩ := by
  set P := official ⟨S, ⟨n, c, hc⟩, hL⟩
  set Q := official ⟨S, ⟨n, d, hd⟩, hM⟩
  obtain ⟨σ, h⟩ := h
  obtain ⟨ψ, hψ, hψ0, hψ1, δ, hδ, hfix⟩ := Knot.Link.exists_ambient_isotopy_of_isotopicB
    (L := P.link.reindex σ) (L' := Q.link) (fun i t => P.mem_interior (σ i) t) Q.mem_interior h
  -- the moving link stays inside
  have hin : ∀ s i t, ((ψ s (P.link i t)).2 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s i t => by
    by_contra hb
    have hb' : ((ψ s (P.link i t)).2 : ℝ) ∉ Ioo δ (1 - δ) := fun h' =>
      hb ⟨hδ.trans h'.1, h'.2.trans (sub_lt_self 1 hδ)⟩
    have h' : ψ s (P.link i t) = P.link i t := (ψ s).injective (hfix s _ hb')
    rw [h'] at hb
    exact hb (P.mem_interior i t)
  have hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) (P.model.prod (𝓡∂ 1)) ∞
      fun z : ℝ × ℝ => ψ z.1 (P.link i (2 * π * z.2)) := fun i =>
    hψ.comp (contDiff_fst.contMDiff.prodMk
      ((P.link.contMDiff i).comp (contDiff_const.mul contDiff_snd).contMDiff))
  have h0 : ∀ (i : Fin P.n) t, ψ 0 (P.link i t) = P.link i t := fun i t => by
    rw [hψ0]
    rfl
  have h1 : ∀ (i : Fin P.n) t, ψ 1 (P.link i t) = Q.link (σ.symm i) t := fun i t => by
    rw [← hψ1, Knot.Link.reindex_apply, σ.apply_symm_apply]
  have hread : ∀ {p p' : S.carrier × unitInterval} {q : Canon.ThickenedSurface S}, p = p' →
      p'.1 = q.1 ∧ (p'.2 : ℝ) = q.2 → ((p.1, openHeight p.2) : Canon.ThickenedSurface S) = q := by
    rintro p _ q rfl h
    exact Prod.ext h.1 (Subtype.ext ((coe_openHeight (h.2 ▸ q.2.2)).trans h.2))
  let Φ : Fin n → ℝ × ℝ → Canon.ThickenedSurface S := fun i z =>
    ((ψ z.1 (P.link i (2 * π * z.2))).1, openHeight (ψ z.1 (P.link i (2 * π * z.2))).2)
  refine ⟨σ.symm, fun _ => Canon.CircleReparam.id, Φ, fun i => ?_, fun s => ?_, fun i t => ?_,
    fun i t => ?_⟩
  · refine (contMDiff_fst.comp (hsm i)).prodMk (contMDiff_openUnitInterval ?_)
    simp only [coe_openHeight (hin _ i _)]
    exact contMDiff_coe_height (contMDiff_snd.comp (hsm i))
  · exact P.isSurfaceLinkFamily_read (Diffeomorph.refl (𝓡 2) S.carrier ∞)
      (P.link.mapDiffeo (ψ s)) (hin s)
  · exact hread (h0 i _) (official_link_apply (L := ⟨S, ⟨n, c, hc⟩, hL⟩) i t)
  · exact hread (h1 i _) (official_link_apply (L := ⟨S, ⟨n, d, hd⟩, hM⟩) (σ.symm i) t)

/-- Links in thickened surfaces with isotopic official forms are isotopic. -/
theorem isIsotopic_of_official (h : (official L).IsIsotopic (official M)) : L.IsIsotopic M := by
  obtain ⟨⟨X, o⟩, ⟨n, c, hc⟩, hL⟩ := L
  obtain ⟨⟨Y, o'⟩, ⟨m, d, hd⟩, hM⟩ := M
  obtain ⟨K, h₁, h₂, h, heq⟩ := h
  obtain ⟨-, -, -, -, -, -, hX, ht, hcs, ho, hn, hK⟩ := SurfaceLink.mk.inj heq
  obtain rfl : Y = X := hX
  obtain rfl := eq_of_heq ht
  obtain rfl := eq_of_heq hcs
  obtain rfl : o' = o := congrArg Manifold.Orientation.toOther (eq_of_heq ho)
  obtain rfl : m = n := hn
  obtain rfl := eq_of_heq hK
  exact ⟨rfl, isIsotopic_of_equivalent h⟩

/-- **Isotopy.** Two links in thickened surfaces are isotopic, in one and the same thickened
surface, exactly when their official forms are. -/
theorem isIsotopic_iff_official : L.IsIsotopic M ↔ (official L).IsIsotopic (official M) :=
  ⟨isIsotopic_official, isIsotopic_of_official⟩

/-! ### Isomorphism -/

/-- In the thickened surface of `Q`, a link isotopic to one with the image of the link of `Q` is,
after the reversal of some of its components, isotopic to the link of `Q`. -/
theorem exists_reorient_isIsotopic (Q : SurfaceLink) {m : ℕ}
    {K K' : Knot.Link (Q.model.prod (𝓡∂ 1)) (Q.S × unitInterval) m} (h : K.IsotopicB K')
    (hK : K.carrier = Q.link.carrier) (hi : ∀ i t, ((K' i t).2 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    ∃ (ε : Fin m → Bool) (hm : ∀ x, ∃ i t, K'.reorient ε i t ∈ connectedComponent x),
      SurfaceLink.IsIsotopic { Q with
        n := m, link := K'.reorient ε, mem_interior := fun i _ => hi i _, meets := hm } Q := by
  obtain rfl := Knot.Link.eq_of_carrier_eq K Q.link hK
  obtain ⟨σ, ε, hiso⟩ :=
    Knot.Link.unorientedEquivalent_of_carrier_eq_of_compactSpace K Q.link hK
  have h' := ((h.symm.reindex σ).reorient ε).trans hiso
  rw [Knot.Link.reindex_reorient] at h'
  refine ⟨fun i => ε (σ.symm i), fun x => ?_, Q.link, Q.mem_interior, Q.meets, ⟨σ, h'⟩, rfl⟩
  obtain ⟨i, t, hit⟩ := SurfaceLink.exists_mem_connectedComponent_of_isotopicB h'.symm Q.meets x
  exact ⟨σ i, t, hit⟩

/-- An isomorphism of official pairs is, after the reversal of some components of the first link, a
diffeomorphism of product form followed by an isotopy. -/
theorem exists_reorient_of_isIsomorphic {P Q : SurfaceLink} (h : P.IsIsomorphic Q) :
    ∃ (ε : Fin P.n → Bool) (P' : SurfaceLink),
      (P.reorient ε).IsProductIsomorphic P' ∧ P'.IsIsotopic Q := by
  obtain ⟨Φ, hΦ, hbot, hlink⟩ := h
  obtain ⟨f, hf, hiso⟩ :=
    Knot.Link.exists_diffeomorph_isotopicB_mapDiffeo Φ hΦ hbot P.link P.mem_interior
  obtain ⟨ε, hm, h'⟩ := exists_reorient_isIsotopic Q hiso
    ((Knot.Link.carrier_mapDiffeo _ _).trans hlink) P.mem_interior
  let P' : SurfaceLink := { Q with
    n := P.n
    link := (P.link.mapDiffeo (f.prodCongr (Diffeomorph.refl (𝓡∂ 1) unitInterval ∞))).reorient ε
    mem_interior := fun i _ => P.mem_interior i _
    meets := hm }
  exact ⟨ε, P', ⟨f, rfl, hf, fun _ _ => rfl⟩, h'⟩

/-- The official form of a link with some components run backwards. -/
theorem official_reverseComponents (L : Canon.LinkInThickenedSurface)
    (r : Fin L.link.numComponents → Bool) :
    official (L.reverseComponents r) = (official L).reorient r := by
  refine SurfaceLink.withLink_congr (P := official L) (L := (official (L.reverseComponents r)).link)
    (h₁ := (official (L.reverseComponents r)).mem_interior)
    (h₂ := (official (L.reverseComponents r)).meets) (Knot.Link.ext fun i t => ?_)
  obtain ⟨a, b⟩ := (exists_link (L.reverseComponents r)).choose_spec i t
  obtain ⟨a', b'⟩ := (exists_link L).choose_spec i (Knot.Link.flip (r i) t)
  have h : (L.reverseComponents r).link.curve i ((2 * π)⁻¹ * t) =
      L.link.curve i ((2 * π)⁻¹ * Knot.Link.flip (r i) t) := by
    show (if r i then L.link.curve i (-((2 * π)⁻¹ * t)) else L.link.curve i ((2 * π)⁻¹ * t)) = _
    cases r i
    · rfl
    · rw [if_pos rfl, Knot.Link.flip_true, mul_neg]
  rw [h] at a b
  exact Prod.ext (a.trans a'.symm) (Subtype.ext (b.trans b'.symm))

/-- **Isomorphisms.** The official forms of two links in thickened surfaces are isomorphic exactly
when the links are, after some of the components of the first one are run backwards: the official
isomorphisms compare links as subsets, the others compare oriented links. -/
theorem isIsomorphic_official_iff : (official L).IsIsomorphic (official M) ↔
    ∃ r : Fin L.link.numComponents → Bool, (L.reverseComponents r).IsIsomorphic M := by
  constructor
  · intro h
    obtain ⟨ε, P', h₁, h₂⟩ := exists_reorient_of_isIsomorphic h
    obtain ⟨L', hL'⟩ := P'.exists_isModelledBy
    have h₃ : (official (L.reverseComponents ε)).IsModelledBy L' :=
      (official_reverseComponents L ε).symm ▸ h₁.isModelledBy hL'
    exact ⟨ε, ((official_isModelledBy _).isIsomorphic h₃).trans
      (h₂.isIsomorphic_models hL' (official_isModelledBy M))⟩
  · rintro ⟨r, h⟩
    obtain ⟨P', h₁, h₂⟩ := (official_isModelledBy _).exists_isIsotopic_isProductIsomorphic
      (official_isModelledBy M) h
    have h₃ := h₂.isIsomorphic.comp h₁.isIsomorphic
    rw [official_reverseComponents] at h₃
    exact h₃.comp ((official L).isIsomorphic_reorient r)

/-! ### Regular projections and irreducible links -/

/-- Every official link in a thickened surface is the official form of one of the proofs' links, up
to an orientation-preserving diffeomorphism of the surfaces. -/
theorem exists_isProductIsomorphic_official (P : SurfaceLink) :
    ∃ L : Canon.LinkInThickenedSurface, P.IsProductIsomorphic (official L) := by
  obtain ⟨L, hL⟩ := P.exists_isModelledBy
  exact ⟨L, hL.isProductIsomorphic (official_isModelledBy L)⟩

/-- **Regular projections.** A link in a thickened surface projects in general position exactly when
the projection of its official form is regular. -/
theorem isGeneric_iff_isRegular_official : L.link.IsGeneric ↔ (official L).IsRegular :=
  (official_isModelledBy L).isRegular_iff.symm

/-- **Irreducible links.** A link in a thickened surface is irreducible exactly when its official
form is. -/
theorem isIrreducible_iff_official :
    L.IsIrreducible ↔ ThickenedSurfaceLink.IsIrreducible (official L) :=
  ⟨(official_isModelledBy L).isIrreducible, fun h =>
    SurfaceLink.IsIrreducible.isIrreducible_model h (official_isModelledBy L)⟩

end Published3.Links.ThickenedSurface
