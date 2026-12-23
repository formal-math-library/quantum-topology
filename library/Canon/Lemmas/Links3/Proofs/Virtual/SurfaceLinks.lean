import Canon.Bridge.Proofs.Virtual.SurfaceLinkIsotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Virtual.ExampleIsotopies
import Canon.Other.Proofs.Lemmas.Knot.Virtual.CellularUnique

/-!
# Links in thickened surfaces, their isotopy, reversal and Gauss diagrams

`Canon.SurfaceLink S` is a link in `S × (0, 1)`, for a closed oriented surface `S`, with curves of
period one.  The official `Virtual.SurfaceLink` is a pair of a surface and a link in the interior of
`S × [0, 1]`, with curves of period `2π`, which meets every component.  So the links `L` that every
component of `S` lies under are the official ones (`Published3.Links.SurfaceLink.official`), and
along this change of parameter isotopy, reversal of components and Gauss diagrams agree.

## Main definitions

* `Published3.Links.SurfaceLink.official`: the official link in a thickened surface.

## Main results

* `Published3.Links.SurfaceLink.isSurfaceLinkFamily_iff`: families of components are official links
  of the manifold `S × (0, 1)`.
* `Published3.Links.SurfaceLink.official_agreement`: the two types of links agree.
* `Published3.Links.SurfaceLink.isIsotopic_official_iff`: isotopy.
* `Published3.Links.SurfaceLink.isGaussDiagramOf_iff`: Gauss diagrams.
* `Published3.Links.SurfaceLink.official_reverseComponents`: reversal of components.
-/

noncomputable section

open Set Function Real
open scoped Manifold ContDiff

namespace Published3.Links.SurfaceLink

variable {S : Canon.ClosedOrientedManifold 2} {n : ℕ}

/-- A change of the parameter by a constant factor is smooth. -/
private theorem contMDiff_mul (c : ℝ) : ContMDiff 𝓘(ℝ) 𝓘(ℝ) ∞ fun t : ℝ => c * t :=
  (contDiff_const.mul contDiff_id).contMDiff

/-- **Families of components.**  Curves of period one in the thickening `S × (0, 1)` of a surface
satisfy the conditions of `Canon.IsSurfaceLinkFamily` exactly when they are the components of an
official link of the manifold `S × (0, 1)`, run through with period one instead of `2π`. -/
theorem isSurfaceLinkFamily_iff (γ : Fin n → ℝ → Canon.ThickenedSurface S) :
    Canon.IsSurfaceLinkFamily γ ↔
      ∃ K : Knot.Link Canon.thickenedModel (Canon.ThickenedSurface S) n,
        ∀ i t, K i (2 * π * t) = γ i t := by
  have h2π : (2 * π) ≠ 0 := by positivity
  constructor
  · intro h
    refine ⟨⟨fun i t => γ i ((2 * π)⁻¹ * t), fun i => (h.smooth i).comp (contMDiff_mul _),
      fun i t => ?_, fun i t => Virtual.mfderiv_comp_const_mul_ne_zero (inv_ne_zero h2π)
        ((h.smooth i _).mdifferentiableAt (by simp)) fun h0 => h.velocity_ne_zero i _
          (congrArg (fun A => A (1 : ℝ)) h0), fun i j s t e => ?_⟩, fun i t => ?_⟩
    · show γ i ((2 * π)⁻¹ * (t + 2 * π)) = _
      rw [mul_add, inv_mul_cancel₀ h2π, h.periodic i]
    · obtain ⟨rfl, k, hk⟩ := h.eq_imp i j _ _ e
      refine ⟨rfl, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk
    · exact congrArg (γ i) (inv_mul_cancel_left₀ h2π t)
  · rintro ⟨K, hK⟩
    have e : ∀ i, γ i = fun t => K i (2 * π * t) := fun i => funext fun t => (hK i t).symm
    refine ⟨fun i => ?_, fun i t => ?_, fun i t => ?_, fun i j s t h => ?_⟩
    · rw [e]; exact (K.contMDiff i).comp (contMDiff_mul _)
    · rw [← hK, ← hK, mul_add, mul_one, K.periodic i]
    · rw [e]
      exact Virtual.mfderiv_one_ne_zero (Virtual.mfderiv_comp_const_mul_ne_zero h2π
        ((K.contMDiff i _).mdifferentiableAt (by simp)) (K.mfderiv_ne_zero i _))
    · rw [← hK, ← hK] at h
      obtain ⟨hij, k, hk⟩ := K.injective h
      refine ⟨hij, -k, mul_left_cancel₀ h2π ?_⟩
      push_cast
      linear_combination -hk

/-- The curves of a link in `S × (0, 1)`, run through with period `2π` and seen in `S × [0, 1]`. -/
def closedLink {γ : Fin n → ℝ → Canon.ThickenedSurface S} (h : Canon.IsSurfaceLinkFamily γ) :
    Knot.Link ((𝓡 2).prod (𝓡∂ 1)) (S.carrier × unitInterval) n :=
  have hs : ∀ i, ContMDiff 𝓘(ℝ) Canon.thickenedModel ∞ fun t => γ i ((2 * π)⁻¹ * t) := fun i =>
    (h.smooth i).comp (contMDiff_mul _)
  have hc : ∀ i, ContMDiff 𝓘(ℝ) ((𝓡 2).prod (𝓡∂ 1)) ∞ fun t =>
      (((γ i ((2 * π)⁻¹ * t)).1, ⟨(γ i ((2 * π)⁻¹ * t)).2, Ioo_subset_Icc_self (γ i _).2.2⟩) :
        S.carrier × unitInterval) := fun i =>
    (contMDiff_fst.comp (hs i)).prodMk
      (Virtual.contMDiff_unitInterval (contMDiff_subtype_val.comp (contMDiff_snd.comp (hs i))))
  have h2π : (2 * π) ≠ 0 := by positivity
  { toFun := fun i t =>
      ((γ i ((2 * π)⁻¹ * t)).1, ⟨(γ i ((2 * π)⁻¹ * t)).2, Ioo_subset_Icc_self (γ i _).2.2⟩)
    contMDiff' := hc
    periodic' := fun i t => by
      simp only [mul_add, inv_mul_cancel₀ h2π, h.periodic i _]
    mfderiv_ne_zero' := fun i t => by
      have hd := (hs i t).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)
      refine Manifold.mfderiv_ne_zero_of_cylinder ((hc i t).mdifferentiableAt (by simp))
        (γ i _).2.2.2 fun h₁ h₂ => ?_
      exact Virtual.mfderiv_one_ne_zero (Virtual.mfderiv_comp_const_mul_ne_zero (inv_ne_zero h2π)
        ((h.smooth i _).mdifferentiableAt (by simp)) fun h0 => h.velocity_ne_zero i _
          (congrArg (fun A => A (1 : ℝ)) h0)) ((Virtual.mfderiv_prodMk_apply_eq_zero_iff
            (mdifferentiableAt_fst.comp t hd) (mdifferentiableAt_snd.comp t hd)
            ((contMDiff_subtype_val (n := 1) _).mdifferentiableAt one_ne_zero)
            (Virtual.injective_mfderiv_val_openUnitInterval _)).2 ⟨h₁, h₂⟩)
    injective' := fun i j s t e => by
      obtain ⟨hij, k, hk⟩ := h.eq_imp i j _ _ (Prod.ext (congrArg Prod.fst e :)
        (Subtype.ext (congrArg (fun p => ((p.2 : unitInterval) : ℝ)) e :)))
      refine ⟨hij, -k, ?_⟩
      field_simp at hk
      push_cast
      linear_combination -hk }

/-- The official link in a thickened surface given by a link in `S × (0, 1)` that every component
of the surface lies under: the same surface with its orientation, and the same curves, run through
with period `2π`. -/
def official (L : Canon.SurfaceLink S) (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) :
    Virtual.SurfaceLink where
  E := EuclideanSpace ℝ (Fin 2)
  H := EuclideanSpace ℝ (Fin 2)
  model := 𝓡 2
  finrank_eq := finrank_euclideanSpace_fin
  S := S.carrier
  orientation := Manifold.Orientation.ofOther S.orientation
  n := L.numComponents
  link := closedLink L.isFamily
  mem_interior i t := (L.curve i _).2.2
  meets x := by
    obtain ⟨i, t, hit⟩ := h x.1
    refine ⟨i, 2 * π * t, (isPreconnected_connectedComponent.prod
      isPreconnected_univ).subset_connectedComponent (x := x)
      ⟨mem_connectedComponent, mem_univ _⟩ ⟨?_, mem_univ _⟩⟩
    show (L.curve i ((2 * π)⁻¹ * (2 * π * t))).1 ∈ _
    rwa [inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)]

/-- The points of the curves after the change of parameter. -/
theorem closedLink_apply {γ : Fin n → ℝ → Canon.ThickenedSurface S}
    (h : Canon.IsSurfaceLinkFamily γ) (i : Fin n) (t : ℝ) :
    closedLink h i (2 * π * t) = ((γ i t).1, ⟨(γ i t).2, Ioo_subset_Icc_self (γ i t).2.2⟩) := by
  show ((γ i ((2 * π)⁻¹ * (2 * π * t))).1, _) = _
  simp only [inv_mul_cancel_left₀ (by positivity : (2 * π) ≠ 0)]

/-- The official link is modelled by the given one, by the identity of the surface. -/
theorem isModelledBy_official {L : Canon.SurfaceLink S}
    (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) :
    (official L h).IsModelledBy ⟨S, L, h⟩ := by
  refine ⟨Diffeomorph.refl _ _ _, Manifold.Orientation.preserves_diffeomorph_refl _, rfl,
    fun i t => ?_⟩
  have e := closedLink_apply L.isFamily i t
  exact ⟨(congrArg Prod.fst e).symm,
    (congrArg (fun p : S.carrier × unitInterval => (p.2 : ℝ)) e).symm⟩

/-- Isotopic links give equivalent official links. -/
theorem equivalent_closedLink {γ δ : Fin n → ℝ → Canon.ThickenedSurface S}
    (hγ : Canon.IsSurfaceLinkFamily γ) (hδ : Canon.IsSurfaceLinkFamily δ)
    (h : ∀ x, ∃ i t, (γ i t).1 ∈ connectedComponent x)
    (hi : Canon.SurfaceLink.IsIsotopic ⟨n, γ, hγ⟩ ⟨n, δ, hδ⟩) :
    (closedLink hγ).Equivalent (closedLink hδ) := by
  obtain ⟨ε, r, Φ, hΦ, hfam, hΦ0, hΦ1⟩ := hi
  have h2π : (2 * π) ≠ 0 := by positivity
  have h₁ : (closedLink hγ).IsotopicB (closedLink (hfam 1)) := by
    refine (official ⟨n, γ, hγ⟩ h).isotopicB_of_family (Diffeomorph.refl _ _ _) Φ hΦ hfam
      (fun i t => ?_) fun i t => ⟨rfl, rfl⟩
    rw [hΦ0]
    exact ⟨rfl, rfl⟩
  have h₂ : ((closedLink hδ).reindex ε).IsotopicB (closedLink (hfam 1)) := by
    refine Knot.Link.isotopic_of_reparam (fun i t => 2 * π * (r i).toFun ((2 * π)⁻¹ * t))
      (fun i => contDiff_const.mul ((r i).smooth.comp (contDiff_const.mul contDiff_id)))
      (fun i t => ?_) (fun i t => ?_) fun i t => ?_
    · have hd : HasDerivAt (fun t => 2 * π * (r i).toFun ((2 * π)⁻¹ * t))
          (2 * π * (deriv (r i).toFun ((2 * π)⁻¹ * t) * ((2 * π)⁻¹ * 1))) t :=
        (((r i).differentiable _).hasDerivAt.comp t ((hasDerivAt_id t).const_mul _)).const_mul _
      rw [hd.deriv]
      have := (r i).deriv_pos ((2 * π)⁻¹ * t)
      positivity
    · rw [mul_add, inv_mul_cancel₀ h2π, (r i).map_add_one]
      ring
    · obtain ⟨t, rfl⟩ : ∃ s, 2 * π * s = t := ⟨(2 * π)⁻¹ * t, mul_inv_cancel_left₀ h2π t⟩
      rw [closedLink_apply, Knot.Link.reindex_apply, inv_mul_cancel_left₀ h2π, closedLink_apply]
      simp only [hΦ1]
  exact h₁.equivalent.trans (h₂.equivalent.symm.trans ((closedLink hδ).equivalent_reindex ε).symm)

/-- Links are isotopic if their official links are equivalent. -/
theorem isIsotopic_of_equivalent {γ δ : Fin n → ℝ → Canon.ThickenedSurface S}
    (hγ : Canon.IsSurfaceLinkFamily γ) (hδ : Canon.IsSurfaceLinkFamily δ)
    (h : ∀ x, ∃ i t, (γ i t).1 ∈ connectedComponent x)
    (hi : (closedLink hγ).Equivalent (closedLink hδ)) :
    Canon.SurfaceLink.IsIsotopic ⟨n, γ, hγ⟩ ⟨n, δ, hδ⟩ := by
  obtain ⟨σ, hiso⟩ := hi
  obtain ⟨F, hF, hF0, hF1, hint⟩ := Virtual.Witnesses.exists_interior_family
    (L := (closedLink hγ).reindex σ) (L' := closedLink hδ) (fun i t => (γ (σ i) _).2.2)
    (fun i t => (δ i _).2.2) hiso
  have hv : ∀ u i t, (Virtual.openHeight (F u i t).2 : ℝ) = (F u i t).2 := fun u i t =>
    Virtual.coe_openHeight (hint u i t)
  have hm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 2).prod (𝓡∂ 1)) ∞
      fun z : ℝ × ℝ => F z.1 (σ.symm i) (2 * π * z.2) := fun i =>
    (hF (σ.symm i)).comp
      (contDiff_fst.contMDiff.prodMk (contDiff_const.mul contDiff_snd).contMDiff)
  let Φ : Fin n → ℝ × ℝ → Canon.ThickenedSurface S := fun i z =>
    ((F z.1 (σ.symm i) (2 * π * z.2)).1, Virtual.openHeight (F z.1 (σ.symm i) (2 * π * z.2)).2)
  have hΦ : ∀ u i t (p : Canon.ThickenedSurface S), F u (σ.symm i) (2 * π * t) =
      (p.1, ⟨p.2, Ioo_subset_Icc_self p.2.2⟩) → Φ i (u, t) = p := fun u i t p e =>
    Prod.ext (congrArg Prod.fst e :) (Subtype.ext ((hv _ _ _).trans
      (congrArg (fun p : S.carrier × unitInterval => (p.2 : ℝ)) e)))
  refine ⟨σ.symm, fun _ => Canon.CircleReparam.id, Φ, fun i => (contMDiff_fst.comp (hm i)).prodMk
    (Virtual.contMDiff_openUnitInterval ?_), fun s => ?_, fun i t => hΦ _ _ _ _ ?_,
    fun i t => hΦ _ _ _ _ ?_⟩
  · simp only [hv]
    exact Virtual.contMDiff_coe_height (contMDiff_snd.comp (hm i))
  · exact (official ⟨n, γ, hγ⟩ h).isSurfaceLinkFamily_read (Diffeomorph.refl _ _ _)
      ((F s).reindex σ.symm) fun i t => hint s _ t
  · rw [hF0, Knot.Link.reindex_apply, σ.apply_symm_apply, closedLink_apply]
  · rw [hF1, closedLink_apply]
    rfl

/-- **Isotopy.**  Two links in the thickening of one surface, each of which every component of the
surface lies under, are isotopic exactly when their official links are. -/
theorem isIsotopic_official_iff (L L' : Canon.SurfaceLink S)
    (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x)
    (h' : ∀ x, ∃ i t, L'.shadow i t ∈ connectedComponent x) :
    (official L h).IsIsotopic (official L' h') ↔ L.IsIsotopic L' := by
  obtain ⟨n, γ, hγ⟩ := L
  obtain ⟨m, δ, hδ⟩ := L'
  constructor
  · rintro ⟨K, hK, hK', hi, e⟩
    obtain rfl : m = n := congrArg Virtual.SurfaceLink.n e
    obtain rfl : closedLink hδ = K := eq_of_heq (congr_arg_heq Virtual.SurfaceLink.link e)
    exact isIsotopic_of_equivalent hγ hδ h hi
  · intro hi
    obtain rfl : n = m := by simpa using Fintype.card_congr hi.choose
    exact ⟨closedLink hδ, (official _ h').mem_interior, (official _ h').meets,
      equivalent_closedLink hγ hδ h hi, rfl⟩

/-- The arrows of two Gauss diagrams of one link correspond. -/
private theorem exists_arrow {L : Canon.SurfaceLink S} (hL : L.IsGeneric) {m m' : ℕ}
    {v : Fin m × Bool → Fin L.numComponents × ℝ} {v' : Fin m' × Bool → Fin L.numComponents × ℝ}
    (hv : Injective v) (hv' : Injective v') (hr : range v = range v')
    (hI : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1)
    (ha : ∀ a, L.shadow (v (a, true)).1 (v (a, true)).2 =
        L.shadow (v (a, false)).1 (v (a, false)).2 ∧
      L.height (v (a, false)).1 (v (a, false)).2 < L.height (v (a, true)).1 (v (a, true)).2)
    (ha' : ∀ a, L.shadow (v' (a, true)).1 (v' (a, true)).2 =
        L.shadow (v' (a, false)).1 (v' (a, false)).2 ∧
      L.height (v' (a, false)).1 (v' (a, false)).2 < L.height (v' (a, true)).1 (v' (a, true)).2)
    (a : Fin m) : ∃ a', ∀ b, v' (a', b) = v (a, b) := by
  have hI' : ∀ x, (v' x).2 ∈ Ico (0 : ℝ) 1 := fun x => by
    obtain ⟨y, hy⟩ := hr.symm ▸ mem_range_self x
    exact hy ▸ hI y
  obtain ⟨⟨a', b'⟩, he⟩ := hr ▸ mem_range_self (a, true)
  have hs : L.shadow (v' (a', b')).1 (v' (a', b')).2 =
      L.shadow (v' (a', !b')).1 (v' (a', !b')).2 := by
    cases b'
    exacts [(ha' a').1.symm, (ha' a').1]
  have hf : v' (a', !b') = v (a, false) := by
    rcases hL.double (v (a, true)) (v (a, false)) (v' (a', !b')) (hI _) (hI _) (hI' _) (ha a).1
      (he ▸ hs) with e | e | e
    · exact absurd (hv e) (by simp)
    · exact absurd (hv' (he.trans e)) (by simp)
    · exact e.symm
  obtain rfl : b' = true := by
    by_contra hb
    rw [Bool.not_eq_true] at hb
    subst hb
    have h₁ := (ha a).2
    have h₂ := (ha' a').2
    rw [he, show v' (a', true) = v (a, false) from hf] at h₂
    exact lt_asymm h₁ h₂
  refine ⟨a', fun b => ?_⟩
  cases b
  exacts [hf, he]

/-- Two Gauss diagrams of one link are isomorphic. -/
theorem isIso_of_isGaussDiagramOf {G G' : Canon.GaussDiagram} {L : Canon.SurfaceLink S}
    (h : G.IsGaussDiagramOf L) (h' : G'.IsGaussDiagramOf L) : G.IsIso G' := by
  obtain ⟨hL, v, hv, hr, ha, hn, he⟩ := h
  obtain ⟨-, v', hv', hr', ha', hn', he'⟩ := h'
  have hrr : range v = range v' := Set.ext fun p => (hr p).trans (hr' p).symm
  have hI : ∀ x, (v x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hr _).1 ⟨x, rfl⟩).1
  have hI' : ∀ x, (v' x).2 ∈ Ico (0 : ℝ) 1 := fun x => ((hr' _).1 ⟨x, rfl⟩).1
  choose e hev using exists_arrow hL hv hv' hrr hI (fun a => ⟨(ha a).1, (ha a).2.1⟩)
    fun a => ⟨(ha' a).1, (ha' a).2.1⟩
  choose f hfv using exists_arrow hL hv' hv hrr.symm hI' (fun a => ⟨(ha' a).1, (ha' a).2.1⟩)
    fun a => ⟨(ha a).1, (ha a).2.1⟩
  have hfe : ∀ a, f (e a) = a := fun a =>
    congrArg Prod.fst (hv ((hfv (e a) true).trans (hev a true)))
  have hef : ∀ a, e (f a) = a := fun a =>
    congrArg Prod.fst (hv' ((hev (f a) true).trans (hfv a true)))
  have hvx : ∀ x, v' (Prod.map e id x) = v x := fun x => hev x.1 x.2
  refine ⟨?_, ⟨e, f, hfe, hef⟩, fun a => ?_, fun x => hv' ?_⟩
  · rw [he, he']
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun hi x => ?_, fun hi x => ?_⟩)
    · obtain ⟨y, hy⟩ := hrr ▸ mem_range_self x
      exact hy ▸ hi y
    · exact hvx x ▸ hi _
  · have h₁ := (ha' (e a)).2.2
    rw [hev, hev] at h₁
    exact Bool.eq_iff_iff.2 (h₁.trans (ha a).2.2.symm)
  · obtain ⟨h₁, δ, h0, h1, ⟨k, hk⟩, hno⟩ := hn x
    obtain ⟨h₁', δ', h0', h1', ⟨k', hk'⟩, hno'⟩ := hn' (Prod.map e id x)
    rw [hvx] at h₁' hk' hno'
    have hd : L.IsDoublePoint ((v x).1, (v x).2 + δ) :=
      L.isDoublePoint_congr ⟨h₁, k, hk⟩ ((hr _).1 ⟨G.next x, rfl⟩).2
    have hd' : L.IsDoublePoint ((v x).1, (v x).2 + δ') :=
      L.isDoublePoint_congr ⟨h₁', k', hk'⟩ ((hr' _).1 ⟨G'.next (Prod.map e id x), rfl⟩).2
    obtain rfl : δ = δ' := by
      rcases lt_trichotomy δ δ' with hlt | heq | hlt
      · exact absurd hd (hno' _ ⟨by linarith, by linarith⟩)
      · exact heq
      · exact absurd hd' (hno _ ⟨by linarith, by linarith⟩)
    exact (L.eq_of_sameParam_of_mem (hI' _) (hI _) ⟨h₁'.trans h₁.symm, k' - k, by
      push_cast
      linarith⟩).trans (hvx (G.next x)).symm

/-- **Gauss diagrams.**  The Gauss diagrams of a link that every component of the surface lies
under are, up to renumbering of the arrows, the official Gauss diagrams of its official link, read
as a successor map of the arrow ends together with the number of circles without ends. -/
theorem isGaussDiagramOf_iff (L : Canon.SurfaceLink S)
    (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x) (H : Canon.GaussDiagram) :
    H.IsGaussDiagramOf L ↔ ∃ G : GaussDiagramB L.numComponents,
      (official L h).HasGaussDiagram G ∧ H.IsIso G.toSuccessor := by
  have hm := isModelledBy_official h
  constructor
  · intro hH
    obtain ⟨G, hG⟩ := (hm.isRegular_iff.2 hH.1).exists_hasGaussDiagram
    exact ⟨G, hG, isIso_of_isGaussDiagramOf hH (hm.isGaussDiagramOf hG)⟩
  · rintro ⟨G, hG, hi⟩
    exact (hm.isGaussDiagramOf hG).of_isIso hi

/-- **Links in thickened surfaces.**  A link in `S × (0, 1)` that every component of `S` lies under
is determined by its official link; and every official link in a thickened surface is the official
link of such a link, up to an orientation-preserving diffeomorphism of the surfaces that keeps the
heights, the numbering and the parameters. -/
theorem official_agreement :
    (∀ (S : Canon.ClosedOrientedManifold 2) (L L' : Canon.SurfaceLink S) (h h'),
      official L h = official L' h' → L = L') ∧
    ∀ P : Virtual.SurfaceLink, ∃ (S : Canon.ClosedOrientedManifold 2) (L : Canon.SurfaceLink S)
      (h : ∀ x, ∃ i t, L.shadow i t ∈ connectedComponent x),
        P.IsProductIsomorphic (official L h) := by
  refine ⟨fun S L L' h h' e => ?_, fun P => ?_⟩
  · obtain ⟨n, γ, hγ⟩ := L
    obtain ⟨m, δ, hδ⟩ := L'
    obtain rfl : n = m := congrArg Virtual.SurfaceLink.n e
    have hl : closedLink hγ = closedLink hδ :=
      eq_of_heq (congr_arg_heq Virtual.SurfaceLink.link e)
    obtain rfl : γ = δ := funext fun i => funext fun t => by
      have hp : closedLink hγ i (2 * π * t) = closedLink hδ i (2 * π * t) := by rw [hl]
      rw [closedLink_apply, closedLink_apply] at hp
      exact Prod.ext (congrArg Prod.fst hp :)
        (Subtype.ext (congrArg (fun p : S.carrier × unitInterval => (p.2 : ℝ)) hp))
    rfl
  · obtain ⟨L, hL⟩ := P.exists_isModelledBy
    exact ⟨L.surface, L.link, L.meets_component,
      hL.isProductIsomorphic (isModelledBy_official L.meets_component)⟩

/-- **Reversal of components.**  Reversing the components marked by `r` and passing to the official
link is the same as passing to the official link and reversing these components there. -/
theorem official_reverseComponents (L : Canon.LinkInThickenedSurface)
    (r : Fin L.link.numComponents → Bool) : ∃ h₁ h₂,
      official (L.reverseComponents r).link (L.reverseComponents r).meets_component =
        (official L.link L.meets_component).withLink
          ((official L.link L.meets_component).link.reorient r) h₁ h₂ := by
  have e : (official (L.reverseComponents r).link (L.reverseComponents r).meets_component).link =
      (official L.link L.meets_component).link.reorient r := by
    refine Knot.Link.ext fun i t => ?_
    have hc : (L.link.reverseComponents r).curve i ((2 * π)⁻¹ * t) =
        L.link.curve i ((2 * π)⁻¹ * Knot.Link.flip (r i) t) := by
      cases hr : r i <;>
        simp [Canon.SurfaceLink.reverseComponents, Knot.Link.flip, hr]
    exact Prod.ext (congrArg Prod.fst hc :)
      (Subtype.ext (congrArg (fun p : Canon.ThickenedSurface L.surface => (p.2 : ℝ)) hc))
  rw [← e]
  exact ⟨(official _ (L.reverseComponents r).meets_component).mem_interior,
    (official _ (L.reverseComponents r).meets_component).meets, rfl⟩

end Published3.Links.SurfaceLink
