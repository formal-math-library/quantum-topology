/-
Families of diffeomorphisms with compact support are compactly supported isotopies.
-/
import Canon.Lemmas.Manifold.FamilyInverse
import Canon.Lemmas.Manifold.OpensExtend
import Canon.Lemmas.Manifold.SupportedFamily
import Canon.Manifold.CompactIsotopy

/-!
# Supported families and compactly supported isotopies

`Manifold.IsSupportedFamily O Θ` speaks of maps of a normed space `E` and of a family of inverse
maps, jointly smooth as well, which move the points of one compact subset of `O` only.  The official
`Manifold.IsCompactlySupportedIsotopy` speaks of diffeomorphisms of a manifold.  The supported
families of an open set `O` are the compactly supported isotopies of the manifold `O`, extended by
the identity; those of the whole space are its compactly supported isotopies.

## Main results

* `Published3.Links.SupportedFamily.contDiff_symm_of_isCompactlySupportedIsotopy`: the inverses of
  a compactly supported isotopy of a normed space are jointly smooth.
* `Published3.Links.SupportedFamily.isSupportedFamily_univ_iff`: the agreement on the whole space.
* `Published3.Links.SupportedFamily.isSupportedFamily_opens_iff`: the agreement on an open set.
-/

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Published3.Links.SupportedFamily

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A map on the product of the line with a normed space is smooth as a map of manifolds exactly
when it is smooth. -/
theorem contMDiff_prod_iff_contDiff {f : ℝ × E → E} :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ f ↔ ContDiff ℝ ∞ f := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, contMDiff_iff_contDiff]

/-- The inverses of a compactly supported isotopy of a normed space are jointly smooth. -/
theorem contDiff_symm_of_isCompactlySupportedIsotopy {ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E}
    (h : Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ) :
    ContDiff ℝ ∞ fun p : ℝ × E => (ψ p.1).symm p.2 := by
  by_cases hE : FiniteDimensional ℝ E
  · exact contMDiff_prod_iff_contDiff.1 fun p =>
      Manifold.contMDiffAt_symm_family h.1 BoundarylessManifold.isInteriorPoint
  · -- on a space of infinite dimension a compact set has no interior
    obtain ⟨-, -, K, hK, hid⟩ := h
    have hd : Dense Kᶜ := by
      rw [← interior_eq_empty_iff_dense_compl]
      by_contra hne
      obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
      obtain ⟨r, hr, hrK⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
      exact hE (FiniteDimensional.of_isCompact_closedBall ℝ hr
        (hK.of_isClosed_subset Metric.isClosed_closedBall hrK))
    have h1 : ∀ t x, ψ t x = x := fun t x =>
      congrFun ((ψ t).continuous.ext_on hd continuous_id fun y hy => hid t y hy) x
    have h2 : (fun p : ℝ × E => (ψ p.1).symm p.2) = Prod.snd := funext fun p => by
      conv_lhs => rw [← h1 p.1 p.2]
      exact (ψ p.1).symm_apply_apply _
    rw [h2]
    exact contDiff_snd

/-- **Agreement on the whole space.**  The supported families of a normed space are its compactly
supported isotopies. -/
theorem isSupportedFamily_univ_iff {Θ : ℝ → E → E} :
    Manifold.IsSupportedFamily univ Θ ↔ ∃ ψ : ℝ → E ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E,
      (∀ t, ⇑(ψ t) = Θ t) ∧ Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ := by
  constructor
  · rintro ⟨h1, h2, ⟨Θ', h3, h4⟩, K, hK, -, hid⟩
    have hs : ∀ {Φ : ℝ → E → E}, ContDiff ℝ ∞ (uncurry Φ) → ∀ t,
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (Φ t) := fun h t =>
      (h.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    exact ⟨fun t =>
      { toFun := Θ t
        invFun := Θ' t
        left_inv := fun x => (h4 t x).1
        right_inv := fun x => (h4 t x).2
        contMDiff_toFun := hs h1 t
        contMDiff_invFun := hs h3 t }, fun _ => rfl, contMDiff_prod_iff_contDiff.2 h1,
      Diffeomorph.ext h2, K, hK, hid⟩
  · rintro ⟨ψ, hψ, h⟩
    have hinv := contDiff_symm_of_isCompactlySupportedIsotopy h
    obtain ⟨h1, h2, K, hK, hid⟩ := h
    have e : ∀ t x, ψ t x = Θ t x := fun t x => congrFun (hψ t) x
    simp only [e] at h1 hid
    refine ⟨contMDiff_prod_iff_contDiff.1 h1, fun x => ?_, ⟨fun t x => (ψ t).symm x, hinv,
      fun t x => ?_⟩, K, hK, subset_univ K, hid⟩
    · rw [← e, h2]
      rfl
    · rw [← e, ← e]
      exact ⟨(ψ t).symm_apply_apply x, (ψ t).apply_symm_apply x⟩

/-- **Agreement on an open set.**  The supported families of an open subset `O` of a normed space
are the compactly supported isotopies of the manifold `O`, extended by the identity. -/
theorem isSupportedFamily_opens_iff {O : Opens E} {Θ : ℝ → E → E} :
    Manifold.IsSupportedFamily (O : Set E) Θ ↔ (∀ t, ∀ x ∉ O, Θ t x = x) ∧
      ∃ ψ : ℝ → O ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ O,
        (∀ t x, (ψ t x : E) = Θ t x) ∧ Manifold.IsCompactlySupportedIsotopy 𝓘(ℝ, E) ψ := by
  constructor
  · intro h
    obtain ⟨Θ', h', hinv⟩ := h.exists_inverse
    have hs : ∀ {Φ : ℝ → E → E} (hΦ : Manifold.IsSupportedFamily (O : Set E) Φ),
        ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun p : ℝ × O =>
          (⟨Φ p.1 p.2, hΦ.mapsTo p.1 p.2.2⟩ : O) := fun hΦ => by
      refine (ContMDiff.subtypeVal_comp_iff O _).1 ?_
      exact (contMDiff_prod_iff_contDiff.2 hΦ.1).comp
        (contMDiff_fst.prodMk (contMDiff_subtype_val.comp contMDiff_snd))
    have hs' : ∀ {Φ : ℝ → E → E} (hΦ : Manifold.IsSupportedFamily (O : Set E) Φ) (t : ℝ),
        ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ fun x : O => (⟨Φ t x, hΦ.mapsTo t x.2⟩ : O) := fun hΦ t =>
      (hs hΦ).comp (contMDiff_const.prodMk contMDiff_id)
    refine ⟨fun t x hx => h.eq_of_notMem t hx, fun t =>
      { toFun := fun x => ⟨Θ t x, h.mapsTo t x.2⟩
        invFun := fun x => ⟨Θ' t x, h'.mapsTo t x.2⟩
        left_inv := fun x => Subtype.ext (hinv t x).1
        right_inv := fun x => Subtype.ext (hinv t x).2
        contMDiff_toFun := hs' h t
        contMDiff_invFun := hs' h' t }, fun _ _ => rfl, hs h,
      Diffeomorph.ext fun x => Subtype.ext (h.2.1 x), ?_⟩
    obtain ⟨-, -, -, C, hC, hCO, hid⟩ := h
    exact ⟨Subtype.val ⁻¹' C, IsInducing.subtypeVal.isCompact_preimage' hC (by simpa using hCO),
      fun t x hx => Subtype.ext (hid t x hx)⟩
  · rintro ⟨hout, ψ, hψ, h1, h2, K, hK, hid⟩
    have hKc : IsCompact (Subtype.val '' K : Set E) := hK.image continuous_subtype_val
    have hKO : Subtype.val '' K ⊆ (O : Set E) := by
      rintro _ ⟨x, -, rfl⟩
      exact x.2
    have hfix : ∀ t, ∀ x ∉ (Subtype.val '' K : Set E), Θ t x = x := fun t x hx => by
      by_cases hxO : x ∈ O
      · rw [← hψ t ⟨x, hxO⟩, hid t ⟨x, hxO⟩ fun hm => hx ⟨_, hm, rfl⟩]
      · exact hout t x hxO
    choose Ψ hΨ hΨ' using fun t => Manifold.exists_diffeomorph_extend_opens (ψ t) hK (hid t)
    have he : ∀ t, ⇑(Ψ t) = Θ t := fun t => funext fun x => by
      by_cases hxO : x ∈ O
      · exact (hΨ t ⟨x, hxO⟩).trans (hψ t _)
      · rw [hΨ' t x fun hm => hxO (hKO hm), hout t x hxO]
    have hsm : ContDiff ℝ ∞ (uncurry Θ) := by
      refine contMDiff_prod_iff_contDiff.1 fun p => ?_
      by_cases hp : p.2 ∈ O
      · let U : Opens (ℝ × E) := ⟨Prod.snd ⁻¹' (O : Set E), O.isOpen.preimage continuous_snd⟩
        refine (contMDiffAt_subtype_iff (U := U) (x := ⟨p, hp⟩)).1 ?_
        have hU : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ fun q : U => (⟨q.1.2, q.2⟩ : O) :=
          (ContMDiff.subtypeVal_comp_iff O _).1 (contMDiff_snd.comp contMDiff_subtype_val)
        refine ((contMDiff_subtype_val.comp h1).comp
          ((contMDiff_fst.comp contMDiff_subtype_val).prodMk hU) _).congr_of_eventuallyEq
            (Eventually.of_forall fun q => (hψ q.1.1 ⟨q.1.2, q.2⟩).symm)
      · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
        filter_upwards [(hKc.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
          (fun hm => hp (hKO hm) : p.2 ∉ (Subtype.val '' K : Set E))] with q hq
        exact hfix q.1 q.2 hq
    obtain ⟨-, b2, b3, -⟩ := isSupportedFamily_univ_iff.2 ⟨Ψ, he, by
      simp only [he]
      exact contMDiff_prod_iff_contDiff.2 hsm, Diffeomorph.ext fun x => by
        rw [he, Diffeomorph.coe_refl, id]
        by_cases hxO : x ∈ O
        · rw [← hψ 0 ⟨x, hxO⟩, h2]
          rfl
        · exact hout 0 x hxO, _, hKc, fun t x hx => by rw [he, hfix t x hx]⟩
    exact ⟨hsm, b2, b3, _, hKc, hKO, hfix⟩

end Published3.Links.SupportedFamily
