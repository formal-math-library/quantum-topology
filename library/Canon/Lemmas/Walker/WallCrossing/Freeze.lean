/-
Freezing the parameter of a family of maps near the end of a manifold.
-/
import Canon.Lemmas.Walker.Exchange.CompactNumber

/-!
# Freezing the parameter of a family near the end of a manifold

Let `H t` be a smooth family of maps from `A` to `N`, let `g` be a map from `B` to `N`, and let the
dimensions of `A` and `B` add up to that of `N`.  A positive function `ρ` on `A` tends to `0` at the
end of `A`.  As `t` goes from `t₁` to `t₀`, points where `H t` meets `g` may come in from the end,
so that the intersection number changes.

Put the time `ζ (ρ a / ε ^ 2)` in the place of `t`, where `ζ` is `t₁` for small arguments and `t₀`
for large ones.  This freezes the family near the end, and no point comes in while the constant time
`t₁` is deformed to this one.  So the intersection number at the time `t₁` is that at the time `t₀`
and the number of the meetings of the frozen map in the shell in which its time is not constant.
This shell may be as close to the end as one likes.

For a Heegaard splitting, `A` and `B` are the spaces of irreducible representations of the two
handlebodies, and the end consists of the neighbourhoods of the reducible ones.

## Main result

* `ComparisonTheorems.Walker.compactIntersectionNumber_eq_add_of_shell`
-/

open scoped Manifold ContDiff Topology
open Module Function Filter Set Manifold

noncomputable section

namespace ComparisonTheorems.Walker

/-- A positive continuous function is bounded below on a compact set. -/
theorem exists_forall_lt_of_isCompact {A : Type*} [TopologicalSpace A] {ρ : A → ℝ}
    (hρ : Continuous ρ) (hρ₀ : ∀ a, 0 < ρ a) {S : Set A} (hS : IsCompact S) :
    ∃ δ > 0, ∀ a ∈ S, δ < ρ a := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, fun a ha => ha.elim⟩
  · obtain ⟨a, -, hmin⟩ := hS.exists_isMinOn hne hρ.continuousOn
    exact ⟨ρ a / 2, half_pos (hρ₀ _), fun b hb => (half_lt_self (hρ₀ _)).trans_le (hmin hb)⟩

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A] [IsManifold IA ∞ A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] [FiniteDimensional ℝ EN]
  {HN : Type*} [TopologicalSpace HN] {IN : ModelWithCorners ℝ EN HN}
  {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
  {oA : Manifold.Orientation IA A} {oB : Manifold.Orientation IB B}
  {oN : Manifold.Orientation IN N}

omit [FiniteDimensional ℝ EN] in
/-- If `f` agrees with `f₀` for `r₂ < ρ`, the meetings of `f` with `g` are those of `f₀` and those
in the shell `r₁ < ρ < r₂`, provided that there are no others. -/
theorem intersectionNumber_eq_add_finsum {f f₀ : A → N} {g : B → N} {ρ : A → ℝ} {r₁ r₂ : ℝ}
    (hfin : (support fun p : A × B => intersectionSign oA oB oN f g p.1 p.2).Finite)
    (hfar : ∀ a, r₂ < ρ a → f =ᶠ[𝓝 a] f₀) (h₀ : ∀ a b, ρ a ≤ r₂ → f₀ a ≠ g b)
    (h₁ : ∀ a b, ρ a ≤ r₁ ∨ ρ a = r₂ → f a ≠ g b) :
    intersectionNumber oA oB oN f g = intersectionNumber oA oB oN f₀ g +
      ∑ᶠ p ∈ {p : A × B | r₁ < ρ p.1 ∧ ρ p.1 < r₂}, intersectionSign oA oB oN f g p.1 p.2 := by
  set S : Set (A × B) := {p | r₁ < ρ p.1 ∧ ρ p.1 < r₂} with hS
  have hrest : ∑ᶠ p ∈ univ \ S, intersectionSign oA oB oN f g p.1 p.2 =
      intersectionNumber oA oB oN f₀ g := by
    rw [intersectionNumber, finsum_mem_def]
    refine finsum_congr fun p => ?_
    rcases lt_or_ge r₂ (ρ p.1) with h | h
    · rw [indicator_of_mem (show p ∈ univ \ S from ⟨trivial, fun hp => h.not_gt hp.2⟩)]
      exact intersectionSign_congr_of_eventuallyEq (hfar _ h)
    · rw [intersectionSign_of_ne (h₀ _ _ h), indicator_apply_eq_zero]
      refine fun hp => intersectionSign_of_ne (h₁ _ _ ?_)
      by_contra hcon
      push Not at hcon
      exact hp.2 ⟨hcon.1, h.lt_of_ne hcon.2⟩
  rw [← hrest, add_comm, finsum_mem_add_sdiff' (subset_univ S) (hfin.subset inter_subset_right),
    finsum_mem_univ]
  rfl

/-- **Freezing near the end**: let the positive function `ρ` tend to `0` at the end of `A`, and let
the meetings of the family `H` with `g` at the times `t₀` and `t₁` form compact sets.  If for all
small `ε` the meetings of the frozen map in the shell `ε² < ρ < 2 ε²` are transverse and their
number is `s`, the intersection number at the time `t₁` is the sum of that at the time `t₀` and
`s`. -/
theorem compactIntersectionNumber_eq_add_of_shell [IA.Boundaryless] [IB.Boundaryless]
    [IN.Boundaryless] [T2Space A] [T2Space B] [T2Space N] {H : ℝ × A → N} {g : B → N} {ρ : A → ℝ}
    {ζ : ℝ → ℝ} {t₀ t₁ : ℝ} {s : ℤ} (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ EN)
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ H) (hg : ContMDiff IB IN ∞ g) (hgp : IsProperMap g)
    (hHp : ∀ S : Set N, IsCompact S → IsCompact {p : ℝ × A | p.1 ∈ uIcc t₀ t₁ ∧ H p ∈ S})
    (hρ : ContMDiff IA 𝓘(ℝ, ℝ) ∞ ρ) (hρ₀ : ∀ a, 0 < ρ a) (hρc : ∀ r > 0, IsCompact {a | r ≤ ρ a})
    (hc₀ : IsCompact {p : A × B | H (t₀, p.1) = g p.2})
    (hc₁ : IsCompact {p : A × B | H (t₁, p.1) = g p.2})
    (hζ : ContDiff ℝ ∞ ζ) (hζ₁ : ∀ r ≤ 1, ζ r = t₁) (hζ₂ : ∀ r, 2 ≤ r → ζ r = t₀)
    (hζI : ∀ r, ζ r ∈ uIcc t₀ t₁)
    (hshell : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      (∀ a b, ε ^ 2 < ρ a → ρ a < 2 * ε ^ 2 → H (ζ (ρ a / ε ^ 2), a) = g b →
        Surjective (sumDeriv IA IB IN (fun a => H (ζ (ρ a / ε ^ 2), a)) g a b)) ∧
      ∑ᶠ p ∈ {p : A × B | ε ^ 2 < ρ p.1 ∧ ρ p.1 < 2 * ε ^ 2},
        intersectionSign oA oB oN (fun a => H (ζ (ρ a / ε ^ 2), a)) g p.1 p.2 = s) :
    compactIntersectionNumber oA oB oN (fun a => H (t₁, a)) g =
      compactIntersectionNumber oA oB oN (fun a => H (t₀, a)) g + s := by
  have hHt : ∀ t, ContMDiff IA IN ∞ fun a => H (t, a) := fun t =>
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have := Manifold.locallyCompact_of_finiteDimensional (M := N) IN
  -- a compactly supported isotopy `ψ` makes the maps transverse at the time `t₀`
  have hHt₀ : IsProperMap fun a => H (t₀, a) := isProperMap_iff_isCompact_preimage.2
    ⟨(hHt t₀).continuous, fun S hS => ((hHp S hS).image continuous_snd).of_isClosed_subset
      (hS.isClosed.preimage (hHt t₀).continuous) fun a ha => ⟨(t₀, a), ⟨left_mem_uIcc, ha⟩, rfl⟩⟩
  obtain ⟨ψ, hψ, htr, -⟩ :=
    Published5.exists_isotopy_transverse oA oB oN hdim (hHt t₀) hg hHt₀ hgp hc₀
  obtain ⟨S, hS, hψS⟩ := hψ.2.2
  -- the shell is so close to the end that it meets neither the support of `ψ` nor the meetings at
  -- the times `t₀` and `t₁`
  obtain ⟨δ₀, hδ₀, hlt₀⟩ :=
    exists_forall_lt_of_isCompact hρ.continuous hρ₀ (hc₀.image continuous_fst)
  obtain ⟨δ₁, hδ₁, hlt₁⟩ :=
    exists_forall_lt_of_isCompact hρ.continuous hρ₀ (hc₁.image continuous_fst)
  obtain ⟨δ₂, hδ₂, hlt₂⟩ :=
    exists_forall_lt_of_isCompact hρ.continuous hρ₀ ((hHp S hS).image continuous_snd)
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 2 * ε ^ 2 < min δ₀ (min δ₁ δ₂) := by
    have h : Tendsto (fun ε : ℝ => 2 * ε ^ 2) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun ε : ℝ => 2 * ε ^ 2).tendsto' 0 0 (by simp)).mono_left
        nhdsWithin_le_nhds
    exact h.eventually_lt_const (lt_min hδ₀ (lt_min hδ₁ hδ₂))
  obtain ⟨ε, ⟨hε, hεδ⟩, hreg, hs⟩ :=
    ((eventually_mem_nhdsWithin.and hsmall).and hshell).exists
  have hε2 : 0 < ε ^ 2 := pow_pos hε 2
  have hεδ₀ : 2 * ε ^ 2 < δ₀ := hεδ.trans_le (min_le_left _ _)
  have hεδ₁ : 2 * ε ^ 2 < δ₁ := hεδ.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hεδ₂ : 2 * ε ^ 2 < δ₂ := hεδ.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  -- the frozen map
  set θ : A → ℝ := fun a => ζ (ρ a / ε ^ 2) with hθ
  set f : A → N := fun a => H (θ a, a) with hf
  have hθs : ContMDiff IA 𝓘(ℝ, ℝ) ∞ θ := (hζ.comp (contDiff_id.div_const _)).contMDiff.comp hρ
  have hθ₁ : ∀ a, ρ a ≤ ε ^ 2 → θ a = t₁ := fun a ha => hζ₁ _ ((div_le_one hε2).2 ha)
  have hθ₀ : ∀ a, 2 * ε ^ 2 ≤ ρ a → θ a = t₀ := fun a ha => hζ₂ _ ((le_div_iff₀ hε2).2 ha)
  have hfs : ContMDiff IA IN ∞ f := hH.comp (hθs.prodMk contMDiff_id)
  have hnone₀ : ∀ a b, ρ a ≤ 2 * ε ^ 2 → H (t₀, a) ≠ g b := fun a b ha he =>
    (hlt₀ a ⟨(a, b), he, rfl⟩).not_ge (ha.trans hεδ₀.le)
  have hnone₁ : ∀ a b, ρ a ≤ 2 * ε ^ 2 → H (t₁, a) ≠ g b := fun a b ha he =>
    (hlt₁ a ⟨(a, b), he, rfl⟩).not_ge (ha.trans hεδ₁.le)
  have hout : ∀ a t, t ∈ uIcc t₀ t₁ → ρ a < δ₂ → H (t, a) ∉ S := fun a t ht ha hmem =>
    (hlt₂ a ⟨(t, a), ⟨ht, hmem⟩, rfl⟩).not_ge ha.le
  have hfnone : ∀ a b, ρ a ≤ ε ^ 2 ∨ ρ a = 2 * ε ^ 2 → f a ≠ g b := fun a b ha => by
    rcases ha with ha | ha
    · simp only [hf, hθ₁ a ha]
      exact hnone₁ a b (by linarith)
    · simp only [hf, hθ₀ a ha.ge]
      exact hnone₀ a b ha.le
  -- the constant time `t₁` is deformed to the frozen one
  let F : ℝ × A → N := fun z => H ((1 - z.1) * t₁ + z.1 * θ z.2, z.2)
  have hFs : ContMDiff (𝓘(ℝ, ℝ).prod IA) IN ∞ F :=
    hH.comp ((((contMDiff_const.sub contMDiff_fst).mul contMDiff_const).add
      (contMDiff_fst.mul (hθs.comp contMDiff_snd))).prodMk contMDiff_snd)
  have hFI : ∀ z : ℝ × A, z.1 ∈ Icc (0 : ℝ) 1 → (1 - z.1) * t₁ + z.1 * θ z.2 ∈ uIcc t₀ t₁ :=
    fun z hz => convex_uIcc t₀ t₁ right_mem_uIcc (hζI _) (sub_nonneg.2 hz.2) hz.1 (by ring)
  have hF0 : (fun a => F (0, a)) = fun a => H (t₁, a) := funext fun a => by simp [F]
  have hF1 : (fun a => F (1, a)) = f := funext fun a => by simp [F, hf]
  have hFp : ∀ S' : Set N, IsCompact S' → IsCompact {p : ℝ × A | p.1 ∈ Icc (0 : ℝ) 1 ∧ F p ∈ S'} :=
    fun S' hS' => by
      refine (isCompact_Icc.prod ((hHp S' hS').image continuous_snd)).of_isClosed_subset
        ((isClosed_Icc.preimage continuous_fst).inter (hS'.isClosed.preimage hFs.continuous))
        fun z hz => ⟨hz.1, (_, z.2), ⟨hFI z hz.1, hz.2⟩, rfl⟩
  set K : Set (A × B) :=
    {a | ε ^ 2 ≤ ρ a} ×ˢ (g ⁻¹' (H '' (uIcc t₀ t₁ ×ˢ {a | ε ^ 2 ≤ ρ a}))) with hK
  have hKc : IsCompact K := (hρc _ hε2).prod (hgp.isCompact_preimage
    ((isCompact_uIcc.prod (hρc _ hε2)).image hH.continuous))
  have hFK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ a b, F (t, a) = g b → (a, b) ∈ K := fun t ht a b he => by
    rcases le_or_gt (ε ^ 2) (ρ a) with ha | ha
    · exact ⟨ha, (_, a), ⟨hFI (t, a) ht, ha⟩, he⟩
    · refine absurd ?_ (hnone₁ a b (by linarith))
      rw [← he]
      simp only [F, hθ₁ a ha.le]
      congr 2
      ring
  have hnum : compactIntersectionNumber oA oB oN (fun a => H (t₁, a)) g =
      compactIntersectionNumber oA oB oN f g := by
    have h := compactIntersectionNumber_eq_of_homotopies (oA := oA) (oB := oB) (oN := oN) hdim hFs
      (hg.comp contMDiff_snd) hFp (fun S' hS' => isCompact_Icc.prod (hgp.isCompact_preimage hS'))
      hKc hFK
    rwa [hF0, hF1] at h
  -- it is transverse to `g` after the isotopy
  have hfp : IsProperMap f := isProperMap_iff_isCompact_preimage.2
    ⟨hfs.continuous, fun S' hS' => ((hFp S' hS').image continuous_snd).of_isClosed_subset
      (hS'.isClosed.preimage hfs.continuous) fun a ha => ⟨(1, a), ⟨right_mem_Icc.2 zero_le_one,
        (congrFun hF1 a).symm ▸ ha⟩, rfl⟩⟩
  have hfc : IsCompact {p : A × B | f p.1 = g p.2} := hKc.of_isClosed_subset
    (isClosed_eq (hfs.continuous.comp continuous_fst) (hg.continuous.comp continuous_snd))
    fun p hp => hFK 1 (right_mem_Icc.2 zero_le_one) p.1 p.2 ((congrFun hF1 p.1).trans hp)
  have hψf : ∀ a, ρ a < δ₂ → ψ 1 ∘ f =ᶠ[𝓝 a] f := fun a ha => by
    filter_upwards [(isOpen_lt hρ.continuous continuous_const).mem_nhds ha] with x hx
    exact hψS 1 _ (hout x _ (hζI _) hx)
  have hψf₀ : ∀ a, 2 * ε ^ 2 < ρ a → ψ 1 ∘ f =ᶠ[𝓝 a] ψ 1 ∘ fun a => H (t₀, a) := fun a ha => by
    filter_upwards [(isOpen_lt continuous_const hρ.continuous).mem_nhds ha] with x hx
    simp only [comp_apply, hf, hθ₀ x hx.le]
  have hψnone₀ : ∀ a b, ρ a ≤ 2 * ε ^ 2 → (ψ 1 ∘ fun a => H (t₀, a)) a ≠ g b := fun a b ha => by
    rw [comp_apply, hψS 1 _ (hout a _ left_mem_uIcc (ha.trans_lt hεδ₂))]
    exact hnone₀ a b ha
  have hψnone : ∀ a b, ρ a ≤ ε ^ 2 ∨ ρ a = 2 * ε ^ 2 → (ψ 1 ∘ f) a ≠ g b := fun a b ha => by
    rw [(hψf a (by rcases ha with ha | ha <;> linarith)).eq_of_nhds]
    exact hfnone a b ha
  have hftr : Transverse IA IB IN (ψ 1 ∘ f) g := fun a b he => by
    rcases lt_or_ge (2 * ε ^ 2) (ρ a) with ha | ha
    · have h := htr a b ((hψf₀ a ha).eq_of_nhds.symm.trans he)
      unfold sumDeriv at h ⊢
      rwa [(hψf₀ a ha).mfderiv_eq]
    · have h1 := hψf a (ha.trans_lt hεδ₂)
      have h2 : ε ^ 2 < ρ a := by
        by_contra hcon
        exact hψnone a b (Or.inl (not_lt.1 hcon)) he
      have h3 : ρ a < 2 * ε ^ 2 := ha.lt_of_ne fun h => hψnone a b (Or.inr h) he
      have h := hreg a b h2 h3 (h1.eq_of_nhds.symm.trans he)
      unfold sumDeriv at h ⊢
      rwa [h1.mfderiv_eq]
  -- its meetings are those in the shell and those at the time `t₀`
  have hfin : (support fun p : A × B => intersectionSign oA oB oN (ψ 1 ∘ f) g p.1 p.2).Finite :=
    (hftr.finite_inter_of_isCompact (((ψ 1).contMDiff.comp hfs).of_le (by simp))
      (hg.of_le (by simp)) hdim (isCompact_setOf_isotopy_eq hψ hfp hgp hfc)).subset fun p hp =>
        ⟨(intersectionSign_ne_zero_iff.1 hp).1, (intersectionSign_ne_zero_iff.1 hp).1⟩
  rw [hnum, compactIntersectionNumber_eq_of_isotopy hdim hfs hg hfp hgp hfc hψ hftr,
    compactIntersectionNumber_eq_of_isotopy hdim (hHt t₀) hg hHt₀ hgp hc₀ hψ htr,
    intersectionNumber_eq_add_finsum hfin hψf₀ hψnone₀ hψnone, ← hs]
  congr 1
  refine finsum_mem_congr rfl fun p hp => ?_
  exact intersectionSign_congr_of_eventuallyEq (hψf p.1 (hp.2.trans hεδ₂))

end ComparisonTheorems.Walker
