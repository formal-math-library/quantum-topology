import Canon.Models.TangleStacking.AnnulusPieces

open Set Topology
open scoped unitInterval

noncomputable section

namespace TangleStacking

universe w

open RibbonTangle

variable {Lab : Type w}

/-- The angle of a self-homeomorphism of the annulus has a continuous lift through `Circle.exp`
(the lifting property of the covering over the simply connected plane, read through
`projIcc`). -/
theorem exists_angle_lift (ρ : Circle × I ≃ₜ Circle × I) :
    ∃ Θ : C(ℝ × I, ℝ), ∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s)) := by
  let f : C(ℝ × ℝ, Circle) :=
    ⟨fun q => (ρ (Circle.exp q.1, projIcc 0 1 zero_le_one q.2)).1,
      continuous_fst.comp (ρ.continuous.comp
        ((Circle.exp.continuous.comp continuous_fst).prodMk
          (continuous_projIcc.comp continuous_snd)))⟩
  obtain ⟨e₀, he₀⟩ := Circle.exp_surjective (f (0, 0))
  obtain ⟨L, ⟨-, hL⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f (0, 0) e₀ he₀
  refine ⟨⟨fun p => L (p.1, (p.2 : ℝ)),
    L.continuous.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))⟩,
    fun θ s => ?_⟩
  have h := congrFun hL (θ, (s : ℝ))
  simp only [Function.comp_apply] at h
  show _ = Circle.exp (L (θ, (s : ℝ)))
  rw [h]
  show (ρ (Circle.exp θ, s)).1 = (ρ (Circle.exp θ, projIcc 0 1 zero_le_one s)).1
  rw [projIcc_val]

/-- A reparametrisation between corresponding annuli of two tangles assembled from the same
flags keeps the side `s = 0` and turns once. -/
theorem annulus_reparam_clause {T T' : RibbonTangle Lab} {F : Set ((I → ℝ × ℝ × ℝ) × Lab)}
    (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F) {j : Fin T.annuli}
    {j' : Fin T'.annuli} {ρ : Circle × I ≃ₜ Circle × I}
    (hρ : ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (j', ρ q))) :
    (∀ z, (ρ (z, 0)).2 = 0) ∧ ∃ Θ : C(ℝ × I, ℝ),
      (∀ θ s, (ρ (Circle.exp θ, s)).1 = Circle.exp (Θ (θ, s))) ∧
      ∀ s, Θ (2 * Real.pi, s) = Θ (0, s) + 2 * Real.pi := by
  obtain ⟨Θ, hΘ⟩ := exists_angle_lift ρ
  exact ⟨side_zero h h' hρ, Θ, hΘ, lift_turns_once h h' hρ Θ hΘ⟩

/-- Two tangles with the same ends assembled from the same flags are isotopic, by the constant
isotopy: the components correspond by their images and are reparametrised by homeomorphisms. -/
theorem isotopic_of_isAssembledFrom {T T' : RibbonTangle Lab}
    {F : Set ((I → ℝ × ℝ × ℝ) × Lab)} (h : T.IsAssembledFrom F) (h' : T'.IsAssembledFrom F)
    (hs : T.source = T'.source) (ht : T.target = T'.target) : T.Isotopic T' := by
  set hK := range_eq_of_isAssembledFrom h h'
  have hρb : ∀ b : Fin T.bands, ∃ ρ : I × I ≃ₜ I × I,
      ∀ p, T.toFun (.inl (b, p)) = T'.toFun (.inl (bandEquiv hK b, ρ p)) := fun b => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Continuous fun p : I × I => S.toFun (.inl (c, p)) := fun S c =>
      S.toFun.continuous.comp (continuous_inl.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.bands),
        Function.Injective fun p : I × I => S.toFun (.inl (c, p)) := fun S c p p' hpp => by
      have := S.isEmbedding.injective hpp
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T b) (hi T b) (hc T' _) (hi T' _)
      (compImage_bandEquiv hK b)
  have hρa : ∀ j : Fin T.annuli, ∃ ρ : Circle × I ≃ₜ Circle × I,
      ∀ q, T.toFun (.inr (j, q)) = T'.toFun (.inr (annulusEquiv hK j, ρ q)) := fun j => by
    have hc : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Continuous fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c =>
      S.toFun.continuous.comp (continuous_inr.comp (continuous_const.prodMk continuous_id))
    have hi : ∀ (S : RibbonTangle Lab) (c : Fin S.annuli),
        Function.Injective fun q : Circle × I => S.toFun (.inr (c, q)) := fun S c q q' hqq => by
      have := S.isEmbedding.injective hqq
      simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at this
      exact this
    exact exists_homeomorph_of_range_eq (hc T j) (hi T j) (hc T' _) (hi T' _)
      (compImage_annulusEquiv hK j)
  choose ρb hb using hρb
  choose ρa ha using hρa
  exact ⟨hs, ht, Prod.snd, bandEquiv hK, annulusEquiv hK, ρb, ρa, contDiff_snd,
    fun t => ⟨id, contDiff_id, fun p => rfl, fun p => rfl⟩, fun p => rfl,
    ⟨1, one_pos, fun _ _ _ => rfl⟩, label_sumMap h h', fun b p => (hb b p).symm ▸ rfl,
    fun j q => (ha j q).symm ▸ rfl, fun j => annulus_reparam_clause h h' (ha j)⟩

/-- Stacking is unique up to isotopy: two stackings of `T₁` and `T₂` with the same ends are
isotopic. -/
theorem isotopic_of_isStacking {T₁ T₂ T T' : RibbonTangle Lab} (h : T₁.IsStacking T₂ T)
    (h' : T₁.IsStacking T₂ T') (hs : T.source = T'.source) (ht : T.target = T'.target) :
    T.Isotopic T' :=
  isotopic_of_isAssembledFrom h h' hs ht

end TangleStacking
