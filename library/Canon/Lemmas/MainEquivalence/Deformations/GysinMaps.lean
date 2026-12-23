import Canon.Lemmas.MainEquivalence.Deformations.TransportedOperators

/-!
# Gysin maps

Let `P` be inverse image from a curve to the pairs of its points, along the second point, and let
`Δ` be restriction to the diagonal.  All maps from the unit to sheaves on the diagonal come from one
map `τ : 𝟙 ⟶ G`.  So a map `ω : M ⟶ M' ⊗ N` on the curve gives a map with coefficients
`P M ⟶ P M' ⊗ B`, where `B` is `N` at the first point, with a shift: its Gysin map.  The integral of
the Gysin map over the first point is `ω`.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IsGysinMap`: Gysin maps.
* `SatakeTheory.MainEquivalence.IsGysinMap.transport`: inverse images.
* `SatakeTheory.MainEquivalence.IsGysinMap.integratesTo`: integrals.
-/

noncomputable section

open CategoryTheory Category MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {S S' D E : Type*} [Category* S] [Category* S'] [Category* D] [Category* E]
  [MonoidalCategory S] [MonoidalCategory S'] [MonoidalCategory D] [MonoidalCategory E]

section

variable {P : S ⥤ S'} {Δ : S' ⥤ S} [Δ.Monoidal] (s : ∀ M, Δ.obj (P.obj M) ⟶ M) {G B : S'} {ℓ N : S}
  (τ : 𝟙_ S' ⟶ G) (i : Δ.obj G ⟶ ℓ) (l : Δ.obj B ⟶ N ⊗ ℓ)

/-- **Gysin maps.** The map `d` comes from a map `g` from `P M ⊗ G`, through the arrow `τ`, and on
the diagonal `g` is `ω`. -/
def IsGysinMap {M M' : S} (ω : M ⟶ M' ⊗ N) (d : P.obj M ⟶ P.obj M' ⊗ B) : Prop :=
  ∃ g : P.obj M ⊗ G ⟶ P.obj M' ⊗ B, (ρ_ _).inv ≫ P.obj M ◁ τ ≫ g = d ∧
    μ Δ _ _ ≫ Δ.map g ≫ δ Δ _ _ ≫ (s M' ⊗ₘ l) = (s M ⊗ₘ i) ≫ ω ▷ ℓ ≫ (α_ M' N ℓ).hom

variable {s τ i l}

/-- Gysin maps stay Gysin maps if the sheaf on the diagonal changes. -/
theorem IsGysinMap.comp_diagonal {ℓ' M M' : S} {ω : M ⟶ M' ⊗ N} {d : P.obj M ⟶ P.obj M' ⊗ B}
    (hd : IsGysinMap s τ i l ω d) (j : ℓ ⟶ ℓ') : IsGysinMap s τ (i ≫ j) (l ≫ N ◁ j) ω d := by
  obtain ⟨g, rfl, hg⟩ := hd
  have h := hg =≫ M' ◁ N ◁ j
  simp only [assoc, tensorHom_comp_whiskerLeft] at h
  exact ⟨g, rfl, by rw [h, ← associator_naturality_right, ← whisker_exchange_assoc,
    tensorHom_comp_whiskerLeft_assoc]⟩

variable {Q : S ⥤ D} [Q.Monoidal] {K : S' ⥤ E} [K.Monoidal] {R : D ⥤ E} {Δ' : E ⥤ D}
  [Δ'.Monoidal] (e : P ⋙ K ≅ Q ⋙ R) (a : K ⋙ Δ' ≅ Δ ⋙ Q) [NatTrans.IsMonoidal a.hom]
  {s' : ∀ M, Δ'.obj (R.obj M) ⟶ M}
  (hs : ∀ M, Δ'.map (e.hom.app M) ≫ s' (Q.obj M) = a.hom.app (P.obj M) ≫ Q.map (s M))
  {L : E} {lK : K.obj B ⟶ L} {l' : Δ'.obj L ⟶ Q.obj N ⊗ Q.obj ℓ}
  (hl : Δ'.map lK ≫ l' = a.hom.app B ≫ Q.map l ≫ δ Q N ℓ)

include hs hl

/-- Inverse images of Gysin maps are Gysin maps. -/
theorem IsGysinMap.transport {M M' : S} {ω : M ⟶ M' ⊗ N} {d : P.obj M ⟶ P.obj M' ⊗ B}
    (h : IsGysinMap s τ i l ω d) : IsGysinMap s' (ε K ≫ K.map τ) (a.hom.app G ≫ Q.map i) l'
      (Q.map ω ≫ δ Q M' N) (transportedOperator e lK d) := by
  obtain ⟨g, rfl, hg⟩ := h
  refine ⟨e.inv.app M ▷ _ ≫ μ K _ _ ≫ K.map g ≫ δ K _ _ ≫ (e.hom.app M' ⊗ₘ lK), ?_, ?_⟩
  · have h₁ (x : R.obj (Q.obj M) ⟶ K.obj (P.obj M)) : (ρ_ (R.obj (Q.obj M))).inv ≫
        R.obj (Q.obj M) ◁ (ε K ≫ K.map τ) ≫ x ▷ _ ≫ μ K (P.obj M) G =
          x ≫ K.map ((ρ_ _).inv ≫ P.obj M ◁ τ) := by
      rw [whisker_exchange_assoc, ← rightUnitor_inv_naturality_assoc, Functor.map_comp,
        Functor.Monoidal.map_rightUnitor_inv]
      simp
    have h₂ := h₁ (e.inv.app M)
    simp only [transportedOperator]
    rw [reassoc_of% h₂, ← assoc (ρ_ (P.obj M)).inv, K.map_comp _ g, assoc]
  · have h₁ := NatTrans.IsMonoidal.tensor (τ := a.hom) (P.obj M) G
    have h₂ := a.hom.naturality g
    have h₃ : Δ'.map (δ K (P.obj M') B) ≫ δ Δ' _ _ ≫ (a.hom.app (P.obj M') ⊗ₘ a.hom.app B) =
        a.hom.app _ ≫ Q.map (δ Δ _ _) ≫ δ Q _ _ := by
      have h := NatTrans.IsMonoidal.tensor (τ := a.hom) (P.obj M') B
      simp only [Functor.comp_obj, comp_μ, assoc] at h
      rw [← cancel_epi (Δ'.map (μ K _ _)), ← cancel_epi (μ Δ' _ _), reassoc_of% h]
      simp
    have h₄ : (Δ'.map (e.hom.app M') ⊗ₘ Δ'.map lK) ≫ (s' (Q.obj M') ⊗ₘ l') =
        (a.hom.app (P.obj M') ⊗ₘ a.hom.app B) ≫ (Q.map (s M') ⊗ₘ Q.map l) ≫ _ ◁ δ Q N ℓ := by
      refine (tensorHom_comp_tensorHom _ _ _ _).trans ?_
      rw [hs, hl, tensorHom_comp_whiskerLeft]
      exact (tensorHom_comp_tensorHom _ _ _ _).symm
    have h₅ : Δ'.map (e.inv.app M) ≫ a.hom.app (P.obj M) ≫ Q.map (s M) = s' (Q.obj M) := by
      rw [← hs]
      exact (Δ'.map_comp_assoc _ _ _).symm.trans (by simp)
    have h₆ := congrArg (fun x => Q.map x ≫ δ Q M' (N ⊗ ℓ) ≫ _ ◁ δ Q N ℓ) hg
    simp only [Functor.comp_obj, comp_μ, assoc, Functor.comp_map] at h₁ h₂
    simp only [Functor.map_comp, assoc] at h₆ ⊢
    rw [← δ_natural_assoc, h₄, ← μ_natural_left_assoc, reassoc_of% h₃, δ_natural_assoc,
      reassoc_of% h₂]
    simp only [Functor.comp_obj]
    have h₇ : Δ'.map (e.inv.app M) ▷ Δ'.obj (K.obj G) ≫ (a.hom.app (P.obj M) ⊗ₘ a.hom.app G) ≫
        (Q.map (s M) ⊗ₘ Q.map i) = s' (Q.obj M) ⊗ₘ (a.hom.app G ≫ Q.map i) := by
      rw [← h₅]
      refine (congrArg (_ ≫ ·) (tensorHom_comp_tensorHom _ _ _ _)).trans ?_
      exact whiskerRight_comp_tensorHom _ _ _
    rw [reassoc_of% h₁, h₆, ← μ_natural_assoc, reassoc_of% h₇, ← μ_natural_left_assoc,
      ← Functor.OplaxMonoidal.associativity, Functor.Monoidal.μ_δ_assoc, comp_whiskerRight_assoc]

end

variable {R : D ⥤ E} [R.Monoidal] {H ℓ : D} {h : 𝟙_ E ⟶ R.obj H} {c : ℓ ⟶ H} {L : E} {T : D}
  {u : L ⟶ R.obj (T ⊗ ℓ)} {G : E} {τ : 𝟙_ E ⟶ G} {χ : G ⟶ R.obj ℓ}

/-- Integrals, if the homology changes by an isomorphism. -/
theorem IsFibreIntegral.congr {M Z : D} {a : R.obj M ⟶ R.obj Z} {b : M ⊗ ℓ ⟶ Z}
    (hab : IsFibreIntegral R h c a b) {H' ℓ' : D} (j : H ≅ H') {c' : ℓ' ⟶ H'} {l : ℓ' ⟶ ℓ}
    (hc : c' = l ≫ c ≫ j.hom) : IsFibreIntegral R (h ≫ R.map j.hom) c' a (M ◁ l ≫ b) := by
  obtain ⟨x, rfl, rfl⟩ := hab
  refine ⟨M ◁ j.inv ≫ x, ?_, by simp [hc]⟩
  rw [MonoidalCategory.whiskerLeft_comp, assoc, μ_natural_right_assoc, ← R.map_comp,
    whiskerLeft_hom_inv_assoc]

/-- A map through an arrow `τ` whose integral is one. -/
theorem integratesTo_of_whiskerLeft
    (hτ : IsFibreIntegral R h c (η R ≫ τ ≫ χ) (λ_ ℓ).hom) {M M' : D}
    {g : R.obj M ⊗ G ⟶ R.obj M' ⊗ L} {b : M ⟶ M' ⊗ T}
    (hg : g ≫ R.obj M' ◁ u ≫ μ R _ _ = R.obj M ◁ χ ≫ μ R _ _ ≫ R.map (b ▷ ℓ ≫ (α_ _ _ _).hom)) :
    IntegratesTo R h c u ((ρ_ _).inv ≫ R.obj M ◁ τ ≫ g) b := by
  have h₁ := (hτ.whiskerLeft M).comp (ρ_ M).inv (b ▷ ℓ ≫ (α_ M' T ℓ).hom)
  unfold IntegratesTo
  convert h₁ using 1
  · simp only [assoc, hg]
    simp
  · simp

/-- **The integral of the Gysin map** of `ω` over the first point is `ω`.  Here maps from the source
of the Gysin map are seen on the diagonal, and `χ` is the map from the sheaf on the diagonal that is
one there. -/
theorem IsGysinMap.integratesTo {Δ : E ⥤ D} [Δ.Monoidal] (r : R ⋙ Δ ≅ 𝟭 D)
    [NatTrans.IsMonoidal r.hom] {i : Δ.obj G ⟶ ℓ} {N : D} {l : Δ.obj L ⟶ N ⊗ ℓ} {M M' : D}
    {ω : M ⟶ M' ⊗ N} {d : R.obj M ⟶ R.obj M' ⊗ L}
    (hd : IsGysinMap (fun M => r.hom.app M) τ i l ω d)
    (hτ : IsFibreIntegral R h c (η R ≫ τ ≫ χ) (λ_ ℓ).hom) (hχ : Δ.map χ ≫ r.hom.app ℓ = i)
    {t : N ⟶ T} (hu : Δ.map u ≫ r.hom.app (T ⊗ ℓ) = l ≫ t ▷ ℓ)
    (hΔ : Function.Injective (Δ.map : (R.obj M ⊗ G ⟶ R.obj (M' ⊗ T ⊗ ℓ)) → _)) :
    IntegratesTo R h c u d (ω ≫ M' ◁ t) := by
  obtain ⟨g, rfl, hg⟩ := hd
  refine integratesTo_of_whiskerLeft hτ (hΔ ((cancel_epi (μ Δ _ _)).1
    ((cancel_mono (r.hom.app _)).1 ?_)))
  have h₁ (A B : D) := NatTrans.IsMonoidal.tensor (τ := r.hom) A B
  simp only [Functor.comp_obj, comp_μ, Functor.id_obj, assoc, id_μ, comp_id] at h₁ hg
  have h₂ (A B : D) : Δ.map (μ R A B) ≫ r.hom.app (A ⊗ B) =
      δ Δ _ _ ≫ (r.hom.app A ⊗ₘ r.hom.app B) := by
    rw [← cancel_epi (μ Δ _ _), h₁, Functor.Monoidal.μ_δ_assoc]
  have h₃ := r.hom.naturality ((ω ≫ M' ◁ t) ▷ ℓ ≫ (α_ _ _ _).hom)
  simp only [Functor.comp_map, Functor.id_map] at h₃
  have h₄ : (r.hom.app M' ⊗ₘ l) ≫ M' ◁ t ▷ ℓ = r.hom.app M' ⊗ₘ (l ≫ t ▷ ℓ) :=
    tensorHom_comp_whiskerLeft _ _ _
  have h₅ : Δ.obj (R.obj M) ◁ Δ.map χ ≫ (r.hom.app M ⊗ₘ r.hom.app ℓ) = r.hom.app M ⊗ₘ i := by
    rw [← hχ]
    exact whiskerLeft_comp_tensorHom _ _ _
  have h₆ : Δ.obj (R.obj M') ◁ Δ.map u ≫ (r.hom.app M' ⊗ₘ r.hom.app (T ⊗ ℓ)) =
      (r.hom.app M' ⊗ₘ l) ≫ M' ◁ t ▷ ℓ := by
    rw [h₄, ← hu]
    exact whiskerLeft_comp_tensorHom _ _ _
  simp only [Functor.map_comp, assoc] at h₃ ⊢
  rw [h₃, h₂, ← δ_natural_right_assoc, h₆, reassoc_of% hg, ← μ_natural_right_assoc,
    reassoc_of% (h₁ M ℓ), reassoc_of% h₅]
  simp

end SatakeTheory.MainEquivalence
