/-
The corrected intersection number is unchanged by isomorphisms of the four groups.
-/
import Canon.Casson.Walker.CorrectedCount
import Canon.Lemmas.Manifold.IntersectionTransport
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Walker.Assembly.CorrectionTransport
import Canon.Lemmas.Walker.Assembly.LocusEquiv

/-!
# Transport of the corrected intersection number

Walker's corrected intersection number is computed from four groups: those of the punctured surface,
of the surface and of the two handlebodies, with free bases and the homomorphisms of the inclusions.
Isomorphisms of the four groups that respect these data carry an isotopy to an isotopy with the same
corrected intersection number.

## Main results

* `ComparisonTheorems.Walker.IsCorrectedIntersection.of_mulEquiv`
-/

open Matrix SU2Rep
open scoped Manifold ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ} {F Γ G G₁ G₂ F' Γ' G' G₁' G₂' : Type*} [Group F] [Group Γ] [Group G] [Group G₁]
  [Group G₂] [Group F'] [Group Γ'] [Group G'] [Group G₁'] [Group G₂']

/-- The moved restrictions read through isomorphisms of groups. -/
theorem mem_movedRestrictions_iff_of_mulEquiv (eF : F ≃* F') (eΓ : Γ ≃* Γ') (eG : G ≃* G')
    {p : F →* Γ} {p' : F' →* Γ'} (hp : ∀ x, p' (eF x) = eΓ (p x)) {j : Γ →* G} {j' : Γ' →* G'}
    (hj : ∀ x, j' (eΓ x) = eG (j x))
    {φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {φ' : (Γ' →* specialUnitaryGroup (Fin 2) ℂ) → Γ' →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ ρ, (φ' ρ).comp (eΓ : Γ →* Γ') = φ (ρ.comp (eΓ : Γ →* Γ')))
    (ρ : F' →* specialUnitaryGroup (Fin 2) ℂ) :
    ρ ∈ movedRestrictions p' j' φ' ↔ ρ.comp (eF : F →* F') ∈ movedRestrictions p j φ := by
  have key : ∀ σ : G' →* specialUnitaryGroup (Fin 2) ℂ,
      ((φ' (σ.comp j')).comp p').comp (eF : F →* F') =
        (φ ((σ.comp (eG : G →* G')).comp j)).comp p := fun σ => by
    have h1 : (σ.comp (eG : G →* G')).comp j = (σ.comp j').comp (eΓ : Γ →* Γ') :=
      MonoidHom.ext fun x => congrArg σ (hj x).symm
    rw [h1, ← hφ]
    exact MonoidHom.ext fun x => congrArg (φ' (σ.comp j')) (hp x)
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ.comp (eG : G →* G'), (key σ).symm⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ.comp (eG.symm : G' →* G), ?_⟩
    have h1 : (σ.comp (eG.symm : G' →* G)).comp (eG : G →* G') = σ :=
      MonoidHom.ext fun x => congrArg σ (eG.symm_apply_apply x)
    refine (MonoidHom.cancel_right (f := (eF : F →* F')) eF.surjective).1 ((key _).trans ?_)
    rw [h1]
    exact hσ

/-- The class of a representation is determined by the class of its composition with an
isomorphism. -/
theorem repSpaceMk_eq_of_isRestriction (eΓ : Γ ≃* Γ') {y : RepSpace Γ'}
    {ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ}
    (h : RepSpace.IsRestriction (eΓ : Γ →* Γ') y (RepSpace.mk (ρ.comp (eΓ : Γ →* Γ')))) :
    y = RepSpace.mk ρ := by
  obtain ⟨τ, rfl, hτ⟩ := h
  obtain ⟨A, hA⟩ := Quotient.exact hτ
  exact Quotient.sound (s := conjSetoid Γ') ⟨A,
    (MonoidHom.cancel_right (f := (eΓ : Γ →* Γ')) eΓ.surjective).1 hA⟩

/-- The moved restriction map read through isomorphisms of groups. -/
theorem IsMovedRestriction.of_mulEquiv {eΓ : Γ ≃* Γ'} {eG : G ≃* G'} {j : Γ →* G} {j' : Γ' →* G'}
    (hj : ∀ x, j' (eΓ x) = eG (j x))
    {φ : (Γ →* specialUnitaryGroup (Fin 2) ℂ) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    {φ' : (Γ' →* specialUnitaryGroup (Fin 2) ℂ) → Γ' →* specialUnitaryGroup (Fin 2) ℂ}
    (hφ : ∀ ρ, (φ' ρ).comp (eΓ : Γ →* Γ') = φ (ρ.comp (eΓ : Γ →* Γ')))
    {hS : irreducibleLocus Γ' → irreducibleLocus Γ} {hG : irreducibleLocus G' → irreducibleLocus G}
    (hhS : ∀ x, RepSpace.IsRestriction (eΓ : Γ →* Γ') x.1 (hS x).1)
    (hhG : ∀ x, RepSpace.IsRestriction (eG : G →* G') x.1 (hG x).1)
    {r : irreducibleLocus G → irreducibleLocus Γ} {r' : irreducibleLocus G' → irreducibleLocus Γ'}
    (hrr : ∀ x, hS (r' x) = r (hG x)) (hr : IsMovedRestriction j φ r) :
    IsMovedRestriction j' φ' r' := by
  intro σ hσ
  have h1 := eq_mk_of_isRestriction (hhG ⟨RepSpace.mk σ, hσ⟩)
  have h2 := hr (σ.comp (eG : G →* G')) (h1 ▸ (hG _).2)
  refine repSpaceMk_eq_of_isRestriction eΓ ?_
  have h3 := hhS (r' ⟨RepSpace.mk σ, hσ⟩)
  rw [hrr, show hG ⟨RepSpace.mk σ, hσ⟩ = ⟨RepSpace.mk (σ.comp (eG : G →* G')), h1 ▸ (hG _).2⟩ from
    Subtype.ext h1, h2] at h3
  rwa [hφ, show (σ.comp j').comp (eΓ : Γ →* Γ') = (σ.comp (eG : G →* G')).comp j from
    MonoidHom.ext fun x => congrArg σ (hj x)]

/-- An orientation of the target of a diffeomorphism comes from one of the source. -/
theorem exists_orientation_preserves {n : ℕ} {M M' : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M'] [IsManifold (𝓡 n) ∞ M'] (h : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ M')
    (o : Manifold.Orientation (𝓡 n) M') : ∃ o' : Manifold.Orientation (𝓡 n) M, o'.Preserves o h :=
  (Manifold.Orientation.existsUnique_preserves o (h.contMDiff.of_le (by simp))
    (Manifold.bijective_mfderiv_diffeomorph h)).exists

variable [HasTraceCharts G₁ (3 * g - 3)] [HasTraceCharts G₁' (3 * g - 3)]
  [HasTraceCharts G₂ (3 * g - 3)] [HasTraceCharts G₂' (3 * g - 3)]
  [HasTraceCharts Γ (6 * g - 6)] [HasTraceCharts Γ' (6 * g - 6)]

/-- **The corrected intersection number** is unchanged when all data are carried along by
isomorphisms of the four groups. -/
theorem IsCorrectedIntersection.of_mulEquiv (eF : F ≃* F') (eΓ : Γ ≃* Γ') (e₁ : G₁ ≃* G₁')
    (e₂ : G₂ ≃* G₂') {c : FreeGroupBasis (Fin (2 * g)) F} {c' : FreeGroupBasis (Fin (2 * g)) F'}
    (hc : ∀ i, c' i = eF (c i)) {p : F →* Γ} {p' : F' →* Γ'} (hp : ∀ x, p' (eF x) = eΓ (p x))
    {j₁ : Γ →* G₁} {j₁' : Γ' →* G₁'} (hj₁ : ∀ x, j₁' (eΓ x) = e₁ (j₁ x))
    {j₂ : Γ →* G₂} {j₂' : Γ' →* G₂'} (hj₂ : ∀ x, j₂' (eΓ x) = e₂ (j₂ x))
    {x₁ : FreeGroupBasis (Fin g) G₁} {x₁' : FreeGroupBasis (Fin g) G₁'}
    (hx₁ : ∀ i, x₁' i = e₁ (x₁ i))
    {x₂ : FreeGroupBasis (Fin g) G₂} {x₂' : FreeGroupBasis (Fin g) G₂'}
    (hx₂ : ∀ i, x₂' i = e₂ (x₂ i))
    {Φ : ℝ → Equiv.Perm (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {w : ℝ}
    (h : IsCorrectedIntersection c p j₁ j₂ x₁ x₂ Φ w) :
    IsCorrectedIntersection c' p' j₁' j₂' x₁' x₂'
      (fun t => eΓ.monoidHomCongrLeftEquiv.permCongr (Φ t)) w := by
  obtain ⟨o₁, o₂, oS, r₁, r₂, I, ho₁, ho₂, hoS, hr₁, hr₂, ht, hA, hw⟩ := h
  obtain ⟨h₁, hh₁⟩ := exists_locus_diffeomorph (n := 3 * g - 3) e₁
  obtain ⟨h₂, hh₂⟩ := exists_locus_diffeomorph (n := 3 * g - 3) e₂
  obtain ⟨hS, hhS⟩ := exists_locus_diffeomorph (n := 6 * g - 6) eΓ
  obtain ⟨o₁', ho₁'⟩ := exists_orientation_preserves h₁ o₁
  obtain ⟨o₂', ho₂'⟩ := exists_orientation_preserves h₂ o₂
  obtain ⟨oS', hoS'⟩ := exists_orientation_preserves hS oS
  have hΦ : ∀ t (ρ : Γ' →* specialUnitaryGroup (Fin 2) ℂ),
      (eΓ.monoidHomCongrLeftEquiv.permCongr (Φ t) ρ).comp (eΓ : Γ →* Γ') =
        Φ t (ρ.comp (eΓ : Γ →* Γ')) := fun t ρ =>
    MonoidHom.ext fun x => congrArg (Φ t _) (eΓ.symm_apply_apply x)
  have hQ₁ := fun s => mem_movedRestrictions_iff_of_mulEquiv eF eΓ e₁ hp hj₁ (hΦ s)
  have hQ₂ := mem_movedRestrictions_iff_of_mulEquiv eF eΓ e₂ hp hj₂ (φ := id) (φ' := id)
    fun _ => rfl
  have hmem : ∀ χ : F' →* Circle,
      abelianRep χ ∈ movedRestrictions p' j₁' (eΓ.monoidHomCongrLeftEquiv.permCongr (Φ 1)) ∩
        movedRestrictions p' j₂' id ↔
      abelianRep (χ.comp (eF : F →* F')) ∈ movedRestrictions p j₁ (Φ 1) ∩
        movedRestrictions p j₂ id := fun χ => and_congr (hQ₁ 1 _) (hQ₂ _)
  have hf : hS ∘ (hS.symm ∘ r₁ ∘ h₁) = r₁ ∘ h₁ := funext fun x => hS.apply_symm_apply _
  have hg : hS ∘ (hS.symm ∘ r₂ ∘ h₂) = r₂ ∘ h₂ := funext fun x => hS.apply_symm_apply _
  refine ⟨o₁', o₂', oS', hS.symm ∘ r₁ ∘ h₁, hS.symm ∘ r₂ ∘ h₂,
    fun χ => I (χ.comp (eF : F →* F')), ?_, ?_, ?_,
    hr₁.of_mulEquiv hj₁ (hΦ 1) hhS hh₁ (congrFun hf),
    hr₂.of_mulEquiv hj₂ (fun _ => rfl) hhS hh₂ (congrFun hg),
    (Manifold.transverse_iff_of_diffeomorph hf hg).2 ht, fun χ hχ => ?_, ?_⟩
  · have := isPresentationOrientation_of_preserves e₁ (p' := MonoidHom.id G₁') hx₁ (fun _ => rfl)
      hh₁ ho₁' ho₁
    rwa [Subsingleton.elim (e₁ ∘ _) fun i : Fin 0 => i.elim0] at this
  · have := isPresentationOrientation_of_preserves e₂ (p' := MonoidHom.id G₂') hx₂ (fun _ => rfl)
      hh₂ ho₂' ho₂
    rwa [Subsingleton.elim (e₂ ∘ _) fun i : Fin 0 => i.elim0] at this
  · exact isSymplecticOrientation_of_preserves (fun i => (congrArg p' (hc _)).trans (hp _))
      (fun i => (congrArg p' (hc _)).trans (hp _)) hhS hoS' hoS
  · have h := hA (χ.comp (eF : F →* F')) ((hmem χ).1 hχ)
    exact ⟨(meetCleanly_iff_of_mulEquiv eF (hQ₁ 1) hQ₂ χ).2 h.1,
      isCorrectionTerm_of_mulEquiv eF hc hQ₁ hQ₂ h.2⟩
  · rw [hw, Manifold.intersectionNumber_eq_of_diffeomorph hf hg ho₁' ho₂' hoS']
    congr 2
    refine (finsum_mem_eq_of_bijOn (fun χ : F' →* Circle => χ.comp (eF : F →* F'))
      ⟨fun χ => (hmem χ).1, fun χ _ ψ _ => (MonoidHom.cancel_right eF.surjective).1, fun χ hχ => ?_⟩
      fun _ _ => rfl).symm
    have hχ' : (χ.comp (eF.symm : F' →* F)).comp (eF : F →* F') = χ :=
      MonoidHom.ext fun x => congrArg χ (eF.symm_apply_apply x)
    exact ⟨χ.comp (eF.symm : F' →* F), (hmem _).2 (by rwa [hχ']), hχ'⟩

end ComparisonTheorems.Walker
