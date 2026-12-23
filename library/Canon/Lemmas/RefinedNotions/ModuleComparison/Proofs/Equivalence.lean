import Canon.Lemmas.InfinityCat.ReversedMonoidal
import Canon.Lemmas.RefinedNotions.CommutativeModules.Proofs.Comparison
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.FreeModules
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.FreeObjects
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.OnePositionColimits
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.TransportColimits
import Canon.Lemmas.RefinedNotions.ModuleComparison.SingleObjects
import Canon.Lemmas.RefinedNotions.ModuleComparison.StartMember

/-!
# A family as the modules in its initial member

Restriction to the initial member of a family turns the unit of the member at `s` into a commutative
algebra `Φ s`, and the objects over `s` into modules over it.  The family is the pullback along `Φ`
of the family of all modules over commutative algebras when its tensor products, and restriction,
preserve geometric realisations, restriction is conservative and satisfies the projection formula,
and geometric realisations of free objects give all objects.  Single objects are compared by the
monadicity theorem; tensor products and base changes then need a comparison on free objects only.

## Main results

* `RefinedNotions.IsModuleComparison.isEquivalence_fibreMap_one`: single objects over `s` are the
  modules over `Φ s`
* `RefinedNotions.IsModuleComparison.isCoCartesianEdge_app_all`: tensor products and base changes agree
* `RefinedNotions.IsModuleComparison.isEquivalenceOver`: the family is the pullback
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace RefinedNotions

/-- The functors between tuples of modules of a family preserve geometric realisations. -/
theorem preservesColimitsOfShape_transport_family {Y S C : SSet.{u}} {q : C ⟶ NFin.{u}}
    [IsSymmetricMonoidal q] (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q)
    {Φ : S ⟶ (InfinityCat.operadAlgebras (𝟙 NFin.{u}) q : SSet.{u})}
    {t : Y ⟶ commutativeModules q} {r : Y ⟶ S ⊗ NFin.{u}}
    (sq : IsPullback t r (commutativeModules.proj q) (Φ ▷ NFin.{u})) (s : S _⦋0⦌)
    {m n : NFin.{u} _⦋0⦌} (α : Edge m n)
    {T : (fibre (familyFibreProj r s) m : SSet.{u}) ⟶ fibre (familyFibreProj r s) n}
    (hT : IsAssociatedFunctor (familyFibreProj r s) α T) :
    PreservesColimitsOfShape (NDelta.{u} 1) T := by
  have w : lift (SSet.const s) (𝟙 NFin.{u}) ≫ Φ ▷ NFin.{u} =
      lift (SSet.const (Φ.app _ s)) (𝟙 NFin.{u}) :=
    CartesianMonoidalCategory.hom_ext _ _ (by simp) (by simp)
  have s₁ := (isPullback_familyFibre r s).paste_horiz sq
  rw [w] at s₁
  let i := s₁.isoIsPullback _ _ (commutativeModulesOver.isPullback_proj q (Φ.app _ s))
  have hi : i.hom ≫ commutativeModulesOver.proj q (Φ.app _ s) = familyFibreProj r s :=
    s₁.isoIsPullback_hom_snd _ _ _
  have s₂ : IsPullback i.inv (commutativeModulesOver.proj q (Φ.app _ s)) (familyFibreProj r s)
      (𝟙 _) := IsPullback.of_horiz_isIso ⟨by rw [← hi, i.inv_hom_id_assoc, Category.comp_id]⟩
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback s₂ (s := m) (v := m) rfl
  obtain ⟨b, hb⟩ := exists_fibre_iso_of_isPullback s₂ (s := n) (v := n) rfl
  simpa using (preservesColimitsOfShape_transport_modules hq (Φ.app _ s) α
    (hT.of_isPullback_named s₂ α α rfl rfl rfl ha hb)).iso_comp_iso a.symm b

/-- **All modules over commutative algebras form a family** of symmetric monoidal
infinity-categories. -/
theorem isCoCartesianFamily_modules {C : SSet.{u}} {q : C ⟶ NFin.{u}} [IsSymmetricMonoidal q]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) q) :
    IsCoCartesianFamily (commutativeModules.proj q) :=
  have hc := commutativeModules.isCoCartesianFibration_proj_of_transports
    (commutativeModules.hasTransports hq)
  ⟨hc, fun A => (isSymmetricMonoidal_of_isPullback_iff (commutativeModulesOver.isPullback_proj _ A)
    (isPullback_familyFibre _ A)).1 (commutativeModulesOver.isSymmetricMonoidal_proj q A hc)⟩

end RefinedNotions

namespace RefinedNotions.IsModuleComparison

variable {X Y S : SSet.{u}} [Quasicategory S] {p : X ⟶ S ⊗ NFin.{u}} {s₀ : S _⦋0⦌}
  {R : X ⟶ (fibre (p ≫ fst S NFin.{u}) s₀ : SSet.{u})} {ρ : X ⊗ Δ[1] ⟶ X}
  {U : S ⊗ NFin.{u} ⟶ X}
  {Φ : S ⟶ (InfinityCat.operadAlgebras (𝟙 NFin.{u}) (familyFibreProj p s₀) : SSet.{u})}
  {Ψ : X ⟶ commutativeModules (familyFibreProj p s₀)}
  {Γ : (matchedPairs (p ≫ snd _ _) semiInertArrows.source : SSet.{u}) ⊗ Δ[1] ⟶ X}
  (h : IsModuleComparison p U (familyFibreProj p s₀) R Φ Ψ Γ) (hp : IsCoCartesianFamily p)
  (hρ : IsFibreRestriction p s₀ R ρ) (hs₀ : IsStronglyInitial s₀)
  (hs₀' : ∀ f : S _⦋1⦌, S.δ 1 f = s₀ → S.δ 0 f = s₀ → f = S.σ 0 s₀)
  (hRi : ∀ (e : X _⦋1⦌) (s : S _⦋0⦌), (p.app _ e).1 = S.σ 0 s → NFin.IsInertEdge (p.app _ e).2 →
    IsCoCartesianEdge p e → IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e))
  (hq : ∀ s, IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (familyFibreProj p s))
  (hf : ∀ {s : S _⦋0⦌} (f : Edge s₀ s), HasProjectionFormula p f.edge)
  (hG : ∀ (s : S _⦋0⦌) (G : (fibre p (s, NFin.pt 1) : SSet.{u}) ⟶
      (underlying (familyFibreProj p s₀) : SSet.{u})),
    G ≫ (underlying _).ι = (fibre p (s, NFin.pt 1)).ι ≫ R →
      IsConservative G ∧ ∀ V, HasPreservedRealization G V)
  {t : Y ⟶ commutativeModules (familyFibreProj p s₀)} {r : Y ⟶ S ⊗ NFin.{u}}
  (sq : IsPullback t r (commutativeModules.proj (familyFibreProj p s₀)) (Φ ▷ NFin.{u}))
  {F : X ⟶ Y} (hFt : F ≫ t = Ψ) (hF : F ≫ r = p)
include h hp hρ hs₀ hs₀' hRi hq hf hG sq hFt

/-- Every module over the algebra of `s` belongs to an object over `s`. -/
theorem isEquivalence_fibreMap_one (s : S _⦋0⦌) :
    IsEquivalence (fibreMap F hF (s, NFin.pt 1)) := by
  have := quasicategory_tensor_NFin S
  have := hp.1.1
  have := quasicategory_fibre p (s, NFin.pt 1)
  have hsm := hp.2 s₀
  have := hsm.isCoCartesianFibration.1
  have : Quasicategory (underlying (familyFibreProj p s₀) : SSet.{u}) := quasicategory_fibre _ _
  obtain ⟨f⟩ := hs₀.nonempty_edge s
  obtain ⟨K, hK⟩ := h.exists_member (s, NFin.pt 1)
  obtain ⟨G, hGR⟩ := hρ.exists_fibre s (NFin.pt 1)
  obtain ⟨H, hH₀, hH₁, hH, -⟩ := h.exists_underlying_member hsm.isCoCartesianFibration
    hρ.comp_proj hRi hK hGR
  have hGK : AreNaturallyEquivalent G (K ≫ moduleForget (familyFibreProj p s₀) (Φ.app _ s)) :=
    ⟨H, hH₀, hH₁, hH⟩
  obtain ⟨hGc, hGr⟩ := hG s G hGR
  refine isEquivalence_fibreMap_of_modules hF sq hFt hK
    (commutativeModulesOver.isEquivalence_of_moduleForget (hq s₀) K
      (hGc.of_areNaturallyEquivalent hGK) (fun V => ?_) fun x =>
        h.exists_isUniversalArrow hp f hρ hRi hK hs₀ hs₀' (hq s₀) (hf f) x)
  obtain ⟨c, x, h₀, hc, hcG⟩ := hGr V
  exact ⟨c, x, h₀, hc, (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hGK hc.1).1 hcG⟩

variable (hc : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), p.app _ x = (S.δ 0 f, NFin.pt 1) → ∃ e : X _⦋1⦌,
    X.δ 0 e = x ∧ p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p e)
  (hg : ∀ (s : S _⦋0⦌) (f : Edge s₀ s) (n : ℕ) (y : (fibre p (s, NFin.pt n) : SSet.{u}) _⦋0⦌)
    (P : Set (X _⦋0⦌)),
    (∀ e : X _⦋1⦌, p.app _ e = (f.edge, NFin.{u}.σ 0 (NFin.pt n)) → IsCoCartesianEdge p e →
      X.δ 0 e ∈ P) →
    (∀ (c : NDelta.{u} 1 ⊗ Δ[1] ⟶ (fibre p (s, NFin.pt n) : SSet.{u})) z, IsColimitCocone c z →
      (∀ k, ((ι₀ ≫ c).app _ k).1 ∈ P) → z.1 ∈ P) → y.1 ∈ P)
include hF hc hg

/-- **The comparison keeps all coCartesian edges.** -/
theorem isCoCartesianEdge_app_all {e : X _⦋1⦌} (he : IsCoCartesianEdge p e) :
    IsCoCartesianEdge r (F.app _ e) := by
  have := quasicategory_tensor_NFin S
  have := hp.2 s₀
  have hr : IsCoCartesianFamily r := .of_isPullback sq (isCoCartesianFamily_modules (hq s₀))
  have hE := h.isEquivalence_fibreMap_one hp hρ hs₀ hs₀' hRi hq hf hG sq hFt hF
  have h₁ (f : S _⦋1⦌) (e : X _⦋1⦌) (hpe : p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt 1)))
      (he : IsCoCartesianEdge p e) : IsCoCartesianEdge r (F.app _ e) :=
    h.isCoCartesianEdge_app_single hF hp hρ hRi sq hr.1 hFt hc hE (congrArg Prod.snd hpe) he
  have hF' {m : ℕ} (x : X _⦋m⦌) : t.app _ (F.app _ x) = Ψ.app _ x :=
    congrArg (fun φ => φ.app _ x) hFt
  have hi (s : S _⦋0⦌) (n : ℕ) (i : Fin n) (e : X _⦋1⦌)
      (hpe : p.app _ e = (S.σ 0 s, (NFin.rho n i).edge)) (he : IsCoCartesianEdge p e) :
      IsCoCartesianEdge r (F.app _ e) := by
    refine .of_isPullback sq ?_
    rw [hF']
    exact h.isCoCartesianEdge_app_of_isInertEdge hp.1.1 (congrArg Prod.fst hpe) he hRi
      ((congrArg (fun z => NFin.IsInertEdge z.2) hpe).mpr (NFin.isInertEdge_rho n i))
  have h₂ (s : S _⦋0⦌) (α : NFin.{u} _⦋1⦌) (e : X _⦋1⦌) (hpe : p.app _ e = (S.σ 0 s, α))
      (he : IsCoCartesianEdge p e) : IsCoCartesianEdge r (F.app _ e) := by
    obtain ⟨f⟩ := hs₀.nonempty_edge s
    have := hp.2 s
    refine isCoCartesianEdge_app_of_free hp hr hF hi f (fun α e hpe he => ?_) (h₁ f.edge) (hE s)
      (fun α _ => preservesColimitsOfShape_associatedFunctor_of_isCompatible
        (isCofinal_id _) (hq s) α)
      (fun α _ => preservesColimitsOfShape_transport_family (hq s₀) sq s α) (hg s f) hpe he
    refine .of_isPullback sq ?_
    rw [hF']
    exact h.isCoCartesianEdge_app hp.1.1 (congrArg Prod.fst hpe) he
      (commutativeModules.hasTransports (hq s₀)) fun e hes he =>
        hρ.isCoCartesianEdge_app hp.1.1 hs₀' he hes
  -- `e` is an edge that moves in the base followed by one that moves the positions
  obtain ⟨f, α, hpe⟩ : ∃ f α, p.app _ e = (f, α) := ⟨_, _, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, NFin.{u}.δ 1 α = NFin.pt n := ⟨_, (nerveEquiv.symm_apply_apply _).symm⟩
  obtain ⟨b, hb₁, hbp, hb⟩ := hp.1.2 (X.δ 1 e) (f, NFin.{u}.σ 0 (NFin.pt n)) (by
    rw [δ_naturality_apply, hpe]
    exact congrArg₂ Prod.mk rfl ((δ_comp_σ_succ_apply 0 (NFin.pt n)).trans hn.symm))
  obtain ⟨c, hc₂, hc₁, hcp⟩ := hb.exists_two_simplex e hb₁.symm (S.σ 1 f, NFin.{u}.σ 0 α)
    (.trans (congrArg₂ Prod.mk (δ_comp_σ_succ_apply 1 f) ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2))
      (j := (0 : Fin 1)) (by decide) α).trans (congrArg (NFin.{u}.σ 0) hn))) hbp.symm)
    (.trans (congrArg₂ Prod.mk (δ_comp_σ_self_apply 1 f) (δ_comp_σ_succ_apply 0 α)) hpe.symm)
  have hcp' : p.app _ (X.δ 0 c) = (S.σ 0 (S.δ 0 f), α) := by
    rw [δ_naturality_apply, hcp]
    exact congrArg₂ Prod.mk (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl f)
      (δ_comp_σ_self_apply 0 α)
  rw [← hc₁, δ_naturality_apply]
  refine IsCoCartesianEdge.long_of_triangle hr.1.1 (F.app _ c) ?_ ?_
  · rw [← δ_naturality_apply, hc₂]
    exact isCoCartesianEdge_app_of_one (φ := 𝟙 S) hp.1 hr
      (by rw [hF, id_whiskerRight, Category.comp_id]) hi (h₁ f) hbp hb
  · rw [← δ_naturality_apply]
    exact h₂ _ α _ hcp'
      (IsCoCartesianEdge.second_of_triangle hp.1.1 c (hc₂.symm ▸ hb) (hc₁.symm ▸ he))

/-- **A family is that of the modules over commutative algebras in its initial member.** -/
theorem isEquivalenceOver : IsEquivalenceOver p r F :=
  have := hp.2 s₀
  isEquivalenceOver_of_fibre_one hp (.of_isPullback sq (isCoCartesianFamily_modules (hq s₀))) hF
    (fun _ => h.isCoCartesianEdge_app_all hp hρ hs₀ hs₀' hRi hq hf hG sq hFt hF hc hg)
    (h.isEquivalence_fibreMap_one hp hρ hs₀ hs₀' hRi hq hf hG sq hFt hF)

end RefinedNotions.IsModuleComparison
