import Canon.Lemmas.RefinedNotions.FamilyRestriction.Coreflection
import Canon.Lemmas.RefinedNotions.ModuleComparison.Clauses
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.Equivalence
import Canon.Lemmas.RefinedNotions.ModuleComparison.Proofs.RestrictionFree

/-!
# Families of modules as modules over commutative algebras

Let `X` be a family of symmetric monoidal infinity-categories over `S` and `s₀` an initial object of
`S`.  Suppose that restriction of single objects along the maps out of `s₀` exists, is conservative,
preserves geometric realisations and satisfies the projection formula, as it does for modules over
commutative rings.  Then `X` is the family of modules over commutative algebras in its member at
`s₀`.

## Main results

* `RefinedNotions.exists_isEquivalenceOver_modules`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace RefinedNotions

variable {X S : SSet.{u}} {p : X ⟶ S ⊗ NFin.{u}}

/-- Tuples of objects of a member have geometric realisations. -/
theorem hasColimitsOfShape_fibre_family {s : S _⦋0⦌} [IsSymmetricMonoidal (familyFibreProj p s)]
    (hq : IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (familyFibreProj p s))
    (n : ℕ) : HasColimitsOfShape (NDelta.{u} 1) (fibre p (s, NFin.pt n) : SSet.{u}) := by
  obtain ⟨j, -⟩ := exists_fibre_iso_of_isPullback (isPullback_familyFibre p s) (s := NFin.pt n)
    (v := (s, NFin.pt n))
    (Prod.ext (by exact InfinityCat.const_app_vertex (X := NFin.{u}) s (NFin.pt n)) rfl)
  exact .of_iso j (hasColimitsOfShape_fibre_of_isCompatible (isCofinal_id _) hq (NFin.pt n))

/-- **A family of modules is the family of modules over commutative algebras in its initial
member.** -/
theorem exists_isEquivalenceOver_modules [Quasicategory S] (hp : IsCoCartesianFamily p)
    {s₀ : S _⦋0⦌} (hs₀ : IsStronglyInitial s₀)
    (hu : ∀ {K : SSet.{u}} {w w' : K ⊗ Δ[1] ⟶ S}, ι₀ ≫ w = SSet.const s₀ → ι₀ ≫ w' = SSet.const s₀ →
      ι₁ ≫ w = ι₁ ≫ w' → w = w')
    (hq : ∀ s, IsCompatibleWithColimitsOfShape (NDelta.{u} 1) (𝟙 NFin.{u}) (familyFibreProj p s))
    (hc : ∀ (x : X _⦋0⦌) (f : S _⦋1⦌), p.app _ x = (S.δ 0 f, NFin.pt 1) → ∃ e : X _⦋1⦌,
      X.δ 0 e = x ∧ p.app _ e = (f, NFin.{u}.σ 0 (NFin.pt 1)) ∧ SSet.IsCartesianEdge p e)
    (hf : ∀ {s : S _⦋0⦌} (f : Edge s₀ s), HasProjectionFormula p f.edge)
    (hA : ∀ {s : S _⦋0⦌} (f : Edge s₀ s)
      (h₀ : Quasicategory (fibre (familyAt p (NFin.pt 1)) s₀ : SSet.{u}))
      (h : Quasicategory (fibre (familyAt p (NFin.pt 1)) s : SSet.{u})),
      ∃ (F : (⟨_, h₀⟩ : SSet.QCat.{u}) ⟶ ⟨_, h⟩) (G : (⟨_, h⟩ : SSet.QCat.{u}) ⟶ ⟨_, h₀⟩),
        IsAssociatedFunctor (familyAt p (NFin.pt 1)) f F.hom ∧
          Nonempty (InfinityCat.Adjunction F G) ∧
          PreservesColimitsOfShape (NDelta.{u} 1) G.hom ∧ IsConservative G.hom) :
    ∃ (Φ : S ⟶ InfinityCat.operadAlgebras (𝟙 NFin.{u}) (familyFibreProj p s₀))
      (Ψ : X ⟶ commutativeModules (familyFibreProj p s₀))
      (h : Ψ ≫ commutativeModules.proj (familyFibreProj p s₀) = p ≫ Φ ▷ NFin.{u}),
      -- the family is the pullback of `Mod(C)^⊗ ⟶ CAlg(C) × N(Fin_*)` along `Φ × id`
      IsEquivalenceOver p (pullback.snd (commutativeModules.proj (familyFibreProj p s₀))
        (Φ ▷ NFin.{u})) (pullback.lift Ψ p h) ∧
      -- the underlying object of `Ψ x` is the restriction of `x`
      (∀ x : X _⦋0⦌, ∃ e : Edge
          ((commutativeModules.forget (familyFibreProj p s₀)).app _ (Ψ.app _ x)).1 x,
        SSet.IsCartesianEdge p e.edge ∧ (p.app _ e.edge).2 = NFin.{u}.σ 0 (p.app _ x).2) ∧
      -- the algebra `Φ s` is the restriction of the unit algebra of the member at `s`
      ∀ s : S _⦋0⦌, ∃ H : NFin.{u} ⊗ Δ[1] ⟶ X, H ≫ p ≫ snd _ _ = fst _ _ ∧
        ι₀ ≫ H = algebraSection (familyFibreProj p s₀) (Φ.app _ s) ≫ (fibre _ _).ι ∧
        ι₁ ≫ H ≫ p = lift (SSet.const s) (𝟙 _) ∧
        (∀ e, IsCoCartesianEdge p ((ι₁ ≫ H).app (op ⦋1⦌) e)) ∧
        ∀ n : NFin.{u} _⦋0⦌, SSet.IsCartesianEdge p
          (SSet.yonedaEquiv (lift (SSet.const n) (𝟙 Δ[1]) ≫ H)) := by
  have hu' {s : S _⦋0⦌} (f : Edge s₀ s) {K : SSet.{u}} (w : K ⊗ Δ[1] ⟶ S)
      (h₀ : ι₀ ≫ w = SSet.const s₀) (h₁ : ι₁ ≫ w = SSet.const s) :
      w = snd K Δ[1] ≫ SSet.yonedaEquiv.symm f.edge :=
    hu h₀ ((ι₀_snd_yonedaEquiv_symm f.edge).trans (congrArg SSet.const f.src_eq))
      (h₁.trans ((ι₁_snd_yonedaEquiv_symm f.edge).trans (congrArg SSet.const f.tgt_eq)).symm)
  obtain ⟨R, ρ, hρ₀, hρ₁, hρp, hρc, hRi⟩ := exists_restriction hp hs₀ fun f x hx =>
    hc x f.edge (by rw [f.tgt_eq, hx])
  have hρ : IsFibreRestriction p s₀ R ρ := ⟨hρ₀, hρ₁, hρp, hρc⟩
  have hRi' (e : X _⦋1⦌) (s : S _⦋0⦌) (hes : (p.app _ e).1 = S.σ 0 s)
      (hei : NFin.IsInertEdge (p.app _ e).2) (he : IsCoCartesianEdge p e) :
      IsCoCartesianEdge (familyFibreProj p s₀) (R.app _ e) := hRi s e he hes hei
  obtain ⟨U, hU, hUc⟩ := exists_units hp
  obtain ⟨Φ, Ψ, Γ, h⟩ := exists_isModuleComparison hp hU hUc hρ.comp_proj hRi'
  have hG (s : S _⦋0⦌) {G : (fibre p (s, NFin.pt 1) : SSet.{u}) ⟶
      fibre (familyFibreProj p s₀) (NFin.pt 1)}
      (hG : G ≫ (fibre (familyFibreProj p s₀) (NFin.pt 1)).ι = (fibre p (s, NFin.pt 1)).ι ≫ R) :
      IsConservative G ∧ PreservesColimitsOfShape (NDelta.{u} 1) G := by
    have : InnerFibration (familyAt p (NFin.pt 1)) :=
      ⟨MorphismProperty.of_isPullback (isPullback_familyAt p _) hp.1.1.mem⟩
    have h₀ := quasicategory_fibre (familyAt p (NFin.pt 1)) s₀
    have h₁ := quasicategory_fibre (familyAt p (NFin.pt 1)) s
    obtain ⟨V, H, hH₀, hH₁, hH, hHι⟩ := hρ.exists_at (NFin.pt 1)
    obtain ⟨a, -, ha⟩ := hρ.exists_iso_fibre hG hH₀ hHι
    obtain ⟨f⟩ := hs₀.nonempty_edge s
    obtain ⟨F, G', hF, ⟨adj⟩, hG', hGc⟩ := hA f h₀ h₁
    obtain ⟨adj'⟩ := nonempty_adjunction_familyAt hp.1.1 (hu' f) hH₀ hH₁ hH h₀ h₁ hF
    have hGU := adj.areNaturallyEquivalent_right adj' (areNaturallyEquivalent_refl _)
    exact isConservative_and_preserves_of_iso a _ ha ⟨hGc.of_areNaturallyEquivalent hGU,
      fun c x hc => (IsColimitCocone.comp_iff_of_areNaturallyEquivalent hGU hc.1).1 (hG' c x hc)⟩
  refine ⟨Φ, Ψ, h.comp_proj, h.isEquivalenceOver hp hρ hs₀ (fun f h₁ h₀ => ?_) hRi' hq hf
    (fun s G hGR => ?_) (IsPullback.of_hasPullback _ _) (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _) hc (fun s f n y P hP hPc => ?_),
    h.exists_isCartesianEdge_forget hp.1.1 hρ, h.exists_algebraSection hρ hU hUc⟩
  · have e := hu' (Edge.id s₀) (snd Δ[0] Δ[1] ≫ SSet.yonedaEquiv.symm f)
      (by rw [ι₀_snd_yonedaEquiv_symm, h₁]) (by rw [ι₁_snd_yonedaEquiv_symm, h₀])
    have e' := congrArg (fun w => SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ w)) e
    simpa using e'
  · have := hp.2 s
    obtain ⟨hc, hr⟩ := hG s hGR
    refine ⟨hc, fun V => ?_⟩
    obtain ⟨c, x, h₀, hx⟩ := hasColimitsOfShape_fibre_family (hq s) 1 V
    exact ⟨c, x, h₀, hx, hr c x hx⟩
  · have := hp.2 s
    obtain ⟨G, hGR⟩ := hρ.exists_fibre s (NFin.pt n)
    obtain ⟨G₁, hG₁⟩ := hρ.exists_fibre s (NFin.pt 1)
    exact hρ.mem_of_free hp (hu' f) hGR (hρ.isConservative_and_preserves_of_one hp (hRi s) hq hG₁
      (hG s hG₁) n hGR) (hasColimitsOfShape_fibre_family (hq s) n) P hP hPc y

end RefinedNotions
