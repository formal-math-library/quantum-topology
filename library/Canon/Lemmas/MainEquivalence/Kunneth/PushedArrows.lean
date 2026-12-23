import Canon.Lemmas.MainEquivalence.Local.TransportSquares
import Canon.Lemmas.SatakeTheory.Existence.SpectralPush.TransportedFinal
import Canon.Lemmas.CategoryTheory.FiberedCategory.SegalAction

/-!
# Right adjoints and cocartesian arrows

Let a functor over a base keep cocartesian arrows and be fully faithful on the fibre over the end of
an arrow of the base.  Its right adjoint over the base keeps the cocartesian arrows over this arrow
out of an object if transport carries the couniversal arrows to this object to colocal ones.

## Main results

* `MainEquivalence.isFinalFrom_counit`: counits over identities are final.
* `MainEquivalence.keepsAt_rightAdjoint`
-/

open CategoryTheory Functor SatakeTheory

namespace MainEquivalence

variable {𝒴 ℳ 𝒮 : Type*} [Category* 𝒴] [Category* ℳ] [Category* 𝒮] {Q : 𝒴 ⥤ 𝒮} {M : ℳ ⥤ 𝒮}
  {F : 𝒴 ⥤ ℳ} {G : ℳ ⥤ 𝒴} {r s : 𝒮} {f : r ⟶ s}

/-- What lies over an identity before an arrow over one does so too. -/
theorem isHomLift_of_comp_right {a b c : ℳ} {φ : a ⟶ b} {ψ : b ⟶ c} (hψ : M.IsHomLift (𝟙 r) ψ)
    (h : M.IsHomLift (𝟙 r) (φ ≫ ψ)) : M.IsHomLift (𝟙 r) φ := by
  refine IsHomLift.of_fac' M _ _ (IsHomLift.domain_eq M (𝟙 r) (φ ≫ ψ))
    (IsHomLift.domain_eq M (𝟙 r) ψ) ?_
  have h₁ := IsHomLift.fac' M (𝟙 r) ψ
  have h₂ := IsHomLift.fac' M (𝟙 r) (φ ≫ ψ)
  rw [M.map_comp, h₁] at h₂
  simp only [Category.id_comp, eqToHom_trans] at h₂ ⊢
  rw [← cancel_mono (eqToHom ((IsHomLift.domain_eq M (𝟙 r) ψ).trans
    (IsHomLift.codomain_eq M (𝟙 r) ψ).symm)), h₂, eqToHom_trans]

variable (adj : F ⊣ G) (hF : F ⋙ M = Q)
  (hε : ∀ y, M.IsHomLift (𝟙 (M.obj y)) (adj.counit.app y))

include hF hε in
/-- Counits over identities are final. -/
theorem isFinalFrom_counit (y : ℳ) :
    IsFinalFrom Q M F (M.obj y) (adj.counit.app y) := by
  subst hF
  have key : ∀ {b : 𝒴} (ψ : b ⟶ G.obj y), (adj.homEquiv b y).symm ψ =
      F.map ψ ≫ adj.counit.app y := fun ψ => adj.homEquiv_counit _ _ _
  refine ⟨hε y, fun b d hd => ⟨adj.homEquiv b y d, ⟨?_, ?_⟩, fun ψ hψ => ?_⟩⟩
  · have h : F.map (adj.homEquiv b y d) ≫ adj.counit.app y = d :=
      (key _).symm.trans (Equiv.symm_apply_apply _ _)
    have := isHomLift_of_comp_right (hε y) (h.symm ▸ hd)
    exact CategoryTheory.SegalAction.isHomLift_of_map (q := M) (r := F) _ _
  · exact (key _).symm.trans (Equiv.symm_apply_apply _ _)
  · exact (Equiv.symm_apply_eq _).1 ((key ψ).trans hψ.2)

/-- Components of equalities with functors to a model of the fibre lie over the identity. -/
theorem isHomLift_eqToIso_model {A B : Type*} [Category* A] [Category* B] {ι : B ⥤ ℳ}
    (hι : M.IsFibreModel r ι) {F : A ⥤ ℳ} {Φ : A ⥤ B} (h : F = Φ ⋙ ι) (x : A) :
    M.IsHomLift (𝟙 r) ((eqToIso h).hom.app x) := by
  subst h
  simpa using hι.isHomLift (𝟙 (Φ.obj x))

variable (hG : G ⋙ Q = M) (hk : ∀ ⦃r s : 𝒮⦄ (f : r ⟶ s) a, KeepsAt Q M F f a) (hQ : HasLifts Q)
  {A A' B B' : Type*} [Category* A] [Category* A'] [Category* B] [Category* B'] {ιA : A ⥤ 𝒴}
  (hA : Q.IsFibreModel r ιA) {ιA' : A' ⥤ 𝒴} (hA' : Q.IsFibreModel s ιA') {ιB : B ⥤ ℳ}
  (hB : M.IsFibreModel r ιB) {ιB' : B' ⥤ ℳ} (hB' : M.IsFibreModel s ιB') {Φ : A ⥤ B}
  {Φ' : A' ⥤ B'} [Φ'.Full] [Φ'.Faithful] (e : ιA ⋙ F = Φ ⋙ ιB) (e' : ιA' ⋙ F = Φ' ⋙ ιB')
  {T : B ⥤ B'} {τ : ∀ y, ιB.obj y ⟶ ιB'.obj (T.obj y)} (hτ : ∀ y, M.IsStronglyCocartesian f (τ y))
  (hnat : ∀ {y y' : B} (m : y ⟶ y'), ιB.map m ≫ τ y' = τ y ≫ ιB'.map (T.map m))

include hF hε hG hk hQ hA hA' hB hB' e e' hτ hnat in
/-- **A right adjoint keeps the cocartesian arrows out of an object** if transport carries the final
arrows to it to colocal ones. -/
theorem keepsAt_rightAdjoint {b : B} (h : ∀ ⦃a⦄ (c : Φ.obj a ⟶ b),
    (∀ a', Function.Bijective fun ψ : a' ⟶ a => Φ.map ψ ≫ c) → IsColocal Φ' (T.map c)) :
    KeepsAt M Q G f (ιB.obj b) := by
  intro y δ hδ
  obtain ⟨y, rfl⟩ := hB'.exists_obj_eq y (IsHomLift.codomain_eq M f δ)
  have hb : M.obj (ιB.obj b) = r := IsHomLift.domain_eq M f δ
  have key : ∀ u (c : F.obj u ⟶ ιB.obj b), IsFinalFrom Q M F r c →
      ∃ (a : A) (c : F.obj (ιA.obj a) ⟶ ιB.obj b), IsFinalFrom Q M F r c := fun u c hc => by
    have := hc.isHomLift
    obtain ⟨a, rfl⟩ := hA.exists_obj_eq u (by
      subst hF
      exact IsHomLift.domain_eq M (𝟙 r) c)
    exact ⟨a, c, hc⟩
  obtain ⟨a, c, hc⟩ := key _ _ (hb ▸ isFinalFrom_counit adj hF hε (ιB.obj b))
  have := hA.isHomLift (𝟙 a)
  obtain ⟨a', γ, hγ⟩ := hQ f (x := ιA.obj a) (IsHomLift.domain_eq Q (𝟙 r) (ιA.map (𝟙 a)))
  obtain ⟨a', rfl⟩ := hA'.exists_obj_eq a' (IsHomLift.codomain_eq Q f γ)
  have hFγ := hk f _ γ hγ
  have := hc.isHomLift
  have : M.IsHomLift f (c ≫ δ) := isHomLift_comp_of_id_left c δ
  let c' := IsStronglyCocartesian.map M f (F.map γ) (g := 𝟙 s) (Category.comp_id f).symm (c ≫ δ)
  have hc' : F.map γ ≫ c' = c ≫ δ := IsStronglyCocartesian.fac _ _ _ _ _
  refine KeepsAt.of_final (S := G) (T := 𝟭 ℳ) hF hk hQ hG adj.counit
    (isFinalFrom_counit adj hF hε) δ hc (c' := c') ?_ γ hc' δ hδ
  -- the arrows of the fibres
  have hα := isHomLift_eqToIso_model hB e
  have hα' := isHomLift_eqToIso_model hB' e'
  let α := eqToIso e
  let α' := eqToIso e'
  have h₁ : M.IsHomLift (𝟙 r) (α.app a).hom := hα a
  have h₂ : M.IsHomLift (𝟙 s) (α'.app a').hom := hα' a'
  obtain ⟨c₀, hc₀⟩ := hB.exists_map_eq ((α.app a).inv ≫ c) (isHomLift_id_comp _ _)
  obtain ⟨c₁, hc₁⟩ := hB'.exists_map_eq ((α'.app a').inv ≫ c') (isHomLift_id_comp _ _)
  have e₀ : α.hom.app a ≫ ιB.map c₀ = c := by
    rw [hc₀]
    exact (α.app a).hom_inv_id_assoc c
  have e₁ : α'.hom.app a' ≫ ιB'.map c₁ = c' := by
    rw [hc₁]
    exact (α'.app a').hom_inv_id_assoc c'
  have hm : M.IsStronglyCocartesian f ((α.app a).inv ≫ F.map γ ≫ (α'.app a').hom) := by
    simpa using (inferInstance : M.IsStronglyCocartesian (𝟙 _ ≫ f ≫ 𝟙 _)
      ((α.app a).inv ≫ F.map γ ≫ (α'.app a').hom))
  obtain ⟨i, i', hi⟩ := exists_transport_square hB' hτ hnat hm hδ (t := c₀) (g := c₁) (by
    rw [hc₀, Category.assoc, Category.assoc, Category.assoc, ← hc', ← e₁]
    rfl)
  have hu := h c₀ ((isFinalFrom_iff_of_isFibreModel hA hB hF α hα c₀).1 (e₀.symm ▸ hc))
  rw [← e₁]
  exact (isFinalFrom_iff_of_isFibreModel hA' hB' hF α' hα' c₁).2
    (IsColocal.bijective_map_comp (hu.of_iso i.symm i'.symm (by
      rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hi])))

end MainEquivalence
