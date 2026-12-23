import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.KernelSheaf
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SchemeSmall
import Canon.StatementNotions.WebsterWilliamson.ConstantSheaf

/-!
# Constant sheaves and the quotients by the powers of a prime number

If a module is the quotient of another one by a number, then so are the constant sheaves with values
in them.
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R] {p : LisseEtale S F}

theorem hom_app_nsmul_id {C : Type*} [Category* C] {J : GrothendieckTopology C}
    (K : Sheaf J (ModuleCat.{0} R)) (n : ℕ) {X : Cᵒᵖ} (s : K.obj.obj X) :
    (n • 𝟙 K).hom.app X s = (n : R) • s := by
  rw [Nat.cast_smul_eq_nsmul]
  rfl

/-- A locally constant function is constant on an étale neighbourhood of a point. -/
theorem exists_isEtale_const {A : Type} (s : LocallyConstant (PrimeSpectrum p.ring) A)
    (P : PrimeSpectrum p.ring) : ∃ (q : LisseEtale S F) (f : q ⟶ p), IsEtale f ∧
      P ∈ Set.range (PrimeSpectrum.comap f.algHom.toRingHom) ∧ ∀ T, s (spectrumMap f T) = s P := by
  obtain ⟨_, ⟨g, rfl⟩, hg, hg'⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
      (show P ∈ s ⁻¹' {s P} from rfl) (s.isLocallyConstant _)
  have : Algebra.Etale p.ring (Localization.Away g) := .of_isLocalizationAway g
  have h := PrimeSpectrum.localization_away_comap_range (Localization.Away g) g
  exact ⟨_, p.ofEtaleMap (Localization.Away g), p.isEtale_ofEtaleMap _, h.ge hg,
    fun T ↦ hg' (h.le ⟨T, rfl⟩)⟩

variable (S F) in
/-- The constant sheaves of the quotients of modules are quotients. -/
theorem exists_isColimit_constantSheaf {M N : ModuleCat.{0} R} (f : M ⟶ N) {n : ℕ}
    (h₁ : Function.Surjective f) (h₂ : ∀ x, f x = 0 ↔ ∃ y, (n : R) • y = x) :
    ∃ h : (n • 𝟙 ((constantSheaf S F R).obj M)) ≫ (constantSheaf S F R).map f = 0,
      Nonempty (IsColimit (CokernelCofork.ofπ _ h)) := by
  let K := constantSheaf S F R
  have w : (n • 𝟙 (K.obj M)) ≫ K.map f = 0 := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦ ModuleCat.hom_ext
      (LinearMap.ext fun (s : LocallyConstant (PrimeSpectrum p.unop.ring) M) ↦ ?_)))
    have h (P : PrimeSpectrum p.unop.ring) : f ((n : R) • s P) = 0 := (h₂ _).2 ⟨s P, rfl⟩
    exact (congrArg ((K.map f).hom.app p) (hom_app_nsmul_id (K.obj M) n s)).trans
      (LocallyConstant.ext h)
  have : Epi (K.map f) := epi_of_locally fun p t ↦ ⟨⊤, GrothendieckTopology.top_mem _ _, fun q g _ ↦
    let t' : LocallyConstant (PrimeSpectrum p.ring) N := t
    ⟨(t'.map (Function.surjInv h₁)).comap (spectrumMap g), LocallyConstant.ext fun _ ↦
      Function.surjInv_eq h₁ _⟩⟩
  have hE : (ShortComplex.mk _ _ w).Exact := exact_of_locally _ fun p s hs ↦
    ⟨⊤, GrothendieckTopology.top_mem _ _, fun q g _ ↦ by
      let s' : LocallyConstant (PrimeSpectrum p.ring) M := s
      let u := s'.map (Function.invFun fun y : M ↦ (n : R) • y)
      have h (P : PrimeSpectrum p.ring) : f (s' P) = 0 :=
        DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum p.ring) N) hs P
      exact ⟨u.comap (spectrumMap g), (hom_app_nsmul_id _ _ _).trans
        (LocallyConstant.ext fun P ↦ Function.invFun_eq ((h₂ _).1 (h _)))⟩⟩
  exact ⟨w, ⟨hE.gIsCokernel⟩⟩

end WebsterWilliamson.Weil
