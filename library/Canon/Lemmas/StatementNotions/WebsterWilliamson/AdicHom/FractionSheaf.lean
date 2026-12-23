import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.ModuleLevels
import Canon.Lemmas.RingTheory.FractionQuotient
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AdicHom.TorsionExtensions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.ConstantSequences
import Canon.StatementNotions.WebsterWilliamson.Adic.ConstantSheaf

/-!
# The constant `ℓ`-adic sheaf as torsion

Let `O` be the ring of integers of an extension `E` of the field of `ℓ`-adic numbers. The elements
of `E / O` that `ℓ ^ m` kills form the module `O / ℓ ^ m`. So the constant `ℓ`-adic sheaf is the
system of the torsion of the constant Weil sheaf with values in `E / O`.

## Main definitions

* `WebsterWilliamson.WeilModule.constant S F R`: the constant Weil sheaves of modules.
* `WebsterWilliamson.Adic.fractionSheaf S F E`: the constant Weil sheaf with values in `E / O`.

## Main result

* `WebsterWilliamson.Adic.nonempty_constantSheaf_iso_torsionSystem`
-/

open CategoryTheory Limits Opposite

noncomputable section

namespace WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] (S : QuotientStack k) (F : Type) [Field F] [Algebra k F]

namespace WeilModule

variable [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- The constant Weil sheaves of modules. -/
def constant : ModuleCat.{0} R ⥤ WeilModule S F R where
  obj M := (first S F R).obj (Weil.constantSystem S F (1 : Aut ((Functor.const ℕᵒᵖ).obj M)))
  map f := (first S F R).map (constantMap S F (f := (Functor.const ℕᵒᵖ).map f)
    ((Category.id_comp _).trans (Category.comp_id _).symm))
  map_id M := hom_ext ((Weil.constantSheaf S F R).map_id M)
  map_comp f g := hom_ext ((Weil.constantSheaf S F R).map_comp f g)

instance : (constant S F R).Additive where
  map_add := hom_ext (Weil.constantSheaf S F R).map_add

variable {R} in
theorem shortExact_constant_map {T : ShortComplex (ModuleCat.{0} R)} (hT : T.ShortExact) :
    (T.map (constant S F R)).ShortExact := by
  obtain ⟨w, h⟩ := shortExact_constantMap (S := S) (F := F) (θ₁ := 1) (θ₂ := 1) (θ₃ := 1)
    (f := (Functor.const ℕᵒᵖ).map T.f) (g := (Functor.const ℕᵒᵖ).map T.g)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm) (fun _ ↦ hT.moduleCat_injective_f)
    (fun _ ↦ (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hT.exact)
    fun _ ↦ hT.moduleCat_surjective_g
  have : PreservesFiniteColimits (first S F R) :=
    have := (firstAdjunction S F R).isLeftAdjoint
    inferInstance
  exact h.map_of_exact (first S F R)

end WeilModule

namespace Adic

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

theorem natCast_ne_zero : (ℓ : IntegerRing E) ≠ 0 :=
  Nat.cast_ne_zero.2 (Fact.out : ℓ.Prime).ne_zero

/-- The constant Weil sheaf with values in `E / O`, for the ring `O` of integers of `E`. -/
def fractionSheaf : WeilModule S F (IntegerRing E) :=
  (WeilModule.constant S F _).obj (.of _ (FractionQuotient (IntegerRing E)))

/-- The inclusion of the elements that `ℓ ^ m` kills. -/
def fractionι (m : ℕ) : ((moduleSystemEquivalence S F E).functor.obj
    (constantSheaf S F E)).obj.obj (op m) ⟶ fractionSheaf S F E :=
  (WeilModule.constant S F _).map
    (X := .of _ (IntegerRing E ⧸ Ideal.span {(ℓ : IntegerRing E)} ^ m))
    (ModuleCat.ofHom (FractionQuotient.ofPow (natCast_ne_zero E) m))

theorem shortExact_fractionι (m : ℕ) :
    ∃ w, (ShortComplex.mk (fractionι S F E m) (ℓ ^ m • 𝟙 _) w).ShortExact := by
  have hc := natCast_ne_zero E
  let X : ModuleCat.{0} (IntegerRing E) := .of _ (FractionQuotient (IntegerRing E))
  have hg (x : X) : (ℓ ^ m • 𝟙 X : X ⟶ X) x = (ℓ : IntegerRing E) ^ m • x := by
    rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul]
    rfl
  have hE : Function.Exact (FractionQuotient.ofPow hc m) (ℓ ^ m • 𝟙 X : X ⟶ X) := fun x ↦ by
    rw [hg]
    exact FractionQuotient.exact_ofPow hc m x
  let T := ShortComplex.mk (ModuleCat.ofHom (FractionQuotient.ofPow hc m)) (ℓ ^ m • 𝟙 X)
    (ModuleCat.hom_ext (LinearMap.ext fun y ↦ (hE _).2 ⟨y, rfl⟩))
  have hT : T.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2 hE
      mono_f := (ModuleCat.mono_iff_injective _).2 (FractionQuotient.ofPow_injective hc m)
      epi_g := (ModuleCat.epi_iff_surjective _).2 fun x ↦
        (FractionQuotient.exists_smul_eq (pow_ne_zero m hc) x).imp fun y hy ↦ (hg y).trans hy }
  have e : (WeilModule.constant S F _).map T.g = ℓ ^ m • 𝟙 (fractionSheaf S F E) :=
    (Functor.map_nsmul _).trans (congrArg _ ((WeilModule.constant S F _).map_id X))
  have h := WeilModule.shortExact_constant_map S F hT
  exact e ▸ ⟨_, h⟩

theorem map_fractionι (m : ℕ) : ((moduleSystemEquivalence S F E).functor.obj
    (constantSheaf S F E)).obj.map (homOfLE m.le_succ).op ≫ fractionι S F E m =
      ℓ • fractionι S F E (m + 1) := by
  have hc := natCast_ne_zero E
  have h : (localCohomology.ringModIdeals (localCohomology.idealPowersDiagram
      (Ideal.span {(ℓ : IntegerRing E)}))).map (homOfLE m.le_succ).op ≫
        ModuleCat.ofHom (FractionQuotient.ofPow hc m) =
      ℓ • ModuleCat.ofHom (FractionQuotient.ofPow hc (m + 1)) := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    exact (FractionQuotient.smul_ofPow hc m x).symm.trans (Nat.cast_smul_eq_nsmul _ _ _)
  exact ((WeilModule.constant S F _).map_comp _ _).symm.trans
    ((congrArg _ h).trans (Functor.map_nsmul _))

/-- The constant sheaf consists of the torsion of the sheaf `E / O`. -/
theorem nonempty_constantSheaf_iso_torsionSystem :
    Nonempty (((moduleSystemEquivalence S F E).functor.obj (constantSheaf S F E)).obj ≅
      (torsionSystem ℓ).obj (fractionSheaf S F E)) := by
  have h (m : ℕ) := shortExact_fractionι S F E m
  have := isIso_torsionLift (fractionι S F E) (fun m ↦ by
    obtain ⟨w, -⟩ := h m
    rwa [Preadditive.comp_nsmul, Category.comp_id] at w) (map_fractionι S F E)
    (fun m ↦ (h m).choose_spec.mono_f) fun m ↦ ⟨_, (h m).choose_spec.exact⟩
  exact ⟨@asIso _ _ _ _ _ this⟩

end Adic

end WebsterWilliamson
