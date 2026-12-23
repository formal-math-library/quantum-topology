import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.AdicConstant
import Canon.StatementNotions.WebsterWilliamson.WeilSheaf

/-!
# Constant constructible sheaves

The constant sheaf with values in a projective system of finite modules is a constructible `ℓ`-adic
sheaf, if the `m`-th module is the quotient by `ℓ ^ m` of the next one.
-/

open CategoryTheory Limits Opposite StatementNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson.Weil

open QuotientStack QuotientStack.LisseEtale

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] {R : Type} [CommRing R] {p : LisseEtale S F}

/-- A section of a constant sheaf vanishes near a point, if it vanishes at the point. -/
theorem vanishesAt_constantSheaf_iff {M : ModuleCat.{0} R}
    (s : LocallyConstant (PrimeSpectrum p.ring) M) (P : PrimeSpectrum p.ring) :
    VanishesAt ((constantSheaf S F R).obj M) s P ↔ s P = 0 := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨q, f, -, ⟨Q, rfl⟩, h⟩
    exact DFunLike.congr_fun (F := LocallyConstant (PrimeSpectrum q.ring) M) h Q
  · obtain ⟨q, f, hf, hP, h'⟩ := exists_isEtale_const s P
    exact ⟨q, f, hf, hP, LocallyConstant.ext fun T ↦ (h' T).trans h⟩

theorem isLocallyConstantOn_constantSheaf (M : ModuleCat.{0} R) [Finite M]
    (Z : Set (PrimeSpectrum p.ring)) :
    IsLocallyConstantOn ((constantSheaf S F R).obj M) Z := fun P _ ↦ by
  let φ : M →ₗ[R] LocallyConstant (PrimeSpectrum p.ring) M := LocallyConstant.constₗ R
  refine ⟨p, 𝟙 p, .id, ⟨P, rfl⟩, LinearMap.range φ, inferInstanceAs (Finite (Set.range φ)),
    fun r g _ t T _ ↦ ?_⟩
  let t' : LocallyConstant (PrimeSpectrum r.ring) M := t
  refine ⟨⟨φ (t' T), t' T, rfl⟩, (vanishesAt_constantSheaf_iff _ T).2 (sub_self (t' T)), ?_⟩
  rintro ⟨_, x, rfl⟩ hx
  exact Subtype.ext (congrArg φ
    (sub_eq_zero.1 ((vanishesAt_constantSheaf_iff (M := M) _ T).1 hx)).symm)

theorem isInverseImage_constantSheaf (M : ModuleCat.{0} R) {q : LisseEtale S F} (f : p ⟶ q) :
    IsInverseImage ((constantSheaf S F R).obj M) f := fun p q _ _ f _ _ _ T ↦ by
  refine ⟨fun t ↦ ?_, fun s hs ↦ (vanishesAt_constantSheaf_iff (M := M) s _).2
    ((vanishesAt_constantSheaf_iff _ T).1 hs)⟩
  let t' : LocallyConstant (PrimeSpectrum p.ring) M := t
  obtain ⟨p', a, ha, hT, h⟩ := exists_isEtale_const t' T
  exact ⟨p', q, a, 𝟙 q, a ≫ f, (LocallyConstant.const _ (t' T) : LocallyConstant _ M), ha, .id, hT,
    (Category.comp_id _).symm, LocallyConstant.ext h⟩

variable (S F) in
/-- The constant sheaf with values in a projective system of finite modules is a constructible
`ℓ`-adic sheaf, if the `m`-th module is the quotient by `ℓ ^ m` of the next one. -/
theorem isConstructible_comp_constantSheaf {ℓ : ℕ} {M : ℕᵒᵖ ⥤ ModuleCat.{0} R}
    (hM : ∀ m, Finite (M.obj (op m)))
    (h₁ : ∀ m : ℕ, Function.Surjective (M.map (homOfLE m.le_succ).op))
    (h₂ : ∀ (m : ℕ) x, M.map (homOfLE m.le_succ).op x = 0 ↔ ∃ y, (ℓ : R) ^ m • y = x) :
    IsConstructible ℓ (M ⋙ constantSheaf S F R) := fun m ↦ by
  refine ⟨fun p Z _ hZ ↦ ⟨Set.univ, isOpen_univ, by simpa using hZ.1,
    isLocallyConstantOn_constantSheaf (M.obj (op m)) _⟩,
    fun f ↦ isInverseImage_constantSheaf (M.obj (op m)) f, ?_⟩
  simpa only [Functor.comp_obj, Functor.comp_map] using exists_isColimit_constantSheaf S F
    (M.map (homOfLE m.le_succ).op) (n := ℓ ^ m) (h₁ m) (by simpa only [Nat.cast_pow] using h₂ m)

end WebsterWilliamson.Weil
