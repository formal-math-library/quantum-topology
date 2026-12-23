import Canon.Lemmas.Supplements.WebsterWilliamson.AdicQuotients
import Canon.Lemmas.Supplements.WebsterWilliamson.FreeSheaves
import Canon.Lemmas.Supplements.WebsterWilliamson.FreeSystems
import Mathlib.RingTheory.Ideal.Quotient.Index

/-!
# Constructible sheaves of free modules

The free modules over the rings `O / ℓ ^ m` on the sections of constructible sheaves form
constructible sheaves.

## Main result

* `Supplements.WebsterWilliamson.constructibleMembers_of_free`
-/

open CategoryTheory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

theorem exists_exact_comp {A : Type*} [Category* A] [Abelian A] {r : ℕ} {X Y Z : A} (a : X ⟶ Y)
    [IsIso a] {f : Y ⟶ Y} (hf : f = r • 𝟙 Y) {g : Y ⟶ Z} {w : f ≫ g = 0}
    (h : (ShortComplex.mk _ _ w).Exact) : ∃ w, (ShortComplex.mk (r • 𝟙 X) (a ≫ g) w).Exact := by
  subst hf
  have h₁ : a ≫ (r • 𝟙 Y) = (r • 𝟙 X) ≫ a := by simp
  have h₂ : (r • 𝟙 X) ≫ a ≫ g = 0 := by rw [← reassoc_of% h₁, w, comp_zero]
  exact ⟨h₂, (ShortComplex.exact_iff_of_iso (ShortComplex.isoMk (S₁ := .mk _ _ h₂) (S₂ := .mk _ _ w)
    (asIso a) (asIso a) (.refl _) h₁ (Category.comp_id _).symm)).2 h⟩

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

/-- A finitely generated module over the integers of a finite extension of the `ℓ`-adic numbers is
finite, if a power of `ℓ` kills it. -/
theorem finite_of_smul_eq_zero [FiniteDimensional ℚ_[ℓ] E] {M : Type*} [AddCommGroup M]
    [Module (IntegerRing E) M] [Module.Finite (IntegerRing E) M] {m : ℕ}
    (h : ∀ x : M, ℓ ^ m • x = 0) : Finite M := by
  have := finite_quotient_span_pow ℓ (IntegerRing E) m
  have h₀ : Ideal.span {(ℓ : IntegerRing E)} ^ m • (⊤ : Submodule (IntegerRing E) M) = ⊥ := by
    rw [Ideal.span_singleton_pow, eq_bot_iff, Submodule.smul_le]
    intro r hr x _
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.1 hr
    rw [mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, h, smul_zero]
    exact zero_mem _
  have := Submodule.finite_quotient_smul (Ideal.span {(ℓ : IntegerRing E)} ^ m)
    (N := (⊤ : Submodule (IntegerRing E) M)) Module.Finite.fg_top
  exact .of_equiv _ (Submodule.quotEquivOfEqBot _ h₀).toEquiv

/-- Let the members of a Weil system be constructible sheaves. Then the free modules over the rings
`O / ℓ ^ m` on their sections give constructible sheaves. -/
theorem constructibleMembers_of_free [FiniteDimensional ℚ_[ℓ] E]
    {V P : WeilSystem S F (IntegerRing E)} (hV : constructibleMembers S F _ V)
    {η : ∀ m, (V.obj.a.obj m).obj ⋙ freeOn (IntegerRing E) ⟶ (P.obj.a.obj m).obj}
    (hη : ∀ m, (lisseEtaleTopology S F).W (η m)) {W : Adic.ModuleSystem S F E} {q : P ⟶ W.obj}
    [Epi q] {w : (scaledSystemMap S F _ ℓ).app P ≫ q = 0} (h : (ShortComplex.mk _ _ w).Exact) :
    constructibleMembers S F _ W.obj := fun m ↦ by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  let K := (member m).obj V
  let L := (member m).obj W.obj
  let ζ : K.obj ⋙ freeOn (IntegerRing E) ⟶ L.obj := η m ≫ ((member m).map q).hom
  have hζ (P : GeometricPoint S F) : Epi (stalkComparison (freeOn _) ζ P.toPoint) ∧ ∃ w,
      (ShortComplex.mk (ℓ ^ m.unop • 𝟙 _) (stalkComparison (freeOn _) ζ P.toPoint) w).Exact := by
    let Φ : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} (IntegerRing E)) ⥤ _ :=
      P.toPoint.sheafFiber
    let a := stalkComparison (K := K) (L := (member m).obj _) (freeOn _) (η m) P.toPoint
    have : IsIso a := IsIso.comp_isIso' (NatIso.inv_app_isIso _ _)
      (P.toPoint.W_isInvertedBy_presheafFiber _ (hη m))
    have e : stalkComparison (freeOn _) ζ P.toPoint = a ≫ (member m ⋙ Φ).map q :=
      (congrArg (_ ≫ ·) (P.toPoint.presheafFiber.map_comp _ _)).trans (Category.assoc _ _ _).symm
    rw [e]
    exact ⟨inferInstance, exists_exact_comp a ((Φ.map_nsmul ..).trans (congrArg _ (Φ.map_id _)))
      (h.map (member m ⋙ Φ))⟩
  have hL : ℓ ^ m.unop • 𝟙 L = 0 := W.property m.unop
  have hK (P : GeometricPoint S F) (h : Finite (P.toPoint.sheafFiber.obj K : ModuleCat.{0} _)) :
      Finite (P.toPoint.sheafFiber.obj L : ModuleCat.{0} _) := by
    have hP := (hζ P).1
    have : Module.Finite (IntegerRing E) ((freeOn _).obj (P.toPoint.sheafFiber.obj K)) :=
      inferInstanceAs (Module.Finite (IntegerRing E)
        ((P.toPoint.sheafFiber.obj K : ModuleCat.{0} (IntegerRing E)) →₀ IntegerRing E))
    have : Module.Finite (IntegerRing E) (P.toPoint.sheafFiber.obj L : ModuleCat.{0} _) :=
      .of_surjective (stalkComparison (freeOn _) ζ P.toPoint).hom
        ((ModuleCat.epi_iff_surjective _).1 hP)
    have h₀ : ℓ ^ m.unop • 𝟙 (P.toPoint.sheafFiber.obj L) = 0 := by
      rw [← P.toPoint.sheafFiber.map_id, ← Functor.map_nsmul, hL, Functor.map_zero]
    exact finite_of_smul_eq_zero (E := E) fun x ↦ congr($h₀ x)
  refine ⟨isCartesian_of_comp hζ (hV m).1, fun p Z hZ hZ' ↦ ?_⟩
  obtain ⟨U, hU, hU', h⟩ := (hV m).2 p Z hZ hZ'
  exact ⟨U, hU, hU', isConstantOver_of_comp hζ hL h hK⟩

end Supplements.WebsterWilliamson
