import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.FamilyComp
import Canon.StatementNotions.WebsterWilliamson.Adic.ExtSystem

/-!
# The sheaves `Ext^j(K, L)` of `ℓ`-adic systems are `ℓ`-adic systems

Let `K` and `L` be complexes of modules over the projective system of the rings `O / ℓ ^ m`. Then
the sheaf `Ext^j(K, L)` is such a module.

## Main results

* `WebsterWilliamson.Adic.isModule_extSystem`
-/

open CategoryTheory DerivedCategory Opposite MonoidalCategory TensorProduct

noncomputable section

namespace WebsterWilliamson.Adic

open QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ}

theorem smul_restricted_eq_zero {R : Type} [CommRing R] {M : Charts.WeilSheaf S F R}
    (hM : ∀ (p : Chart S F) (s : M.obj.obj (op p)), ℓ ^ p.level • s = 0) (X : Chart S F) :
    ℓ ^ X.level • 𝟙 (((extendedRestriction (S.etaleTopology F) R).obj X).obj M) = 0 := by
  have h : ℓ ^ X.level • 𝟙 ((yoneda.obj X ⋙ ModuleCat.free R) ⊗ M.obj) = 0 := by
    refine NatTrans.ext (funext fun q ↦ ModuleCat.hom_ext (LinearMap.ext fun t ↦ ?_))
    change ℓ ^ X.level • (t : ((q.unop ⟶ X) →₀ R) ⊗[R] M.obj.obj q) = 0
    rcases isEmpty_or_nonempty (q.unop ⟶ X) with hq | ⟨⟨f⟩⟩
    · have : Subsingleton (((q.unop ⟶ X) →₀ R) ⊗[R] M.obj.obj q) := inferInstance
      exact this.elim _ _
    · obtain ⟨n, hn⟩ : ℓ ^ q.unop.level ∣ ℓ ^ X.level := pow_dvd_pow _ f.level_le
      exact smul_tensor_eq_zero (fun b ↦ by rw [hn, mul_comm, mul_smul, hM q.unop b, smul_zero]) t
  have h' := congrArg (presheafToSheaf (S.etaleTopology F) (ModuleCat.{0} R)).map h
  rwa [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h'

variable [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}

theorem smul_chartRestriction (X : Chart S F) (V : ModuleSystem S F E) :
    ℓ ^ X.level • 𝟙 (((chartRestriction S F E).obj X).obj V) = 0 := by
  have h := congrArg (toSystem S F (IntegerRing E)).map (smul_restricted_eq_zero (ℓ := ℓ)
    (M := (toSystem S F _).inv.obj V.obj) (isModule_toSystem_iff.1 ((IsModule ℓ).prop_of_iso
      ((toSystem S F (IntegerRing E)).asEquivalence.counitIso.symm.app V.obj) V.property)) X)
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id, Functor.map_zero] at h
  exact ObjectProperty.hom_ext _ h

/-- The sheaf `Ext^j(K, L)` is a module over the projective system of the rings `O / ℓ ^ m`. -/
theorem isModule_extSystem (j : ℤ) (K : (Plus (ModuleSystem S F E))ᵒᵖ)
    (L : Plus (ModuleSystem S F E)) : IsModule ℓ (((extSystem S F E j).obj K).obj L) := by
  refine isModule_toSystem_iff.2 (smul_presheafToSheaf_eq_zero fun X s ↦ ?_)
  let G := (chartRestriction S F E).obj X
  let r : IntegerRing E := (ℓ ^ X.level : ℕ)
  have h : r • 𝟙 G = (0 : IntegerRing E) • 𝟙 G := NatTrans.ext (funext fun V ↦
    (Nat.cast_smul_eq_nsmul _ _ _).trans ((smul_chartRestriction X V).trans (zero_smul _ _).symm))
  have h' : r • 𝟙 G.mapDerivedPlus = 0 := by
    rw [← mapDerivedPlus_id, ← mapDerivedPlus_smul, h, mapDerivedPlus_smul, zero_smul]
  have h₁ : r • 𝟙 (G.mapDerivedPlus.obj K.unop) = 0 := congr_app h' K.unop
  have h₂ (f : G.mapDerivedPlus.obj K.unop ⟶ L⟦j⟧) : ℓ ^ X.level • f = 0 := by
    rw [← Nat.cast_smul_eq_nsmul (IntegerRing E), ← Category.id_comp f, ← Linear.smul_comp, h₁,
      Limits.zero_comp]
  let e := Shrink.linearEquiv (IntegerRing E) (G.mapDerivedPlus.obj K.unop ⟶ L⟦j⟧)
  exact e.injective ((map_nsmul e _ s).trans ((h₂ (e s)).trans (map_zero e).symm))

end WebsterWilliamson.Adic
