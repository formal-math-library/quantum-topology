import Canon.Lemmas.Subfactor.EvenBimodule
import Canon.Lemmas.Subfactor.HilbertEven.Algebra
import Canon.Lemmas.Subfactor.HilbertEven.Comparison

/-!
# The even part by Hilbert spaces and by algebraic bimodules

Let `N ≤ M` be factors of type II₁ of finite index. The bounded vectors of the bimodules of Hilbert
spaces that `L²(M)` generates over `N` are the algebraic bimodules over `N` that `M` generates, and
the scalar products correspond to the inner products with values in `N`. So the even part of the
subfactor, which the library defines by algebraic bimodules, is the category of the bimodules of
Hilbert spaces, also as a category with adjoints, and the algebra `M` in it is the algebra `L²(M)`.

## Main results

* `Subfactor.isTensorEquivalent_hilbertEvenPart`: the two even parts are tensor equivalent.
* `Subfactor.nonempty_unitaryMonoidalEquivalence_iff`: a category has a unitary monoidal equivalence
  onto the even part exactly when it has one with the category of the bimodules of Hilbert spaces.
* `Subfactor.exists_unitaryMonoidalEquivalence_iff`: the same for equivalences that take a given
  algebra to `M` and to `L²(M)`.
-/

universe u v₁ u₁

open CategoryTheory MonoidalCategory TensorCat VonNeumannAlgebra

noncomputable section

namespace Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H}

section Algebraic

open VonNeumannAlgebra.Bimodule

variable {R : Type u} [Ring R] [Algebra ℂ R] {N₀ : Subalgebra ℂ R}
  (e : N₀ ≃ₐ[ℂ] N.toStarSubalgebra) (f : R ≃ₐ[ℂ] M.toStarSubalgebra) {hNM : N ≤ M}
  (hef : ∀ x : N₀, f x = Bimodule.inclusion hNM (e x)) (hM : M.IsIIOneFactor)
  (hfin : jonesIndex N M ≠ ⊤) (S : StandardForm N) (T : StandardForm M)

include f hef hM hfin

/-- The algebraic bimodule `M` over `N` is that of the bounded vectors of `L²(M)`, for algebras that
are isomorphic to `N` and `M`. -/
theorem exists_model_standardOver : ∃ (ι : S.space →L[ℂ] T.space)
    (m : Model e.toAlgHom e.toAlgHom S (inclusionBimodule N₀).toModuleCat (standardOver hNM S T)),
      (∀ v, ‖ι v‖ = ‖v‖) ∧
        ∀ x : R, (m.vec (inclusionBimodule.equiv N₀ x)).1 = T.rep (f x) ∘L ι := by
  obtain ⟨ι, m, hn, -, hι⟩ := Model.exists_pullRight (f.toAlgHom.comp N₀.val) e.toAlgHom hM hNM hfin
    S T ((inclusionBimodule.equiv N₀).symm.trans f.toAddEquiv) fun a b v => by
      refine (congrArg f (inclusionBimodule.equiv_symm_smul _ a (.op b) v)).trans ?_
      rw [map_mul, map_mul]
      exact congrArg _ (hef b)
  exact ⟨ι, ⟨m.vec, fun a b v => (m.vec_smul a b v).trans
    (congrArg (fun t => T.rep t ∘L (m.vec v).1 ∘L S.rep (e b)) (hef a)), m.exists_frame⟩, hn,
    fun x => hι _⟩

/-- The bounded vectors of the bimodules of Hilbert spaces that `L²(M)` generates are a unitary
monoidal equivalence onto the even bimodules with their inner products, for algebras that are
isomorphic to `N` and `M`. It takes the algebra `L²(M)` to the algebra `M`. -/
theorem exists_isUnitaryBimodEquivalence_hilbertEvenPart [StarRing N₀]
    (he : ∀ a, e (star a) = star (e a)) :
    ∃ (L : HilbertEvenPart hNM S T ⥤ (IsEvenBimodule N₀).FullSubcategory) (_ : L.Monoidal)
      (φ : ∀ X, BimodPairing (L.obj X).obj.toModuleCat)
      (a : MonObj (HilbertEvenPart.generator hNM S T)), IsUnitaryBimodEquivalence L φ ∧
        IsStandardAlgebra hNM S T a ∧
          Nonempty (L.mapMon.obj (@Mon.mk _ _ _ _ a) ≅ EvenBimod.algebra N₀) := by
  obtain ⟨ι, m, hn, hι⟩ := exists_model_standardOver e f hef hM hfin S T
  have hG : IsFramed S (standardOver hNM S T) := m.exists_frame
  have i : inclusionBimodule N₀ ≅ (vecFunctor S e).obj ⟨_, hG⟩ := m.isoOf (vecModel e ⟨_, hG⟩)
  obtain ⟨h₁, h₂, h₃⟩ := essImage_generatedVec e hG
  have hQ := prop_generatedVec e hG ((IsEvenBimodule N₀).prop_of_iso i
    (isEvenBimodule_inclusionBimodule N₀))
  obtain ⟨a, ha⟩ := exists_isStandardAlgebra e f hG m hn hι hQ
  exact ⟨_, _, _, a, isUnitaryBimodEquivalence_lift e hG he hQ
    fun V hV => hV _ h₁ h₂ h₃ ⟨⟨_, summandOfPowers_self _⟩, ⟨i.symm⟩⟩, ha⟩

end Algebraic

variable (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M) (hfin : jonesIndex N M ≠ ⊤)
  (S : StandardForm N) (T : StandardForm M)

/-- **The bounded vectors are a unitary monoidal equivalence** of the bimodules of Hilbert spaces
that `L²(M)` generates over `N` onto the even part of the subfactor. It takes the algebra `L²(M)` to
the algebra `M`. -/
theorem exists_unitaryMonoidalEquivalence_hilbertEvenPart :
    ∃ (E : EvenPart.UnitaryMonoidalEquivalence (HilbertEvenPart hNM S T) N M hN hM hNM hfin)
      (a : MonObj (HilbertEvenPart.generator hNM S T)), IsStandardAlgebra hNM S T a ∧
        Nonempty (E.functor.mapMon.obj (@Mon.mk _ _ _ _ a) ≅
          EvenPart.algebra N M hN hM hNM hfin) := by
  let _ := comapStarRing N M
  let e : Subalgebra.comap M.toSubalgebra.val N.toSubalgebra ≃ₐ[ℂ] N.toStarSubalgebra :=
    { toFun := fun a => ⟨a.1.1, a.2⟩
      invFun := fun b => ⟨⟨b.1, hNM b.2⟩, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  obtain ⟨L, hL, φ, a, h, ha⟩ := exists_isUnitaryBimodEquivalence_hilbertEvenPart e
    (AlgEquiv.refl : M.toSubalgebra ≃ₐ[ℂ] M.toSubalgebra) (hNM := hNM) (fun _ => rfl) hM hfin S T
    fun _ => rfl
  exact ⟨{ functor := L, monoidal := hL, form := φ, isUnitaryBimodEquivalence := h }, a, ha⟩

/-- **The even part is the tensor category of the bimodules of Hilbert spaces** that `L²(M)`
generates over `N`. -/
theorem isTensorEquivalent_hilbertEvenPart :
    IsTensorEquivalent ℂ (HilbertEvenPart hNM S T) (EvenPart N M hN hM hNM hfin) := by
  obtain ⟨E, -⟩ := exists_unitaryMonoidalEquivalence_hilbertEvenPart hN hM hNM hfin S T
  exact ⟨E.functor, E.monoidal, E.isUnitaryBimodEquivalence.1, E.isUnitaryBimodEquivalence.2.1⟩

variable {U : Type u₁} [Category.{v₁} U] [Preadditive U] [Linear ℂ U] [MonoidalCategory U]
  [DaggerCategory U]

/-- **Unitary monoidal equivalences onto the even part** of a subfactor are those with the category
of the bimodules of Hilbert spaces that `L²(M)` generates over `N`. -/
theorem nonempty_unitaryMonoidalEquivalence_iff :
    Nonempty (EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin) ↔
      ∃ (F : U ⥤ HilbertEvenPart hNM S T) (_ : F.Monoidal), IsUnitaryMonoidalEquivalence F := by
  obtain ⟨E, -⟩ := exists_unitaryMonoidalEquivalence_hilbertEvenPart hN hM hNM hfin S T
  refine ⟨fun ⟨L⟩ => ?_, fun ⟨F, _, hF⟩ => ⟨E.compLeft F hF⟩⟩
  obtain ⟨F, hF, h, -⟩ := L.exists_comparison E
  exact ⟨F, hF, h⟩

/-- **Unitary monoidal equivalences that take an algebra `m` to the algebra `M`** of the even part
are those with the bimodules of Hilbert spaces that take `m` to the algebra `L²(M)`. -/
theorem exists_unitaryMonoidalEquivalence_iff (m : Mon U) :
    (∃ L : EvenPart.UnitaryMonoidalEquivalence U N M hN hM hNM hfin,
      Nonempty (L.functor.mapMon.obj m ≅ EvenPart.algebra N M hN hM hNM hfin)) ↔
    ∃ (F : U ⥤ HilbertEvenPart hNM S T) (_ : F.Monoidal)
      (a : MonObj (HilbertEvenPart.generator hNM S T)), IsUnitaryMonoidalEquivalence F ∧
        IsStandardAlgebra hNM S T a ∧ Nonempty (F.mapMon.obj m ≅ @Mon.mk _ _ _ _ a) := by
  obtain ⟨L₀, a₀, h1, ⟨i⟩⟩ := exists_unitaryMonoidalEquivalence_hilbertEvenPart hN hM hNM hfin S T
  constructor
  · rintro ⟨L, ⟨j⟩⟩
    obtain ⟨F, hF, h2, h3⟩ := L.exists_comparison L₀
    exact ⟨F, hF, a₀, h2, h1, h3 m _ ⟨j ≪≫ i.symm⟩⟩
  · rintro ⟨F, hF, a, h2, h3, ⟨j⟩⟩
    obtain ⟨k⟩ := h3.nonempty_iso h1
    exact ⟨L₀.compLeft F h2, ⟨(Functor.mapMonCompIso (G := L₀.functor)).app m ≪≫
      L₀.functor.mapMon.mapIso (j ≪≫ k) ≪≫ i⟩⟩

end Subfactor
