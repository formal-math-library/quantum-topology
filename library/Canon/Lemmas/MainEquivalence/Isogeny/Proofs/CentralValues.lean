import Canon.Lemmas.LanglandsSpectral.SL.Proofs.LocalSystemsPerfectReductive
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.LanglandsDatum
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.InvariantClasses
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TensoredImages

/-!
# Values that do not see central local systems

Let a Langlands functor and its left adjoint, one after the other, be the tensor product with a
sheaf `a` on the local systems of the dual group, and let `a` be constant along a family `o` of
local systems.  Then the maps from the vacuum object to the values of the left adjoint at direct
images along `o` depend on global sections alone.  This applies to families in an orbit of the local
systems of a central subgroup, if `a` is invariant under these.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_values_iso_of_constant`: the theorem.
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_values_iso_of_invariant`: orbits.
-/

universe u

open CategoryTheory SSet AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack TensorProduct
  LanglandsStatement LanglandsSpectral SatakeTheory.CoarseFunctor HopfAlgebra Opposite RightComodule

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- Pullback keeps the shifts of the structure sheaf. -/
theorem nonempty_hoPull_shift_unitObject_iso {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
    (f : Z ⟶ Y) (j : ℤ) : Nonempty ((hoPull f).obj ((unitObject Y)⟦j⟧) ≅ (unitObject Z)⟦j⟧) := by
  obtain ⟨_, -⟩ := StableHomotopy.exists_isTriangulated_map (hC := isStableCategory_qcoh Y)
    (hD := isStableCategory_qcoh Z) (preservesSmallColimits_underlyingPullback_field f)
  exact ⟨((hoPull f).commShiftIso j).app _ ≪≫
    (shiftFunctor _ j).mapIso (eqToIso (hoPull_obj_unitObject f))⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}

namespace LanglandsDatum

variable (hGd : IsReductive k Hd) (D : LanglandsDatum X P Pd) {a : SheafClasses D.LS}
  (i : D.e ⋙ StableHomotopy.map (isStableCategory_halfTwisted D.L) (isStableCategory_qcoh D.LS)
    D.c ≅ Tori.tensorClass a) {Z : Prestack k} (hZ : IsPerfectArtinStack Z) {o : Z ⟶ D.LS} {o₁ Γ}
  (adj : hoPull o ⊣ o₁) (adj' : hoPull (toPoint Z) ⊣ Γ) (j : ℤ)

include hGd i hZ adj adj'

/-- **Values at direct images** along a family where the value of the structure sheaf is constant
depend on global sections alone. -/
theorem exists_values_iso_of_constant {b : SheafClasses (point k)}
    (hab : pullbackClass o a = pullbackClass (toPoint Z) b) :
    ∃ Φ, Nonempty (o₁ ⋙ D.e ⋙ coyoneda.obj (op (D.vacuum⟦j⟧)) ≅ Γ ⋙ Φ) := by
  have := hGd.1
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map
    (hC := isStableCategory_halfTwisted D.L) (hD := isStableCategory_qcoh D.LS)
    D.preservesSmallColimits
  let := D.adj.leftAdjointCommShift ℤ
  let U : D.Sheaves := D.unit⟦j⟧
  obtain ⟨l⟩ := nonempty_hoPull_shift_unitObject_iso o j
  obtain ⟨l'⟩ := nonempty_hoPull_shift_unitObject_iso (toPoint Z) j
  obtain ⟨m⟩ := nonempty_comp_tensorClass_comp_coyoneda_iso hZ
    (isPerfectArtinStack_localSystems hGd D.isClassifyingStack) adj a l
  obtain ⟨m'⟩ := nonempty_comp_tensorClass_comp_coyoneda_iso hZ
    (isPerfectArtinStack_pointPrestack k) adj' b l'
  rw [hab] at m
  exact ⟨_, ⟨Functor.isoWhiskerLeft (o₁ ⋙ D.e) (coyoneda.mapIso
    ((D.e.commShiftIso j).app D.unit).op ≪≫ D.adj.compCoyonedaIso.app (op U)) ≪≫
      Functor.isoWhiskerLeft o₁ (Functor.isoWhiskerRight i (coyoneda.obj (op U))) ≪≫ m ≪≫
        m'.symm⟩⟩

/-- **Values at direct images** along an orbit of the local systems of a central subgroup of the
dual group depend on global sections alone, if the value of the structure sheaf is invariant. -/
theorem exists_values_iso_of_invariant [Algebra.FiniteType k Hd] {A C : Type u}
    [CommRing A] [HopfAlgebra k A] [Algebra.FiniteType k A] [CommRing C] [HopfAlgebra k C]
    [Algebra.FiniteType k C] {φ : A →ₐc[k] Hd} {π : Hd →ₐc[k] C} (hφ : Function.Injective φ)
    (h : (isAlgebraCoaction_subgroupCoaction π).IsTorsor (φ : A →ₐ[k] Hd).range)
    (hc : ∀ (R : CommAlgCat.{u} k) (z : HopfAlgebra.Points k C R) (g : HopfAlgebra.Points k Hd R),
      Commute (pointsPrecomp π R z) g)
    {BA BC : Prestack k} {ηA : classifyingPoints k A ⟶ BA.obj}
    {ηC : classifyingPoints k (C ⊗[k] Hd) ⟶ BC.obj} (hA : IsClassifyingStack k A ηA)
    (hC : IsClassifyingStack k (C ⊗[k] Hd) ηC) {q : D.BG ⟶ BA}
    (hq : IsInducedClassifyingMap φ D.η ηA q) {m n : Hd →ₐc[k] C ⊗[k] Hd}
    (hm : ∀ b, m b = π.toCoalgHom.toLinearMap.rTensor Hd (Coalgebra.comul b))
    (hn : ∀ b, n b = 1 ⊗ₜ b) {f g : BC ⟶ D.BG} (hf : IsInducedClassifyingMap m ηC D.η f)
    (hg : IsInducedClassifyingMap n ηC D.η g)
    (hfg : pullbackClass (localSystemsMap X f) a = pullbackClass (localSystemsMap X g) a)
    {p : point k ⟶ D.LS} (ho : InfinityCat.AreNaturallyEquivalentOver (localSystems X BA).proj
      (o ≫ localSystemsMap X q).hom.left (toPoint Z ≫ p ≫ localSystemsMap X q).hom.left) :
    ∃ Φ, Nonempty (o₁ ⋙ D.e ⋙ coyoneda.obj (op (D.vacuum⟦j⟧)) ≅ Γ ⋙ Φ) :=
  D.exists_values_iso_of_constant hGd i hZ adj adj' j (b := pullbackClass p a)
    ((pullbackClass_eq_of_invariant X hφ h hc hA D.isClassifyingStack hC hq hm hn hf hg hfg
      (y := toPoint Z ≫ p) (by rwa [Category.assoc])).trans
        (pullbackClass_pullbackClass _ _ _).symm)

end LanglandsDatum

end SatakeTheory.MainEquivalence
