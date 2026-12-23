import Canon.Lemmas.DerivedGeometry.AffineOpenPoints
import Canon.Lemmas.MainEquivalence.Connected.OpenIrreducible
import Canon.Lemmas.MainEquivalence.ConstantRank.Proofs.UnitPoints
import Canon.Lemmas.MainEquivalence.Slice.LineCoordinates
import Canon.Lemmas.MainEquivalence.Slice.Proofs.SliceUnits
import Canon.Lemmas.MainEquivalence.Slice.SmoothFamily

/-!
# Curves of irreducible members of slice families

A slice family over an open set of the line has a member `ρ` over the smooth curve where the
parameter is invertible. All members of `ρ` are irreducible. If the left adjoint of the Langlands
functor is fully faithful at the reducible members then, up to torsion, it is bijective on the maps
from the structure sheaf to the functions on `ρ`.

## Main results

* `ClassicalLanglands.LocalSystemPoint.isIrreducible_of_closedPoints`: a family is irreducible if
  its members over the ground field are.
* `SatakeTheory.MainEquivalence.exists_curve_of_sliceFamily`: the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet InfinityCat DerivedGeometry LanglandsStatement
  LanglandsTheory ClassicalLanglands HopfAlgebra LanglandsSpectral DerivedGeometry.Prestack
  MainEquivalence SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (HasFiniteCharts)
open scoped Polynomial

/-- A family of finite type is irreducible if its members over the ground field are. -/
theorem ClassicalLanglands.LocalSystemPoint.isIrreducible_of_closedPoints {k : Type u} [Field k]
    [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
    [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {A : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k)))}
    [Algebra.FiniteType k A.toBunPoint.algebra]
    (h : ∀ B : LocalSystemPoint X ((Spec (.of H)).asOver (Spec (.of k))),
      IsClosedPoint B → Nonempty (A ⟶ B) → B.IsIrreducible) : A.IsIrreducible := by
  obtain ⟨U, hU⟩ := exists_opens_isIrreducible hH A
  refine (hU A (𝟙 A)).1 fun p => ?_
  obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p.asIdeal p.2.ne_top
  obtain ⟨B, b, hb, hbM, hB⟩ := exists_hom_of_isMaximal M
  have hB' : IsField B.toBunPoint.algebra :=
    (RingEquiv.ofBijective _ hB).symm.toMulEquiv.isField (Field.toIsField k)
  have := hB'.isDomain
  refine Specializes.mem_open ((PrimeSpectrum.le_iff_specializes _ _).1 ?_) U.2
    ((hU B b).2 hB' (h B hB ⟨b⟩) ⊥)
  intro x (hx : x ∈ p.asIdeal)
  change b.toBunHom.map.hom x = 0
  by_contra h₀
  obtain ⟨y, hy⟩ := hB'.mul_inv_cancel h₀
  obtain ⟨y, rfl⟩ := hb y
  exact hM.ne_top ((Ideal.eq_top_iff_one M).2 ((Submodule.sub_mem_iff_right M
    (M.mul_mem_right y (hpM hx))).1 (hbM (x * y - 1) (by
      rw [map_sub, map_mul, hy, map_one, sub_self]))))

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)]
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hG : HopfAlgebra.IsReductive k H) {P : HopfAlgebra.BorelTorus k H Λ}
  (hGd : HopfAlgebra.IsReductive k Hd) {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L) (hS : IsSatakeMap P Pd η S)
  {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
  {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
  (hc : SSet.PreservesSmallColimits.{u} c) (hc' : HasLanglandsLaws η S coeff c)
  {e : StableHomotopy (isStableCategory_qcoh (localSystems X BG)) ⥤
    StableHomotopy (isStableCategory_halfTwisted L)}
  (adj : e ⊣ StableHomotopy.map (isStableCategory_halfTwisted L)
    (isStableCategory_qcoh (localSystems X BG)) c)
  {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
    (localSystems X BG).obj}

include hG hGd hη hL hS hc hc' adj

set_option maxHeartbeats 1600000 in
/-- **A curve of irreducible members** of a slice family, to whose functions the left adjoint of the
Langlands functor is bijective up to torsion. -/
theorem exists_curve_of_sliceFamily (hf : IsLocalSystemDictionary η f) {p : k[X]}
    (hp : p.eval 0 ≠ 0) (Y : SliceFamily Hd X (algebraMap k[X] (Localization.Away p) .X))
    (h : ∀ ρ (m : Y.family ⟶ ρ), IsField ρ.toBunPoint.algebra →
      m.toBunHom.map.hom (Y.param (algebraMap k[X] _ .X)) = 0 → HasUnitAt e f ρ) {b₀ : ℤ}
    (hb₀ : ∀ E, connectiveHo (localSystems X BG) E → (halfTwistedTStructure hG L).le b₀ (e.obj E))
    (hF : ∀ {N : StableHomotopy (isStableCategory_halfTwisted L)}
      (α : Localization.Away p →+* End N)
      (β : Localization.Away p →ₐ[k] End ((ofHalfTwisted L).obj N)),
        (∀ a, β a = (ofHalfTwisted L).map (α a)) → HasNoCodirection η S β → HasFiniteCharts β →
          ∀ i : ℤ, ∃ s : Finset ((e.obj (hoObj (structureSheaf (localSystems X BG))))⟦i⟧ ⟶ N),
            AddSubgroup.closure {g | ∃ f ∈ s, ∃ a, g = f ≫ α a} = ⊤) :
    ∃ (ρ : _) (l : Y.family ⟶ ρ), IsDedekindDomain ρ.toBunPoint.algebra ∧
      Algebra.FiniteType k ρ.toBunPoint.algebra ∧ ρ.IsIrreducible ∧
      IsUnit (l.toBunHom.map.hom (Y.param (algebraMap k[X] _ .X))) ∧
      (∃ δ : Derivation k ρ.toBunPoint.algebra ρ.toBunPoint.algebra,
        δ (l.toBunHom.map.hom (Y.param (algebraMap k[X] _ .X))) = 1) ∧
      ∀ {Q} (_ : CoarseFunctor.hoPull (localSystemMap f ρ) ⊣ Q), IsBijectiveUpToTorsion e
        (hoObj (structureSheaf (localSystems X BG))) Q (CoarseFunctor.unitObject _) := by
  have hp₀ : p ≠ 0 := fun h => hp (by rw [h, Polynomial.eval_zero])
  let R := Localization.Away p
  let s : R := algebraMap k[X] R .X
  have h₁ : Submonoid.powers p ≤ nonZeroDivisors k[X] :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hp₀
  have : IsDomain R := IsLocalization.isDomain_localization h₁
  have hs : s ≠ 0 := fun h => Polynomial.X_ne_zero (R := k)
    (IsLocalization.injective R h₁ (h.trans (map_zero _).symm))
  have : Algebra.Smooth k R := by
    have : Algebra.Smooth k k[X] := { }
    have : Algebra.Smooth k[X] R := .of_isLocalization_Away p
    exact .comp k k[X] R
  have := Y.smooth hp₀
  -- the origin
  let ev : R →+* k := IsLocalization.Away.lift (S := R) (g := Polynomial.evalRingHom (0 : k)) p
    (isUnit_iff_ne_zero.2 hp)
  have hev (q : k[X]) : ev (algebraMap k[X] R q) = q.eval 0 := IsLocalization.Away.lift_eq _ _ _
  have hev' : Function.Surjective ev := fun c =>
    ⟨algebraMap k[X] R (.C c), by rw [hev, Polynomial.eval_C]⟩
  let x₀ : DiscretePoint (Prestack.Spec (discreteVertex (CommAlgCat.of k R))).proj :=
    ⟨Spec.identityPoint _, CommAlgCat.of k R, Spec.proj_identityPoint _⟩
  obtain ⟨ρ, l, hρ, hQ⟩ := exists_isBijectiveUpToTorsion hG hGd hη hL hS hc hc' adj (x₀ := x₀)
    (AffineOpenPoints.isStronglyInitial_identityPoint _) Y hf hs
    (RingHom.ker_isMaximal_of_surjective ev hev') (show ev s = 0 by rw [hev, Polynomial.eval_X])
    hb₀ hF h
  let := (l.toBunHom.map.hom.comp Y.param).toRingHom.toAlgebra
  have : IsScalarTower k R ρ.toBunPoint.algebra :=
    .of_algebraMap_eq' (l.toBunHom.map.hom.comp Y.param).comp_algebraMap.symm
  obtain ⟨hD, hT, δ, hδ⟩ := exists_derivation_of_isLocalization (B := ρ.toBunPoint.algebra) hp₀
  have hu : IsUnit (l.toBunHom.map.hom (Y.param s)) :=
    IsLocalization.Away.algebraMap_isUnit (S := ρ.toBunPoint.algebra) s
  refine ⟨ρ, l, hD, hT, LocalSystemPoint.isIrreducible_of_closedPoints hGd fun B hB ⟨b⟩ =>
    Y.isIrreducible (l ≫ b) hB ?_, hu, ⟨δ, hδ⟩, hQ⟩
  have : Nontrivial B.toBunPoint.algebra := hB.1.nontrivial
  exact (hu.map b.toBunHom.map.hom).ne_zero

end SatakeTheory.MainEquivalence
