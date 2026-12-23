import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RankInputs
import Canon.Lemmas.MainEquivalence.Centre.Proofs.GivenValues
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.VacuumMaps
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.Isogeny.DeterminantLines
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.TrivialKernel
import Canon.Lemmas.MainEquivalence.Torus.Isogeny
import Canon.Lemmas.MainEquivalence.Torus.Proofs.InvertibleUnits
import Canon.Lemmas.MainEquivalence.TypeA.FaithfulClasses
import Canon.Lemmas.MainEquivalence.VacuumUnique.Proofs.Coefficient
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.UnitEndomorphisms

/-!
# Points of finite order of a torus act trivially on its vacuum object

Each point of finite order of a torus lies in the kernel of a power of the torus.  Vacuum
coefficients are compatible with isogenies, so the vacuum object has a nonzero map to its inverse
image along this power, on which the kernel acts trivially.  As the endomorphisms of the vacuum
object are invertible or zero, the kernel acts trivially on it, too.

## Main results

* `SatakeTheory.MainEquivalence.exists_comp_kernelInclusion_eq`: points of finite order.
* `SatakeTheory.MainEquivalence.LanglandsDatum.isIso_unit_of_injective`: the left adjoints of the
  Langlands functors of a torus are fully faithful.
* `SatakeTheory.MainEquivalence.LanglandsDatum.pointAction_app_vacuum`: the action of points of finite
  order.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra LanglandsStatement MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry LanglandsSpectral SatakeTheory.CoarseFunctor
  LanglandsTheory.BunPicard
open scoped MonObj
open _root_.MainEquivalence (IsIsogeny)

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H Λ : Type u} [CommRing H]
  [HopfAlgebra k H] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}

omit [CharZero k] in
/-- The inclusion of the kernel of an isogeny goes through the torus. -/
theorem kernelInclusion_eq (f : Λ →+ Λ) : kernelInclusion P f =
    isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)) ≫
      isogenyHom P.torus := by
  let r : AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k (Λ ⧸ f.range) :=
    AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' f.range)
  have h : (_root_.MainEquivalence.IsIsogeny.kernelHom P f : H →ₐ[k] _) =
      r.comp (P.torus : H →ₐ[k] AddMonoidAlgebra k Λ) := AlgHom.ext fun _ => rfl
  exact (congrArg algHomEquivSpec h).trans (algHomEquivSpec_comp _ _)

omit [CharZero k] in
/-- **Each point of finite order of a torus** lies in the kernel of a power. -/
theorem exists_comp_kernelInclusion_eq (hP : Function.Injective P.torus) {n : ℕ}
    {t : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k H} (ht : t ^ n = 1) :
    ∃ z, z ≫ kernelInclusion P (zsmulAddGroupHom (n : ℤ)) = t := by
  let e : H ≃ₐc[k] AddMonoidAlgebra k Λ := .ofBijective P.torus ⟨hP, P.torus_surjective⟩
  let α : hopfGroup k H ⟶ hopfGroup k (AddMonoidAlgebra k Λ) :=
    isogenyHom (e.symm : AddMonoidAlgebra k Λ →ₐc[k] H)
  let β : hopfGroup k (AddMonoidAlgebra k Λ) ⟶ hopfGroup k H := isogenyHom P.torus
  have hαβ : α ≫ β = 𝟙 _ := by
    refine (algHomEquivSpec_comp _ _).symm.trans ((congrArg _ (AlgHom.ext fun a => ?_)).trans
      algHomEquivSpec_id)
    exact e.symm_apply_apply a
  let c : Λ →+ Additive kˣ := AddMonoidHom.mk' (fun x => .ofMul (pointCharacter x (t ≫ α)))
    fun x y => by rw [pointCharacter_add]; rfl
  have hc : (zsmulAddGroupHom (n : ℤ)).range ≤ c.ker := by
    rintro _ ⟨x, rfl⟩
    have : IsMonHom α := BorelTorus.isMonHom_algHomEquivSpec _
    have h : (t ≫ α) ^ n = 1 := by rw [← MonObj.pow_comp, ht, MonObj.one_comp]
    change c ((n : ℤ) • x) = 0
    rw [map_zsmul, natCast_zsmul]
    exact congrArg Additive.ofMul ((map_pow (pointCharacter x) _ n).symm.trans
      ((congrArg _ h).trans (map_one _)))
  obtain ⟨z, hz⟩ := exists_pointCharacter_eq (k := k) (A := Λ ⧸ (zsmulAddGroupHom (n : ℤ)).range)
    (AddMonoidHom.toMultiplicativeLeft (QuotientAddGroup.lift _ c hc))
  have h : z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k (QuotientAddGroup.mk' _)) = t ≫ α :=
    eq_of_pointCharacter_eq fun χ => (pointCharacter_comp _ _ _).trans (hz _)
  have h' := congrArg (· ≫ β) h
  simp only [Category.assoc, hαβ, Category.comp_id] at h'
  exact ⟨z, (congrArg (z ≫ ·) (kernelInclusion_eq _)).trans h'⟩

variable [Algebra.FiniteType k H] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- The endomorphisms of the structure sheaf of the local systems of a torus are invertible or
zero. -/
theorem LanglandsDatum.isIso_of_ne_zero (D : LanglandsDatum X P Pd)
    (hPd : Function.Injective Pd.torus) {c : D.unit ⟶ D.unit} (hc : c ≠ 0) : IsIso c := by
  let e : Hd ≃ₐc[k] AddMonoidAlgebra k (Module.Dual ℤ Λ) :=
    .ofBijective Pd.torus ⟨hPd, Pd.torus_surjective⟩
  exact (Tori.exists_generators_unitSheaf X D.isClassifyingStack (e.trans
    (AddMonoidAlgebra.domCongrBialgEquiv k k (Module.finBasis ℤ _).equivFun.toAddEquiv))
    (LanglandsSpectral.hoPullback_obj_unitSheaf _)).2.1 c hc

/-- The structure sheaf of the stack of local systems is not zero. -/
theorem LanglandsDatum.nontrivial_end_unit (D : LanglandsDatum X P Pd) :
    Nontrivial (D.unit ⟶ D.unit) := by
  obtain ⟨-, w, -⟩ := LanglandsTheory.exists_trivialLocalSystem X D.η
  refine not_subsingleton_iff_nontrivial.1 fun h => not_isZero_unitObject_point (k := k) ?_
  have := RK1.additive_hoPullback w
  have h₀ := (hoPull w).map_isZero ((Limits.IsZero.iff_id_eq_zero D.unit).2 (Subsingleton.elim _ _))
  exact h₀.of_iso (eqToIso (hoPull_obj_unitObject w).symm)

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]

/-- The vacuum object corepresents the vacuum coefficient. -/
theorem LanglandsDatum.nonempty_coeff_equiv (hG : IsReductive k H) (hGd : IsReductive k Hd)
    (D : LanglandsDatum X P Pd) (N : D.Crystals) :
    Nonempty ((unitObject (Prestack.point k) ⟶ (StableHomotopy.map
      (isStableCategory_halfTwisted D.L) (Prestack.isStableCategory_qcoh _) D.coeff).obj N) ≃
        (D.vacuum ⟶ N)) := by
  obtain ⟨E⟩ := D.nonempty_coeff_linearEquiv hG hGd N 0 0
  let C := StableHomotopy.map (isStableCategory_halfTwisted D.L)
    (Prestack.isStableCategory_qcoh _) D.coeff
  let a : C.obj N ≅ (C.obj (N⟦(0 : ℤ)⟧))⟦(0 : ℤ)⟧ :=
    C.mapIso ((shiftFunctorZero _ ℤ).symm.app N) ≪≫ (shiftFunctorZero _ ℤ).symm.app _
  exact ⟨a.homToEquiv.trans (E.toEquiv.trans
    ((shiftFunctorZero' _ ((0 : ℤ) + 0) (add_zero 0)).app N).homToEquiv)⟩

/-- **The left adjoint of a Langlands functor of a torus is fully faithful.** -/
theorem LanglandsDatum.isIso_unit_of_injective [Algebra.FiniteType k Hd] (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) (hP : Function.Injective P.torus)
    (D : LanglandsDatum X P Pd) : IsIso D.adj.unit :=
  hasInvertibleUnits_of_simpleRoots_eq_empty hG hGd hdual (Set.subset_eq_empty
    (P.simpleRoots_subset.trans P.positiveRoots_subset) (BorelTorus.roots_eq_empty_of_injective hP))
    D.θ D.BG D.η D.L D.S D.coeff D.c D.isLocallyFreeOfRank D.nonempty_iso D.isClassifyingStack
    D.isDetLine D.isSatakeMap D.isVacuumCoefficient D.preservesSmallColimits D.hasLanglandsLaws
    D.e D.adj

/-- **Points of finite order of a torus act trivially** on its vacuum object. -/
theorem LanglandsDatum.pointAction_app_vacuum [Algebra.FiniteType k Hd] (hG : IsReductive k H)
    (hGd : IsReductive k Hd) (hdual : P.IsDual Pd) (hP : Function.Injective P.torus)
    (D : LanglandsDatum X P Pd) {F : Over (Spec (CommRingCat.of k))} [GrpObj F]
    [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)] {j : F ⟶ hopfGroup k H} [IsMonHom j]
    (hj : SchemeTorsor.IsCentralPoint j) (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F) :
    (D.pointAction hj z).app D.vacuum = 𝟙 _ := by
  have := D.isIso_unit_of_injective hG hGd hdual hP
  have he := D.adj.fullyFaithfulLOfIsIsoUnit
  -- a power of the torus
  obtain ⟨φ, hφ⟩ := _root_.MainEquivalence.exists_isIsogeny_zsmul hP
    (Int.natCast_ne_zero.2 (Nat.card_pos (α := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)).ne')
  obtain ⟨w, hw⟩ := exists_comp_kernelInclusion_eq hP (t := z ≫ j)
    (by rw [← MonObj.pow_comp, pow_card_eq_one', MonObj.one_comp])
  obtain ⟨e⟩ := nonempty_iso_pullback_isogeny (X := X) hG hG hφ D.isDetLine D.isDetLine
  obtain ⟨i⟩ := StableHomotopy.nonempty_iso (hC := isStableCategory_halfTwisted D.L)
    (hD := Prestack.isStableCategory_qcoh _)
    (_root_.MainEquivalence.VacuumUnique.areNaturallyEquivalent_pullback_coefficient hG hG hφ e
      D.isVacuumCoefficient D.isVacuumCoefficient)
  -- a map from the vacuum object to its inverse image
  let N := (pullHalfTwisted (bunStackMap X (isogenyHom φ)) e).obj D.vacuum
  have : Nontrivial (D.vacuum ⟶ N) := by
    obtain ⟨E₁⟩ := D.nonempty_coeff_equiv hG hGd N
    obtain ⟨E₂⟩ := D.nonempty_coeff_equiv hG hGd D.vacuum
    have := D.nontrivial_end_unit
    exact (he.homEquiv.trans
      (E₂.symm.trans ((i.app D.vacuum).symm.homToEquiv.trans E₁))).symm.nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : D.vacuum ⟶ N)
  have hjK := isCentralPoint_kernelInclusion hG hφ
  have hz : (D.pointAction hj z).app D.vacuum ≫ v = v := by
    rw [show D.pointAction hj z = D.pointAction hjK w from
      congrArg (crystalCentre D.L) (Subtype.ext (bunCentre_eq_of_comp_eq hj hjK hw.symm))]
    exact ((D.pointAction hjK w).naturality v).symm.trans ((congrArg (v ≫ ·)
      (centralAction_app_pullHalfTwisted hG hG hφ hjK _ e w D.vacuum)).trans (Category.comp_id v))
  -- the endomorphisms of the vacuum object are invertible or zero
  by_contra h
  have := he.full
  obtain ⟨c, hc⟩ := he.map_surjective ((D.pointAction hj z).app D.vacuum - 𝟙 _)
  have hPd := hdual.injective_torus (BorelTorus.roots_eq_empty_of_injective hP) hGd
  have : IsIso c := D.isIso_of_ne_zero hPd fun h' => h (sub_eq_zero.1
    (hc.symm.trans ((congrArg D.e.map h').trans (D.e.map_zero _ _))))
  refine hv ((cancel_epi (D.e.map c)).1 ?_)
  rw [hc, Preadditive.sub_comp, hz, Category.id_comp, sub_self, Limits.comp_zero]

end SatakeTheory.MainEquivalence
