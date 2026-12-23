import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CutAtZero
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TorsorFibres

/-!
# The cuts at the points of the line

At a point `c` of the line the cut by `t - c` is bijective on the classes out of the functions with
values in a module with constant direct image to the line whose fibre at `c` is a module in degree
one. The lift of an object on the torsor of the family over the line has such a fibre at the
origin.

## Main results

* `LanglandsSatake.bijective_comp_cut_of_slice`, `LanglandsSatake.bijective_comp_cut_of_fibre`
* `LanglandsSatake.nonempty_shriekPullback_torsorLift_origin_iso`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison SatakePackage.ClassicalLanglands.ProperComparison
  DerivedCategory LanglandsStatement HopfAlgebra

open scoped Polynomial

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] AlgebraicGeometry.zariskiTopologyPoints smooth_line
  smooth_graphAmbient_baseOver smooth_latticeAmbient_baseOver quasiCompact_graphAmbient_baseOver
  MatrixRealisation.smooth_latticeAmbient smooth_graphAmbient smooth_latticeAmbient_jets
  SheafOfModules.hasExt standardDModuleDerived

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]

omit [IsAlgClosed k] [CharZero k] in
/-- The coordinate of the line centred at `c`. -/
theorem exists_lineCoordinate (c : k) :
    ∃ e : MvPolynomial (Fin 1) k ≃ₐ[k] k[X], e (MvPolynomial.X 0) = X - C c :=
  ⟨(MvPolynomial.uniqueAlgEquiv k (Fin 1)).trans (Polynomial.algEquivAevalXAddC (-c)), by
    simp [sub_eq_add_neg]⟩

omit [IsAlgClosed k] [CharZero k] in
/-- The point `c` is the only zero of its coordinate. -/
theorem eq_aeval_of_coordinate_eq_zero (c : k) (φ : k[X] →ₐ[k] k)
    (h : φ (X - C c) = 0) : φ = Polynomial.aeval c :=
  Polynomial.algHom_ext (by simpa [sub_eq_zero, Polynomial.C_eq_algebraMap] using h)

variable {P : HolonomicPreservation.{u + 1} k} (I : HolonomicInputs P) (V : SmoothVariety k)
  [Smooth V.obj.hom] [Smooth (V.obj ⨯ baseOver k k[X]).hom] (c : k)

omit [IsAlgClosed k] [CharZero k] in
/-- The inverse image along a map that is given in another way. -/
private theorem nonempty_shriekPullback_iso_of_heq {S T T' : Over (Spec (CommRingCat.of k))}
    [Smooth S.hom] [QuasiCompact S.hom] [Smooth T.hom] [Smooth T'.hom] {i : S ⟶ T} {i' : S ⟶ T'}
    {K : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T))}
    {K' : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf T'))}
    {L : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf S))}
    (e : (shriekPullback i).obj K ≅ L) (hT : T = T') (hi : HEq i i') (hK : HEq K K') :
    Nonempty ((shriekPullback i').obj K' ≅ L) := by
  subst hT
  obtain rfl := eq_of_heq hi
  obtain rfl := eq_of_heq hK
  exact ⟨e⟩

omit [IsAlgClosed k] [CharZero k] in
/-- A module as a complex on a space that is given in another way. -/
private theorem singleFunctor_obj_heq {T T' : Over (Spec (CommRingCat.of k))} (hT : T = T')
    {K : SheafOfModules.{u} (differentialOperatorSheaf T)}
    {K' : SheafOfModules.{u} (differentialOperatorSheaf T')} (hK : HEq K K') :
    HEq ((singleFunctor _ 0).obj K) ((singleFunctor _ 0).obj K') := by
  subst hT
  obtain rfl := eq_of_heq hK
  rfl

include I in
/-- **The cut at a point of the line**: it is bijective on the classes of a module with constant
direct image whose fibre there, along a map of varieties, is a module in degree one. -/
theorem bijective_comp_cut_of_slice [Smooth (prodVariety V (parameterVariety k k[X])).obj.hom]
    {r : k[X]} (hr : r = X - C c) {i : V ⟶ prodVariety V (parameterVariety k k[X])}
    (hi : i = ObjectProperty.homMk (rationalSlice (R := k[X]) (Polynomial.aeval c) V.obj))
    {K : SheafOfModules.{u}
      (differentialOperatorSheaf (prodVariety V (parameterVariety k k[X])).obj)}
    (hK : IsHolonomicDModule K) {θ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (e : (shriekPullback i.hom).obj ((singleFunctor _ 0).obj K) ≅ (singleFunctor _ (1 : ℤ)).obj θ)
    (hKc : constantObjects I.operations (parameterVariety k k[X])
      ((I.operations.push (prodVarietySnd V (parameterVariety k k[X]))).obj
        ⟨(singleFunctor _ 0).obj K, holonomicComplexes_single _ hK⟩))
    {K' : SheafOfModules.{u} (differentialOperatorSheaf (V.obj ⨯ baseOver k k[X]))}
    (hK' : HEq K K') (m : ℕ) :
    Function.Bijective fun x : Abelian.Ext.{u} (structureModule (V.obj ⨯ baseOver k k[X])) K' m =>
      x.comp (cut (parameterFunction V.obj r) K') rfl := by
  subst hr
  obtain ⟨l, hl⟩ := exists_lineCoordinate c
  let φ : k[X] →ₐ[k] k := Polynomial.aeval c
  have h0 : φ (X - C c) = 0 := by simp [φ]
  have : IsClosedImmersion (toSchemeHom i) := hi ▸ isClosedImmersion_rationalSlice φ _
  exact bijective_comp_cut_of_zeros I l φ (hl ▸ h0)
    (isPullback_prodVariety V (parameterVariety k k[X])) i
    (s := parameterFunction V.obj (X - C c : k[X])) (by rw [hl]; rfl)
    (by subst hi; exact preimage_rationalSlice_basicOpen φ h0 _)
    (by subst hi; exact exists_comp_rationalSlice_eq φ (eq_aeval_of_coordinate_eq_zero c) V) hK e
    hKc (Y := V.obj ⨯ baseOver k k[X]) rfl HEq.rfl hK' m

include I in
/-- The same for the fibre along the map of schemes. -/
theorem bijective_comp_cut_of_fibre {r : k[X]} (hr : r = X - C c)
    {K : SheafOfModules.{u} (differentialOperatorSheaf (V.obj ⨯ baseOver k k[X]))}
    (hK : IsHolonomicDModule K) {θ : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
    (e : (shriekPullback (rationalSlice (R := k[X]) (Polynomial.aeval c) V.obj)).obj
      ((singleFunctor _ 0).obj K) ≅ (singleFunctor _ (1 : ℤ)).obj θ)
    (hKc : haveI : Smooth (prodVariety V (parameterVariety k k[X])).obj.hom :=
        ‹Smooth (V.obj ⨯ baseOver k k[X]).hom›
      constantObjects I.operations (parameterVariety k k[X])
      ((I.operations.push (prodVarietySnd V (parameterVariety k k[X]))).obj
        ⟨(singleFunctor (SheafOfModules.{u}
            (differentialOperatorSheaf (prodVariety V (parameterVariety k k[X])).obj)) 0).obj K,
          holonomicComplexes_single _ hK⟩))
    (m : ℕ) :
    Function.Bijective fun x : Abelian.Ext.{u} (structureModule (V.obj ⨯ baseOver k k[X])) K m =>
      x.comp (cut (parameterFunction V.obj r) K) rfl := by
  have : Smooth (prodVariety V (parameterVariety k k[X])).obj.hom :=
    ‹Smooth (V.obj ⨯ baseOver k k[X]).hom›
  obtain ⟨e⟩ : Nonempty ((shriekPullback (ObjectProperty.homMk (rationalSlice (R := k[X])
      (Polynomial.aeval c) V.obj) : V ⟶ prodVariety V (parameterVariety k k[X])).hom).obj
        ((singleFunctor (SheafOfModules.{u} (differentialOperatorSheaf
          (prodVariety V (parameterVariety k k[X])).obj)) 0).obj K) ≅
      (singleFunctor _ (1 : ℤ)).obj θ) :=
    nonempty_shriekPullback_iso_of_heq e rfl HEq.rfl
      (by refine singleFunctor_obj_heq ?_ ?_ <;> rfl)
  exact bijective_comp_cut_of_slice I V c hr rfl hK e hKc HEq.rfl m

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] (B : BorelTorus k H Λ) (ρ : MatrixRealisation k H) {N a : ℕ}
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)

include hG in
/-- **The fibre of the lift of an object at the origin** is a module in degree one. -/
theorem nonempty_shriekPullback_torsorLift_origin_iso (A : ρ.SatakeCategory B)
    (hA : HasSatakeLevel ρ B A N) :
    Nonempty ((shriekPullback (rationalSlice (R := k[X]) (Polynomial.aeval (0 : k))
        (graphAmbient ρ a (N + a)))).obj ((singleFunctor _ 0).obj
          ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
              (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))) ≅
      (singleFunctor _ (1 : ℤ)).obj ((graphLift ρ a (N + a)).obj
        ((pushforwardDModule (windowLevelHom ρ N a)).obj (StableSystem.obj A.obj N)))) := by
  suffices ∀ φ : k[X] →ₐ[k] k, φ = Polynomial.aeval (0 : k) →
      Nonempty ((shriekPullback (rationalSlice (R := k[X]) φ
        (graphAmbient ρ a (N + a)))).obj ((singleFunctor _ 0).obj
          ((familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a)
            (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa rfl
              (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N))) ≅
      (singleFunctor _ (1 : ℤ)).obj ((graphLift ρ a (N + a)).obj
        ((pushforwardDModule (windowLevelHom ρ N a)).obj (StableSystem.obj A.obj N))))
    by
      obtain ⟨e⟩ := this _ rfl
      exact nonempty_shriekPullback_iso_of_heq e rfl HEq.rfl
        (by refine singleFunctor_obj_heq ?_ ?_ <;> rfl)
  intro φ hφ
  obtain ⟨hM, -⟩ := hA.2 N le_rfl
  obtain ⟨hM', hV⟩ := hA.2 (N + a) (Nat.le_add_right N a)
  obtain ⟨w⟩ := nonempty_pushforward_windowLevelHom_iso ρ A.obj hA.1 a
  exact nonempty_shriekPullback_familyLift_iso (R := k[X]) ρ (X ^ N : (k[X])[X])
    (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N) hf hfa
    φ (by simp [hφ]) (by simp [rootPolynomial, hφ])
    (smoothOfRelativeDimension_line k) (familyTorsor ρ a (N + a) N (X : k[X]))
    (mem_graphLocus_iff_rationalSlice_mem_familyTorsor ρ hG B rfl (by simp [hφ] : φ (X : k[X]) = 0)
      (lineTorsor_inter_closedPoints hG B ρ))
    hM.1 (isZero_homology_lineTorsorLift hG B ρ hf hfa hM.1 (isZeroOn_loopFreeOpen ρ hM))
    (fun m hm => (isZero_homology_graphSections_windowLevelHom hG B ρ rfl hM'.1 hV
      hm).of_iso ((homologyFunctor _ m).mapIso ((derivedSupportedSections _ _).mapIso
        ((shriekPullback _).mapIso ((singleFunctor _ 0).mapIso w)))))

end SatakePackage.LanglandsSatake

end
