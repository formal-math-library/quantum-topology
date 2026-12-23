import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphChartCover
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CoprimeSource
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointedProduct
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.TargetInjective

/-!
# The lowest part of a family of pairs where its roots differ

Over the parameters where the root is invertible the direct image of the family of pairs is a
product with the parameters of the direct image along the jets of the inverse image of the pairs.
The jets are a connected smooth affine variety with a rational point, so at such a parameter the
lowest part of the direct image restricts to a monomorphism.

## Main results

* `LanglandsSatake.mono_pull_lowest_of_openChart`: the statement for a family which is a product
  over an open part.
* `LanglandsSatake.mono_pull_lowest_familyRootPair_apart`: for the family of pairs at `t = c ≠ 0`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated TopologicalSpace DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison
  SatakePackage.ClassicalLanglands.ProperComparison DerivedCategory LanglandsStatement HopfAlgebra

open scoped Polynomial

open Polynomial (X C)

open AlgebraicGeometry (JetAlgebra ArcGroup)

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

section Equality

variable {k : Type u} [Field k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- A map invertible at some points, read with an equal target. -/
private theorem of_hom_of_eq {P : HolonomicPreservation.{w} k} {O : SmoothVariety k}
    {D : O.obj.left.Opens} {A Y Y' : Hol.{w} O} (h : Y = Y') (α : A ⟶ Y)
    (hα : ∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map α)) {p : Prop}
    (hp : ∀ α' : A ⟶ Y',
      (∀ x : point (k := k) ⟶ O, pointImage x ∉ D → IsIso ((P.holPull x).map α')) → p) : p := by
  subst h
  exact hp α hα

end Equality

section General

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k} (I : HolonomicInputs P)
  {T₀ T U T₁ V Q : SmoothVariety k} (i : T₀ ⟶ T) (iU : T₀ ⟶ U) (j : U ⟶ T)
  (hi : iU ≫ j = i) (σ : T₁ ⟶ U) (q : T₁ ⟶ V) (s : V ⟶ T₁) (hs : s ≫ q = 𝟙 V) (σ₀ : V ⟶ T₀)
  [IsClosedImmersion (toSchemeHom σ₀)]
  (hsq : IsPullback (toSchemeHom s) (toSchemeHom σ₀) (toSchemeHom σ) (toSchemeHom iU))
  (pr : Q ⟶ V) (d : ℕ) [SmoothOfRelativeDimension d (toSchemeHom pr)]
  {ρ : V ⟶ Q} (hρ : ρ ≫ pr = 𝟙 V) {K : Type u} [CommRing K] [Algebra k K] [Algebra.Smooth k K]
  [IsDomain K] (ε : K →ₐ[k] k) (qK : Q.obj.left ⟶ Spec (CommRingCat.of K))
  (hqK : IsPullback pr.hom.left qK V.obj.hom (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  {M : Hol.{w} T} {N : Hol.{w} V} {B : SheafOfModules.{u} (differentialOperatorSheaf V.obj)}
  {n : ℤ} (hB : isQuasicoherentDModule V.obj B) (eN : N.obj ≅ (singleFunctor _ n).obj B)
  (a : (P.holPull j).obj M ≅
    (P.holPush σ).obj ((P.holPull q).obj ((P.holPush pr).obj ((P.holPull pr).obj N))))

include I hi hs hsq hρ ε hqK hB eN a in
/-- **The lowest part of a family which is a product over an open part.** If the family is there
the product of `pr_* pr^! N`, `pr` the projection from a product with a connected smooth affine
variety with a rational point, the first map of a triangle with middle term a shift of the family
restricts to a monomorphism at a slice, if it is there the lowest truncation. -/
theorem mono_pull_lowest_of_openChart (m : ℤ) (Δ : Triangle (Hol.{w} T)) (hΔ : Δ ∈ distTriang _)
    (e₂ : Δ.obj₂ ≅ M⟦m⟧) (h₁ : ((P.holPull i).obj Δ.obj₁).obj.IsLE (n - 2 * d - m))
    (h₃ : ((P.holPull i).obj Δ.obj₃).obj.IsGE (n - 2 * d - m + 1)) :
    Mono ((P.holPull i).map Δ.mor₁) := by
  have : SmoothOfRelativeDimension d pr.hom.left := ‹_›
  obtain ⟨c⟩ := I.operations.pullComp iU j
  obtain ⟨b⟩ := I.operations.baseChange s σ₀ σ iU hsq
  obtain ⟨c'⟩ := I.operations.pullComp s q
  obtain ⟨p⟩ := I.operations.pull_id V
  obtain ⟨t⟩ := nonempty_holPull_iso_holStar I pr d N
  let N₁ : Hol.{w} V := N⟦(2 * d : ℤ)⟧
  let X₀ := (P.holPush pr).obj ((P.holPull pr).obj N)
  let e : (P.holPull i).obj M ≅ (P.holPush σ₀).obj ((P.holPush pr).obj ((P.holStar pr).obj N₁)) :=
    (eqToIso (congrArg P.holPull hi.symm)).app M ≪≫ (c.app M).symm ≪≫
      (P.holPull iU).mapIso a ≪≫ b.app _ ≪≫
      (P.holPush σ₀).mapIso (c'.app X₀ ≪≫ (eqToIso (congrArg P.holPull hs)).app X₀ ≪≫
        p.app X₀ ≪≫ (P.holPush pr).mapIso t)
  let F := P.holPush σ₀
  let G := P.holPush pr
  let S := I.operations.star pr
  let N₂ : Hol.{w} V := N₁⟦m⟧
  let e' : (P.holPull i).obj Δ.obj₂ ≅ F.obj (G.obj ((P.holStar pr).obj N₂)) :=
    (P.holPull i).mapIso e₂ ≪≫ ((P.holPull i).commShiftIso m).app M ≪≫
      (shiftFunctor _ m).mapIso e ≪≫ ((F.commShiftIso m).app _).symm ≪≫
      F.mapIso ((G.commShiftIso m).app _).symm ≪≫
      F.mapIso (G.mapIso ((S.commShiftIso m).app N₁).symm)
  let ι := (holonomicComplexes V.obj).ι
  let eB : N₂.obj ≅ (singleFunctor _ (n - 2 * d - m)).obj B :=
    (ι.commShiftIso m).app N₁ ≪≫ (shiftFunctor _ m).mapIso ((ι.commShiftIso (2 * d : ℤ)).app N ≪≫
      (shiftFunctor _ (2 * d : ℤ)).mapIso eN ≪≫
        ((singleFunctors _).shiftIso (2 * d : ℤ) (n - 2 * d) n (by omega)).app _) ≪≫
      ((singleFunctors _).shiftIso m (n - 2 * d - m) (n - 2 * d) (by omega)).app _
  exact mono_of_lowestTriangle I pr d hρ ε qK hqK σ₀ hB eB
    ((P.holPull i).mapTriangle.obj Δ) ((P.holPull i).map_distinguished _ hΔ) h₁ h₃ e'

end General

section Pairs

/-- The pairs of a family over the parameters are smooth, written as a product. -/
theorem smooth_ambientPairParameter {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
    (ρ : MatrixRealisation k H) (B B' : ℕ) (S : SmoothVariety k) :
    Smooth ((ρ.latticeAmbient B k ⨯ ρ.latticeAmbient B' k) ⨯ S.obj).hom :=
  (prodVariety (prodVariety (ambientVariety ρ B) (ambientVariety ρ B')) S).property.1

attribute [local instance] smooth_line smooth_coordinates smooth_ambientPairParameter

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  (ρ : MatrixRealisation k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  (F : ∀ j, FDComod.WeightFrame P.torus (ρ.coeff j)) {N : ℕ} (a : ℕ)
  [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  (hf : (rootPolynomial (X : k[X]) a).Monic)
  (hfa : (rootPolynomial (X : k[X]) a).natDegree = a)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  (Q : HolonomicPreservation.{w} k) (I : HolonomicInputs Q)
  {M : Hol.{w} (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))}
  (hM : I.operations.vanishesOn _ (toSchemeHom (prodVarietyFst _ _) ⁻¹ᵁ loopFreeOpen ρ N) M)
  (hjets : Nonempty ((Q.holPull (ObjectProperty.homMk
      (prod.map (𝟙 (ambientVariety ρ N).obj) (jetActMap ρ a).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M ≅
    (Q.holPull (ObjectProperty.homMk (prod.map (𝟙 (ambientVariety ρ N).obj)
      (prodVarietySnd (jetVariety k H a) (ambientVariety ρ a)).hom) :
        prodVariety (ambientVariety ρ N) (prodVariety (jetVariety k H a) (ambientVariety ρ a)) ⟶
          prodVariety (ambientVariety ρ N) (ambientVariety ρ a))).obj M))
  {A : Hol.{w} (familyGraphs (R := k[X]) ρ a (N + a))}
  (α : A ⟶ (Q.holPull (familyQMap ρ a (N + a) (rootPolynomial (X : k[X]) a) hf hfa)).obj
    ((Q.holPush (familyEMap ρ hf hfa (rfl : N + a = N + a) ((X : (k[X])[X]) ^ N)
      (Polynomial.monic_X_pow N) (Polynomial.natDegree_X_pow N))).obj
        ((Q.holPull (prodVarietyFst _ _)).obj M)))
  (hA : I.operations.vanishesOn _
    (toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ torsorFreeOpen ρ N a) A)
  (hα : ∀ x : point (k := k) ⟶ familyGraphs (R := k[X]) ρ a (N + a),
    pointImage x ∉ toSchemeHom (parameterFst _ _ _) ⁻¹ᵁ torsorFreeOpen ρ N a →
      IsIso ((Q.holPull x).map α))
  {B : SheafOfModules.{u}
    (differentialOperatorSheaf (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj)}
  {n : ℤ} (hB : isQuasicoherentDModule _ B) (eM : M.obj ≅ (singleFunctor _ n).obj B)

omit hf hfa [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))] in
include hG in
/-- The data of the jets as a pointed smooth affine factor of a family of pairs. -/
theorem exists_forgetJets_data :
    ∃ (σ : prodVariety (ambientVariety ρ N) (ambientVariety ρ a) ⟶
        prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a)) (ambientVariety ρ a))
      (_ : JetAlgebra k H (2 * a) →ₐ[k] k)
      (q : (prodVariety (prodVariety (ambientVariety ρ N) (jetVariety k H a))
        (ambientVariety ρ a)).obj.left ⟶ Spec (CommRingCat.of (JetAlgebra k H (2 * a)))),
      σ ≫ forgetJets ρ N a = 𝟙 _ ∧
        IsPullback (forgetJets ρ N a).hom.left q
          (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj.hom
          (Spec.map (CommRingCat.ofHom (algebraMap k (JetAlgebra k H (2 * a))))) ∧
        SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (toSchemeHom (forgetJets ρ N a)) := by
  have : Algebra.Smooth k H := hG.1
  let ε : JetAlgebra k H (2 * a) →ₐ[k] k := ArcGroup.jetPoint (1 : ArcGroup k H k) (2 * a)
  obtain ⟨σ, q, hσ, hq⟩ :=
    exists_pointedProduct_data ε (ambientVariety ρ N) (ambientVariety ρ a)
  have : SmoothOfRelativeDimension (jetsDimension k H (2 * a))
      (affineJetScheme k H (2 * a)).hom := smoothOfRelativeDimension_jets hG (2 * a)
  exact ⟨σ, ε, q, hσ, hq, (smoothOfRelativeDimension_isStableUnderBaseChange
    (n := jetsDimension k H (2 * a))).of_isPullback
      (isPullback_prodVarietyFst _ _ _ (prodVarietyFst (ambientVariety ρ N) (jetVariety k H a)))
      (smoothOfRelativeDimension_prod_fst (H := H) a _ (ρ.latticeAmbient N k))⟩

section Puncture

variable {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra.Smooth k R'] [Nontrivial R']
  (φ : k[X] →ₐ[k] R') [IsOpenImmersion (baseMap k φ).left] (hu : IsUnit (φ X)) {r q : R'[X]}
  (hq : IsRootMultiplier N a (φ X) r q) (ψ : R' →ₐ[k] k)

omit hf hfa [IsOpenImmersion (baseMap k φ).left] [IsAlgClosed k] [CharZero k]
  [ConnectedSpace (PrimeSpectrum H)] [Algebra.Smooth k (JetAlgebra k H (2 * a))]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [Algebra.Smooth k R'] in
/-- The fibre of the pairs at coprime roots is cartesian, and closed. -/
theorem isPullback_rationalSlice_coprimeInclusionMap :
    IsPullback (rationalSlice ψ (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj).left
        (rationalSlice ψ (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)).obj ≫
          coprimeInclusion ρ rfl hu r q hq ≫ prod.fst).left
        (coprimeInclusion ρ (rfl : N + a = N + a) hu r q hq).left
        (rationalSlice ψ _).left ∧
      IsClosedImmersion (rationalSlice ψ (prodVariety (ambientVariety ρ N)
        (ambientVariety ρ a)).obj ≫ coprimeInclusion ρ (rfl : N + a = N + a) hu r q hq ≫
          prod.fst).left := by
  have hσ : coprimeInclusion ρ (rfl : N + a = N + a) hu r q hq ≫ prod.snd = prod.snd := by
    rw [coprimeInclusion, prod.lift_snd]
  have h := isPullback_rationalSlice ψ _ hσ _ (rationalSlice_comp_eq ψ _ hσ)
  exact ⟨h, MorphismProperty.of_isPullback (P := @IsClosedImmersion) h
    (isClosedImmersion_coprimeInclusion ρ rfl hu hq)⟩

include hG F I hM hjets α hA hα hB eM hu hq in
/-- **The lowest part of the family of pairs at a parameter where the roots differ.** -/
theorem mono_pull_lowest_familyRootPair_of_puncture (m : ℤ)
    (Δ : Triangle (Hol.{w} (familySources (R := k[X]) ρ (N + a) (N + a))))
    (hΔ : Δ ∈ distTriang _)
    (e₂ : Δ.obj₂ ≅ ((Q.holPush
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)).obj A)⟦m⟧)
    (i : prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)) ⟶
      familySources (R := k[X]) ρ (N + a) (N + a))
    (hi : i.hom = rationalSlice (ψ.comp φ) _)
    (h₁ : ((Q.holPull i).obj Δ.obj₁).obj.IsLE (n - 2 * jetsDimension k H (2 * a) - m))
    (h₃ : ((Q.holPull i).obj Δ.obj₃).obj.IsGE
      (n - 2 * jetsDimension k H (2 * a) - m + 1)) :
    Mono ((Q.holPull i).map Δ.mor₁) := by
  have : Algebra.Smooth k H := hG.1
  have : IsDomain H := HopfAlgebra.isDomain_of_connectedSpace k H
  have : IsDomain (JetAlgebra k H (2 * a)) := JetAlgebra.isDomain_of_smooth k H (2 * a)
  obtain ⟨σ, ε, qJ, hσ, hqJ, hd⟩ := exists_forgetJets_data hG ρ a (N := N)
  obtain ⟨e⟩ := of_hom_of_eq (P := Q)
    (by exact congrArg (fun e => (Q.holPull _).obj ((Q.holPush e).obj _)) rfl) α hα
    fun α hα => nonempty_pull_familyRootPair_coprime_iso ρ φ X hu hq hf hfa Q I hM α hA hα
      (pointImage_mem_loopFreeOpen_of_coprimeTorsorMap hG ρ F φ hu hq)
      (mem_torsorFreeOpen_or_mem_range_coprimeTorsorMap hG ρ F φ hu hq) hjets
  obtain ⟨hsq, hcl⟩ := isPullback_rationalSlice_coprimeInclusionMap ρ a φ hu hq ψ (N := N)
  -- the products are written out in full: the kernel is slow on abbreviations of them
  let σ₀ : prodVariety (ambientVariety ρ N) (ambientVariety ρ a) ⟶
      prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)) :=
    ObjectProperty.homMk (rationalSlice ψ _ ≫ coprimeInclusion ρ rfl hu r q hq ≫ prod.fst)
  have : IsClosedImmersion (toSchemeHom σ₀) := hcl
  let iU : prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)) ⟶
      familySources (R := R') ρ (N + a) (N + a) :=
    ObjectProperty.homMk (rationalSlice ψ _)
  have hi' : iU ≫ familyChange φ
      (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a))) = i :=
    ObjectProperty.hom_ext _ ((triangle_of_heq (rationalSlice_comp_parameterChange φ ψ _)
      (by exact rfl) (by exact rfl) (by exact rfl) (by exact HEq.rfl) (by exact HEq.rfl)
      (by exact HEq.rfl)).trans hi.symm)
  let s : prodVariety (ambientVariety ρ N) (ambientVariety ρ a) ⟶
      prodVariety (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R') :=
    ObjectProperty.homMk (rationalSlice ψ _)
  have hs : s ≫ prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a))
      (parameterVariety k R') = 𝟙 _ :=
    ObjectProperty.hom_ext _ (prod.lift_fst _ _)
  exact mono_pull_lowest_of_openChart I i iU
    (familyChange φ (prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)))) hi'
    (coprimeInclusionMap ρ φ X hu hq)
    (prodVarietyFst (prodVariety (ambientVariety ρ N) (ambientVariety ρ a)) (parameterVariety k R'))
    s hs σ₀ hsq (forgetJets ρ N a) (jetsDimension k H (2 * a)) hσ ε qJ hqJ hB eM e m Δ hΔ e₂ h₁ h₃

end Puncture

include hG F I hM hjets α hA hα hB eM in
/-- **The lowest part of the family of pairs at `t = c ≠ 0`.** The first map of a triangle with
middle term a shift of the direct image of the family restricts there to a monomorphism, if it is
there the lowest truncation. -/
theorem mono_pull_lowest_familyRootPair_apart (c : k) (hc : c ≠ 0) (m : ℤ)
    (Δ : Triangle (Hol.{w} (familySources (R := k[X]) ρ (N + a) (N + a))))
    (hΔ : Δ ∈ distTriang _)
    (e₂ : Δ.obj₂ ≅ ((Q.holPush
      (familyRootPairMap ρ (X : k[X]) (N + a) (rootPolynomial X a) hf hfa)).obj A)⟦m⟧)
    (i : prodVariety (ambientVariety ρ (N + a)) (ambientVariety ρ (N + a)) ⟶
      familySources (R := k[X]) ρ (N + a) (N + a))
    (hi : i.hom = rationalSlice (Polynomial.aeval c) _)
    (h₁ : ((Q.holPull i).obj Δ.obj₁).obj.IsLE (n - 2 * jetsDimension k H (2 * a) - m))
    (h₃ : ((Q.holPull i).obj Δ.obj₃).obj.IsGE
      (n - 2 * jetsDimension k H (2 * a) - m + 1)) :
    Mono ((Q.holPull i).map Δ.mor₁) := by
  let R' := Localization.Away (X : k[X])
  have : Algebra.FinitePresentation k R' :=
    Algebra.FinitePresentation.trans k k[X] R'
  have : Algebra.Smooth k R' := Algebra.Smooth.comp k k[X] R'
  have : Nontrivial R' := (IsLocalization.injective R'
    (powers_le_nonZeroDivisors_of_noZeroDivisors (Polynomial.X_ne_zero (R := k)))).nontrivial
  let φ : k[X] →ₐ[k] R' := IsScalarTower.toAlgHom k k[X] R'
  have hu : IsUnit (φ X) := IsLocalization.Away.algebraMap_isUnit (X : k[X])
  let ψ : R' →ₐ[k] k := IsLocalization.liftAlgHom (M := Submonoid.powers (X : k[X]))
    (f := Polynomial.aeval c) (by
      rintro ⟨_, l, rfl⟩
      simpa using (isUnit_iff_ne_zero.2 hc).pow l)
  have hψ : ψ.comp φ = Polynomial.aeval c :=
    AlgHom.ext fun x => IsLocalization.lift_eq _ x
  have : IsOpenImmersion (baseMap k φ).left :=
    IsOpenImmersion.of_isLocalization (X : k[X])
  obtain ⟨r, q, hq⟩ := exists_isRootMultiplier N a hu
  exact mono_pull_lowest_familyRootPair_of_puncture hG ρ F a hf hfa Q I hM hjets α hA hα hB eM φ
    hu hq ψ m Δ hΔ e₂ i (hψ ▸ hi) h₁ h₃

end Pairs

end SatakePackage.LanglandsSatake

end
