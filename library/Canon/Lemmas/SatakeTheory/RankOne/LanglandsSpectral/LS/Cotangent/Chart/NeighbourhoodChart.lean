import Canon.Lemmas.ClassicalLanglands.DiagonalNeighbourhood.AffineKaehler
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.LS.Cotangent.Chart.ConnectionOfDerivation

/-!
# The chart of the first neighbourhood over a chart with a coordinate

Let `j : Spec S ⟶ X` be an open immersion and `D` the field of an étale coordinate on `S`.  The
point of the dual numbers over `R ⊗ S` whose first projection is constant and whose second one is
`a ↦ a - ε D a` is an open immersion into the first neighbourhood times `Spec R`, with image the
inverse image of the chart.

## Main definitions

* `LanglandsSpectral.backDisplacement`: the map `a ↦ a - ε D a`.
* `LanglandsSpectral.neighbourhoodChart`: the chart.

## Main results

* `LanglandsSpectral.neighbourhoodChart_spec`: it is an open immersion, with that image.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
  SatakeTheory.RankOne.AlgebraicGeometry TrivSqZeroExt
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open SatakeTheory.RankOne.LanglandsStatement.ProjectiveLine (baseDerivation baseDerivation_tmul)
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsSpectral

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {S : Type u} [CommRing S] [Algebra k S] {R : Type u} [CommRing R] [Algebra k R]
  (j : (Spec (.of S)).asOver (Spec (.of k)) ⟶ X)

/-- A point with values in the image of an open immersion of an affine scheme is that of a map of
algebras. -/
theorem exists_algHom_comp_eq_of_range_subset {Y : Over (Spec (CommRingCat.of k))}
    (i : (Spec (.of S)).asOver (Spec (.of k)) ⟶ Y) [IsOpenImmersion i.left]
    {T : Type u} [CommRing T] [Algebra k T] (w : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y)
    (h : Set.range w.left ⊆ Set.range i.left) :
    ∃ u : S →ₐ[k] T, algHomEquivSpec u ≫ i = w := by
  let l : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (Spec (.of S)).asOver (Spec (.of k)) :=
    Over.homMk (IsOpenImmersion.lift i.left w.left h)
      ((congrArg (_ ≫ ·) (Over.w i).symm).trans ((IsOpenImmersion.lift_fac_assoc _ _ _ _).trans
        (Over.w w)))
  obtain ⟨u, hu⟩ := algHomEquivSpec.surjective l
  exact ⟨u, hu ▸ Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)⟩

/-- A map whose composite lands in an open lands in its inverse image. -/
theorem left_mem_preimage_of_comp_eq {B : Scheme.{u}} {T T' Y Y' : Over B} {c : T ⟶ Y} {p : Y ⟶ Y'}
    {a : T ⟶ T'} {i : T' ⟶ Y'} (e : c ≫ p = a ≫ i) {W : Y'.left.Opens}
    (h : ∀ x, i.left x ∈ W) (x : T.left) : c.left x ∈ p.left ⁻¹ᵁ W := by
  have e' : p.left (c.left x) = i.left (a.left x) := congrArg (fun f => f.left x) e
  show p.left (c.left x) ∈ W
  exact e' ▸ h _

/-- The double inverse image along a section. -/
theorem preimage_preimage_eq_of_comp_eq_id {B : Scheme.{u}} {Y Y' : Over B} {d : Y ⟶ Y'}
    {p : Y' ⟶ Y} (e : d ≫ p = 𝟙 Y) (W : Y.left.Opens) : d.left ⁻¹ᵁ p.left ⁻¹ᵁ W = W := by
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, e]
  rfl

/-- The chart of the product is an open immersion. -/
theorem isOpenImmersion_prodChart [IsOpenImmersion j.left] :
    IsOpenImmersion (prodChart j R).left :=
  MorphismProperty.of_isPullback ((isPullback_prodChart j R).map (Over.forget _)).flip ‹_›

/-- The chart of the product has the inverse image of the chart as its image. -/
theorem range_prodChart_eq (U : X.left.Opens) (hU : (U : Set X.left) = Set.range j.left) :
    Set.range (prodChart j R).left =
      ((SemiCartesianMonoidalCategory.fst X ((Spec (.of R)).asOver (Spec (.of k)))).left ⁻¹ᵁ U :
        (X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens) := by
  refine Set.Subset.antisymm ?_ fun x hx => ?_
  · rintro _ ⟨y, rfl⟩
    refine hU.ge ⟨(algHomEquivSpec (Algebra.TensorProduct.includeRight :
      S →ₐ[k] R ⊗[k] S)).left y, ?_⟩
    exact (congrArg (fun f => f.left y) (prodChart_fst j R)).symm
  · obtain ⟨y, hy⟩ := hU.le hx
    obtain ⟨z, hz, -⟩ := Scheme.exists_preimage_of_isPullback
      ((isPullback_prodChart j R).map (Over.forget _)) x y hy.symm
    exact ⟨z, hz⟩

variable [IsSeparated X.hom] (D : Derivation k S S)

/-- The map `a ↦ a - ε D a` to dual numbers, with parameters. -/
def backDisplacement : R ⊗[k] S →ₐ[k] DualNumber (R ⊗[k] S) :=
  (-(baseDerivation R D)).exists_algHom_dualNumber.choose

omit [IsSeparated X.hom] in
/-- Its value. -/
@[simp]
theorem backDisplacement_apply (b : R ⊗[k] S) :
    backDisplacement D b = inl b + inr (-(baseDerivation R D b)) :=
  (-(baseDerivation R D)).exists_algHom_dualNumber.choose_spec b

/-- The displacement is a point of the first neighbourhood. -/
theorem exists_neighbourhoodChart :
    ∃ c : (Spec (.of (DualNumber (R ⊗[k] S)))).asOver (Spec (.of k)) ⟶
        firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)),
      c ≫ firstSnd X ▷ _ = algHomEquivSpec (backDisplacement D) ≫ prodChart j R ∧
        c ≫ firstFst X ▷ _ =
          algHomEquivSpec (inlAlgHom k (R ⊗[k] S) (R ⊗[k] S)) ≫ prodChart j R :=
  SchemeTorsor.ConnectionAlongFst.exists_displacement (d := baseDerivation R D) (fun s => by simp)
    (e := inr 1) (inr_mul_inr _ _ _) fun b => by
      ext <;> simp [inlAlgHom, -DualNumber.inr_eq_smul_eps]

/-- The chart of the first neighbourhood. -/
def neighbourhoodChart : (Spec (.of (DualNumber (R ⊗[k] S)))).asOver (Spec (.of k)) ⟶
    firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k)) :=
  (exists_neighbourhoodChart j D).choose

/-- Its second projection. -/
theorem neighbourhoodChart_firstSnd :
    neighbourhoodChart (R := R) j D ≫ firstSnd X ▷ _ =
      algHomEquivSpec (backDisplacement D) ≫ prodChart j R :=
  (exists_neighbourhoodChart j D).choose_spec.1

/-- Its first projection. -/
theorem neighbourhoodChart_firstFst :
    neighbourhoodChart (R := R) j D ≫ firstFst X ▷ _ =
      algHomEquivSpec (inlAlgHom k (R ⊗[k] S) (R ⊗[k] S)) ≫ prodChart j R :=
  (exists_neighbourhoodChart j D).choose_spec.2

variable [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S]

omit [IsScalarTower k (Polynomial k) S] in
/-- Maps out of the dual numbers are determined by their points in the chart. -/
theorem algHom_ext_neighbourhoodChart [IsOpenImmersion j.left]
    (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1) {T : Type u} [CommRing T]
    [Algebra k T] {φ φ' : DualNumber (R ⊗[k] S) →ₐ[k] T}
    (h : algHomEquivSpec φ ≫ neighbourhoodChart j D =
      algHomEquivSpec φ' ≫ neighbourhoodChart j D) : φ = φ' := by
  have := isOpenImmersion_prodChart (R := R) j
  have : Mono (prodChart j R) := Over.mono_of_mono_left _
  have hcomp : ∀ σ : R ⊗[k] S →ₐ[k] DualNumber (R ⊗[k] S), ∀ c,
      neighbourhoodChart j D ≫ c = algHomEquivSpec σ ≫ prodChart j R → φ.comp σ = φ'.comp σ :=
    fun σ c hc => algHomEquivSpec.injective ((cancel_mono (prodChart j R)).1 (by
      rw [algHomEquivSpec_comp_assoc, algHomEquivSpec_comp_assoc, ← hc, reassoc_of% h]))
  have h₁ := hcomp _ _ (neighbourhoodChart_firstFst j D)
  refine DualNumber.algHom_ext' h₁ (LinearMap.ext fun a => ?_)
  have h₂ := DFunLike.congr_fun (hcomp _ _ (neighbourhoodChart_firstSnd j D)) (coordinate R S)
  have h₃ := DFunLike.congr_fun h₁ (coordinate R S)
  have h₄ := DFunLike.congr_fun h₁ a
  simp only [AlgHom.comp_apply, inlAlgHom_apply, backDisplacement_apply,
    baseDerivation_tmul, hD, map_add] at h₂ h₃ h₄
  rw [h₃, add_right_inj, ← Algebra.TensorProduct.one_def, inr_neg, map_neg, map_neg,
    neg_inj] at h₂
  show φ (a • DualNumber.eps) = φ' (a • DualNumber.eps)
  rw [show a • (DualNumber.eps : DualNumber (R ⊗[k] S)) = inl a * inr 1 by
    ext <;> simp, map_mul, map_mul, h₂, h₄]

variable {j} (U : X.left.Opens) (hU : (U : Set X.left) = Set.range j.left)

omit [Algebra (Polynomial k) S] [IsScalarTower k (Polynomial k) S] in
include hU in
/-- The inverse image of the chart on the neighbourhood is affine. -/
theorem isAffineOpen_preimage_firstFst [IsOpenImmersion j.left] :
    IsAffineOpen ((firstFst X ▷ (Spec (.of R)).asOver (Spec (.of k))).left ⁻¹ᵁ
      (SemiCartesianMonoidalCategory.fst X _).left ⁻¹ᵁ U) := by
  let j₀ : Spec (.of S) ⟶ X.left := j.left
  have : IsOpenImmersion j₀ := ‹IsOpenImmersion j.left›
  have hUa : IsAffineOpen U := by
    rw [show U = j₀.opensRange from TopologicalSpace.Opens.ext hU]
    exact isAffineOpen_opensRange j₀
  have hV : IsAffineOpen ((firstFst X).left ⁻¹ᵁ U) := by
    have e : (firstFst X).left ⁻¹ᵁ U = Scheme.diagonalNeighbourhood.ι X.hom 1 ⁻¹ᵁ
        Scheme.diagonalNeighbourhood.squareOpen X.hom U := by
      change Scheme.diagonalNeighbourhood.fst X.hom 1 ⁻¹ᵁ U =
        Scheme.diagonalNeighbourhood.fst X.hom 1 ⁻¹ᵁ U ⊓
          Scheme.diagonalNeighbourhood.snd X.hom 1 ⁻¹ᵁ U
      rw [← Scheme.diagonalNeighbourhood.preimage_fst_eq_snd, inf_idem]
    have hi : IsAffineOpen (Scheme.diagonalNeighbourhood.ι X.hom 1 ⁻¹ᵁ
        Scheme.diagonalNeighbourhood.squareOpen X.hom U) :=
      (Scheme.diagonalNeighbourhood.isAffineOpen_squareOpen X.hom hUa).preimage _
    rw [e]
    exact hi
  rw [← Scheme.Hom.comp_preimage, ← Over.comp_left, whiskerRight_fst, Over.comp_left,
    Scheme.Hom.comp_preimage]
  let P := (Spec (.of R)).asOver (Spec (.of k))
  have : IsAffineHom P.hom :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  have : IsAffineHom (SemiCartesianMonoidalCategory.fst (firstOver X) P).left :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback (firstOver X).hom P.hom).flip this
  exact hV.preimage _

variable [Algebra.FormallyEtale (Polynomial k) S] [IsOpenImmersion j.left]

include hU in
/-- **The chart of the neighbourhood is an isomorphism onto the inverse image of the chart.** -/
theorem neighbourhoodChart_spec (hD : D (algebraMap (Polynomial k) S Polynomial.X) = 1) :
    IsOpenImmersion (neighbourhoodChart (R := R) j D).left ∧
      Set.range (neighbourhoodChart (R := R) j D).left =
        ((firstFst X ▷ (Spec (.of R)).asOver (Spec (.of k))).left ⁻¹ᵁ
          (SemiCartesianMonoidalCategory.fst X _).left ⁻¹ᵁ U :
          (firstOver X ⊗ (Spec (.of R)).asOver (Spec (.of k))).left.Opens) := by
  let P := (Spec (.of R)).asOver (Spec (.of k))
  let W : (X ⊗ P).left.Opens := (SemiCartesianMonoidalCategory.fst X P).left ⁻¹ᵁ U
  have hW : Set.range (prodChart j R).left = (W : Set (X ⊗ P).left) := range_prodChart_eq j U hU
  let O := (firstFst X ▷ P).left ⁻¹ᵁ W
  have hO : IsAffineOpen O := isAffineOpen_preimage_firstFst U hU
  let N : Type u := Γ((firstOver X ⊗ P).left, O)
  let _ : Algebra k N := (Spec.preimage (hO.fromSpec ≫ (firstOver X ⊗ P).hom)).hom.toAlgebra
  let ι : (Spec (.of N)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ P :=
    Over.homMk hO.fromSpec (Spec.map_preimage (hO.fromSpec ≫ (firstOver X ⊗ P).hom)).symm
  have hι : Set.range ι.left = (O : Set (firstOver X ⊗ P).left) := hO.range_fromSpec
  have := isOpenImmersion_prodChart (R := R) j
  have : IsOpenImmersion ι.left := inferInstanceAs (IsOpenImmersion hO.fromSpec)
  have : Mono ι := Over.mono_of_mono_left _
  obtain ⟨u, hu⟩ := exists_algHom_comp_eq_of_range_subset (prodChart j R) (ι ≫ firstSnd X ▷ P) (by
    rintro _ ⟨x, rfl⟩
    exact hW.ge (Scheme.diagonalNeighbourhood.preimage_firstSnd_whisker W (hι.le ⟨x, rfl⟩)))
  obtain ⟨v, hv⟩ := exists_algHom_comp_eq_of_range_subset (prodChart j R) (ι ≫ firstFst X ▷ P) (by
    rintro _ ⟨x, rfl⟩
    exact hW.ge (show ι.left x ∈ O from hι.le ⟨x, rfl⟩))
  obtain ⟨he, hvu⟩ := eq_add_coordinate_mul hD hu.symm hv.symm
  set e := v (coordinate R S) - u (coordinate R S)
  obtain ⟨χ, hχ⟩ : ∃ χ : DualNumber (R ⊗[k] S) →ₐ[k] N, ∀ x,
      χ x = v (TrivSqZeroExt.fst x) + v (TrivSqZeroExt.snd x) * e :=
    ⟨DualNumber.lift ⟨(v, e), he, fun _ => Commute.all _ _⟩, fun x => by
      simp [DualNumber.lift_apply_apply]⟩
  set c := neighbourhoodChart (R := R) j D
  have hχc : algHomEquivSpec χ ≫ c = ι := by
    refine firstOver_whiskerRight_hom_ext ?_ ?_
    · rw [Category.assoc, neighbourhoodChart_firstFst, ← algHomEquivSpec_comp_assoc, ← hv]
      exact congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun b => by simp [hχ])
    · rw [Category.assoc, neighbourhoodChart_firstSnd, ← algHomEquivSpec_comp_assoc, ← hu]
      refine congrArg (algHomEquivSpec · ≫ _) (AlgHom.ext fun b => ?_)
      simp only [AlgHom.comp_apply, hχ, backDisplacement_apply, fst_add, fst_inl, fst_inr,
        snd_add, snd_inl, snd_inr, add_zero, zero_add, map_neg, hvu b, hvu (baseDerivation R D b)]
      linear_combination (-(u (baseDerivation R D (baseDerivation R D b)))) * he
  have hc : Set.range c.left ⊆ Set.range ι.left := by
    rintro _ ⟨x, rfl⟩
    refine hι.ge (show (firstFst X ▷ P).left (c.left x) ∈ W from ?_)
    exact hW.le ⟨(algHomEquivSpec (inlAlgHom k (R ⊗[k] S) (R ⊗[k] S))).left x,
      (congrArg (fun f => f.left x) (neighbourhoodChart_firstFst j D)).symm⟩
  obtain ⟨ψ, hψ⟩ := exists_algHom_comp_eq_of_range_subset ι c hc
  have h₁ : algHomEquivSpec ψ ≫ algHomEquivSpec χ = 𝟙 _ := by
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_id]
    refine congrArg _ (algHom_ext_neighbourhoodChart j D hD ?_)
    rw [algHomEquivSpec_comp_assoc, hχc, hψ, algHomEquivSpec_id, Category.id_comp]
  have h₂ : algHomEquivSpec χ ≫ algHomEquivSpec ψ = 𝟙 _ := by
    rw [← cancel_mono ι, Category.assoc, hψ, hχc, Category.id_comp]
  have : IsIso (algHomEquivSpec ψ) := ⟨_, h₁, h₂⟩
  have : IsIso (algHomEquivSpec ψ).left :=
    (Over.forget _).map_isIso (algHomEquivSpec ψ)
  refine ⟨?_, Set.Subset.antisymm (hc.trans hι.le) fun x hx => ?_⟩
  · rw [← hψ, Over.comp_left]
    infer_instance
  · obtain ⟨y, rfl⟩ := hι.ge hx
    exact ⟨(algHomEquivSpec χ).left y, congrArg (fun f => f.left y) hχc⟩

end SatakeTheory.RankOne.LanglandsSpectral
