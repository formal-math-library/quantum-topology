import Canon.Lemmas.MainEquivalence.Crystals.Proofs.SectionMaps
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalCovectors
import Canon.Lemmas.MainEquivalence.ProjectiveLine.LineFrame
import Canon.Lemmas.MainEquivalence.ProjectiveLine.ProductCharts

/-!
# Points and covectors on two lines that cover a scheme

Let a scheme over `Spec B` be covered by open parts `Spec B[X]`, as the product of `Spec B` with the
projective line is. A point of the scheme over a point of `Spec B` is given by a value of `X` on one
of the parts. A covector of `Spec B` belongs to a crystal at this point if and only if the maps from
the free crystal of the part have the covector that vanishes along the line at this value.

## Main definition

* `SatakeTheory.CoarseFunctor.Joint.lineValues`: the values at which a covector belongs to a crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_specMap_iff`: crystals on `Spec B`.
* `SatakeTheory.CoarseFunctor.Joint.isCharacteristic_comap_iff_mem_lineValues`
* `SatakeTheory.CoarseFunctor.Joint.finite_lineValues`
* `SatakeTheory.CoarseFunctor.Joint.characteristicPoints_nonempty_iff`
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry Polynomial TensorProduct
open DerivedGeometry DerivedGeometry.ClassicalPrestack

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] {B : Type u} [CommRing B] [Algebra k B]

/-- The scheme as a point of itself. -/
abbrev specPoint (k B : Type u) [Field k] [CommRing B] [Algebra k B] :
    ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)).Elements :=
  ⟨CommAlgCat.of k B, 𝟙 (spec k B)⟩

variable {K : Type u} [Field K] [Algebra k K]

/-- A point of the spectrum of an algebra as a map from the scheme as a point of itself. -/
abbrev toSpecPoint (y : B →ₐ[k] K) : specPoint k B ⟶ (⟨CommAlgCat.of k K, specMap y⟩ :
    ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)).Elements) :=
  CategoryOfElements.homMk _ _ (CommAlgCat.ofHom y) (Category.comp_id (specMap y))

/-- The covectors at a point of the spectrum of an algebra. -/
abbrev SpecCovector (y : B →ₐ[k] K) : Type (u + 1) :=
  FunctorCovector (F := (Scheme.schemePoints (CommRingCat.of k)).obj (spec k B))
    (K := CommAlgCat.of k K) (specMap y)

/-- The point of a line over a point of the base. -/
def linePoint (y : B →ₐ[k] K) (u : K) : B[X] →ₐ[k] K :=
  eval₂AlgHom y u fun _ => .all _ _

/-- The coordinate of a point of a line. -/
theorem linePoint_X (y : B →ₐ[k] K) (u : K) : linePoint y u X = u := by
  simp [linePoint]

/-- The point of the base under a point of a line. -/
theorem linePoint_comp (y : B →ₐ[k] K) (u : K) : (linePoint y u).comp CAlgHom = y := by
  ext
  simp [linePoint]

variable {n : ℕ} (c : CoordinateSystem k B (Fin n))

/-- The values of a covector on the coordinate fields of the algebra. -/
def specCoordinates {y : B →ₐ[k] K} (ξ : SpecCovector y) : Fin n → K :=
  ξ.coordinates (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)))
    (w := specPoint k B) c (toSpecPoint y)

variable {W : Over (Spec (CommRingCat.of k))} {p : W ⟶ spec k B} {i : spec k B[X] ⟶ W}
  (hi : i ≫ p = specMap CAlgHom) (g : B[X] →ₐ[k] K)

include hi in
/-- **The pullback of a covector** to the product with a line vanishes along the line. -/
theorem coordinates_comap (ξ : SpecCovector (g.comp CAlgHom))
    {x : ((Scheme.schemePoints (CommRingCat.of k)).obj W).obj (CommAlgCat.of k K)}
    (hx : specMap g ≫ i = x)
    (h : (pointsMap p).app (CommAlgCat.of k K) x = specMap (g.comp CAlgHom)) :
    (ξ.comap (pointsMap p) h).coordinates
      (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj W))
      (w := (⟨CommAlgCat.of k B[X], i⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements))
      c.lineCoordinates (CategoryOfElements.homMk _ _ (CommAlgCat.ofHom g) hx) =
        (Fin.snoc (specCoordinates c ξ) 0 : Fin (n + 1) → K) := by
  let w : ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements := ⟨CommAlgCat.of k B[X], i⟩
  let m : specPoint k B ⟶ (CategoryOfElements.map (pointsMap p)).obj w :=
    CategoryOfElements.homMk _ _ (CommAlgCat.ofHom CAlgHom)
      ((Category.comp_id (specMap CAlgHom)).trans hi.symm)
  funext l
  refine (ξ.coordinates_comp
    (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B))) (w := specPoint k B)
    (w' := (CategoryOfElements.map (pointsMap p)).obj w) c c.lineCoordinates m
    (mapTo (pointsMap p) h (CategoryOfElements.homMk w _ (CommAlgCat.ofHom g) hx)) l).trans ?_
  change ∑ l', g (c.lineCoordinates.deriv l (C (c.coord l'))) * specCoordinates c ξ l' = _
  refine Fin.lastCases ?_ (fun l => ?_) l
  · rw [Fin.snoc_last]
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [c.lineCoordinates_deriv_last, derivative_C, map_zero, zero_mul]
  · rw [Fin.snoc_castSucc]
    have h₁ (l' : Fin n) : c.lineCoordinates.deriv l.castSucc (C (c.coord l')) =
        if l = l' then 1 else 0 := by
      rw [← c.lineCoordinates_coord_castSucc, CoordinateSystem.deriv_coord]
      simp
    simp [h₁, apply_ite g]

section Charts

variable [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [Algebra.Smooth k B]

variable (k B) in
instance smooth_polynomial : Algebra.Smooth k B[X] :=
  have : Algebra.Smooth B B[X] := {}
  Algebra.Smooth.comp k B B[X]

variable {A : Type u} [CommRing A] [Algebra k A]
  {F : Crystals ((Scheme.schemePoints (CommRingCat.of k)).obj W)} (α : A →ₐ[k] End F)
  (χ : A →ₐ[k] K)

/-- The points of a line over a covector at which it belongs to a crystal. -/
def lineValues (i : spec k B[X] ⟶ W) (q : A ⊗[k] B →+* K) (ζ : Fin n → K) : Set K :=
  {u | ∃ d : ℤ, DifferentialFrame.lineCovector q ζ u ∈ ActionHom.primes
    (D := differentialOperators k B[X]) (c.lineFrame A) (isFreeGenerator_crystalUnit k B[X]).action
      (((inverse (pointsMap i)).mapEndAlgHom _).comp (translateAction α d))}

variable [IsNoetherianRing A] {y : B →ₐ[k] K} (ξ : SpecCovector y)

/-- **The covectors of a crystal on an affine scheme** are those of the maps from the free
crystal. -/
theorem isCharacteristic_specMap_iff {N : AffineCrystals k B} (β : A →ₐ[k] End N) :
    let x : ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)).obj (CommAlgCat.of k K) :=
      specMap y
    IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)))
      (x := (⟨_, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)).Elements)) β χ ξ ↔
      ∃ d : ℤ, PrimeSpectrum.comap (MvPolynomial.eval₂Hom
        (Algebra.TensorProduct.productMap χ y).toRingHom (specCoordinates c ξ)) ⊥ ∈
          ActionHom.primes (D := differentialOperators k B) (c.differentialFrame.withCoefficients
            (fun a => (mulOperator (k := k)).commutes a) A)
              (isFreeGenerator_crystalUnit k B).action (translateAction β d) := by
  intro x
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  have := isSeparated_algSpec (CommAlgCat.of k B)
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing A _
  have : IsOpenImmersion (𝟙 (spec k B) : spec k B ⟶ spec k B).left :=
    inferInstanceAs (IsOpenImmersion (𝟙 (spec k B).left))
  refine (isCharacteristic_iff
    (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)))
    (x := (⟨_, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj (spec k B)).Elements)) β χ
    (fun _ _ h₁ h₂ h₃ h₄ => haveSmoothCoproduct_scheme rfl h₃ h₄) hK
    (w := Frame.schemePoint (𝟙 (spec k B)))
    (hasInfinitesimalLifting_of_isOpenImmersion (𝟙 (spec k B))) c (toSpecPoint y) ξ).trans ?_
  exact exists_congr fun d => iff_of_eq (congrArg (_ ∈ ·)
    (characteristicPrimes_chartModule_id (c.differentialFrame.withCoefficients
      (fun a => (mulOperator (k := k)).commutes a) A) d β))

variable [IsSeparated W.hom]

include hi in
/-- **The covectors of a crystal on a chart** over a covector of the base. -/
theorem isCharacteristic_comap_iff_mem_lineValues [IsOpenImmersion i.left]
    (hg : g.comp CAlgHom = y)
    {x : ((Scheme.schemePoints (CommRingCat.of k)).obj W).obj (CommAlgCat.of k K)}
    (hx : specMap g ≫ i = x) (h : (pointsMap p).app (CommAlgCat.of k K) x = specMap y) :
    IsCharacteristic (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj W))
      (x := (⟨_, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements)) α χ
        (ξ.comap (pointsMap p) h) ↔ g X ∈ lineValues c α i
          (Algebra.TensorProduct.productMap χ y).toRingHom (specCoordinates c ξ) := by
  subst hg
  have hK : IsField (CommAlgCat.of k K) := Field.toIsField K
  have : IsNoetherianRing (A ⊗[k] B) := Algebra.FiniteType.isNoetherianRing A _
  refine (isCharacteristic_iff (X := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj W))
    (x := (⟨_, x⟩ : ((Scheme.schemePoints (CommRingCat.of k)).obj W).Elements)) α χ
    (fun _ _ h₁ h₂ h₃ h₄ => haveSmoothCoproduct_scheme rfl h₃ h₄) hK (w := Frame.schemePoint i)
    (hasInfinitesimalLifting_of_isOpenImmersion i) c.lineCoordinates
    (CategoryOfElements.homMk _ _ (CommAlgCat.ofHom g) hx) _).trans (exists_congr fun d => ?_)
  rw [coordinates_comap c hi g ξ hx h]
  exact (c.isCharacteristic_lineCoordinates_iff A (chartAction α (Frame.schemePoint i) d) χ g _
    ).trans (iff_of_eq (congrArg (_ ∈ ·) (characteristicPrimes_chartModule (c.lineFrame A) i α d)))

include hi in
/-- The points of a chart as points of the scheme. -/
theorem mem_lineValues_iff [IsOpenImmersion i.left] {u : K} :
    u ∈ lineValues c α i (Algebra.TensorProduct.productMap χ y).toRingHom (specCoordinates c ξ) ↔
      specMap (linePoint y u) ≫ i ∈ characteristicPoints (pointsMap p) α χ ξ := by
  have h₁ : (pointsMap p).app (CommAlgCat.of k K) (specMap (linePoint y u) ≫ i) = specMap y := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hi).trans ?_)
    rw [specMap_comp, linePoint_comp]
  have h₂ := isCharacteristic_comap_iff_mem_lineValues c hi (linePoint y u) α χ ξ
    (linePoint_comp y u) rfl h₁
  rw [linePoint_X] at h₂
  exact h₂.symm.trans ⟨fun h => ⟨h₁, h⟩, fun h => h.2⟩

include hi in
/-- If a covector of the base belongs to a crystal at finitely many points, it does so at finitely
many points of a chart. -/
theorem finite_lineValues [IsOpenImmersion i.left]
    (h : (characteristicPoints (pointsMap p) α χ ξ).Finite) :
    (lineValues c α i (Algebra.TensorProduct.productMap χ y).toRingHom
      (specCoordinates c ξ)).Finite := by
  have : Mono i := Over.mono_of_mono_left i
  refine (h.preimage (f := fun u => specMap (linePoint y u) ≫ i) fun u _ v _ huv => ?_).subset
    fun u hu => (mem_lineValues_iff c hi α χ ξ).1 hu
  rw [← linePoint_X y u, ← linePoint_X y v]
  exact DFunLike.congr_fun (specMap_injective ((cancel_mono i).1 huv)) X

include hi in
/-- **The points over a covector of the base** lie on the charts. -/
theorem characteristicPoints_nonempty_iff {j : spec k B[X] ⟶ W} (hj : j ≫ p = specMap CAlgHom)
    [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    (hc : ∀ x, x ∈ Set.range i.left ∨ x ∈ Set.range j.left) :
    (characteristicPoints (pointsMap p) α χ ξ).Nonempty ↔
      (lineValues c α i (Algebra.TensorProduct.productMap χ y).toRingHom
        (specCoordinates c ξ)).Nonempty ∨
      (lineValues c α j (Algebra.TensorProduct.productMap χ y).toRingHom
        (specCoordinates c ξ)).Nonempty := by
  have h₁ {i : spec k B[X] ⟶ W} [IsOpenImmersion i.left] (hi : i ≫ p = specMap CAlgHom)
      {x : ((Scheme.schemePoints (CommRingCat.of k)).obj W).obj (CommAlgCat.of k K)}
      (hx : x ∈ characteristicPoints (pointsMap p) α χ ξ) {z : PrimeSpectrum K}
      (hz : Over.Hom.left (x : spec k K ⟶ W) z ∈ Set.range i.left) :
      (lineValues c α i (Algebra.TensorProduct.productMap χ y).toRingHom
        (specCoordinates c ξ)).Nonempty := by
    obtain ⟨h, hx⟩ := hx
    obtain ⟨g, hg⟩ := exists_factor_of_isOpenImmersion i (x : spec k K ⟶ W) (by
      rintro _ ⟨z', rfl⟩
      rwa [show z' = z from Subsingleton.elim (α := PrimeSpectrum K) z' z])
    obtain ⟨g, rfl⟩ := exists_specMap g
    refine ⟨g X, (isCharacteristic_comap_iff_mem_lineValues c hi g α χ ξ ?_ hg h).1 hx⟩
    refine specMap_injective (Eq.trans ?_ h)
    rw [← specMap_comp, ← hi, ← hg]
    exact (Category.assoc _ _ _).symm
  refine ⟨fun ⟨x, hx⟩ => ?_, ?_⟩
  · exact (hc (Over.Hom.left (x : spec k K ⟶ W) (default : PrimeSpectrum K))).imp (h₁ hi hx)
      (h₁ hj hx)
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · exact ⟨_, (mem_lineValues_iff c hi α χ ξ).1 hu⟩
    · exact ⟨_, (mem_lineValues_iff c hj α χ ξ).1 hu⟩

end Charts

end SatakeTheory.CoarseFunctor.Joint

end
