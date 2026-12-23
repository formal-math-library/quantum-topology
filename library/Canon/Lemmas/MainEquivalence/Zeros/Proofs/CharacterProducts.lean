import Canon.Lemmas.MainEquivalence.CompactValues.UniformVanishing
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ShiftClasses
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.TensorClasses
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ImageClasses
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.AddedLabel
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.TupleIntegrals
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.CompactSources
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.RepeatedPoints

/-!
# Products with characters at the points of divisors

Let `σ` be a family of local systems over `T` and `K` a sheaf on the product of `T` and the stack of
lines. At the line of a divisor let it be the product of the values of a class `χ` at the points of
the divisor. Take a sheaf `r` on a perfect stack over `T`, whose product with `K` has a direct image
on the stack of lines that is bounded above near the lines of a degree. Then the products of `r`
with powers of the values of `χ`, of this total degree, have no sections in bounded degrees. The
values of `K` may differ by those of an invertible crystal on the curve.

## Main results

* `SatakeTheory.MainEquivalence.exists_colourMap`: colours as a functor.
* `SatakeTheory.MainEquivalence.exists_forall_subsingleton_hom`: the vanishing theorem.
* `SatakeTheory.MainEquivalence.exists_forall_subsingleton_hom_of_unit`: with an invertible crystal.
-/

noncomputable section

universe u

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry Limits Opposite Simplicial SSet
  ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement DerivedGeometry InfinityCat
  DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Vanishing SatakeTheory.Tori _root_.MainEquivalence

open Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

/-- Shifts are products with a class of sheaves on the point. -/
theorem exists_sheafClass_shift (k : Type u) [Field k] [CharZero k] (n : ℤ) :
    ∃ c : SheafClasses (point k), ∀ {Y : Prestack k} (M : StableHomotopy (isStableCategory_qcoh Y)),
      sheafClass (M⟦n⟧).as.as = sheafClass M.as.as * pullbackClass (toPoint Y) c := by
  have := quasicategory_dgAlgebra k
  obtain ⟨c, hc⟩ := exists_shift_iso_tensorClass k n
  refine ⟨c, fun {Y} M => ?_⟩
  obtain ⟨i⟩ := hc Y
  exact (sheafClass_eq_iff.2 ⟨i.app M⟩).trans (sheafClass_hoTensor _ M)

/-- **Colours as a functor** of the crystal on the tuples preserve colimits. -/
theorem exists_colourMap {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {T B : Prestack k}
    {κ : Type u} [Fintype κ] (σ : prod T (schemeDeRham X) ⟶ B) (v : κ → SheafClasses B) :
    ∃ Φ : (QCoh (tuplesDeRham X κ) : SSet.{u + 1}) ⟶ (QCoh T : SSet.{u + 1}),
      SSet.PreservesSmallColimits.{u} Φ ∧ ∀ N, IsColour σ v (hoObj N) (hoObj (Φ.app _ N)) := by
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := exists_integral X T κ
  obtain ⟨U, hU, eU⟩ := exists_tensorClass_eq_map (valuesClass σ v)
  refine ⟨underlyingPullback (prod.snd T (tuplesDeRham X κ)) ≫ U ≫ Φ,
    PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      (PresentableObj.preservesSmallColimits_comp hU hΦ), fun N => ?_⟩
  let F := inverseImage (prod.snd T (tuplesDeRham X κ))
  let Θ := StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _) U
  have e : valuesFunctor σ v = F ⋙ Θ := congrArg (F ⋙ ·) eU
  have h := adj.isUniversalArrowTo_unit (Θ.obj (F.obj (hoObj N)))
  exact ⟨_, (Functor.IsUniversalArrowTo.precomp_iff (eqToHom (congrArg (·.obj (hoObj N)) e)) _).2 h⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))}

/-- Bounds near the lines of a degree can be weakened. -/
theorem _root_.MainEquivalence.IsLENearDegree.mono
    {P : StableHomotopy (isStableCategory_qcoh (bunStack X (lineUnits k)).deRham)} {n d d' : ℤ}
    (h : IsLENearDegree P n d) (hd : d ≤ d') : IsLENearDegree P n d' :=
  fun ℓ _ hℓ _ q hq => (h ℓ hℓ q hq).imp fun _ hf => ⟨hf.1, fun ℓ' _ g hℓ' hg =>
    (DerivedCategory.isLE_iff _ _).2 fun i hi =>
      (DerivedCategory.isLE_iff _ _).1 (hf.2 ℓ' g hℓ' hg) i (hd.trans_lt hi)⟩

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom]

/-- Compact generators of the crystals on the tuples of points, with the vanishing theorem for the
products with characters. -/
theorem exists_generators_subsingleton_hom (x : point k ⟶ schemeDeRham X) {ι : Type u} [Fintype ι]
    (b : ι → ℕ) : ∃ (J : Type u) (N : J → (QCoh (tuplesDeRham X ι) : SSet.{u + 1}) _⦋0⦌),
      (∀ j, SSet.IsCardinalCompact.{u} Cardinal.aleph0 (N j)) ∧
      (∀ M : qcohHo.obj (op (tuplesDeRham X ι)), (∀ j, Subsingleton (hoObj (N j) ⟶ M)) →
        IsZero M) ∧
      ∀ j (i : ℤ), ∃ d : ℤ, ∀ {T B : Prestack k} {σ : prod T (schemeDeRham X) ⟶ B}
        {χ : SheafClasses B} {K : SheafClasses (prod T (bunStack X (lineUnits k)).deRham)},
        (∀ (κ : Type u) [Fintype κ], pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) K =
          valuesClass σ fun _ => χ) →
        ∀ {Y : Prestack k}, IsPerfectArtinStack Y → ∀ (g : Y ⟶ T) {r P},
        IsImageClass (prod.snd Y (bunStack X (lineUnits k)).deRham)
          (pullbackClass (prod.fst Y _) r * pullbackClass (prod.map g (𝟙 _)) K) (sheafClass P) →
        ∀ n : ℕ, IsLENearDegree (hoObj P) (n + ∑ i, b i : ℕ) d → ∀ {E M},
        IsColour σ (fun i => χ ^ b i) (hoObj (N j)) (hoObj E) →
        sheafClass M = r * pullbackClass g
          (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n * sheafClass E) →
        Subsingleton ((shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) i).obj
          (hoObj (structureSheaf Y)) ⟶ hoObj M) := by
  have := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  have : Smooth X.hom := SmoothOfRelativeDimension.smooth 1 _
  let W := tuplesDeRham X ι
  obtain ⟨S, q, hq, Q, E, ⟨_⟩, hQ⟩ := exists_dualityCover_tuplesDeRham X hm ι
  obtain ⟨J, N', hN', hdet, hgen⟩ := hQ.exists_generators (E := E) hq
  refine ⟨J, N', hN', hdet, fun j i => ?_⟩
  obtain ⟨A, A', η', ⟨_⟩, hη'⟩ := hgen j
  obtain ⟨N, η, hη⟩ := exists_inducedSheaf hq A
  let _ := BraidedCategory.exactPairing_swap A' A
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh W)
    (isCocomplete_qcoh W)
  obtain ⟨d, hd⟩ := exists_forall_isLENearDegree_hom_eq_zero (X := X) (ObjectProperty.le_shift
    (factorsFiniteSums.{u} (StableHomotopy (isStableCategory_qcoh W))) i _
      ((StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh W) N).1
        (isCardinalCompact_inducedSheaf hq A A' hη)))
  refine ⟨d, fun {T B σ χ K} hK {Y} hY g {r P} hP n hn {E M} hE hM => ?_⟩
  obtain ⟨κ, _, s, hs, hs'⟩ := exists_repeatedPoints x n b
  rw [← hs] at hn
  have h := hd s hn
  let v := s ≫ divisorOfTuple X κ
  let c := r * pullbackClass g (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n)
  let f := pullbackClass (prod.fst Y W) c *
    pullbackClass (prod.map g (𝟙 W)) (valuesClass σ fun i => χ ^ b i)
  have e₁ : pullbackClass (prod.map g (𝟙 W)) (pullbackClass (prod.map (𝟙 _) v) K) =
      pullbackClass (prod.fst Y W) (pullbackClass g
        (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n)) *
        pullbackClass (prod.map g (𝟙 W)) (valuesClass σ fun i => χ ^ b i) := by
    have h : prod.map (𝟙 T) v =
        prod.map (𝟙 _) s ≫ prod.map (𝟙 _) (divisorOfTuple X κ) := by
      rw [Prestack.prod.map_map, Category.id_comp]
    rw [h, ← pullbackClass_pullbackClass, hK, hs', map_mul, pullbackClass_pullbackClass,
      pullbackClass_pullbackClass, Prestack.prod.map_fst]
  have h₁ : IsImageClass (prod.snd Y W) f (pullbackClass v (sheafClass P)) := by
    have h := hP.pullback hY v
    have e₂ : prod.map (𝟙 Y) v ≫ prod.map g (𝟙 _) = prod.map g (𝟙 W) ≫ prod.map (𝟙 _) v := by
      rw [Prestack.prod.map_map, Prestack.prod.map_map, Category.id_comp, Category.id_comp,
        Category.comp_id, Category.comp_id]
    rwa [map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass, e₂,
      ← pullbackClass_pullbackClass (prod.map g (𝟙 W)), e₁, Prestack.prod.map_fst, Category.comp_id,
      ← mul_assoc, ← map_mul] at h
  have h₂ := (isColour_hoObj_iff.1 hE).mul_pullback
    (isUniversallyLeftAdjointable_prodFst_tuplesDeRham (S := T) X ι)
    (leftFibrations_points_prodFst _ _) (isPullback_prodMap_fst g _) c
  have h₃ : IsPushedClass (prod.fst Y W) (f * pullbackClass (prod.snd Y W) (sheafClass (N' j)))
      (sheafClass M) := by
    rw [map_mul, pullbackClass_pullbackClass, Prestack.prod.map_snd, Category.comp_id, mul_comm,
      ← mul_assoc] at h₂
    have e₃ : sheafClass M = pullbackClass g (sheafClass E) * c := by
      rw [hM, map_mul, ← mul_assoc, mul_comm]
    exact e₃ ▸ h₂
  obtain ⟨u, hu⟩ := exists_sheafClass_shift k i
  let O := hoObj (structureSheaf Y)
  obtain ⟨e⟩ := nonempty_homEquiv_of_isPushedClass hq hQ hη hη' (f := f)
    (M := (toSheafColours Y).obj (hoObj M)) (B := (toSheafColours Y).obj
      ((shiftFunctor (StableHomotopy (isStableCategory_qcoh Y)) i).obj O))
    (U := (toSheafColours W).obj ((shiftFunctor (StableHomotopy (isStableCategory_qcoh W)) i).obj
      (hoObj N))) (D := (toSheafColours W).obj ((sheafPullback v).obj (hoObj P))) h₃
    (c := u) (by rwa [pullbackClass_sheafClass] at h₁)
    ((hu O).trans ((congrArg (· * _) (sheafClass_structureSheaf Y)).trans (one_mul _)))
    (hu (hoObj N))
  have (Z : Prestack k) : (toSheafColours Z).IsEquivalence :=
    InfinityCat.Operators.isEquivalence_underlyingToColours (sheafTensor Z)
  exact (Functor.FullyFaithful.ofFullyFaithful (toSheafColours Y)).homEquiv.subsingleton_congr.2
    (e.subsingleton_congr.2 ((Functor.FullyFaithful.ofFullyFaithful
      (toSheafColours W)).homEquiv.subsingleton_congr.1 h))

/-- **Products with characters** at the points of divisors have no maps from the structure sheaf if
a direct image is low near the lines of their degree. -/
theorem exists_forall_subsingleton_hom (x : point k ⟶ schemeDeRham X) {ι : Type u} [Fintype ι]
    (b : ι → ℕ) {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))}
    (hN : factorsFiniteSums.{u} _ N) (i : ℤ) : ∃ d : ℤ, ∀ {T B : Prestack k}
      {σ : prod T (schemeDeRham X) ⟶ B} {χ : SheafClasses B}
      {K : SheafClasses (prod T (bunStack X (lineUnits k)).deRham)},
      (∀ (κ : Type u) [Fintype κ], pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) K =
        valuesClass σ fun _ => χ) →
      ∀ {Y : Prestack k}, IsPerfectArtinStack Y → ∀ (g : Y ⟶ T) {r P},
      IsImageClass (prod.snd Y (bunStack X (lineUnits k)).deRham)
        (pullbackClass (prod.fst Y _) r * pullbackClass (prod.map g (𝟙 _)) K) (sheafClass P) →
      ∀ n : ℕ, IsLENearDegree (hoObj P) (n + ∑ i, b i : ℕ) d →
      ∀ {E : StableHomotopy (isStableCategory_qcoh T)}
        {M : StableHomotopy (isStableCategory_qcoh Y)},
      IsColour σ (fun i => χ ^ b i) N E →
      sheafClass M.as.as = r * pullbackClass g
        (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n * sheafClass E.as.as) →
      Subsingleton ((unitObject Y)⟦i⟧ ⟶ M) := by
  obtain ⟨J, G, hG, hG', h⟩ := exists_generators_subsingleton_hom x b
  let W := tuplesDeRham X ι
  have hW := isStableCategory_qcoh W
  obtain ⟨_, hp⟩ := exists_isPresentable_qcoh_tuplesDeRham X ι
  have : LocallySmall.{u} (StableHomotopy hW) := locallySmall_hoFunctor hp.2.1
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := hW) (isCocomplete_qcoh W)
  let A (d : ℤ) : ObjectProperty (StableHomotopy hW ⥤ AddCommGrpCat) :=
    fun H => ∃ (T B : Prestack k) (σ : prod T (schemeDeRham X) ⟶ B) (χ : SheafClasses B)
      (K : SheafClasses (prod T (bunStack X (lineUnits k)).deRham))
      (Y : Prestack k) (g : Y ⟶ T) (r : SheafClasses Y)
      (P : (QCoh (bunStack X (lineUnits k)).deRham : SSet.{u + 1}) _⦋0⦌) (n : ℕ)
      (Φ : (QCoh W : SSet.{u + 1}) ⟶ (QCoh Y : SSet.{u + 1})),
      (∀ (κ : Type u) [Fintype κ], pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) K =
        valuesClass σ fun _ => χ) ∧ IsPerfectArtinStack Y ∧
      IsImageClass (prod.snd Y (bunStack X (lineUnits k)).deRham)
        (pullbackClass (prod.fst Y _) r * pullbackClass (prod.map g (𝟙 _)) K) (sheafClass P) ∧
      IsLENearDegree (hoObj P) (n + ∑ i, b i : ℕ) d ∧ SSet.PreservesSmallColimits.{u} Φ ∧
      (∀ N, ∃ E, IsColour σ (fun i => χ ^ b i) (hoObj N) (hoObj E) ∧
        sheafClass (Φ.app _ N) = r * pullbackClass g
          (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n * sheafClass E)) ∧
      H = StableHomotopy.map hW (isStableCategory_qcoh Y) Φ ⋙
        preadditiveCoyoneda.obj (op (unitObject Y))
  have hA : Monotone A := fun d d' hd H => by
    rintro ⟨T, B, σ, χ, K, Y, g, r, P, n, Φ, h₁, h₂, h₃, h₄, h₅⟩
    exact ⟨T, B, σ, χ, K, Y, g, r, P, n, Φ, h₁, h₂, h₃, h₄.mono hd, h₅⟩
  have hA' (d H) (h : A d H) : H.IsHomological := by
    obtain ⟨T, B, σ, χ, K, Y, g, r, P, n, Φ, -, -, -, -, hΦ, -, rfl⟩ := h
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hW)
      (hD := isStableCategory_qcoh Y) hΦ
    infer_instance
  have hA'' (j) (n : ℤ) :
      ∃ d, ∀ H, A d H → IsZero (H.obj ((hoObj (G j) : StableHomotopy hW)⟦n⟧)) := by
    obtain ⟨d, hd⟩ := h j (-n)
    refine ⟨d, fun H hH => ?_⟩
    obtain ⟨T, B, σ, χ, K, Y, g, r, P, m, Φ, h₁, h₂, h₃, h₄, hΦ, h₅, rfl⟩ := hH
    obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hW)
      (hD := isStableCategory_qcoh Y) hΦ
    obtain ⟨E, hE, hE'⟩ := h₅ (G j)
    exact (Triangulated.CompactThick.isZero_coyoneda_shift_iff _ (neg_add_cancel n)).2
      (hd h₁ h₂ g h₃ m h₄ hE hE')
  obtain ⟨d, hd⟩ := Triangulated.CompactThick.exists_forall_isZero_of_factorsFiniteSums
    (fun j => (StableHomotopy.isCardinalCompact_iff (isCocomplete_qcoh W) _).1 (hG j))
    (fun M hM => hG' M fun j => ⟨fun f f' => by
      let e := (shiftFunctorZero (StableHomotopy hW) ℤ).app (hoObj (G j))
      exact (cancel_epi e.hom).1 ((hM j 0 (e.hom ≫ f)).trans (hM j 0 (e.hom ≫ f')).symm)⟩)
    hA hA' hA'' hN (-i)
  refine ⟨d, fun {T B σ χ K} hK {Y} hY g {r P} hP n hn {E M} hE hM => ?_⟩
  let c := r * pullbackClass g (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n)
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_colourMap σ fun i => χ ^ b i
  obtain ⟨U, hU, eU⟩ := exists_tensorClass_eq_map c
  let Ψ := Φ ≫ underlyingPullback g ≫ U
  have hΨ : SSet.PreservesSmallColimits.{u} Ψ := PresentableObj.preservesSmallColimits_comp hΦ
    (PresentableObj.preservesSmallColimits_comp (preservesSmallColimits_underlyingPullback_field _)
      hU)
  have hΨ' (N) : sheafClass (Ψ.app _ N) = r * pullbackClass g
      (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n * sheafClass (Φ.app _ N)) := by
    have h := sheafClass_hoTensor c (hoObj ((underlyingPullback g).app _ (Φ.app _ N)))
    rw [hoTensor, eU] at h
    rw [map_mul, ← mul_assoc, mul_comm, pullbackClass_sheafClass]
    exact h
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map (hC := hW)
    (hD := isStableCategory_qcoh Y) hΨ
  have key := (Triangulated.CompactThick.isZero_coyoneda_shift_iff _ (add_neg_cancel i)).1
    (hd _ ⟨T, B, σ, χ, K, Y, g, r, P, n, Ψ, hK, hY, hP, hn, hΨ, fun N => ⟨_, hΦ' N, hΨ' N⟩, rfl⟩)
  obtain ⟨ξ, hξ⟩ := hE
  obtain ⟨ξ', hξ'⟩ := hΦ' N.as.as
  obtain ⟨e⟩ := nonempty_iso_of_isUniversalArrowTo (Iso.refl _) hξ' hξ
  obtain ⟨e'⟩ : Nonempty (hoObj (Ψ.app _ N.as.as) ≅ M) := sheafClass_eq_iff.1 <| by
    rw [hM, ← sheafClass_eq_iff.2 ⟨e⟩]
    exact hΨ' _
  exact e'.homToEquiv.subsingleton_congr.1 key

/-- **Products with characters**, if the values at the points of divisors differ by those of an
invertible crystal on the curve. -/
theorem exists_forall_subsingleton_hom_of_unit {x : point k ⟶ schemeDeRham X} {ι : Type u}
    [Fintype ι] (b : ι → ℕ) {N : StableHomotopy (isStableCategory_qcoh (tuplesDeRham X ι))}
    (hN : factorsFiniteSums.{u} _ N) (i : ℤ) {ℓ : (SheafClasses (schemeDeRham X))ˣ}
    (hℓ : pullbackClass x (ℓ : SheafClasses (schemeDeRham X)) = 1) : ∃ d : ℤ, ∀ {T B : Prestack k}
      {σ : prod T (schemeDeRham X) ⟶ B} {χ : SheafClasses B}
      {K : SheafClasses (prod T (bunStack X (lineUnits k)).deRham)},
      (∀ (κ : Type u) [Fintype κ], pullbackClass (prod.map (𝟙 _) (divisorOfTuple X κ)) K =
        valuesClass (𝟙 _) fun _ => pullbackClass σ χ * pullbackClass (prod.snd T _) ℓ) →
      ∀ {Y : Prestack k}, IsPerfectArtinStack Y → ∀ (g : Y ⟶ T) {r P},
      IsImageClass (prod.snd Y (bunStack X (lineUnits k)).deRham)
        (pullbackClass (prod.fst Y _) r * pullbackClass (prod.map g (𝟙 _)) K) (sheafClass P) →
      ∀ n : ℕ, IsLENearDegree (hoObj P) (n + ∑ i, b i : ℕ) d →
      ∀ {E : StableHomotopy (isStableCategory_qcoh T)}
        {M : StableHomotopy (isStableCategory_qcoh Y)},
      IsColour σ (fun i => χ ^ b i) N E →
      sheafClass M.as.as = r * pullbackClass g
        (pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ ^ n * sheafClass E.as.as) →
      Subsingleton ((unitObject Y)⟦i⟧ ⟶ M) := by
  let W := tuplesDeRham X ι
  have := FurtherTheory.StableHomotopy.hasCoproducts.{u, u + 1} (hC := isStableCategory_qcoh W)
    (isCocomplete_qcoh W)
  let c : (SheafClasses W)ˣ := ∏ i, Units.map (pullbackClass (entryPoint X i)) (ℓ⁻¹ ^ b i)
  let F := hoTensor (c : SheafClasses W)
  have : F.IsEquivalence := Tori.isEquivalence_tensorClass c
  have hc : (∏ i, pullbackClass (entryPoint X i) ((ℓ : SheafClasses _) ^ b i)) * c = 1 := by
    rw [Units.coe_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun i _ => (map_mul _ _ _).symm.trans ((congrArg _ ?_).trans
      (map_one (pullbackClass (entryPoint X i))))
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.mul_inv]
  have : F.asEquivalence.functor.Additive := inferInstanceAs (hoTensor _).Additive
  have hN' : factorsFiniteSums.{u} _ (F.obj N) :=
    have := F.asEquivalence.inverse_additive
    Triangulated.factorsFiniteSums_obj F.asEquivalence.toAdjunction hN
  obtain ⟨d, hd⟩ := exists_forall_subsingleton_hom x b hN' i
  refine ⟨d, fun {T B σ χ K} hK {Y} hY g {r P} hP n hn {E M} hE hM =>
    hd hK hY g hP n hn (E := E) ?_ ?_⟩
  · have e : valuesClass (𝟙 (prod T (schemeDeRham X)))
        (fun i => (pullbackClass σ χ * pullbackClass (prod.snd T _) (ℓ : SheafClasses _)) ^ b i) *
          pullbackClass (prod.snd _ _) (sheafClass (F.obj N).as.as) =
        valuesClass σ (fun i => χ ^ b i) * pullbackClass (prod.snd _ _) (sheafClass N.as.as) := by
      have h (i : ι) : pullbackClass (prod.map (𝟙 T) (entryPoint X i) ≫ 𝟙 _)
          ((pullbackClass σ χ * pullbackClass (prod.snd T _) (ℓ : SheafClasses _)) ^ b i) =
          pullbackClass (prod.map (𝟙 T) (entryPoint X i) ≫ σ) (χ ^ b i) *
            pullbackClass (prod.snd T W) (pullbackClass (entryPoint X i) (ℓ ^ b i)) := by
        rw [Category.comp_id, mul_pow, map_mul, ← map_pow, ← map_pow, pullbackClass_pullbackClass,
          pullbackClass_pullbackClass, pullbackClass_pullbackClass, Prestack.prod.map_snd]
      rw [sheafClass_hoTensor, valuesClass, Finset.prod_congr rfl fun i _ => h i,
        Finset.prod_mul_distrib, ← map_prod, mul_assoc, ← map_mul]
      refine congrArg (_ * pullbackClass _ ·) ?_
      rw [mul_left_comm, hc, mul_one]
    exact isColour_hoObj_iff.2 (e ▸ isColour_hoObj_iff.1 hE)
  · have e : pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ 𝟙 _)
        (pullbackClass σ χ * pullbackClass (prod.snd T _) (ℓ : SheafClasses _)) =
        pullbackClass (prod.lift (𝟙 T) (toPoint T ≫ x) ≫ σ) χ := by
      rw [Category.comp_id, map_mul, pullbackClass_pullbackClass, pullbackClass_pullbackClass,
        Prestack.prod.lift_snd, ← pullbackClass_pullbackClass (toPoint T) x, hℓ, map_one, mul_one]
    rw [hM, e]

end SatakeTheory.MainEquivalence

end
