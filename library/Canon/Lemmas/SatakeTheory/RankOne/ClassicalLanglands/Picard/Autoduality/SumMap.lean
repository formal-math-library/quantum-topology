import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Criterion
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.SumMapPoint
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.SumMapOpen
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Projectivity.FiniteClasses
import Canon.Lemmas.SatakeTheory.RankOne.GroundPoint

/-!
# The sum map of a curve to its Jacobian is generically injective up to order

Let `J` represent the degree zero part of the Picard functor of a pointed curve, with addition the
tensor product and `f` the Abel-Jacobi map. Over a non-empty open of `J`, two families of `g`
rational points of the curve with one sum differ by a permutation, and avoid the base point.

## Main results

* `ClassicalLanglands.Picard.TwoChartCover.exists_opens_powerSum_injective`.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace BeilinsonDrinfeld
open MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard
open _root_.ClassicalLanglands.Picard.TwoChartCurve

variable {k : Type u} [Field k]

/-- The points of the two charts off the overlap are finitely many. -/
theorem TwoChartCurve.finite_setOf_boundary (C : TwoChartCurve k) :
    {p : (C.A₁ →ₐ[k] k) ⊕ (C.A₀ →ₐ[k] k) |
      ¬ p.elim (fun e ↦ e C.s ≠ 0) (fun e ↦ e C.t ≠ 0)}.Finite := by
  refine ((finite_setOf_apply_s_eq_zero (C := C)).image Sum.inl |>.union
    ((finite_setOf_apply_s_eq_zero (C := C.swap)).image Sum.inr)).subset ?_
  rintro (e | e) h
  exacts [.inl ⟨e, not_not.1 h, rfl⟩, .inr ⟨e, not_not.1 h, rfl⟩]

namespace TwoChartCover

variable [IsAlgClosed k] {X J : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  [GrpObj J] [IsCommMonObj J] [IrreducibleSpace J.left]

/-- **Generic injectivity of the sum map**: over a non-empty open of the Jacobian two families of
`h¹(O)` rational points with one sum differ by a permutation, and none is the base point. -/
theorem exists_opens_powerSum_injective (C : TwoChartCover X.hom)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (f : X ⟶ J)
    (r : (picardDegreeFunctor x 0).RepresentableBy J)
    {j : ∀ i : C.toTwoChartCurve.ChartIndex 0, specOver k i.ring ⟶ J}
    (hj : ∀ i, IsOpenImmersion (j i).left) (hju : ∀ i, r.homEquiv (j i) = C.chartPoint x i)
    (hmul : ∀ (a b : specOver k k ⟶ J) (c c' : C.toTwoChartCurve.BundleClass k),
      C.classAt x c = (r.homEquiv a).1 → C.classAt x c' = (r.homEquiv b).1 →
        C.classAt x (c * c') = (r.homEquiv (a * b)).1)
    (hf : ∀ y : specOver k k ⟶ X, C.classAt x
      (BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint y) /
        BundleClass.ofPoint C.toTwoChartCurve (C.rationalPoint (toUnit _ ≫ x))) =
      (r.homEquiv (y ≫ f)).1)
    (I : Type u) [Fintype I]
    (hI : Fintype.card I = (Bundle.trivial C.toTwoChartCurve k).h1) :
    ∃ U : J.left.Opens, Nonempty U ∧ ∀ z₁ z₂ : 𝟙_ _ ⟶ power X I,
      z₁ ≫ powerSum f I = z₂ ≫ powerSum f I → (∀ p, (z₁ ≫ powerSum f I).left p ∈ U) →
        (∃ e : Equiv.Perm I, z₁ ≫ powerMap X e = z₂) ∧ ∀ i, BeilinsonDrinfeld.coord z₁ i ≠ x := by
  classical
  let C₂ := C.toTwoChartCurve
  let u : specOver k k ⟶ 𝟙_ _ := toUnit _
  obtain ⟨s, hsu, -⟩ := SatakeTheory.RankOne.exists_groundPoint k
  let c₀ := BundleClass.ofPoint C₂ (C.rationalPoint (u ≫ x))
  have := C₂.infinite_point
  obtain ⟨q⟩ : Nonempty (C₂.A →ₐ[k] k) := inferInstance
  let B : Set ((C₂.A₁ →ₐ[k] k) ⊕ (C₂.A₀ →ₐ[k] k)) :=
    {p | ¬ p.elim (fun e ↦ e C₂.s ≠ 0) (fun e ↦ e C₂.t ≠ 0)} ∪
      {.inl (q.comp C₂.i₁), C.rationalPoint (u ≫ x)}
  have : Finite B := (C₂.finite_setOf_boundary.union (Set.toFinite _)).to_subtype
  obtain ⟨U, hU, hUh⟩ := C.exists_opens_h1_eq_zero x r hj hju
    (fun p : B ↦ c₀ ^ Fintype.card I / BundleClass.ofPoint C₂ p.1) fun p ↦ by
      have h₁ : (c₀ ^ Fintype.card I).euler =
          (1 : C₂.BundleClass k).euler + Fintype.card I := by
        have := BundleClass.euler_prod_map_ofPoint (C := C₂)
          (List.replicate (Fintype.card I) (C.rationalPoint (u ≫ x)))
        rwa [List.map_replicate, List.prod_replicate, List.length_replicate] at this
      have h₂ := BundleClass.euler_mul_ofPoint
        (c₀ ^ Fintype.card I / BundleClass.ofPoint C₂ p.1) p.1
      rw [div_mul_cancel, h₁, BundleClass.euler_one, Bundle.euler_trivial] at h₂
      have : Fintype.card I = (Bundle.trivial C₂ k).h1 := hI
      omega
  have hone : C.classAt x (1 : C₂.BundleClass k) = (r.homEquiv (1 : specOver k k ⟶ J)).1 := by
    obtain ⟨c, hc⟩ := C.classAt_surjective x (r.homEquiv (1 : specOver k k ⟶ J)).1
    have h := hmul 1 1 c c hc hc
    rw [_root_.one_mul, ← hc] at h
    exact (left_eq_mul.1 (C.classAt_injective x h).symm) ▸ hc
  -- the class of a sum
  have hsum : ∀ z : 𝟙_ _ ⟶ power X I,
      C.classAt x ((∏ i, BundleClass.ofPoint C₂ (C.rationalPoint (u ≫ BeilinsonDrinfeld.coord z i)))
        /
        c₀ ^ Fintype.card I) = (r.homEquiv (u ≫ z ≫ powerSum f I)).1 := fun z ↦ by
    let φ : (power X I ⟶ J) →* (specOver k k ⟶ J) :=
      { toFun := fun g ↦ (u ≫ z) ≫ g
        map_one' := comp_one _
        map_mul' := comp_mul _ }
    rw [← Category.assoc, show (u ≫ z) ≫ powerSum f I =
      φ (∏ i, BeilinsonDrinfeld.coord (𝟙 (power X I)) i ≫ f) from rfl, map_prod, ← Finset.card_univ,
      ← Finset.prod_const, ← Finset.prod_div_distrib]
    induction (Finset.univ : Finset I) using Finset.induction_on with
    | empty => simpa using hone
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      refine hmul _ _ _ _ ?_ ih
      rw [show φ (BeilinsonDrinfeld.coord (𝟙 (power X I)) i ≫ f) =
        (u ≫ BeilinsonDrinfeld.coord z i) ≫ f by
        change (u ≫ z) ≫ BeilinsonDrinfeld.coord (𝟙 (power X I)) i ≫ f = _
        rw [← Category.assoc (u ≫ z), ← coord_comp, Category.comp_id, coord_comp]]
      exact hf (u ≫ BeilinsonDrinfeld.coord z i)
  refine ⟨U, hU.to_subtype, fun z₁ z₂ heq hmem ↦ ?_⟩
  let a := ∏ i, BundleClass.ofPoint C₂ (C.rationalPoint (u ≫ BeilinsonDrinfeld.coord z₁ i))
  have ha' : a = ∏ i, BundleClass.ofPoint C₂ (C.rationalPoint (u ≫ BeilinsonDrinfeld.coord z₂ i)) :=
    div_left_injective (C.classAt_injective x ((hsum z₁).trans (heq ▸ (hsum z₂).symm)))
  have hB : ∀ p ∈ B, (a / BundleClass.ofPoint C₂ p).h1 = 0 := fun p hp ↦ by
    have h := hUh (u ≫ z₁ ≫ powerSum f I) (fun w ↦ hmem (u.left w)) _ (hsum z₁) ⟨p, hp⟩
    rwa [div_mul_div_cancel] at h
  obtain ⟨g, g', hg, hg', σ, hσ⟩ := BundleClass.exists_eq_map_of_h1_eq_zero (C := C₂) (q := q)
    (fun p hp ↦ .inl hp) (.inr (.inl rfl)) hB hI rfl ha'
  refine ⟨⟨σ, power_hom_ext fun i ↦ ?_⟩, fun i hi ↦ ?_⟩
  · have h : u ≫ BeilinsonDrinfeld.coord z₂ i = u ≫ BeilinsonDrinfeld.coord z₁ (σ i) :=
      Over.OverMorphism.ext (by
      rw [C.left_eq_of_rationalPoint_elim (hg' i), C.left_eq_of_rationalPoint_elim (hg (σ i)),
        hσ i])
    rw [coord_comp_powerMap, ← Category.id_comp (BeilinsonDrinfeld.coord z₁ (σ i)), ← hsu,
      Category.assoc, ← h,
      ← Category.assoc, hsu, Category.id_comp]
  · have hl :
      (((Finset.univ.toList.map fun j ↦ C.rationalPoint (u ≫ BeilinsonDrinfeld.coord z₁ j)).length :
      ℕ) : ℤ) =
        (Bundle.trivial C₂ k).h1 := by
      rw [List.length_map, Finset.length_toList, Finset.card_univ, hI]
    refine BundleClass.ofPoint_ne_of_h1_eq_zero hl (q := C.rationalPoint (u ≫ x)) ?_
      (List.mem_map.2 ⟨i, Finset.mem_toList.2 (Finset.mem_univ i), rfl⟩) (by rw [hi])
    rw [List.map_map, Finset.prod_map_toList]
    exact hB _ (.inr (.inr rfl))

end TwoChartCover

end SatakeTheory.RankOne.ClassicalLanglands.Picard
