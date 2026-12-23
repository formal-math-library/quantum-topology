import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ChartFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.GapSections
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PointCharts

/-!
# Functions with one pole as sections

Let `W₀` be the complement of a point of a smooth projective curve and `W₁` a neighbourhood of the
point with a uniformiser `s` that has no other zeros there.  A function with a pole of order `m` at
the point and no other pole is a section over `W₀`.  If it has no zeros on `W₁`, then it is
`v * s ^ (-m)` there, with an invertible function `v`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_poleCharts_le`: small neighbourhoods with a uniformiser.
* `SatakeTheory.CoarseFunctor.exists_poleSections`: the sections.
-/

universe u

open AlgebraicGeometry CategoryTheory AlgebraicSet DerivedGeometry CurveField
open ClassicalLanglands.CurveBridge

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] [AlgebraicGeometry.IsIntegral X.left]

/-- **A uniformiser at a closed point of a curve without other zeros** on an affine neighbourhood
in a given affine open. -/
theorem exists_poleCharts_le [X.left.IsSeparated] (x : closedPoints X.left) {V : X.left.Opens}
    (hV : IsAffineOpen V) (hxV : x.1 ∈ V) :
    ∃ (W₀ W₁ : X.left.Opens) (s : Γ(X.left, W₁)) (hx : x.1 ∈ W₁), IsAffineOpen W₀ ∧
      IsAffineOpen W₁ ∧ (W₀ : Set X.left) = {x.1}ᶜ ∧ W₀ ⊔ W₁ = ⊤ ∧
        Nonempty (W₀ ⊓ W₁ : X.left.Opens) ∧ X.left.basicOpen s = W₀ ⊓ W₁ ∧
          Ideal.span {X.left.presheaf.germ W₁ x.1 hx s} =
            IsLocalRing.maximalIdeal (X.left.presheaf.stalk x.1) ∧ W₁ ≤ V := by
  obtain ⟨W₀, W₁, s, -, -, -, hx, h₀, h₁, hW₀, -, hne, hs, hs', -, -, -⟩ := exists_poleCharts x
  have hgen {U : X.left.Opens} (hU : (U : Set X.left).Nonempty) : genericPoint X.left ∈ U :=
    ((genericPoint_spec X.left).mem_open_set_iff U.2).2 (by simpa using hU)
  have hg := hgen (Set.nonempty_iff_ne_empty.2 fun h => hne (SetLike.coe_injective h))
  refine ⟨W₀, W₁ ⊓ V, restrictSections X inf_le_left s, ⟨hx, hxV⟩, h₀, h₁.inf hV, hW₀,
    top_unique fun y _ => ?_, ⟨_, hg.1, hg.2, hgen ⟨_, hxV⟩⟩, ?_, ?_, inf_le_right⟩
  · by_cases hy : y = x.1
    · exact Or.inr (hy ▸ ⟨hx, hxV⟩)
    · exact Or.inl (hW₀.ge hy)
  · refine (X.left.basicOpen_res s (homOfLE inf_le_left).op).trans ?_
    rw [hs]
    exact le_antisymm (fun y h => ⟨h.2.1, h.1⟩) fun y h => ⟨h.2, h.1, h.2.1⟩
  · rw [← hs']
    exact congrArg (fun a => Ideal.span {a})
      (X.left.presheaf.germ_res_apply (homOfLE inf_le_left) _ _ s)

variable {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  [IsDiscreteValuationRing (X.left.presheaf.stalk (ratPointImage x))]
  {W₀ W₁ : X.left.Opens} [hne : Nonempty (W₀ ⊓ W₁ : X.left.Opens)] {hx : ratPointImage x ∈ W₁}
  {s : Γ(X.left, W₁)}
  (hs : IsUniformizerAt x (X.left.presheaf.germ W₁ _ hx s))

/-- **A function with one pole as sections**: on the complement `W₀` of the point it is a section
`f`, and near the point it is `v * s ^ (-m)` with an invertible function `v`. -/
theorem exists_poleSections (hW₀ : (W₀ : Set X.left) = {ratPointImage x}ᶜ)
    (hs₁ : X.left.basicOpen s = W₀ ⊓ W₁) {U : X.left.Opens} (hU : W₁ ≤ U) {g : X.left.functionField}
    (hg₀ : g ≠ 0) {m : ℕ} (hg : letI := functionFieldAlgebra X.hom
      ord (toPlace X.hom ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩) g = -m ∧
        ∀ p : closedPoints X.left, p.1 ≠ ratPointImage x →
          0 ≤ ord (toPlace X.hom p) g ∧ (p.1 ∈ U ↔ ord (toPlace X.hom p) g = 0)) :
    ∃ (f : Γ(X.left, W₀)) (v : Γ(X.left, W₁)ˣ), X.left.basicOpen f = U ⊓ W₀ ∧
      restrictSections X inf_le_left f *
        restrictSections X (inf_le_right : W₀ ⊓ W₁ ≤ W₁) (s ^ m) =
          restrictSections X inf_le_right v.1 ∧
      HahnSeries.single (m : ℤ) 1 * hs.laurentExpansion g =
        HahnSeries.ofPowerSeries ℤ k (hs.expansion (X.left.presheaf.germ W₁ _ hx v.1)) := by
  let _ := functionFieldAlgebra X.hom
  have := isCurveField X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  let q : closedPoints X.left := ⟨ratPointImage x, isClosed_singleton_ratPointImage x⟩
  have : Nonempty W₁ := ⟨_, hx⟩
  have hsec (U : X.left.Opens) [Nonempty U] (z : X.left.functionField)
      (h : ∀ p : closedPoints X.left, p.1 ∈ U → 0 ≤ ord (toPlace X.hom p) z) :
      ∃ a : Γ(X.left, U), X.left.germToFunctionField U a = z :=
    exists_germToFunctionField_eq z fun p hp => by
      rcases eq_genericPoint_or_isClosed X.hom p with h' | hcl
      · exact mem_range_algebraMap_stalk_genericPoint h' z
      · exact (mem_toPlace_ring_iff X.hom ⟨p, hcl⟩ z).1 (mem_ring_of_ord_nonneg _ (h ⟨p, hcl⟩ hp))
  let t := X.left.germToFunctionField W₁ s
  have ht : hs.laurentExpansion t = HahnSeries.single 1 1 :=
    (laurentExpansion_germToFunctionField hs hx s).trans
      ((congrArg _ hs.expansion_self).trans HahnSeries.ofPowerSeries_X)
  have ht₀ : t ≠ 0 := fun h => by
    rw [h, map_zero] at ht
    exact one_ne_zero ((HahnSeries.single_eq_zero_iff (a := (1 : ℤ))).1 ht.symm)
  have htq : ord (toPlace X.hom q) t = 1 := by
    rw [← ord_toPlace, ← hs.order_laurentExpansion ht₀, ht, HahnSeries.order_single one_ne_zero]
  have hW (p : closedPoints X.left) : p.1 ∈ W₀ ↔ p ≠ q :=
    (Set.ext_iff.1 hW₀ p.1).trans
      ⟨fun h e => h (congrArg Subtype.val e), fun h e => h (Subtype.ext e)⟩
  have hgen : genericPoint X.left ∈ W₀ ⊓ W₁ :=
    ((genericPoint_spec X.left).mem_open_set_iff (W₀ ⊓ W₁).2).2
      (by simpa using hne.elim fun y => ⟨y.1, y.2⟩)
  have : Nonempty W₀ := ⟨_, hgen.1⟩
  have hg' (p : closedPoints X.left) (hp : p ≠ q) := hg.2 p fun h => hp (Subtype.ext h)
  have hunit (p : closedPoints X.left) (hp : p.1 ∈ W₁) : ord (toPlace X.hom p) (g * t ^ m) = 0 := by
    rw [ord_mul _ hg₀ (pow_ne_zero _ ht₀), ord_pow]
    rcases eq_or_ne p q with rfl | hpq
    · rw [hg.1, htq]
      omega
    · rw [(hg' p hpq).2.1 (hU hp),
        ((mem_basicOpen_iff_ord X.hom s p hp).1 (hs₁.ge ⟨(hW p).2 hpq, hp⟩)).2]
      omega
  obtain ⟨f, hf⟩ := hsec W₀ g fun p hp => (hg' p ((hW p).1 hp)).1
  obtain ⟨v, hv⟩ := hsec W₁ (g * t ^ m) fun p hp => (hunit p hp).ge
  obtain ⟨w, hw⟩ := hsec W₁ (g * t ^ m)⁻¹ fun p hp => by rw [ord_inv, hunit p hp, neg_zero]
  have hvu : IsUnit v := .of_mul_eq_one w (X.left.germToFunctionField_injective W₁ (by
    rw [map_mul, hv, hw, map_one, mul_inv_cancel₀ (mul_ne_zero hg₀ (pow_ne_zero _ ht₀))]))
  refine ⟨f, hvu.unit, ?_, ?_, ?_⟩
  · ext p
    rcases eq_genericPoint_or_isClosed X.hom p with rfl | hcl
    · exact iff_of_true ((Scheme.mem_basicOpen X.left f _ hgen.1).2
        (isUnit_iff_ne_zero.2 (hf ▸ hg₀))) ⟨hU hgen.2, hgen.1⟩
    · by_cases hp : p ∈ W₀
      · refine (mem_basicOpen_iff_ord X.hom f ⟨p, hcl⟩ hp).trans ?_
        rw [hf]
        exact ⟨fun h => ⟨(hg' ⟨p, hcl⟩ ((hW ⟨p, hcl⟩).1 hp)).2.2 h.2, hp⟩,
          fun h => ⟨hg₀, (hg' ⟨p, hcl⟩ ((hW ⟨p, hcl⟩).1 hp)).2.1 h.1⟩⟩
      · exact iff_of_false (fun h => hp (X.left.basicOpen_le f h)) fun h => hp h.2
  · refine X.left.germToFunctionField_injective (W₀ ⊓ W₁) ?_
    rw [map_mul, germToFunctionField_restrictSections, germToFunctionField_restrictSections,
      germToFunctionField_restrictSections, map_pow, hf, IsUnit.unit_spec, hv]
  · refine Eq.trans ?_ (laurentExpansion_germToFunctionField hs hx v)
    rw [hv, map_mul, map_pow, ht, mul_comm, HahnSeries.single_pow, nsmul_one, one_pow]

end SatakeTheory.CoarseFunctor

end
