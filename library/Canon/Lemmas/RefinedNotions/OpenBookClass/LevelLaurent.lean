/-
Complexes that are copies of the complex of all levels.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact
import Canon.Lemmas.HeegaardFloer.CanonicalOrientation.Laurent
import Canon.Lemmas.HeegaardFloer.PolynomialHomology

/-!
# Copies of the complex of all levels

When the homology of the complex spanned by all pairs of a generator and a level is `ℤ[U, U⁻¹]` over
`ℤ[U]`, every complex that is a copy of it has the homology of Laurent polynomials, a map of the
basis that lowers all levels by `k` acting as `U ^ k`.

## Main result

* `RefinedNotions.hasLaurentHomology_of_levelHomology`
-/

open scoped Polynomial LaurentPolynomial
open Set HeegaardFloer FloerAnalysis.FlavourLevels
open HeegaardFloer.PolynomialHomology

noncomputable section

namespace RefinedNotions

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R G : Type*) [CommRing R] (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} (hf : ∀ x y, {n | c x y n ≠ 0}.Finite)
  (hneg : ∀ x y n, n < 0 → c x y n = 0)
  (h : Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[ℤ[X]] ℤ[T;T⁻¹]))

/-- The pair of a generator and the level lowered by `k`. -/
private def lower (k : ℤ) (p : G × Flavour.infinity.levels) : G × Flavour.infinity.levels :=
  (p.1, ⟨p.2 - k, trivial⟩)

omit [Finite G] in
private theorem levelShift_eq (k : ℤ) (v : G × Flavour.infinity.levels →₀ ℤ) :
    levelShift ℤ G (-k) Flavour.infinity.levels Flavour.infinity.levels v =
      v.mapDomain (lower k) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, Finsupp.mapDomain_zero]
  | add v w hv hw => rw [map_add, hv, hw, Finsupp.mapDomain_add]
  | single p r =>
    rw [levelShift, Finsupp.linearCombination_single,
      dif_pos (show (p.2 : ℤ) + -k ∈ Flavour.infinity.levels from trivial), Finsupp.smul_single,
      smul_eq_mul, mul_one, Finsupp.mapDomain_single]
    rfl

include hf in
/-- The shifts of all levels are chain maps. -/
private theorem levelShift_levelDifferential (k : ℤ) (v : G × Flavour.infinity.levels →₀ ℤ) :
    levelShift ℤ G (-k) Flavour.infinity.levels Flavour.infinity.levels
        (levelDifferential c Flavour.infinity.levels v) =
      levelDifferential c Flavour.infinity.levels
        (levelShift ℤ G (-k) Flavour.infinity.levels Flavour.infinity.levels v) := by
  have hD (p : G × Flavour.infinity.levels) (r : ℤ) :
      levelDifferential c Flavour.infinity.levels (Finsupp.single p r) =
        r • (∑ᶠ q : G × Flavour.infinity.levels,
          Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))) :=
    Finsupp.linearCombination_single ℤ r p
  rw [levelShift_eq, levelShift_eq]
  induction v using Finsupp.induction_linear with
  | zero => simp only [map_zero, Finsupp.mapDomain_zero]
  | add v w hv hw => simp only [map_add, Finsupp.mapDomain_add, hv, hw]
  | single p r =>
    have hs : (Function.support fun q : G × Flavour.infinity.levels =>
        Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))).Finite := by
      refine (Set.finite_iUnion fun y => (hf p.1 y).image fun n =>
        (y, (⟨(p.2 : ℤ) - n, trivial⟩ : Flavour.infinity.levels))).subset fun q hq => ?_
      refine Set.mem_iUnion.2 ⟨q.1, (p.2 : ℤ) - q.2, fun h0 => hq ?_, ?_⟩
      · exact (congrArg (Finsupp.single q) h0).trans (Finsupp.single_zero _)
      · exact Prod.ext rfl (Subtype.ext (sub_sub_cancel _ _))
    rw [Finsupp.mapDomain_single, hD, hD]
    refine (Finsupp.mapDomain_smul r _).trans (congrArg (r • ·) ?_)
    refine (AddMonoidHom.map_finsum (Finsupp.mapDomain.addMonoidHom (lower k)) hs).trans ?_
    refine finsum_eq_of_bijective (lower k) (Function.bijective_iff_has_inverse.2 ⟨lower (-k),
      fun q => Prod.ext rfl (Subtype.ext (show (q.2 : ℤ) - k - -k = q.2 by ring)),
      fun q => Prod.ext rfl (Subtype.ext (show (q.2 : ℤ) - -k - k = q.2 by ring))⟩) fun q => ?_
    change Finsupp.mapDomain (lower k) (Finsupp.single q (c p.1 q.1 ((p.2 : ℤ) - q.2))) =
      Finsupp.single (lower k q) (c p.1 q.1 (((p.2 : ℤ) - k) - ((q.2 : ℤ) - k)))
    rw [Finsupp.mapDomain_single, sub_sub_sub_cancel_right]

include hf hneg h

/-- The classes of the cycles of the complex of all levels, as combinations of exponents. -/
private theorem exists_levelValue :
    ∃ e : LinearMap.ker (levelDifferential c Flavour.infinity.levels) →ₗ[ℤ] (ℤ →₀ ℤ),
      Function.Surjective e ∧
      (∀ x, e x = 0 ↔ (x : G × Flavour.infinity.levels →₀ ℤ) ∈
        LinearMap.range (levelDifferential c Flavour.infinity.levels)) ∧
      ∀ (k : ℤ) (x y : LinearMap.ker (levelDifferential c Flavour.infinity.levels)),
        (y : G × Flavour.infinity.levels →₀ ℤ) = Finsupp.mapDomain (lower k) x.1 →
          e y = Finsupp.mapDomain (· + k) (e x) := by
  obtain ⟨ε⟩ := h
  have hc : Commute (lowerLevel ℤ G Flavour.infinity.levels)
      (levelDifferential c Flavour.infinity.levels) := by
    rw [commute_iff_eq]
    refine LinearMap.ext fun v => ?_
    change lowerLevel ℤ G Flavour.infinity.levels
        (levelDifferential c Flavour.infinity.levels v) =
      levelDifferential c Flavour.infinity.levels (lowerLevel ℤ G Flavour.infinity.levels v)
    exact levelShift_levelDifferential hf 1 v
  let κ (x : LinearMap.ker (levelDifferential c Flavour.infinity.levels)) :
      levelHomology c Flavour.infinity.levels := cycleClass hc x.1 x.2
  let e : LinearMap.ker (levelDifferential c Flavour.infinity.levels) →ₗ[ℤ] (ℤ →₀ ℤ) :=
    (AddMonoidHom.mk' (fun x => (ε (κ x)).coeff) fun x y => by
      rw [show κ (x + y) = κ x + κ y from rfl, map_add]
      rfl).toIntLinearMap
  refine ⟨e, fun p => ?_, fun x => ?_, ?_⟩
  · obtain ⟨v, hv, hvp⟩ := exists_cycleClass_eq hc (ε.symm (AddMonoidAlgebra.coeffEquiv.symm p))
    refine ⟨⟨v, hv⟩, ?_⟩
    change (ε (cycleClass hc v hv)).coeff = p
    rw [hvp, ε.apply_symm_apply]
    rfl
  · refine Iff.trans ?_ (cycleClass_eq_zero hc (hv := x.2))
    refine Iff.trans ?_ ε.map_eq_zero_iff
    exact AddMonoidAlgebra.coeff_injective.eq_iff' rfl
  refine value_eq_of_closure_eq_top (A := ℤ) (f := lower) (k := AddMonoidHom.id ℤ) (s := {1})
    (funext fun p => Prod.ext rfl (Subtype.ext (sub_zero _))) (fun a a' => funext fun p =>
      Prod.ext rfl (Subtype.ext (show (p.2 : ℤ) - (a + a') = p.2 - a' - a by ring)))
    (fun a x => ?_) Int.addSubgroupClosure_one ?_
  · rw [← levelShift_eq, ← levelShift_eq]
    exact (levelShift_levelDifferential hf _ x).symm
  · rintro _ rfl x y hxy
    have h1 : κ y = (Polynomial.X : ℤ[X]) • κ x := by
      have h2 := pow_smul_cycleClass hc x.1 x.2 1
      refine Eq.trans ?_ (h2.symm.trans (congrArg (· • κ x) (pow_one _)))
      exact congrArg Submodule.Quotient.mk (Subtype.ext (congrArg (Module.AEval'.of _)
        (hxy.trans ((levelShift_eq 1 x.1).symm.trans (LinearMap.congr_fun (pow_one _).symm x.1)))))
    change (ε (κ y)).coeff = Finsupp.mapDomain (· + 1) (ε (κ x)).coeff
    rw [h1, map_smul]
    refine Finsupp.ext fun j => ?_
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by ring⟩
    rw [Finsupp.mapDomain_apply (add_left_injective 1), Algebra.smul_def,
      LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X]
    refine (AddMonoidAlgebra.coeff_single_mul_eq_mul_coeff i fun m _ => ?_).trans (one_mul _)
    omega

/-- **Copies of the complex of all levels** have the homology of Laurent polynomials when this
complex has it. -/
theorem hasLaurentHomology_of_levelHomology {B : Type*} {V : Set B}
    {ι : G × Flavour.infinity.levels → B} (hι : Function.Injective ι) (hV : range ι = V)
    {δ : Module.End ℤ (B →₀ ℤ)} (hδ : ∀ x, Finsupp.mapDomain ι
      (levelDifferential c Flavour.infinity.levels x) = δ (Finsupp.mapDomain ι x))
    {R : (B → B) → ℤ → Prop}
    (hR : ∀ t k, R t k → ∀ (x : G) (i : ℤ), t (ι (x, ⟨i, trivial⟩)) = ι (x, ⟨i - k, trivial⟩)) :
    HasLaurentHomology δ V R := by
  obtain ⟨e, he, he0, hU⟩ := exists_levelValue hf hneg h
  have hmap := Finsupp.mapDomain_injective hι (M := ℤ)
  have hsup (x : G × Flavour.infinity.levels →₀ ℤ) :
      Finsupp.mapDomain ι x ∈ Finsupp.supported ℤ ℤ V := by
    classical
    refine (Finsupp.mem_supported _ _).2 fun b hb => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hb)
    exact hV ▸ mem_range_self p
  have hcom (v : B →₀ ℤ) (hv : v ∈ Finsupp.supported ℤ ℤ V) :
      Finsupp.mapDomain ι (Finsupp.lcomapDomain (R := ℤ) ι hι v) = v :=
    Finsupp.mapDomain_comapDomain _ hι _ (hV ▸ (Finsupp.mem_supported _ _).1 hv)
  let E : ↥(LinearMap.ker δ ⊓ Finsupp.supported ℤ ℤ V) →ₗ[ℤ]
      LinearMap.ker (levelDifferential c Flavour.infinity.levels) :=
    ((Finsupp.lcomapDomain ι hι).comp (Submodule.subtype _)).codRestrict _ fun v =>
      hmap (by
        rw [hδ]
        exact (congrArg δ (hcom v.1 v.2.2)).trans (v.2.1.trans Finsupp.mapDomain_zero.symm))
  have hE (v) : Finsupp.mapDomain ι (E v).1 = v.1 := hcom v.1 v.2.2
  refine ⟨e ∘ₗ E, fun p => ?_, fun v => (he0 (E v)).trans ⟨?_, ?_⟩, fun t k ht v w hvw => ?_⟩
  · obtain ⟨x, rfl⟩ := he p
    refine ⟨⟨Finsupp.mapDomain ι x.1, ?_, hsup _⟩, congrArg e (Subtype.ext (hmap (hE _)))⟩
    exact (hδ x.1).symm.trans ((congrArg _ x.2).trans Finsupp.mapDomain_zero)
  · rintro ⟨y, hy⟩
    exact ⟨_, hsup y, (hδ y).symm.trans ((congrArg _ hy).trans (hE v))⟩
  · rintro ⟨u, hu, huv⟩
    refine ⟨Finsupp.lcomapDomain (R := ℤ) ι hι u, hmap ?_⟩
    rw [hδ, hcom u hu, huv, hE]
  · refine hU k (E v) (E w) (hmap ?_)
    rw [hE, hvw, ← hE, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact congrArg (Finsupp.mapDomain · _) (funext fun p => hR t k ht p.1 p.2)

end RefinedNotions
