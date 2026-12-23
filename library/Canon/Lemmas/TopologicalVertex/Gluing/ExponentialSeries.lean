/-
The exponential of the connected Gromov-Witten series of a toric threefold.
-/
import Canon.Lemmas.RingTheory.HahnSeriesEval
import Canon.Lemmas.TopologicalVertex.Gluing.Effective
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Data.Finsupp.Lex

/-!
# The exponential of the connected series

`GromovWitten.exponentialCoeff` is a sum over the decompositions of a class.  Here it is shown to be
the coefficient of `Q^β` in the exponential of the series `F = ∑ γ, F_γ Q^γ` of the connected
invariants, in the ring of Hahn series, whose exponents are the classes.

## Main results

* `GromovWitten.exponentialCoeff_eq_coeff_exp`: the exponential, for classes in an ordered group.
* `GromovWitten.ToricTriangulation.exists_exponentialCoeff_eq_coeff_exp`: every toric threefold.
-/

noncomputable section

open HahnSeries

namespace GromovWitten

/-- **The exponential of the connected series.**  Let the classes `γ` be the exponents of variables
`Q^γ`, in an ordered monoid by the injective map `ι`, and let the series
`F = ∑ γ, (∑ g, N g γ u^(2g-2)) Q^γ` have positive order.  Then `exponentialCoeff N β` is the
coefficient of `Q^β` in `exp F`. -/
theorem exponentialCoeff_eq_coeff_exp {A Γ : Type*} [AddCommMonoid A] [AddCommMonoid Γ]
    [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] {ι : A →+ Γ} (hι : Function.Injective ι)
    (N : ℕ → A → ℚ) {F : HahnSeries Γ (LaurentSeries ℚ)} (hF : 0 < F.orderTop)
    (hsupp : F.support ⊆ Set.range ι) (h : ∀ γ, γ ≠ 0 → F.coeff (ι γ) = genusSeries (N · γ))
    (β : A) :
    exponentialCoeff N β =
      (PowerSeries.heval F (PowerSeries.exp (LaurentSeries ℚ))).coeff (ι β) := by
  have h0 : F.coeff 0 = 0 := coeff_eq_zero_of_lt_orderTop hF
  rw [coeff_heval_eq_finsum hF, exponentialCoeff]
  have hS : {l : List Γ | (∀ a ∈ l, a ∈ F.support) ∧ l.sum = ι β} = List.map ι ''
      {l : List A | (∀ a ∈ l, ι a ∈ F.support) ∧ l.sum = β} := by
    ext l
    constructor
    · rintro ⟨hl, hs⟩
      obtain ⟨l, rfl⟩ : l ∈ Set.range (List.map ι) := by
        rw [Set.range_list_map]
        exact fun a ha => hsupp (hl a ha)
      exact ⟨l, ⟨by simpa using hl, hι (by rw [map_list_sum, hs])⟩, rfl⟩
    · rintro ⟨l, ⟨hl, rfl⟩, rfl⟩
      exact ⟨by simpa using hl, by rw [map_list_sum]⟩
  rw [hS, finsum_mem_image (List.map_injective_iff.2 hι).injOn, finsum_mem_def, finsum_mem_def]
  refine finsum_congr fun l => ?_
  have hterm (hl : (0 : A) ∉ l) : HahnSeries.C ((l.length.factorial : ℚ)⁻¹) *
      (l.map fun γ => genusSeries (N · γ)).prod =
        PowerSeries.coeff (l.map ι).length (PowerSeries.exp (LaurentSeries ℚ)) *
          ((l.map ι).map F.coeff).prod := by
    rw [PowerSeries.coeff_exp, List.length_map, List.map_map, one_div]
    refine congrArg₂ (· * ·) ?_ (congrArg List.prod (List.map_congr_left fun γ hγ => ?_))
    · exact RingHom.congr_fun (RingHom.ext_rat HahnSeries.C (algebraMap ℚ (LaurentSeries ℚ))) _
    · exact (h γ fun h' => hl (h' ▸ hγ)).symm
  by_cases hs : l.sum = β
  · by_cases hl : (0 : A) ∈ l
    · rw [Set.indicator_of_notMem fun h' => h'.1 hl, Set.indicator_of_notMem fun h' => ?_]
      exact h'.1 0 hl (by rw [map_zero, h0])
    · rw [Set.indicator_of_mem (show l ∈ {l : List A | (0 : A) ∉ l ∧ l.sum = β} from ⟨hl, hs⟩),
        hterm hl]
      by_cases hF' : ∀ a ∈ l, ι a ∈ F.support
      · rw [Set.indicator_of_mem
          (show l ∈ {l : List A | (∀ a ∈ l, ι a ∈ F.support) ∧ l.sum = β} from ⟨hF', hs⟩)]
      · rw [Set.indicator_of_notMem fun h' => hF' h'.1]
        push Not at hF'
        obtain ⟨a, ha, ha'⟩ := hF'
        refine mul_eq_zero_of_right _ (List.prod_eq_zero ?_)
        rw [List.map_map]
        exact List.mem_map.2 ⟨a, ha, by simpa using ha'⟩
  · rw [Set.indicator_of_notMem fun h' => hs h'.2, Set.indicator_of_notMem fun h' => hs h'.2]

namespace ToricTriangulation

/-- **The exponential of the connected series of a toric threefold.**  The classes `γ` of the
threefold are the exponents of formal variables `Q^γ`: they embed in an ordered group in which the
curves are positive.  For invariants that vanish off the effective classes `exponentialCoeff` is the
coefficient of `Q^β` in the exponential of the series `F = ∑ γ, (∑ g, N g γ u^(2g-2)) Q^γ`. -/
theorem exists_exponentialCoeff_eq_coeff_exp (X : ToricTriangulation) :
    ∃ (Γ : Type) (_ : AddCommMonoid Γ) (_ : LinearOrder Γ) (_ : IsOrderedCancelAddMonoid Γ)
      (ι : X.secondHomology →+ Γ), Function.Injective ι ∧ ∀ N : ℕ → X.secondHomology → ℚ,
        (∀ g (γ : X.secondHomology), (γ : ℤ × ℤ →₀ ℤ) ∉ X.invariantCurveMonoid → N g γ = 0) →
        ∃ F : HahnSeries Γ (LaurentSeries ℚ), 0 < F.orderTop ∧ F.support ⊆ Set.range ι ∧
          (∀ γ, γ ≠ 0 → F.coeff (ι γ) = genusSeries (N · γ)) ∧
          ∀ β, exponentialCoeff N β =
            (PowerSeries.heval F (PowerSeries.exp (LaurentSeries ℚ))).coeff (ι β) := by
  classical
  let ψ : (ℤ × ℤ →₀ ℤ) →+ (ℤ ×ₗ ℤ →₀ ℤ) := (Finsupp.domCongr (M := ℤ) toLex).toAddMonoidHom
  let ι : X.secondHomology →+ ℤ ×ₗ Lex (ℤ ×ₗ ℤ →₀ ℤ) :=
    { toFun := fun γ => toLex (X.curveDegree γ, toLex (ψ γ))
      map_zero' := by simp
      map_add' := fun a b => by simp; rfl }
  have hι : Function.Injective ι := fun a b h => Subtype.ext
    ((Finsupp.domCongr (M := ℤ) toLex).injective (congrArg (fun z => ofLex (ofLex z).2) h :))
  have hpos : ∀ γ : X.secondHomology, (γ : ℤ × ℤ →₀ ℤ) ∈ X.invariantCurveMonoid → γ ≠ 0 →
      0 < ι γ := fun γ hγ h0 =>
    Prod.Lex.toLex_lt_toLex.2 (Or.inl (X.curveDegree_pos_of_mem hγ fun h => h0 (Subtype.ext h)))
  refine ⟨_, inferInstance, inferInstance, inferInstance, ι, hι, fun N hN => ?_⟩
  -- the effective classes are well ordered
  let c (e : X.InteriorSide) : X.secondHomology :=
    ⟨curveClass e, X.curveClass_mem_secondHomology e⟩
  have hc (e : X.InteriorSide) : 0 ≤ ι (c e) :=
    (Prod.Lex.toLex_lt_toLex.2 (Or.inl (X.curveDegree_pos e))).le
  have hwf : (AddSubmonoid.closure (Set.range (ι ∘ c)) : Set (ℤ ×ₗ Lex (ℤ ×ₗ ℤ →₀ ℤ))).IsPWO :=
    Set.IsPWO.addSubmonoid_closure (by rintro _ ⟨e, rfl⟩; exact hc e) (Set.finite_range _).isPWO
  have heff (γ : X.secondHomology) (hγ : (γ : ℤ × ℤ →₀ ℤ) ∈ X.invariantCurveMonoid) :
      ι γ ∈ AddSubmonoid.closure (Set.range (ι ∘ c)) := by
    obtain ⟨n, hn, -⟩ := X.exists_eq_sum_curveClass hγ
    obtain rfl : γ = ∑ e, n e • c e := Subtype.ext (by rw [hn]; simp [c])
    rw [map_sum]
    refine sum_mem fun e _ => ?_
    rw [map_nsmul]
    exact nsmul_mem (AddSubmonoid.subset_closure (Set.mem_range_self e)) _
  let f (x : ℤ ×ₗ Lex (ℤ ×ₗ ℤ →₀ ℤ)) : LaurentSeries ℚ :=
    if h : ∃ γ, γ ≠ 0 ∧ ι γ = x then genusSeries (N · h.choose) else 0
  have hf {x} (hx : f x ≠ 0) : ∃ γ : X.secondHomology,
      (γ : ℤ × ℤ →₀ ℤ) ∈ X.invariantCurveMonoid ∧ γ ≠ 0 ∧ ι γ = x := by
    by_cases h : ∃ γ, γ ≠ 0 ∧ ι γ = x
    · refine ⟨h.choose, ?_, h.choose_spec⟩
      by_contra hγ
      refine hx ((dif_pos h).trans ?_)
      rw [funext fun g => hN g _ hγ]
      ext m
      simp [genusSeries, HahnSeries.coeff_single_mul, PowerSeries.coeff_coe]
    · exact absurd (dif_neg h) hx
  let F : HahnSeries (ℤ ×ₗ Lex (ℤ ×ₗ ℤ →₀ ℤ)) (LaurentSeries ℚ) :=
    { coeff := f
      isPWO_support' := hwf.mono fun x hx => by
        obtain ⟨γ, hγ, -, rfl⟩ := hf hx
        exact heff γ hγ }
  have hF (γ : X.secondHomology) (h0 : γ ≠ 0) : F.coeff (ι γ) = genusSeries (N · γ) := by
    have h : ∃ γ', γ' ≠ 0 ∧ ι γ' = ι γ := ⟨γ, h0, rfl⟩
    refine (dif_pos h).trans ?_
    rw [hι h.choose_spec.2]
  have hle {x} (hx : x ≤ 0) : F.coeff x = 0 := by
    by_contra h
    obtain ⟨γ, hγ, h0, rfl⟩ := hf h
    exact (hpos γ hγ h0).not_ge hx
  have hF0 : 0 < F.orderTop := lt_of_le_of_ne
    (le_orderTop_iff_forall.2 fun j hj => hle (WithTop.coe_lt_coe.1 hj).le)
    (orderTop_ne_of_coeff_eq_zero (hle le_rfl)).symm
  have hsupp : F.support ⊆ Set.range ι := fun x hx => by
    obtain ⟨γ, -, -, rfl⟩ := hf hx
    exact ⟨γ, rfl⟩
  exact ⟨F, hF0, hsupp, hF, exponentialCoeff_eq_coeff_exp hι N hF0 hsupp hF⟩

end ToricTriangulation

end GromovWitten
