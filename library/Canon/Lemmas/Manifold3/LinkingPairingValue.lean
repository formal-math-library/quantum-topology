/-
The recipe of the linking pairing on closed manifolds, and the linking form by cup products.
-/
import Canon.Lemmas.AlgebraicTopology.LinkingRecipe
import Canon.Lemmas.Manifold.LinkingFormValue
import Canon.Lemmas.Manifold.OrientationAlong
import Canon.Lemmas.SingularHomology.Basic
import Canon.Manifold3.LinkingPairing

/-!
# The linking pairing and the linking form

On a closed oriented 3-manifold the values of the recipe of `Manifold3.IsLinkingPairing` on two
classes are the value of `Manifold.IsLinkingValue` on them, wherever that form has a value.  So a
bi-additive map with the values of the linking form is the linking pairing.

## Main results

* `Manifold3.isValue_iff_eq_of_isLinkingValue`: the recipe has the value of the linking form and
  no other.
* `Manifold3.isLinkingPairing_of_isLinkingValue`: a map with the values of the linking form is
  the linking pairing.
* `Manifold3.IsLinkingPairing.apply_eq`: the linking pairing takes the values of the linking
  form.
-/

open scoped Manifold
open CategoryTheory AlgebraicTopology

noncomputable section

namespace Manifold3

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I 1 N]
  {o : Manifold.Orientation I N}

/-- **The recipe and the linking form.**  Where the linking form of a closed oriented 3-manifold
has a value on `α` and `β`, the recipe of the linking pairing has this value and no other. -/
theorem isValue_iff_eq_of_isLinkingValue {α β : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))} {q₀ : AddCircle (1 : ℚ)}
    (h : Manifold.IsLinkingValue o α β q₀) (q : AddCircle (1 : ℚ)) :
    IsLinkingPairing.IsValue o α β q ↔ q = q₀ := by
  have := h.1
  have := h.2.1
  have := h.2.2.1
  refine ⟨?_, ?_⟩
  · -- a value of the recipe pairs a Bockstein preimage of one class with the other class
    rintro ⟨hn3, a, b, n, F, K, μ, η, γ, rfl, rfl, hn, hF, hK, hKi, hμ, hμl, hηK, hcap, hγ, rfl⟩
    have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by rw [hn3]; norm_num)
    obtain ⟨μ₁, α₁, γ₁, b₁, c₁, hμ₁, hγ₁, hb₁, hc₁, hcy₁, rfl⟩ :=
      Manifold.IsLinkingValue.exists_capProduct o _ _ q₀ h
    obtain ⟨bη, hbη⟩ := exists_singularCocycles_eq_coe η γ hγ
    obtain ⟨-, -, hbd₁, hloc₁, -⟩ := hμ₁.isLocalCycleAt_univ
    have hrecipe : ((singularChainEval ℤ 2 η F / n : ℚ) : AddCircle (1 : ℚ)) =
        singularChainEval ℤ 1 (bη : singularCochain N (AddCircle (1 : ℚ)) 1)
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a) := by
      rw [intCast_singularChainEval_eq_mul η γ hγ F _ n hF,
        mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn),
        show (bη : singularCochain N (AddCircle (1 : ℚ)) 1) =
          fun σ => QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (γ σ) from hbη,
        singularChainEval_comp_addMonoidHom]
      rfl
    have hclass : singularChainEval ℤ 1 (bη : singularCochain N (AddCircle (1 : ℚ)) 1)
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom a) =
        singularChainEval ℤ 1 (bη : singularCochain N (AddCircle (1 : ℚ)) 1)
          (((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)).iCycles 1).hom c₁) := by
      rw [← singularCohomologyB.kronecker_mk_homologyπ,
        ← singularCohomologyB.kronecker_mk_homologyπ, hcy₁]
    rw [hrecipe, hclass, singularChainEval_eq_linearCombination_cochainCup α₁ μ₁ _ hc₁,
      singularCohomologyB.kronecker_mk_homologyπ,
      singularChainEval_eq_linearCombination_cochainCup η μ _ hcap]
    have hsymm := linearCombination_cochainCup_symm μ₁ hμ₁.boundary_eq_zero η α₁ γ γ₁ bη b₁ hγ
      hγ₁ (fun σ => congrFun hbη σ) hb₁
    have halong := Manifold.linearCombination_eq_of_isLocalCycleAt (o := o) hn3 hK hKi hμ hμl
      (singularChainsIn_mono (Set.compl_subset_compl.2 (Set.subset_univ K)) _ hbd₁)
      (fun x _ => hloc₁ x (Set.mem_univ x))
      (cochainCup_mem_singularCocycles (LinearMap.lsmul ℤ (AddCircle (1 : ℚ))).flip b₁.2
        (mem_singularCocycles_of_singularCoboundary_eq η γ hγ))
      (fun u hu => linearCombination_cochainCup_eq_zero_of_mem_singularChainsIn η hηK _
        u hu)
    rw [halong]
    simpa using hsymm.symm
  · -- the linking form gives data for the recipe, with the whole manifold as the compact set
    rintro rfl
    obtain ⟨-, -, -, -, hα, μ, η, η', γ, γ', c, c', hμ, hγ, -, hc, hcy, hc', hcz, rfl⟩ :=
      (Manifold.isLinkingValue_iff_swap o α β q).1 h
    obtain ⟨n, hn0, hn⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 hα
    obtain ⟨F, hF⟩ := exists_d_eq_zsmul_iCycles c' n (hcz ▸ hn)
    obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := hμ.isLocalCycleAt_univ
    refine ⟨hμ.1, c', c, n, F, Set.univ, μ, η, γ, hcz, hcy, hn0, hF, h₁, h₂, h₃, h₄, h₅ _ η, hc,
      hγ, ?_⟩
    rw [intCast_singularChainEval_eq_mul η γ hγ F _ n hF,
      mul_div_cancel_left₀ _ (Int.cast_ne_zero.2 hn0),
      ← singularChainEval_eq_linearCombination_cochainCup η' μ _ hc',
      show (fun σ => ((γ σ : ℚ) : AddCircle (1 : ℚ))) =
        fun σ => QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℚ)) (γ σ) from rfl,
      singularChainEval_comp_addMonoidHom]
    rfl

/-- A bi-additive map on the torsion of the first homology whose values are values of the linking
form of a closed oriented 3-manifold is its linking pairing. -/
theorem isLinkingPairing_of_isLinkingValue
    {l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ)}
    (h : ∀ α β : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)),
      Manifold.IsLinkingValue o (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
            (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))) β (l α β)) :
    IsLinkingPairing o l :=
  fun α β q => isValue_iff_eq_of_isLinkingValue (h α β) q

/-- The linking pairing takes the values of the linking form. -/
theorem IsLinkingPairing.apply_eq
    {l : AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N)) →+ AddCircle (1 : ℚ)}
    (hl : IsLinkingPairing o l) {α β : AddCommGroup.torsion
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))} {q : AddCircle (1 : ℚ)}
    (h : Manifold.IsLinkingValue o (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of N))) β q) : l α β = q :=
  (isValue_iff_eq_of_isLinkingValue h _).1 ((hl α β _).2 rfl)

end Manifold3

end
