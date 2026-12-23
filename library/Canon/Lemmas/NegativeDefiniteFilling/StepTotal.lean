/-
One knot through the triangle of total plus homologies, with the bound on the bottoms.
-/
import Canon.Lemmas.FloerAnalysis.Flavours.BlockProduct
import Canon.Lemmas.FloerAnalysis.Flavours.Equivalence
import Canon.Lemmas.NegativeDefiniteFilling.StepBound

/-!
# One knot, from the triangle of total groups

The exact triangle joins the plus homologies of all generators, and its first map is given by
coefficients that commute with the differentials.  With the generators labelled by their `Spin^c`
structures, the entries of that map are the coefficients between two labels.  Let each entry be a
sum of maps of towers, as by the structures of the trace, and let the index of `U` add up as the
orders of the first homology do for a knot that raises it.  Then from every source label some
member is onto on `HF^∞` with the bottom of its target at most that of its source moved by its
shift plus twice the dimension of the third group over a divisible part.

## Main results

* `FloerAnalysis.GradedTower.exists_labelled_triangle`: the triangle over the labels.
* `FloerAnalysis.GradedTower.exists_member_bottom_le_total`: the low onto member.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology Module Function

noncomputable section

namespace FloerAnalysis.GradedTower

open FlavourLevels IndexAdditivity

/-- On the levels of `+` the action of `U` commutes with the differential. -/
private theorem commute_lowerLevel_plus {K : Type*} [Field K] {G : Type*} [Finite G]
    {c : G → G → ℤ → K} (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel K G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel K G Flavour.plus.levels (levelMap c Flavour.plus.levels v) =
    levelMap c Flavour.plus.levels (lowerLevel K G Flavour.plus.levels v)
  exact lowerLevel_levelMap Flavour.plus (isSummable_hat_plus hc).2 hc v

variable {K : Type*} [Field K] {S S' : Type*} [Fintype S] [Fintype S']
  {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → K} {c' : G' → G' → ℤ → K}
  {σ : G → S} {σ' : G' → S'} {M : G → ℤ} {M' : G' → ℤ}
  {C : Type*} [AddCommGroup C] [Module K[X] C]
  {φ : G → G' → ℤ → K}
  (hc : ∀ x y n, n < 0 → c x y n = 0) (hσ : ∀ x y n, c x y n ≠ 0 → σ x = σ y)
  (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hσ' : ∀ x y n, c' x y n ≠ 0 → σ' x = σ' y)
  (hφneg : ∀ x y n, n < 0 → φ x y n = 0) (hcomm : convolve φ c' = convolve c φ)
  (H : ∀ a, IsGradedBy (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) fun x => M x.1)
  (H' : ∀ b, IsGradedBy (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) fun y => M' y.1)

include hc hσ hc' hσ' hφneg hcomm in
omit [Fintype S] [Fintype S'] in
/-- The entries between two labels are chain maps of `+`. -/
theorem levelMap_restrictCoeff_comm (a : S) (b : S') (x : (σ ⁻¹' {a} : Set G) × Flavour.plus.levels →₀ K) :
    levelDifferential (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) Flavour.plus.levels
        (levelMap (restrictCoeff φ (σ ⁻¹' {a}) (σ' ⁻¹' {b})) Flavour.plus.levels x) =
      levelMap (restrictCoeff φ (σ ⁻¹' {a}) (σ' ⁻¹' {b})) Flavour.plus.levels
        (levelDifferential (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels x) := by
  have hs := (isSummable_hat_plus hφneg).2
  have hcs := (isSummable_hat_plus hc).2
  have hcs' := (isSummable_hat_plus hc').2
  refine (congrArg _ (toBlock_levelMap_ofBlock hs _ _ x).symm).trans
    ((toBlock_levelMap (respectsBlock_of_label hσ' {b}) hcs' _).symm.trans ?_)
  rw [← toBlock_levelMap_ofBlock hs]
  refine congrArg _ (Eq.trans ?_ (congrArg (levelMap φ Flavour.plus.levels)
    (levelMap_ofBlock (respectsBlock_of_label hσ {a}) hcs x)))
  exact LinearMap.congr_fun ((levelMap_comp_hat_plus hφneg hc').2.trans
    ((congrArg (fun k => levelMap k Flavour.plus.levels) hcomm).trans
      (levelMap_comp_hat_plus hc hφneg).2.symm)) _

variable {u : levelHomology c Flavour.plus.levels →ₗ[K[X]] levelHomology c' Flavour.plus.levels}
  {v : levelHomology c' Flavour.plus.levels →ₗ[K[X]] C}
  {w : C →ₗ[K[X]] levelHomology c Flavour.plus.levels}
  (huv : Exact u v) (hvw : Exact v w) (hwu : Exact w u)
  (hu : ∀ x hx hx', u (cycleClass (commute_lowerLevel_plus hc) x hx) =
    cycleClass (commute_lowerLevel_plus hc') (levelMap φ Flavour.plus.levels x) hx')

include hσ hσ' hφneg hcomm H H' huv hvw hwu hu

/-- The triangle written with the products over the labels. -/
theorem exists_labelled_triangle [DecidableEq S] :
    ∃ (f : (∀ a, levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels)
        →ₗ[K[X]] ∀ b, levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b}))
          Flavour.plus.levels)
      (g : (∀ b, levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) Flavour.plus.levels)
        →ₗ[K[X]] C)
      (h : C →ₗ[K[X]] ∀ a,
        levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels),
      Exact f g ∧ Exact g h ∧ Exact h f ∧
        ∀ a b x hx, ∃ hx', f (Pi.single a (cycleClass ((H a).commute Flavour.plus) x hx)) b =
          cycleClass ((H' b).commute Flavour.plus)
            (levelMap (restrictCoeff φ (σ ⁻¹' {a}) (σ' ⁻¹' {b})) Flavour.plus.levels x) hx' := by
  have hcs := (isSummable_hat_plus hc).2
  have hcs' := (isSummable_hat_plus hc').2
  obtain ⟨E, hE⟩ := exists_piEquiv σ hcs hσ (commute_lowerLevel_plus hc)
    fun a => (H a).commute Flavour.plus
  obtain ⟨E', hE'⟩ := exists_piEquiv σ' hcs' hσ' (commute_lowerLevel_plus hc')
    fun b => (H' b).commute Flavour.plus
  refine ⟨E'.toLinearMap ∘ₗ u ∘ₗ E.symm.toLinearMap, v ∘ₗ E'.symm.toLinearMap,
    E.toLinearMap ∘ₗ w, fun y => ?_, fun y => ?_, fun y => ?_, fun a b x hx => ?_⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, huv (E'.symm y)]
    exact ⟨fun ⟨z, hz⟩ => ⟨E z, by simp [hz]⟩, fun ⟨z, hz⟩ => ⟨E.symm z, by simp [← hz]⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff, hvw y]
    exact ⟨fun ⟨z, hz⟩ => ⟨E' z, by simpa using hz⟩, fun ⟨z, hz⟩ => ⟨E'.symm z, hz⟩⟩
  · simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff,
      hwu (E.symm y)]
    exact ⟨fun ⟨z, hz⟩ => ⟨z, by simp [hz]⟩, fun ⟨z, hz⟩ => ⟨z, by simp [← hz]⟩⟩
  · set x' := ofBlock (σ ⁻¹' {a}) Flavour.plus.levels x with hx'def
    have hcyc : levelDifferential c Flavour.plus.levels x' = 0 :=
      (levelMap_ofBlock (respectsBlock_of_label hσ {a}) hcs x).trans
        ((congrArg _ hx).trans (map_zero _))
    have hEx : E (cycleClass (commute_lowerLevel_plus hc) x' hcyc) =
        Pi.single a (cycleClass ((H a).commute Flavour.plus) x hx) := funext fun a' => by
      rw [hE _ hcyc a' ((toBlock_levelMap (respectsBlock_of_label hσ {a'}) hcs x').symm.trans
        ((congrArg _ hcyc).trans (map_zero _)))]
      rcases eq_or_ne a' a with rfl | hne
      · refine Eq.trans ?_ (dif_pos rfl).symm
        exact cycleClass_eq _ (by rw [toBlock_ofBlock, sub_self]; exact zero_mem _)
      · refine Eq.trans ?_ (dif_neg hne).symm
        exact (cycleClass_eq_zero _).2 (by
          rw [toBlock_ofBlock_of_disjoint (Set.disjoint_left.2 fun z hz hz' =>
            hne (hz'.symm.trans hz))]
          exact zero_mem _)
    have hx' : levelDifferential (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) Flavour.plus.levels
        (levelMap (restrictCoeff φ (σ ⁻¹' {a}) (σ' ⁻¹' {b})) Flavour.plus.levels x) = 0 :=
      (levelMap_restrictCoeff_comm hc hσ hc' hσ' hφneg hcomm a b x).trans
        ((congrArg _ hx).trans (map_zero _))
    have hcyc' : levelDifferential c' Flavour.plus.levels (levelMap φ Flavour.plus.levels x') = 0 :=
      (LinearMap.congr_fun ((levelMap_comp_hat_plus hφneg hc').2.trans ((congrArg
        (fun k => levelMap k Flavour.plus.levels) hcomm).trans
          (levelMap_comp_hat_plus hc hφneg).2.symm)) x').trans
        ((congrArg (levelMap φ Flavour.plus.levels) hcyc).trans (map_zero _))
    refine ⟨hx', ?_⟩
    have hsymm := E.symm_apply_eq.2 hEx.symm
    refine (congrArg (fun q => E' (u q) b) hsymm).trans
      ((congrArg (fun q => E' q b) (hu _ hcyc hcyc')).trans ((hE' _ hcyc' b ?_).trans ?_))
    · rwa [toBlock_levelMap_ofBlock (isSummable_hat_plus hφneg).2]
    · exact cycleClass_eq _ (by
        rw [toBlock_levelMap_ofBlock (isSummable_hat_plus hφneg).2, sub_self]
        exact zero_mem _)

open scoped Classical in
/-- **The low onto member from every source label**, when the target has as many labels as the
source and the index of the third group together, and each entry is a sum of maps of towers. -/
theorem exists_member_bottom_le_total
    [∀ a, Module K (levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels)]
    [∀ a, IsScalarTower K K[X]
      (levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.plus.levels)]
    [∀ b, Module K
      (levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) Flavour.plus.levels)]
    [∀ b, IsScalarTower K K[X]
      (levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) Flavour.plus.levels)]
    [Module K C] [IsScalarTower K K[X] C]
    (e : ∀ a, levelHomology (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) Flavour.infinity.levels
      ≃ₗ[K[X]] K[T;T⁻¹])
    (e' : ∀ b, levelHomology (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) Flavour.infinity.levels
      ≃ₗ[K[X]] K[T;T⁻¹])
    {Γ : Type*} {ψ : ∀ a b, Γ → (σ ⁻¹' {a} : Set G) → (σ' ⁻¹' {b} : Set G') → ℤ → K}
    {t : S → S' → Γ → ℤ}
    (hψ : ∀ a b γ, IsTowerMap (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a}))
      (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b})) (fun x => M x.1) (fun y => M' y.1) (t a b γ)
      (ψ a b γ))
    (hψfin : ∀ a b x y n, (Function.support fun γ => ψ a b γ x y n).Finite)
    (hψsum : ∀ a b x y n,
      ∑ᶠ γ, ψ a b γ x y n = restrictCoeff φ (σ ⁻¹' {a}) (σ' ⁻¹' {b}) x y n)
    {α d : S → ℚ} {α' d' : S' → ℚ}
    (hd : ∀ a, IsLevelTowerBottom (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a})) (fun x => M x.1)
      (α a) (d a))
    (hd' : ∀ b, IsLevelTowerBottom (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b}))
      (fun y => M' y.1) (α' b) (d' b))
    (hfin : HasFiniteIndex ((LinearMap.lsmul K[X] C X).restrictScalars K))
    (hsum : (Fintype.card S' : ℤ) =
      Fintype.card S + ((LinearMap.lsmul K[X] C X).restrictScalars K).index)
    (D : Submodule K C) [FiniteDimensional K (C ⧸ D)]
    (hdiv : ∀ x ∈ D, ∃ y ∈ D, (X : K[X]) • y = x) (a : S) :
    ∃ b γ, d' b ≤ d a + 2 * finrank K (C ⧸ D) + (t a b γ + α' b - α a) ∧
      ∀ v', levelDifferential (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b}))
          Flavour.infinity.levels v' = 0 →
        ∃ v, levelDifferential (restrictCoeff c (σ ⁻¹' {a}) (σ ⁻¹' {a}))
            Flavour.infinity.levels v = 0 ∧
          levelMap (ψ a b γ) Flavour.infinity.levels v - v' ∈
            LinearMap.range (levelDifferential (restrictCoeff c' (σ' ⁻¹' {b}) (σ' ⁻¹' {b}))
              Flavour.infinity.levels) := by
  obtain ⟨f, g, h, hfg, hgh, hhf, hentry⟩ :=
    exists_labelled_triangle hc hσ hc' hσ' hφneg hcomm H H' huv hvw hwu hu
  obtain ⟨b, γ, hle, honto⟩ := exists_member_bottom_le_from
    (f := f.restrictScalars K) (g := g.restrictScalars K) (h := h.restrictScalars K) H H' e e'
    (φ := fun a b => restrictCoeff φ (σ ⁻¹' {a}) (σ' ⁻¹' {b}))
    (levelMap_restrictCoeff_comm hc hσ hc' hσ' hφneg hcomm)
    (fun a b x hx hx' => (hentry a b x hx).2)
    (LinearMap.ext fun x => map_smul f (X : K[X]) x)
    (w := (LinearMap.lsmul K[X] C X).restrictScalars K)
    (LinearMap.ext fun x => map_smul g (X : K[X]) x)
    (LinearMap.ext fun x => map_smul h (X : K[X]) x) hfg hgh hhf hfin hsum D hdiv hψ hψfin hψsum
    hd hd' a
  exact ⟨b, γ, by linarith, honto⟩

end FloerAnalysis.GradedTower

end
