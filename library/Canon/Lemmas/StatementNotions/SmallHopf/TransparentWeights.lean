/-
The transparent weights of a factorizable small quantum group.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.DivisibleWeight
import Canon.Lemmas.StatementNotions.SmallHopf.Irreducible
import Canon.Lemmas.StatementNotions.SmallHopf.Monodromy
import Canon.Lemmas.StatementNotions.SmallHopf.Unimodular

/-!
# The transparent weights of a factorizable small quantum group

If the small quantum group with the R-matrix of the data `D` is factorizable then a weight `x` with
trivial double braiding `q^B (x, y) q^B (y, x) = 1` with every weight `y` is a multiple of the order
`ℓ` of `q`.  For a dominant `x` the coefficient of the highest weight vector of the irreducible
object of highest weight `x` and the counit have the same image under `f ↦ (id ⊗ f)(R₂₁ R)`, so they
agree, and the elements `K_μ` act on the highest weight vector by `1`.

## Main result

* `Supplements.SmallHopf.exists_eq_nsmul_of_isFactorizable`
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open ShortProofs Checks.TwistValue StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- Every weight differs from a dominant one by a multiple of `n`. -/
theorem exists_dominant_add_nsmul (G : ReductiveDatum I Λ) {n : ℕ} (hn : 0 < n) (x : Λ) :
    ∃ z : Λ, ∀ i, 0 ≤ G.coroot i (x + n • z) := by
  let m := ∑ i, (G.coroot i x).natAbs
  refine ⟨m • ∑ i, G.cartan.twoRho i • G.root i, fun i => ?_⟩
  have h1 : (G.coroot i x).natAbs ≤ m :=
    Finset.single_le_sum (f := fun i => (G.coroot i x).natAbs) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  have h2 : m ≤ n * m := Nat.le_mul_of_pos_left m hn
  rw [map_add, map_nsmul, map_nsmul, G.coroot_sum_twoRho_smul_root, smul_smul, nsmul_eq_mul]
  omega

variable [hq : Fact (G.IsFrobeniusOrder q)] {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}

/-- **The transparent weights of a factorizable small quantum group** are multiples of `ℓ`. -/
theorem exists_eq_nsmul_of_isFactorizable
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    (hF : Hopf.IsFactorizable ℂ R) (hD : ∀ x y : Λ, D.bicharacter (orderOf q • x) y = 1) {x : Λ}
    (hx : ∀ y : Λ, D.bicharacter x y * D.bicharacter y x = 1) : ∃ z : Λ, x = orderOf q • z := by
  have hb := isBraidingForm_bicharacter D
  have hℓ : 0 < orderOf q := Nat.zero_lt_one.trans hq.1.one_lt
  -- a dominant weight with the same double braidings
  obtain ⟨z, hz⟩ := exists_dominant_add_nsmul G hℓ x
  obtain ⟨x', hx'⟩ : ∃ x', x' = x + orderOf q • z := ⟨_, rfl⟩
  rw [← hx'] at hz
  have hsymm (y y' : Λ) : D.bicharacter y y' = D.bicharacter y' y := by
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, D.form_symm]
  have hxx' (y : Λ) : D.bicharacter y x' * D.bicharacter x' y = 1 := by
    rw [hx', hb.add_left, hsymm y, hb.add_left, hD, mul_one, hsymm x y, ← hx y, hsymm x y]
  suffices h : ∃ w : Λ, x' = orderOf q • w by
    obtain ⟨w, hw⟩ := h
    exact ⟨w - z, by rw [smul_sub, ← hw, hx', add_sub_cancel_right]⟩
  refine exists_eq_nsmul_of_forall_dvd fun μ => ?_
  obtain ⟨L, w, hw0, hw, hE, -⟩ := exists_irreducible q hz
  obtain ⟨f₀, hf₀⟩ := Module.Projective.exists_dual_eq_one ℂ hw0
  let f : Module.Dual ℂ L.obj.V := f₀ ∘ₗ L.obj.proj x'
  have hf (z : Λ) (hz : z ≠ x') (u : L.obj.V) (hu : u ∈ L.obj.weight z) : f u = 0 :=
    (congrArg f₀ (L.obj.proj_of_mem_of_ne hu hz)).trans (map_zero _)
  have hf1 : f w = 1 := (congrArg f₀ (L.obj.proj_of_mem hw)).trans hf₀
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  -- the coefficient of the highest weight vector is the counit
  have h1 : f ∘ₗ LinearMap.applyₗ w ∘ₗ (rep L).toLinearMap = Coalgebra.counit := by
    refine hF.bijective.1 (Eq.trans (hP (P.obj.linearMap_ext fun y v hv => ?_))
      hF.contractSnd_monodromy_counit.symm)
    refine (rep_contractSnd_monodromy hR P L hv hw hE hf hf1).trans ?_
    rw [hxx', inv_one, Units.val_one, one_smul, map_one, Module.End.one_apply]
  have h2 : f (((q ^ μ x' : ℂˣ) : ℂ) • w) = 1 :=
    (congrArg f (L.obj.K_apply μ x' w hw)).symm.trans
      ((LinearMap.congr_fun h1 (K G q μ)).trans (counit_K μ))
  rw [map_smul, hf1, smul_eq_mul, mul_one] at h2
  exact orderOf_dvd_iff_zpow_eq_one.2 (Units.ext h2)

end Supplements.SmallHopf
