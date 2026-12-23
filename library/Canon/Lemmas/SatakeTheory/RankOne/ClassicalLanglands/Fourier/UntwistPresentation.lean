import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.ExteriorProduct
import Canon.Lemmas.RingTheory.BaseChangeMapPolynomial
import Canon.Lemmas.RingTheory.PushoutPolynomial
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.UntwistCoordinates

/-!
# Monomial presentations along the pullback of an affine space

Let `Z = Y ×_B S` over a base over which `S` has coordinates `ξ`, as the product of an abelian
variety with its universal vector extension, and `P` the pullback of a quasi-coherent `P₀` along
`ρ : Z ⟶ Y`. Then on affine opens the sections of `P` are the polynomials in the pullbacks of the
`ξ i` with coefficients the sections of `P₀`.

## Main results

* `ClassicalLanglands.ConnectionAlong.bijective_coordinateMonomial`
* `ClassicalLanglands.ConnectionAlong.bijective_eval₂Hom_pullSection_of_isPullback`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands.ConnectionAlong

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {Y Z S B : Over (Spec (CommRingCat.of k))} {ρ : Z ⟶ Y}
  {q : Z ⟶ S} {W : Y.left.Opens} {O : S.left.Opens} (hO : ρ.left ⁻¹ᵁ W ≤ q.left ⁻¹ᵁ O)

/-- Functions on the preimage of an affine open are polynomials in coordinates pulled back from
the base. -/
theorem bijective_eval₂Hom_pullSection_of_isPullback {b : Y ⟶ B} {π : S ⟶ B}
    (H : IsPullback ρ.left q.left b.left π.left) {V : B.left.Opens} (hW : IsAffineOpen W)
    (hV : IsAffineOpen V) (hWV : W ≤ b.left ⁻¹ᵁ V) [IsAffineHom π.left] {n : ℕ}
    (ξ : Fin n → Γ(S.left, π.left ⁻¹ᵁ V))
    (hξ : Function.Bijective (MvPolynomial.eval₂Hom (π.left.app V).hom ξ))
    (hO : ρ.left ⁻¹ᵁ W ≤ q.left ⁻¹ᵁ (π.left ⁻¹ᵁ V)) :
    Function.Bijective (MvPolynomial.eval₂Hom (ρ.left.app W).hom
      fun i => pullSection q hO (ξ i)) := by
  have hsq := Scheme.Modules.isPushout_inf_preimage_of_isPullback H hW (hV.preimage π.left) hV hWV
    le_rfl
  have key := CommRingCat.bijective_eval₂Hom_of_isPushout hsq ξ
    (by rwa [Scheme.Hom.appLE_eq_app])
  have main : ∀ (D : Z.left.Opens) (h₁ : D ≤ ρ.left ⁻¹ᵁ W) (h₂ : D ≤ q.left ⁻¹ᵁ (π.left ⁻¹ᵁ V)),
      D = ρ.left ⁻¹ᵁ W →
      Function.Bijective (MvPolynomial.eval₂Hom (ρ.left.appLE W D h₁).hom
        fun i => (q.left.appLE (π.left ⁻¹ᵁ V) D h₂).hom (ξ i)) →
      Function.Bijective (MvPolynomial.eval₂Hom (ρ.left.app W).hom
        fun i => pullSection q hO (ξ i)) := by
    rintro D h₁ h₂ rfl hb
    rwa [Scheme.Hom.appLE_eq_app] at hb
  exact main _ inf_le_left inf_le_right (inf_eq_left.2 hO) key

variable {P₀ : Y.left.Modules} {P : Z.left.Modules}
  (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P) [P₀.IsQuasicoherent]

/-- If `P` is the pullback of `P₀` and the functions over an affine open are polynomials in the
`ξ i`, so are the sections of `P`. -/
theorem bijective_coordinateMonomial
    [IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ.left).homEquiv P₀ P).symm ι)]
    (hW : IsAffineOpen W) (hρW : IsAffineOpen (ρ.left ⁻¹ᵁ W)) {n : ℕ} (ξ : Fin n → Γ(S.left, O))
    (hξ : Function.Bijective (MvPolynomial.eval₂Hom (ρ.left.app W).hom
      fun i => pullSection q hO (ξ i))) :
    Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
      coordinateMonomial ρ ι hO ξ α) := by
  let adj := Scheme.Modules.pullbackPushforwardAdjunction ρ.left
  let m := (adj.homEquiv P₀ P).symm ι
  have hι : ι = adj.unit.app P₀ ≫ (Scheme.Modules.pushforward ρ.left).map m :=
    ((adj.homEquiv P₀ P).apply_symm_apply ι).symm.trans (adj.homEquiv_unit _ _ _)
  have : IsIso m := ‹_›
  have hbc := Scheme.Modules.isBaseChangeMap_pullbackSection ρ.left P₀ hW hρW le_rfl
  have hmono := hbc.bijective_sum_monomials (fun i => pullSection q hO (ξ i))
    (by rwa [Scheme.Hom.appLE_eq_app])
  have hm : Function.Bijective (m.app (ρ.left ⁻¹ᵁ W)).hom :=
    ConcreteCategory.bijective_of_isIso (m.app (ρ.left ⁻¹ᵁ W))
  convert hm.comp hmono using 1
  funext c
  induction c using Finsupp.induction_linear with
  | zero =>
    simp only [Function.comp_apply, Finsupp.sum_zero_index]
    exact (map_zero _).trans (map_zero (m.app (ρ.left ⁻¹ᵁ W)).hom).symm
  | add x y hx hy =>
    simp only [Function.comp_apply] at hx hy ⊢
    rw [map_add, hx, hy,
      Finsupp.sum_add_index' (fun a => by simp) fun a s t => by rw [map_add, smul_add]]
    exact (map_add (m.app (ρ.left ⁻¹ᵁ W)).hom _ _).symm
  | single α s =>
    simp only [Function.comp_apply, Finsupp.liftAddHom_apply_single]
    rw [Finsupp.sum_single_index (by simp)]
    refine Eq.trans ?_ (Scheme.Modules.Hom.app_smul m _ _).symm
    refine congrArg₂ (fun (r : Γ(Z.left, ρ.left ⁻¹ᵁ W)) (z : Γ(P, ρ.left ⁻¹ᵁ W)) => r • z) ?_ ?_
    · change pullSection q hO (∏ i, ξ i ^ α i) = _
      rw [map_prod, Finsupp.prod_fintype _ _ fun i => pow_zero _]
      exact Finset.prod_congr rfl fun i _ => map_pow _ _ _
    · refine (congr(($hι).app W s)).trans (congrArg (m.app (ρ.left ⁻¹ᵁ W)).hom ?_)
      exact (Scheme.Modules.res_self (M := (Scheme.Modules.pullback ρ.left).obj P₀)
        ((adj.unit.app P₀).app W s)).symm

end SatakeTheory.RankOne.ClassicalLanglands.ConnectionAlong

end
