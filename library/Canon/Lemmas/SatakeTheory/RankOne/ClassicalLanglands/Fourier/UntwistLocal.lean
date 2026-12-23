import Canon.Lemmas.ClassicalLanglands.Connection.FrameConnection
import Canon.Lemmas.ClassicalLanglands.Connection.PullbackDerivative
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Fourier.UntwistPresentation

/-!
# Monomial presentations from twisted coordinates near each point

Let `Z = Y ×_B S` with `S` an affine space over an affine open `V` of `B` in coordinates `η i`,
and let `P` be the pullback of a quasi-coherent `P₀`. If near every point of an affine open `D` of
`Y` over `V` each covariant derivative of a section of `P₀` is a section of `P₀` plus `η i` times
it, as for the universal connection, then the monomials in the covariant derivatives present `P`
on `D`.

## Main results

* `ClassicalLanglands.ConnectionAlong.isMonomialPresentation_of_local`
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DerivedGeometry

namespace SatakeTheory.RankOne.ClassicalLanglands.ConnectionAlong

open _root_.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {X Y Z S B : Over (Spec (CommRingCat.of k))} (p : Y ⟶ X)
  (ρ : Z ⟶ Y) {P₀ : Y.left.Modules} {P : Z.left.Modules}
  (ι : P₀ ⟶ (Scheme.Modules.pushforward ρ.left).obj P)

attribute [local instance] sectionsAlgebra

variable {q : Z ⟶ S} {O : S.left.Opens} {n : ℕ} (ξ : Fin n → Γ(S.left, O))

/-- The monomial combinations commute with restriction. -/
theorem res_liftAddHom_coordinateMonomial {W W' : Y.left.Opens} (h : W' ≤ W)
    (hO : ρ.left ⁻¹ᵁ W ≤ q.left ⁻¹ᵁ O) (f : (Fin n →₀ ℕ) →₀ Γ(P₀, W)) :
    P.res (ρ.left.preimage_mono h)
        (Finsupp.liftAddHom (fun α => coordinateMonomial ρ ι hO ξ α) f) =
      Finsupp.liftAddHom
        (fun α => coordinateMonomial ρ ι ((ρ.left.preimage_mono h).trans hO) ξ α)
        (Finsupp.mapRange (P₀.res h) (map_zero _) f) := by
  induction f using Finsupp.induction_linear with
  | zero =>
    rw [map_zero, Finsupp.mapRange_zero, map_zero]
    exact map_zero _
  | add x y hx hy =>
    rw [map_add, Scheme.Modules.res_add, hx, hy, Finsupp.mapRange_add fun s t =>
      Scheme.Modules.res_add h s t, map_add]
  | single α s =>
    rw [Finsupp.mapRange_single, Finsupp.liftAddHom_apply_single, Finsupp.liftAddHom_apply_single]
    refine (Scheme.Modules.res_smul (M := P) (ρ.left.preimage_mono h) _ _).trans ?_
    exact congrArg₂ (fun (r : Γ(Z.left, ρ.left ⁻¹ᵁ W')) (z : Γ(P, ρ.left ⁻¹ᵁ W')) => r • z)
      (InvariantFrame.map_pullSection q hO (ρ.left.preimage_mono h) _)
      (Scheme.Modules.res_app_pushforward ρ.left ι h s)

variable {b : Y ⟶ B} {π : S ⟶ B} (H : IsPullback ρ.left q.left b.left π.left)
  [IsAffineHom π.left] [P₀.IsQuasicoherent]
  [IsIso (((Scheme.Modules.pullbackPushforwardAdjunction ρ.left).homEquiv P₀ P).symm ι)]

include H in
/-- **Coordinates in which the connection is `θ + η` near each point give a monomial
presentation.** -/
theorem isMonomialPresentation_of_local {U : X.left.Opens} {D : Y.left.Opens}
    (h : D ≤ p.left ⁻¹ᵁ U)
    (Φ : DifferentialFrame Γ(X.left, U) (differentialOperatorsOn X U) n)
    (hΦ : ∀ r, Φ.coeff r = mulOn X U r) (F : Fin n → vectorFields X ⊤)
    (hv : ∀ j, Φ.op j = (restrictVectorField le_top (F j)).1) (C : ConnectionAlong (ρ ≫ p) q P)
    (hD : IsAffineOpen D) {V : B.left.Opens} (hV : IsAffineOpen V) (hDV : D ≤ b.left ⁻¹ᵁ V)
    (η : Fin n → Γ(S.left, π.left ⁻¹ᵁ V))
    (hη : Function.Bijective (MvPolynomial.eval₂Hom (π.left.app V).hom η))
    (hO : ρ.left ⁻¹ᵁ D ≤ q.left ⁻¹ᵁ (π.left ⁻¹ᵁ V))
    (hgen : ∀ x ∈ D, ∃ (D' : Y.left.Opens) (hD' : D' ≤ D), x ∈ D' ∧ IsAffineOpen D' ∧
      ∀ (i : Fin n) (s : Γ(P₀, D')), ∃ t : Γ(P₀, D'),
        C.act (preimage_le_comp_preimage p ρ (hD'.trans h))
            (restrictVectorField (le_top : U ≤ ⊤) (F i)) ((ι.app D').hom s) =
          (show Γ(P, ρ.left ⁻¹ᵁ D') from (ι.app D').hom t) +
            pullSection q ((ρ.left.preimage_mono hD').trans hO) (η i) •
              (show Γ(P, ρ.left ⁻¹ᵁ D') from (ι.app D').hom s)) :
    IsMonomialPresentation p ρ ι h Φ hΦ F hv C := by
  have : IsAffineHom ρ.left := MorphismProperty.of_isPullback H.flip ‹IsAffineHom π.left›
  have hbij : ∀ (D' : Y.left.Opens) (hD' : D' ≤ D), IsAffineOpen D' →
      Function.Bijective (Finsupp.liftAddHom fun α : Fin n →₀ ℕ =>
        coordinateMonomial ρ ι ((ρ.left.preimage_mono hD').trans hO) η α) := fun D' hD' hA =>
    bijective_coordinateMonomial _ ι hA (hA.preimage ρ.left) η
      (bijective_eval₂Hom_pullSection_of_isPullback H hA hV (hD'.trans hDV) η hη _)
  let c := AddEquiv.ofBijective _ (hbij D le_rfl hD)
  let j : Γ(P₀, D) →+ Γ(P, ρ.left ⁻¹ᵁ D) := (ι.app D).hom
  let w : Fin n → Γ(P₀, D) →+ Γ(P, ρ.left ⁻¹ᵁ D) := fun i =>
    (C.act (preimage_le_comp_preimage p ρ h) (restrictVectorField (le_top : U ≤ ⊤) (F i))).comp j -
      (DistribSMul.toAddMonoidHom Γ(P, ρ.left ⁻¹ᵁ D) (pullSection q hO (η i))).comp j
  let θ : Fin n → Γ(P₀, D) →+ Γ(P₀, D) := fun i =>
    ((Finsupp.applyAddHom (0 : Fin n →₀ ℕ)).comp c.symm.toAddMonoidHom).comp (w i)
  have hsingle : ∀ (D' : Y.left.Opens) (hD' : ρ.left ⁻¹ᵁ D' ≤ q.left ⁻¹ᵁ (π.left ⁻¹ᵁ V))
      (t : Γ(P₀, D')), Finsupp.liftAddHom (fun α : Fin n →₀ ℕ =>
        coordinateMonomial ρ ι hD' η α) (Finsupp.single 0 t) =
          (show Γ(P, ρ.left ⁻¹ᵁ D') from (ι.app D').hom t) := fun D' hD' t => by
    rw [Finsupp.liftAddHom_apply_single]
    change pullSection q hD' (∏ i, η i ^ (0 : Fin n →₀ ℕ) i) •
      (show Γ(P, ρ.left ⁻¹ᵁ D') from (ι.app D').hom t) = _
    simp
  refine isMonomialPresentation_of_coordinates p ρ ι h Φ hΦ F hv C hO η (hbij D le_rfl hD) θ
    fun i s => ?_
  have hw : w i s = C.act (preimage_le_comp_preimage p ρ h)
      (restrictVectorField (le_top : U ≤ ⊤) (F i)) (j s) - pullSection q hO (η i) • j s := rfl
  have key : c.symm (w i s) = Finsupp.single 0 (θ i s) := by
    refine Finsupp.ext fun α => ?_
    by_cases hα : α = 0
    · subst hα
      rw [Finsupp.single_eq_same]
      rfl
    rw [Finsupp.single_eq_of_ne hα]
    choose D' hD'D hxD' hA ht using fun x : D => hgen x.1 x.2
    refine Scheme.Modules.eq_of_forall_res_eq D' hD'D
      (fun x hx => Opens.mem_iSup.2 ⟨⟨x, hx⟩, hxD' ⟨x, hx⟩⟩) fun x => ?_
    obtain ⟨t, e⟩ := ht x i (P₀.res (hD'D x) s)
    have e₁ := res_liftAddHom_coordinateMonomial ρ ι η (hD'D x) hO (c.symm (w i s))
    rw [show Finsupp.liftAddHom (fun α => coordinateMonomial ρ ι hO η α) (c.symm (w i s)) = w i s
      from c.apply_symm_apply _] at e₁
    have e₂ : P.res (ρ.left.preimage_mono (hD'D x)) (w i s) =
        (show Γ(P, ρ.left ⁻¹ᵁ D' x) from (ι.app (D' x)).hom t) := by
      rw [hw]
      refine (map_sub (P.presheaf.map (homOfLE (ρ.left.preimage_mono (hD'D x))).op).hom _ _).trans
        ?_
      rw [sub_eq_iff_eq_add]
      refine (C.act_map (preimage_le_comp_preimage p ρ h) (ρ.left.preimage_mono (hD'D x)) _
        (j s)).trans ?_
      refine ((congrArg _ (Scheme.Modules.res_app_pushforward ρ.left ι (hD'D x) s)).trans e).trans
        ?_
      refine congrArg (_ + ·) ?_
      refine ((Scheme.Modules.res_smul (M := P) (ρ.left.preimage_mono (hD'D x)) _ _).trans ?_).symm
      exact congrArg₂ (fun (r : Γ(Z.left, ρ.left ⁻¹ᵁ D' x)) (z : Γ(P, ρ.left ⁻¹ᵁ D' x)) => r • z)
        (InvariantFrame.map_pullSection q hO (ρ.left.preimage_mono (hD'D x)) _)
        (Scheme.Modules.res_app_pushforward ρ.left ι (hD'D x) s)
    rw [e₂, ← hsingle (D' x) ((ρ.left.preimage_mono (hD'D x)).trans hO) t] at e₁
    have e₃ := DFunLike.congr_fun ((hbij _ (hD'D x) (hA x)).1 e₁) α
    rw [Finsupp.single_eq_of_ne hα, Finsupp.mapRange_apply] at e₃
    rw [← e₃]
    exact (map_zero (P₀.presheaf.map (homOfLE (hD'D x)).op).hom).symm
  have e := (c.apply_symm_apply (w i s)).symm.trans (congrArg c key)
  rw [hw, show c (Finsupp.single 0 (θ i s)) = j (θ i s) from hsingle D hO (θ i s)] at e
  exact sub_eq_iff_eq_add.1 e

end SatakeTheory.RankOne.ClassicalLanglands.ConnectionAlong

end
