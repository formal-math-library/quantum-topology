/-
A loop on the boundary with value one under the cocycle of a collapse map.
-/
import Canon.Lemmas.TopologicalTheories.Rank.Base.Collapse
import Canon.Lemmas.TopologicalTheories.Rank.Family.Loops
import Canon.Lemmas.TopologicalTheories.Rank.GeneratesOfHomology
import Canon.Lemmas.FundamentalGroup.FreeLoopBased

/-!
# The meridian of a base solution

Let the boundary carry the first homology of a space, which is infinite cyclic, and let a map to
the circle restrict to the collapse on some loop.  Then the pulled back cocycle induces a
homomorphism that is the generator on the image of a loop which generates the boundary.

Route: the collapse has degree one, so some loop has value a generator; the boundary loop has then
value `±1`, and is run backwards if needed.

## Main results

* `FarTopology.Rank.Base.exists_meridianHom`: the loop and the homomorphism.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSimplex Function
open TopManifold TopManifold.IsEquivariantL2Signature TopManifold.IsRhoInvariant
open Knot.GordonLitherland
open TopologicalFour.InfiniteRank (pullCochain isCocycle_of_isGroupCocycle)

noncomputable section

namespace FarTopology.Rank.Base

/-- The positive loop of the circle. -/
def circlePath : Path (1 : Circle) 1 :=
  ⟨⟨fun s => Circle.exp (2 * Real.pi * (s : ℝ)), by fun_prop⟩, by simp, by simp⟩

/-- The homology class of a loop read off a map of the circle. -/
theorem surjective_map_of_loopClass {M : Type} [TopologicalSpace M] {x : M} (p : Path x x)
    (γ : C(Circle, M)) (hγ : ∀ t : unitInterval, γ (Circle.exp (2 * Real.pi * t)) = p t)
    (e : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M) ≃ₗ[ℤ] ℤ)
    (hp : e (Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
      (Additive.ofMul (FundamentalGroup.fromPath ⟦p⟧))) = 1) :
    Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom γ)) := by
  obtain rfl : x = γ 1 := by simpa using (hγ 0).symm
  intro v
  refine ⟨e v • Hurewicz.loopClass (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) 1
    (Additive.ofMul (FundamentalGroup.fromPath ⟦circlePath⟧)), e.injective ?_⟩
  rw [map_zsmul, Hurewicz.loopClass_map, map_zsmul]
  have hp' : p = circlePath.map γ.continuous := Path.ext (funext fun t => (hγ t).symm)
  subst hp'
  refine (congrArg (fun u => e v • u) hp).trans ?_
  simp

/-- The value of the cocycle of the collapse on the positive loop. -/
theorem collapseCochain_circlePath :
    collapseCochain (ofPath circlePath) = Multiplicative.ofAdd 1 := by
  obtain ⟨F⟩ := collapse_homotopic_id
  let H : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun q => (F (q.1, circlePath q.2) : ℂ), by fun_prop⟩
  let γ : Path (collapsePlane 1) (collapsePlane 1) := circlePath.map collapsePlane.continuous
  let γ' : Path (1 : ℂ) 1 :=
    ⟨⟨fun t => (circlePath t : ℂ), by fun_prop⟩, by simp, by simp⟩
  show Multiplicative.ofAdd (argCochain 0 ((TopCat.toSSet.map (TopCat.ofHom collapsePlane)).app
    (op ⦋1⦌) (ofPath circlePath))) = _
  rw [SingularSimplex.toSSet_map_ofPath]
  congr 1
  rw [show argCochain 0 (ofPath γ) = argCochain 0 (ofPath γ') from
    apply_ofPath_eq_of_freeHomotopy_of_isVanishingOn (isVanishingOn_coboundary_argCochain 0) H
      (fun q => Circle.coe_ne_zero _) (fun r => by simp [H]) γ γ'
      (fun s => (congrArg (fun z : Circle => (z : ℂ)) (F.apply_zero _)).symm)
      (fun s => (congrArg (fun z : Circle => (z : ℂ)) (F.apply_one _)).symm)]
  refine argCochain_ofPath_circle 0 one_pos γ' fun t => ?_
  simp [γ', circlePath, Circle.coe_exp]

/-- **The meridian and its homomorphism.** -/
theorem exists_meridianHom {M W : Type} [TopologicalSpace M] [PathConnectedSpace M]
    [TopologicalSpace W] [PathConnectedSpace W] (i : C(M, W))
    (hi : Bijective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom i)))
    (hW : Nonempty (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of W) ≃ₗ[ℤ] ℤ))
    (p : C(W, Circle)) (c : C(Circle, W)) (hc : p.comp c = collapse) :
    ∃ (μ : C(Circle, M)) (ψ : FundamentalGroup W (i (μ 1)) →* Multiplicative ℤ),
      Generates μ ∧ ψ (FundamentalGroup.map i (μ 1) (loopClass μ)) = Multiplicative.ofAdd 1 ∧
      IsGroupCocycle (pullCochain p circleCochain) ∧
      InducesHom (pullCochain p circleCochain) (i (μ 1)) ψ := by
  obtain ⟨e⟩ := hW
  set a := pullCochain p circleCochain
  have ha : IsGroupCocycle a := Rho.isGroupCocycle_pullCochain isGroupCocycle_circleCochain p
  let eM := (LinearEquiv.ofBijective _ hi).trans e
  obtain ⟨x⟩ := (inferInstance : Nonempty M)
  obtain ⟨g, hg⟩ := Hurewicz.loopClass_surjective (ULift.moduleEquiv : ULift.{0} ℤ ≃ₗ[ℤ] ℤ) x
    (eM.symm 1)
  obtain ⟨γ₀, hγ₀⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g.toMul)
  -- the value at a loop that carries the homology is a generator
  have key : ∀ μ : C(Circle, M), Surjective (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom μ)) →
      Linking.cocycleHom ha (i (μ 1)) (FundamentalGroup.map i (μ 1) (loopClass μ)) =
          Multiplicative.ofAdd 1 ∨
        Linking.cocycleHom ha (i (μ 1)) (FundamentalGroup.map i (μ 1) (loopClass μ)) =
          Multiplicative.ofAdd (-1) := by
    intro μ hμ
    have hgen : Generates (i.comp μ) := by
      refine generates_of_surjective _ ?_
      rw [TopCat.ofHom_comp, Functor.map_comp, ConcreteCategory.coe_comp]
      exact hi.2.comp hμ
    set k := Multiplicative.toAdd
      (Linking.cocycleHom ha (i (μ 1)) (FundamentalGroup.map i (μ 1) (loopClass μ))) with hk
    let χ : FundamentalGroup W ((i.comp μ) 1) →* Multiplicative (ZMod k.natAbs) :=
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod k.natAbs))).comp
        (Linking.cocycleHom ha (i (μ 1)))
    have hχ : χ (loopClass (i.comp μ)) = 1 := by
      have : loopClass (i.comp μ) = FundamentalGroup.map i (μ 1) (loopClass μ) := rfl
      rw [this]
      show Multiplicative.ofAdd ((k : ℤ) : ZMod k.natAbs) = 1
      rw [(ZMod.intCast_zmod_eq_zero_iff_dvd k _).2 Int.natAbs_dvd_self]
      rfl
    have hone := hgen.2 _ χ hχ
    let δ : Path (c 1) (i (μ 1)) := PathConnectedSpace.somePath _ _
    have h1 := DFunLike.congr_fun hone (FundamentalGroup.fundamentalGroupMulEquivOfPath δ
      (loopClass c))
    have hval : Linking.cocycleHom ha (i (μ 1))
        (FundamentalGroup.fundamentalGroupMulEquivOfPath δ (loopClass c)) =
        Multiplicative.ofAdd (-1) := by
      rw [loopValue_mulEquivOfPath, mul_comm, ← mul_assoc, mul_inv_cancel, one_mul]
      show (a (ofPath (circlePath.map c.continuous)))⁻¹ = _
      rw [← pullCochain_ofPath (a := a) c circlePath,
        show pullCochain c a = pullCochain (p.comp c) circleCochain from rfl, hc,
        show pullCochain collapse circleCochain = collapseCochain from rfl,
        collapseCochain_circlePath]
      rfl
    have h2 : ((-1 : ℤ) : ZMod k.natAbs) = 0 := by
      have h3 : χ (FundamentalGroup.fundamentalGroupMulEquivOfPath δ (loopClass c)) = 1 := h1
      rw [show χ _ = Multiplicative.ofAdd (((-1 : ℤ)) : ZMod k.natAbs) from
        congrArg (fun u => Multiplicative.ofAdd ((Multiplicative.toAdd u : ℤ) : ZMod k.natAbs))
          hval] at h3
      exact h3
    rcases Int.natAbs_eq_iff.1 (Nat.dvd_one.1 (by
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2
      exact_mod_cast (dvd_neg.1 this))) with h | h
    · exact Or.inl (by rw [← ofAdd_toAdd (Linking.cocycleHom ha _ _), ← hk, h]; rfl)
    · exact Or.inr (by rw [← ofAdd_toAdd (Linking.cocycleHom ha _ _), ← hk, h]; rfl)
  obtain ⟨μ₀, hμ₀⟩ := FundamentalGroup.exists_circleMap γ₀
  obtain ⟨μ₁, hμ₁⟩ := FundamentalGroup.exists_circleMap γ₀.symm
  have hs₀ := surjective_map_of_loopClass γ₀ μ₀ hμ₀ eM (by
    rw [show FundamentalGroup.fromPath (⟦γ₀⟧ : Path.Homotopic.Quotient x x) = g.toMul from
      congrArg FundamentalGroup.fromPath hγ₀, ofMul_toMul, hg, LinearEquiv.apply_symm_apply])
  have hs₁ := surjective_map_of_loopClass γ₀.symm μ₁ hμ₁ (eM.trans (LinearEquiv.neg ℤ)) (by
    rw [show FundamentalGroup.fromPath (⟦γ₀.symm⟧ : Path.Homotopic.Quotient x x) = g.toMul⁻¹ from
      congrArg (fun q => (FundamentalGroup.fromPath q)) (show (⟦γ₀.symm⟧ :
        Path.Homotopic.Quotient x x) = (FundamentalGroup.toPath g.toMul).symm by rw [← hγ₀]; rfl),
      ofMul_inv, map_neg, LinearEquiv.trans_apply, map_neg, ofMul_toMul, hg]
    simp)
  have hrev : Linking.cocycleHom ha (i (μ₁ 1)) (FundamentalGroup.map i (μ₁ 1) (loopClass μ₁)) =
      (Linking.cocycleHom ha (i (μ₀ 1)) (FundamentalGroup.map i (μ₀ 1) (loopClass μ₀)))⁻¹ := by
    show (a (ofPath _))⁻¹ = ((a (ofPath _))⁻¹)⁻¹
    rw [inv_inv]
    refine (congrArg (fun s => (a s)⁻¹) (ofPath_eq_ofPath_of_forall _ (γ₀.map i.continuous).symm
      fun t => congrArg i (hμ₁ t))).trans ?_
    rw [(isCocycle_of_isGroupCocycle ha).ofPath_symm, inv_inv]
    exact congrArg a (ofPath_eq_ofPath_of_forall (γ₀.map i.continuous) _ fun t =>
      congrArg i (hμ₀ t).symm)
  rcases key μ₀ hs₀ with h | h
  · exact ⟨μ₀, _, generates_of_surjective μ₀ hs₀, h, ha, Linking.inducesHom_cocycleHom ha _⟩
  · exact ⟨μ₁, _, generates_of_surjective μ₁ hs₁, by rw [hrev, h]; rfl, ha,
      Linking.inducesHom_cocycleHom ha _⟩

end FarTopology.Rank.Base

end
