/-
Transition classes of a Heegaard splitting have no torsion when first homology has none.
-/
import Canon.Lemmas.FloerAnalysis.BDC.SplittingHomology
import Canon.Lemmas.Surface.KernelCovering
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Transition classes without torsion

On a Heegaard splitting, the classes of maps of the surface to the circle, modulo those which
extend over either side, form a copy of the second cohomology of the manifold.  When the first
homology is free they therefore have no torsion.  Here this is proved directly: if `n` times a
class is a sum of two extending classes, these give a homomorphism of the group of the manifold
modulo `n`; an integral lift of it corrects the two classes to multiples of `n`.

Turaev, *A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds*.

## Main results

* `SeibergWitten.exists_loopPairing_eq`: every character of a handlebody is that of a map to the
  circle.
* `SeibergWitten.mem_sup_range_pullback_of_zsmul_mem`: no torsion among the transition classes.
-/

noncomputable section

open Set Topology Manifold3 FundamentalGroup Bruschlinsky FloerAnalysis FloerAnalysis.BDC

namespace SeibergWitten

/-- The winding of a class along a pushed loop is that of the pulled back class along the loop. -/
theorem loopPairing_abMap {S N : Type*} [TopologicalSpace S] [TopologicalSpace N] (i : C(S, N))
    (x : S) (y : H1 N) (z : Additive (Abelianization (FundamentalGroup S x))) :
    loopPairing (i x) y (abMap i rfl z) = loopPairing x (pullback i y) z := by
  suffices h : (loopPairing (i x) y).comp (abMap i rfl) = loopPairing x (pullback i y) from
    DFunLike.congr_fun h z
  refine addMonoidHom_ext_of fun γ => ?_
  obtain ⟨u, rfl⟩ := cls_surjective y
  show loopPairing (i x) (cls u) (Additive.ofMul (Abelianization.of (mapOfEq i rfl γ))) = _
  rw [mapOfEq_rfl_apply, pullback_cls, loopPairing_cls, loopPairing_cls]
  exact congrArg (fun q => Multiplicative.toAdd (Circle.fundamentalGroupEquiv (u (i x)) q))
    (FundamentalGroup.map_comp_apply u i x γ).symm

/-- **Every character of a handlebody** is the winding of a map to the circle. -/
theorem exists_loopPairing_eq {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {g : ℕ}
    (e : X ≃ₜ handlebody g) (x : X)
    (θ : Additive (Abelianization (FundamentalGroup X x)) →+ ℤ) :
    ∃ a : H1 X, loopPairing x a = θ := by
  obtain ⟨u, γ, -, hγ⟩ := Diag.exists_handlebody_circleMaps g
  let u' : Fin g → C(X, Circle) := fun i => (u i).comp (e : C(X, ↥(handlebody g)))
  let γ' : Fin g → C(Circle, X) := fun i => (e.symm : C(↥(handlebody g), X)).comp (γ i)
  have hγ' : ∀ i k, Circle.degree ((u' i).comp (γ' k)) = if i = k then 1 else 0 := fun i k => by
    refine (congrArg Circle.degree ?_).trans (hγ i k)
    exact ContinuousMap.ext fun z => congrArg (u i) (e.apply_symm_apply (γ k z))
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  let w₀ : ↥(handlebody g) := ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩
  let θ₀ : FundamentalGroup ↥(handlebody g) w₀ →* FundamentalGroup X x :=
    (fundamentalGroupMulEquivOfPathConnected (e.symm w₀) x).toMonoidHom.comp
      (FundamentalGroup.map (e.symm : C(↥(handlebody g), X)) w₀)
  have hθ₀ : Function.Surjective θ₀ := by
    rw [MonoidHom.coe_comp]
    exact (MulEquiv.surjective _).comp (FundamentalGroup.map_homeomorph_bijective e.symm w₀).2
  let t : Fin g → Additive (Abelianization (FundamentalGroup X x)) := fun i =>
    Additive.ofMul (Abelianization.of (θ₀ (ψ.symm (FreeGroup.of i))))
  have ht : AddSubgroup.closure (range t) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    obtain rfl : a = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    obtain ⟨q, rfl⟩ := hθ₀ p
    have hs : Subgroup.closure (range fun i => ψ.symm (FreeGroup.of i)) = ⊤ := by
      rw [show (range fun i => ψ.symm (FreeGroup.of i)) =
          ψ.symm.toMonoidHom '' range FreeGroup.of from range_comp ψ.symm FreeGroup.of,
        ← MonoidHom.map_closure, FreeGroup.closure_range_of,
        Subgroup.map_top_of_surjective _ ψ.symm.surjective]
    exact Subgroup.closure_induction
      (p := fun r _ => Additive.ofMul (Abelianization.of (θ₀ r)) ∈ AddSubgroup.closure (range t))
      (by rintro _ ⟨i, rfl⟩; exact AddSubgroup.subset_closure (mem_range_self i))
      (by simpa only [map_one, ofMul_one] using zero_mem _)
      (fun y z _ _ hy hz => by simpa only [map_mul, ofMul_mul] using add_mem hy hz)
      (fun y _ hy => by simpa only [map_inv, ofMul_inv] using neg_mem hy)
      (show q ∈ Subgroup.closure (range fun i => ψ.symm (FreeGroup.of i)) from
        hs ▸ Subgroup.mem_top q)
  have hinj := injective_of_surjective_of_closure t ht (degreeHom x u')
    (surjective_degreeHom x u' γ' hγ')
  refine ⟨∑ i, θ (loopCls x (γ' i)) • cls (u' i), AddMonoidHom.ext fun z => ?_⟩
  have hz : z = ∑ k, degreeHom x u' z k • loopCls x (γ' k) := hinj <| by
    funext i
    simp [map_sum, map_zsmul, degreeHom_loopCls, Finset.sum_apply, hγ']
  conv_rhs => rw [hz]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    smul_eq_mul, degreeHom, AddMonoidHom.pi_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

variable {M : Type*} [TopologicalSpace M] [T2Space M] {g : ℕ} {H₁ H₂ : Set M}

/-- **No torsion among the transition classes**: on a Heegaard splitting of a space with free
abelianised fundamental group, a class of the surface with a non-zero multiple in the sum of the
classes which extend over either side is in that sum. -/
theorem mem_sup_range_pullback_of_zsmul_mem (h : IsHeegaardSplitting g H₁ H₂)
    (x₀ : ↥(H₁ ∩ H₂)) [Module.Free ℤ (Additive (Abelianization (FundamentalGroup M (x₀ : M))))]
    {n : ℤ} (hn : n ≠ 0) {c : H1 ↥(H₁ ∩ H₂)}
    (hc : n • c ∈
      LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁))))) :
    c ∈
      LinearMap.range (pullback (ContinuousMap.inclusion (inter_subset_left (t := H₂) (s := H₁))))
      ⊔ LinearMap.range
        (pullback (ContinuousMap.inclusion (inter_subset_right (t := H₂) (s := H₁)))) := by
  obtain ⟨e₁, -⟩ := h.exists_homeomorph_fst
  obtain ⟨e₂, -⟩ := h.exists_homeomorph_snd
  have hS : Surface.IsOfType ↥(H₁ ∩ H₂) g 0 0 := h.isOfType_inter
  have := hS.pathConnectedSpace
  have := hS.locallyPathConnectedSpace
  have : PathConnectedSpace ↥(handlebody g) :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_handlebody g)
  have : PathConnectedSpace ↥H₁ := e₁.symm.surjective.pathConnectedSpace e₁.symm.continuous
  have : PathConnectedSpace ↥H₂ := e₂.symm.surjective.pathConnectedSpace e₂.symm.continuous
  set i₁ : C(↥(H₁ ∩ H₂), ↥H₁) := ContinuousMap.inclusion inter_subset_left
  set i₂ : C(↥(H₁ ∩ H₂), ↥H₂) := ContinuousMap.inclusion inter_subset_right
  let k₁ : C(↥H₁, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let k₂ : C(↥H₂, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let f₁ := abMap i₁ (x := x₀) rfl
  let f₂ := abMap i₂ (x := x₀) rfl
  let j₁ := abMap k₁ (x := i₁ x₀) (y := (x₀ : M)) rfl
  let j₂ := abMap k₂ (x := i₂ x₀) (y := (x₀ : M)) rfl
  -- both composites are the map of the surface
  have hj : ∀ z, j₁ (f₁ z) = j₂ (f₂ z) := fun z => by
    suffices hh : j₁.comp f₁ = j₂.comp f₂ from DFunLike.congr_fun hh z
    refine AddMonoidHom.ext fun z => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul z)
    obtain rfl : z = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    refine congrArg (fun q => Additive.ofMul (Abelianization.of q)) ?_
    show mapOfEq k₁ rfl (mapOfEq i₁ rfl p) = mapOfEq k₂ rfl (mapOfEq i₂ rfl p)
    rw [mapOfEq_rfl_apply i₁, mapOfEq_rfl_apply i₂]
    exact (mapOfEq_map i₁ k₁ (k₁.comp i₁) (fun _ => rfl) rfl p).trans
      (mapOfEq_map i₂ k₂ (k₁.comp i₁) (fun _ => rfl) rfl p).symm
  obtain ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, hab⟩ := Submodule.mem_sup.1 hc
  let P := loopPairing (i₁ x₀) a
  let Q := loopPairing (i₂ x₀) b
  have hsum : ∀ z, P (f₁ z) + Q (f₂ z) = n * loopPairing x₀ c z := fun z => by
    show loopPairing (i₁ x₀) a (abMap i₁ rfl z) + loopPairing (i₂ x₀) b (abMap i₂ rfl z) = _
    rw [loopPairing_abMap, loopPairing_abMap, ← AddMonoidHom.add_apply, ← map_add, hab,
      map_zsmul, AddMonoidHom.smul_apply, smul_eq_mul]
  -- the homomorphism modulo `n`
  let red : ℤ →+ ZMod n.natAbs := Int.castAddHom _
  have hred : ∀ m, red m = 0 ↔ n ∣ m := fun m =>
    (ZMod.intCast_zmod_eq_zero_iff_dvd m _).trans Int.natAbs_dvd
  obtain ⟨F, hF₁, hF₂⟩ := exists_monoidHom_of_agree h x₀.2
    (A := Multiplicative (ZMod n.natAbs))
    ((AddMonoidHom.toMultiplicativeRight (red.comp P)).comp Abelianization.of)
    ((AddMonoidHom.toMultiplicativeRight (red.comp (-Q))).comp Abelianization.of) <|
    MonoidHom.ext fun p => by
      refine congrArg Multiplicative.ofAdd (?_ : red (P _) = red (-Q _))
      rw [← sub_eq_zero, ← map_sub, hred, sub_neg_eq_add]
      refine ⟨loopPairing x₀ c (Additive.ofMul (Abelianization.of p)), ?_⟩
      rw [← hsum]
      show P (Additive.ofMul (Abelianization.of (FundamentalGroup.map i₁ x₀ p))) +
          Q (Additive.ofMul (Abelianization.of (FundamentalGroup.map i₂ x₀ p))) =
        P (Additive.ofMul (Abelianization.of (mapOfEq i₁ rfl p))) +
          Q (Additive.ofMul (Abelianization.of (mapOfEq i₂ rfl p)))
      rw [mapOfEq_rfl_apply, mapOfEq_rfl_apply]
  let Fab : Additive (Abelianization (FundamentalGroup M (x₀ : M))) →+ ZMod n.natAbs :=
    MonoidHom.toAdditiveLeft (Abelianization.lift F)
  -- an integral lift
  let bas := Module.Free.chooseBasis ℤ (Additive (Abelianization (FundamentalGroup M (x₀ : M))))
  choose lift hlift using fun i => ZMod.intCast_surjective (Fab (bas i))
  let Θ := (bas.constr ℤ lift).toAddMonoidHom
  have hΘ : red.comp Θ = Fab :=
    congrArg LinearMap.toAddMonoidHom (bas.ext (f₁ := (red.comp Θ).toIntLinearMap)
      (f₂ := Fab.toIntLinearMap) fun i => by simp [Θ, red, hlift])
  have hP : ∀ y, n ∣ P y - Θ (j₁ y) := fun y => by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain rfl : y = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    rw [← hred, map_sub, sub_eq_zero]
    refine Eq.trans ?_ (DFunLike.congr_fun hΘ _).symm
    refine congrArg Multiplicative.toAdd ((DFunLike.congr_fun hF₁ p).symm.trans ?_)
    exact congrArg F (mapOfEq_rfl_apply k₁ p).symm
  have hQ : ∀ y, n ∣ Q y + Θ (j₂ y) := fun y => by
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul y)
    obtain rfl : y = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    rw [← hred, map_add, ← eq_neg_iff_add_eq_zero, eq_comm, neg_eq_iff_eq_neg, ← map_neg]
    refine (DFunLike.congr_fun hΘ _).trans ?_
    refine congrArg Multiplicative.toAdd (Eq.trans ?_ (DFunLike.congr_fun hF₂ p))
    exact congrArg F (mapOfEq_rfl_apply k₂ p)
  -- the two corrected classes
  obtain ⟨a', ha'⟩ := exists_loopPairing_eq e₁ (i₁ x₀)
    (AddMonoidHom.mk' (fun y => (P y - Θ (j₁ y)) / n) fun y y' => by
      rw [← Int.add_ediv_of_dvd_left (hP y)]
      congr 1
      simp only [map_add]
      ring)
  obtain ⟨b', hb'⟩ := exists_loopPairing_eq e₂ (i₂ x₀)
    (AddMonoidHom.mk' (fun y => (Q y + Θ (j₂ y)) / n) fun y y' => by
      rw [← Int.add_ediv_of_dvd_left (hQ y)]
      congr 1
      simp only [map_add]
      ring)
  refine Submodule.mem_sup.2 ⟨_, ⟨a', rfl⟩, _, ⟨b', rfl⟩, ?_⟩
  refine sub_eq_zero.1 (eq_zero_of_loopPairing_eq_zero x₀ _ fun z => ?_)
  refine mul_left_cancel₀ hn ?_
  rw [map_sub, map_add, AddMonoidHom.sub_apply, AddMonoidHom.add_apply, ← loopPairing_abMap i₁,
    ← loopPairing_abMap i₂, ha', hb', mul_zero, mul_sub, mul_add, AddMonoidHom.mk'_apply,
    AddMonoidHom.mk'_apply, Int.mul_ediv_cancel' (hP _), Int.mul_ediv_cancel' (hQ _), ← hsum]
  show P (f₁ z) - Θ (j₁ (f₁ z)) + (Q (f₂ z) + Θ (j₂ (f₂ z))) - (P (f₁ z) + Q (f₂ z)) = 0
  rw [hj]
  ring

end SeibergWitten
