/-
The degree of a cyclic cover with a prime power of sheets detects first homology up to torsion.
-/
import Canon.Lemmas.CassonGordon.Acyclicity.Evaluation
import Canon.Lemmas.CassonGordon.Bordism.CoverValues
import Canon.Lemmas.CassonGordon.RationalSphere.PrimePower
import Canon.Lemmas.TopologicalTheories.CG.Assembly.Finite
import Canon.Lemmas.TopologicalTheories.CG.CapModel.FiniteCover
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CharacterValues
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CoverCount
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.CyclicBound
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreeCover

/-!
# Degree zero upstairs is torsion

Let a cocycle of degree one identify the first homology of a compact manifold with the integers,
and let the number of sheets be a power of a prime `p`.  Modulo `p` the first homology of the
cover has no more classes than the degrees, so the kernel of the degree is divisible by `p`; being
finitely generated, it is finite.

## Main results

* `FarTopology.CG.exists_zsmul_eq_zero_of_card_mod_le`: the algebra.
* `FarTopology.CG.DegreeCover.exists_zsmul_classHom_eq_zero`: cycles of degree zero have classes
  of finite order.
-/

open CategoryTheory AlgebraicTopology SingularSimplex Set Function Topology TopManifold
open Knot.IsZeroSurgeryOfLift Knot.CassonGordon SingularHomology

noncomputable section

namespace FarTopology.CG

/-- A degree onto the integers of a finitely generated group with at most `p` classes modulo a
prime `p` vanishes only on torsion. -/
theorem exists_zsmul_eq_zero_of_card_mod_le {A : Type} [AddCommGroup A] [AddGroup.FG A] {p : ℕ}
    (hp : p.Prime) (D : A →+ ℤ) {x₁ : A} (hx₁ : D x₁ = 1) {s : Finset A} (hs : s.card ≤ p)
    (hcov : ∀ x, ∃ y ∈ s, ∃ v, x = y + p • v) {x : A} (hx : D x = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • x = 0 := by
  classical
  choose y hy v hv using hcov
  have hD : ∀ x, D x = D (y x) + p * D (v x) := fun x => by
    conv_lhs => rw [hv x, map_add, map_nsmul, nsmul_eq_mul]
  have hj : ∀ j : ℕ, D (j • x₁) = j := fun j => by rw [map_nsmul, hx₁, nsmul_one]
  have hinj : Injective fun j : Fin p => y ((j : ℕ) • x₁) := fun j j' h => by
    have h1 := hD ((j : ℕ) • x₁)
    rw [hj, show y ((j : ℕ) • x₁) = _ from h] at h1
    have h2 := hD ((j' : ℕ) • x₁)
    rw [hj] at h2
    have h3 : ((j : ℕ) : ℤ) ≡ ((j' : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
      Int.modEq_iff_dvd.2 ⟨D (v ((j' : ℕ) • x₁)) - D (v ((j : ℕ) • x₁)), by linarith⟩
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 h3) j.2 j'.2)
  have himg : (Finset.univ.image fun j : Fin p => y ((j : ℕ) • x₁)) = s :=
    Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun j _ => hy _)
      (by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]; exact hs)
  have : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.2 ‹_›
  have : Module.Finite ℤ D.ker := Module.Finite.iff_addGroup_fg.2
    ((AddGroup.fg_iff_addSubgroup_fg D.ker).2
      ((Submodule.fg_iff_addSubgroup_fg (AddSubgroup.toIntSubmodule D.ker)).1
        (IsNoetherian.noetherian _)))
  have : Finite D.ker := _root_.CassonGordon.finite_of_forall_exists_nsmul hp fun k => by
    obtain ⟨j, -, hjy⟩ := Finset.mem_image.1 (himg.symm ▸ hy k.1 : y k.1 ∈
      Finset.univ.image fun j : Fin p => y ((j : ℕ) • x₁))
    have hk : k.1 = (j : ℕ) • x₁ + p • (v k.1 - v ((j : ℕ) • x₁)) := by
      rw [smul_sub]
      nth_rewrite 1 [hv k.1]
      rw [← hjy]
      nth_rewrite 2 [hv ((j : ℕ) • x₁)]
      abel
    have h1 := congrArg D hk
    rw [AddMonoidHom.mem_ker.1 k.2, map_add, hj, map_nsmul, nsmul_eq_mul] at h1
    have hj0 : (j : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt (Int.natCast_dvd_natCast.1
      (⟨-(D (v k.1 - v ((j : ℕ) • x₁))), by linarith⟩ : (p : ℤ) ∣ ((j : ℕ) : ℤ))) j.2
    refine ⟨⟨v k.1 - v ((j : ℕ) • x₁), AddMonoidHom.mem_ker.2 ((mul_eq_zero.1
      (show (p : ℤ) * _ = 0 by rw [h1, hj0, Nat.cast_zero, zero_add])).resolve_left
        (Int.natCast_ne_zero.2 hp.ne_zero))⟩, Subtype.ext ?_⟩
    exact hk.trans (add_eq_right.2 (by rw [hj0, zero_smul]))
  refine ⟨Nat.card D.ker, Int.natCast_ne_zero.2 (Nat.card_pos (α := D.ker)).ne', ?_⟩
  rw [natCast_zsmul]
  exact congrArg Subtype.val (card_nsmul_eq_zero' (G := D.ker) (x := ⟨x, hx⟩))

namespace DegreeCover

variable {X : Type} [TopologicalSpace X] {a : singularCochain X ℤ 1} {n : ℕ}

/-- **Degree zero upstairs is torsion.** -/
theorem exists_zsmul_classHom_eq_zero [CompactSpace X] [PathConnectedSpace X]
    (C : DegreeCover a n) (hX : IsTopologicalManifold 4 X)
    (ha : a ∈ singularCocyclesB ℤ X ℤ 1) {p k : ℕ} [Fact p.Prime] (hn : n = p ^ k)
    (ψ : integralH1 X →+ ℤ) (hψ : Bijective ψ)
    (hread : ∀ c : singularChain X 1, singularChainBoundary X 1 c = 0 →
      Finsupp.linearCombination ℤ a c = ψ (chainClass c))
    (c : (chainD C.E 0).ker)
    (hc : Finsupp.linearCombination ℤ C.degree (finiteChain C.E 1 c.1) = 0) :
    ∃ m : ℤ, m ≠ 0 ∧ m • classHom C.E 0 c = 0 := by
  classical
  have hp : p.Prime := Fact.out
  have : NeZero n := ⟨hn ▸ pow_ne_zero _ hp.ne_zero⟩
  have := hX.t2Space
  -- a loop along which the cocycle is one
  obtain ⟨x₀⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨g, hg⟩ := hψ.2 1
  obtain ⟨l, rfl⟩ := Hurewicz.loopClass_surjective (ψ := coeffEquiv.{0} ℤ) x₀ g
  induction l using Additive.rec with | ofMul l => ?_
  induction l using Quotient.inductionOn with | h γ => ?_
  have hγ : a (ofPath γ) = 1 := by
    have h := hread _ (singularChainBoundary_ofPath γ)
    rw [Finsupp.linearCombination_single, one_smul, chainClass_ofPath γ] at h
    exact h.trans hg
  have := C.pathConnectedSpace ha γ hγ
  -- the deck group
  have hsurj : Surjective C.proj := fun x => by
    obtain ⟨y, hy, -⟩ := C.isCocycleCover.exists_point x 0
    exact ⟨y, hy⟩
  have hval : ∀ (i : ℕ) y, (C.value ((C.deck ^ i) y) : ZMod n) = C.value y + i := fun i y => by
    rw [← zpow_natCast, C.value_zpow, Int.cast_natCast]
  have hfib : ∀ y y' : C.E, C.proj y = C.proj y' → ∃ i : ℕ, y' = (C.deck ^ i) y := fun y y' h => by
    refine ⟨((C.value y' - C.value y : ℤ) : ZMod n).val,
      C.isCocycleCover.eq_of_eq (h.symm.trans (by rw [← zpow_natCast, C.proj_zpow])) ?_⟩
    rw [hval, ZMod.natCast_zmod_val]
    push_cast
    ring
  have hG : C.deck ^ p ^ k = 1 := Homeomorph.ext fun y => C.isCocycleCover.eq_of_eq
    (by rw [← zpow_natCast]; exact C.proj_zpow _ y)
    (by rw [hval, ← hn, ZMod.natCast_self, add_zero]; rfl)
  have hfree : ∀ y i, 0 < i → i < p ^ k → (C.deck ^ i) y ≠ y := fun y i hi hik h => by
    have h1 := hval i y
    rw [h, left_eq_add, ZMod.natCast_eq_zero_iff] at h1
    exact hi.ne' (Nat.eq_zero_of_dvd_of_lt h1 (hn ▸ hik))
  -- the degrees in the coefficients of the count
  let eX := singularHomologyEquivB X 1 ℤ
  let eE := singularHomologyEquivB C.E 1 ℤ
  obtain ⟨-, s, hs, hcov⟩ := degree_dvd_and_card_homology_one_mod_le C.deck C.isCoveringMap hsurj
    C.proj_deck hfib hG hfree (ψ.comp eX.toLinearMap.toAddMonoidHom) (hψ.comp eX.bijective)
  obtain ⟨β, hβ⟩ := exists_hom_chainClass C.degree_mem
  -- a class of degree one
  obtain ⟨δ, hδ⟩ := exists_loop_apply_eq ha γ (n : ℤ)
  obtain ⟨y₀, hy₀⟩ := hsurj x₀
  obtain ⟨Γ, -, hΓ⟩ := C.exists_lift_loop δ (k := 1) (by rw [hδ, hγ]) hy₀
  have hx₁ : β (chainClass (Finsupp.single (ofPath Γ) 1)) = 1 := by
    rw [hβ _ (singularChainBoundary_ofPath Γ), Finsupp.linearCombination_single, one_smul, hΓ]
  have hE := isTopologicalManifold_of_isCoveringMap hX C.isCoveringMap fun x =>
    (Nat.finite_of_card_ne_zero (by rw [C.card_fiber]; exact NeZero.ne n) : Finite _)
  have := compactSpace_of_finite_fibres C.isCoveringMap fun x =>
    (Nat.finite_of_card_ne_zero (by rw [C.card_fiber]; exact NeZero.ne n) : Finite _)
  have : AddGroup.FG (integralH1 C.E) := by
    refine Module.Finite.iff_addGroup_fg.1 ?_
    convert finite_homology hE 1 using 1
    exact Subsingleton.elim _ _
  obtain ⟨m, hm, hm0⟩ := exists_zsmul_eq_zero_of_card_mod_le hp β hx₁ (s := s.image eE)
    ((Finset.card_image_le).trans hs) (fun x => by
      obtain ⟨y, hy, v, hv⟩ := hcov (eE.symm x)
      exact ⟨eE y, Finset.mem_image_of_mem _ hy, eE v, (eE.apply_symm_apply x).symm.trans
        ((congrArg eE hv).trans ((map_add eE _ _).trans (congrArg _ (map_nsmul eE _ _))))⟩)
      (x := eE (classHom C.E 0 c)) (by
      have hcy : singularChainBoundary C.E 1 (finiteChain C.E 1 c.1) = 0 := by
        rw [singularChainBoundary_finiteChain, AddMonoidHom.mem_ker.1 c.2, map_zero]
      refine Eq.trans ?_ ((hβ _ hcy).trans hc)
      refine congrArg β ((eE.apply_symm_apply _).trans ?_)
      exact congrArg (cycleClass ℤ _ 1) ((singularChainLinearEquivFinsupp ℤ C.E 1).symm_apply_apply
        c.1).symm)
  exact ⟨m, hm, eE.injective ((map_zsmul eE m _).trans (hm0.trans (map_zero eE).symm))⟩

end DegreeCover

end FarTopology.CG

end
