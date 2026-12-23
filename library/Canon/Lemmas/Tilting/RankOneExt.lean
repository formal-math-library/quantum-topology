/-
Extensions of modules with Weyl filtrations by modules with dual Weyl filtrations split, for the
restricted quantum group of rank one.
-/
import Canon.Lemmas.Tilting.RankOneSplitting
import Canon.Lemmas.Tilting.ExtensionSplitting
import Canon.Lemmas.Tilting.RankOneMonoidal
import Canon.Lemmas.Tilting.DualTilting
import Canon.Lemmas.Tilting.RankOneWeights
import Canon.Lemmas.QuantumGroup.RestrictedDual

/-!
# Vanishing of the first extension group, in rank one

Let `U` be the restricted quantum group of a Cartan datum of rank one at a unit `ζ` of a field
`k` of characteristic zero.

* `QuantumGroup.RestrictedUq.weightSpace_neg_ne_bot_of_dualRep`: the weights of the dual of a
  representation of type 1 are the negatives of its weights.
* `Tilting.extensionsSplit_weylModule_dualWeylModule`: every extension of a Weyl module by the
  dual of a Weyl module, with finite-dimensional middle term of type 1, splits.
* `Tilting.exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration`: every short exact
  sequence `0 → S → B → Q → 0` in which `Q` has a Weyl filtration, `S` has a dual Weyl
  filtration and `B` is finite-dimensional of type 1 splits.
* `Tilting.not_exists_section_mkQ_weylModule`: no submodule of a Weyl module other than zero
  and the whole module is a direct summand.
* `Tilting.exists_submodule_not_exists_section_weylModule_two`: at a parameter with
  `ζ_i ^ 2 = -1` the Weyl module of highest weight `2` is the middle term of a short exact
  sequence that does not split.
-/

namespace QuantumGroup.RestrictedUq

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] [Algebra ℚ k] {ζ : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}

/-- Over a field, a weight of the dual of a representation of type 1 is the negative of a weight
of the representation. -/
theorem weightSpace_neg_ne_bot_of_dualRep (hρ : IsTypeOne ρ) {z : I → ℤ}
    (hz : weightSpace (Hopf.dualRep ρ) z ≠ ⊥) : weightSpace ρ (-z) ≠ ⊥ := by
  obtain ⟨φ, hφ, hφ0⟩ := (Submodule.ne_bot_iff _).1 hz
  have hex : ∃ y : I → ℤ, ∃ v ∈ weightSpace ρ y, φ v ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hφ0 (LinearMap.ext fun v => ?_)
    have hle : (⨆ y : I → ℤ, weightSpace ρ y) ≤ LinearMap.ker φ :=
      iSup_le fun y v hv => LinearMap.mem_ker.2 (hcon y v hv)
    unfold IsTypeOne at hρ
    rw [hρ] at hle
    exact LinearMap.mem_ker.1 (hle Submodule.mem_top)
  obtain ⟨y, v, hv, hφv⟩ := hex
  have hzy : z = -y := by
    by_contra hne
    obtain ⟨j, hj⟩ := cartanCharacter_separated C ζ hne
    apply hj
    have h1 := (mem_weightSpace_iff_cartanOperator (Hopf.dualRep ρ) z φ).1 hφ j
    have h2 := LinearMap.congr_fun h1 v
    rw [LinearMap.smul_apply, smul_eq_mul] at h2
    rcases j with i | ⟨i, t⟩
    · have h3 : cartanOperator (Hopf.dualRep ρ) (Sum.inl i) φ v =
          cartanCharacter C ζ (-y) (Sum.inl i) * φ v := by
        change φ (ρ (HopfAlgebra.antipode k
          (K (RootDatum.rootLattice C) k ζ ((RootDatum.rootLattice C).root i))) v) = _
        rw [antipode_K, K_neg_root_apply_of_mem_weightSpace hv, map_smul, smul_eq_mul]
        change _ = (((ζ ^ C.d i) ^ (-y) i : kˣ) : k) * φ v
        rw [Pi.neg_apply, zpow_neg]
      rw [h3] at h2
      exact (mul_right_cancel₀ hφv h2).symm
    · have h3 : cartanOperator (Hopf.dualRep ρ) (Sum.inr (i, t)) φ v =
          cartanCharacter C ζ (-y) (Sum.inr (i, t)) * φ v := by
        change φ (ρ (HopfAlgebra.antipode k
          (kBinomial (RootDatum.rootLattice C) k ζ i 0 t)) v) = _
        rw [antipode_kBinomial_zero_apply_of_mem_weightSpace hv, map_smul, smul_eq_mul]
        rfl
      rw [h3] at h2
      exact (mul_right_cancel₀ hφv h2).symm
  refine (Submodule.ne_bot_iff _).2 ⟨v, ?_, fun h0 => hφv (by rw [h0, map_zero])⟩
  rw [hzy, neg_neg]
  exact hv

end QuantumGroup.RestrictedUq

namespace Tilting

open QuantumGroup

universe w

section RankOne

variable {I : Type*} [Unique I] (C : CartanDatum I) {k : Type*} [Field k] [Algebra ℚ k] (ζ : kˣ)

/-- In rank one, a weight `z` of an extension of the Weyl module of highest weight `n` by the
dual of the Weyl module of highest weight `m` is one of `n, n - 2, …, -n`, or its negative is
one of `m, m - 2, …, -m`. -/
theorem exists_eq_of_weightSpace_extension_ne_bot {B : Type*} [AddCommGroup B] [Module k B]
    [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
    [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
    {x y : I → ℤ} (n m : ℕ) (hn : x default = n) (hm : y default = m)
    (i : DualWeylModule C k ζ y →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ x)
    (hi : Function.Injective i) (hip : Function.Exact i p) {z : I → ℤ}
    (hz : RestrictedUq.weightSpace (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) z ≠ ⊥) :
    (∃ j : Fin (n + 1), z default = (n : ℤ) - 2 * ((j : ℕ) : ℤ)) ∨
      ∃ j : Fin (m + 1), -z default = (m : ℤ) - 2 * ((j : ℕ) : ℤ) := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1 hz
  by_cases hpv : p v = 0
  · obtain ⟨c, rfl⟩ := (hip v).1 hpv
    have hc0 : c ≠ 0 := fun h => hv0 (by rw [h, map_zero])
    have hc : c ∈ RestrictedUq.weightSpace (Hopf.dualRep (WeylModule.action C k ζ y)) z :=
      RestrictedUq.mem_weightSpace_of_injective (f := i.restrictScalars k)
        (fun a => LinearMap.ext fun w => i.map_smul a w) hi hv
    have h1 := RestrictedUq.weightSpace_neg_ne_bot_of_dualRep
      (isTypeOne_weylModule_of_unique C k ζ y m hm) ((Submodule.ne_bot_iff _).2 ⟨c, hc, hc0⟩)
    exact Or.inr (exists_eq_of_weightSpace_weylModule_ne_bot C k ζ y m hm h1)
  · have hpv' : p v ∈ RestrictedUq.weightSpace (WeylModule.action C k ζ x) z :=
      RestrictedUq.map_weightSpace_le (f := p.restrictScalars k)
        (fun a => LinearMap.ext fun w => p.map_smul a w) z ⟨v, hv, rfl⟩
    exact Or.inl (exists_eq_of_weightSpace_weylModule_ne_bot C k ζ x n hn
      ((Submodule.ne_bot_iff _).2 ⟨_, hpv', hpv⟩))

/-- In rank one every extension of a Weyl module by the dual of a Weyl module, with
finite-dimensional middle term of type 1, splits.  If the highest weight of the Weyl module is
the greater one, the surjection onto it splits since its highest weight is maximal in the
extension; otherwise the dual of the extension is an extension of the dual by a Weyl module
whose highest weight is maximal, and the splitting is transposed back through the isomorphism
with the double dual. -/
theorem extensionsSplit_weylModule_dualWeylModule {x y : I → ℤ} (hx : C.IsDominant x)
    (hy : C.IsDominant y) :
    ExtensionsSplit.{w} C ζ (WeylModule C k ζ x) (DualWeylModule C k ζ y) := by
  intro B _ _ _ _ _ hB i p hi hp hip
  have hn : x default = ((x default).toNat : ℤ) := (Int.toNat_of_nonneg (hx default)).symm
  have hm : y default = ((y default).toNat : ℤ) := (Int.toNat_of_nonneg (hy default)).symm
  have hW := fun (z : I → ℤ) hz =>
    exists_eq_of_weightSpace_extension_ne_bot C ζ _ _ hn hm i p hi hip (z := z) hz
  rcases le_or_gt (y default) (x default) with hle | hlt
  · refine exists_section_of_surjective_weylModule C ζ hB (fun z hz => ?_) p hp
    by_contra hne
    rcases hW z hne with ⟨j, hj⟩ | ⟨j, hj⟩
    · have := j.2
      omega
    · have := j.2
      omega
  · have hpiv := RestrictedUq.isPivotalElem_K_twoRho C ζ (isFiniteType_of_unique C)
    let _ : Module (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k B) :=
      dualModule k _ B
    have : IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) (Module.Dual k B) :=
      isScalarTower_dualModule k _ B
    have hX : RestrictedUq.IsTypeOne (Algebra.lsmul k k (Module.Dual k B) :
        RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Module.Dual k B)) :=
      RestrictedUq.IsTypeOne.dualRep hB
    have hmax : ∀ z : I → ℤ, y default < z default →
        RestrictedUq.weightSpace (Algebra.lsmul k k (Module.Dual k B) :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k (Module.Dual k B)) z =
          ⊥ := by
      intro z hz
      by_contra hne
      have h1 : RestrictedUq.weightSpace (Algebra.lsmul k k B :
          RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B) (-z) ≠ ⊥ :=
        RestrictedUq.weightSpace_neg_ne_bot_of_dualRep hB hne
      rcases hW (-z) h1 with ⟨j, hj⟩ | ⟨j, hj⟩
      · have := j.2
        rw [Pi.neg_apply] at hj
        omega
      · have := j.2
        rw [Pi.neg_apply, neg_neg] at hj
        omega
    have hfin : Module.Finite k (WeylModule C k ζ y) :=
      Module.Finite.equiv (WeylModule.rankOneCoord C k ζ y (y default).toNat hm).symm
    let e := doubleDualEquiv hpiv (WeylModule.action C k ζ y)
    have he : Hopf.IsRepHom (WeylModule.action C k ζ y)
        (Hopf.dualRep (Hopf.dualRep (WeylModule.action C k ζ y))) e.toLinearMap :=
      isRepHom_doubleDualEquiv hpiv _
    let i' : Module.Dual k B →ₗ[k] Module.Dual k (Module.Dual k (WeylModule C k ζ y)) :=
      (i.restrictScalars k).dualMap
    have hi' : Function.Surjective i' := LinearMap.dualMap_surjective_of_injective hi
    let g : Module.Dual k B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] WeylModule C k ζ y :=
      { toFun := fun φ => e.symm (i' φ)
        map_add' := fun φ ψ => by rw [map_add, map_add]
        map_smul' := fun a φ => by
          have h1 : i' (a • φ) =
              Hopf.dualRep (Hopf.dualRep (WeylModule.action C k ζ y)) a (i' φ) := by
            have key : ∀ c : DualWeylModule C k ζ y,
                φ (HopfAlgebra.antipode k a • i c) = φ (i (HopfAlgebra.antipode k a • c)) :=
              fun c => by rw [i.map_smul]
            exact LinearMap.ext fun c => key c
          have h2 := he.symm.apply a (i' φ)
          change e.symm (i' (a • φ)) = a • e.symm (i' φ)
          rw [h1]
          exact h2 }
    have hg : Function.Surjective g := fun w => by
      obtain ⟨φ, hφ⟩ := hi' (e w)
      exact ⟨φ, (LinearEquiv.symm_apply_eq e).2 hφ⟩
    obtain ⟨s, hs⟩ := exists_section_of_surjective_weylModule C ζ hX hmax g hg
    have hs' : ∀ w, i' (s w) = e w := fun w =>
      (LinearEquiv.symm_apply_eq e).1 (LinearMap.congr_fun hs w)
    let r : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] DualWeylModule C k ζ y :=
      { toFun := fun b => (s.restrictScalars k).flip
          (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • b)
        map_add' := fun b b' => by
          rw [smul_add, map_add]
          rfl
        map_smul' := fun a b => by
          refine LinearMap.ext fun w => ?_
          change s w (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • a • b) =
            s (HopfAlgebra.antipode k a • w)
              (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • b)
          rw [s.map_smul]
          change _ = s w (HopfAlgebra.antipode k (HopfAlgebra.antipode k a) •
            RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • b)
          rw [smul_smul, smul_smul, hpiv.antipode_antipode_mul] }
    have hr : ∀ (c : DualWeylModule C k ζ y) (w : WeylModule C k ζ y),
        s w (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • i c) =
          Module.Dual.eval k (WeylModule C k ζ y) w c := by
      intro c w
      rw [← i.map_smul]
      change i' (s w) (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho • c) = _
      rw [hs']
      change Module.Dual.eval k (WeylModule C k ζ y) (WeylModule.action C k ζ y
          (HopfAlgebra.antipode k (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho))
          (WeylModule.action C k ζ y
            (RestrictedUq.K (RootDatum.rootLattice C) k ζ C.twoRho) w)) c = _
      rw [← Module.End.mul_apply, ← map_mul, hpiv.isGroupLikeElem.antipode_mul_cancel, map_one]
      rfl
    refine ((hip.split_tfae hi hp).out 1 0 rfl rfl).1 ⟨r, LinearMap.ext fun c => ?_⟩
    change @Eq (Module.Dual k (WeylModule C k ζ y)) (r (i c)) c
    exact LinearMap.ext fun w => hr c w

variable {Q S : Type*} [AddCommGroup Q]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) Q] [AddCommGroup S]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) S]
  {B : Type*} [AddCommGroup B] [Module k B]
  [Module (RestrictedUq (RootDatum.rootLattice C) k ζ) B]
  [IsScalarTower k (RestrictedUq (RootDatum.rootLattice C) k ζ) B] [Module.Finite k B]

/-- In rank one the first extension group of a module with a Weyl filtration by a module with a
dual Weyl filtration vanishes: every short exact sequence `0 → S → B → Q → 0` in which `Q` has
a Weyl filtration, `S` has a dual Weyl filtration and `B` is finite-dimensional of type 1
splits.  The base case is `Tilting.extensionsSplit_weylModule_dualWeylModule`; the filtrations
are then treated one after the other. -/
theorem exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration
    (hB : RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hQ : HasWeylFiltration C k ζ Q) (hS : HasDualWeylFiltration C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    ∃ s : Q →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B, p ∘ₗ s = LinearMap.id :=
  (ExtensionsSplit.of_hasFiltration_left
    (W := fun x : {x : I → ℤ // C.IsDominant x} => WeylModule C k ζ x.1) hQ
    fun x => ExtensionsSplit.of_hasFiltration_right
      (W := fun y : {y : I → ℤ // C.IsDominant y} => DualWeylModule C k ζ y.1) hS
      fun y => extensionsSplit_weylModule_dualWeylModule C ζ x.2 y.2) B hB i p hi hp hip

/-- In rank one the middle term of a short exact sequence `0 → S → B → Q → 0` in which `Q` has a
Weyl filtration, `S` has a dual Weyl filtration and `B` is finite-dimensional of type 1 is
the direct sum of `S` and `Q`, compatibly with the two maps. -/
theorem exists_linearEquiv_prod_of_hasWeylFiltration_of_hasDualWeylFiltration
    (hB : RestrictedUq.IsTypeOne (Algebra.lsmul k k B :
      RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k B))
    (hQ : HasWeylFiltration C k ζ Q) (hS : HasDualWeylFiltration C k ζ S)
    (i : S →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] B)
    (p : B →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] Q)
    (hi : Function.Injective i) (hp : Function.Surjective p) (hip : Function.Exact i p) :
    ∃ e : B ≃ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ] S × Q,
      i = e.symm.toLinearMap ∘ₗ LinearMap.inl _ S Q ∧
        p = LinearMap.snd _ S Q ∘ₗ e.toLinearMap :=
  ((hip.split_tfae hi hp).out 0 2 rfl rfl).1
    (exists_section_of_hasWeylFiltration_of_hasDualWeylFiltration C ζ hB hQ hS i p hi hp hip)

end RankOne

section NonSplit

variable {I : Type*} [Unique I] (C : CartanDatum I) (k : Type*) [Field k] (ζ : kˣ)
  (x : I → ℤ) (n : ℕ) (hx : x default = n)

include hx in
/-- In rank one a Weyl module is indecomposable: for a submodule `N` other than zero and the
whole module the quotient map has no section, since an idempotent endomorphism of a Weyl module
is `0` or the identity. -/
theorem not_exists_section_mkQ_weylModule
    (N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x))
    (hbot : N ≠ ⊥) (htop : N ≠ ⊤) :
    ¬ ∃ s : (WeylModule C k ζ x ⧸ N) →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      WeylModule C k ζ x, N.mkQ ∘ₗ s = LinearMap.id := by
  rintro ⟨s, hs⟩
  have hs' : ∀ w, N.mkQ (s (N.mkQ w)) = N.mkQ w := fun w => LinearMap.congr_fun hs _
  have hf : Hopf.IsRepHom (WeylModule.action C k ζ x) (WeylModule.action C k ζ x)
      ((s ∘ₗ N.mkQ).restrictScalars k) :=
    fun a => LinearMap.ext fun w => (s ∘ₗ N.mkQ).map_smul a w
  have hff : (s ∘ₗ N.mkQ).restrictScalars k ∘ₗ (s ∘ₗ N.mkQ).restrictScalars k =
      (s ∘ₗ N.mkQ).restrictScalars k :=
    LinearMap.ext fun w => congrArg s (hs' w)
  rcases eq_zero_or_eq_id_of_isRepHom_weylModule C k ζ x n hx hf hff with h0 | h1
  · refine htop (eq_top_iff.2 fun w _ => ?_)
    have h2 : s (N.mkQ w) = 0 := LinearMap.congr_fun h0 w
    have h3 := hs' w
    rw [h2, map_zero] at h3
    exact (Submodule.Quotient.mk_eq_zero N).1 h3.symm
  · refine hbot ((Submodule.eq_bot_iff N).2 fun w hw => ?_)
    have h2 : s (N.mkQ w) = w := LinearMap.congr_fun h1 w
    have h3 : N.mkQ w = 0 := (Submodule.Quotient.mk_eq_zero N).2 hw
    rw [← h2, h3, map_zero]

variable [Algebra ℚ k]

/-- In rank one, at a parameter with `ζ_i ^ 2 = -1`, the Weyl module of highest weight `2` has
a submodule whose quotient map has no section: the kernel of the invariant pairing, which is
neither zero, since the module is not isomorphic to its dual, nor the whole module. -/
theorem exists_submodule_not_exists_section_weylModule_two (hx2 : x default = 2)
    (hq : ((ζ ^ C.d default : kˣ) : k) ^ 2 = -1) :
    ∃ N : Submodule (RestrictedUq (RootDatum.rootLattice C) k ζ) (WeylModule C k ζ x),
      ¬ ∃ s : (WeylModule C k ζ x ⧸ N) →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
        WeylModule C k ζ x, N.mkQ ∘ₗ s = LinearMap.id := by
  have hx' : x default = ((2 : ℕ) : ℤ) := hx2
  have hfin : Module.Finite k (WeylModule C k ζ x) :=
    Module.Finite.equiv (WeylModule.rankOneCoord C k ζ x 2 hx').symm
  have hrep := isRepHom_weylPairing C k ζ x 2 hx'
  let P : WeylModule C k ζ x →ₗ[RestrictedUq (RootDatum.rootLattice C) k ζ]
      DualWeylModule C k ζ x :=
    { toFun := fun w => weylPairing C k ζ x 2 hx' w
      map_add' := fun w w' => map_add _ w w'
      map_smul' := fun a w => hrep.apply a w }
  refine ⟨LinearMap.ker P, not_exists_section_mkQ_weylModule C k ζ x 2 hx' _ ?_ ?_⟩
  · intro hbot
    have hP : Function.Injective P := LinearMap.ker_eq_bot.1 hbot
    have hinj : Function.Injective (weylPairing C k ζ x 2 hx') := fun _ _ h => hP h
    let e : WeylModule C k ζ x ≃ₗ[k] Module.Dual k (WeylModule C k ζ x) :=
      LinearMap.linearEquivOfInjective (weylPairing C k ζ x 2 hx') hinj
        Subspace.dual_finrank_eq.symm
    have he : Hopf.IsRepHom (WeylModule.action C k ζ x)
        (Hopf.dualRep (WeylModule.action C k ζ x)) e.toLinearMap := hrep
    exact not_hasDualWeylFiltration_weylModule_two C k ζ x hx2 hq
      (hasFiltration_of_linearEquiv_apply _
        (i := ⟨x, fun i => by rw [Unique.eq_default i, hx2]; norm_num⟩) (he.toLinearEquiv e))
  · intro htop
    have h0 : P (WeylModule.highestWeightVector C k ζ x) = 0 :=
      LinearMap.mem_ker.1 (by rw [htop]; exact Submodule.mem_top)
    have h1 : weylPairing C k ζ x 2 hx' (WeylModule.highestWeightVector C k ζ x)
        ((WeylModule.rankOneCoord C k ζ x 2 hx').symm (Pi.single (Fin.rev 0) 1)) = 0 := by
      have h2 : weylPairing C k ζ x 2 hx' (WeylModule.highestWeightVector C k ζ x) = 0 := h0
      rw [h2, LinearMap.zero_apply]
    rw [highestWeightVector_eq_symm_single C k ζ x 2 hx', weylPairing_symm_single_left,
      LinearEquiv.apply_symm_apply, Pi.single_eq_same, mul_one] at h1
    exact (isUnit_pairCoeff (ζ ^ C.d default) (n := 2) (j := ((0 : Fin (2 + 1)) : ℕ))
      (by rw [Fin.val_zero, qBinomial_zero_right]; exact isUnit_one)).ne_zero h1

end NonSplit

end Tilting
