/-
The map `q^(-B) Θ τ` is a morphism of `Rep_q^fd(G)` at every unit of every commutative ring.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiAction
import Canon.Lemmas.QuantumGroup.QuasiRFamily.DividedRelations
import Canon.Lemmas.QuantumGroup.RepFd.QuasiLegs
import Canon.QuantumGroup.LusztigRepBraiding

/-!
# Lusztig's braiding maps are morphisms at every unit

At a root of unity the divided powers are not multiples of powers, so that the relations of the
quasi-R-matrix with `E_i` and `F_i` do not suffice.  Its relations with all the divided powers
give the relations of the sum `T` of its components on `X ⊗ Y`, and with the values of `q^B` on
the roots these show that `T Π τ` commutes with the divided powers.

* `FreeLusztigRep.finsum_flipAction_mul_dividedE`,
  `FreeLusztigRep.finsum_flipAction_mul_dividedF`: `Δ(u) T = T Δ̄(u)` for divided powers `u`.
* `FreeLusztigRep.exists_hom_of_isLusztigBraidingInvAt`: a map with Lusztig's values is a
  morphism, over every ring at every unit.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace LusztigRep

/-- The action with exchanged legs is the external action, conjugated by the exchange. -/
theorem flipAction_eq_conj_extTensorRep (X Y : LusztigRep G k q)
    (t : RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
      RestrictedUq (RootDatum.rootLattice G.cartan) k q) :
    flipAction X Y t = (TensorProduct.comm k Y.V X.V).conjAlgEquiv k
      (Hopf.extTensorRep (Y.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
        (X.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)) t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => exact TensorProduct.ext' fun v w => rfl
  | add s t hs ht => rw [map_add, map_add, map_add, hs, ht]

/-- The exchange of the factors exchanges the factors of a map of tensor products. -/
theorem conj_comm_map {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    (a : Module.End k W) (b : Module.End k V) :
    (TensorProduct.comm k W V).conjAlgEquiv k (TensorProduct.map a b) = TensorProduct.map b a :=
  TensorProduct.ext' fun _ _ => rfl

end LusztigRep

namespace FreeLusztigRep

open LusztigRep (flipAction)

variable (X Y : FreeLusztigRep G k q)
variable {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}
  (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)

include hΘ

/-- A relation in every degree, with shifts of the degree, gives one of the sum of the
components. -/
theorem finsum_flipAction_shift {n : ℕ} (a b : ℕ → k)
    (L R : ℕ → Module.End k (X.obj.V ⊗[k] Y.obj.V)) (c d : ℕ → (I →₀ ℤ))
    (h : ∀ ν, ∑ s ∈ Finset.range (n + 1), a s • (L s * flipAction X.obj Y.obj (Θ (ν - c s))) =
      ∑ s ∈ Finset.range (n + 1), b s • (flipAction X.obj Y.obj (Θ (ν - d s)) * R s)) :
    (∑ s ∈ Finset.range (n + 1), a s • L s) * (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) =
      (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) * ∑ s ∈ Finset.range (n + 1), b s • R s := by
  have hfin := hasFiniteSupport_flipAction X Y hΘ
  have hfin' : ∀ e : I →₀ ℤ,
      (fun ν => flipAction X.obj Y.obj (Θ (ν - e))).HasFiniteSupport := fun e =>
    hfin.preimage (fun a _ b _ h => sub_left_injective h)
  have hshift : ∀ e : I →₀ ℤ, ∑ᶠ ν, flipAction X.obj Y.obj (Θ (ν - e)) =
      ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) := fun e =>
    finsum_comp_equiv (Equiv.subRight e) (f := fun ν => flipAction X.obj Y.obj (Θ ν))
  have hsum := finsum_congr h
  rw [finsum_sum_comm _ _ fun s _ => (hfin' (c s)).subset fun ν hν h0 => hν (by simp_all),
    finsum_sum_comm _ _ fun s _ => (hfin' (d s)).subset fun ν hν h0 => hν (by simp_all)]
    at hsum
  rw [Finset.sum_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun s _ => ?_).trans
    (hsum.trans (Finset.sum_congr rfl fun s _ => ?_))
  · rw [← smul_finsum' _ ((hfin' (c s)).subset fun ν hν h0 => hν (by simp_all)),
      ← mul_finsum' _ _ (hfin' (c s)), hshift, smul_mul_assoc]
  · rw [← smul_finsum' _ ((hfin' (d s)).subset fun ν hν h0 => hν (by simp_all)),
      ← finsum_mul' _ _ (hfin' (d s)), hshift, mul_smul_comm]

/-- **`Δ(E_i^(n)) T = T Δ̄(E_i^(n))`** on `X ⊗ Y`. -/
theorem finsum_flipAction_mul_dividedE (i : I) (n : ℕ) :
    (∑ s ∈ Finset.range (n + 1), (((q ^ G.cartan.d i : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i (n - s)))
          (Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i s *
            RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i) ^ (n - s)))) *
      (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) =
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) *
      ∑ s ∈ Finset.range (n + 1), ((((q ^ G.cartan.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i s))
          (Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i (n - s) *
            RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i) ^ s)) := by
  classical
  refine finsum_flipAction_shift X Y hΘ _ _ _ _
    (fun s => (n - s) • (RootDatum.rootLattice G.cartan).root i)
    (fun s => s • (RootDatum.rootLattice G.cartan).root i) fun ν => ?_
  have h := congrArg ((TensorProduct.comm k Y.obj.V X.obj.V).conjAlgEquiv k)
    (hΘ.sum_dividedE_mul (Y.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
      (X.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)) G.isFiniteType ν i n)
  simpa only [map_sum, map_smul, map_mul, map_pow, LusztigRep.conj_comm_map,
    ← LusztigRep.flipAction_eq_conj_extTensorRep, AlgHom.comp_apply,
    RestrictedUq.ofRootLattice_E, RestrictedUq.ofRootLattice_K, map_neg, Uq.rootSum_root] using h

/-- **`Δ(F_i^(n)) T = T Δ̄(F_i^(n))`** on `X ⊗ Y`. -/
theorem finsum_flipAction_mul_dividedF (i : I) (n : ℕ) :
    (∑ s ∈ Finset.range (n + 1), (((q ^ G.cartan.d i : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (X.obj.ρ (RestrictedUq.F G.latticeDatum k q i s *
            RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i) ^ (n - s)))
          (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i (n - s)))) *
      (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) =
    (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) *
      ∑ s ∈ Finset.range (n + 1), ((((q ^ G.cartan.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        TensorProduct.map (X.obj.ρ (RestrictedUq.F G.latticeDatum k q i (n - s) *
            RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i) ^ s))
          (Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i s)) := by
  classical
  refine finsum_flipAction_shift X Y hΘ _ _ _ _
    (fun s => (n - s) • (RootDatum.rootLattice G.cartan).root i)
    (fun s => s • (RootDatum.rootLattice G.cartan).root i) fun ν => ?_
  have h := congrArg ((TensorProduct.comm k Y.obj.V X.obj.V).conjAlgEquiv k)
    (hΘ.sum_dividedF_mul (Y.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q))
      (X.obj.ρ.comp (RestrictedUq.ofRootLattice G.latticeDatum k q)) G.isFiniteType ν i n)
  simpa only [map_sum, map_smul, map_mul, map_pow, LusztigRep.conj_comm_map,
    ← LusztigRep.flipAction_eq_conj_extTensorRep, AlgHom.comp_apply,
    RestrictedUq.ofRootLattice_F, RestrictedUq.ofRootLattice_K, map_neg, Uq.rootSum_root] using h

end FreeLusztigRep

namespace RibbonDatum

variable (D : RibbonDatum G k q)

/-- `q^B` on two weights moved by multiples of a simple root. -/
theorem bicharacter_add_zsmul_root (x y : Λ) (i : I) (a b : ℤ) :
    D.bicharacter (x + a • G.root i) (y + b • G.root i) = D.bicharacter x y *
      q ^ (b * G.rootPairing i x + a * G.rootPairing i y +
        a * b * G.rootPairing i (G.root i)) := by
  simp only [RibbonDatum.bicharacter]
  conv_rhs => arg 2; rw [show q = D.qRoot ^ D.denom from D.qRoot_zpow.symm]
  rw [← zpow_mul, ← zpow_add]
  congr 1
  simp only [map_add, map_zsmul, AddMonoidHom.add_apply, AddMonoidHom.smul_apply, smul_eq_mul,
    D.form_root, D.form_symm (G.root i) y]
  ring

end RibbonDatum

namespace FreeLusztigRep

open LusztigRep (flipAction IsLusztigBraidingInvAt)

variable {X Y : FreeLusztigRep G k q} {D : RibbonDatum G k q}
variable {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan) k q ⊗[k]
    RestrictedUq (RootDatum.rootLattice G.cartan) k q}

/-- **A map with the values of the inverse of Lusztig's braiding is a morphism**, over every
commutative ring and at every unit, in particular at roots of unity. -/
theorem exists_hom_of_isLusztigBraidingInvAt (hΘ : RestrictedUq.IsQuasiRMatrix G.cartan k q Θ)
    {c : Y.obj.V ⊗[k] X.obj.V →ₗ[k] X.obj.V ⊗[k] Y.obj.V}
    (hc : IsLusztigBraidingInvAt D Θ X.obj Y.obj c) :
    ∃ f : Y ⊗ X ⟶ X ⊗ Y, f.hom.1 = c := by
  classical
  let T := ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)
  have hc1 : ∀ {x y : Λ} {v : X.obj.V} {w : Y.obj.V}, v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      c (w ⊗ₜ[k] v) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • T (v ⊗ₜ[k] w) := fun hv hw =>
    (hc _ _ _ _ hv hw).trans (congrArg _ (finsum_flipAction_apply X Y hΘ _).symm)
  have hK : ∀ (Z : LusztigRep G k q) (μ : Λ →+ ℤ) (s : ℕ) (z : Λ) (u : Z.V), u ∈ Z.weight z →
      Z.ρ (RestrictedUq.K G.latticeDatum k q μ ^ s) u = (((q ^ μ z) ^ s : kˣ) : k) • u := by
    intro Z μ s z u hu
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ', map_mul, Module.End.mul_apply, ih, map_smul, Z.K_apply μ z u hu, smul_smul,
        ← Units.val_mul, pow_succ]
  have hmem : ∀ (a : Λ), ∀ t ∈ (LusztigRep.tensorObj Y.obj X.obj).weight a,
      c t ∈ (LusztigRep.tensorObj X.obj Y.obj).weight a := fun a t ht => by
    refine Submodule.tensorGrading_induction (p := fun t => c t ∈
      (LusztigRep.tensorObj X.obj Y.obj).weight a) ?_ (fun y x hyx w hw v hv => ?_)
      (fun s t hs ht => ?_) (fun r t ht => ?_) ht
    · rw [map_zero]
      exact zero_mem _
    · rw [hc1 hv hw]
      refine Submodule.smul_mem _ _ ?_
      rw [← hyx, add_comm y x]
      exact finsum_flipAction_apply_mem X Y hΘ hv hw
    · rw [map_add]
      exact add_mem hs ht
    · rw [map_smul]
      exact Submodule.smul_mem _ _ ht
  have hE : ∀ i n, c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ
      (RestrictedUq.E G.latticeDatum k q i n) =
      RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
        (RestrictedUq.E G.latticeDatum k q i n) ∘ₗ c := by
    intro i n
    refine TensorProduct.ext (Y.obj.linearMap_ext fun y w hw => X.obj.linearMap_ext
      fun x v hv => ?_)
    have hrel := LinearMap.congr_fun (finsum_flipAction_mul_dividedE X Y hΘ i n) (v ⊗ₜ[k] w)
    change c (_ : Y.obj.V ⊗[k] X.obj.V) = RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
      (RestrictedUq.E G.latticeDatum k q i n) (c (w ⊗ₜ[k] v))
    have hΔ : RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
        (RestrictedUq.E G.latticeDatum k q i n) =
        ∑ s ∈ Finset.range (n + 1), (((q ^ G.cartan.d i : kˣ) : k) ^ (s * (n - s))) •
          TensorProduct.map (X.obj.ρ (RestrictedUq.E G.latticeDatum k q i (n - s)))
            (Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i s *
              RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i) ^ (n - s))) := by
      rw [RestrictedUq.tensorRep_E, ← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hs
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
      simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      rw [← TensorProduct.map_smul_right, ← TensorProduct.map_smul_right]
      refine congrArg _ (Y.obj.linearMap_ext fun z u hu => ?_)
      rw [LinearMap.smul_apply, LinearMap.smul_apply, map_mul, map_mul, Module.End.mul_apply,
        Module.End.mul_apply, hK _ _ _ _ _ (Y.obj.E_mem i s z u hu), hK _ _ _ _ _ hu, map_smul,
        smul_smul, smul_smul]
      simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
      congr 2
      change _ * (q ^ G.rootPairing i (z + s • G.root i)) ^ m =
        _ * (q ^ G.rootPairing i z) ^ m
      simp only [← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add, map_add, map_nsmul,
        G.rootPairing_root, G.cartan.cartan_diag, nsmul_eq_mul]
      congr 1
      push_cast
      ring
    rw [hc1 hv hw, map_smul, hΔ]
    refine Eq.trans ?_ (congrArg _ hrel).symm
    rw [RestrictedUq.tensorRep_E]
    rw [TensorProduct.mk_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      TensorProduct.map_tmul, Module.End.mul_apply, map_sum, map_smul, Finset.smul_sum]
    conv_lhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_sub_cancel, Nat.add_sub_cancel_left]
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have hEv := X.obj.E_mem i s x v hv
    have hEw := Y.obj.E_mem i m y w hw
    rw [hK _ _ _ _ _ hEv, TensorProduct.tmul_smul, map_smul, hc1 hEv hEw]
    rw [hK _ _ _ _ _ hw, map_smul, TensorProduct.tmul_smul, map_smul]
    simp only [smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 2
    change _ * ((q ^ G.rootPairing i (x + s • G.root i)) ^ m * _) =
      _ * (_ * (q ^ (-G.rootPairing i y)) ^ s)
    rw [← natCast_zsmul (G.root i) s, ← natCast_zsmul (G.root i) m,
      D.bicharacter_add_zsmul_root]
    generalize D.bicharacter x y = b
    simp only [mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add,
      mul_left_comm _ b⁻¹, map_add, map_zsmul, G.rootPairing_root,
      G.cartan.cartan_diag, smul_eq_mul]
    congr 2
    push_cast
    ring
  have hF : ∀ i n, c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ
      (RestrictedUq.F G.latticeDatum k q i n) =
      RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
        (RestrictedUq.F G.latticeDatum k q i n) ∘ₗ c := by
    intro i n
    refine TensorProduct.ext (Y.obj.linearMap_ext fun y w hw => X.obj.linearMap_ext
      fun x v hv => ?_)
    have hrel := LinearMap.congr_fun (finsum_flipAction_mul_dividedF X Y hΘ i n) (v ⊗ₜ[k] w)
    change c (_ : Y.obj.V ⊗[k] X.obj.V) = RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
      (RestrictedUq.F G.latticeDatum k q i n) (c (w ⊗ₜ[k] v))
    rw [hc1 hv hw, map_smul, RestrictedUq.tensorRep_F G.isFiniteType X.obj.ρ Y.obj.ρ i n]
    refine Eq.trans ?_ (congrArg _ hrel).symm
    rw [RestrictedUq.tensorRep_F, TensorProduct.mk_apply]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.map_tmul,
      Module.End.mul_apply, map_sum, map_smul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.mem_range, Nat.lt_succ_iff] at hs
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_sub_cancel_left]
    rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    have hFv := X.obj.F_mem i m x v hv
    have hFw := Y.obj.F_mem i s y w hw
    rw [hK _ _ _ _ _ hw, hK _ _ _ _ _ hv, map_smul, map_smul, ← TensorProduct.smul_tmul',
      ← TensorProduct.smul_tmul', map_smul, map_smul, hc1 hFv hFw]
    simp only [smul_smul, ← Units.val_pow_eq_pow_val, ← Units.val_mul]
    congr 2
    change _ * ((q ^ (-G.rootPairing i y)) ^ m * _) =
      _ * (_ * (q ^ G.rootPairing i x) ^ s)
    rw [sub_eq_add_neg x, sub_eq_add_neg y, ← natCast_zsmul (G.root i) s,
      ← natCast_zsmul (G.root i) m, ← neg_smul, ← neg_smul, D.bicharacter_add_zsmul_root]
    generalize D.bicharacter x y = b
    simp only [mul_inv, ← zpow_natCast, ← zpow_mul, ← zpow_neg, ← zpow_add,
      mul_left_comm _ b⁻¹, G.rootPairing_root, G.cartan.cartan_diag]
    congr 2
    push_cast
    ring
  have hall : ∀ a, c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ a =
      RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ a ∘ₗ c := by
    refine fun a => Hopf.isRepHom_of_adjoin_eq_top
      (RestrictedUq.adjoin_generators G.latticeDatum k q) ?_ a
    rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
    · exact hE i n
    · exact hF i n
    · refine (LusztigRep.tensorObj Y.obj X.obj).linearMap_ext fun a t ht => ?_
      exact (congrArg c ((LusztigRep.tensorObj Y.obj X.obj).K_apply μ a t ht)).trans
        ((map_smul c _ t).trans
          ((LusztigRep.tensorObj X.obj Y.obj).K_apply μ a (c t) (hmem a t ht)).symm)
  exact ⟨ObjectProperty.homMk ⟨c, hall, hmem⟩, rfl⟩

end FreeLusztigRep

end QuantumGroup
