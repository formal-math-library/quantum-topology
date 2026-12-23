/-
The vector module of type C as a tilting module, and its braiding.
-/
import Canon.Lemmas.QuantumGroup.RestrictedBraidingField
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.Tilting.LowRank.Rank
import Canon.Lemmas.Tilting.LowRank.Twist
import Canon.Lemmas.Tilting.TypeC.VectorRepresentation

/-!
# The vector module of `𝔰𝔭_(2n)` as a tilting module

* `QuantumGroup.TypeCVector.exists_raise_eq`: the lowering operators connect consecutive basis
  vectors.
* `Tilting.exists_vectorModule_typeC`: the vector module is the indecomposable tilting module of
  its highest weight, when this weight lies in the alcove.
-/

open CategoryTheory TensorProduct

namespace QuantumGroup.TypeCVector

open ClassicalSeries Matrix

variable {n : ℕ}

/-- Some `F i` takes each basis vector but the first to the one before it, up to sign. -/
theorem exists_raise_eq {b c : Fin (C.dim n)} (h : (c : ℕ) = b + 1) :
    ∃ (i : Fin (C.rank n)) (ε : ℤˣ), ∀ a, raise i c a = if a = b then (ε : ℤ) else 0 := by
  have hb : (c : ℕ) < 2 * n := c.isLt
  rcases lt_or_ge (b : ℕ) n with hlt | hge
  · refine ⟨⟨b, hlt⟩, 1, fun a => ?_⟩
    simp only [raise, Matrix.of_apply, Fin.ext_iff, h, Units.val_one, true_and]
    split_ifs <;> omega
  · refine ⟨⟨2 * n - 2 - b, show _ < n by omega⟩, -1, fun a => ?_⟩
    simp only [raise, Matrix.of_apply, Fin.ext_iff, h, Units.val_neg, Units.val_one]
    split_ifs <;> omega

/-- Every `E i` kills the last basis vector. -/
theorem raise_last {c : Fin (C.dim n)} (h : (c : ℕ) + 1 = C.dim n) (i : Fin (C.rank n))
    (a : Fin (C.dim n)) : raise i a c = 0 := by
  have hi : (i : ℕ) < n := i.isLt
  have hc : (c : ℕ) + 1 = 2 * n := h
  simp only [raise, Matrix.of_apply]
  split_ifs <;> omega

end QuantumGroup.TypeCVector

namespace Tilting

open QuantumGroup QuantumGroup.TypeCVector ClassicalSeries FurtherTheory.ClassicalRMatrix

variable {n : ℕ} (s : ℂˣ)

/-- **The vector module.** -/
theorem exists_vectorModule_typeC (hn : 1 ≤ n) (hC : (C.cartanDatum n).IsSimple)
    {top : Fin (C.dim n)} (htop : (top : ℕ) + 1 = C.dim n)
    (hx : coordinate C n top ∈
      (C.cartanDatum n).alcove (orderOf ((s ^ (C.cartanDatum n).index) ^ 2))) :
    ∃ T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice (C.cartanDatum n)) ℂ
        (s ^ (C.cartanDatum n).index)),
      IsIndecomposableTilting (C.cartanDatum n) (s ^ (C.cartanDatum n).index)
          (coordinate C n top) T ∧
        ∃ e : Module.Basis (Fin (C.dim n)) ℂ T.V,
          (∀ i b, T.ρ (RestrictedUq.E (RootDatum.rootLattice (C.cartanDatum n)) ℂ
              (s ^ (C.cartanDatum n).index) i 1) (e b) = ∑ a, (raise i a b : ℂ) • e a) ∧
          (∀ i b, T.ρ (RestrictedUq.F (RootDatum.rootLattice (C.cartanDatum n)) ℂ
              (s ^ (C.cartanDatum n).index) i 1) (e b) = ∑ a, (raise i b a : ℂ) • e a) ∧
          ∀ a, e a ∈ RestrictedUq.weightSpace T.ρ (coordinate C n a) := by
  set D := C.cartanDatum n with hDdef
  obtain ⟨ρ₀, hE₀, hF₀, hK₀, hB₀⟩ := exists_restrictedRep hn ℂ (s ^ D.index)
  let ρ : RestrictedUq (RootDatum.rootLattice D) ℂ (s ^ D.index) →ₐ[ℂ]
      Module.End ℂ (Fin (C.dim n) → ℂ) :=
    (Matrix.toLinAlgEquiv' : Matrix (Fin (C.dim n)) (Fin (C.dim n)) ℂ ≃ₐ[ℂ]
      Module.End ℂ (Fin (C.dim n) → ℂ)).toAlgHom.comp ρ₀
  have hρ : ∀ u a b, ρ u (Pi.single b 1) a = ρ₀ u a b := fun u a b => by
    change Matrix.toLinAlgEquiv' (ρ₀ u) (Pi.single b 1) a = _
    rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec_single_one, Matrix.col_apply]
  have hwt₀ : ∀ a, Pi.single a 1 ∈ RestrictedUq.weightSpace ρ (coordinate C n a) := by
    intro a i
    refine ⟨funext fun b => ?_, fun t => funext fun b => ?_⟩
    · rw [hρ, hK₀]
      have hsum : ∑ j, ((RootDatum.rootLattice D).root i) j * C.rootWeightPairing n j a =
          D.d i * coordinate C n a i := by
        rw [hDdef, d_mul_coordinate hn,
          show (RootDatum.rootLattice (C.cartanDatum n)).root i = Finsupp.single i 1 from rfl]
        simp [Finsupp.single_apply, ite_mul]
      rcases eq_or_ne b a with rfl | hb
      · rw [Matrix.diagonal_apply_eq, hsum, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one,
          zpow_mul, zpow_natCast]
      · rw [Matrix.diagonal_apply_ne _ hb, Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero]
    · rw [hρ, hB₀]
      rcases eq_or_ne b a with rfl | hb
      · rw [Matrix.diagonal_apply_eq, add_zero, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
          mul_one]
      · rw [Matrix.diagonal_apply_ne _ hb, Pi.smul_apply, Pi.single_eq_of_ne hb, smul_zero]
  have hd : D.IsDominant (coordinate C n top) := D.isDominant_of_mem_alcove hx
  have hsimple := eq_bot_or_eq_top_of_mem_alcove D s hC hx
  have hT := isIndecomposableTilting_weylObj D s hC.1 hd hsimple
  have hv0 : (Pi.single top 1 : Fin (C.dim n) → ℂ) ≠ 0 := fun h => by
    simpa using congrFun h top
  obtain ⟨-, f, hf, hfv⟩ := isDominant_and_exists_isRepHom_weylModule D (s ^ D.index) hC.1
    (ρ := ρ) (hwt₀ top) hv0 (fun i r hr => by
      funext a
      rw [hρ, hE₀]
      rcases r with _ | _ | r
      · exact absurd rfl hr
      · change ((raise i a top : ℤ) : ℂ) = 0
        rw [raise_last htop, Int.cast_zero]
      · rfl)
  have hFs : ∀ i b a, ρ (RestrictedUq.F (RootDatum.rootLattice D) ℂ (s ^ D.index) i 1)
      (Pi.single b 1) a = (raise i b a : ℂ) := fun i b a => by
    rw [hρ, hF₀]
    rfl
  have hEs : ∀ i b a, ρ (RestrictedUq.E (RootDatum.rootLattice D) ℂ (s ^ D.index) i 1)
      (Pi.single b 1) a = (raise i a b : ℂ) := fun i b a => by
    rw [hρ, hE₀]
    rfl
  have hmem : ∀ (m : ℕ) (a : Fin (C.dim n)), (a : ℕ) + m + 1 = C.dim n →
      (Pi.single a 1 : Fin (C.dim n) → ℂ) ∈ LinearMap.range f := by
    intro m
    induction m with
    | zero =>
      intro a ha
      obtain rfl : a = top := Fin.ext (by omega)
      exact ⟨_, hfv⟩
    | succ m ih =>
      intro a ha
      obtain ⟨v, hv⟩ := ih ⟨a + 1, by omega⟩ (by simp only; omega)
      obtain ⟨i, ε, h⟩ := exists_raise_eq (b := a) (c := ⟨a + 1, by omega⟩) rfl
      refine ⟨((ε : ℤ) : ℂ) • WeylModule.action D ℂ (s ^ D.index) (coordinate C n top)
        (RestrictedUq.F (RootDatum.rootLattice D) ℂ (s ^ D.index) i 1) v, ?_⟩
      rw [map_smul, hf.apply, hv]
      funext b
      rw [Pi.smul_apply, hFs, h, Pi.single_apply, smul_eq_mul]
      split_ifs
      · rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
        simp
      · simp
  have hsurj : Function.Surjective f := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℂ (Fin (C.dim n))).span_eq]
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a, rfl⟩
    rw [Pi.basisFun_apply]
    exact hmem (C.dim n - 1 - a) a (by omega)
  have hinj : Function.Injective f := by
    let N : Submodule (RestrictedUq (RootDatum.rootLattice D) ℂ (s ^ D.index))
        (WeylModule D ℂ (s ^ D.index) (coordinate C n top)) :=
      { carrier := {w | f w = 0}
        add_mem' := fun {a b} ha hb => by
          change f (a + b) = 0
          rw [map_add, ha, hb, add_zero]
        zero_mem' := map_zero f
        smul_mem' := fun a w hw => by
          change f (WeylModule.action D ℂ (s ^ D.index) (coordinate C n top) a w) = 0
          rw [hf.apply, hw, map_zero] }
    rcases hsimple N with hN | hN
    · exact (injective_iff_map_eq_zero f).2 fun w hw =>
        (Submodule.mem_bot _).1 (hN ▸ (show w ∈ N from hw))
    · have h : WeylModule.highestWeightVector D ℂ (s ^ D.index) (coordinate C n top) ∈ N :=
        hN ▸ Submodule.mem_top
      exact absurd (hfv ▸ h) hv0
  set T := weylObj D s hC.1 hd with hTdef
  set g : (Fin (C.dim n) → ℂ) ≃ₗ[ℂ] T.V :=
    (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm.trans (weylObjEquiv D s hC.1 hd) with hgdef
  have hg : Hopf.IsRepHom ρ T.ρ g.toLinearMap := by
    intro a
    refine LinearMap.ext fun v => ?_
    obtain ⟨w, rfl⟩ := hsurj v
    have h1 : ∀ w, g (f w) = weylObjEquiv D s hC.1 hd w := fun w => by
      rw [hgdef, LinearEquiv.trans_apply]
      congr 1
      exact (LinearEquiv.ofBijective f ⟨hinj, hsurj⟩).symm_apply_apply w
    change g (ρ a (f w)) = T.ρ a (g (f w))
    rw [← hf.apply, h1, h1]
    exact (isRepHom_weylObjEquiv D s hC.1 hd).apply a w
  have hsum : ∀ v : Fin (C.dim n) → ℂ, g v = ∑ a, v a • g (Pi.single a 1) := fun v => by
    conv_lhs => rw [← (Pi.basisFun ℂ (Fin (C.dim n))).sum_repr v]
    simp [map_sum]
  refine ⟨T, hT, (Pi.basisFun ℂ (Fin (C.dim n))).map g, fun i b => ?_, fun i b => ?_, fun a => ?_⟩
  · simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    rw [← LinearEquiv.coe_coe, ← hg.apply, LinearEquiv.coe_coe, hsum]
    simp only [hEs]
  · simp only [Module.Basis.map_apply, Pi.basisFun_apply]
    rw [← LinearEquiv.coe_coe, ← hg.apply, LinearEquiv.coe_coe, hsum]
    simp only [hFs]
  · rw [Module.Basis.map_apply, Pi.basisFun_apply]
    exact RestrictedUq.map_weightSpace_le hg _ ⟨_, hwt₀ a, rfl⟩

end Tilting
