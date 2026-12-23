/-
The multipliers of the twists of dimension 0|1 under composition, disjoint union and addition.
-/
import Canon.Lemmas.Supergeometry.OddFrames
import Canon.Lemmas.Supergeometry.TwistedProduct

/-!
# The laws of the multipliers

The multipliers of the twist `T^n` of dimension `0|1` satisfy the cocycle condition, are
multiplicative for disjoint unions, and take sums of degrees to products.

## Main results

* `Supermanifold.OddFamily.multiplier_comp`: the multiplier of a composite.
* `Supermanifold.OddFamily.multiplier_append`: the multiplier of a disjoint union.
* `Supermanifold.OddFamily.multiplier_add`: the multiplier in degree `m + n`.
-/

open SuperCommAlgebra (OddIsometry)

noncomputable section

universe u

namespace Supermanifold.OddFamily

variable {R T T' : Supermanifold.{u}} {k l : ℕ} (n : ℤ) {f : Hom T' T} {f' : Hom R T'}

namespace Isometry

variable (e : Isometry f (line T') (line T))

theorem sign_mul_sign : e.sign * e.sign = 1 := by
  obtain ⟨g, rfl⟩ := exists_eq_lineIsometry e
  rw [sign_lineIsometry, g.sign_mul_sign]

theorem sign_comp (e' : Isometry f' (line R) (line T')) :
    (e.comp e').sign = e'.sign * f'.onGlobal e.sign := by
  obtain ⟨g, rfl⟩ := exists_eq_lineIsometry e
  obtain ⟨g', rfl⟩ := exists_eq_lineIsometry e'
  rw [lineIsometry_comp, sign_lineIsometry, sign_lineIsometry, sign_lineIsometry]
  exact (R.functions ⊤).even_comm _ _ (g.map f'.onGlobal).parity_sign

end Isometry

theorem commute_prod_sign (e : Fin k → Isometry f (line T') (line T)) (a : T'.functions ⊤) :
    Commute (List.ofFn fun i => (e i).sign).prod a :=
  Commute.list_prod_left _ _ fun b hb => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact (e i).commute_sign a

/-- **The cocycle condition**: the multiplier of a composite. -/
theorem multiplier_comp (σ σ' : Equiv.Perm (Fin k)) (e : Fin k → Isometry f (line T') (line T))
    (e' : Fin k → Isometry f' (line R) (line T')) :
    multiplier n (σ * σ') (fun i => (e (σ' i)).comp (e' i)) =
      multiplier n σ' e' * f'.onGlobal (multiplier n σ e) := by
  have hp : (List.ofFn fun i => f'.onGlobal (e (σ' i)).sign).prod =
      f'.onGlobal (List.ofFn fun i => (e i).sign).prod := by
    refine Eq.trans ?_ (map_list_prod f'.onGlobal.toAlgHom _).symm
    rw [List.map_ofFn]
    refine (Equiv.Perm.ofFn_comp_perm σ' fun i => f'.onGlobal (e i).sign).prod_eq'
      (List.pairwise_of_forall_mem_list fun b hb c _ => ?_)
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hb
    exact (R.functions ⊤).even_comm _ c ((f'.onGlobal.map_parity _).symm.trans
      (congrArg f'.onGlobal.toAlgHom (e (σ' i)).parity_sign))
  refine Eq.trans ?_ (congrArg (_ * ·) (map_pow f'.onGlobal.toAlgHom _ _).symm)
  refine Eq.trans (congrArg (· ^ n.natAbs) ?_)
    (((Int.cast_commute _ _).mul_left (commute_prod_sign e' _)).mul_pow _)
  simp only [Isometry.sign_comp]
  rw [SuperCommAlgebra.prod_ofFn_mul_of_commute _ _ fun i => (e' i).commute_sign, hp, map_mul,
    map_mul f'.onGlobal.toAlgHom, map_intCast, mul_comm (Equiv.Perm.sign σ), Units.val_mul,
    Int.cast_mul]
  exact (Int.cast_commute _ _).mul_mul_mul_comm _ _

/-- The multiplier of a disjoint union. -/
theorem multiplier_append (σ : Equiv.Perm (Fin k)) (τ : Equiv.Perm (Fin l))
    (e : Fin k → Isometry f (line T') (line T)) (e' : Fin l → Isometry f (line T') (line T)) :
    multiplier n (finSumFinEquiv.permCongr (σ.sumCongr τ)) (Fin.append e e') =
      multiplier n σ e * multiplier n τ e' := by
  have h : (fun i => (Fin.append e e' i).sign) = Fin.append (fun i => (e i).sign)
      fun i => (e' i).sign := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp
  rw [multiplier, h, List.ofFn_fin_append, List.prod_append, Equiv.Perm.sign_permCongr,
    Equiv.Perm.sign_sumCongr, Units.val_mul, Int.cast_mul]
  refine Eq.trans (congrArg (· ^ n.natAbs) ?_)
    (((Int.cast_commute _ _).mul_left (commute_prod_sign e _)).mul_pow _)
  exact (Int.cast_commute _ _).mul_mul_mul_comm _ _

/-- The multiplier in degree `m + n`. -/
theorem multiplier_add (m : ℤ) (σ : Equiv.Perm (Fin k))
    (e : Fin k → Isometry f (line T') (line T)) :
    multiplier (m + n) σ e = multiplier m σ e * multiplier n σ e := by
  have h : (((Equiv.Perm.sign σ : ℤ) : T'.functions ⊤) *
      (List.ofFn fun i => (e i).sign).prod) ^ 2 = 1 := by
    rw [pow_two, (commute_prod_sign e _).mul_mul_mul_comm, ← Int.cast_mul, Int.units_coe_mul_self,
      Int.cast_one, one_mul,
      ← SuperCommAlgebra.prod_ofFn_mul_of_commute _ _ fun i => (e i).commute_sign]
    simp only [Isometry.sign_mul_sign, List.ofFn_const, List.prod_replicate, one_pow]
  rw [multiplier, multiplier, multiplier, ← pow_add, pow_eq_pow_mod _ h,
    pow_eq_pow_mod (m.natAbs + n.natAbs) h]
  congr 1
  omega

end Supermanifold.OddFamily
