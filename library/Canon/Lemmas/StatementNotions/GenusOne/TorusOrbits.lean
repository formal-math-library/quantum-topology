/-
The orbits of a finite group of automorphisms on the points of a torus.
-/
import Canon.Lemmas.StatementNotions.GenusOne.NeighbourhoodTensor
import Canon.Lemmas.StatementNotions.GenusOne.ReflectionInvariants
import Canon.Lemmas.StatementNotions.GenusOne.TorusPoints
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Orbits on the points of a torus

A finite group `W` of automorphisms of the characters `Λ` acts on the points and on the functions of
a torus.  The germs at the unit that the stabiliser of a point `s` fixes
(`StatementNotions.GenusOne.stableGerms`) are the expansions at `s` of `W`-invariant functions, up to
powers of the maximal ideal (`StatementNotions.GenusOne.exists_sub_expandInvariants_mem`).  The prime
ideals over the orbit of `s` for the `l`-th power are the points whose `l`-th power lies in this
orbit (`StatementNotions.GenusOne.exists_ker_torusValue_eq`).
-/

noncomputable section

open AddMonoidAlgebra Multiplicative IsLocalRing

namespace StatementNotions.GenusOne

/-- The invariants of a finite group in a noetherian ring are noetherian if the order of the group
is a unit. -/
theorem isNoetherianRing_of_isUnit_card {A K W : Type*} [CommRing A] [CommRing K] [Algebra A K]
    [Group W] [Finite W] [MulSemiringAction W K] [IsGaloisGroup W A K] [FaithfulSMul A K]
    [IsNoetherianRing K] (hn : IsUnit (Nat.card W : A)) : IsNoetherianRing A := by
  have h1 : StrictMono (Ideal.map (algebraMap A K)) :=
    Monotone.strictMono_of_injective (fun _ _ => Ideal.map_mono) fun I J h => le_antisymm
      (fun a ha => mem_of_algebraMap_mem_map (W := W) hn (h ▸ Ideal.mem_map_of_mem _ ha))
      (fun a ha => mem_of_algebraMap_mem_map (W := W) hn (h ▸ Ideal.mem_map_of_mem _ ha))
  exact isNoetherian_iff'.2 h1.wellFoundedGT

variable {k Λ : Type*} [Field k] [AddCommGroup Λ] (W : Subgroup (Λ ≃ₗ[ℤ] Λ))

/-- The power map on the invariants. -/
def powerInvariants (l : ℕ) : torusInvariants k W →ₐ[k] torusInvariants k W :=
  ((torusPower k Λ l).comp (torusInvariants k W).val).codRestrict _ fun f w hw => by
    change AddMonoidAlgebra.domCongr k k _ (torusPower k Λ l f) = torusPower k Λ l f
    rw [domCongr_torusPower, f.2 w hw]

/-- The germs at the unit that the stabiliser of a point fixes. -/
abbrev stableGerms (s : Multiplicative Λ →* kˣ) : Subalgebra k (torusGerm k Λ) :=
  FixedPoints.subalgebra k (torusGerm k Λ) (pointStabiliser W s)

/-- The expansions of the invariants at a point are invariant under its stabiliser. -/
def expandInvariants (s : Multiplicative Λ →* kˣ) (m : ℕ) :
    torusInvariants k W →ₐ[k] stableGerms W s :=
  ((torusGerm.expand s m).comp (torusInvariants k W).val).codRestrict _ fun f w => by
    change w.1 • torusGerm.expand s m f = torusGerm.expand s m f
    rw [torusGerm.smul_expand, w.2.2, f.2 _ w.2.1]

variable [Finite W]

instance (s : Multiplicative Λ →* kˣ) : Finite (pointStabiliser W s) :=
  Finite.of_injective (fun w => (⟨w, w.2.1⟩ : W)) fun _ _ h =>
    Subtype.ext (congrArg (Subtype.val : W → _) h)

/-- The average over a finite group of automorphisms of the characters. -/
def torusAverage : AddMonoidAlgebra k Λ →ₗ[k] AddMonoidAlgebra k Λ :=
  letI := Fintype.ofFinite W
  (Nat.card W : k)⁻¹ • ∑ w : W, (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv).toLinearMap

theorem domCongr_mul (w v : Λ ≃ₗ[ℤ] Λ) (f : AddMonoidAlgebra k Λ) :
    AddMonoidAlgebra.domCongr k k (w * v).toAddEquiv f =
      AddMonoidAlgebra.domCongr k k w.toAddEquiv
        (AddMonoidAlgebra.domCongr k k v.toAddEquiv f) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a => simp

theorem torusAverage_mem (f : AddMonoidAlgebra k Λ) : torusAverage W f ∈ torusInvariants k W := by
  intro w hw
  let := Fintype.ofFinite W
  rw [torusAverage, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum]
  congr 1
  refine Fintype.sum_equiv (Equiv.mulLeft ⟨w, hw⟩) _ _ fun v => ?_
  exact (domCongr_mul w v f).symm

variable [CharZero k]

theorem torusAverage_of_mem {f : AddMonoidAlgebra k Λ} (hf : f ∈ torusInvariants k W) :
    torusAverage W f = f := by
  let := Fintype.ofFinite W
  rw [torusAverage, LinearMap.smul_apply, LinearMap.sum_apply,
    Finset.sum_congr rfl fun (w : W) _ =>
      show (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv).toLinearMap f = f from hf w w.2,
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
    ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀]
  exact Nat.cast_ne_zero.2 Nat.card_pos.ne'

omit [CharZero k] in
theorem torusAverage_mul {f : AddMonoidAlgebra k Λ} (hf : f ∈ torusInvariants k W)
    (g : AddMonoidAlgebra k Λ) : torusAverage W (f * g) = f * torusAverage W g := by
  let := Fintype.ofFinite W
  rw [torusAverage, LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sum_apply, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  exact (map_mul (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv) f g).trans
    (congrArg (· * _) (hf w w.2))

namespace torusGerm

theorem isUnit_card : IsUnit (Nat.card W : FixedPoints.subalgebra k (torusGerm k Λ) W) := by
  have h : IsUnit (Nat.card W : k) :=
    isUnit_iff_ne_zero.2 (Nat.cast_ne_zero.2 (Nat.card_pos (α := W)).ne')
  rw [← map_natCast (algebraMap k (FixedPoints.subalgebra k (torusGerm k Λ) W))]
  exact h.map _

instance [Module.Free ℤ Λ] [Module.Finite ℤ Λ] :
    IsNoetherianRing (FixedPoints.subalgebra k (torusGerm k Λ) W) :=
  isNoetherianRing_of_isUnit_card (K := torusGerm k Λ) (W := W) (isUnit_card W)

omit [CharZero k] in
theorem smul_mem_maximalIdeal_pow (w : Λ ≃ₗ[ℤ] Λ) {n : ℕ} {z : torusGerm k Λ}
    (hz : z ∈ maximalIdeal (torusGerm k Λ) ^ n) : w • z ∈ maximalIdeal (torusGerm k Λ) ^ n := by
  have h1 : maximalIdeal (torusGerm k Λ) ≤
      (maximalIdeal (torusGerm k Λ)).comap (MulSemiringAction.toRingHom _ (torusGerm k Λ) w) := by
    intro y hy h
    refine hy ?_
    have := h.map (MulSemiringAction.toRingHom _ (torusGerm k Λ) w⁻¹)
    rwa [MulSemiringAction.toRingHom_apply, MulSemiringAction.toRingHom_apply,
      inv_smul_smul] at this
  exact Ideal.le_comap_pow _ n (Ideal.pow_right_mono h1 n hz)

theorem exists_sub_expand_mem_of_smul_eq {s : Multiplicative Λ →* kˣ} {m : ℕ} (hm : m ≠ 0) (n : ℕ)
    {y : torusGerm k Λ} (hy : ∀ w ∈ pointStabiliser W s, w • y = y) :
    ∃ f ∈ torusInvariants k W, y - expand s m f ∈ maximalIdeal (torusGerm k Λ) ^ n := by
  let := Fintype.ofFinite W
  let D := Set.range fun w : W => movePoint w.1 s
  have hD (d : D) : ∃ w : W, movePoint w.1 s = d := d.2
  choose v hv using hD
  obtain ⟨f, hf⟩ := exists_forall_sub_expand_mem hm (c := fun d : D => d) Subtype.val_injective n
    fun d => (v d).1 • y
  refine ⟨_, torusAverage_mem W f, ?_⟩
  have h1 (w : W) : y - expand s m (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv f) ∈
      maximalIdeal (torusGerm k Λ) ^ n := by
    have h2 := smul_mem_maximalIdeal_pow w.1 (hf ⟨movePoint w.1⁻¹ s, w⁻¹, rfl⟩)
    rw [smul_sub, smul_expand, ← movePoint_mul, mul_inv_cancel, movePoint_one, ← mul_smul,
      hy] at h2
    · exact h2
    · refine ⟨W.mul_mem w.2 (v _).2, ?_⟩
      rw [movePoint_mul, hv, ← movePoint_mul, mul_inv_cancel, movePoint_one]
  have h3 : y - expand s m (torusAverage W f) = (Nat.card W : k)⁻¹ •
      ∑ w : W, (y - expand s m (AddMonoidAlgebra.domCongr k k w.1.toAddEquiv f)) := by
    rw [torusAverage, LinearMap.smul_apply, map_smul, LinearMap.sum_apply, map_sum,
      Finset.sum_sub_distrib, smul_sub, Finset.sum_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, ← Nat.cast_smul_eq_nsmul k, inv_smul_smul₀]
    · rfl
    · exact Nat.cast_ne_zero.2 Nat.card_pos.ne'
  rw [h3]
  exact Submodule.smul_of_tower_mem _ _ (sum_mem fun w _ => h1 w)

end torusGerm

/-- The germs that the stabiliser of a point fixes are expansions of invariants up to powers of the
maximal ideal. -/
theorem exists_sub_expandInvariants_mem [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {s : Multiplicative Λ →* kˣ} {m : ℕ} (hm : m ≠ 0) (n : ℕ) (y : stableGerms W s) :
    ∃ f, y - expandInvariants W s m f ∈ maximalIdeal (stableGerms W s) ^ n := by
  obtain ⟨N, hN⟩ := exists_jacobson_pow_le_map (stableGerms W s) (torusGerm k Λ)
  rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hN
  obtain ⟨f, hf, hy⟩ := torusGerm.exists_sub_expand_mem_of_smul_eq W (s := s) hm (N * n) (y := y)
    fun w hw => y.2 ⟨w, hw⟩
  refine ⟨⟨f, hf⟩, mem_of_algebraMap_mem_map (K := torusGerm k Λ) (W := pointStabiliser W s)
    (torusGerm.isUnit_card _) ?_⟩
  rw [Ideal.map_pow]
  refine Ideal.pow_right_mono hN n ?_
  rw [← pow_mul, map_sub]
  exact hy

omit [CharZero k] in
/-- The value of the pullback of a function by a power map. -/
theorem torusValue_torusPower (c : Multiplicative Λ →* kˣ) (l : ℕ) (f : AddMonoidAlgebra k Λ) :
    torusValue c (torusPower k Λ l f) = torusValue (c ^ l) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single x a =>
    rw [torusPower_single, torusValue_single, torusValue_single, ofAdd_nsmul, map_pow]
    rfl

omit [CharZero k] in
variable [Module.Finite ℤ Λ] in
/-- **The points over an orbit** for the power map of a torus. -/
theorem exists_ker_torusValue_eq [IsAlgClosed k] {l : ℕ} (hl : l ≠ 0) {s : Multiplicative Λ →* kˣ}
    (P : Ideal (AddMonoidAlgebra k Λ)) [P.IsPrime]
    (hP : ∀ f ∈ torusInvariants k W, torusValue s f = 0 → torusPower k Λ l f ∈ P) :
    ∃ c : Multiplicative Λ →* kˣ, (∃ w ∈ W, c ^ l = movePoint w s) ∧
      RingHom.ker (torusValue c) = P := by
  have h1 (f) (hf : f ∈ torusInvariants k W) : Ideal.Quotient.mk P (torusPower k Λ l f) =
      algebraMap k _ (torusValue s f) := by
    have h := hP (f - algebraMap k _ (torusValue s f))
      (sub_mem hf (Subalgebra.algebraMap_mem _ _)) (by
        rw [map_sub, AlgHom.commutes]; exact sub_self _)
    rw [map_sub, AlgHom.commutes] at h
    exact Ideal.Quotient.eq.2 h
  have h2 : Algebra.IsIntegral k (AddMonoidAlgebra k Λ ⧸ P) := by
    refine ⟨fun f => ?_⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective f
    have := finite_torusInvariants (k := k) W
    have h3 : ((torusPower k Λ l : AddMonoidAlgebra k Λ →+* AddMonoidAlgebra k Λ).comp
        (algebraMap (torusInvariants k W) (AddMonoidAlgebra k Λ))).Finite :=
      (finite_torusPower hl).comp (RingHom.finite_algebraMap.2 this)
    obtain ⟨p, hp, h4⟩ := h3.to_isIntegral f
    refine ⟨p.map ((torusValue s : AddMonoidAlgebra k Λ →+* k).comp
      (algebraMap (torusInvariants k W) (AddMonoidAlgebra k Λ))), hp.map _, ?_⟩
    have h5 := congrArg (Ideal.Quotient.mk P) h4
    rw [map_zero, Polynomial.hom_eval₂] at h5
    rw [Polynomial.eval₂_map, ← h5]
    congr 1
    exact RingHom.ext fun a => (h1 a a.2).symm
  let e := AlgEquiv.ofBijective (Algebra.ofId k (AddMonoidAlgebra k Λ ⧸ P))
    (IsAlgClosed.algebraMap_bijective_of_isIntegral)
  let χ : AddMonoidAlgebra k Λ →ₐ[k] k := (e.symm : _ →ₐ[k] k).comp (Ideal.Quotient.mkₐ k P)
  let c : Multiplicative Λ →* kˣ := ((χ : AddMonoidAlgebra k Λ →* k).comp
    (AddMonoidAlgebra.of k Λ)).toHomUnits
  have hc : torusValue c = χ := (AddMonoidAlgebra.lift k k Λ).apply_symm_apply χ
  have hker : RingHom.ker (torusValue c) = P := by
    rw [hc]
    ext f
    rw [RingHom.mem_ker, ← Ideal.Quotient.eq_zero_iff_mem]
    exact map_eq_zero_iff e.symm e.symm.injective
  obtain ⟨w, hw, h⟩ := exists_movePoint_eq (W := W) (c := s) (d := c ^ l) fun f hf h => by
    rw [← torusValue_torusPower, ← RingHom.mem_ker, hker]
    exact hP f hf h
  exact ⟨c, ⟨w, hw, h.symm⟩, hker⟩

end StatementNotions.GenusOne
