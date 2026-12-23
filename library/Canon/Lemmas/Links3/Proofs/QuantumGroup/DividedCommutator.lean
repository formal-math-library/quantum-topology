import Canon.Lemmas.QuantumGroup.DCK.Bracket

/-!
# Divided commutators

The proofs about the coadjoint action divide the commutator of two elements `x`, `y` of the
De Concini–Kac form by `v - ζ`. The class of the quotient is a value of the official bracket of the
classes of `x` and `y` whenever these commute, and it is the only value when they are central.

## Main results

* `Published3.Links.DividedCommutator.isBracket_dckPoisson_iff`: commuting classes.
* `Published3.Links.DividedCommutator.isBracket_iff`: central classes.
-/

namespace Published3.Links.DividedCommutator

open QuantumGroup QuantumGroup.Uq QuantumGroup.Uq.deConciniKacSpecialization

variable {I : Type*} {k : Type*} [Field k] {C : CartanDatum I} {ζ : kˣ}

/-- The commutator of two elements up to multiples of `t ^ 2`. -/
private theorem commutator_add_smul {K A : Type*} [CommRing K] [Ring A] [Algebra K A] (t : K)
    (a b u w : A) :
    (a + t • t • w) * (b + t • t • u) - (b + t • t • u) * (a + t • t • w) =
      a * b - b * a + t • t • (a * u - u * a + (w * b - b * w) + t • t • (w * u - u * w)) := by
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, smul_add, smul_sub]
  abel

/-- The element `v - ζ` of the form. -/
private theorem coe_param_mul (a : deConciniKacFormBase k (RootDatum.rootLattice C)) :
    (((deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) * a :
      deConciniKacFormBase k (RootDatum.rootLattice C)) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) = paramSub ζ • a := by
  have h : ((deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k) :
      deConciniKacFormBase k (RootDatum.rootLattice C)) :
        Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      algebraMap (RatFunc k) _ (paramSub ζ) := by
    rw [map_sub, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rfl
  rw [MulMemClass.coe_mul, h, Algebra.smul_def]

/-- An element of the local form is one of the form up to a multiple of `v - ζ`. -/
private theorem exists_lift (x : dckLocalForm k C ζ) :
    ∃ (a : deConciniKacFormBase k (RootDatum.rootLattice C)) (w : dckLocalForm k C ζ),
      mk k C ζ a = dckLocalMk k C ζ x ∧
        (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
          a + paramSub ζ • (w : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
  obtain ⟨a, ha⟩ := RingQuot.mkAlgHom_surjective k
    (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) (dckLocalMk k C ζ x)
  obtain ⟨w, hw, h⟩ := exists_eq_smul_of_dckLocalMk_eq_zero
    (x := x - Subalgebra.inclusion formBase_le_dckLocalForm a) (by
      rw [map_sub, dckLocalMk_inclusion, sub_eq_zero]
      exact ha.symm)
  exact ⟨a, ⟨w, hw⟩, ha, by
    rw [← sub_eq_iff_eq_add', ← h, AddSubgroupClass.coe_sub, Subalgebra.coe_inclusion]⟩

/-- An element of the local form is one of the form up to a multiple of `(v - ζ) ^ 2`. -/
private theorem exists_lift_sq (x : dckLocalForm k C ζ) :
    ∃ (a : deConciniKacFormBase k (RootDatum.rootLattice C)) (w : dckLocalForm k C ζ),
      mk k C ζ a = dckLocalMk k C ζ x ∧
        (x : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
          a + paramSub ζ • paramSub ζ •
            (w : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) := by
  obtain ⟨a, w, ha, hx⟩ := exists_lift x
  obtain ⟨b, u, -, hw⟩ := exists_lift w
  refine ⟨a + (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) * b, u,
    ((mk_eq_mk_iff k C ζ _ _).2 ⟨b, add_sub_cancel_left _ _⟩).trans ha, ?_⟩
  rw [hx, hw, AddMemClass.coe_add, coe_param_mul, smul_add, add_assoc]

/-- **Commuting classes.** The divided commutator is a value of the official bracket exactly when
the classes commute. -/
theorem isBracket_dckPoisson_iff (x y : dckLocalForm k C ζ) :
    IsBracket k (RootDatum.rootLattice C) ζ (dckLocalMk k C ζ x) (dckLocalMk k C ζ y)
        (dckPoisson x y) ↔
      Commute (dckLocalMk k C ζ x) (dckLocalMk k C ζ y) := by
  constructor
  · rintro ⟨a, b, c, ha, hb, -, h⟩
    change mk k C ζ a = _ at ha
    change mk k C ζ b = _ at hb
    have hab := (mk_eq_mk_iff k C ζ (a * b) (b * a)).2 ⟨c, h⟩
    rw [map_mul, map_mul] at hab
    rw [← ha, ← hb]
    exact hab
  · intro h
    obtain ⟨a, w, ha, hx⟩ := exists_lift_sq x
    obtain ⟨b, u, hb, hy⟩ := exists_lift_sq y
    obtain ⟨e, he⟩ := (mk_eq_mk_iff k C ζ (a * b) (b * a)).1 (by
      rw [map_mul, map_mul, ha, hb]
      exact h)
    obtain ⟨z, hz, ez⟩ := exists_dckPoisson h
    refine ⟨a, b, e, ha, hb, ?_, he⟩
    rw [ez]
    change mk k C ζ e = _
    rw [← dckLocalMk_inclusion e, eq_comm, ← sub_eq_zero, ← map_sub]
    have ht {p : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)}
        (hp : p ∈ dckLocalForm k C ζ) : paramSub ζ • p ∈ dckLocalForm k C ζ :=
      (localSMul ⟨_, paramSub_mem_regularAt⟩ ⟨p, hp⟩).2
    have hr := add_mem (add_mem (sub_mem (mul_mem (formBase_le_dckLocalForm a.2) u.2)
      (mul_mem u.2 (formBase_le_dckLocalForm a.2))) (sub_mem (mul_mem w.2
        (formBase_le_dckLocalForm b.2)) (mul_mem (formBase_le_dckLocalForm b.2) w.2)))
      (ht (ht (sub_mem (mul_mem w.2 u.2) (mul_mem u.2 w.2))))
    refine dckLocalMk_eq_zero_of_eq_smul (z := ⟨_, hr⟩)
      (smul_right_injective _ paramSub_ne_zero (?_ : paramSub ζ • _ = paramSub ζ • _))
    have he' := congrArg Subtype.val he
    rw [coe_param_mul, AddSubgroupClass.coe_sub, MulMemClass.coe_mul, MulMemClass.coe_mul] at he'
    rw [AddSubgroupClass.coe_sub, Subalgebra.coe_inclusion, smul_sub, ← hz, ← he', hx, hy,
      commutator_add_smul, add_sub_cancel_left]

/-- **Central classes.** For central classes the divided commutator is the only value of the
official bracket. -/
theorem isBracket_iff {x y : dckLocalForm k C ζ}
    (hx : dckLocalMk k C ζ x ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (hy : dckLocalMk k C ζ y ∈ Subalgebra.center k (deConciniKacSpecialization k C ζ))
    (c : deConciniKacSpecialization k C ζ) :
    IsBracket k (RootDatum.rootLattice C) ζ (dckLocalMk k C ζ x) (dckLocalMk k C ζ y) c ↔
      c = dckPoisson x y :=
  (isBracket_iff_dckPoisson hy hx).trans eq_comm

end Published3.Links.DividedCommutator
