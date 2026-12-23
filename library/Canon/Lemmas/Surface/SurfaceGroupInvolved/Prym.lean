/-
The action of the automorphisms of a surface group of genus one or two on a lattice of rank two.
-/
import Canon.Lemmas.GroupTheory.InvolvedModularGroup
import Canon.Lemmas.Surface.SurfaceGroupInvolved.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring

/-!
# The lattice of twisted cocycles in genus one and two

For `g = m + 1` with `m ≤ 1` let `ε` be the sign that is `-1` at the first generators of all handles
but the last.  A cocycle twisted by `ε` is determined on the kernel of `ε` by its values at the
two generators of the last handle, so the automorphisms fixing `ε` act by integer matrices of
order two, and those of determinant one map onto `SL(2, ℤ)`.  This is the Prym representation
in genus two and the homology representation in genus one.

## Main result

* `Surface.surfaceGroup.exists_finiteIndex_surjective_of_le_two`
-/

noncomputable section

open Matrix MatrixGroups

namespace Surface.surfaceGroup

variable {m : ℕ}

/-- The sign `-1` at the first generators of all handles but the last. -/
def twistSign : surfaceGroup (m + 1) →* ℤˣ :=
  ofHandles (fun i => if i = Fin.last m then 1 else -1) (fun _ => 1) (by
    refine List.prod_eq_one fun x hx => ?_
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
    split_ifs <;> simp)

/-- A cocycle twisted by the sign. -/
def IsTwistedCocycle (c : surfaceGroup (m + 1) → ℤ) : Prop :=
  ∀ x y, c (x * y) = c x + (twistSign x : ℤ) * c y

namespace IsTwistedCocycle

variable {c : surfaceGroup (m + 1) → ℤ} (hc : IsTwistedCocycle c)

include hc

/-- A cocycle vanishes at `1`. -/
theorem map_one : c 1 = 0 := by
  have h := hc 1 1
  rw [mul_one, MonoidHom.map_one, Units.val_one, one_mul] at h
  omega

/-- The value at an inverse. -/
theorem map_inv (x : surfaceGroup (m + 1)) : c x⁻¹ = -((twistSign x : ℤ) * c x) := by
  have h := hc x⁻¹ x
  rw [inv_mul_cancel, hc.map_one, MonoidHom.map_inv, Int.units_inv_eq_self] at h
  omega

/-- The value at a conjugate of an element of sign one. -/
theorem map_conj (w : surfaceGroup (m + 1)) {x : surfaceGroup (m + 1)} (hx : twistSign x = 1) :
    c (w * x * w⁻¹) = (twistSign w : ℤ) * c x := by
  rw [hc, hc, hc.map_inv, MonoidHom.map_mul, hx, mul_one]
  rcases Int.units_eq_one_or (twistSign w) with h | h <;> rw [h] <;> simp

/-- A cocycle that vanishes at the last handle vanishes on the kernel of the sign. -/
theorem eq_zero (hm : m ≤ 1) (hA : c (genA (Fin.last m)) = 0) (hB : c (genB (Fin.last m)) = 0)
    {x : surfaceGroup (m + 1)} (hx : twistSign x = 1) : c x = 0 := by
  have hB' : ∀ i, c (genB i) = 0 := by
    intro i
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
    · rwa [show i = Fin.last 0 from Fin.ext (by simp)]
    · induction i using Fin.lastCases with
      | last => exact hB
      | cast i =>
        rw [show i = 0 from Fin.ext (by simp), Fin.castSucc_zero]
        have hrel := congrArg c (prod_handles (g := 2))
        have h1 : (1 : Fin 2) = Fin.last 1 := rfl
        simp [List.ofFn_succ, List.ofFn_zero, hc _ _, hc.map_inv, hc.map_one, h1,
          twistSign] at hrel
        omega
  suffices ∀ y, c y = if twistSign y = 1 then 0 else c (genA 0) by rw [this x, if_pos hx]
  intro y
  induction y using induction_on with
  | hA i =>
    by_cases hi : i = Fin.last m
    · subst hi
      simp [twistSign, hA]
    · have : i = 0 := by
        ext
        have := i.isLt
        have := Fin.val_ne_iff.2 hi
        simp only [Fin.val_last] at this
        simp only [Fin.val_zero]
        omega
      subst this
      simp [twistSign, hi]
  | hB i => simp [twistSign, hB']
  | one => simp [hc.map_one]
  | mul x y hx hy =>
    rw [hc, hx, hy, MonoidHom.map_mul]
    rcases Int.units_eq_one_or (twistSign x) with h | h <;>
      rcases Int.units_eq_one_or (twistSign y) with h' | h' <;> simp [h, h']
  | inv x hx =>
    rw [hc.map_inv, hx, MonoidHom.map_inv, Int.units_inv_eq_self]
    rcases Int.units_eq_one_or (twistSign x) with h | h <;> simp [h]

end IsTwistedCocycle

/-- The affine action that gives the cocycle with values `a`, `b` at the last handle. -/
def affineAction (a b : ℤ) : surfaceGroup (m + 1) →* Equiv.Perm ℤ :=
  ofHandles (fun i => if i = Fin.last m then Equiv.addRight a else Equiv.neg ℤ)
    (fun i => if i = Fin.last m then Equiv.addRight b else 1) (by
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      split_ifs
      · refine Equiv.ext fun z => ?_
        simp [Equiv.Perm.inv_def]
      · simp)

/-- The affine action is affine with linear part the sign. -/
theorem affineAction_apply (a b : ℤ) (x : surfaceGroup (m + 1)) (z : ℤ) :
    affineAction a b x z = (twistSign x : ℤ) * z + affineAction a b x 0 := by
  induction x using induction_on generalizing z with
  | hA i => by_cases hi : i = Fin.last m <;> simp [affineAction, twistSign, hi]
  | hB i => by_cases hi : i = Fin.last m <;> simp [affineAction, twistSign, hi]
  | one => simp
  | mul x y hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx, hy,
      hx (affineAction a b y 0), map_mul, Units.val_mul]
    ring
  | inv x hx =>
    rw [map_inv, Equiv.Perm.inv_eq_iff_eq, hx, map_inv, Int.units_inv_eq_self]
    have h0 := hx ((affineAction a b x)⁻¹ 0)
    rw [Equiv.Perm.inv_def, Equiv.apply_symm_apply] at h0
    rcases Int.units_eq_one_or (twistSign x) with h | h <;> simp only [h] at h0 ⊢ <;>
      simp at h0 ⊢ <;> omega

/-- The cocycle with values `a`, `b` at the last handle. -/
def cocycle (a b : ℤ) (x : surfaceGroup (m + 1)) : ℤ :=
  affineAction a b x 0

/-- It is a cocycle. -/
theorem isTwistedCocycle_cocycle (a b : ℤ) : IsTwistedCocycle (cocycle (m := m) a b) := by
  intro x y
  rw [cocycle, map_mul, Equiv.Perm.mul_apply, affineAction_apply, cocycle, cocycle, add_comm]

/-- Its value at the first generator of the last handle. -/
@[simp]
theorem cocycle_genA_last (a b : ℤ) : cocycle (m := m) a b (genA (Fin.last m)) = a := by
  simp [cocycle, affineAction]

/-- Its value at the second generator of the last handle. -/
@[simp]
theorem cocycle_genB_last (a b : ℤ) : cocycle (m := m) a b (genB (Fin.last m)) = b := by
  simp [cocycle, affineAction]

/-- On the kernel of the sign a cocycle is the combination of the two basic ones. -/
theorem IsTwistedCocycle.eq_combination {c : surfaceGroup (m + 1) → ℤ} (hc : IsTwistedCocycle c)
    (hm : m ≤ 1) {x : surfaceGroup (m + 1)} (hx : twistSign x = 1) :
    c x = c (genA (Fin.last m)) * cocycle 1 0 x + c (genB (Fin.last m)) * cocycle 0 1 x := by
  have hd : IsTwistedCocycle fun y =>
      c y - c (genA (Fin.last m)) * cocycle 1 0 y - c (genB (Fin.last m)) * cocycle 0 1 y := by
    intro y z
    simp only []
    rw [hc y z, isTwistedCocycle_cocycle 1 0 y z, isTwistedCocycle_cocycle 0 1 y z]
    ring
  have h := hd.eq_zero hm (by simp) (by simp) hx
  linarith

/-- The automorphisms that fix the sign. -/
def signStabilizer : Subgroup (MulAut (surfaceGroup (m + 1))) where
  carrier := {α | ∀ x, twistSign (α x) = twistSign x}
  one_mem' _ := rfl
  mul_mem' {α β} hα hβ x := (hα (β x)).trans (hβ x)
  inv_mem' {α} hα x := by
    conv_rhs => rw [← MulAut.apply_inv_self _ α x, hα]

/-- The automorphisms fixing the sign have finite index. -/
theorem finiteIndex_signStabilizer : (signStabilizer (m := m)).FiniteIndex := by
  have : Finite (surfaceGroup (m + 1) →* ℤˣ) := finite_monoidHom
  refine Subgroup.finiteIndex_of_le (H := (precompAction (m + 1) ℤˣ).ker) fun α hα x => ?_
  have h := DFunLike.congr_fun (Equiv.ext_iff.1 (MonoidHom.mem_ker.1 hα) twistSign) (α x)
  simp [precompAction] at h
  exact h.symm

/-- The matrix of an automorphism fixing the sign. -/
def prymMatrix (α : MulAut (surfaceGroup (m + 1))) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![cocycle 1 0 (α (genA (Fin.last m))), cocycle 1 0 (α (genB (Fin.last m)));
    cocycle 0 1 (α (genA (Fin.last m))), cocycle 0 1 (α (genB (Fin.last m)))]

/-- The matrix is multiplicative. -/
theorem prymMatrix_mul (hm : m ≤ 1) {α β : MulAut (surfaceGroup (m + 1))}
    (hα : α ∈ signStabilizer) (hβ : β ∈ signStabilizer) :
    prymMatrix (α * β) = prymMatrix α * prymMatrix β := by
  have key : ∀ a b : ℤ, ∀ x, twistSign x = 1 → cocycle a b (α x) =
      cocycle a b (α (genA (Fin.last m))) * cocycle 1 0 x +
        cocycle a b (α (genB (Fin.last m))) * cocycle 0 1 x := fun a b x hx => by
    refine IsTwistedCocycle.eq_combination (c := fun y => cocycle a b (α y)) (fun y z => ?_) hm hx
    simp only []
    rw [map_mul, isTwistedCocycle_cocycle a b, hα]
  have hA : twistSign (β (genA (Fin.last m))) = 1 := by rw [hβ]; simp [twistSign]
  have hB : twistSign (β (genB (Fin.last m))) = 1 := by rw [hβ]; simp [twistSign]
  rw [prymMatrix, prymMatrix, prymMatrix, Matrix.mul_fin_two, MulAut.mul_apply, MulAut.mul_apply,
    key 1 0 _ hA, key 1 0 _ hB, key 0 1 _ hA, key 0 1 _ hB]

/-- The matrix of the identity. -/
theorem prymMatrix_one : prymMatrix (1 : MulAut (surfaceGroup (m + 1))) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prymMatrix]

/-- The action by matrices of the automorphisms fixing the sign. -/
def prymHom (hm : m ≤ 1) : signStabilizer (m := m) →* Matrix (Fin 2) (Fin 2) ℤ where
  toFun α := prymMatrix (α : MulAut (surfaceGroup (m + 1)))
  map_one' := by rw [OneMemClass.coe_one, prymMatrix_one]
  map_mul' α β := by rw [Subgroup.coe_mul, prymMatrix_mul hm α.2 β.2]

/-- An inner automorphism fixes the sign. -/
theorem conj_mem_signStabilizer (w : surfaceGroup (m + 1)) :
    MulAut.conj w ∈ signStabilizer := fun x => by
  rw [MulAut.conj_apply, map_mul, map_mul, map_inv, Int.units_inv_eq_self, mul_comm,
    ← mul_assoc, Int.units_mul_self, one_mul]

/-- An inner automorphism acts by its sign. -/
theorem prymMatrix_conj (w : surfaceGroup (m + 1)) :
    prymMatrix (MulAut.conj w) = (twistSign w : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hA : twistSign (genA (Fin.last m)) = 1 := by simp [twistSign]
  have hB : twistSign (genB (Fin.last m)) = 1 := by simp [twistSign]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [prymMatrix, (isTwistedCocycle_cocycle _ _).map_conj w hA,
      (isTwistedCocycle_cocycle _ _).map_conj w hB]

/-- The endomorphism `A ↦ A B ^ k` at the last handle. -/
def shearAHom (k : ℤ) : surfaceGroup (m + 1) →* surfaceGroup (m + 1) :=
  ofHandles (fun i => if i = Fin.last m then genA i * genB i ^ k else genA i) genB (by
    rw [← prod_handles]
    congr 2
    funext i
    split_ifs <;> group)

/-- The endomorphism `B ↦ B A ^ k` at the last handle. -/
def shearBHom (k : ℤ) : surfaceGroup (m + 1) →* surfaceGroup (m + 1) :=
  ofHandles genA (fun i => if i = Fin.last m then genB i * genA i ^ k else genB i) (by
    rw [← prod_handles]
    congr 2
    funext i
    split_ifs <;> group)

/-- The automorphism `A ↦ A B` at the last handle. -/
def shearA : MulAut (surfaceGroup (m + 1)) :=
  autOfInverse (shearAHom 1) (shearAHom (-1))
    (fun i => by by_cases hi : i = Fin.last m <;> simp [shearAHom, hi])
    (fun i => by simp [shearAHom])
    (fun i => by by_cases hi : i = Fin.last m <;> simp [shearAHom, hi])
    (fun i => by simp [shearAHom])

/-- The automorphism `B ↦ B A` at the last handle. -/
def shearB : MulAut (surfaceGroup (m + 1)) :=
  autOfInverse (shearBHom 1) (shearBHom (-1))
    (fun i => by simp [shearBHom])
    (fun i => by by_cases hi : i = Fin.last m <;> simp [shearBHom, hi])
    (fun i => by simp [shearBHom])
    (fun i => by by_cases hi : i = Fin.last m <;> simp [shearBHom, hi])

/-- The shear of the first generator fixes the sign. -/
theorem shearA_mem : shearA (m := m) ∈ signStabilizer := fun x => by
  have : twistSign.comp (shearA (m := m)).toMonoidHom = twistSign :=
    hom_ext (fun i => by by_cases hi : i = Fin.last m <;> simp [shearA, shearAHom, twistSign, hi])
      fun i => by simp [shearA, shearAHom, twistSign]
  exact DFunLike.congr_fun this x

/-- The shear of the second generator fixes the sign. -/
theorem shearB_mem : shearB (m := m) ∈ signStabilizer := fun x => by
  have : twistSign.comp (shearB (m := m)).toMonoidHom = twistSign :=
    hom_ext (fun i => by simp [shearB, shearBHom, twistSign])
      fun i => by by_cases hi : i = Fin.last m <;> simp [shearB, shearBHom, twistSign, hi]
  exact DFunLike.congr_fun this x

/-- The matrix of the shear of the first generator. -/
theorem prymMatrix_shearA : prymMatrix (shearA (m := m)) = !![1, 0; 1, 1] := by
  have h : ∀ a b : ℤ, cocycle (m := m) a b (genA (Fin.last m) * genB (Fin.last m)) = a + b :=
    fun a b => by rw [isTwistedCocycle_cocycle]; simp [twistSign]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prymMatrix, shearA, shearAHom, h]

/-- The matrix of the shear of the second generator. -/
theorem prymMatrix_shearB : prymMatrix (shearB (m := m)) = !![1, 1; 0, 1] := by
  have h : ∀ a b : ℤ, cocycle (m := m) a b (genB (Fin.last m) * genA (Fin.last m)) = b + a :=
    fun a b => by rw [isTwistedCocycle_cocycle]; simp [twistSign]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [prymMatrix, shearB, shearBHom, h]

variable {T : Type} [Group T]

/-- **In genus one and two a finite group with two generators is a quotient of a subgroup of
finite index of the automorphism group, by a map that kills the inner automorphisms.** -/
theorem exists_finiteIndex_surjective_of_le_two [Finite T] {p r : T}
    (hgen : Subgroup.closure {p, r} = ⊤) (hm : m ≤ 1) :
    ∃ (H : Subgroup (MulAut (surfaceGroup (m + 1)))) (f : H →* T), H.FiniteIndex ∧
      (MulAut.conj : surfaceGroup (m + 1) →* _).range ≤ H ∧ Function.Surjective f ∧
      ∀ x : H, (x : MulAut _) ∈ (MulAut.conj : surfaceGroup (m + 1) →* _).range → f x = 1 := by
  obtain ⟨H₀, hH₀, hneg, f₀, hf₀, hf₀neg⟩ :=
    Matrix.SpecialLinearGroup.exists_finiteIndex_surjective hgen
  have hS := finiteIndex_signStabilizer (m := m)
  set δ : signStabilizer (m := m) →* ℤˣ :=
    (Matrix.detMonoidHom.comp (prymHom hm)).toHomUnits with hδ
  set K : Subgroup (MulAut (surfaceGroup (m + 1))) := δ.ker.map signStabilizer.subtype with hK
  have hKmem : ∀ α, α ∈ K ↔ α ∈ signStabilizer ∧ (prymMatrix α).det = 1 := by
    intro α
    refine ⟨?_, fun h => ⟨⟨α, h.1⟩, MonoidHom.mem_ker.2 (Units.ext ?_), rfl⟩⟩
    · rintro ⟨⟨β, hβ⟩, hd, rfl⟩
      have h := congrArg Units.val (MonoidHom.mem_ker.1 hd)
      exact ⟨hβ, by simpa [δ, prymHom] using h⟩
    · simpa [δ, prymHom] using h.2
  have hKfin : K.FiniteIndex := ⟨by
    rw [hK, Subgroup.index_map_subtype]
    exact mul_ne_zero Subgroup.FiniteIndex.index_ne_zero hS.index_ne_zero⟩
  let χ : K →* SL(2, ℤ) :=
    MonoidHom.mk' (fun α => ⟨prymMatrix α.1, ((hKmem α.1).1 α.2).2⟩) fun α β =>
      Subtype.ext (prymMatrix_mul hm ((hKmem α.1).1 α.2).1 ((hKmem β.1).1 β.2).1)
  have hχval : ∀ α : K, (χ α : Matrix (Fin 2) (Fin 2) ℤ) = prymMatrix α.1 := fun _ => rfl
  have hA : shearA (m := m) ∈ K :=
    (hKmem _).2 ⟨shearA_mem, by rw [prymMatrix_shearA]; simp [Matrix.det_fin_two]⟩
  have hB : shearB (m := m) ∈ K :=
    (hKmem _).2 ⟨shearB_mem, by rw [prymMatrix_shearB]; simp [Matrix.det_fin_two]⟩
  have hχ : Function.Surjective χ := by
    have h := Matrix.SpecialLinearGroup.surjective_of_transvections
      (φ := χ.comp (FreeGroup.lift ![⟨shearB, hB⟩, (⟨shearA, hA⟩ : K)⁻¹])) ?_ ?_
    · exact Function.Surjective.of_comp h
    · simp [hχval, prymMatrix_shearB]
    · rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, map_inv]
      simp [hχval, prymMatrix_shearA, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
  have hinK : ∀ w : surfaceGroup (m + 1), MulAut.conj w ∈ K := fun w => by
    refine (hKmem _).2 ⟨conj_mem_signStabilizer w, ?_⟩
    rw [prymMatrix_conj]
    rcases Int.units_eq_one_or (twistSign w) with h | h <;> simp [h, Matrix.det_fin_two]
  have hval : ∀ w : surfaceGroup (m + 1),
      χ ⟨MulAut.conj w, hinK w⟩ = 1 ∨ χ ⟨MulAut.conj w, hinK w⟩ = -1 := by
    intro w
    rcases Int.units_eq_one_or (twistSign w) with h | h
    · exact Or.inl (Subtype.ext (by simp [hχval, prymMatrix_conj, h]))
    · exact Or.inr (Subtype.ext (by simp [hχval, prymMatrix_conj, h]))
  have hin : ∀ w : surfaceGroup (m + 1),
      ∃ h : χ ⟨MulAut.conj w, hinK w⟩ ∈ H₀, f₀ ⟨_, h⟩ = 1 := by
    intro w
    rcases hval w with h | h
    · refine ⟨by rw [h]; exact one_mem _, ?_⟩
      rw [show (⟨χ ⟨MulAut.conj w, hinK w⟩, _⟩ : H₀) = 1 from Subtype.ext h, map_one]
    · refine ⟨by rw [h]; exact hneg, ?_⟩
      rw [← hf₀neg]
      exact congrArg f₀ (Subtype.ext h)
  set e := (H₀.comap χ).equivMapOfInjective _ K.subtype_injective with he
  refine ⟨(H₀.comap χ).map K.subtype, (f₀.comp (χ.subgroupComap H₀)).comp e.symm.toMonoidHom, ⟨?_⟩,
    ?_, ?_, ?_⟩
  · rw [Subgroup.index_map_subtype, Subgroup.index_comap_of_surjective _ hχ]
    exact mul_ne_zero hH₀.index_ne_zero hKfin.index_ne_zero
  · rintro _ ⟨w, rfl⟩
    exact ⟨⟨_, hinK w⟩, (hin w).1, rfl⟩
  · refine (hf₀.comp ?_).comp e.symm.surjective
    rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hχ y
    exact ⟨⟨x, hy⟩, rfl⟩
  · rintro x ⟨w, hw⟩
    obtain ⟨h, h1⟩ := hin w
    have hx : e.symm x = ⟨⟨MulAut.conj w, hinK w⟩, h⟩ :=
      e.injective (by rw [MulEquiv.apply_symm_apply]; exact Subtype.ext hw.symm)
    change f₀ (χ.subgroupComap H₀ (e.symm x)) = 1
    rw [hx]
    exact h1

end Surface.surfaceGroup
