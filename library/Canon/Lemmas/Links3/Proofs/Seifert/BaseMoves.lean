/-
Moves of the base of a Seifert fibration as automorphisms that preserve the boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.BaseMoves
import Canon.Lemmas.Links3.Proofs.Seifert.SeifertGroup
import Canon.Published3.Seifert.BoundaryAutomorphism
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Moves of the base

A move of the free group of a base with `m` marked circles records a permutation, a sign of every
circle and a direction.  It is an automorphism that preserves the boundary of the surface with these
`m` holes and one more, which it keeps.

* `Published3.Links.BaseMoves.isBaseMove_iff`: for `m ≥ 1` the moves are the automorphisms that
  preserve the boundary, with the same permutation and direction, and the orientation character,
  and for which the loops round the holes have the recorded directions.
* `Published3.Links.BaseMoves.exists_preservesBoundary`: for every `m` a move preserves the
  boundary.
-/

noncomputable section

namespace Published3.Links.BaseMoves

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered DihedralGroup

variable {ε : Bool} {g m : ℕ}

/-- An element of the infinite dihedral group that acts on the rotations by the sign `1` is a
rotation. -/
private theorem exists_eq_r {z : DihedralGroup 0} (h : z * r 1 * z⁻¹ = r 1) : ∃ i, z = r i := by
  cases z with
  | r i => exact ⟨i, rfl⟩
  | sr i =>
    rw [inv_sr, sr_mul_r, sr_mul_sr, r.injEq, sub_add_cancel_left] at h
    exact absurd h (by decide)

/-- An element of the infinite dihedral group that acts on the rotations by the sign `-1` has the
square `1`. -/
private theorem sq_eq_one {z : DihedralGroup 0} (h : z * r 1 * z⁻¹ = r (-1)) : z ^ 2 = 1 := by
  cases z with
  | sr i => rw [pow_two, sr_mul_self]
  | r i =>
    rw [inv_r, r_mul_r, r_mul_r, r.injEq, add_comm i, add_neg_cancel_right] at h
    exact absurd h (by decide)

/-- A homomorphism to the infinite dihedral group under which the words act on the rotations by
their signs kills the relator of the closed surface. -/
private theorem map_surfaceWord (F : FreeGroup (Gen ε g m) →* DihedralGroup 0)
    (hF : ∀ y, F y * r 1 * (F y)⁻¹ = r ((wordSign ε g m y : ℤˣ) : ℤ)) :
    F (surfaceWord ε g m) = 1 := by
  cases ε with
  | true =>
    have hrot : ∀ x : Gen true g m, ∃ i, F (.of x) = r i := fun x => exists_eq_r (by
      rw [hF, wordSign_of]
      rcases x with x | x <;> rfl)
    rw [surfaceWord, map_list_prod, List.map_map]
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨a, ha⟩ := hrot (Sum.inr (j, false))
    obtain ⟨b, hb⟩ := hrot (Sum.inr (j, true))
    simp only [Function.comp_apply, map_mul, map_inv, ha, hb, r_mul_r, inv_r, one_def]
    congr 1
    ring
  | false =>
    rw [surfaceWord, map_list_prod, List.map_map]
    refine List.prod_eq_one fun z hz => ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    rw [Function.comp_apply, map_pow]
    exact sq_eq_one (by
      rw [hF, wordSign_of]
      rfl)

/-- The homomorphism to the infinite dihedral group that counts the loops round the holes. -/
private def count (ε : Bool) (g m : ℕ) : FreeGroup (Gen ε g m) →* DihedralGroup 0 :=
  FreeGroup.lift (Sum.elim (fun _ => r 1) fun _ => cond ε 1 (sr 0))

/-- A word acts on the rotations by its sign. -/
private theorem count_conj (y : FreeGroup (Gen ε g m)) : ∀ k : ℤ,
    count ε g m y * r k * (count ε g m y)⁻¹ = r ((wordSign ε g m y : ℤˣ) * k : ℤ) := by
  induction y using FreeGroup.induction_on with
  | C1 => simp
  | of x =>
    intro k
    rw [wordSign_of, count, FreeGroup.lift_apply_of]
    rcases x with x | x
    · simp [baseSign]
    · cases ε <;> simp [baseSign]
  | inv_of x ih =>
    intro k
    have h := ih ((wordSign ε g m (.of x) : ℤˣ) * k)
    rw [← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul] at h
    rw [map_inv, map_inv, ← h, Int.units_inv_eq_self]
    group
  | mul x y hx hy =>
    intro k
    rw [map_mul, map_mul, Units.val_mul, mul_assoc ((wordSign ε g m x : ℤˣ) : ℤ), ← hx, ← hy]
    group

/-- The relator of the base counts the holes. -/
private theorem map_baseWord (F : FreeGroup (Gen ε g m) →* DihedralGroup 0)
    (hF : ∀ y, F y * r 1 * (F y)⁻¹ = r ((wordSign ε g m y : ℤˣ) : ℤ)) {k : ℤ}
    (hk : ∀ i, F (coneGen ε g i) = r k) : F (baseWord ε g m) = r (k * m : ℤ) := by
  rw [baseWord_eq, map_mul, map_surfaceWord F hF, mul_one, map_list_prod, List.map_ofFn,
    show F ∘ coneGen ε g = fun _ => r k from funext hk, List.ofFn_const, List.prod_replicate, r_pow,
    Int.cast_mul, Int.cast_natCast]

/-- The element that conjugates the relator of the base keeps the orientation, if there is a marked
circle. -/
private theorem wordSign_eq_one (hm : 0 < m) {Θ : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m)}
    {π : Equiv.Perm (Fin m)} {u : Fin m → ℤˣ} {d : ℤˣ} (h : IsBaseMove Θ π u d)
    {v : FreeGroup (Gen ε g m)} (hv : Θ (baseWord ε g m) = v * baseWord ε g m ^ (d : ℤ) * v⁻¹) :
    wordSign ε g m v = 1 := by
  have h0 : ∀ i, count ε g m (coneGen ε g i) = r (1 : ℤ) := fun i =>
    FreeGroup.lift_apply_of.trans (by simp)
  have hc : ∀ y, count ε g m y * r 1 * (count ε g m y)⁻¹ = r ((wordSign ε g m y : ℤˣ) : ℤ) :=
    fun y => by simpa using count_conj y 1
  have h1 := map_baseWord (count ε g m) hc h0
  have h2 := map_baseWord ((count ε g m).comp Θ.toMonoidHom) (k := d)
    (fun y => (hc (Θ y)).trans (by rw [h.map_sign])) fun i => by
      obtain ⟨y, hy, hi⟩ := h.map_cone i
      change count ε g m (Θ (coneGen ε g i)) = _
      rw [hi, map_mul, map_mul, map_zpow, map_inv, h0, r_zpow, ← Int.cast_mul, one_mul, count_conj,
        hy, Units.val_mul, mul_left_comm, ← Units.val_mul (u i), Int.units_mul_self, Units.val_one,
        mul_one]
  change count ε g m (Θ (baseWord ε g m)) = _ at h2
  rw [hv, map_mul, map_mul, map_zpow, map_inv, h1, r_zpow, ← Int.cast_mul, count_conj, r.injEq,
    Int.cast_inj] at h2
  rcases Int.units_eq_one_or (wordSign ε g m v) with e | e
  · exact e
  · rcases Int.units_eq_one_or d with rfl | rfl <;> rw [e] at h2 <;> simp at h2 <;> omega

variable (ε g m) in
/-- The isomorphism of the free groups of a base, with the generators of the proofs and the official
ones. -/
def congr : FreeGroup (Gen ε g m) ≃* FreeGroup (Seifert.Generator g m ε) :=
  FreeGroup.freeGroupCongr (SeifertPresentation.generatorEquiv g m ε)

private theorem congr_coneGen (i : Fin m) : congr ε g m (coneGen ε g i) = .of (.a i) :=
  FreeGroup.map.of.trans (congrArg _ (SeifertPresentation.generatorEquiv_cone i))

private theorem congr_baseWord :
    congr ε g m (baseWord ε g m) = Seifert.orbifoldWord g m ε :=
  SeifertPresentation.map_baseWord

private theorem lift_sign_congr (y : FreeGroup (Gen ε g m)) :
    FreeGroup.lift Seifert.Generator.sign (congr ε g m y) = wordSign ε g m y :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((FreeGroup.lift Seifert.Generator.sign).comp (congr ε g m).toMonoidHom) (wordSign ε g m)
    fun x => by
      change FreeGroup.lift _ (FreeGroup.map _ (.of x)) = _
      rw [FreeGroup.map.of, FreeGroup.lift_apply_of, SeifertPresentation.sign_generatorEquiv,
        wordSign_of]) y

private theorem boundaryWord_some (i : Fin m) :
    Seifert.boundaryWord (o := ε) (g := g) (some i) = congr ε g m (coneGen ε g i) :=
  (congr_coneGen i).symm

private theorem boundaryWord_none :
    Seifert.boundaryWord (o := ε) (g := g) (m := m) none = congr ε g m (baseWord ε g m)⁻¹ := by
  rw [map_inv, congr_baseWord]
  rfl

variable {Θ : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m)} {π : Equiv.Perm (Fin m)}
  {u : Fin m → ℤˣ} {d : ℤˣ}

private theorem congr_apply (x : FreeGroup (Gen ε g m)) :
    MulAut.congr (congr ε g m) Θ (congr ε g m x) = congr ε g m (Θ x) := by
  simp

/-- The direction in which a move runs the last hole, given by the element that conjugates the
relator of the base. -/
private theorem preservesBoundary (h : IsBaseMove Θ π u d) {v : FreeGroup (Gen ε g m)} {δ : ℤˣ}
    (hv : Θ (baseWord ε g m) = v * baseWord ε g m ^ (d : ℤ) * v⁻¹)
    (hδ : δ * wordSign ε g m v = d) (hm : 0 < m → δ = d) :
    Seifert.PreservesBoundary (MulAut.congr (congr ε g m) Θ) (Equiv.optionCongr π) δ := by
  rintro (_ | i)
  · refine ⟨congr ε g m v, ?_⟩
    rw [lift_sign_congr, hδ, boundaryWord_none, congr_apply, map_inv, hv, Equiv.optionCongr_apply,
      Option.map_none, boundaryWord_none]
    simp [mul_assoc]
  · obtain ⟨y, hy, hi⟩ := h.map_cone i
    refine ⟨congr ε g m y, ?_⟩
    rw [lift_sign_congr, hm (Fin.pos i), hy, boundaryWord_some, congr_apply, hi,
      Equiv.optionCongr_apply, Option.map_some, boundaryWord_some]
    simp

/-- **Moves of the base preserve the boundary**, with the last hole kept. -/
theorem exists_preservesBoundary (h : IsBaseMove Θ π u d) : ∃ δ,
    Seifert.PreservesBoundary (MulAut.congr (congr ε g m) Θ) (Equiv.optionCongr π) δ := by
  obtain ⟨v, hv⟩ := h.map_base
  refine ⟨d * wordSign ε g m v, preservesBoundary h hv ?_ fun hm => ?_⟩
  · rw [mul_assoc, Int.units_mul_self, mul_one]
  · rw [wordSign_eq_one hm h hv, mul_one]

/-- The direction of a power of a loop round a hole is determined by its conjugacy class. -/
private theorem eq_of_isConj {i : Fin m} {a b : ℤ}
    (h : IsConj (coneGen ε g i ^ a) (coneGen ε g i ^ b)) : a = b := by
  have h' := isConj_iff_eq.1 (MonoidHom.map_isConj
    (FreeGroup.lift fun _ : Gen ε g m => Multiplicative.ofAdd (1 : ℤ)) h)
  rw [map_zpow, map_zpow, coneGen, FreeGroup.lift_apply_of, ← ofAdd_zsmul, ← ofAdd_zsmul] at h'
  simpa using h'

/-- **Moves of the base are the automorphisms that preserve the boundary**: for `m ≥ 1` an
automorphism is a move if and only if it keeps the orientation character, preserves the boundary
with the same permutation and direction and with the last hole kept, and sends the loops round the
holes to conjugates of powers with the recorded directions. -/
theorem isBaseMove_iff (hm : 0 < m) : IsBaseMove Θ π u d ↔
    (∀ W, wordSign ε g m (Θ W) = wordSign ε g m W) ∧
      Seifert.PreservesBoundary (MulAut.congr (congr ε g m) Θ) (Equiv.optionCongr π) d ∧
      IsConj (baseWord ε g m ^ (d : ℤ)) (Θ (baseWord ε g m)) ∧
      ∀ i, IsConj (coneGen ε g (π i) ^ ((d * u i : ℤˣ) : ℤ)) (Θ (coneGen ε g i)) := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.map_base
    refine ⟨h.map_sign, preservesBoundary h hv (by rw [wordSign_eq_one hm h hv, mul_one])
      fun _ => rfl, isConj_iff.2 ⟨v, hv.symm⟩, fun i => ?_⟩
    obtain ⟨y, -, hi⟩ := h.map_cone i
    exact isConj_iff.2 ⟨y, hi.symm⟩
  · rintro ⟨hs, hP, hb, hc⟩
    obtain ⟨v, hv⟩ := isConj_iff.1 hb
    refine ⟨hs, ⟨v, hv.symm⟩, fun i => ?_⟩
    obtain ⟨l, hl⟩ := hP (some i)
    obtain ⟨y, rfl⟩ := (congr ε g m).surjective l
    rw [lift_sign_congr, boundaryWord_some, congr_apply, Equiv.optionCongr_apply, Option.map_some,
      boundaryWord_some, ← map_zpow, ← map_inv, ← map_mul, ← map_mul] at hl
    have hl := (congr ε g m).injective hl
    have hu := eq_of_isConj ((isConj_iff.2 ⟨y, hl.symm⟩).trans (hc i).symm)
    refine ⟨y, mul_left_cancel (Units.ext hu), ?_⟩
    rw [← hu]
    exact hl

end Published3.Links.BaseMoves
