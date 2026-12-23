import Canon.Other.Proofs.Lemmas.CharacterVariety.CharacterRigidity.IntegralPair
import Canon.Other.Proofs.Lemmas.GroupTheory.CyclicPairs
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Pairs in free groups and in residually free groups

A finitely generated free group is residually finite, through `SL(2, ℤ)`, so a surjective
endomorphism of it is injective. By the theorem of Nielsen and Schreier two elements of a free
group that do not commute therefore generate a free group on them. Torsion-freeness and this
property pass to residually free groups.

## Main results

* `Canon.injective_of_surjective_freeGroup`: finitely generated free groups are Hopfian;
* `Canon.isMulTorsionFree_of_isFreeGroup`, `Canon.noncommutingPairsFree_of_isFreeGroup`;
* `Canon.isMulTorsionFree_of_residuallyFree`, `Canon.noncommutingPairsFree_of_residuallyFree`;
* `Canon.inCyclic_of_commute_of_isFreeGroup`: commuting elements of a free group lie in one
  cyclic subgroup.
-/

open scoped MatrixGroups

namespace Canon

/-- A homomorphism to a finite group detects any given non-trivial element of a free group on a
countable type. -/
theorem exists_hom_finite_ne_one {α : Type*} [Countable α] {w : FreeGroup α} (hw : w ≠ 1) :
    ∃ (n : ℕ) (_ : NeZero n) (p : FreeGroup α →* SL(2, ZMod n)), p w ≠ 1 := by
  obtain ⟨σ, hσ⟩ := CharacterVariety.CharacterRigidity.exists_injective_freeGroup α
  obtain ⟨i, j, hij⟩ : ∃ i j, (σ w).1 i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
    by_contra! h
    exact hw (hσ ((Subtype.ext (Matrix.ext h) : σ w = 1).trans σ.map_one.symm))
  set d := (σ w).1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  refine ⟨d.natAbs + 1, ⟨by omega⟩,
    (Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod (d.natAbs + 1)))).comp σ, fun h => ?_⟩
  have hd : (d : ZMod (d.natAbs + 1)) = 0 := by
    have h' := congrFun (congrFun (congrArg Subtype.val h) i) j
    rw [Int.cast_sub, sub_eq_zero]
    rcases eq_or_ne i j with rfl | hne
    · simpa using h'
    · simpa [hne] using h'
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  exact sub_ne_zero.2 hij
    (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by rw [Int.natAbs_natCast]; omega))

/-- A surjective endomorphism of a finitely generated free group is injective. -/
theorem injective_of_surjective_freeGroup {α : Type*} [Finite α]
    {f : FreeGroup α →* FreeGroup α} (hf : Function.Surjective f) : Function.Injective f := by
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hne
  obtain ⟨n, _, p, hp⟩ := exists_hom_finite_ne_one hne
  have : Finite (FreeGroup α →* SL(2, ZMod n)) := Finite.of_equiv _ FreeGroup.lift
  obtain ⟨q, hq⟩ := (Finite.injective_iff_surjective.1
    fun (q q' : FreeGroup α →* SL(2, ZMod n)) (h : q.comp f = q'.comp f) =>
      (MonoidHom.cancel_right hf).1 h) p
  exact hp (by rw [← hq]; simp [hw])

/-- Two elements of a free group that do not commute generate a free group on them. -/
theorem noncommutingPairsFree_of_isFreeGroup {G : Type*} [Group G] [IsFreeGroup G] :
    NoncommutingPairsFree G := by
  intro a b hab
  set F := FreeGroup.lift ![a, b]
  let e : F.range ≃* FreeGroup (IsFreeGroup.Generators F.range) := IsFreeGroup.toFreeGroup F.range
  set π := e.toMonoidHom.comp F.rangeRestrict
  have hπ : Function.Surjective π := e.surjective.comp F.rangeRestrict_surjective
  -- parities of the generators
  let ι : (IsFreeGroup.Generators F.range → Multiplicative (ZMod 2)) →
      (Fin 2 → Multiplicative (ZMod 2)) :=
    fun x => FreeGroup.lift.symm ((FreeGroup.lift x).comp π)
  have hι : Function.Injective ι := fun x y h =>
    FreeGroup.lift.injective ((MonoidHom.cancel_right hπ).1 (FreeGroup.lift.symm.injective h))
  have hfin : Finite (IsFreeGroup.Generators F.range) := by
    classical
    have := Finite.of_injective ι hι
    refine Finite.of_injective
      (fun i => (Pi.mulSingle i (Multiplicative.ofAdd (1 : ZMod 2)) :
        IsFreeGroup.Generators F.range → Multiplicative (ZMod 2))) fun i j h => ?_
    by_contra hne
    simpa [hne] using congrFun h i
  have hcard : Nat.card (IsFreeGroup.Generators F.range) ≤ 2 := by
    have := Nat.card_le_card_of_injective ι hι
    simp only [Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card] at this
    exact (Nat.pow_le_pow_iff_right one_lt_two).1 this
  have hinj : Function.Injective π → Function.Injective F := fun h x y hxy =>
    h (congrArg e (Subtype.ext hxy))
  rcases hcard.eq_or_lt with h2 | h1
  · refine hinj ?_
    let c := (Finite.equivFin (IsFreeGroup.Generators F.range)).trans (finCongr h2)
    exact Function.Injective.of_comp (f := FreeGroup.freeGroupCongr c)
      (injective_of_surjective_freeGroup (f := (FreeGroup.freeGroupCongr c).toMonoidHom.comp π)
        ((FreeGroup.freeGroupCongr c).surjective.comp hπ))
  · have : Subsingleton (IsFreeGroup.Generators F.range) :=
      Finite.card_le_one_iff_subsingleton.1 (by omega)
    have hall : ∀ u v : FreeGroup (IsFreeGroup.Generators F.range), Commute u v := fun u v => by
      induction u using FreeGroup.induction_on with
      | C1 => exact Commute.one_left _
      | inv_of _ h => exact h.inv_left
      | mul _ _ h h' => exact h.mul_left h'
      | of i =>
        induction v using FreeGroup.induction_on with
        | C1 => exact Commute.one_right _
        | inv_of _ h => exact h.inv_right
        | mul _ _ h h' => exact h.mul_right h'
        | of j => rw [Subsingleton.elim i j]
    refine absurd ?_ hab
    have h := (hall (π (.of 0)) (π (.of 1))).map (F.range.subtype.comp e.symm.toMonoidHom)
    simpa [π, F] using h

variable {G H : Type*} [Group G] [Group H]

/-- A group whose elements are detected in torsion-free groups is torsion-free. -/
theorem isMulTorsionFree_of_residuallyFree [IsMulTorsionFree H]
    (h : ∀ w : G, w ≠ 1 → ∃ f : G →* H, f w ≠ 1) : IsMulTorsionFree G := by
  refine ⟨fun n hn x y hxy => ?_⟩
  by_contra hne
  obtain ⟨f, hf⟩ := h (x / y) (by rwa [div_ne_one])
  exact hf (by
    rw [map_div, div_eq_one]
    exact pow_left_injective hn (by simp only [← map_pow]; exact congrArg f hxy))

/-- Free groups are torsion-free. -/
theorem isMulTorsionFree_of_isFreeGroup [IsFreeGroup G] : IsMulTorsionFree G :=
  isMulTorsionFree_of_residuallyFree fun _ hw => ⟨(IsFreeGroup.toFreeGroup G).toMonoidHom,
    fun h => hw ((IsFreeGroup.toFreeGroup G).injective (h.trans (map_one _).symm))⟩

/-- In a group whose elements are detected in groups where pairs that do not commute are free,
such pairs are free. -/
theorem noncommutingPairsFree_of_residuallyFree (hH : NoncommutingPairsFree H)
    (h : ∀ w : G, w ≠ 1 → ∃ f : G →* H, f w ≠ 1) : NoncommutingPairsFree G := by
  intro a b hab
  obtain ⟨f, hf⟩ := h (a * b * a⁻¹ * b⁻¹) fun e => hab (by
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at e)
  have hne : ¬ Commute (f a) (f b) := fun e => hf (by
    simp [map_mul, map_inv, e.eq])
  have hcomp : f.comp (FreeGroup.lift ![a, b]) = FreeGroup.lift ![f a, f b] :=
    FreeGroup.ext_hom _ _ fun i => by fin_cases i <;> simp
  have := hH _ _ hne
  rw [← hcomp, MonoidHom.coe_comp] at this
  exact this.of_comp

/-- A free group whose generators commute has at most one generator. -/
theorem subsingleton_of_forall_commute_freeGroup {α : Type*}
    (h : ∀ u v : FreeGroup α, Commute u v) : Subsingleton α := by
  refine ⟨fun i j => ?_⟩
  classical
  by_contra hij
  have h' := (h (.of i) (.of j)).map
    (FreeGroup.lift fun k => if k = i then Equiv.swap (0 : Fin 3) 1 else Equiv.swap 1 2)
  simp only [FreeGroup.lift_apply_of, ↓reduceIte, if_neg (Ne.symm hij), commute_iff_eq] at h'
  exact absurd (Equiv.ext_iff.1 h' 0) (by decide)

/-- Two commuting elements of a free group lie in one cyclic subgroup. -/
theorem inCyclic_of_commute_of_isFreeGroup {G : Type*} [Group G] [IsFreeGroup G] {a b : G}
    (h : Commute a b) : InCyclic a b := by
  set K := Subgroup.closure ({a, b} : Set G)
  have : IsMulCommutative K := Subgroup.isMulCommutative_closure fun u hu v hv => by
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    exacts [rfl, h.eq, h.symm.eq, rfl]
  let e := IsFreeGroup.toFreeGroup K
  have hs : Subsingleton (IsFreeGroup.Generators K) :=
    subsingleton_of_forall_commute_freeGroup fun u v => by
      have hc : Commute (e.symm u) (e.symm v) := mul_comm' _ _
      simpa using hc.map e.toMonoidHom
  have ha : a ∈ K := Subgroup.subset_closure (Or.inl rfl)
  have hb : b ∈ K := Subgroup.subset_closure (Or.inr rfl)
  rcases isEmpty_or_nonempty (IsFreeGroup.Generators K) with hi | ⟨⟨i⟩⟩
  · have : a = 1 := congrArg Subtype.val
      (e.injective (Subsingleton.elim (e ⟨a, ha⟩) (e 1)))
    exact ⟨b, this ▸ one_mem _, Subgroup.mem_zpowers b⟩
  · have key : ∀ k : K, (k : G) ∈ Subgroup.zpowers (e.symm (.of i) : G) := fun k => by
      obtain ⟨w, rfl⟩ := e.symm.surjective k
      induction w using FreeGroup.induction_on with
      | C1 => simp
      | inv_of j hj => simpa using hj
      | mul x y hx hy => simpa using mul_mem hx hy
      | of j => rw [Subsingleton.elim j i]; exact Subgroup.mem_zpowers _
    exact ⟨_, key ⟨a, ha⟩, key ⟨b, hb⟩⟩

end Canon
