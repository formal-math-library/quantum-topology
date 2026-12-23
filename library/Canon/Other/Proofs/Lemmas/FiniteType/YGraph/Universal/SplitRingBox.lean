import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.Linking
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxJacobi
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRing

/-!
# Boxes moved to rings

A commutator of two loops is a box, so a box on a strand is the same box on a new ring with a
meridian along that strand, and the product of the boxes on two strands is one box on a new ring
with a meridian around the two.

## Main results

* `Canon.BraidGroup.hasRings`: one strand.
* `Canon.BraidGroup.exists_bundleRing`: two strands.
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement

variable {m n : ℕ}

/-- Pure braids with one image in the abelianisation are congruent modulo commutators. -/
theorem coe_mul_inv_mem_pureSeries_one {x y : pureBraidGroup m}
    (h : Abelianization.of x = Abelianization.of y) :
    (x : BraidGroup m) * (y : BraidGroup m)⁻¹ ∈ pureSeries m 1 := by
  refine coe_mem_pureSeries (x := x * y⁻¹) ?_
  rw [Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, ← commutator_def,
    ← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, h, mul_inv_cancel]

/-- Bands at the same positions have one image in the abelianisation. -/
theorem abelianization_of_isBand {a b : Fin m} {g g' : pureBraidGroup m} (hg : IsBand a b g)
    (hg' : IsBand a b g') : Abelianization.of g = Abelianization.of g' := by
  obtain ⟨p, rfl⟩ := hg.exists_conj hg'
  rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm]

/-- The commutator of two loops is the box at the last position and the two others modulo weight
two. -/
theorem lift_lastLoop_commutator_mul_inv_mem {b c : Fin n} (h : b ≠ c) :
    FreeGroup.lift (lastLoop n) ⁅FreeGroup.of c, FreeGroup.of b⁆ *
      (tripleBox (Fin.last n) b.castSucc c.castSucc)⁻¹ ∈ pureSeries (n + 1) 2 := by
  set g := pureLoop n (FreeGroup.of b)
  set g' := pureLoop n (FreeGroup.of c)
  have hbc : b.castSucc ≠ c.castSucc := fun e => h (Fin.castSucc_injective _ e)
  set k := chosenBand b.castSucc c.castSucc with hk
  have hg := (isBand_pureLoop_of b).symm
  have h₁ := hg.commutatorElement_mul_mem (isBand_pureLoop_of c).symm (isBand_chosenBand hbc)
    (Fin.castSucc_ne_last c).symm hbc
  set K := (⊤ : Subgroup (pureBraidGroup (n + 1))).lowerCentralSeries 2
  have h₁' : ⁅g, k⁆⁻¹ * ⁅g, g'⁆⁻¹ ∈ K := by
    rw [← mul_inv_rev]
    exact K.inv_mem h₁
  have h₂ := coe_mem_pureSeries ((inferInstance : K.Normal).mem_comm h₁')
  have h₃ := commutatorElement_mul_tripleBox_inv_mem hg (isBand_chosenBand hbc)
  have := mul_mem h₂ h₃
  convert this using 1
  rw [← coe_pureLoop, map_commutatorElement]
  rw [← commutatorElement_inv g g']
  simp [g, hk, commutatorElement_def, mul_assoc]

/-- A commutator of products with two cross terms of weight two is the product of the two
commutators. -/
theorem commutatorElement_mul_mul_congr {G : Type*} [Group G] {a b c d : G}
    (h₁ : ⁅a, d⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2)
    (h₂ : ⁅b, c⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries 2) :
    ⁅a * b, c * d⁆ * (⁅a, c⁆ * ⁅b, d⁆)⁻¹ ∈ (⊤ : Subgroup G).lowerCentralSeries 2 := by
  set q := QuotientGroup.mk' ((⊤ : Subgroup G).lowerCentralSeries 2)
  have hq : ∀ {x}, x ∈ (⊤ : Subgroup G).lowerCentralSeries 2 → q x = 1 := fun hx =>
    (QuotientGroup.eq_one_iff _).2 hx
  have hcent : ∀ x y z : G, Commute (q z) (q ⁅x, y⁆) := fun x y z => by
    refine (commutatorElement_eq_one_iff_commute.1 ?_).symm
    rw [← map_commutatorElement]
    exact hq (commutator_mem_lowerCentralSeries (commutator_mem_lowerCentralSeries
      (Subgroup.mem_top x) (Subgroup.mem_top y) (i := 0) (j := 0) le_rfl) (Subgroup.mem_top z)
      (j := 0) le_rfl)
  rw [← QuotientGroup.eq_one_iff]
  show q _ = 1
  rw [map_mul, map_inv, mul_inv_eq_one,
    show ⁅a * b, c * d⁆ = a * (⁅b, c⁆ * (c * ⁅b, d⁆ * c⁻¹)) * a⁻¹ *
      (⁅a, c⁆ * (c * ⁅a, d⁆ * c⁻¹)) by simp only [commutatorElement_def]; group]
  simp only [map_mul, map_inv, hq h₁, hq h₂, one_mul, mul_one, mul_inv_cancel,
    (hcent b d c).eq, mul_inv_cancel_right]
  rw [(hcent b d a).eq, mul_inv_cancel_right, (hcent b d ⁅a, c⁆).eq]

/-- A box on a strand is a box on a new ring with a meridian along the strand. -/
theorem hasRings (m : ℕ) : HasRings m := by
  intro a b c hab hac hbc
  obtain _ | k := m
  · exact a.elim0
  obtain ⟨g, -, hg⟩ := exists_upper_toPerm_eq (d := 0) (Equiv.swap (Fin.last k) a) (by simp)
  have hga : toPerm g (Fin.last k) = a := by rw [hg, Equiv.swap_apply_left]
  have hpre : ∀ x : Fin (k + 1), x ≠ a → ∃ y : Fin k, toPerm g y.castSucc = x := fun x hx => by
    obtain ⟨y, rfl⟩ := (toPerm g).surjective x
    exact ⟨y.castPred fun e => hx (by rw [e, hga]), by rw [Fin.castSucc_castPred]⟩
  obtain ⟨b', rfl⟩ := hpre b hab.symm
  obtain ⟨c', rfl⟩ := hpre c hac.symm
  have hbc' : b' ≠ c' := fun e => hbc (by rw [e])
  set w : FreeGroup (Fin k) := ⁅FreeGroup.of c', FreeGroup.of b'⁆
  have hw : w ∈ commutator (FreeGroup (Fin k)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  set I := inclusion (Nat.le_add_right (k + 1) 2) with hI
  set s := natGen (k + 3) k with hs
  set t := natGen (k + 3) (k + 1) with ht
  set G := I g with hG
  set W := outerLoop (k + 1) (FreeGroup.map Fin.castSucc w) with hW
  have hII : ∀ y, inclusion (k + 2).le_succ (inclusion (k + 1).le_succ y) = I y := fun y =>
    inclusion_inclusion _ _ y
  have hGl : toPerm G (Fin.last (k + 2)) = Fin.last (k + 2) ∧
      toPerm G (Fin.last (k + 1)).castSucc = (Fin.last (k + 1)).castSucc := by
    rw [hG, ← hII, toPerm_inclusion_last, toPerm_inclusion_castSucc, toPerm_inclusion_last]
    exact ⟨rfl, rfl⟩
  have hGc : ∀ y, toPerm G y.castSucc.castSucc = (toPerm g y).castSucc.castSucc := fun y => by
    rw [hG, ← hII, toPerm_inclusion_castSucc, toPerm_inclusion_castSucc]
  have hp : (pureBraidGroup (k + 3)).Normal := MonoidHom.normal_ker _
  refine ⟨G * ((t ^ 2)⁻¹ * s ^ 2) * G⁻¹, g * FreeGroup.lift (lastLoop k) w * g⁻¹,
    G * W * G⁻¹, ?_, ?_, ?_, fun φ X => ?_⟩
  · let u : pureBraidGroup (k + 3) := ⟨G * t ^ 2 * G⁻¹, hp.conj_mem _ (by
      rw [ht, natGen_of_lt (show k + 1 < k + 3 - 1 by omega)]; exact toPerm_sq _) G⟩
    let v : pureBraidGroup (k + 3) := ⟨G * s ^ 2 * G⁻¹, hp.conj_mem _ (by
      rw [hs, natGen_of_lt (show k < k + 3 - 1 by omega)]; exact toPerm_sq _) G⟩
    have hu : IsBand (Fin.last (k + 1)).castSucc (Fin.last (k + 2)) u := by
      refine ⟨G, ⟨k + 1, by omega⟩, Subtype.ext ?_, ?_⟩
      · simp only [u, ht, natGen_of_lt (show k + 1 < k + 3 - 1 by omega)]; rfl
      · rw [show left (n := k + 3) ⟨k + 1, by omega⟩ = (Fin.last (k + 1)).castSucc from Fin.ext rfl,
          show right (n := k + 3) ⟨k + 1, by omega⟩ = Fin.last (k + 2) from Fin.ext rfl,
          hGl.1, hGl.2]
    have hv : IsBand (Fin.castLE (Nat.le_add_right (k + 1) 2) a) (Fin.last (k + 1)).castSucc v := by
      refine ⟨G, ⟨k, by omega⟩, Subtype.ext ?_, ?_⟩
      · simp only [v, hs, natGen_of_lt (show k < k + 3 - 1 by omega)]; rfl
      · rw [show left (n := k + 3) ⟨k, by omega⟩ = (Fin.last k).castSucc.castSucc from Fin.ext rfl,
          show right (n := k + 3) ⟨k, by omega⟩ = (Fin.last (k + 1)).castSucc from Fin.ext rfl,
          hGc, hga, hGl.2]
        rfl
    have := coe_mul_inv_mem_pureSeries_one (x := u⁻¹ * v)
      (y := chosenBand (Fin.castLE (Nat.le_add_right (k + 1) 2) a) (Fin.last (k + 1)).castSucc *
        (chosenBand (Fin.last (k + 1)).castSucc (Fin.last (k + 2)))⁻¹) (by
        rw [map_mul, map_mul, map_inv, map_inv, abelianization_of_isBand hu
          (isBand_chosenBand hu.ne), abelianization_of_isBand hv (isBand_chosenBand hv.ne),
          mul_comm])
    simpa [meridianRing, u, v, mul_assoc] using this
  · have := mul_mem ((normal_pureSeries (k + 1) 2).conj_mem _
      (lift_lastLoop_commutator_mul_inv_mem hbc') g)
      (conj_tripleBox_mul_inv_mem (Fin.castSucc_ne_last b').symm
        ((Fin.castSucc_injective k).ne hbc') g)
    rw [hga] at this
    simpa [w, mul_assoc] using this
  · have := mul_mem ((normal_pureSeries (k + 3) 2).conj_mem _
      (lift_lastLoop_commutator_mul_inv_mem (n := k + 2)
        (b := b'.castSucc.castSucc) (c := c'.castSucc.castSucc) (by simpa using hbc')) G)
      (conj_tripleBox_mul_inv_mem (Fin.castSucc_ne_last _).symm
        ((Fin.castSucc_injective _).ne
          ((Fin.castSucc_injective _).ne ((Fin.castSucc_injective _).ne hbc'))) G)
    rw [hGl.1, hGc, hGc] at this
    have e : W = FreeGroup.lift (lastLoop (k + 2))
        ⁅FreeGroup.of c'.castSucc.castSucc, FreeGroup.of b'.castSucc.castSucc⁆ := by
      simp [hW, w, outerLoop_eq_lift]
    have e' : ∀ y : Fin (k + 1), Fin.castLE (Nat.le_add_right (k + 1) 2) y =
        y.castSucc.castSucc := fun _ => rfl
    rw [e, e', e']
    simpa [mul_assoc] using this
  · have hperm : (Fin.snoc (Fin.snoc φ 0) 0 : Fin (k + 3) → ℤ) ∘ toPerm G =
        Fin.snoc (Fin.snoc (φ ∘ toPerm g) 0) 0 := by
      rw [hG, ← hII, snoc_comp_toPerm_inclusion, snoc_comp_toPerm_inclusion]
    constructor
    · rw [← closureClass_conj _ G, ← closureClass_conj X g φ, hperm]
      have h1 := closureClass_ring (g⁻¹ * X * g) (one_mem (commutator (FreeGroup (Fin k))))
        (φ ∘ toPerm g)
      rw [map_one, map_one, map_one, mul_one, mul_one, hII, ← hs, ← ht] at h1
      rw [← h1]
      congr 1
      simp [hG, hI, mul_assoc]
    · rw [← closureClass_conj _ G, ← closureClass_conj (X * _) g φ, hperm,
        show g⁻¹ * (X * (g * FreeGroup.lift (lastLoop k) w * g⁻¹)) * g =
          g⁻¹ * X * g * FreeGroup.lift (lastLoop k) w by group,
        ← closureClass_ring _ hw, hII, ← hs, ← ht, ← hW]
      congr 1
      simp [hG, hI, mul_assoc]

/-- The boxes on two strands are one box on a new ring with a meridian around the two. -/
theorem exists_bundleRing {a₁ a₂ b c : Fin m} (ha : a₁ ≠ a₂) (hb₁ : a₁ ≠ b) (hc₁ : a₁ ≠ c)
    (hb₂ : a₂ ≠ b) (hc₂ : a₂ ≠ c) (hbc : b ≠ c) :
    ∃ (A : BraidGroup (m + 2)) (x : BraidGroup m) (x' : BraidGroup (m + 2)),
      A * ((chosenBand (Fin.castLE (Nat.le_add_right m 2) a₁) (Fin.last m).castSucc *
        chosenBand (Fin.castLE (Nat.le_add_right m 2) a₂) (Fin.last m).castSucc *
          (chosenBand (Fin.last m).castSucc (Fin.last (m + 1)))⁻¹ : pureBraidGroup (m + 2)) :
            BraidGroup (m + 2))⁻¹ ∈ pureSeries (m + 2) 1 ∧
      x * (tripleBox a₁ b c * tripleBox a₂ b c)⁻¹ ∈ pureSeries m 2 ∧
      x' * (tripleBox (Fin.last (m + 1)) (Fin.castLE (Nat.le_add_right m 2) b)
        (Fin.castLE (Nat.le_add_right m 2) c))⁻¹ ∈ pureSeries (m + 2) 2 ∧
      ∀ (φ : Fin m → ℤ) (X : BraidGroup m),
        closureClass (inclusion (Nat.le_add_right m 2) X * A) (Fin.snoc (Fin.snoc φ 0) 0) =
            closureClass X φ ∧
          closureClass (inclusion (Nat.le_add_right m 2) X * A * x')
              (Fin.snoc (Fin.snoc φ 0) 0) = closureClass (X * x) φ := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 :=
    ⟨m - 2, by have := a₁.isLt; have := a₂.isLt; have := Fin.val_ne_of_ne ha; omega⟩
  set p₁ := (Fin.last k).castSucc with hp₁
  set p₂ := Fin.last (k + 1)
  set τ := Equiv.swap p₁ a₁
  obtain ⟨g, -, hg⟩ := exists_upper_toPerm_eq (d := 0) (Equiv.swap (τ p₂) a₂ * τ) (by simp)
  have hg₁ : toPerm g p₁ = a₁ := by
    rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ?_ ha]
    rw [← Equiv.swap_apply_left p₁ a₁]
    exact τ.injective.ne (Fin.castSucc_ne_last _)
  have hg₂ : toPerm g p₂ = a₂ := by rw [hg, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  have hpre : ∀ x : Fin (k + 2), x ≠ a₁ → x ≠ a₂ →
      ∃ y : Fin k, toPerm g y.castSucc.castSucc = x := fun x h₁ h₂ => by
    obtain ⟨y, rfl⟩ := (toPerm g).surjective x
    induction y using Fin.lastCases with
    | last => exact absurd hg₂ h₂
    | cast y =>
      induction y using Fin.lastCases with
      | last => exact absurd hg₁ h₁
      | cast y => exact ⟨y, rfl⟩
  obtain ⟨b', rfl⟩ := hpre b hb₁.symm hb₂.symm
  obtain ⟨c', rfl⟩ := hpre c hc₁.symm hc₂.symm
  have hbc' : b' ≠ c' := fun e => hbc (by rw [e])
  set w : FreeGroup (Fin k) := ⁅FreeGroup.of c', FreeGroup.of b'⁆
  have hw : w ∈ commutator (FreeGroup (Fin k)) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  set I := inclusion (Nat.le_add_right (k + 2) 2) with hI
  set s := natGen (k + 4) k with hs
  set t := natGen (k + 4) (k + 1) with ht
  set r := natGen (k + 4) (k + 2) with hr
  set G := I g with hG
  set W := outerLoop (k + 2) (FreeGroup.map (fun i => i.castSucc.castSucc) w) with hW
  have hII : ∀ y, inclusion (k + 3).le_succ (inclusion (k + 2).le_succ y) = I y := fun y =>
    inclusion_inclusion _ _ y
  have hGl : toPerm G (Fin.last (k + 3)) = Fin.last (k + 3) ∧
      toPerm G (Fin.last (k + 2)).castSucc = (Fin.last (k + 2)).castSucc := by
    rw [hG, ← hII, toPerm_inclusion_last, toPerm_inclusion_castSucc, toPerm_inclusion_last]
    exact ⟨rfl, rfl⟩
  have hGc : ∀ y, toPerm G y.castSucc.castSucc = (toPerm g y).castSucc.castSucc := fun y => by
    rw [hG, ← hII, toPerm_inclusion_castSucc, toPerm_inclusion_castSucc]
  have hp : (pureBraidGroup (k + 4)).Normal := MonoidHom.normal_ker _
  refine ⟨G * ((r ^ 2)⁻¹ * t ^ 2 * (s * t ^ 2 * s⁻¹)) * G⁻¹, g * pairLoop k w * g⁻¹,
    G * W * G⁻¹, ?_, ?_, ?_, fun φ X => ?_⟩
  · let u : pureBraidGroup (k + 4) := ⟨G * r ^ 2 * G⁻¹, hp.conj_mem _ (by
      rw [hr, natGen_of_lt (show k + 2 < k + 4 - 1 by omega)]; exact toPerm_sq _) G⟩
    let v : pureBraidGroup (k + 4) := ⟨G * t ^ 2 * G⁻¹, hp.conj_mem _ (by
      rw [ht, natGen_of_lt (show k + 1 < k + 4 - 1 by omega)]; exact toPerm_sq _) G⟩
    let v' : pureBraidGroup (k + 4) := ⟨G * s * t ^ 2 * (G * s)⁻¹, hp.conj_mem _ (by
      rw [ht, natGen_of_lt (show k + 1 < k + 4 - 1 by omega)]; exact toPerm_sq _) (G * s)⟩
    have hu : IsBand (Fin.last (k + 2)).castSucc (Fin.last (k + 3)) u := by
      refine ⟨G, ⟨k + 2, by omega⟩, Subtype.ext ?_, ?_⟩
      · simp only [u, hr, natGen_of_lt (show k + 2 < k + 4 - 1 by omega)]; rfl
      · rw [show left (n := k + 4) ⟨k + 2, by omega⟩ = (Fin.last (k + 2)).castSucc from Fin.ext rfl,
          show right (n := k + 4) ⟨k + 2, by omega⟩ = Fin.last (k + 3) from Fin.ext rfl,
          hGl.1, hGl.2]
    have hv : IsBand (Fin.castLE (Nat.le_add_right (k + 2) 2) a₂) (Fin.last (k + 2)).castSucc
        v := by
      refine ⟨G, ⟨k + 1, by omega⟩, Subtype.ext ?_, ?_⟩
      · simp only [v, ht, natGen_of_lt (show k + 1 < k + 4 - 1 by omega)]; rfl
      · rw [show left (n := k + 4) ⟨k + 1, by omega⟩ = p₂.castSucc.castSucc from Fin.ext rfl,
          show right (n := k + 4) ⟨k + 1, by omega⟩ = (Fin.last (k + 2)).castSucc from Fin.ext rfl,
          hGc, hg₂, hGl.2]
        rfl
    have hv' : IsBand (Fin.castLE (Nat.le_add_right (k + 2) 2) a₁) (Fin.last (k + 2)).castSucc
        v' := by
      refine ⟨G * s, ⟨k + 1, by omega⟩, Subtype.ext ?_, ?_⟩
      · simp only [v', ht, natGen_of_lt (show k + 1 < k + 4 - 1 by omega)]; rfl
      · have hsl : toPerm s (left (n := k + 4) ⟨k + 1, by omega⟩) = p₁.castSucc.castSucc := by
          rw [hs, natGen_of_lt (show k < k + 4 - 1 by omega), toPerm_σ,
            show left (n := k + 4) ⟨k + 1, by omega⟩ = right ⟨k, by omega⟩ from Fin.ext rfl,
            Equiv.swap_apply_right]
          rfl
        have hsr : toPerm s (right (n := k + 4) ⟨k + 1, by omega⟩) =
            (Fin.last (k + 2)).castSucc := by
          rw [hs, natGen_of_lt (show k < k + 4 - 1 by omega), toPerm_σ,
            Equiv.swap_apply_of_ne_of_ne (by simp [left, right, Fin.ext_iff]; omega)
              (by simp [right, Fin.ext_iff])]
          rfl
        rw [map_mul, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hsl, hsr, hGc, hg₁, hGl.2]
        rfl
    have := coe_mul_inv_mem_pureSeries_one (x := u⁻¹ * v * v')
      (y := chosenBand (Fin.castLE (Nat.le_add_right (k + 2) 2) a₁) (Fin.last (k + 2)).castSucc *
        chosenBand (Fin.castLE (Nat.le_add_right (k + 2) 2) a₂) (Fin.last (k + 2)).castSucc *
        (chosenBand (Fin.last (k + 2)).castSucc (Fin.last (k + 3)))⁻¹) (by
        rw [map_mul, map_mul, map_mul, map_mul, map_inv, map_inv,
          abelianization_of_isBand hu (isBand_chosenBand hu.ne),
          abelianization_of_isBand hv (isBand_chosenBand hv.ne),
          abelianization_of_isBand hv' (isBand_chosenBand hv'.ne)]
        ac_rfl)
    simpa [u, v, v', mul_assoc] using this
  · let L : Fin k → pureBraidGroup (k + 2) := fun i =>
      pureInclusion (k + 1) (pureLoop k (FreeGroup.of i))
    let W' : Fin k → pureBraidGroup (k + 2) := fun i => pureLoop (k + 1) (FreeGroup.of i.castSucc)
    have hL : ∀ i, IsBand i.castSucc.castSucc p₁ (L i) := fun i =>
      (isBand_pureLoop_of i).pureInclusion
    have hW' : ∀ i, IsBand i.castSucc.castSucc p₂ (W' i) := fun i => isBand_pureLoop_of _
    have hne : ∀ i : Fin k, i.castSucc.castSucc ≠ p₁ ∧ i.castSucc.castSucc ≠ p₂ := fun i =>
      ⟨(Fin.castSucc_injective _).ne (Fin.castSucc_ne_last i), Fin.castSucc_ne_last _⟩
    have hcb : c'.castSucc.castSucc ≠ b'.castSucc.castSucc := by simpa using hbc'.symm
    have h₁ := coe_mem_pureSeries (commutatorElement_mul_mul_congr (a := L c') (b := W' c')
      (c := L b') (d := W' b')
      ((hL c').commutatorElement_mem_of_disjoint (hW' b') hcb (hne c').2 (hne b').1.symm
        (Fin.castSucc_ne_last _))
      ((hW' c').commutatorElement_mem_of_disjoint (hL b') hcb (hne c').1 (hne b').2.symm
        (Fin.castSucc_ne_last _).symm))
    have e : pairLoop k w = ((⁅L c' * W' c', L b' * W' b'⁆ : pureBraidGroup (k + 2)) :
        BraidGroup (k + 2)) := by
      simp [w, L, W', pairLoop_of, commutatorElement_def, coe_pureInclusion, coe_pureLoop]
    have h₂ : ((⁅L c', L b'⁆ : pureBraidGroup (k + 2)) : BraidGroup (k + 2)) *
        (tripleBox p₁ b'.castSucc.castSucc c'.castSucc.castSucc)⁻¹ ∈ pureSeries (k + 2) 2 := by
      have hin : ∀ {x : BraidGroup (k + 1)}, x ∈ pureSeries (k + 1) 2 →
          inclusion (k + 1).le_succ x ∈ pureSeries (k + 2) 2 := fun {x} hx => by
        lift x to pureBraidGroup (k + 1) using pureSeries_le_pure _ _ hx
        rw [← coe_pureInclusion]
        exact coe_mem_pureSeries
          ((Subgroup.map_lowerCentralSeries _ (pureInclusion (k + 1)) 2).le.trans
          (Subgroup.lowerCentralSeries_mono 2 le_top)
          (Subgroup.mem_map_of_mem _ (coe_mem_pureSeries_iff.1 hx)))
      have := mul_mem (hin (lift_lastLoop_commutator_mul_inv_mem hbc'))
        (inclusion_succ_tripleBox_mul_inv_mem (Fin.castSucc_ne_last b').symm
          ((Fin.castSucc_injective k).ne hbc'))
      simpa [L, coe_pureInclusion, coe_pureLoop, commutatorElement_def, hp₁, mul_assoc] using this
    have h₃ : ((⁅W' c', W' b'⁆ : pureBraidGroup (k + 2)) : BraidGroup (k + 2)) *
        (tripleBox p₂ b'.castSucc.castSucc c'.castSucc.castSucc)⁻¹ ∈ pureSeries (k + 2) 2 := by
      simpa [W', coe_pureLoop, commutatorElement_def] using
        lift_lastLoop_commutator_mul_inv_mem ((Fin.castSucc_injective k).ne hbc')
    have h₄ : pairLoop k w * (tripleBox p₁ b'.castSucc.castSucc c'.castSucc.castSucc *
        tripleBox p₂ b'.castSucc.castSucc c'.castSucc.castSucc)⁻¹ ∈ pureSeries (k + 2) 2 := by
      have := mul_mem h₁ (mul_mem ((normal_pureSeries (k + 2) 2).conj_mem _ h₃
        ((⁅L c', L b'⁆ : pureBraidGroup (k + 2)) : BraidGroup (k + 2))) h₂)
      rw [e]
      convert this using 1
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]
      group
    have hbc'' : b'.castSucc.castSucc ≠ c'.castSucc.castSucc := hcb.symm
    have e₁ := conj_tripleBox_mul_inv_mem (hne b').1.symm hbc'' g
    have e₂ := conj_tripleBox_mul_inv_mem (hne b').2.symm hbc'' g
    rw [hg₁] at e₁
    rw [hg₂] at e₂
    have := mul_mem ((normal_pureSeries (k + 2) 2).conj_mem _ h₄ g)
      (mul_mem ((normal_pureSeries (k + 2) 2).conj_mem _ e₂
        (g * tripleBox p₁ b'.castSucc.castSucc c'.castSucc.castSucc * g⁻¹)) e₁)
    simpa [mul_assoc] using this
  · have := mul_mem ((normal_pureSeries (k + 4) 2).conj_mem _
      (lift_lastLoop_commutator_mul_inv_mem (n := k + 3)
        (b := b'.castSucc.castSucc.castSucc) (c := c'.castSucc.castSucc.castSucc)
        (by simpa using hbc')) G)
      (conj_tripleBox_mul_inv_mem (Fin.castSucc_ne_last _).symm
        ((Fin.castSucc_injective _).ne ((Fin.castSucc_injective _).ne
          ((Fin.castSucc_injective _).ne ((Fin.castSucc_injective _).ne hbc')))) G)
    rw [hGl.1, hGc, hGc] at this
    have e : W = FreeGroup.lift (lastLoop (k + 3))
        ⁅FreeGroup.of c'.castSucc.castSucc.castSucc,
          FreeGroup.of b'.castSucc.castSucc.castSucc⁆ := by
      simp [hW, w, outerLoop_eq_lift]
    have e' : ∀ y : Fin (k + 2), Fin.castLE (Nat.le_add_right (k + 2) 2) y =
        y.castSucc.castSucc := fun _ => rfl
    rw [e, e', e']
    simpa [mul_assoc] using this
  · have hperm : (Fin.snoc (Fin.snoc φ 0) 0 : Fin (k + 4) → ℤ) ∘ toPerm G =
        Fin.snoc (Fin.snoc (φ ∘ toPerm g) 0) 0 := by
      rw [hG, ← hII, snoc_comp_toPerm_inclusion, snoc_comp_toPerm_inclusion]
    constructor
    · rw [← closureClass_conj _ G, ← closureClass_conj X g φ, hperm]
      have h1 := closureClass_ringPair (g⁻¹ * X * g)
        (one_mem (commutator (FreeGroup (Fin k)))) (φ ∘ toPerm g)
      rw [map_one, map_one, map_one, mul_one, mul_one, hII, ← hs, ← ht, ← hr] at h1
      rw [← h1]
      congr 1
      simp [hG, hI, mul_assoc]
    · rw [← closureClass_conj _ G, ← closureClass_conj (X * _) g φ, hperm,
        show g⁻¹ * (X * (g * pairLoop k w * g⁻¹)) * g = g⁻¹ * X * g * pairLoop k w by group,
        ← closureClass_ringPair _ hw, hII, ← hs, ← ht, ← hr, ← hW]
      congr 1
      simp [hG, hI, mul_assoc]

end Canon.BraidGroup
