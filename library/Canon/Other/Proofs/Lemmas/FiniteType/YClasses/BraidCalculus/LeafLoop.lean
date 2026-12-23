import Canon.Other.Proofs.Lemmas.FiniteType.YClasses.BraidCalculus.BandSlide

/-!
# The crossings of a leaf with free strands

A strand `t` clasped with a meridian that carries a deep pure braid is a leaf. Its loop around
the strands that the deep braid avoids counts up to units only through its exponent sums: the slide
of such a strand over the meridian lets the leaf loop around it be moved about the closure, so the
commutators of two such loops cost units.

## Main results

* `Canon.BraidGroup.SurgeryValuation.Negligible.val_leafLoop_congr`: only the exponent sums count.
-/

noncomputable section

open scoped commutatorElement

namespace Canon.BraidGroup

namespace SurgeryValuation

variable {K : ℕ} {Q : Type*} [CommMonoidWithZero Q] {V : SurgeryValuation K Q} {k m n r : ℕ}

/-- The value of `X` with a meridian at its last strand and the braid `c` after it. -/
private def leafVal (V : SurgeryValuation K Q) (c : BraidGroup (n + 2)) (φ : Fin (n + 2) → ℤ)
    (X : BraidGroup (n + 1)) : Q :=
  V.val (inclusion (n + 1).le_succ X * natGen (n + 2) n ^ 2 * c) φ

/-- A braid of the strands before the leaf that keeps the positions of `c` conjugates. -/
private theorem leafVal_conj (hV : V.Negligible (k + 1)) (g : BraidGroup n)
    {c : BraidGroup (n + 2)}
    (hc : (inclusion (show n ≤ n + 2 by omega) g)⁻¹ * c *
      inclusion (show n ≤ n + 2 by omega) g * c⁻¹ ∈
      (pureBraidGroup (n + 2)).lowerCentralSeries (k + 1))
    (X : BraidGroup (n + 1)) (φ : Fin (n + 2) → ℤ) :
    Associated (leafVal V c φ ((inclusion n.le_succ g)⁻¹ * X * inclusion n.le_succ g))
      (leafVal V c (φ ∘ toPerm (inclusion (show n ≤ n + 2 by omega) g)⁻¹) X) := by
  set G := inclusion (show n ≤ n + 2 by omega) g
  have hGs : Commute G (natGen (n + 2) n ^ 2) :=
    (inclusion_commute_natGen _ le_rfl g).pow_right 2
  set M := inclusion (n + 1).le_succ X
  set P := natGen (n + 2) n ^ 2
  refine Associated.trans ?_ (Associated.of_eq (V.val_conj (M * P * c) G (φ ∘ toPerm G⁻¹)))
  have hφ : φ ∘ toPerm G⁻¹ ∘ toPerm G = φ := by
    funext p
    simp
  have e : G⁻¹ * (M * P * c) * G = G⁻¹ * M * G * P * (G⁻¹ * c * G) := by
    calc G⁻¹ * (M * P * c) * G = G⁻¹ * M * (P * G) * (G⁻¹ * c * G) := by group
      _ = _ := by rw [← hGs.eq]; group
  rw [e, Function.comp_assoc, hφ, leafVal, map_mul, map_mul, map_inv, inclusion_inclusion]
  simpa using (hV.congr (G⁻¹ * M * G * P) 1 hc φ).symm

/-- A pure braid of the strands before the leaf conjugates. -/
private theorem leafVal_conj_pure (hV : V.Negligible (k + 1)) {g : BraidGroup n}
    (hg : toPerm g = 1) {c : BraidGroup (n + 2)}
    (hc : c ∈ (pureBraidGroup (n + 2)).lowerCentralSeries k) (X : BraidGroup (n + 1))
    (φ : Fin (n + 2) → ℤ) :
    Associated (leafVal V c φ ((inclusion n.le_succ g)⁻¹ * X * inclusion n.le_succ g))
      (leafVal V c φ X) := by
  have hG : toPerm (inclusion (show n ≤ n + 2 by omega) g) = 1 := toPerm_inclusion _ g hg
  have h := conj_mul_inv_mem_lowerCentralSeries (inv_mem (MonoidHom.mem_ker.2 hG)) hc
  rw [inv_inv] at h
  simpa [map_inv, hG] using leafVal_conj hV g h X φ

/-- The positions of `c`: the marked strands and the meridian. -/
private def IsOuter (r n : ℕ) (S : Finset (Fin (n + 2))) : Prop :=
  ∀ p ∈ S, (p : ℕ) < r ∨ p = Fin.last (n + 1)

/-- A crossing of two free strands before the leaf conjugates, the numbers following. -/
private theorem leafVal_conj_natGen (hV : V.Negligible (k + 1)) {S : Finset (Fin (n + 2))}
    (hS : IsOuter r n S) {c : BraidGroup (n + 2)} (hc : c ∈ supported k S) {i : ℕ} (hri : r ≤ i)
    (hi : i + 1 < n) (X : BraidGroup (n + 1)) (φ : Fin (n + 2) → ℤ) :
    Associated (leafVal V c φ ((natGen (n + 1) i)⁻¹ * X * natGen (n + 1) i))
      (leafVal V c (φ ∘ toPerm (natGen (n + 2) i)⁻¹) X) := by
  have e₁ : inclusion n.le_succ (natGen n i) = natGen (n + 1) i := inclusion_natGen _ (by omega)
  have e₂ : inclusion (show n ≤ n + 2 by omega) (natGen n i) = natGen (n + 2) i :=
    inclusion_natGen _ (by omega)
  have h := conj_mul_inv_mem_of_mem_supported (g := (natGen (n + 2) i)⁻¹) (fun p hp => by
    rw [map_inv, natGen_of_lt (show i < n + 2 - 1 by omega), toPerm_σ, Equiv.swap_inv]
    refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;>
      rcases hS p hp with hp | rfl <;> simp [Fin.ext_iff, left, right] <;> omega) hc
  rw [inv_inv, ← e₂] at h
  simpa [e₁, e₂] using leafVal_conj hV (natGen n i) h X φ

/-- The strand before the leaf slides over the meridian. -/
private theorem exists_leafVal_band (hV : V.Negligible (k + 1)) {S : Finset (Fin (m + 3))}
    (hrm : r ≤ m) (hS : IsOuter r (m + 1) S) {c : BraidGroup (m + 3)} (hc : c ∈ supported k S)
    (φ : Fin (m + 3) → ℤ) (hu : k = 0 ∨ φ (Fin.last (m + 2)) = 0) :
    ∃ D ∈ (pureBraidGroup (m + 3)).lowerCentralSeries k, ∀ X ∈ pureBraidGroup (m + 2),
      Associated (leafVal V c φ X) (leafVal V D (bandFraming φ) (X * natGen (m + 2) m ^ 2)) ∧
        Associated (leafVal V c φ X)
          (leafVal V D (bandFraming φ) (natGen (m + 2) m ^ 2 * X)) := by
  obtain ⟨D, hD, h⟩ := hV.exists_band (fun p hp => by
    rcases hS p hp with hp | rfl <;> constructor <;> simp <;> omega) hc φ hu
  refine ⟨D, hD, fun X hX => ⟨?_, ?_⟩⟩
  · simpa [leafVal, inclusion_natGen (m + 2).le_succ (show m < m + 2 - 1 by omega)] using (h X hX).1
  · refine (h X hX).2.trans ?_
    set a := natGen (m + 3) m ^ 2
    have ha : toPerm a = 1 := toPerm_natGen_sq _ _
    have h₁ := (hV.comm (inclusion (m + 2).le_succ X * natGen (m + 3) (m + 1) ^ 2) 1 hD
      (MonoidHom.mem_ker.2 ha) (bandFraming φ)).symm
    rw [mul_one, mul_one, V.val_mul_comm_pure ha] at h₁
    simpa [leafVal, inclusion_natGen (m + 2).le_succ (show m < m + 2 - 1 by omega), a,
      mul_assoc] using h₁

section Subgroups

variable (V) (k r : ℕ) (c : BraidGroup (n + 2))

/-- The pure braids that may be dropped. -/
private def leafKernel : Subgroup (BraidGroup (n + 1)) where
  carrier := {x | toPerm x = 1 ∧ ∀ φ : Fin (n + 2) → ℤ, k = 0 ∨ φ (Fin.last (n + 1)) = 0 →
    ∀ X, toPerm X = 1 → Associated (leafVal V c φ (X * x)) (leafVal V c φ X)}
  one_mem' := ⟨map_one _, fun φ _ X _ => by rw [mul_one]⟩
  mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, hx.1, hy.1, one_mul], fun φ hφ X hX => by
    rw [← mul_assoc]
    exact (hy.2 φ hφ _ (by rw [map_mul, hX, hx.1, one_mul])).trans (hx.2 φ hφ X hX)⟩
  inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], fun φ hφ X hX => by
    simpa using (hx.2 φ hφ (X * x⁻¹) (by rw [map_mul, map_inv, hX, hx.1, inv_one, one_mul])).symm⟩

/-- The pure braids that may conjugate. -/
private def leafStabiliser : Subgroup (BraidGroup (n + 1)) where
  carrier := {a | toPerm a = 1 ∧ ∀ φ : Fin (n + 2) → ℤ, k = 0 ∨ φ (Fin.last (n + 1)) = 0 →
    ∀ X, toPerm X = 1 → Associated (leafVal V c φ (a * X * a⁻¹)) (leafVal V c φ X)}
  one_mem' := ⟨map_one _, fun φ _ X _ => by simp⟩
  mul_mem' := fun {x y} hx hy => ⟨by rw [map_mul, hx.1, hy.1, one_mul], fun φ hφ X hX => by
    have h := hx.2 φ hφ (y * X * y⁻¹) (by simp [hy.1, hX])
    simpa [mul_assoc] using h.trans (hy.2 φ hφ X hX)⟩
  inv_mem' := fun {x} hx => ⟨by rw [map_inv, hx.1, inv_one], fun φ hφ X hX => by
    have h := hx.2 φ hφ (x⁻¹ * X * x) (by simp [hx.1, hX])
    simpa [mul_assoc] using h.symm⟩

end Subgroups

variable {c : BraidGroup (n + 2)}

/-- What may conjugate normalises what may be dropped. -/
private theorem conj_mem_leafKernel {a x : BraidGroup (n + 1)}
    (ha : a ∈ leafStabiliser V k c) (hx : x ∈ leafKernel V k c) :
    a * x * a⁻¹ ∈ leafKernel V k c := by
  refine ⟨by simp [ha.1, hx.1], fun φ hφ X hX => ?_⟩
  have h₁ := ha.2 φ hφ (a⁻¹ * X * a * x) (by simp [ha.1, hX, hx.1])
  rw [show a * (a⁻¹ * X * a * x) * a⁻¹ = X * (a * x * a⁻¹) by group] at h₁
  have h₂ := ha.2 φ hφ (a⁻¹ * X * a) (by simp [ha.1, hX])
  rw [show a * (a⁻¹ * X * a) * a⁻¹ = X by group] at h₂
  exact (h₁.trans (hx.2 φ hφ _ (by simp [ha.1, hX]))).trans h₂.symm

/-- The crossings of the free strands normalise both subgroups. -/
private theorem natGen_conj_mem (hV : V.Negligible (k + 1)) {S : Finset (Fin (n + 2))}
    (hS : IsOuter r n S) (hc : c ∈ supported k S) {i : ℕ} (hri : r ≤ i) (hi : i + 1 < n) :
    (∀ x ∈ leafKernel V k c,
        (natGen (n + 1) i)⁻¹ * x * natGen (n + 1) i ∈ leafKernel V k c) ∧
      ∀ x ∈ leafStabiliser V k c,
        (natGen (n + 1) i)⁻¹ * x * natGen (n + 1) i ∈ leafStabiliser V k c := by
  set s := natGen (n + 1) i
  have hφ' : ∀ φ : Fin (n + 2) → ℤ, k = 0 ∨ φ (Fin.last (n + 1)) = 0 →
      k = 0 ∨ (φ ∘ toPerm (natGen (n + 2) i)⁻¹) (Fin.last (n + 1)) = 0 := fun φ hφ => by
    rw [Function.comp_apply, map_inv, natGen_of_lt (show i < n + 2 - 1 by omega), toPerm_σ,
      Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff, left]; omega)
        (by simp [Fin.ext_iff, right]; omega)]
    exact hφ
  refine ⟨fun x hx => ⟨by simp [hx.1], fun φ hφ X hX => ?_⟩,
    fun x hx => ⟨by simp [hx.1], fun φ hφ X hX => ?_⟩⟩
  · have h₁ := leafVal_conj_natGen hV hS hc hri hi (s * X * s⁻¹ * x) φ
    rw [show s⁻¹ * (s * X * s⁻¹ * x) * s = X * (s⁻¹ * x * s) by group] at h₁
    have h₂ := leafVal_conj_natGen hV hS hc hri hi (s * X * s⁻¹) φ
    rw [show s⁻¹ * (s * X * s⁻¹) * s = X by group] at h₂
    exact (h₁.trans (hx.2 _ (hφ' φ hφ) _ (by simp [hX]))).trans h₂.symm
  · have h₁ := leafVal_conj_natGen hV hS hc hri hi (x * (s * X * s⁻¹) * x⁻¹) φ
    rw [show s⁻¹ * (x * (s * X * s⁻¹) * x⁻¹) * s = s⁻¹ * x * s * X * (s⁻¹ * x * s)⁻¹ by
      group] at h₁
    have h₂ := leafVal_conj_natGen hV hS hc hri hi (s * X * s⁻¹) φ
    rw [show s⁻¹ * (s * X * s⁻¹) * s = X by group] at h₂
    exact (h₁.trans (hx.2 _ (hφ' φ hφ) _ (by simp [hX]))).trans h₂.symm

/-- The loop around the last free strand conjugates, and its commutators with the pure braids of
the other strands may be dropped. -/
private theorem lastLoop_last_mem (hV : V.Negligible (k + 1)) {S : Finset (Fin (m + 3))}
    (hrm : r ≤ m) (hS : IsOuter r (m + 1) S) {c : BraidGroup (m + 3)} (hc : c ∈ supported k S) :
    natGen (m + 2) m ^ 2 ∈ leafStabiliser V k c ∧
      ∀ g : BraidGroup (m + 1), toPerm g = 1 →
        inclusion (m + 1).le_succ g * natGen (m + 2) m ^ 2 * (inclusion (m + 1).le_succ g)⁻¹ *
          (natGen (m + 2) m ^ 2)⁻¹ ∈ leafKernel V k c := by
  set A := natGen (m + 2) m ^ 2
  have hA : toPerm A = 1 := toPerm_natGen_sq _ _
  have hck := supported_le k S hc
  refine ⟨⟨hA, fun φ hφ X hX => ?_⟩, fun g hg => ?_⟩
  · obtain ⟨D, -, h⟩ := exists_leafVal_band hV hrm hS hc φ hφ
    have h₁ := (h _ (MonoidHom.mem_ker.2 (show toPerm (A * X * A⁻¹) = 1 by simp [hA, hX]))).1
    rw [inv_mul_cancel_right] at h₁
    exact h₁.trans (h X (MonoidHom.mem_ker.2 hX)).2.symm
  · set e := inclusion (m + 1).le_succ g
    have he : toPerm e = 1 := toPerm_inclusion _ g hg
    refine ⟨by simp [hA, he], fun φ hφ X hX => ?_⟩
    obtain ⟨D, hD, h⟩ := exists_leafVal_band hV hrm hS hc φ hφ
    have h₁ := (h _ (MonoidHom.mem_ker.2
      (show toPerm (X * (e * A * e⁻¹ * A⁻¹)) = 1 by simp [hA, he, hX]))).1
    rw [show X * (e * A * e⁻¹ * A⁻¹) * A = X * e * A * e⁻¹ by group] at h₁
    refine (h₁.trans ?_).trans (leafVal_conj_pure hV hg hck X φ)
    refine (leafVal_conj_pure hV hg hD (X * e * A * e⁻¹) _).symm.trans ?_
    rw [show e⁻¹ * (X * e * A * e⁻¹) * e = e⁻¹ * X * e * A by group]
    exact (h _ (MonoidHom.mem_ker.2 (show toPerm (e⁻¹ * X * e) = 1 by simp [he, hX]))).1.symm

/-- A loop around two strands that the crossing `i` leaves alone is left alone. -/
private theorem commute_natGen_lastLoop {i : ℕ} (hi : i + 1 < n) {d : Fin n}
    (h₁ : (d : ℕ) ≠ i) (h₂ : (d : ℕ) ≠ i + 1) :
    Commute (natGen (n + 1) i) (lastLoop n d) := by
  have e := lastLoop_conj n ⟨i, by omega⟩ d
  rw [artinImageInv_of_ne _ (fun e => h₁ (congrArg Fin.val e))
    (fun e => h₂ (congrArg Fin.val e)), FreeGroup.lift_apply_of] at e
  exact mul_inv_eq_iff_eq_mul.1 e

/-- The loops around the free strands conjugate. -/
private theorem lastLoop_mem_leafStabiliser (hV : V.Negligible (k + 1)) {S : Finset (Fin (m + 3))}
    (hrm : r ≤ m) (hS : IsOuter r (m + 1) S) {c : BraidGroup (m + 3)} (hc : c ∈ supported k S)
    (b : Fin (m + 1)) (hb : r ≤ (b : ℕ)) : lastLoop (m + 1) b ∈ leafStabiliser V k c := by
  induction b using Fin.reverseInduction with
  | last =>
    rw [lastLoop_of_succ_eq (by simp), Fin.val_last]
    exact (lastLoop_last_mem hV hrm hS hc).1
  | cast b ih =>
    rw [lastLoop_eq_conj_succ (show (b.castSucc : ℕ) + 1 < m + 1 by simp)]
    simpa [Fin.succ] using
      (natGen_conj_mem hV hS hc (i := b) hb (by omega)).2 _ (ih (by simp at hb ⊢; omega))

/-- The commutator of two loops around free strands may be dropped. -/
private theorem commutator_lastLoop_mem (hV : V.Negligible (k + 1)) {S : Finset (Fin (m + 3))}
    (hrm : r ≤ m) (hS : IsOuter r (m + 1) S) {c : BraidGroup (m + 3)} (hc : c ∈ supported k S)
    (b a : Fin (m + 1)) (ha : r ≤ (a : ℕ)) (hab : (a : ℕ) < b) :
    ⁅lastLoop (m + 1) a, lastLoop (m + 1) b⁆ ∈ leafKernel V k c := by
  have hconj : ∀ t x y : BraidGroup (m + 2), t⁻¹ * ⁅x, y⁆ * t = ⁅t⁻¹ * x * t, t⁻¹ * y * t⁆ :=
    fun t x y => by simp only [commutatorElement_def]; group
  induction b using Fin.reverseInduction generalizing a with
  | last =>
    induction a using Fin.reverseInduction with
    | last => simp at hab
    | cast a ih =>
      set t := natGen (m + 2) a with ht
      set x := lastLoop (m + 1) a.castSucc with hx
      set y := lastLoop (m + 1) a.succ with hy
      have hxy : x = t⁻¹ * y * t := by
        rw [hx, lastLoop_eq_conj_succ (show (a.castSucc : ℕ) + 1 < m + 1 by simp)]
        simp [y, t, Fin.succ]
      rcases eq_or_ne a.succ (Fin.last m) with he | he
      · have hm : (a : ℕ) + 1 = m := by simpa [Fin.ext_iff] using he
        rw [← he, ← hy]
        have hy' : y = natGen (m + 2) m ^ 2 := by
          rw [hy, he, lastLoop_of_succ_eq (by simp), Fin.val_last]
        have hty : t * y * t⁻¹ = y⁻¹ * x * y := by
          have e := lastLoop_conj (m + 1) ⟨a, by omega⟩ a.succ
          rw [show (a.succ : Fin (m + 1)) = right (⟨a, by omega⟩ : Fin (m + 1 - 1)) from
            Fin.ext (by simp [right]), artinImageInv_right, map_mul, map_mul, map_inv,
            FreeGroup.lift_apply_of, FreeGroup.lift_apply_of] at e
          convert e using 1 <;> simp [x, y, t, left, right, Fin.succ] 
          rfl
        have h := (lastLoop_last_mem hV hrm hS hc).2 (natGen (m + 1) a ^ 2)
          (toPerm_natGen_sq _ _)
        rw [map_pow, inclusion_natGen _ (show (a : ℕ) < m + 1 - 1 by omega), ← hy', ← ht,
          show t ^ 2 * y * (t ^ 2)⁻¹ * y⁻¹ = ⁅y⁻¹, x⁻¹⁆ by
            calc t ^ 2 * y * (t ^ 2)⁻¹ * y⁻¹ = t * (t * y * t⁻¹) * t⁻¹ * y⁻¹ := by
                  simp only [pow_two]; group
              _ = t * (y⁻¹ * x * y) * t⁻¹ * y⁻¹ := by rw [hty]
              _ = (t * y * t⁻¹)⁻¹ * (t * x * t⁻¹) * (t * y * t⁻¹) * y⁻¹ := by group
              _ = (y⁻¹ * x * y)⁻¹ * y * (y⁻¹ * x * y) * y⁻¹ := by rw [hty, hxy]; group
              _ = _ := by rw [commutatorElement_def]; group] at h
        have hK := mul_mem (lastLoop_mem_leafStabiliser hV hrm hS hc a.castSucc ha)
          (lastLoop_mem_leafStabiliser hV hrm hS hc a.succ (by simp at ha ⊢; omega))
        have h' := conj_mem_leafKernel hK h
        rw [← hx, ← hy, show x * y * ⁅y⁻¹, x⁻¹⁆ * (x * y)⁻¹ = ⁅y, x⁆ by
          rw [commutatorElement_def, commutatorElement_def]; group] at h'
        simpa using inv_mem h'
      · have he' : (a : ℕ) + 1 ≠ m := fun e => he (Fin.ext (by simpa using e))
        have h : t⁻¹ * ⁅y, lastLoop (m + 1) (Fin.last m)⁆ * t ∈ leafKernel V k c :=
          (natGen_conj_mem hV hS hc (i := a) ha (by omega)).1 _
            (ih (by simp at ha ⊢; omega) (by simp; omega))
        rwa [hconj, ← hxy, mul_assoc _ (lastLoop (m + 1) (Fin.last m)),
          ← (commute_natGen_lastLoop (by omega) (by simp; omega) (by simp; omega)).eq,
          inv_mul_cancel_left] at h
  | cast b ih =>
    rw [Fin.val_castSucc] at hab
    have h : (natGen (m + 2) b)⁻¹ * ⁅lastLoop (m + 1) a, lastLoop (m + 1) b.succ⁆ *
        natGen (m + 2) b ∈ leafKernel V k c :=
      (natGen_conj_mem hV hS hc (i := b) (by omega) (by omega)).1 _
        (ih a ha (by rw [Fin.val_succ]; omega))
    rwa [hconj, mul_assoc _ (lastLoop (m + 1) a),
      ← (commute_natGen_lastLoop (by omega) (Nat.ne_of_lt hab) (by omega)).eq,
      inv_mul_cancel_left,
      show (natGen (m + 2) b)⁻¹ * lastLoop (m + 1) b.succ * natGen (m + 2) b =
          lastLoop (m + 1) b.castSucc by
        rw [lastLoop_eq_conj_succ (k := b.castSucc) (show (b.castSucc : ℕ) + 1 < m + 1 by simp)]
        simp [Fin.succ]] at h

/-- Only the exponent sums of the loop of a leaf around strands that the deep braid of its
meridian avoids count, up to units. -/
theorem Negligible.val_leafLoop_congr (hV : V.Negligible (k + 1)) {r s : ℕ}
    {W : BraidGroup (r + s)} (hW : W ∈ pureBraidGroup (r + s)) {y y' : FreeGroup (Fin s)}
    (hy : Abelianization.of y = Abelianization.of y') {S : Finset (Fin (r + s + 2))}
    (hS : ∀ p ∈ S, (p : ℕ) < r ∨ p = Fin.last (r + s + 1)) {c : BraidGroup (r + s + 2)}
    (hc : c ∈ supported k S) (φ : Fin (r + s + 2) → ℤ)
    (hu : k = 0 ∨ φ (Fin.last (r + s + 1)) = 0) :
    Associated
      (V.val (inclusion (r + s + 1).le_succ (inclusion (r + s).le_succ W *
          FreeGroup.lift (lastLoop (r + s)) (FreeGroup.map (Fin.natAdd r) y)) *
        natGen (r + s + 2) (r + s) ^ 2 * c) φ)
      (V.val (inclusion (r + s + 1).le_succ (inclusion (r + s).le_succ W *
          FreeGroup.lift (lastLoop (r + s)) (FreeGroup.map (Fin.natAdd r) y')) *
        natGen (r + s + 2) (r + s) ^ 2 * c) φ) := by
  rcases s with _ | s
  · rw [Subsingleton.elim y y']
  have hrm : r ≤ r + s := Nat.le_add_right r s
  let L : FreeGroup (Fin (s + 1)) →* BraidGroup (r + (s + 1) + 1) :=
    (FreeGroup.lift (lastLoop (r + (s + 1)))).comp (FreeGroup.map (Fin.natAdd r))
  let H := (leafKernel V k c).comap L
  have hL : ∀ b, L (FreeGroup.of b) = lastLoop (r + (s + 1)) (Fin.natAdd r b) := fun b => by
    simp [L]
  have hK : ∀ z, L z ∈ leafStabiliser V k c := fun z => by
    induction z using FreeGroup.induction_on with
    | C1 => rw [map_one]; exact one_mem _
    | of b =>
      rw [hL]
      exact lastLoop_mem_leafStabiliser hV hrm hS hc (Fin.natAdd r b) (by simp)
    | inv_of b ih => rw [map_inv]; exact inv_mem ih
    | mul a b ha hb => rw [map_mul]; exact mul_mem ha hb
  have : H.Normal := ⟨fun z hz g => by
    simpa [H] using conj_mem_leafKernel (hK g) hz⟩
  have hgen : ∀ a b : Fin (s + 1), (a : ℕ) < b →
      Commute (QuotientGroup.mk' H (FreeGroup.of a)) (QuotientGroup.mk' H (FreeGroup.of b)) :=
    fun a b h => by
      refine commutatorElement_eq_one_iff_commute.1 ((QuotientGroup.eq_one_iff _).2 ?_)
      change L ⁅FreeGroup.of a, FreeGroup.of b⁆ ∈ leafKernel V k c
      rw [map_commutatorElement, hL, hL]
      exact commutator_lastLoop_mem hV hrm hS hc (Fin.natAdd r b) (Fin.natAdd r a) (by simp)
        (by simpa using h)
  have hcomm : ∀ p q, Commute (QuotientGroup.mk' H p) (QuotientGroup.mk' H q) := fun p q => by
    induction q using FreeGroup.induction_on with
    | C1 => simp
    | of b =>
      induction p using FreeGroup.induction_on with
      | C1 => simp
      | of a =>
        rcases lt_trichotomy a b with h | rfl | h
        · exact hgen a b h
        · exact Commute.refl _
        · exact (hgen b a h).symm
      | inv_of a ih => rw [map_inv]; exact ih.inv_left
      | mul a a' ha ha' => rw [map_mul]; exact ha.mul_left ha'
    | inv_of b ih => rw [map_inv]; exact ih.inv_right
    | mul b b' hb hb' => rw [map_mul]; exact hb.mul_right hb'
  have hle : commutator (FreeGroup (Fin (s + 1))) ≤ H := by
    rw [commutator_def, Subgroup.commutator_le]
    exact fun p _ q _ => (QuotientGroup.eq_one_iff _).1
      ((map_commutatorElement (QuotientGroup.mk' H) p q).trans
        (commutatorElement_eq_one_iff_commute.2 (hcomm p q)))
  have hX : toPerm (inclusion (r + s + 1).le_succ W * L y') = 1 := by
    rw [map_mul, toPerm_inclusion _ W (MonoidHom.mem_ker.1 hW), (hK y').1, one_mul]
  have := (hle (QuotientGroup.eq.1 hy.symm)).2 φ hu _ hX
  simpa [leafVal, L, mul_assoc, ← map_mul] using this

end SurgeryValuation

end Canon.BraidGroup

end
