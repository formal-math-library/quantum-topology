/-
The mirror group of a horizontal chamber is the group of a horizontal vertex.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.Horizontal.Model
import Canon.Lemmas.LowDimensionalTopology.Homeo.Chambers.Horizontal

/-!
# Recognition of horizontal chambers

Let the group of a chamber be that of a base with boundary, with two mirrors over an orientable
and one over a non-orientable base, the subgroup of each the kernel of the orientation character.
Then the mirror group is the group of the horizontal vertex over the base: the reflections become
the reflections of the dihedral part, and the elements over a boundary circle form its end.

## Main results

* `LowDimensionalTopology.MirrorGroup.exists_horizontalEquiv_of_mirrors`.

This file contains auxiliary lemmas only.
-/

open DihedralGroup LowDimensionalTopology.Fibred LowDimensionalTopology.GraphSystems NormalSurfaces.SeifertClass

noncomputable section

namespace LowDimensionalTopology.MirrorGroup

variable {G ι : Type*} [Group G] {H : ι → Subgroup G} {ε : Bool} {g n : ℕ}

/-- The orientation character of an orientable base is trivial. -/
theorem baseChar_eq_one_of_orientable (x : HorizontalBase true g n) : baseChar x = 1 :=
  DFunLike.congr_fun (PresentedGroup.ext (φ := baseChar) (ψ := 1) fun a => by
    rcases a with i | i <;> exact (PresentedGroup.toGroup.of _).trans (by simp [baseSign])) x

/-- There are two letters: two mirrors with the whole group or one with index two. -/
theorem exists_letters_of_horizontal (hg : ε = false → 0 < g) (φ : G ≃* HorizontalBase ε g n)
    (σ : ι ≃ Fin (numMirrors ε)) (hH : ∀ i, H i = (baseChar.comp φ.toMonoidHom).ker) :
    ∃ a b : Letter H, ∀ s, s = a ∨ s = b := by
  have hmk : ∀ {i} {x y : G}, baseChar (φ x) = baseChar (φ y) →
      ((x : G ⧸ H i)) = (y : G ⧸ H i) := fun {i x y} h => QuotientGroup.eq.2 (by
    rw [hH, MonoidHom.mem_ker]
    simp [h])
  cases ε with
  | true =>
    refine ⟨baseLetter H (σ.symm ⟨0, two_pos⟩), baseLetter H (σ.symm ⟨1, one_lt_two⟩), ?_⟩
    rintro ⟨i, q⟩
    induction q using QuotientGroup.induction_on with | _ x => ?_
    have hq : ((x : G ⧸ H i)) = ((1 : G) : G ⧸ H i) :=
      hmk ((baseChar_eq_one_of_orientable _).trans (baseChar_eq_one_of_orientable _).symm)
    rw [hq]
    obtain ⟨⟨k, hk⟩, rfl⟩ := σ.symm.surjective i
    obtain rfl | rfl : k = 0 ∨ k = 1 := by
      change k < 2 at hk
      omega
    · exact Or.inl rfl
    · exact Or.inr rfl
  | false =>
    let t : G := φ.symm (PresentedGroup.of (Sum.inr (⟨0, hg rfl⟩, ())))
    set i₀ := σ.symm ⟨0, one_pos⟩
    refine ⟨baseLetter H i₀, ⟨i₀, (t : G ⧸ H i₀)⟩, ?_⟩
    rintro ⟨i, q⟩
    obtain ⟨⟨k, hk⟩, rfl⟩ := σ.symm.surjective i
    obtain rfl : k = 0 := by
      change k < 1 at hk
      omega
    induction q using QuotientGroup.induction_on with | _ x => ?_
    have ht : baseChar (φ t) = -1 := by
      rw [φ.apply_symm_apply]
      exact PresentedGroup.toGroup.of _
    rcases Int.units_eq_one_or (baseChar (φ x)) with h | h
    · exact Or.inl (congrArg _ (hmk (h.trans (by simp))))
    · exact Or.inr (congrArg _ (hmk (h.trans ht.symm)))

/-- **The mirror group of a horizontal chamber is the group of a horizontal vertex**, with the
parity, the mirrors at the reflections and the elements over a circle at its end. -/
theorem exists_horizontalEquiv_of_mirrors (hg : ε = false → 0 < g)
    (φ : G ≃* HorizontalBase ε g n) (σ : ι ≃ Fin (numMirrors ε))
    (hH : ∀ i, H i = (baseChar.comp φ.toMonoidHom).ker) :
    ∃ e : MirrorGroup H ≃* HorizontalGroup ε g n,
      (∀ a, horizontalParity (e a) = parity H a) ∧
      (∀ i, e (mirror H i) = horizontalMirror (σ i : ℕ)) ∧
      (∀ x, e (incl H x) = SemidirectProduct.inr (φ x)) ∧
      ∀ j a, e a ∈ (horizontalEnd j).range ↔
        toBase H a ∈ Subgroup.zpowers (φ.symm (basePeriph j)) := by
  let f : MirrorGroup H →* HorizontalGroup ε g n :=
    lift (SemidirectProduct.inr.comp φ.toMonoidHom) (fun i => horizontalMirror (σ i : ℕ))
      (fun i => by rw [horizontalMirror, ← map_mul, sr_mul_self, map_one])
      fun i x hx => by
        rw [hH, MonoidHom.mem_ker, MonoidHom.comp_apply] at hx
        rw [MonoidHom.comp_apply, horizontalMirror, commute_iff_eq, ← mul_inv_eq_iff_eq_mul,
          ← map_inv, ← SemidirectProduct.inl_aut, baseAction_apply, hx, pairMap_one]
  have hpar : ∀ a, horizontalParity (f a) = parity H a := DFunLike.congr_fun
    (hom_ext (f := horizontalParity.comp f) (MonoidHom.ext fun x => by
      simp [f, horizontalParity_apply])
      fun i => by simp [f, parity_horizontalMirror])
  have hright : ∀ a, (f a).right = φ (toBase H a) := DFunLike.congr_fun
    (hom_ext (f := SemidirectProduct.rightHom.comp f) (g := φ.toMonoidHom.comp (toBase H))
      (MonoidHom.ext fun x => by simp [f])
      fun i => by simp [f, horizontalMirror])
  have hsurj : Function.Surjective f := by
    have hr : ∀ x, (SemidirectProduct.inr x : HorizontalGroup ε g n) ∈ f.range := fun x =>
      ⟨incl H (φ.symm x), by simp [f]⟩
    have hm : ∀ k : ℕ, k < 2 → (horizontalMirror k : HorizontalGroup ε g n) ∈ f.range := by
      intro k hk
      cases ε with
      | true => exact ⟨mirror H (σ.symm ⟨k, hk⟩), by simp [f]⟩
      | false =>
        have h0 : (horizontalMirror 0 : HorizontalGroup false g n) ∈ f.range :=
          ⟨mirror H (σ.symm ⟨0, one_pos⟩), by simp [f]⟩
        obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
        · exact h0
        · let t : HorizontalBase false g n := PresentedGroup.of (Sum.inr (⟨0, hg rfl⟩, ()))
          have h1 := mul_mem (mul_mem (hr t) h0) (inv_mem (hr t))
          rw [horizontalMirror, ← map_inv, ← SemidirectProduct.inl_aut, baseAction_apply,
            show baseChar t = -1 from PresentedGroup.toGroup.of _] at h1
          simpa [horizontalMirror, pairMap, sr_mul_r] using h1
    have hl : ∀ y : DihedralGroup 0,
        (SemidirectProduct.inl y : HorizontalGroup ε g n) ∈ f.range := by
      have h0 := hm 0 two_pos
      have h1 := hm 1 one_lt_two
      have hrot : ∀ i : ZMod 0, (SemidirectProduct.inl (r i) : HorizontalGroup ε g n) ∈ f.range :=
        fun i => by
          have := zpow_mem (mul_mem h0 h1) (show ℤ from i)
          rw [show (horizontalMirror 0 : HorizontalGroup ε g n) * horizontalMirror 1 =
              SemidirectProduct.inl (r 1) by
            rw [horizontalMirror, horizontalMirror, ← map_mul, sr_mul_sr]
            simp, ← map_zpow] at this
          exact (congrArg (fun y => SemidirectProduct.inl y ∈ f.range) (r_one_zpow _)).mp this
      rintro (i | i)
      · exact hrot i
      · have := mul_mem h0 (hrot i)
        simp only [horizontalMirror, ← map_mul, sr_mul_r] at this
        simpa using this
    intro x
    rw [← SemidirectProduct.inl_left_mul_inr_right x]
    exact mul_mem (hl _) (hr _)
  have hinj : Function.Injective f := by
    obtain ⟨a, b, hall⟩ := exists_letters_of_horizontal hg φ σ hH
    set t := reflection H a * reflection H b with ht
    have hdata : ∀ x, f x = 1 → toBase H x = 1 ∧ parity H x = 1 := fun x hx =>
      ⟨φ.injective (by rw [← hright, hx, map_one, SemidirectProduct.one_right]),
        by rw [← hpar, hx, map_one]⟩
    have ht0 : toBase H t = 1 ∧ parity H t = 1 := by
      simp [ht, reflection, toBase_incl, parity_incl,
        show (Multiplicative.ofAdd (1 : ZMod 2)) * Multiplicative.ofAdd 1 = 1 by decide]
    obtain ⟨i, hi⟩ : ∃ i : ZMod 0, f t = SemidirectProduct.inl (r i) := by
      have h1 : (f t).right = 1 := by rw [hright, ht0.1, map_one]
      have h2 := hpar t
      rw [ht0.2, horizontalParity_apply] at h2
      rcases hl : (f t).left with i | i <;> rw [hl] at h2
      · exact ⟨i, SemidirectProduct.ext hl h1⟩
      · exact absurd h2 (show Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 by decide)
    have hi0 : i ≠ 0 := by
      obtain ⟨x, hx⟩ := hsurj (SemidirectProduct.inl (r 1))
      have h0 : toBase H x = 1 := φ.injective (by
        rw [← hright, hx, map_one]
        rfl)
      have hev : parity H x = 1 := by
        rw [← hpar, hx, horizontalParity_apply]
        rfl
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1 (mem_zpowers_of_two_letters hall h0 hev)
      rintro rfl
      rw [map_zpow, hi, r_zero, map_one, one_zpow, ← map_one SemidirectProduct.inl,
        SemidirectProduct.inl_inj, one_def, DihedralGroup.r.injEq] at hx
      exact absurd hx zero_ne_one
    refine (injective_iff_map_eq_one f).2 fun x hx => ?_
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.1
      (mem_zpowers_of_two_letters hall (hdata x hx).1 (hdata x hx).2)
    rw [map_zpow, hi, ← map_zpow, ← map_one SemidirectProduct.inl, SemidirectProduct.inl_inj,
      r_zpow, one_def, DihedralGroup.r.injEq] at hx
    rw [show m = 0 from ((mul_eq_zero.1 hx).resolve_left hi0), zpow_zero]
  refine ⟨MulEquiv.ofBijective f ⟨hinj, hsurj⟩, hpar, fun i => by simp [f],
    fun x => by simp [f],
    fun j a => ?_⟩
  show f a ∈ (horizontalEnd j).range ↔ _
  rw [mem_range_horizontalEnd, hright]
  simp only [Subgroup.mem_zpowers_iff]
  exact exists_congr fun m => by
    rw [← map_zpow, φ.symm_apply_eq]

end LowDimensionalTopology.MirrorGroup
