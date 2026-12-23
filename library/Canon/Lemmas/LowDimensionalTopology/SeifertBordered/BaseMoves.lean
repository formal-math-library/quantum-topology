/-
Moves of the free group of a punctured base that keep the boundary.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Group
import Canon.Lemmas.NormalSurfaces.SeifertClass.Reversal
import Mathlib.GroupTheory.Perm.Sign

/-!
# Moves of the base

An automorphism of the free group of a base with `m` marked circles is a move of permutation `π`,
signs `u` and direction `d` if it keeps the orientation character, carries the relator of the base
to a conjugate of its power `d`, and carries the circle `i` to the conjugate, by an element of
character `u i`, of the power `d * u i` of the circle `π i`.  Half twists of two neighbours, the
slide of the last circle round a crosscap and the reversal compose to moves with any data.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_isBaseMove`: every datum has a move.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g m : ℕ}

/-- A move of the base with a permutation, signs of the circles and a direction. -/
structure IsBaseMove (Θ : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m))
    (π : Equiv.Perm (Fin m)) (u : Fin m → ℤˣ) (d : ℤˣ) : Prop where
  /-- The orientation character is kept. -/
  map_sign : ∀ W, wordSign ε g m (Θ W) = wordSign ε g m W
  /-- The relator of the base is kept up to direction. -/
  map_base : ∃ v, Θ (baseWord ε g m) = v * baseWord ε g m ^ (d : ℤ) * v⁻¹
  /-- The circles go to circles. -/
  map_cone : ∀ i, ∃ y, wordSign ε g m y = u i ∧
    Θ (coneGen ε g i) = y * coneGen ε g (π i) ^ ((d * u i : ℤˣ) : ℤ) * y⁻¹

/-- The identity is a move. -/
theorem IsBaseMove.refl : IsBaseMove (MulEquiv.refl (FreeGroup (Gen ε g m))) 1 1 1 where
  map_sign _ := rfl
  map_base := ⟨1, by simp⟩
  map_cone i := ⟨1, by simp, by simp⟩

/-- Moves compose. -/
theorem IsBaseMove.trans {Θ Θ' : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m)}
    {π π' : Equiv.Perm (Fin m)} {u u' : Fin m → ℤˣ} {d d' : ℤˣ} (h : IsBaseMove Θ π u d)
    (h' : IsBaseMove Θ' π' u' d') :
    IsBaseMove (Θ.trans Θ') (π' * π) (fun i => u i * u' (π i)) (d * d') where
  map_sign W := (h'.map_sign _).trans (h.map_sign W)
  map_base := by
    obtain ⟨v, hv⟩ := h.map_base
    obtain ⟨v', hv'⟩ := h'.map_base
    refine ⟨Θ' v * v', ?_⟩
    rw [MulEquiv.trans_apply, hv, map_mul, map_mul, map_zpow, map_inv, hv', conj_zpow, ← zpow_mul,
      Units.val_mul, mul_comm (d : ℤ)]
    group
  map_cone i := by
    obtain ⟨y, hy, hi⟩ := h.map_cone i
    obtain ⟨y', hy', hi'⟩ := h'.map_cone (π i)
    refine ⟨Θ' y * y', by rw [map_mul, h'.map_sign, hy, hy'], ?_⟩
    rw [MulEquiv.trans_apply, hi, map_mul, map_mul, map_zpow, map_inv, hi', conj_zpow, ← zpow_mul,
      ← Units.val_mul, Equiv.Perm.mul_apply,
      show d' * u' (π i) * (d * u i) = d * d' * (u i * u' (π i)) by
        simp only [mul_comm, mul_left_comm, mul_assoc]]
    group

/-- A change of two neighbours that keeps their product keeps the product. -/
theorem prod_ofFn_eq_of_neighbours {G : Type*} [Group G] {k : ℕ} (i : Fin k)
    (f f' : Fin (k + 1) → G) (hf : ∀ l, l ≠ i.castSucc → l ≠ i.succ → f' l = f l)
    (h : f' i.castSucc * f' i.succ = f i.castSucc * f i.succ) :
    (List.ofFn f').prod = (List.ofFn f).prod := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := f), List.prod_cons]
    cases i using Fin.cases with
    | zero =>
      rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := fun j => f j.succ), List.prod_cons,
        ← mul_assoc, ← mul_assoc]
      congr 1
      exact congrArg List.prod (congrArg List.ofFn (funext fun j =>
        hf _ (Fin.succ_ne_zero _) (by simp [Fin.ext_iff])))
    | succ i =>
      rw [hf 0 (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]),
        ih i (fun j => f j.succ) (fun j => f' j.succ) (fun l h₁ h₂ => hf _
          (by simpa [← Fin.succ_castSucc] using h₁) (by simpa using h₂))
          (by simpa only [Fin.succ_castSucc] using h)]

/-- **The half twist of two neighbours.** -/
theorem exists_isBaseMove_swap {k : ℕ} (i : Fin k) :
    ∃ Θ : FreeGroup (Gen ε g (k + 1)) ≃* FreeGroup (Gen ε g (k + 1)),
      IsBaseMove Θ (Equiv.swap i.castSucc i.succ) 1 1 := by
  set a := i.castSucc with ha
  set b := i.succ with hb
  have hab : a ≠ b := Fin.castSucc_lt_succ.ne
  set c := coneGen (r := k + 1) ε g with hc
  set w : Fin (k + 1) → FreeGroup (Gen ε g (k + 1)) :=
    Function.update (Function.update c a (c a * c b * (c a)⁻¹)) b (c a)
  set w' : Fin (k + 1) → FreeGroup (Gen ε g (k + 1)) :=
    Function.update (Function.update c a (c b)) b ((c b)⁻¹ * c a * c b)
  set F := FreeGroup.lift (Sum.elim w fun x => FreeGroup.of (Sum.inr x))
  set F' := FreeGroup.lift (Sum.elim w' fun x => FreeGroup.of (Sum.inr x))
  have hF : ∀ l, F (c l) = w l := fun l => FreeGroup.lift_apply_of
  have hF' : ∀ l, F' (c l) = w' l := fun l => FreeGroup.lift_apply_of
  have wa : w a = c a * c b * (c a)⁻¹ := by simp [w, hab]
  have wb : w b = c a := by simp [w]
  have wl : ∀ l, l ≠ a → l ≠ b → w l = c l := fun l h₁ h₂ => by simp [w, h₁, h₂]
  have wa' : w' a = c b := by simp [w', hab]
  have wb' : w' b = (c b)⁻¹ * c a * c b := by simp [w']
  have wl' : ∀ l, l ≠ a → l ≠ b → w' l = c l := fun l h₁ h₂ => by simp [w', h₁, h₂]
  have e₁ : F'.comp F = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases x with l | x
    · show F' (F (c l)) = c l
      rw [hF]
      by_cases h₁ : l = a
      · subst h₁
        rw [wa, map_mul, map_mul, map_inv, hF', hF', wa', wb']
        group
      by_cases h₂ : l = b
      · subst h₂
        rw [wb, hF', wa']
      rw [wl l h₁ h₂, hF', wl' l h₁ h₂]
    · simp [F, F']
  have e₂ : F.comp F' = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases x with l | x
    · show F (F' (c l)) = c l
      rw [hF']
      by_cases h₁ : l = a
      · subst h₁
        rw [wa', hF, wb]
      by_cases h₂ : l = b
      · subst h₂
        rw [wb', map_mul, map_mul, map_inv, hF, hF, wa, wb]
        group
      rw [wl' l h₁ h₂, hF, wl l h₁ h₂]
    · simp [F, F']
  refine ⟨F.toMulEquiv F' e₁ e₂, ?_, ⟨1, ?_⟩, fun l => ?_⟩
  · refine fun W => DFunLike.congr_fun
      (FreeGroup.ext_hom ((wordSign ε g (k + 1)).comp F) _ fun x => ?_) W
    rcases x with l | x
    · show wordSign ε g (k + 1) (F (c l)) = wordSign ε g (k + 1) (c l)
      rw [hF]
      by_cases h₁ : l = a
      · subst h₁
        rw [wa]
        simp [hc, coneGen, baseSign]
      by_cases h₂ : l = b
      · subst h₂
        rw [wb]
        simp [hc, coneGen, baseSign]
      rw [wl l h₁ h₂]
    · simp [F]
  · show F (baseWord ε g (k + 1)) = _
    rw [baseWord_eq, map_mul, map_list_prod, List.map_ofFn, one_mul, inv_one, mul_one,
      Units.val_one, zpow_one, prod_ofFn_eq_of_neighbours i c (F ∘ c)
        (fun l h₁ h₂ => by rw [Function.comp_apply, hF, wl l h₁ h₂])
        (by rw [Function.comp_apply, Function.comp_apply, hF, hF, ← ha, ← hb, wa, wb]; group),
      surfaceWord_eq, map_list_prod, List.map_ofFn]
    congr 2
    refine congrArg List.ofFn (funext fun j => ?_)
    cases ε <;> simp [F, handleWord]
  · show ∃ y, _ ∧ F (c l) = _
    rw [hF]
    by_cases h₁ : l = a
    · subst h₁
      exact ⟨c a, by simp [hc, coneGen, baseSign], by simp [wa, hc]⟩
    by_cases h₂ : l = b
    · subst h₂
      exact ⟨1, by simp, by simp [wb, hc]⟩
    exact ⟨1, by simp, by simp [wl l h₁ h₂, Equiv.swap_apply_of_ne_of_ne h₁ h₂, hc]⟩

/-- **The slide of the last circle round the first crosscap.** -/
theorem exists_isBaseMove_slide (k g : ℕ) :
    ∃ Θ : FreeGroup (Gen false (g + 1) (k + 1)) ≃* FreeGroup (Gen false (g + 1) (k + 1)),
      IsBaseMove Θ 1 (Function.update 1 (Fin.last k) (-1)) 1 := by
  set c : FreeGroup (Gen false (g + 1) (k + 1)) := coneGen false (g + 1) (Fin.last k) with hc
  set a : FreeGroup (Gen false (g + 1) (k + 1)) := FreeGroup.of (Sum.inr (0, ())) with ha
  set F : FreeGroup (Gen false (g + 1) (k + 1)) →* FreeGroup (Gen false (g + 1) (k + 1)) :=
    FreeGroup.lift (Sum.elim
      (Function.update (coneGen false (g + 1)) (Fin.last k) (c * a * c⁻¹ * (c * a)⁻¹))
      fun p => if p.1 = 0 then c * a else FreeGroup.of (Sum.inr p)) with hF
  set F' : FreeGroup (Gen false (g + 1) (k + 1)) →* FreeGroup (Gen false (g + 1) (k + 1)) :=
    FreeGroup.lift (Sum.elim
      (Function.update (coneGen false (g + 1)) (Fin.last k) (a⁻¹ * c⁻¹ * a))
      fun p => if p.1 = 0 then a⁻¹ * c * a ^ 2 else FreeGroup.of (Sum.inr p)) with hF'
  have Fc : F c = c * a * c⁻¹ * (c * a)⁻¹ :=
    FreeGroup.lift_apply_of.trans (Function.update_self ..)
  have Fa : F a = c * a := FreeGroup.lift_apply_of.trans (by simp only [Sum.elim_inr, if_true])
  have Fc' : F' c = a⁻¹ * c⁻¹ * a := FreeGroup.lift_apply_of.trans (Function.update_self ..)
  have Fa' : F' a = a⁻¹ * c * a ^ 2 :=
    FreeGroup.lift_apply_of.trans (by simp only [Sum.elim_inr, if_true])
  have Fl : ∀ x, x ≠ Sum.inl (Fin.last k) → x ≠ Sum.inr (0, ()) →
      F (FreeGroup.of x) = FreeGroup.of x ∧ F' (FreeGroup.of x) = FreeGroup.of x := by
    rintro (l | ⟨j, _⟩) h₁ h₂
    · have h : l ≠ Fin.last k := fun e => h₁ (e ▸ rfl)
      exact ⟨FreeGroup.lift_apply_of.trans (Function.update_of_ne h _ _),
        FreeGroup.lift_apply_of.trans (Function.update_of_ne h _ _)⟩
    · have h : j ≠ 0 := fun e => h₂ (e ▸ rfl)
      exact ⟨FreeGroup.lift_apply_of.trans (if_neg h),
        FreeGroup.lift_apply_of.trans (if_neg h)⟩
  have e₁ : F'.comp F = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases em (x = Sum.inl (Fin.last k)) with h₁ | h₁
    · subst h₁
      show F' (F c) = c
      rw [Fc]
      simp only [map_mul, map_inv, Fc', Fa']
      group
    rcases em (x = Sum.inr (0, ())) with h₂ | h₂
    · subst h₂
      show F' (F a) = a
      rw [Fa, map_mul, Fc', Fa']
      group
    show F' (F (FreeGroup.of x)) = FreeGroup.of x
    rw [(Fl x h₁ h₂).1, (Fl x h₁ h₂).2]
  have e₂ : F.comp F' = MonoidHom.id _ := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rcases em (x = Sum.inl (Fin.last k)) with h₁ | h₁
    · subst h₁
      show F (F' c) = c
      rw [Fc']
      simp only [map_mul, map_inv, Fc, Fa]
      group
    rcases em (x = Sum.inr (0, ())) with h₂ | h₂
    · subst h₂
      show F (F' a) = a
      rw [Fa']
      simp only [map_mul, map_inv, Fc, Fa, pow_two]
      group
    show F (F' (FreeGroup.of x)) = FreeGroup.of x
    rw [(Fl x h₁ h₂).2, (Fl x h₁ h₂).1]
  refine ⟨F.toMulEquiv F' e₁ e₂, ?_, ⟨1, ?_⟩, fun l => ?_⟩
  · refine fun W => DFunLike.congr_fun
      (FreeGroup.ext_hom ((wordSign false (g + 1) (k + 1)).comp F) _ fun x => ?_) W
    rcases em (x = Sum.inl (Fin.last k)) with h₁ | h₁
    · subst h₁
      show wordSign _ _ _ (F c) = wordSign _ _ _ c
      rw [Fc]
      simp [hc, ha, coneGen, baseSign]
    rcases em (x = Sum.inr (0, ())) with h₂ | h₂
    · subst h₂
      show wordSign _ _ _ (F a) = wordSign _ _ _ a
      rw [Fa]
      simp [hc, ha, coneGen, baseSign]
    rw [MonoidHom.comp_apply, (Fl x h₁ h₂).1]
  · show F (baseWord false (g + 1) (k + 1)) = _
    have hinit : ∀ l : Fin k, F (coneGen false (g + 1) l.castSucc) =
        coneGen false (g + 1) l.castSucc := fun l =>
      (Fl _ (by simp [Fin.ext_iff, l.isLt.ne]) (by simp)).1
    have hrest : ∀ j : Fin g, F (handleWord false (g + 1) (k + 1) j.succ) =
        handleWord false (g + 1) (k + 1) j.succ := fun j => by
      rw [handleWord, map_pow, (Fl _ (by simp) (by simp [Fin.succ_ne_zero])).1]
    rw [baseWord_eq, surfaceWord_eq, List.ofFn_succ' (f := coneGen false (g + 1)), List.ofFn_succ,
      List.concat_eq_append, List.prod_append, List.prod_cons, List.prod_nil, mul_one,
      List.prod_cons, map_mul, map_mul, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
      List.map_ofFn,
      funext (f := F ∘ fun l : Fin k => coneGen false (g + 1) l.castSucc) hinit,
      funext (f := F ∘ fun j : Fin g => handleWord false (g + 1) (k + 1) j.succ) hrest,
      show handleWord false (g + 1) (k + 1) 0 = a ^ 2 from rfl, ← hc, map_pow, Fc, Fa, pow_two,
      pow_two]
    simp only [Units.val_one, zpow_one]
    group
  · show ∃ y, _ ∧ F (coneGen false (g + 1) l) = _
    by_cases h₁ : l = Fin.last k
    · subst h₁
      refine ⟨c * a, by simp [hc, ha, coneGen, baseSign], ?_⟩
      rw [← hc, Fc]
      simp [hc]
    refine ⟨1, by simp [h₁], ?_⟩
    rw [coneGen, (Fl _ (by simp [h₁]) (by simp)).1]
    simp [h₁, coneGen]

/-- The reversal is a move. -/
theorem exists_isBaseMove_reverse :
    ∃ Θ : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m), IsBaseMove Θ 1 1 (-1) := by
  refine ⟨(reverseHom ε g m).toMulEquiv (reverseHom ε g m)
    (MonoidHom.ext reverseHom_involutive) (MonoidHom.ext reverseHom_involutive),
    wordSign_reverseHom, ⟨surfaceWord ε g m, ?_⟩, fun i => ⟨(tailProd (coneGen ε g) i)⁻¹, ?_, ?_⟩⟩
  · simp [reverseHom_baseWord]
  · rw [map_inv, map_tailProd, tailProd, List.prod_eq_one (fun x hx => ?_), inv_one]
    · rfl
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (List.mem_of_mem_drop hx)
    simp [coneGen, baseSign]
  · simp [reverseHom_coneGen, reverseFamily]

/-- Every permutation of the circles has a move. -/
theorem exists_isBaseMove_perm (π : Equiv.Perm (Fin m)) :
    ∃ Θ : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m), IsBaseMove Θ π 1 1 := by
  cases m with
  | zero => exact ⟨MulEquiv.refl _, by rw [Subsingleton.elim π 1]; exact .refl⟩
  | succ k =>
    have hπ : π ∈ Submonoid.closure
        (Set.range fun i : Fin k => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]
      trivial
    induction hπ using Submonoid.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      exact exists_isBaseMove_swap i
    | one => exact ⟨MulEquiv.refl _, .refl⟩
    | mul x y _ _ hx hy =>
      obtain ⟨Θ, hΘ⟩ := hy
      obtain ⟨Θ', hΘ'⟩ := hx
      exact ⟨Θ.trans Θ', by simpa [Pi.one_def] using hΘ.trans hΘ'⟩

/-- Over a non-orientable base every choice of signs has a move. -/
theorem exists_isBaseMove_flip (hg : 0 < g) (u : Fin m → ℤˣ) :
    ∃ Θ : FreeGroup (Gen false g m) ≃* FreeGroup (Gen false g m), IsBaseMove Θ 1 u 1 := by
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le' hg
  suffices H : ∀ s : Finset (Fin m), ∃ Θ : FreeGroup (Gen false (g + 1) m) ≃* _,
      IsBaseMove Θ 1 (fun i => if i ∈ s then -1 else 1) 1 by
    obtain ⟨Θ, hΘ⟩ := H (Finset.univ.filter fun i => u i = -1)
    refine ⟨Θ, ?_⟩
    convert hΘ using 1
    funext i
    rcases Int.units_eq_one_or (u i) with h | h <;> simp [h]
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨MulEquiv.refl _, by simpa [Pi.one_def] using IsBaseMove.refl⟩
  | @insert i s hi ih =>
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by have := i.pos; omega⟩
    obtain ⟨Θ, hΘ⟩ := ih
    obtain ⟨P, hP⟩ := exists_isBaseMove_perm (ε := false) (g := g + 1)
      (Equiv.swap i (Fin.last k))
    obtain ⟨S, hS⟩ := exists_isBaseMove_slide k g
    refine ⟨((Θ.trans P).trans S).trans P, ?_⟩
    convert ((hΘ.trans hP).trans hS).trans hP using 1
    · simp
    · funext l
      simp only [Pi.one_apply, mul_one]
      by_cases h : l = i
      · subst h
        simp [hi]
      · have : Equiv.swap i (Fin.last k) l ≠ Fin.last k := fun e =>
          h ((Equiv.swap i (Fin.last k)).injective (e.trans (Equiv.swap_apply_left i _).symm))
        simp [h, this]
    · simp

/-- **Every datum has a move**, the signs being those of an orientable base if the base is
orientable. -/
theorem exists_isBaseMove (hε : ε = false → 0 < g) (π : Equiv.Perm (Fin m)) (u : Fin m → ℤˣ)
    (hu : ε = true → ∀ i, u i = 1) (d : ℤˣ) :
    ∃ Θ : FreeGroup (Gen ε g m) ≃* FreeGroup (Gen ε g m), IsBaseMove Θ π u d := by
  obtain ⟨U, hU⟩ : ∃ U : FreeGroup (Gen ε g m) ≃* _, IsBaseMove U 1 u 1 := by
    cases ε with
    | true => exact ⟨MulEquiv.refl _, by rw [show u = 1 from funext (hu rfl)]; exact .refl⟩
    | false => exact exists_isBaseMove_flip (hε rfl) u
  obtain ⟨P, hP⟩ := exists_isBaseMove_perm (ε := ε) (g := g) π
  obtain ⟨D, hD⟩ : ∃ D : FreeGroup (Gen ε g m) ≃* _, IsBaseMove D 1 1 d := by
    rcases Int.units_eq_one_or d with rfl | rfl
    exacts [⟨MulEquiv.refl _, .refl⟩, exists_isBaseMove_reverse]
  refine ⟨(U.trans P).trans D, ?_⟩
  simpa [Pi.one_def] using (hU.trans hP).trans hD

end LowDimensionalTopology.SeifertBordered
