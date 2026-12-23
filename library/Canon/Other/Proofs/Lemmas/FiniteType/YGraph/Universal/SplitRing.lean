import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.CommutatorLevels
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitPair

/-!
# A loop moved to a new ring with a meridian

A loop with exponent sums zero, run by a strand or by two parallel strands, is run instead by a new
ring, whose meridian runs around those strands. One slide for each of the strands and the deletion
of the pair give the identity.

## Main results

* `Canon.BraidGroup.closureClass_ring`: one strand.
* `Canon.BraidGroup.closureClass_ringPair`: two parallel strands.
-/

noncomputable section

namespace Canon.BraidGroup

variable {n m : ℕ}

/-- Carrying a position to a new last one. -/
theorem toLast_add_one {j : ℕ} (h : j ≤ n) :
    toLast (n + 1) j = natGen (n + 2) n * inclusion (n + 1).le_succ (toLast n j) := by
  rcases h.eq_or_lt with rfl | h
  · rw [toLast_succ _ (by omega), toLast_of_le _ le_rfl, toLast_of_le _ le_rfl]
    simp
  · rw [toLast_succ _ (show j < n + 1 by omega), toLast_succ n h, toLast_add_one h, map_mul,
      inclusion_natGen _ (by omega), mul_assoc]
termination_by n - j

/-- The outer loops are the loops of the neighbour with the last crossing around them. -/
theorem outerLoop_eq_conj (u : FreeGroup (Fin n)) : outerLoop n u = natGen (n + 2) n *
    inclusion (n + 1).le_succ (FreeGroup.lift (lastLoop n) u) * (natGen (n + 2) n)⁻¹ := by
  refine DFunLike.congr_fun (g := (MulAut.conj (natGen (n + 2) n)).toMonoidHom.comp
    ((inclusion (n + 1).le_succ).comp (FreeGroup.lift (lastLoop n))))
    (FreeGroup.ext_hom _ _ fun i => ?_) u
  simp [outerLoop_of, lastLoop, toLast_add_one (show (i : ℕ) + 1 ≤ n by omega),
    inclusion_natGen (n + 1).le_succ (show (i : ℕ) < n + 1 - 1 by omega), mul_assoc]

/-- A generator keeps the loops around the other positions. -/
theorem natGen_commute_lastLoop {i : ℕ} (hi : i + 1 < n) (k : Fin n) (h₁ : (k : ℕ) ≠ i)
    (h₂ : (k : ℕ) ≠ i + 1) : Commute (natGen (n + 1) i) (lastLoop n k) := by
  have := lastLoop_conj n ⟨i, by omega⟩ k
  rw [artinImageInv_of_ne _ (Fin.ne_of_val_ne h₁) (Fin.ne_of_val_ne h₂),
    FreeGroup.lift_apply_of] at this
  exact mul_inv_eq_iff_eq_mul.1 this

/-- A generator keeps the outer loops around positions before it. -/
theorem natGen_commute_outerLoop {i : ℕ} (hi : i < n) {f : Fin m → Fin n}
    (hf : ∀ k, (f k : ℕ) < i) (w : FreeGroup (Fin m)) :
    Commute (natGen (n + 2) i) (outerLoop n (FreeGroup.map f w)) := by
  induction w using FreeGroup.induction_on with
  | C1 => simp
  | of k =>
    rw [FreeGroup.map.of, outerLoop_of]
    exact natGen_commute_lastLoop (by omega) _ (by simp; have := hf k; omega)
      (by simp; have := hf k; omega)
  | inv_of k ih => rw [map_inv, map_inv]; exact ih.inv_right
  | mul a b ha hb => rw [map_mul, map_mul]; exact ha.mul_right hb

/-- The loops of two parallel strands with one more position beside them, seen from across it. -/
theorem pairLoop_succ_conj (w : FreeGroup (Fin m)) :
    (natGen (m + 3) m)⁻¹ * pairLoop (m + 1) (FreeGroup.map Fin.castSucc w) * natGen (m + 3) m =
      natGen (m + 3) (m + 1) * inclusion (m + 2).le_succ (pairLoop m w) *
        (natGen (m + 3) (m + 1))⁻¹ := by
  refine DFunLike.congr_fun (f := (MulAut.conj (natGen (m + 3) m)⁻¹).toMonoidHom.comp
      ((pairLoop (m + 1)).comp (FreeGroup.map Fin.castSucc)))
    (g := (MulAut.conj (natGen (m + 3) (m + 1))).toMonoidHom.comp
      ((inclusion (m + 2).le_succ).comp (pairLoop m)))
    (FreeGroup.ext_hom _ _ fun i => ?_) w |> fun h => by simpa [mul_assoc] using h
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1)
  set L := inclusion (show m + 1 ≤ m + 3 by omega) (lastLoop m i)
  have h₁ : lastLoop (m + 1) i.castSucc = natGen (m + 2) m *
      inclusion (m + 1).le_succ (lastLoop m i) * (natGen (m + 2) m)⁻¹ := by
    simpa [outerLoop_of] using outerLoop_eq_conj (FreeGroup.of i)
  have h₂ : lastLoop (m + 2) i.castSucc.castSucc = t *
      inclusion (m + 2).le_succ (lastLoop (m + 1) i.castSucc) * t⁻¹ := by
    simpa [outerLoop_of] using outerLoop_eq_conj (FreeGroup.of i.castSucc)
  have hLt : Commute L t := inclusion_commute_natGen _ le_rfl _
  have hW : Commute s (lastLoop (m + 2) i.castSucc.castSucc) :=
    natGen_commute_lastLoop (by omega) _ (by simp; omega) (by simp; omega)
  simp only [MonoidHom.comp_apply, FreeGroup.map.of, pairLoop_of, MulEquiv.coe_toMonoidHom,
    MulAut.conj_apply, inv_inv, map_mul, inclusion_inclusion]
  have e₁ : s⁻¹ * inclusion (m + 2).le_succ (lastLoop (m + 1) i.castSucc) * s = L := by
    rw [h₁]
    simp [hs, L, inclusion_natGen (m + 2).le_succ (show m < m + 2 - 1 by omega),
      inclusion_inclusion, mul_assoc]
  have e₂ : s⁻¹ * lastLoop (m + 1 + 1) i.castSucc.castSucc * s =
      lastLoop (m + 2) i.castSucc.castSucc := by
    rw [mul_assoc, ← hW.eq, inv_mul_cancel_left]
  rw [e₁, e₂, h₂, ← hLt.eq]
  simp [L, mul_assoc]

/-- A product of commutators has winding number zero. -/
theorem loopWinding_eq_one {X : BraidGroup (n + 1)} {u : FreeGroup (Fin n)}
    (hu : u ∈ commutator (FreeGroup (Fin n))) : loopWinding X u = 1 :=
  Abelianization.commutator_subset_ker _ hu

/-- A map of free groups keeps the commutator subgroup. -/
theorem map_mem_commutator {G H : Type*} [Group G] [Group H] (f : G →* H) {u : G}
    (hu : u ∈ commutator G) : f u ∈ commutator H := by
  have h := Subgroup.map_commutator ⊤ ⊤ f
  rw [← commutator_def] at h
  exact Subgroup.commutator_mono le_top le_top (h.le (Subgroup.mem_map_of_mem f hu))

/-- Combed, the loops of two parallel strands are the loop of one and a loop of the other
congruent to it modulo commutators. -/
theorem exists_pairLoop_eq (w : FreeGroup (Fin m)) : ∃ v : FreeGroup (Fin (m + 1)),
    pairLoop m w = inclusion (m + 1).le_succ (FreeGroup.lift (lastLoop m) w) *
        FreeGroup.lift (lastLoop (m + 1)) v ∧
      v * (FreeGroup.map Fin.castSucc w)⁻¹ ∈ commutator (FreeGroup (Fin (m + 1))) := by
  have hgen : ∀ i, pairLoop m (FreeGroup.of i) =
      inclusion (m + 1).le_succ (FreeGroup.lift (lastLoop m) (FreeGroup.of i)) *
        FreeGroup.lift (lastLoop (m + 1)) (FreeGroup.of i.castSucc) :=
    fun i => by simp [pairLoop_of]
  -- conjugating by a pure braid changes a loop by a commutator
  have key : ∀ (a : FreeGroup (Fin m)) (x : FreeGroup (Fin (m + 1))),
      Abelianization.of (loopAction (FreeGroup.lift (lastLoop m) a) x) = Abelianization.of x :=
    fun a x => by
      rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← MonoidHom.mem_ker, Abelianization.ker_of]
      exact loopAction_mul_inv_mem _ (toPerm_lift_lastLoop a) x
  suffices ∃ v, pairLoop m w = inclusion (m + 1).le_succ (FreeGroup.lift (lastLoop m) w) *
      FreeGroup.lift (lastLoop (m + 1)) v ∧
      Abelianization.of v = Abelianization.of (FreeGroup.map Fin.castSucc w) by
    obtain ⟨v, h₁, h₂⟩ := this
    refine ⟨v, h₁, ?_⟩
    rwa [← Abelianization.ker_of, MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one]
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨1, by simp, by simp⟩
  | of i => exact ⟨_, hgen i, by simp⟩
  | inv_of i _ =>
    refine ⟨loopAction (FreeGroup.lift (lastLoop m) (FreeGroup.of i)) (FreeGroup.of i.castSucc)⁻¹,
      ?_, by rw [key]; simp⟩
    rw [inclusion_conj, map_inv, hgen, map_inv]
    simp [mul_assoc]
  | mul a b ha hb =>
    obtain ⟨x, hx, hxa⟩ := ha
    obtain ⟨y, hy, hyb⟩ := hb
    refine ⟨loopAction (FreeGroup.lift (lastLoop m) b⁻¹) x * y, ?_, ?_⟩
    · rw [map_mul, hx, hy, map_mul, map_mul, map_mul, inclusion_conj, map_inv, map_inv]
      simp [mul_assoc]
    · rw [map_mul, key, hxa, hyb, map_mul, map_mul]

/-- A slide over a ring, framed `0`, that runs a loop of commutators and links the strand `m + 1`
passes the loop to the position `m`. -/
theorem closureClass_ring_slide (Z : BraidGroup (m + 2))
    (hZ : toPerm Z (Fin.last (m + 1)) = Fin.last (m + 1)) {w : FreeGroup (Fin m)}
    (hw : w ∈ commutator (FreeGroup (Fin m))) (ψ : Fin (m + 2) → ℤ) :
    closureClass (inclusion (m + 2).le_succ Z * (natGen (m + 3) (m + 1) ^ 2)⁻¹ *
        natGen (m + 3) m ^ 2 * outerLoop (m + 1) (FreeGroup.map Fin.castSucc w))
        (Fin.snoc ψ 0) =
      closureClass (inclusion (m + 2).le_succ Z * (natGen (m + 3) (m + 1) ^ 2)⁻¹ *
        (natGen (m + 3) (m + 1) * inclusion (m + 2).le_succ (pairLoop m w) *
          (natGen (m + 3) (m + 1))⁻¹)) (Fin.snoc ψ 0) := by
  set s := natGen (m + 3) m with hs
  set t := natGen (m + 3) (m + 1)
  set σ' := natGen (m + 2) m with hσ'
  set X := σ' * Z * σ' with hX
  set u := (FreeGroup.of (Fin.last m))⁻¹ * FreeGroup.map Fin.castSucc w with hu
  set φ : Fin (m + 3) → ℤ := (Fin.snoc ψ 0 : Fin (m + 3) → ℤ) ∘ toPerm s⁻¹
  have hsi : inclusion (m + 2).le_succ σ' = s := inclusion_natGen _ (by omega)
  have hsp : toPerm σ' = Equiv.swap (Fin.last m).castSucc (Fin.last (m + 1)) := by
    rw [hσ', natGen_of_lt (by omega), toPerm_σ]; rfl
  have h0 : φ (Fin.last (m + 2)) = 0 := by
    simp only [φ, Function.comp_apply, ← hsi, ← map_inv, toPerm_inclusion_last, Fin.snoc_last]
  have hfix : toPerm X (Fin.last m).castSucc = (Fin.last m).castSucc := by
    simp only [hX, map_mul, Equiv.Perm.mul_apply, hsp, Equiv.swap_apply_left, hZ,
      Equiv.swap_apply_right]
  have hwind : (loopWinding X u).toAdd = 0 := by
    rw [hu, map_mul, loopWinding_eq_one (map_mem_commutator _ hw), mul_one, map_inv, loopWinding,
      FreeGroup.lift_apply_of, if_neg fun hc => Fin.castSucc_ne_last (Fin.last m) ?_]
    · simp
    · obtain ⟨i, hi⟩ := hc.symm
      exact hi.symm.trans (Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self hfix i) |>.symm
  have hframe : slideFraming X u φ = φ := by
    funext p
    induction p using Fin.lastCases with
    | last => simp only [slideFraming, Fin.lastCases_last]
    | cast p =>
      rw [slideFraming, Fin.lastCases_castSucc, hwind, h0]
      simp
  have hloop : lastLoop (m + 2) (Fin.last m).castSucc = s⁻¹ * t ^ 2 * s := by
    rw [lastLoop_eq_conj_succ (k := (Fin.last m).castSucc) (show m + 1 < m + 2 by omega),
      lastLoop_of_succ_eq rfl]
    rfl
  have hsl := closureClass_pairSlide (m + 1) X u φ
  rw [hframe, h0, mul_zero, zpow_zero, mul_one, hu, map_mul (pairLoop _),
    map_mul (outerLoop _), map_inv (pairLoop _), map_inv (outerLoop _), pairLoop_of, outerLoop_of,
    hloop, lastLoop_of_succ_eq rfl, map_pow,
    inclusion_natGen _ (by simp), hX, map_mul, map_mul, hsi] at hsl
  simp only [Fin.val_last] at hsl
  rw [← hs] at hsl
  rw [← pairLoop_succ_conj w, ← hs]
  have hW : Commute s (outerLoop (m + 1) (FreeGroup.map Fin.castSucc w)) :=
    natGen_commute_outerLoop (by omega) (fun k => by simp) w
  have conj : ∀ γ γ' : BraidGroup (m + 3), γ' = s⁻¹ * γ * s →
      closureClass γ' (Fin.snoc ψ 0) = closureClass γ φ := by
    rintro γ _ rfl
    rw [← closureClass_conj γ s φ]
    congr 1
    rw [Function.comp_assoc, ← Equiv.Perm.coe_mul, ← map_mul, inv_mul_cancel, map_one]
    rfl
  refine (conj _ _ ?_).trans (hsl.symm.trans (conj _ _ ?_).symm) <;>
    simp [pow_two, mul_assoc, hW.symm.eq]

/-- A loop of commutators run by the last strand is run by a ring with a meridian along that
strand. -/
theorem closureClass_ring (β : BraidGroup (m + 1)) {w : FreeGroup (Fin m)}
    (hw : w ∈ commutator (FreeGroup (Fin m))) (φ : Fin (m + 1) → ℤ) :
    closureClass (inclusion (m + 2).le_succ (inclusion (m + 1).le_succ β) *
        ((natGen (m + 3) (m + 1) ^ 2)⁻¹ * natGen (m + 3) m ^ 2) *
        outerLoop (m + 1) (FreeGroup.map Fin.castSucc w)) (Fin.snoc (Fin.snoc φ 0) 0) =
      closureClass (β * FreeGroup.lift (lastLoop m) w) φ := by
  set t := natGen (m + 3) (m + 1)
  set c := inclusion (m + 2).le_succ (inclusion (m + 1).le_succ β)
  set P := inclusion (m + 2).le_succ (pairLoop m w) with hP
  have hct : Commute c t := by
    rw [show c = _ from inclusion_inclusion _ _ β]
    exact inclusion_commute_natGen _ le_rfl β
  have hpP : toPerm P = 1 := by
    refine toPerm_inclusion _ _ ?_
    obtain ⟨v, hv, -⟩ := exists_pairLoop_eq w
    rw [hv, map_mul, toPerm_inclusion _ _ (toPerm_lift_lastLoop w), toPerm_lift_lastLoop, one_mul]
  rw [← mul_assoc c, closureClass_ring_slide _ (toPerm_inclusion_last _ β) hw,
    show c * (t ^ 2)⁻¹ * (t * P * t⁻¹) = (t⁻¹)⁻¹ * (c * (t ^ 2)⁻¹ * P) * t⁻¹ by
      rw [inv_inv, ← mul_assoc t, ← mul_assoc t, ← hct.eq]; group]
  rw [show (Fin.snoc (Fin.snoc φ 0) 0 : Fin (m + 3) → ℤ) =
      (Fin.snoc (Fin.snoc φ 0) 0 : Fin (m + 3) → ℤ) ∘ toPerm t⁻¹ by
    rw [show toPerm t⁻¹ = toPerm t from by
      rw [map_inv, show t = σ ⟨m + 1, by omega⟩ from natGen_of_lt (by omega), toPerm_σ,
        Equiv.swap_inv],
      snoc_snoc_comp_toPerm_natGen], closureClass_conj]
  obtain ⟨v, hv, -⟩ := exists_pairLoop_eq w
  rw [closureClass_mul_comm _ hpP, ← mul_assoc, hP, ← map_mul, hv]
  have e : FreeGroup.lift (lastLoop (m + 1)) v * inclusion (m + 1).le_succ β =
      inclusion (m + 1).le_succ β * FreeGroup.lift (lastLoop (m + 1)) (loopAction β⁻¹ v) := by
    rw [inclusion_conj, map_inv]; group
  rw [mul_assoc (inclusion _ _) _ (inclusion _ β), e, ← mul_assoc, ← map_mul,
    show (t ^ 2)⁻¹ = t ^ (2 * (-1) : ℤ) by group,
    closureClass_pair _ φ _ (.inr rfl), closureClass_mul_comm _ (toPerm_lift_lastLoop w)]

/-- A loop of commutators run by the last two strands side by side is run by a ring with a meridian
around the two. -/
theorem closureClass_ringPair (β : BraidGroup (m + 2)) {w : FreeGroup (Fin m)}
    (hw : w ∈ commutator (FreeGroup (Fin m))) (φ : Fin (m + 2) → ℤ) :
    closureClass (inclusion (m + 3).le_succ (inclusion (m + 2).le_succ β) *
        ((natGen (m + 4) (m + 2) ^ 2)⁻¹ * natGen (m + 4) (m + 1) ^ 2 *
          (natGen (m + 4) m * natGen (m + 4) (m + 1) ^ 2 * (natGen (m + 4) m)⁻¹)) *
        outerLoop (m + 2) (FreeGroup.map (fun i => i.castSucc.castSucc) w))
        (Fin.snoc (Fin.snoc φ 0) 0) =
      closureClass (β * pairLoop m w) φ := by
  set s := natGen (m + 4) m with hs
  set t := natGen (m + 4) (m + 1) with ht
  set r := natGen (m + 4) (m + 2) with hr
  set c := inclusion (m + 3).le_succ (inclusion (m + 2).le_succ β) with hc
  set W := outerLoop (m + 2) (FreeGroup.map (fun i => i.castSucc.castSucc) w)
  set A := s * t ^ 2 * s⁻¹ with hA
  -- move the loop of the meridian around the first of the two strands to the front
  have hW : Commute s W ∧ Commute t W :=
    ⟨natGen_commute_outerLoop (by omega) (fun k => by simp) w,
      natGen_commute_outerLoop (by omega) (fun k => by simp) w⟩
  have hAW : Commute A W := (hW.1.mul_left (hW.2.pow_left 2)).mul_left hW.1.inv_left
  have hAp : toPerm A = 1 := by
    rw [hA, map_mul, map_mul, map_pow, ht, natGen_of_lt (show m + 1 < m + 4 - 1 by omega),
      toPerm_σ, pow_two, Equiv.swap_mul_self, mul_one, map_inv, mul_inv_cancel]
  set Z := natGen (m + 3) m * natGen (m + 3) (m + 1) ^ 2 * (natGen (m + 3) m)⁻¹ *
    inclusion (m + 2).le_succ β with hZ
  have hsi : inclusion (m + 3).le_succ (natGen (m + 3) m) = s := inclusion_natGen _ (by omega)
  have hti : inclusion (m + 3).le_succ (natGen (m + 3) (m + 1)) = t :=
    inclusion_natGen _ (by omega)
  have hZi : inclusion (m + 3).le_succ Z = A * c := by
    simp only [hZ, map_mul, map_pow, map_inv, hsi, hti, hA, hc]
  have hZp : toPerm Z (Fin.last (m + 2)) = Fin.last (m + 2) := by
    rw [hZ, map_mul, map_mul, map_mul, map_pow, natGen_of_lt (show m + 1 < m + 3 - 1 by omega),
      toPerm_σ, pow_two, Equiv.swap_mul_self, mul_one, map_inv, mul_inv_cancel, one_mul,
      toPerm_inclusion_last]
  rw [show c * ((r ^ 2)⁻¹ * t ^ 2 * A) * W = c * (r ^ 2)⁻¹ * t ^ 2 * W * A by
      simp only [mul_assoc]; rw [hAW.eq],
    closureClass_mul_comm _ hAp, ← mul_assoc, ← mul_assoc, ← mul_assoc, ← hZi,
    show W = outerLoop (m + 2) (FreeGroup.map Fin.castSucc (FreeGroup.map Fin.castSucc w)) by
      rw [FreeGroup.map.comp]; rfl,
    hr, ht, closureClass_ring_slide Z hZp (map_mem_commutator _ hw), ← hr]
  -- exchange the two strands
  set σ₂ := natGen (m + 2) m with hσ₂
  set β' := σ₂⁻¹ * β * σ₂ with hβ'
  set c' := inclusion (m + 3).le_succ (inclusion (m + 2).le_succ β')
  set Q := inclusion (m + 3).le_succ (inclusion (m + 2).le_succ (pairLoop m w))
  set G := r * t * Q * (r * t)⁻¹ with hG
  have hsr : Commute s r := commute_natGen (Or.inl le_rfl)
  have hs2 : inclusion (m + 3).le_succ (inclusion (m + 2).le_succ σ₂) = s := by
    rw [hσ₂, inclusion_natGen _ (by omega), inclusion_natGen _ (by omega)]
  rw [← closureClass_conj _ s,
    show (Fin.snoc (Fin.snoc φ 0) 0 : Fin (m + 4) → ℤ) ∘ toPerm s =
      Fin.snoc (Fin.snoc (φ ∘ toPerm σ₂) 0) 0 by
      rw [← hs2, snoc_comp_toPerm_inclusion, snoc_comp_toPerm_inclusion]]
  have hsl := congrArg (inclusion (m + 3).le_succ) (pairLoop_succ_conj w)
  simp only [map_mul, map_inv, hsi, hti] at hsl
  rw [show s⁻¹ * (inclusion (m + 3).le_succ Z * (r ^ 2)⁻¹ *
        (r * inclusion (m + 3).le_succ (pairLoop (m + 1) (FreeGroup.map Fin.castSucc w)) * r⁻¹)) *
        s = t ^ 2 * (c' * (r ^ 2)⁻¹ * G) by
    have e₁ : r⁻¹ * s = s * r⁻¹ := hsr.inv_right.eq.symm
    have e₂ : ∀ k : ℤ, s⁻¹ * r ^ k = r ^ k * s⁻¹ := fun k =>
      (hsr.inv_left.zpow_right k).eq
    calc _ = s⁻¹ * inclusion (m + 3).le_succ Z * s * (s⁻¹ * r ^ (-2 : ℤ)) *
          r ^ (1 : ℤ) * inclusion (m + 3).le_succ
            (pairLoop (m + 1) (FreeGroup.map Fin.castSucc w)) *
          (r⁻¹ * s) := by group
      _ = s⁻¹ * inclusion (m + 3).le_succ Z * s * r ^ (-2 : ℤ) * (s⁻¹ * r ^ (1 : ℤ)) *
          inclusion (m + 3).le_succ (pairLoop (m + 1) (FreeGroup.map Fin.castSucc w)) *
          (s * r⁻¹) := by rw [e₁, e₂]; group
      _ = s⁻¹ * inclusion (m + 3).le_succ Z * s * r ^ (-1 : ℤ) *
          (s⁻¹ * inclusion (m + 3).le_succ (pairLoop (m + 1) (FreeGroup.map Fin.castSucc w)) *
            s) * r⁻¹ := by rw [e₂]; group
      _ = _ := by
        rw [hsl, hZi, show c' = s⁻¹ * c * s by simp [c', hβ', map_mul, hs2, hc], hA, hG]
        group
        rfl]
  have hrt : r * t * r = t * r * t := (natGen_braid (n := m + 4) (i := m + 1) (by omega)).symm
  have hQr : Commute Q r := by
    rw [show Q = _ from inclusion_inclusion _ _ _]
    exact inclusion_commute_natGen _ le_rfl _
  have hGt : Commute G t := by
    have e : r * t * r * (r * t)⁻¹ = t := by rw [hrt]; group
    rw [← e, hG, ← MulAut.conj_apply, ← MulAut.conj_apply]
    exact hQr.map (MulAut.conj (r * t)).toMonoidHom
  have htp : toPerm (t ^ 2) = 1 := by
    rw [map_pow, ht, natGen_of_lt (show m + 1 < m + 4 - 1 by omega), toPerm_σ, pow_two,
      Equiv.swap_mul_self]
  rw [← closureClass_mul_comm _ htp, mul_assoc (c' * _), (hGt.pow_right 2).eq]
  -- comb the pair loop
  obtain ⟨v, hv, hvw⟩ := exists_pairLoop_eq w
  have hvc : v ∈ commutator (FreeGroup (Fin (m + 1))) :=
    (Subgroup.mul_mem_cancel_right _ (inv_mem (map_mem_commutator _ hw))).1 hvw
  set L := inclusion (m + 1).le_succ (FreeGroup.lift (lastLoop m) w) with hL
  set L' := inclusion (m + 3).le_succ (inclusion (m + 2).le_succ L)
  have hL't : Commute L' t ∧ Commute L' r := by
    simp only [L', hL, inclusion_inclusion]
    exact ⟨inclusion_commute_natGen _ le_rfl _, inclusion_commute_natGen _ (by omega) _⟩
  have hG' : G = L' * outerLoop (m + 2) (FreeGroup.map Fin.castSucc v) := by
    rw [outerLoop_eq_conj, ← outerLoop_eq_lift, outerLoop_eq_conj, hG]
    simp only [Q, hv, map_mul, map_inv, hti, L']
    rw [show r * t * (L' * inclusion _ (inclusion _ (FreeGroup.lift (lastLoop (m + 1)) v))) =
        L' * (r * t) * inclusion _ (inclusion _ (FreeGroup.lift (lastLoop (m + 1)) v)) by
      rw [← mul_assoc, ← (hL't.2.mul_right hL't.1).eq]]
    simp only [mul_assoc, mul_inv_rev]
    rfl
  have hring := closureClass_ring (β' * L) hvc (φ ∘ toPerm σ₂)
  rw [mul_assoc β', hL, ← hv] at hring
  rw [← closureClass_conj (β * pairLoop m w) σ₂ φ,
    show σ₂⁻¹ * (β * pairLoop m w) * σ₂ = β' * pairLoop m w by
      rw [hβ', mul_assoc, mul_assoc β,
        show pairLoop m w * σ₂ = σ₂ * pairLoop m w from (pairLoop_commute_natGen w).eq]
      group,
    ← hring]
  congr 1
  rw [map_mul, map_mul, hG']
  have hA' : Commute L' ((r ^ 2)⁻¹ * t ^ 2) :=
    ((hL't.2.pow_right 2).inv_right).mul_right (hL't.1.pow_right 2)
  rw [← mul_assoc, ← mul_assoc, mul_assoc c' _ (t ^ 2), mul_assoc c', ← hA'.eq, ← mul_assoc]

end Canon.BraidGroup
