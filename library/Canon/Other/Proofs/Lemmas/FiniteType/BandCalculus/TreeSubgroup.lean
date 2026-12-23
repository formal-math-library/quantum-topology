import Canon.Other.Proofs.Lemmas.FiniteType.PureBraid.CommutatorLevels

/-!
# The subgroups of trees

The commutators of the braids of one degree with the loops of a further strand generate, as a
normal subgroup, the braids of the next degree. These subgroups descend, are closed under adding
straight strands and contain the braids of the trees.

## Main definitions

* `Canon.BraidGroup.treeSubgroup`: the subgroup of a degree in each braid group.
* `Canon.BraidGroup.loopTerm`: the part of it on the loops of the last strand.
* `Canon.BraidGroup.insertBeforeLast`: a straight strand inserted before the last one.
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement

variable {m : ℕ}

/-! ### Loops of the last strand -/

theorem toPerm_lastLoops (f : FreeGroup (Fin m)) : toPerm (lastLoops m f) = 1 := by
  rw [lastLoops, ← ofCombed_inl, toPerm_ofCombed_inl]

theorem lastLoops_range_le_pure : (lastLoops m).range ≤ pureBraidGroup (m + 1) := by
  rintro _ ⟨f, rfl⟩
  exact MonoidHom.mem_ker.2 (toPerm_lastLoops f)

theorem conj_inclusion_mem_range {g : BraidGroup (m + 1)} (hg : g ∈ (lastLoops m).range)
    (b : BraidGroup m) :
    inclusion m.le_succ b * g * (inclusion m.le_succ b)⁻¹ ∈ (lastLoops m).range := by
  obtain ⟨f, rfl⟩ := hg
  exact ⟨loopAction b f, lastLoops_loopAction b f⟩

/-- A braid keeping the last position is a loop of the last strand and a braid on the others. -/
theorem exists_lastLoops_mul_inclusion {x : BraidGroup (m + 1)}
    (hx : toPerm x (Fin.last m) = Fin.last m) :
    ∃ f b, lastLoops m f * inclusion m.le_succ b = x := by
  obtain ⟨h, rfl⟩ := exists_ofCombed_of_fixes_last m hx
  refine ⟨h.left, h.right, ?_⟩
  conv_rhs => rw [← SemidirectProduct.inl_left_mul_inr_right h]
  rw [map_mul, ofCombed_inl, ofCombed_inr]
  rfl

/-- Only the trivial braid is a loop of the last strand and avoids it. -/
theorem eq_one_of_mem_range_of_eq_inclusion {g : BraidGroup (m + 1)}
    (hg : g ∈ (lastLoops m).range) {b : BraidGroup m} (hb : g = inclusion m.le_succ b) : g = 1 := by
  obtain ⟨f, rfl⟩ := hg
  have h := coordinates_ofCombed m (SemidirectProduct.inl f)
  rw [ofCombed_inl, show FreeGroup.lift (lastLoop m) f = lastLoops m f from rfl, hb,
    ← ofCombed_inr, coordinates_ofCombed, Prod.mk.injEq] at h
  have hb₁ : b = 1 := by simpa using congrArg SemidirectProduct.right h.1
  rw [hb, hb₁, map_one]

/-- Under a straight strand the loops around it are moved by one generator. -/
theorem lastLoop_castSucc (k : Fin m) : lastLoop (m + 1) k.castSucc =
    natGen (m + 2) m * inclusion (m + 1).le_succ (lastLoop m k) * (natGen (m + 2) m)⁻¹ := by
  have hn : ∀ i, i < m → inclusion (m + 1).le_succ (natGen (m + 1) i) = natGen (m + 2) i :=
    fun i hi => by rw [natGen_of_lt (show i < m + 1 - 1 from hi), inclusion_σ, natGen_of_lt]
  have ht : toLast (m + 1) (k + 1) =
      natGen (m + 2) m * inclusion (m + 1).le_succ (toLast m (k + 1)) := by
    rw [toLast_eq_mul (show (k : ℕ) + 1 ≤ m from k.2) m.le_succ,
      toLast_succ _ (show m < m + 1 by omega), toLast_of_le _ le_rfl, one_mul]
  rw [lastLoop, lastLoop, Fin.val_castSucc, ht, map_mul, map_mul, map_inv, map_pow, hn k k.2]
  group

theorem lastLoop_last : lastLoop (m + 1) (Fin.last m) = natGen (m + 2) m ^ 2 := by
  simp [lastLoop, toLast_of_le]

/-- A loop of the last strand is carried to a later one by a braid on the other strands that
fixes all loops after that one. -/
theorem exists_loopAction_of_le {k j : Fin m} (h : k ≤ j) :
    ∃ b, loopAction b (FreeGroup.of k) = FreeGroup.of j ∧
      ∀ i, j < i → loopAction b (FreeGroup.of i) = FreeGroup.of i := by
  suffices key : ∀ d (k j : Fin m), (k : ℕ) + d = j → ∃ b,
      loopAction b (FreeGroup.of k) = FreeGroup.of j ∧
        ∀ i, j < i → loopAction b (FreeGroup.of i) = FreeGroup.of i from
    key ((j : ℕ) - k) k j (by have : (k : ℕ) ≤ j := h; omega)
  intro d
  induction d with
  | zero => exact fun k j e => ⟨1, by simp [Fin.ext (by omega : (k : ℕ) = j)], by simp⟩
  | succ d ih =>
    intro k j e
    obtain ⟨b, hb, hfix⟩ := ih k ⟨k + d, by omega⟩ rfl
    set s : Fin (m - 1) := ⟨k + d, by omega⟩
    refine ⟨σ s * b, ?_, fun i hi => ?_⟩
    · rw [map_mul, MulAut.mul_apply, hb, loopAction_σ_of,
        show (⟨k + d, _⟩ : Fin m) = left s from rfl, artinImageInv_left]
      exact congrArg _ (Fin.ext (by simp [s, right]; omega))
    · have hi' : (j : ℕ) < i := hi
      rw [map_mul, MulAut.mul_apply, hfix i (show (k : ℕ) + d < i by omega), loopAction_σ_of,
        artinImageInv_of_ne] <;> simp [s, left, right, Fin.ext_iff] <;> omega

/-! ### The subgroups -/

/-- The subgroup generated, as a normal one, by the commutators of degree `d`. -/
def treeSubgroup : ℕ → ∀ m, Subgroup (BraidGroup m)
  | 0, m => pureBraidGroup m
  | _ + 1, 0 => ⊥
  | d + 1, m + 1 => Subgroup.normalClosure
      (⁅(treeSubgroup d m).map (inclusion m.le_succ), (lastLoops m).range⁆ :
        Subgroup (BraidGroup (m + 1)))

/-- The part of a degree on the loops of the last of `m + 1` strands. -/
def loopTerm : ℕ → ∀ m, Subgroup (BraidGroup (m + 1))
  | 0, m => (lastLoops m).range
  | d + 1, m => ⁅(treeSubgroup d m).map (inclusion m.le_succ), (lastLoops m).range⁆

instance treeSubgroup_normal (d m : ℕ) : (treeSubgroup d m).Normal :=
  match d, m with
  | 0, _ => MonoidHom.normal_ker _
  | _ + 1, 0 => Subgroup.normal_bot
  | _ + 1, _ + 1 => Subgroup.normalClosure_normal

theorem commutator_mem_loopTerm {d : ℕ} {y : BraidGroup m} (hy : y ∈ treeSubgroup d m)
    {g : BraidGroup (m + 1)} (hg : g ∈ (lastLoops m).range) :
    ⁅inclusion m.le_succ y, g⁆ ∈ loopTerm (d + 1) m :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_map_of_mem _ hy) hg

theorem loopTerm_le_range : ∀ (d m : ℕ), loopTerm d m ≤ (lastLoops m).range
  | 0, _ => le_rfl
  | _ + 1, m => Subgroup.commutator_le.2 fun a ha g hg => by
      obtain ⟨y, -, rfl⟩ := ha
      exact mul_mem (conj_inclusion_mem_range hg y) (inv_mem hg)

theorem commutator_mem_treeSubgroup {d : ℕ} {y : BraidGroup m} (hy : y ∈ treeSubgroup d m)
    (f : FreeGroup (Fin m)) :
    ⁅inclusion m.le_succ y, lastLoops m f⁆ ∈ treeSubgroup (d + 1) (m + 1) :=
  Subgroup.subset_normalClosure (commutator_mem_loopTerm hy ⟨f, rfl⟩)

/-- A straight strand keeps the degree. -/
theorem inclusion_mem_treeSubgroup : ∀ {d m : ℕ} {y : BraidGroup m}, y ∈ treeSubgroup d m →
    inclusion m.le_succ y ∈ treeSubgroup d (m + 1)
  | 0, m, y, hy => inclusion_mem_pure _ hy
  | d + 1, 0, y, hy => by
    rw [Subgroup.mem_bot.1 hy, map_one]
    exact one_mem _
  | d + 1, m + 1, y, hy => by
    suffices h : treeSubgroup (d + 1) (m + 1) ≤ (treeSubgroup (d + 1) (m + 2)).comap
        (inclusion (m + 1).le_succ) from h hy
    refine Subgroup.normalClosure_le_normal (Subgroup.commutator_le.2 fun a ha g hg => ?_)
    obtain ⟨z, hz, rfl⟩ := ha
    obtain ⟨f, rfl⟩ := hg
    set s := natGen (m + 2) m
    set Z := inclusion (m + 1).le_succ (inclusion m.le_succ z)
    have hc : Commute Z s := by
      rw [show Z = inclusion (show m ≤ m + 2 by omega) z from inclusion_inclusion _ _ z]
      exact commute_inclusion _ (fun a ha => commute_natGen (Or.inl (by omega))) z
    obtain ⟨f', hf'⟩ : s * inclusion (m + 1).le_succ (lastLoops m f) * s⁻¹ ∈
        (lastLoops (m + 1)).range := by
      suffices h : (lastLoops m).range ≤ (lastLoops (m + 1)).range.comap
          ((MulAut.conj s).toMonoidHom.comp (inclusion (m + 1).le_succ)) from h ⟨f, rfl⟩
      rw [lastLoops, FreeGroup.range_lift_eq_closure, Subgroup.closure_le]
      rintro _ ⟨k, rfl⟩
      exact ⟨FreeGroup.of k.castSucc, by simp [lastLoops, lastLoop_castSucc, s]⟩
    rw [Subgroup.mem_comap, map_commutatorElement]
    have e : ⁅Z, inclusion (m + 1).le_succ (lastLoops m f)⁆ =
        s⁻¹ * ⁅Z, lastLoops (m + 1) f'⁆ * (s⁻¹)⁻¹ := by
      have hZ : s⁻¹ * Z * s = Z := by rw [mul_assoc, hc.eq]; group
      rw [hf']
      conv_lhs => rw [← hZ]
      simp only [commutatorElement_def]
      group
    rw [e]
    exact (treeSubgroup_normal _ _).conj_mem _
      (commutator_mem_treeSubgroup (inclusion_mem_treeSubgroup hz) f') _

/-- The degrees descend. -/
theorem treeSubgroup_succ_le : ∀ (d m : ℕ), treeSubgroup (d + 1) m ≤ treeSubgroup d m
  | _, 0 => bot_le
  | 0, m + 1 => Subgroup.normalClosure_le_normal fun _ hx =>
      lastLoops_range_le_pure (loopTerm_le_range 1 m hx)
  | d + 1, m + 1 => Subgroup.normalClosure_mono (Subgroup.commutator_mono
      (Subgroup.map_mono (treeSubgroup_succ_le d m)) le_rfl)

theorem treeSubgroup_le_pure : ∀ (d m : ℕ), treeSubgroup d m ≤ pureBraidGroup m
  | 0, _ => le_rfl
  | d + 1, m => (treeSubgroup_succ_le d m).trans (treeSubgroup_le_pure d m)

/-- The braid of a tree lies in its degree. -/
theorem ofWord_mem_treeSubgroup {n : ℕ} {x : BraidWord (n + 2)} (hx : BraidWord.IsTreeWord n x) :
    ofWord x ∈ treeSubgroup n (n + 2) := by
  induction hx with
  | clasp => exact MonoidHom.mem_ker.2 BraidWord.IsTreeWord.clasp.isPure
  | @grow n x hx i ih =>
    rw [BraidWord.ofWord_grow]
    simpa [lastLoops] using commutator_mem_treeSubgroup ih (FreeGroup.of i)

/-! ### Normality on the loops -/

/-- The part on the loops is normal among the braids keeping the last position. -/
theorem conj_mem_loopTerm : ∀ {d : ℕ} {g : BraidGroup (m + 1)}, g ∈ loopTerm d m →
    ∀ {x : BraidGroup (m + 1)}, toPerm x (Fin.last m) = Fin.last m →
      x * g * x⁻¹ ∈ loopTerm d m := by
  intro d g hg x hx
  obtain ⟨f, b, rfl⟩ := exists_lastLoops_mul_inclusion hx
  suffices key : ∀ c, c ∈ (lastLoops m).range ∨ c ∈ (inclusion m.le_succ).range →
      ∀ g ∈ loopTerm d m, c * g * c⁻¹ ∈ loopTerm d m by
    have := key _ (Or.inl ⟨f, rfl⟩) _ (key _ (Or.inr ⟨b, rfl⟩) g hg)
    simpa [mul_assoc] using this
  clear! f b g
  intro c hc
  cases d with
  | zero =>
    intro g hg
    rcases hc with hc | ⟨b, rfl⟩
    · exact mul_mem (mul_mem hc hg) (inv_mem hc)
    · exact conj_inclusion_mem_range hg b
  | succ d =>
    suffices h : loopTerm (d + 1) m ≤ Subgroup.comap (MulAut.conj c).toMonoidHom
        (loopTerm (d + 1) m) from fun g hg => h hg
    refine Subgroup.commutator_le.2 fun a ha h hh => ?_
    obtain ⟨y, hy, rfl⟩ := ha
    show c * ⁅inclusion m.le_succ y, h⁆ * c⁻¹ ∈ loopTerm (d + 1) m
    rcases hc with hc | ⟨b, rfl⟩
    · rw [show c * ⁅inclusion m.le_succ y, h⁆ * c⁻¹ = ⁅inclusion m.le_succ y, c⁆⁻¹ *
          ⁅inclusion m.le_succ y, c * h⁆ by simp only [commutatorElement_def]; group]
      exact mul_mem (inv_mem (commutator_mem_loopTerm hy hc))
        (commutator_mem_loopTerm hy (mul_mem hc hh))
    · rw [show inclusion m.le_succ b * ⁅inclusion m.le_succ y, h⁆ * (inclusion m.le_succ b)⁻¹ =
          ⁅inclusion m.le_succ (b * y * b⁻¹),
            inclusion m.le_succ b * h * (inclusion m.le_succ b)⁻¹⁆ by
        simp only [commutatorElement_def, map_mul, map_inv]; group]
      exact commutator_mem_loopTerm ((treeSubgroup_normal d m).conj_mem y hy b)
        (conj_inclusion_mem_range hh b)

/-- Two loops commute up to commutators of pure braids with loops. -/
theorem commutator_range_le_loopTerm :
    ⁅(lastLoops m).range, (lastLoops m).range⁆ ≤ loopTerm 1 m := by
  set P : FreeGroup (Fin m) → FreeGroup (Fin m) → Prop := fun f g =>
    ⁅lastLoops m f, lastLoops m g⁆ ∈ loopTerm 1 m
  have hsymm : ∀ {f g}, P f g → P g f := fun {f g} h => by
    have := inv_mem h
    rwa [commutatorElement_inv] at this
  have hb : ∀ (b : BraidGroup m) {f g}, P f g → P (loopAction b f) (loopAction b g) :=
    fun b f g h => by
      have := conj_mem_loopTerm h (x := inclusion m.le_succ b) (toPerm_inclusion_last m b)
      rw [conjugate_commutatorElement, ← lastLoops_loopAction, ← lastLoops_loopAction] at this
      exact this
  have hadj : ∀ k j : Fin m, (k : ℕ) + 1 = j → P (FreeGroup.of k) (FreeGroup.of j) := by
    intro k j e
    have he : (k : ℕ) < m - 1 := by omega
    have hl : left (⟨k, he⟩ : Fin (m - 1)) = k := rfl
    have hr : right (⟨k, he⟩ : Fin (m - 1)) = j := Fin.ext e
    have := commutator_mem_loopTerm (d := 0) (y := σ (⟨k, he⟩ : Fin (m - 1)) ^ 2)
      (MonoidHom.mem_ker.2 (by rw [map_pow, toPerm_σ, pow_two, Equiv.swap_mul_self]))
      ⟨FreeGroup.of k, rfl⟩
    have e₂ : loopAction (σ (⟨k, he⟩ : Fin (m - 1)) ^ 2) (FreeGroup.of k) =
        (FreeGroup.of j)⁻¹ * FreeGroup.of k * FreeGroup.of j := by
      rw [map_pow, pow_two, MulAut.mul_apply, show FreeGroup.of k =
          FreeGroup.of (left (⟨k, he⟩ : Fin (m - 1))) from rfl,
        loopAction_σ_of, artinImageInv_left, loopAction_σ_of, artinImageInv_right, hr]
    rw [commutatorElement_def, ← lastLoops_loopAction, e₂] at this
    refine hsymm ?_
    show ⁅_, _⁆ ∈ _
    have h' := conj_mem_loopTerm this (x := lastLoops m (FreeGroup.of j))
      (by rw [toPerm_lastLoops]; rfl)
    have := inv_mem h'
    convert this using 1
    simp only [commutatorElement_def, map_mul, map_inv]
    group
  have hgen : ∀ k j : Fin m, P (FreeGroup.of k) (FreeGroup.of j) := by
    suffices h : ∀ k j : Fin m, k < j → P (FreeGroup.of k) (FreeGroup.of j) from fun k j => by
      rcases lt_trichotomy k j with l | rfl | l
      · exact h k j l
      · simp [P]
      · exact hsymm (h j k l)
    intro k j l
    have hl : (k : ℕ) < j := l
    obtain ⟨b, hk, hfix⟩ := exists_loopAction_of_le
      (show k ≤ ⟨(j : ℕ) - 1, by omega⟩ from show (k : ℕ) ≤ (j : ℕ) - 1 by omega)
    have hj := hfix j (show (j : ℕ) - 1 < j by omega)
    have := hb b⁻¹ (hadj ⟨(j : ℕ) - 1, by omega⟩ j (show (j : ℕ) - 1 + 1 = j by omega))
    have hcancel : ∀ f, loopAction b⁻¹ (loopAction b f) = f := fun f => by
      rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply]
    rw [← hk, hcancel] at this
    have hj' := hcancel (FreeGroup.of j)
    rw [hj] at hj'
    rwa [hj'] at this
  refine Subgroup.commutator_le.2 fun a ha b hb' => ?_
  have step : ∀ a ∈ (lastLoops m).range,
      (∀ k, ⁅a, lastLoop m k⁆ ∈ loopTerm 1 m) → ∀ b ∈ (lastLoops m).range,
        ⁅a, b⁆ ∈ loopTerm 1 m := by
    intro a _ h b hb
    rw [lastLoops, FreeGroup.range_lift_eq_closure] at hb
    induction hb using Subgroup.closure_induction with
    | mem b hb => obtain ⟨k, rfl⟩ := hb; exact h k
    | one => simp
    | mul b c hb _ ihb ihc =>
      rw [show ⁅a, b * c⁆ = ⁅a, b⁆ * (b * ⁅a, c⁆ * b⁻¹) by simp only [commutatorElement_def]; group]
      refine mul_mem ihb (conj_mem_loopTerm ihc ?_)
      rw [MonoidHom.mem_ker.1 (lastLoops_range_le_pure
        (show b ∈ (lastLoops m).range by rwa [lastLoops, FreeGroup.range_lift_eq_closure]))]
      rfl
    | inv b hb ih =>
      rw [show ⁅a, b⁻¹⁆ = b⁻¹ * ⁅a, b⁆⁻¹ * (b⁻¹)⁻¹ by simp only [commutatorElement_def]; group]
      refine conj_mem_loopTerm (inv_mem ih) ?_
      rw [map_inv, MonoidHom.mem_ker.1 (lastLoops_range_le_pure
        (show b ∈ (lastLoops m).range by rwa [lastLoops, FreeGroup.range_lift_eq_closure]))]
      rfl
  refine step a ha (fun k => ?_) b hb'
  have := inv_mem (step _ ⟨FreeGroup.of k, rfl⟩
    (fun j => by simpa [P, lastLoops] using hgen k j) a ha)
  simpa [lastLoops] using this

/-! ### A straight strand before the last one -/

/-- A straight strand inserted before the last one. -/
def insertBeforeLast (m : ℕ) : BraidGroup m →* BraidGroup (m + 1) :=
  (MulAut.conj (natGen (m + 1) (m - 1))).toMonoidHom.comp (inclusion m.le_succ)

theorem insertBeforeLast_mem_treeSubgroup {d : ℕ} {z : BraidGroup m}
    (hz : z ∈ treeSubgroup d m) : insertBeforeLast m z ∈ treeSubgroup d (m + 1) :=
  (treeSubgroup_normal _ _).conj_mem _ (inclusion_mem_treeSubgroup hz) _

end Canon.BraidGroup
