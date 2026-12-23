import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.SlotTrees
import Canon.Other.Proofs.Lemmas.FiniteType.BandCalculus.TreeDoubling

/-!
# Doubling and trees on sets of slots

When the last strand is doubled, the excess of a tree on a set of positions is a product of trees
on the same set with the new position added and, if the set contains the last position, on the set
with this position replaced by the new one.

## Main definitions

* `Canon.BraidGroup.doubledSupports`: the two sets.

## Main results

* `Canon.BraidGroup.doublingExcess_mem_slotSubgroup`
-/

noncomputable section

namespace Canon.BraidGroup

open scoped commutatorElement
open BraidWord (IsTreeWord brunnianWord)

variable {N k : ℕ}

/-- The positions with the new one added and, if the last is among them, with the new one in its
place. -/
def doubledSupports (S : Finset (Fin (N + 1))) : Set (Finset (Fin (N + 2))) :=
  {T | T = insertLast S ∨ Fin.last N ∈ S ∧ T = insertLast (S.erase (Fin.last N))}

theorem image_mem_doubledSupports {S : Finset (Fin (N + 1))} {T : Finset (Fin (N + 2))}
    (hT : T ∈ doubledSupports S) (b : BraidGroup N) :
    T.image (toPerm (inclusion (N + 1).le_succ (inclusion N.le_succ b))) ∈
      doubledSupports (S.image (toPerm (inclusion N.le_succ b))) := by
  rcases hT with rfl | ⟨hS, rfl⟩
  · exact .inl (image_insertLast _ _)
  · refine .inr ⟨Finset.mem_image.2 ⟨_, hS, toPerm_inclusion_last N b⟩, ?_⟩
    rw [image_insertLast, Finset.image_erase (toPerm _).injective, toPerm_inclusion_last]

/-- Adding a position other than the last to a set and to a set of its double. -/
theorem insert_mem_doubledSupports {S : Finset (Fin (N + 1))} {T : Finset (Fin (N + 2))}
    (hT : T ∈ doubledSupports S) {q : Fin (N + 1)} (hq : q ≠ Fin.last N) (hqS : q ∉ S) :
    q.castSucc ∉ T ∧ insert q.castSucc T ∈ doubledSupports (insert q S) := by
  have h : ∀ R : Finset (Fin (N + 1)),
      insert q.castSucc (insertLast R) = insertLast (insert q R) := fun R => by
    rw [insertLast, insertLast, Finset.map_insert, Finset.insert_comm]
    rfl
  have h' : ∀ R : Finset (Fin (N + 1)), q ∉ R → q.castSucc ∉ insertLast R := fun R hR => by
    simp [insertLast, hR]
  rcases hT with rfl | ⟨hS, rfl⟩
  · exact ⟨h' S hqS, .inl (h S)⟩
  · refine ⟨h' _ fun e => hqS (Finset.mem_of_mem_erase e), .inr ⟨Finset.mem_insert_of_mem hS, ?_⟩⟩
    rw [h, Finset.erase_insert_of_ne hq]

/-- The excess of a conjugate. -/
theorem doublingExcess_conj {p g : BraidGroup (N + 1)} (hp : toPerm p (Fin.last N) = Fin.last N)
    (hg : toPerm g (Fin.last N) = Fin.last N) :
    doublingExcess N (p * g * p⁻¹) =
      doublingExcess N p * (inclusion (N + 1).le_succ p * doublingExcess N g *
        (inclusion (N + 1).le_succ p)⁻¹) * (doublingExcess N p)⁻¹ *
      ⁅doublingExcess N p, inclusion (N + 1).le_succ (p * g * p⁻¹)⁆ := by
  have hp' : toPerm p⁻¹ (Fin.last N) = Fin.last N := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hp]
  rw [doublingExcess_mul _ hp', doublingExcess_mul _ hg, doublingExcess_inv hp]
  simp only [commutatorElement_def, map_mul, map_inv]
  group

/-- Commutators of an excess with a tree lie on the tree with the new position. -/
theorem IsSlotTree.commutator_excess_mem {S : Finset (Fin (N + 1))} {g x : BraidGroup (N + 1)}
    (hg : IsSlotTree S g) (hx : toPerm x (Fin.last N) = Fin.last N) :
    ⁅doublingExcess N x, inclusion (N + 1).le_succ g⁆ ∈ slotSubgroup (doubledSupports S) := by
  rw [← commutatorElement_inv]
  exact slotSubgroup_mono (Set.singleton_subset_iff.2 (Or.inl rfl))
    (inv_mem (hg.commutator_lastLoops_mem (doublingExcess_mem_range hx)))

/-- The bound on the excess of a tree passes to conjugates keeping the last position. -/
theorem IsSlotTree.doublingExcess_conj_mem {S : Finset (Fin (N + 1))} {g : BraidGroup (N + 1)}
    (hg : IsSlotTree S g) (hE : doublingExcess N g ∈ slotSubgroup (doubledSupports S))
    {v : BraidGroup (N + 1)} (hv : toPerm v (Fin.last N) = Fin.last N) :
    doublingExcess N (v * g * v⁻¹) ∈
      slotSubgroup (doubledSupports (S.image (toPerm v))) := by
  obtain ⟨f, b, rfl⟩ := exists_lastLoops_mul_inclusion hv
  set J := inclusion N.le_succ b
  set g₁ := J * g * J⁻¹ with hg₁
  have hJ : toPerm J (Fin.last N) = Fin.last N := toPerm_inclusion_last N b
  have hl : toPerm (lastLoops N f) (Fin.last N) = Fin.last N := by
    rw [toPerm_lastLoops]; rfl
  have hπ : toPerm (lastLoops N f * J) = toPerm J := by
    rw [map_mul, toPerm_lastLoops, one_mul]
  have hgl : toPerm g₁ (Fin.last N) = Fin.last N := by
    rw [(hg.conj J).toPerm_eq_one]; rfl
  have e₁ : doublingExcess N g₁ ∈ slotSubgroup (doubledSupports (S.image (toPerm J))) := by
    rw [hg₁, doublingExcess_conj hJ (by rw [hg.toPerm_eq_one]; rfl), doublingExcess_inclusion]
    simpa using conj_mem_slotSubgroup _ (fun T hT => image_mem_doubledSupports hT b) hE
  rw [hπ, show lastLoops N f * J * g * (lastLoops N f * J)⁻¹ =
    lastLoops N f * g₁ * (lastLoops N f)⁻¹ by rw [hg₁]; group, doublingExcess_conj hl hgl]
  refine mul_mem (pure_conj_mem_slotSubgroup (toPerm_doublingExcess (toPerm_lastLoops f))
    (pure_conj_mem_slotSubgroup (toPerm_inclusion _ _ (toPerm_lastLoops f)) e₁)) ?_
  have h := ((hg.conj J).conj (lastLoops N f)).commutator_excess_mem hl
  rw [toPerm_lastLoops, Equiv.Perm.coe_one, Finset.image_id] at h
  exact h

/-- The excess of a tree avoiding the last position. -/
theorem IsSlotTree.doublingExcess_mem_of_not_mem {S : Finset (Fin (N + 1))}
    {g : BraidGroup (N + 1)} (hg : IsSlotTree S g) (hS : Fin.last N ∉ S) :
    doublingExcess N g ∈ slotSubgroup (doubledSupports S) := by
  obtain ⟨p, S₀, g₀, hp, hg₀, rfl, rfl⟩ := hg.exists_inclusion_of_not_mem hS
  have h : IsSlotTree (S₀.map Fin.castSuccEmb) (inclusion N.le_succ g₀) :=
    hg₀.inclusion_castLE N.le_succ
  simpa [hp] using h.doublingExcess_conj_mem
    (by rw [doublingExcess_inclusion]; exact one_mem _) (v := p) (by rw [hp]; rfl)

/-- The excess of the top clasp is a clasp with the new position. -/
theorem isSlotTree_doublingExcess_top (k : ℕ) :
    IsSlotTree {(Fin.last k).castSucc.castSucc, Fin.last (k + 2)}
      (doublingExcess (k + 1) (lastLoop (k + 1) (Fin.last k))) := by
  have h := (isSlotTree_lastLoop (Fin.last (k + 1))).conj (natGen (k + 3) k)
  rw [lastLoop_last, doublingExcess_natGen_sq, ← lastLoop_last]
  convert h using 1
  rw [Finset.image_insert, Finset.image_singleton, toPerm_natGen (k + 2) (by omega),
    show (Fin.last (k + 1)).castSucc = (⟨k + 1, by omega⟩ : Fin (k + 3)) from rfl,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]; omega)
      (by simp [Fin.ext_iff])]
  rfl

/-- A tree avoiding the last position and the clasp of the next two give trees on all of them. -/
theorem IsSlotTree.commutator_inclusion_top {S : Finset (Fin (N + 1))} {g : BraidGroup (N + 1)}
    (hg : IsSlotTree S g) (hS : Fin.last N ∉ S) :
    ⁅inclusion (N + 1).le_succ g, lastLoop (N + 1) (Fin.last N)⁆ ∈
      slotSubgroup {insertLast (insert (Fin.last N) S)} := by
  obtain ⟨p, S₀, g₀, hp, hg₀, rfl, rfl⟩ := hg.exists_inclusion_of_not_mem hS
  obtain ⟨f, b, rfl⟩ := exists_lastLoops_mul_inclusion (x := p) (by rw [hp]; rfl)
  have hb : toPerm b = 1 := Equiv.ext fun j => Fin.castSucc_injective _ <| by
    rw [← toPerm_inclusion_castSucc]
    rw [map_mul, toPerm_lastLoops, one_mul] at hp
    rw [hp]
    rfl
  have hg₁ : IsSlotTree S₀ (b * g₀ * b⁻¹) := by simpa [hb] using hg₀.conj b
  set y := inclusion N.le_succ (b * g₀ * b⁻¹) with hy
  set J := inclusion (N + 1).le_succ
  set l := lastLoop (N + 1) (Fin.last N)
  have hc : ⁅lastLoops N f, y⁆ ∈ slotSubgroup {insertLast S₀} := by
    rw [← commutatorElement_inv]
    exact inv_mem (hg₁.commutator_lastLoops_mem ⟨f, rfl⟩)
  have hcomm : Commute (J y) l := by
    rw [hy, inclusion_inclusion]
    refine commute_inclusion _ (fun a ha => ?_) _
    rw [show l = natGen (N + 2) N ^ 2 from lastLoop_last]
    exact (commute_natGen (Or.inl (by omega))).pow_right 2
  have e : J (lastLoops N f * inclusion N.le_succ b * inclusion N.le_succ g₀ *
      (lastLoops N f * inclusion N.le_succ b)⁻¹) = J ⁅lastLoops N f, y⁆ * J y := by
    rw [← map_mul]
    simp only [hy, commutatorElement_def, map_mul, map_inv]
    group
  have h := commutator_lastLoops_mem_slotSubgroup hc (l := l)
    ⟨FreeGroup.of (Fin.last N), by simp [lastLoops, l]⟩
  rw [Set.image_singleton] at h
  rw [e, show ⁅J ⁅lastLoops N f, y⁆ * J y, l⁆ =
    J ⁅lastLoops N f, y⁆ * ⁅J y, l⁆ * (J ⁅lastLoops N f, y⁆)⁻¹ * ⁅J ⁅lastLoops N f, y⁆, l⁆ by
      simp only [commutatorElement_def]; group,
    commutatorElement_eq_one_iff_commute.2 hcomm, mul_one, mul_inv_cancel, one_mul]
  exact h

/-- The excess of a tree grown at the last position. -/
private theorem doublingExcess_commutator_last {S : Finset (Fin (N + 1))} {a : Fin N}
    {U B : BraidGroup (N + 1)} (hU : IsSlotTree S U) (hS : Fin.last N ∉ S)
    (hB : IsSlotTree {a.castSucc, Fin.last N} B)
    (hg : IsSlotTree (insert (Fin.last N) S) ⁅U, B⁆) :
    doublingExcess N ⁅U, B⁆ ∈ slotSubgroup (doubledSupports (insert (Fin.last N) S)) := by
  obtain ⟨p, S₀, U₁, hp, hU₁, rfl, rfl⟩ := hU.exists_inclusion_of_not_mem hS
  set y := inclusion N.le_succ U₁
  set l := p⁻¹ * B * p⁻¹⁻¹ with hl
  have hl₁ : l ∈ (lastLoops N).range :=
    IsSlotTree.mem_range_lastLoops (a := a) (by simpa [l, hp] using hB.conj p⁻¹)
  have e₀ : ⁅p * y * p⁻¹, B⁆ = p * ⁅y, l⁆ * p⁻¹ := by
    rw [conjugate_commutatorElement, hl]; group
  have hg' : IsSlotTree (insert (Fin.last N) (S₀.map Fin.castSuccEmb)) ⁅y, l⁆ := by
    have := hg.conj p⁻¹
    rw [e₀, show p⁻¹ * (p * ⁅y, l⁆ * p⁻¹) * p⁻¹⁻¹ = ⁅y, l⁆ by group] at this
    simpa [hp] using this
  have hyl : toPerm y (Fin.last N) = Fin.last N := toPerm_inclusion_last N U₁
  have hll : toPerm l (Fin.last N) = Fin.last N :=
    fixes_last_of_toPerm_eq_one (MonoidHom.mem_ker.1 (lastLoops_range_le_pure hl₁))
  have hll' : toPerm l⁻¹ (Fin.last N) = Fin.last N := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hll]
  rw [e₀]
  have h := hg'.doublingExcess_conj_mem ?_ (v := p) (fixes_last_of_toPerm_eq_one hp)
  · simpa [hp] using h
  rw [show doublingExcess N ⁅y, l⁆ =
      ⁅inclusion (N + 1).le_succ y, doublingExcess N l⁆ *
        ⁅doublingExcess N l, inclusion (N + 1).le_succ ⁅y, l⁆⁆ by
    rw [commutatorElement_def y l, doublingExcess_mul _ hll', doublingExcess_conj hyl hll,
      doublingExcess_inclusion, doublingExcess_inv hll]
    simp only [commutatorElement_def, map_mul, map_inv]
    group]
  refine mul_mem (slotSubgroup_mono ?_ ((hU₁.inclusion_castLE N.le_succ).commutator_lastLoops_mem
    (doublingExcess_mem_range hll))) (hg'.commutator_excess_mem hll)
  refine Set.singleton_subset_iff.2 (Or.inr ⟨Finset.mem_insert_self _ _, ?_⟩)
  rw [Finset.erase_insert hS]
  rfl

/-- The excess of a tree grown between positions before the last. -/
private theorem doublingExcess_commutator_inner {S : Finset (Fin (N + 1))} {a q : Fin (N + 1)}
    {U B : BraidGroup (N + 1)} (hU : IsSlotTree S U) (haq : a ≠ q) (ha : a ≠ Fin.last N)
    (hq : q ≠ Fin.last N) (hqS : q ∉ S) (hB : IsSlotTree {a, q} B)
    (hg : IsSlotTree (insert q S) ⁅U, B⁆)
    (hE : ∀ w, doublingExcess N (w * U * w⁻¹) ∈
      slotSubgroup (doubledSupports (S.image (toPerm w)))) :
    doublingExcess N ⁅U, B⁆ ∈ slotSubgroup (doubledSupports (insert q S)) := by
  obtain ⟨p, S₁, B₁, hp, hB₁, hS₁, rfl⟩ :=
    hB.exists_inclusion_of_not_mem (by simp [ha.symm, hq.symm])
  set y := inclusion N.le_succ B₁
  set x := p⁻¹ * U * p⁻¹⁻¹ with hx
  have hxl : toPerm x (Fin.last N) = Fin.last N :=
    fixes_last_of_toPerm_eq_one (hU.conj p⁻¹).toPerm_eq_one
  have hyl : toPerm y (Fin.last N) = Fin.last N := toPerm_inclusion_last N B₁
  have hyl' : toPerm y⁻¹ (Fin.last N) = Fin.last N := by
    rw [← map_inv]; exact toPerm_inclusion_last N _
  have hEx : doublingExcess N x ∈ slotSubgroup (doubledSupports S) := by
    simpa [x, hp] using hE p⁻¹
  have e₀ : ⁅U, p * y * p⁻¹⁆ = p * ⁅x, y⁆ * p⁻¹ := by
    rw [conjugate_commutatorElement, hx]; group
  have hg' : IsSlotTree (insert q S) ⁅x, y⁆ := by
    have := hg.conj p⁻¹
    rw [e₀, show p⁻¹ * (p * ⁅x, y⁆ * p⁻¹) * p⁻¹⁻¹ = ⁅x, y⁆ by group] at this
    simpa [hp] using this
  rw [e₀]
  have h := hg'.doublingExcess_conj_mem ?_ (v := p) (fixes_last_of_toPerm_eq_one hp)
  · simpa [hp] using h
  set J := inclusion (N + 1).le_succ
  rw [show doublingExcess N ⁅x, y⁆ = ⁅doublingExcess N x, J ⁅x, y⁆⁆ *
      (J ⁅x, y⁆ * ⁅doublingExcess N x, J y⁆ * (J ⁅x, y⁆)⁻¹) by
    rw [commutatorElement_def x y, doublingExcess_mul _ hyl', doublingExcess_conj hxl hyl,
      doublingExcess_inv hyl, doublingExcess_inclusion]
    simp only [commutatorElement_def, map_mul, map_inv, J]
    group]
  refine mul_mem (hg'.commutator_excess_mem hxl) (pure_conj_mem_slotSubgroup
    (toPerm_inclusion _ _ hg'.toPerm_eq_one) (commutator_mem_slotSubgroup hEx
      (B := {{a.castSucc, q.castSucc}}) (IsSlotTree.mem_slotSubgroup ?_ rfl) fun T hT R hR => ?_))
  · have h := (hB₁.inclusion_castLE N.le_succ).inclusion_castLE (N + 1).le_succ
    have e : S₁.map (Fin.castLEEmb N.le_succ) = {a, q} := hS₁
    rw [e, Finset.map_insert, Finset.map_singleton] at h
    exact h
  · obtain ⟨h₁, h₂⟩ := insert_mem_doubledSupports hT hq hqS
    exact ⟨a.castSucc, q.castSucc, fun e => haq (Fin.castSucc_injective _ e), hR, h₁, h₂⟩

/-- The excess of a tree grown by the top clasp at the position before the last. -/
private theorem doublingExcess_commutator_top {S : Finset (Fin (k + 2))} {U : BraidGroup (k + 2)}
    (hU : IsSlotTree S U) (hk : (Fin.last k).castSucc ∉ S)
    (hg : IsSlotTree (insert (Fin.last k).castSucc S) ⁅U, lastLoop (k + 1) (Fin.last k)⁆)
    (hE : doublingExcess (k + 1) U ∈ slotSubgroup (doubledSupports S)) :
    doublingExcess (k + 1) ⁅U, lastLoop (k + 1) (Fin.last k)⁆ ∈
      slotSubgroup (doubledSupports (insert (Fin.last k).castSucc S)) := by
  set q : Fin (k + 2) := (Fin.last k).castSucc
  set l := lastLoop (k + 1) (Fin.last k)
  set J := inclusion (k + 2).le_succ
  set x := doublingExcess (k + 1) U
  set z := doublingExcess (k + 1) l
  have hUl := fixes_last_of_toPerm_eq_one hU.toPerm_eq_one
  have hll : toPerm l (Fin.last (k + 1)) = Fin.last (k + 1) :=
    fixes_last_of_toPerm_eq_one (toPerm_lastLoop _ _)
  have hll' : toPerm l⁻¹ (Fin.last (k + 1)) = Fin.last (k + 1) := by
    rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hll]
  have hz : toPerm z = 1 := toPerm_doublingExcess (toPerm_lastLoop _ _)
  have hKp : toPerm (J ⁅U, l⁆) = 1 := toPerm_inclusion _ _ hg.toPerm_eq_one
  have hq : q ≠ Fin.last (k + 1) := (Fin.castSucc_lt_last _).ne
  rw [show doublingExcess (k + 1) ⁅U, l⁆ = x * ⁅J U, z⁆ * x⁻¹ * ⁅x, z⁆ *
      (z * (⁅x, J ⁅U, l⁆⁆ * (J ⁅U, l⁆ * ⁅x, J l⁆ * (J ⁅U, l⁆)⁻¹)) * z⁻¹) *
        ⁅z, J ⁅U, l⁆⁆ by
    rw [commutatorElement_def U l, doublingExcess_mul _ hll', doublingExcess_conj hUl hll,
      doublingExcess_inv hll]
    simp only [commutatorElement_def, map_mul, map_inv, J, x, z]
    group]
  refine mul_mem (mul_mem (mul_mem (pure_conj_mem_slotSubgroup
    (toPerm_doublingExcess hU.toPerm_eq_one) ?_) ?_)
    (pure_conj_mem_slotSubgroup hz (mul_mem (hg.commutator_excess_mem hUl)
      (pure_conj_mem_slotSubgroup hKp ?_)))) (hg.commutator_excess_mem hll)
  · set s := natGen (k + 2) k
    have hs : toPerm s = Equiv.swap q (Fin.last (k + 1)) := toPerm_natGen (k + 1) (by omega)
    have hs' : toPerm s⁻¹ = Equiv.swap q (Fin.last (k + 1)) := by
      rw [map_inv, hs, Equiv.swap_inv]
    have hU' := hU.conj s⁻¹
    rw [hs'] at hU'
    have hl' : Fin.last (k + 1) ∉ S.image (Equiv.swap q (Fin.last (k + 1))) := by
      rw [Finset.mem_image]
      rintro ⟨i, hi, e⟩
      rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_right] at e
      exact hk (e ▸ hi)
    have hz' : z = J s * lastLoop (k + 2) (Fin.last (k + 1)) * (J s)⁻¹ := by
      simp only [z, l, J, s, lastLoop_last, doublingExcess_natGen_sq,
        inclusion_natGen (k + 2).le_succ (show k < k + 2 - 1 by omega)]
    have e : ⁅J U, z⁆ =
        J s * ⁅J (s⁻¹ * U * s⁻¹⁻¹), lastLoop (k + 2) (Fin.last (k + 1))⁆ * (J s)⁻¹ := by
      rw [hz']
      simp only [commutatorElement_def, map_mul, map_inv]
      group
    rw [e]
    refine conj_mem_slotSubgroup (J s) ?_ (hU'.commutator_inclusion_top hl')
    rintro T rfl
    refine .inl ?_
    rw [image_insertLast, hs, Finset.image_insert, Equiv.swap_apply_right, Finset.image_image]
    simp [Function.comp_def]
  · refine commutator_mem_slotSubgroup hE
      (IsSlotTree.mem_slotSubgroup (isSlotTree_doublingExcess_top k) (Set.mem_singleton _))
      fun T hT R hR => ?_
    obtain ⟨h₁, h₂⟩ := insert_mem_doubledSupports hT hq hk
    exact ⟨Fin.last (k + 2), q.castSucc, (Fin.castSucc_lt_last _).ne',
      hR.trans (Finset.pair_comm _ _), h₁, h₂⟩
  · refine commutator_mem_slotSubgroup hE (B := {{q.castSucc, (Fin.last (k + 1)).castSucc}})
      (IsSlotTree.mem_slotSubgroup ?_ rfl) fun T hT R hR => ?_
    · have h := (isSlotTree_lastLoop (Fin.last k)).inclusion_castLE (k + 2).le_succ
      rw [Finset.map_insert, Finset.map_singleton] at h
      exact h
    · obtain ⟨h₁, h₂⟩ := insert_mem_doubledSupports hT hq hk
      exact ⟨(Fin.last (k + 1)).castSucc, q.castSucc,
        fun e => hq (Fin.castSucc_injective _ e).symm, hR.trans (Finset.pair_comm _ _), h₁, h₂⟩

/-- The excess of a placed tree word. -/
private theorem doublingExcess_placed_mem {n : ℕ} {x : BraidWord (n + 2)} (hx : IsTreeWord n x) :
    ∀ {N : ℕ} (h : n + 2 ≤ N + 1) (u : BraidGroup (N + 1)),
      doublingExcess N (u * inclusion h (ofWord x) * u⁻¹) ∈ slotSubgroup
        (doubledSupports (Finset.univ.image fun j => toPerm u (Fin.castLE h j))) := by
  induction hx with
  | clasp =>
    intro N h u
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    set S := Finset.univ.image fun j => toPerm u (Fin.castLE h j) with hS
    have hg : IsSlotTree S (u * inclusion h (ofWord (brunnianWord 0)) * u⁻¹) :=
      ⟨0, h, _, u, .clasp, hS, rfl⟩
    by_cases hlast : Fin.last (k + 1) ∈ S
    swap
    · exact hg.doublingExcess_mem_of_not_mem hlast
    have hcard : S.card = 2 := by
      rw [hS, Finset.card_image_of_injective _
        (show Function.Injective fun j => toPerm u (Fin.castLE h j) from
          (toPerm u).injective.comp (Fin.castLE_injective h))]
      simp
    obtain ⟨a, ha⟩ : ∃ a : Fin (k + 1), S = {a.castSucc, Fin.last (k + 1)} := by
      obtain ⟨c, hc⟩ := Finset.card_eq_one.1
        (show (S.erase (Fin.last (k + 1))).card = 1 by rw [Finset.card_erase_of_mem hlast, hcard])
      have hne : c ≠ Fin.last (k + 1) :=
        Finset.ne_of_mem_erase (hc ▸ Finset.mem_singleton_self c)
      refine ⟨c.castPred hne, ?_⟩
      rw [Fin.castSucc_castPred, ← Finset.insert_erase hlast, hc, Finset.pair_comm]
    obtain ⟨b, -, hb⟩ := exists_upper_toPerm_eq (d := 0) (Equiv.swap (Fin.last k) a) (by simp)
    set J := inclusion (k + 1).le_succ b
    have hl := (isSlotTree_lastLoop (Fin.last k)).conj J
    rw [Finset.image_insert, Finset.image_singleton, toPerm_inclusion_castSucc,
      toPerm_inclusion_last, hb, Equiv.swap_apply_left] at hl
    obtain ⟨p, hp, e⟩ := (ha ▸ hg).exists_conj_of_pair (Fin.castSucc_lt_last a).ne hl
    rw [e, ha]
    have hv : toPerm (p * J) (Fin.last (k + 1)) = Fin.last (k + 1) := by
      rw [map_mul, hp, one_mul, toPerm_inclusion_last]
    have h0 := (isSlotTree_lastLoop (Fin.last k)).doublingExcess_conj_mem (v := p * J) ?_ hv
    · rw [map_mul, hp, one_mul, Finset.image_insert, Finset.image_singleton,
        toPerm_inclusion_castSucc, toPerm_inclusion_last, hb, Equiv.swap_apply_left] at h0
      simpa [mul_assoc] using h0
    refine (isSlotTree_doublingExcess_top k).mem_slotSubgroup (Or.inr ⟨by simp, ?_⟩)
    rw [Finset.pair_comm ((Fin.last k).castSucc), Finset.erase_insert (by
      simpa using (Fin.castSucc_lt_last (Fin.last k)).ne'), insertLast, Finset.map_singleton,
      Finset.pair_comm]
    rfl
  | @grow n x hx i ih =>
    intro N h u
    have h₂ : n + 2 ≤ N + 1 := by omega
    set f : Fin (n + 3) → Fin (N + 1) := fun j => toPerm u (Fin.castLE h j) with hf
    have hinj : Function.Injective f := (toPerm u).injective.comp (Fin.castLE_injective h)
    set S := Finset.univ.image fun j => toPerm u (Fin.castLE h₂ j) with hS
    set q := f (Fin.last (n + 2)) with hqd
    set a := f i.castSucc
    set U := u * inclusion h₂ (ofWord x) * u⁻¹
    set B := u * inclusion h (lastLoop (n + 2) i) * u⁻¹
    have hU : IsSlotTree S U := ⟨n, h₂, x, u, hx, hS, rfl⟩
    have hB : IsSlotTree {a, q} B := by
      have := ((isSlotTree_lastLoop i).inclusion_castLE h).conj u
      rwa [Finset.map_insert, Finset.map_singleton, Finset.image_insert,
        Finset.image_singleton] at this
    have hE : ∀ w, doublingExcess N (w * U * w⁻¹) ∈
        slotSubgroup (doubledSupports (S.image (toPerm w))) := fun w => by
      have := ih h₂ (w * u)
      rw [show w * U * w⁻¹ = w * u * inclusion h₂ (ofWord x) * (w * u)⁻¹ by simp [U, mul_assoc],
        hS, Finset.image_image]
      simpa [Function.comp_def] using this
    have hqS : q ∉ S := by
      rw [hS, Finset.mem_image]
      rintro ⟨j, -, e⟩
      exact (Fin.castSucc_lt_last j).ne (hinj (show f j.castSucc = q from e))
    have himage : Finset.univ.image f = insert q S := by
      rw [Fin.univ_castSuccEmb, Finset.cons_eq_insert, Finset.image_insert, Finset.map_eq_image,
        Finset.image_image]
      rfl
    have e : u * inclusion h (ofWord (x.map (fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        BraidWord.lastClasp i ++
        BraidWord.invWord (x.map fun l => (⟨l.1, by have := l.1.isLt; omega⟩, l.2)) ++
        BraidWord.invWord (BraidWord.lastClasp i) : BraidWord (n + 3))) * u⁻¹ = ⁅U, B⁆ := by
      rw [BraidWord.ofWord_grow, map_commutatorElement, inclusion_inclusion,
        conjugate_commutatorElement]
    have hg : IsSlotTree (insert q S) ⁅U, B⁆ :=
      ⟨n + 1, h, _, u, hx.grow i, himage.symm, e.symm⟩
    rw [himage, e]
    have haq : a ≠ q := fun e => (Fin.castSucc_lt_last i).ne (hinj e)
    by_cases hql : q = Fin.last N
    · have ha : a ≠ Fin.last N := hql ▸ haq
      rw [hql] at hg hqS hB ⊢
      rw [← Fin.castSucc_castPred a ha] at hB
      exact doublingExcess_commutator_last hU hqS hB hg
    by_cases hal : a = Fin.last N
    swap
    · exact doublingExcess_commutator_inner hU haq hal hql hqS hB hg hE
    obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by omega⟩
    obtain ⟨b, -, hb⟩ :=
      exists_upper_toPerm_eq (d := 0) (Equiv.swap (Fin.last k) (q.castPred hql)) (by simp)
    set J := inclusion (k + 1).le_succ b
    have hJl : toPerm J (Fin.last (k + 1)) = Fin.last (k + 1) := toPerm_inclusion_last _ b
    have hJk : toPerm J (Fin.last k).castSucc = q := by
      rw [toPerm_inclusion_castSucc, hb, Equiv.swap_apply_left, Fin.castSucc_castPred]
    have hB' := (isSlotTree_lastLoop (Fin.last k)).conj J
    rw [Finset.image_insert, Finset.image_singleton, hJl, hJk, ← hal, Finset.pair_comm] at hB'
    obtain ⟨p, hp, eB⟩ := hB.exists_conj_of_pair haq hB'
    set v := p * J with hv
    have hvJ : toPerm v = toPerm J := by rw [hv, map_mul, hp, one_mul]
    have hvl : toPerm v (Fin.last (k + 1)) = Fin.last (k + 1) := by rw [hvJ, hJl]
    have hvk : toPerm v⁻¹ q = (Fin.last k).castSucc := by
      rw [map_inv, Equiv.Perm.inv_def, Equiv.symm_apply_eq, hvJ, hJk]
    have e₁ : ⁅U, B⁆ = v * ⁅v⁻¹ * U * v⁻¹⁻¹, lastLoop (k + 1) (Fin.last k)⁆ * v⁻¹ := by
      rw [conjugate_commutatorElement, eB, hv]; group
    have hg₁ := hg.conj v⁻¹
    rw [Finset.image_insert, hvk, e₁,
      show v⁻¹ * (v * ⁅v⁻¹ * U * v⁻¹⁻¹, lastLoop (k + 1) (Fin.last k)⁆ * v⁻¹) * v⁻¹⁻¹ =
        ⁅v⁻¹ * U * v⁻¹⁻¹, lastLoop (k + 1) (Fin.last k)⁆ by group] at hg₁
    have h₁ := doublingExcess_commutator_top (hU.conj v⁻¹) (fun hmem => by
      rw [← hvk, Finset.mem_image] at hmem
      obtain ⟨j, hj, ej⟩ := hmem
      exact hqS ((toPerm v⁻¹).injective ej ▸ hj)) hg₁ (hE v⁻¹)
    have h₀ := hg₁.doublingExcess_conj_mem h₁ hvl
    rw [← e₁, Finset.image_insert, Finset.image_image] at h₀
    simpa [Function.comp_def, hvJ, hJk, Equiv.Perm.inv_def] using h₀

/-- The excess of a tree. -/
theorem IsSlotTree.doublingExcess_mem {S : Finset (Fin (N + 1))} {g : BraidGroup (N + 1)}
    (hg : IsSlotTree S g) : doublingExcess N g ∈ slotSubgroup (doubledSupports S) := by
  obtain ⟨n, h, x, u, hx, rfl, rfl⟩ := hg
  exact doublingExcess_placed_mem hx h u

/-- **Doubling trees.** The excess of a product of trees is one of trees on the doubled sets. -/
theorem doublingExcess_mem_slotSubgroup {A : Set (Finset (Fin (N + 1)))} {x : BraidGroup (N + 1)}
    (hx : x ∈ slotSubgroup A) :
    doublingExcess N x ∈ slotSubgroup (⋃ S ∈ A, doubledSupports S) := by
  suffices h : toPerm x = 1 ∧ doublingExcess N x ∈ slotSubgroup (⋃ S ∈ A, doubledSupports S) from
    h.2
  induction hx using Subgroup.closure_induction with
  | mem g hg =>
    obtain ⟨S, hS, hg⟩ := hg
    exact ⟨hg.toPerm_eq_one,
      slotSubgroup_mono (Set.subset_biUnion_of_mem (u := doubledSupports) hS)
        hg.doublingExcess_mem⟩
  | one => exact ⟨map_one _, by simp [doublingExcess, doubleLast_one]⟩
  | mul a b _ _ ha hb =>
    refine ⟨by rw [map_mul, ha.1, hb.1, mul_one], ?_⟩
    rw [doublingExcess_mul a (fixes_last_of_toPerm_eq_one hb.1)]
    exact mul_mem ha.2 (pure_conj_mem_slotSubgroup (toPerm_inclusion _ _ ha.1) hb.2)
  | inv a _ ha =>
    refine ⟨by rw [map_inv, ha.1, inv_one], ?_⟩
    rw [doublingExcess_inv (fixes_last_of_toPerm_eq_one ha.1), ← map_inv]
    simpa using pure_conj_mem_slotSubgroup (toPerm_inclusion (N + 1).le_succ a⁻¹ (by
      rw [map_inv, ha.1, inv_one])) (inv_mem ha.2)

end Canon.BraidGroup
