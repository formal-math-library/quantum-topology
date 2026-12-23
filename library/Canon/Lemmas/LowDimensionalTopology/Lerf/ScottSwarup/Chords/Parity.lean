/-
The parity with which translates of a chord separate two sides.
-/
import Canon.Lemmas.LowDimensionalTopology.Lerf.ScottSwarup.Chords.Dart
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.ZMod.Basic

/-!
# Parities of separation

For two sides of regions only finitely many translates of a chord have them on different sides.
The parity of their number is additive, invariant, zero for neighbouring sides of a region, and
one for a side and its reverse exactly when the chord is a translate of that side.

## Main results

* `LowDimensionalTopology.Lerf.Chords.Family.separation`: the parity.
* `LowDimensionalTopology.Lerf.Chords.Family.separation_add`, `separation_smul`, `separation_next`,
  `separation_rev`: its properties.
-/

open Set MulAction

namespace LowDimensionalTopology.Lerf.Chords

variable {G V : Type*} [Group G] [MulAction G V] {K : Circle G V}

namespace Family

variable (M : Family K) (H : Subgroup G) {d d' d'' : M.Dart} {p : V × V}

open scoped Classical in
/-- `1` when the side lies on the arc side of the pair. -/
noncomputable def sideIndicator (p : V × V) (d : M.Dart) : ZMod 2 :=
  if K.OnSide p.1 p.2 d.1.1 d.1.2 then 1 else 0

/-- The parity of the number of translates of a pair by `H` separating two sides. -/
noncomputable def separation (p : V × V) (d d' : M.Dart) : ZMod 2 :=
  ∑ᶠ g : H, (M.sideIndicator ((g : G) • p) d + M.sideIndicator ((g : G) • p) d')

theorem sideIndicator_smul (g : G) (p : V × V) (d : M.Dart) :
    M.sideIndicator (g • p) (g • d) = M.sideIndicator p d := by
  classical exact if_congr (Circle.onSide_smul g) rfl rfl

theorem finite_separating (hp : M.adj p.1 p.2) (d d' : M.Dart) :
    (Function.support fun g : H =>
      M.sideIndicator ((g : G) • p) d + M.sideIndicator ((g : G) • p) d').Finite := by
  have hfin : ∀ c v : V, {g : G | g • c = v}.Finite := fun c v =>
    Set.Subsingleton.finite fun g hg k hk => (inv_mul_eq_one.1 (K.free (k⁻¹ * g) c
      (by rw [mul_smul, hg, ← hk, inv_smul_smul]))).symm
  refine (((hfin p.1 d.1.1).union (hfin p.2 d.1.1)).union
    ((hfin p.1 d'.1.1).union (hfin p.2 d'.1.1)) |>.union
      (K.finite_setOf_linked_smul d.1.1 d'.1.1 p.1 p.2) |>.preimage
      Subtype.val_injective.injOn).subset fun g hg => ?_
  by_contra hnot
  simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, not_or] at hnot
  obtain ⟨⟨⟨h1, h2⟩, h3, h4⟩, h5⟩ := hnot
  have hadj : M.adj ((g : G) • p.1) ((g : G) • p.2) := (M.smul_iff _).2 hp
  have h := M.onSide_iff_left hadj d.2.1 (Ne.symm h1) (Ne.symm h2)
  have h' := M.onSide_iff_left hadj d'.2.1 (Ne.symm h3) (Ne.symm h4)
  have key : K.cyc ((g : G) • p.1) d.1.1 ((g : G) • p.2) ↔
      K.cyc ((g : G) • p.1) d'.1.1 ((g : G) • p.2) := by
    constructor <;> intro hin <;> by_contra hout
    · rcases K.total (fun e => h3 e) (Ne.symm h4) (M.ne hadj) with h6 | h6
      · exact hout h6
      · exact h5 (Circle.linked_symm (Or.inl ⟨hin, h6⟩))
    · rcases K.total (fun e => h1 e) (Ne.symm h2) (M.ne hadj) with h6 | h6
      · exact hout h6
      · exact h5 (Circle.linked_symm (Or.inr ⟨hin, h6⟩))
  refine hg ?_
  dsimp only [sideIndicator, Prod.smul_fst, Prod.smul_snd]
  by_cases hs : K.cyc ((g : G) • p.1) d.1.1 ((g : G) • p.2)
  · rw [if_pos (h.2 hs), if_pos (h'.2 (key.1 hs))]
    exact CharTwo.add_self_eq_zero 1
  · rw [if_neg fun e => hs (h.1 e), if_neg fun e => hs (key.2 (h'.1 e)), add_zero]

theorem separation_add (hp : M.adj p.1 p.2) :
    M.separation H p d d'' = M.separation H p d d' + M.separation H p d' d'' := by
  unfold separation
  rw [← finsum_add_distrib (M.finite_separating H hp d d') (M.finite_separating H hp d' d'')]
  refine finsum_congr fun g => ?_
  rw [add_assoc, ← add_assoc (M.sideIndicator ((g : G) • p) d'), CharTwo.add_self_eq_zero,
    zero_add]

theorem separation_smul (h : H) :
    M.separation H p ((h : G) • d) ((h : G) • d') = M.separation H p d d' := by
  unfold separation
  rw [← finsum_comp_equiv (Equiv.mulLeft h)]
  refine finsum_congr fun g => ?_
  simp only [Equiv.coe_mulLeft, Subgroup.coe_mul, ← smul_smul, sideIndicator_smul]

theorem separation_self : M.separation H p d d = 0 := by
  simp only [separation, CharTwo.add_self_eq_zero, finsum_zero]

theorem separation_next (hp : M.adj p.1 p.2) : M.separation H p (M.next d) d = 0 := by
  unfold separation
  refine finsum_eq_zero_of_forall_eq_zero fun g => ?_
  have hadj : M.adj ((g : G) • p).1 ((g : G) • p).2 := (M.smul_iff _).2 hp
  have h : M.sideIndicator ((g : G) • p) (M.next d) = M.sideIndicator ((g : G) • p) d := by
    classical exact if_congr (M.onSide_next d hadj) rfl rfl
  rw [h, CharTwo.add_self_eq_zero]

/-- A side and its reverse are separated only by translates of that side, either way round. -/
theorem separation_rev (hrev : d'.1 = d.1.swap) :
    M.separation H p d d' = ∑ᶠ g : H,
      (open scoped Classical in if (g : G) • p = d.1 ∨ (g : G) • p = d'.1 then 1 else 0) := by
  classical
  unfold separation
  refine finsum_congr fun g => ?_
  unfold sideIndicator
  obtain ⟨⟨a, b⟩, hab⟩ := d
  obtain ⟨⟨a', b'⟩, hab'⟩ := d'
  simp only [Prod.swap_prod_mk, Prod.mk.injEq] at hrev
  obtain ⟨ha, hb⟩ := hrev
  subst a' b'
  dsimp only
  rcases hp : ((g : G) • p) with ⟨x, y⟩
  have hne := M.ne hab.1
  by_cases h1 : (x, y) = (a, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    rw [if_pos K.onSide_self, if_neg (Circle.not_onSide_rev hne), if_pos (Or.inl rfl), add_zero]
  by_cases h2 : (x, y) = (b, a)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
    rw [if_neg (Circle.not_onSide_rev hne.symm), if_pos K.onSide_self, if_pos (Or.inr rfl),
      zero_add]
  rw [if_neg (show ¬ ((x, y) = (a, b) ∨ (x, y) = (b, a)) from not_or.2 ⟨h1, h2⟩)]
  have h3 : ¬ (a = x ∧ b = y) := fun e => h1 (by rw [e.1, e.2])
  have h4 : ¬ (a = y ∧ b = x) := fun e => h2 (by rw [e.1, e.2])
  rw [Circle.onSide_rev_iff h3 h4]
  exact CharTwo.add_self_eq_zero _

end Family

end LowDimensionalTopology.Lerf.Chords
