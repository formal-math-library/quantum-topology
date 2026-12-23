/-
The nested family of a potential with a translation along an abelian subgroup.
-/
import Canon.Lemmas.Manifold3.AnnulusLemma.Tree
import Canon.Lemmas.TorusTheorem.Cut
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Rat.Floor
import Mathlib.Order.Interval.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The tree of a strip potential

A potential on the parts of the boundary of a universal covering is translated by an abelian
subgroup `A`, separates two points only at finitely many cosets of `A`, and has different values
at two parts `l`, `r` fixed by an element `a`.  If only the elements of `A` commensurate `a` and
the group has no cut for the trivial subgroup, then the level set between `l` and `r` and its
translates are nested: all but finitely many powers of `a` carry a point to the side of a
translated level set on which `l` lies, so some corner of two level sets is a cut for the trivial
subgroup.

Route: Scott-Swarup, crossing numbers of almost invariant sets, for a cyclic group with a fixed
point.

## Main definitions

* `Manifold3.IsStripPotential`: the hypotheses.
* `Manifold3.IsStripPotential.level`, `Manifold3.IsStripPotential.family`: the level set and its
  translates.

## Main results

* `Manifold3.IsStripPotential.isNestedFamily`
* `Manifold3.IsStripPotential.exists_tree`: the tree, in which the parts `l` and `r` are adjacent
  and the stabiliser of an edge is conjugate into the powers of `a`.
-/

open Set TorusTheorem
open scoped Pointwise

universe u v

namespace Manifold3

variable {G : Type v} {W : Type u} [Group G] [MulAction G W]

variable (W) in
/-- Only the elements of `A` commensurate `a`, and there is no cut for the trivial subgroup; the
potential `φ` is translated along `A` by multiples of its jump between the parts `l` and `r`,
which `a` fixes, and separates two points at finitely many cosets of `A` only. -/
structure IsStripPotential (A : Subgroup G) (a : G) (φ : W → ℚ) (χ : G → ℚ) (l r : W) : Prop where
  mem : a ∈ A
  zpow_ne_one : ∀ n : ℤ, n ≠ 0 → a ^ n ≠ 1
  smul_left : a • l = l
  smul_right : a • r = r
  translate : ∀ g ∈ A, ∀ w, φ (g • w) = φ w + χ g
  multiple : ∀ g ∈ A, ∃ j : ℤ, χ g = j * (φ r - φ l)
  kernel : ∀ g ∈ A, χ g = 0 → g ∈ Subgroup.zpowers a
  jump_pos : φ l < φ r
  crossing : ∀ w w', ∃ F : Finset G, ∀ g, φ (g • w) ≠ φ (g • w') → ∃ f ∈ F, g * f⁻¹ ∈ A
  malnormal : ∀ (g : G) (i j : ℤ), i ≠ 0 → g * a ^ i * g⁻¹ = a ^ j → g ∈ A
  trivial_cut : ∀ S : Set W, IsCut (⊥ : Subgroup G) S → S = ∅ ∨ S = univ

namespace IsStripPotential

variable {A : Subgroup G} {a : G} {φ : W → ℚ} {χ : G → ℚ} {l r : W}

/-- The level set between the parts `l` and `r`. -/
def level (_h : IsStripPotential W A a φ χ l r) : Set W :=
  {w | φ l < φ w}

/-- The translates of the level set and their complements. -/
def family (h : IsStripPotential W A a φ χ l r) : Set (Set W) :=
  {E | ∃ g : G, E = g • h.level ∨ E = (g • h.level)ᶜ}

variable (h : IsStripPotential W A a φ χ l r)
include h

/-- The points of the level set. -/
theorem mem_level {w : W} : w ∈ h.level ↔ φ l < φ w :=
  Iff.rfl

/-- The part `l` is below the level. -/
theorem left_notMem : l ∉ h.level :=
  fun e => lt_irrefl (φ l) e

/-- The part `r` is above the level. -/
theorem right_mem : r ∈ h.level :=
  h.jump_pos

/-- The powers of `a` lie in `A`. -/
theorem zpow_mem (i : ℤ) : a ^ i ∈ A :=
  A.zpow_mem h.mem i

/-- The powers of `a` fix `l`. -/
theorem zpow_smul_left (i : ℤ) : a ^ i • l = l :=
  MulAction.mem_stabilizer_iff.1 (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 h.smul_left) i)

/-- The powers of `a` fix `r`. -/
theorem zpow_smul_right (i : ℤ) : a ^ i • r = r :=
  MulAction.mem_stabilizer_iff.1
    (Subgroup.zpow_mem _ (MulAction.mem_stabilizer_iff.2 h.smul_right) i)

/-- The powers of `a` have no translation. -/
theorem shift_zpow (i : ℤ) : χ (a ^ i) = 0 := by
  have := h.translate _ (h.zpow_mem i) l
  rw [h.zpow_smul_left] at this
  linarith

/-- The level set is a cut for the powers of `a`. -/
theorem isCut_level : IsCut (Subgroup.zpowers a) h.level := by
  classical
  refine ⟨fun g hg w => ?_, fun w w' => ?_⟩
  · obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.1 hg
    simp [mem_level, h.translate _ (h.zpow_mem i), h.shift_zpow]
  obtain ⟨F, hF⟩ := h.crossing w w'
  set κ := φ r - φ l with hκ
  have hκ0 : 0 < κ := sub_pos.2 h.jump_pos
  let pick : ℤ → G := fun j => if hj : ∃ g ∈ A, χ g = j * κ then hj.choose else 1
  let I : G → Finset ℤ := fun f =>
    Finset.Icc ⌊(φ l - max (φ (f • w)) (φ (f • w'))) / κ⌋
      ⌈(φ l - min (φ (f • w)) (φ (f • w'))) / κ⌉
  refine ⟨F.biUnion fun f => (I f).image fun j => pick j * f, fun g hg => ?_⟩
  have hne : φ (g • w) ≠ φ (g • w') := fun e => hg (by simp [mem_level, e])
  obtain ⟨f, hf, hgf⟩ := hF g hne
  obtain ⟨j, hj⟩ := h.multiple _ hgf
  have hsplit : ∀ u, φ (g • u) = φ (f • u) + j * κ := fun u => by
    rw [← hj, ← h.translate _ hgf, ← mul_smul, inv_mul_cancel_right]
  have hlo : φ l - max (φ (f • w)) (φ (f • w')) ≤ j * κ := by
    by_contra! hlt
    exact hg (iff_of_false
      (by simp only [mem_level, hsplit]; linarith [le_max_left (φ (f • w)) (φ (f • w'))])
      (by simp only [mem_level, hsplit]; linarith [le_max_right (φ (f • w)) (φ (f • w'))]))
  have hhi : j * κ ≤ φ l - min (φ (f • w)) (φ (f • w')) := by
    by_contra! hlt
    exact hg (iff_of_true
      (by simp only [mem_level, hsplit]; linarith [min_le_left (φ (f • w)) (φ (f • w'))])
      (by simp only [mem_level, hsplit]; linarith [min_le_right (φ (f • w)) (φ (f • w'))]))
  have hjI : j ∈ I f := Finset.mem_Icc.2
    ⟨(Int.floor_mono ((div_le_iff₀ hκ0).2 hlo)).trans_eq (Int.floor_intCast j),
      (Int.ceil_intCast j).symm.trans_le (Int.ceil_mono ((le_div_iff₀ hκ0).2 hhi))⟩
  refine ⟨pick j * f, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _ hjI⟩, ?_⟩
  have hex : ∃ t ∈ A, χ t = j * κ := ⟨_, hgf, hj⟩
  obtain ⟨htA, htj⟩ : pick j ∈ A ∧ χ (pick j) = j * κ := by
    simp only [pick, dif_pos hex]
    exact hex.choose_spec
  rw [mul_inv_rev, ← mul_assoc]
  refine h.kernel _ (A.mul_mem hgf (A.inv_mem htA)) ?_
  have h1 := h.translate _ (A.mul_mem hgf (A.inv_mem htA)) (pick j • l)
  rw [← mul_smul, inv_mul_cancel_right, h.translate _ hgf, h.translate _ htA, hj, htj] at h1
  linarith

/-- Translation along `A` moves the level. -/
theorem mem_smul_level {g : G} (hg : g ∈ A) {w : W} :
    w ∈ g • h.level ↔ φ l + χ g < φ w := by
  have := h.translate g hg (g⁻¹ • w)
  rw [smul_inv_smul] at this
  rw [mem_smul_set_iff_inv_smul_mem, mem_level]
  constructor <;> intro <;> linarith

/-- For `g` outside `A` all but finitely many powers of `a` carry a point to the side of `l`. -/
theorem finite_setOf_side {g : G} (hg : g ∉ A) (w : W) :
    {i : ℤ | ¬ (a ^ i • w ∈ g • h.level ↔ l ∈ g • h.level)}.Finite := by
  classical
  obtain ⟨F, hF⟩ := ((h.isCut_level).smul g).2 w l
  have hmem : ∀ i ∈ {i : ℤ | ¬ (a ^ i • w ∈ g • h.level ↔ l ∈ g • h.level)}, ∃ f ∈ F,
      a ^ i * f⁻¹ ∈ (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom := fun i hi =>
    hF (a ^ i) fun e => hi (by rw [h.zpow_smul_left] at e; exact e)
  choose f hf hfi using hmem
  refine Set.Finite.of_finite_image
    (f := fun i => if hi : ¬ (a ^ i • w ∈ g • h.level ↔ l ∈ g • h.level) then f i hi else 1)
    (F.finite_toSet.subset ?_) ?_
  · rintro _ ⟨i, hi, rfl⟩
    simp only [dif_pos (show ¬ _ from hi)]
    exact hf i hi
  · intro i hi i' hi' e
    simp only [dif_pos (show ¬ _ from hi), dif_pos (show ¬ _ from hi')] at e
    have hd := Subgroup.mul_mem _ (hfi i hi) (Subgroup.inv_mem _ (hfi i' hi'))
    rw [e, mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at hd
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hd
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hk
    rw [← zpow_neg, ← zpow_add] at hk
    by_contra hne
    have hk0 : k ≠ 0 := fun e0 => h.zpow_ne_one (i + -i') (fun e1 => hne (by omega))
      (by rw [← hk, e0, zpow_zero, mul_one, mul_inv_cancel])
    exact hg (h.malnormal g k _ hk0 hk)

/-- An element outside `A` separates no two points on opposite sides of two corners. -/
theorem exists_disjoint {g : G} (hg : g ∉ A) :
    ∃ E ∈ ({h.level, h.levelᶜ} : Set (Set W)), ∃ E' ∈ ({g • h.level, (g • h.level)ᶜ} : Set (Set W)),
      Disjoint E E' := by
  classical
  have hg' : g⁻¹ ∉ A := fun e => hg (by simpa using A.inv_mem e)
  set Z := h.level
  let E' : Set W := if l ∈ g • Z then (g • Z)ᶜ else g • Z
  let E : Set W := if g • l ∈ Z then Zᶜ else Z
  have hl : l ∉ E' := by simp only [E']; split_ifs <;> simp [*]
  have hgl : g • l ∉ E := by simp only [E]; split_ifs <;> simp [*]
  have hEmem : ∀ u, u ∈ E ↔ ¬ (u ∈ Z ↔ g • l ∈ Z) := fun u => by
    simp only [E]; split_ifs <;> simp [*]
  have hE'mem : ∀ u, u ∈ E' ↔ ¬ (u ∈ g • Z ↔ l ∈ g • Z) := fun u => by
    simp only [E']; split_ifs <;> simp [*]
  refine ⟨E, by simp only [E]; split_ifs <;> simp [Z], E', by
    simp only [E']; split_ifs <;> simp, ?_⟩
  have hcut : IsCut (⊥ : Subgroup G) (E ∩ E') := by
    refine ⟨fun x hx u => by rw [Subgroup.mem_bot.1 hx, one_smul], fun w w' => ?_⟩
    obtain ⟨F₁, hF₁⟩ := h.isCut_level.2 w w'
    obtain ⟨F₂, hF₂⟩ := (h.isCut_level.smul g).2 w w'
    -- powers of `a` that keep a point out of `E'`, and powers of its conjugate out of `E`
    have h1 : ∀ u, {i : ℤ | a ^ i • u ∈ E'}.Finite := fun u =>
      (h.finite_setOf_side hg u).subset fun i hi => (hE'mem _).1 hi
    have h2 : ∀ u, {i : ℤ | g • a ^ i • u ∈ E}.Finite := fun u =>
      (h.finite_setOf_side hg' u).subset fun i hi e => (hEmem _).1 hi (by
        simp only [mem_smul_set_iff_inv_smul_mem, inv_inv] at e
        exact e)
    let S₁ : G → Finset G := fun f =>
      ((h1 (f • w)).union (h1 (f • w'))).toFinset.image fun i => a ^ i * f
    let S₂ : G → Finset G := fun f =>
      ((h2 (g⁻¹ • f • w)).union (h2 (g⁻¹ • f • w'))).toFinset.image fun i => g * a ^ i * g⁻¹ * f
    refine ⟨F₁.biUnion S₁ ∪ F₂.biUnion S₂, fun x hx => ⟨x, ?_, by simp⟩⟩
    by_cases hZ : x • w ∈ Z ↔ x • w' ∈ Z
    · -- then the translate of the level set separates, and one point is in `E`
      have hEx : x • w ∈ E ∧ x • w' ∈ E := by
        have he : x • w ∈ E ↔ x • w' ∈ E := by rw [hEmem, hEmem, hZ]
        by_cases hw : x • w ∈ E
        · exact ⟨hw, he.1 hw⟩
        · exact absurd (by simp [hw, mt he.2 hw]) hx
      have hne : ¬ (x • w ∈ g • Z ↔ x • w' ∈ g • Z) := fun e => hx (by
        simp [hEx.1, hEx.2, hE'mem, e])
      obtain ⟨f, hf, _, ⟨i, rfl⟩, hxf⟩ := hF₂ x hne
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hxf
      have hxe : x = g * a ^ i * g⁻¹ * f := by rw [hxf, inv_mul_cancel_right]
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image.2
        ⟨i, (Set.Finite.mem_toFinset _).2 (.inl ?_), hxe.symm⟩⟩)
      simpa [hxe, mul_smul] using hEx.1
    · obtain ⟨f, hf, hxf⟩ := hF₁ x hZ
      obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hxf
      have hxe : x = a ^ i * f := by rw [hi, inv_mul_cancel_right]
      refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image.2
        ⟨i, (Set.Finite.mem_toFinset _).2 ?_, hxe.symm⟩⟩)
      by_cases hw : x • w ∈ E'
      · exact .inl (by simpa [hxe, mul_smul] using hw)
      · refine .inr ?_
        have hw' : x • w' ∈ E' := by_contra fun e => hx (by simp [hw, e])
        simpa [hxe, mul_smul] using hw'
  refine disjoint_iff_inter_eq_empty.2 ((h.trivial_cut _ hcut).resolve_right fun e => hl ?_)
  exact (e.ge (mem_univ l)).2

/-- The level set is no cut for the conjugate of the powers of `a` by an element outside `A`. -/
theorem not_isCut_conj {g : G} (hg : g ∉ A) :
    ¬ IsCut ((Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom) h.level := by
  classical
  intro hZ'
  have hcut : IsCut (⊥ : Subgroup G) h.level := by
    refine ⟨fun x hx u => by rw [Subgroup.mem_bot.1 hx, one_smul], fun w w' => ?_⟩
    obtain ⟨F, hF⟩ := h.isCut_level.2 w w'
    obtain ⟨F', hF'⟩ := hZ'.2 w w'
    refine ⟨(F ×ˢ F').biUnion fun p =>
      if hp : ∃ i : ℤ, a ^ i * p.1 * p.2⁻¹ ∈
          (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom then {a ^ hp.choose * p.1} else ∅,
      fun x hx => ⟨x, ?_, by simp⟩⟩
    obtain ⟨f, hf, hxf⟩ := hF x hx
    obtain ⟨f', hf', hxf'⟩ := hF' x hx
    obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1 hxf
    have hxe : x = a ^ i * f := by rw [hi, inv_mul_cancel_right]
    have hp : ∃ i : ℤ, a ^ i * f * f'⁻¹ ∈
        (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom := ⟨i, hxe ▸ hxf'⟩
    refine Finset.mem_biUnion.2 ⟨(f, f'), Finset.mem_product.2 ⟨hf, hf'⟩, ?_⟩
    rw [dif_pos hp, Finset.mem_singleton]
    have h0 := hp.choose_spec
    generalize hp.choose = i₀ at h0 ⊢
    have hd := Subgroup.mul_mem _ (hxe ▸ hxf') (Subgroup.inv_mem _ h0)
    rw [show a ^ i * f * f'⁻¹ * (a ^ i₀ * f * f'⁻¹)⁻¹ = a ^ (i + -i₀) by group] at hd
    obtain ⟨_, ⟨k, rfl⟩, hk⟩ := hd
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at hk
    by_cases hk0 : k = 0
    · rw [hxe, show i = i₀ by
        by_contra hne
        exact h.zpow_ne_one (i + -i₀) (by omega)
          (by rw [← hk, hk0, zpow_zero, mul_one, mul_inv_cancel])]
    · exact absurd (h.malnormal g k _ hk0 hk) hg
  rcases h.trivial_cut _ hcut with e' | e'
  · exact Set.eq_empty_iff_forall_notMem.1 e' r h.right_mem
  · exact h.left_notMem (e'.ge (mem_univ l))

/-- No translate of the level set is its complement. -/
theorem smul_level_ne_compl (g : G) : g • h.level ≠ h.levelᶜ := by
  intro e
  by_cases hg : g ∈ A
  · have hl : l ∈ g • h.level := e ▸ h.left_notMem
    have hr : r ∉ g • h.level := e ▸ not_not.2 h.right_mem
    rw [h.mem_smul_level hg] at hl hr
    linarith [h.jump_pos]
  · exact h.not_isCut_conj hg (by simpa [e] using (h.isCut_level.smul g).compl)

/-- An element keeps the level set exactly when it is a power of `a`. -/
theorem smul_level_eq_iff {g : G} : g • h.level = h.level ↔ g ∈ Subgroup.zpowers a := by
  refine ⟨fun e => ?_, fun hg => h.isCut_level.smul_eq hg⟩
  by_cases hg : g ∈ A
  · refine h.kernel g hg ?_
    obtain ⟨j, hj⟩ := h.multiple g hg
    have hl : l ∉ g • h.level := e.symm ▸ h.left_notMem
    have hr : r ∈ g • h.level := e.symm ▸ h.right_mem
    rw [h.mem_smul_level hg, hj] at hl hr
    have hκ := sub_pos.2 h.jump_pos
    have hj0 : j = 0 := by
      rcases lt_trichotomy j 0 with h0 | h0 | h0
      · have : (j : ℚ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
        exact absurd (show φ l + j * (φ r - φ l) < φ l by nlinarith) hl
      · exact h0
      · have : (1 : ℚ) ≤ j := by exact_mod_cast h0
        nlinarith
    simp [hj, hj0]
  · exact absurd (e ▸ h.isCut_level.smul g) (h.not_isCut_conj hg)

/-- **The translates are nested.** -/
theorem isNestedFamily : IsNestedFamily G h.family := by
  classical
  have hmem : ∀ {E}, E ∈ h.family → ∃ g : G, E = g • h.level ∨ E = g • h.levelᶜ := fun ⟨g, hE⟩ =>
    ⟨g, by simpa [smul_set_compl] using hE⟩
  have hne : ∀ g : G, (g • h.level).Nonempty ∧ (g • h.levelᶜ).Nonempty := fun g =>
    ⟨Nonempty.smul_set ⟨r, h.right_mem⟩, Nonempty.smul_set ⟨l, h.left_notMem⟩⟩
  refine ⟨fun g E hE => ?_, fun E hE => ?_, fun E hE => ?_, fun E hE E' hE' => ?_, fun w w' => ?_⟩
  · obtain ⟨t, rfl | rfl⟩ := hE
    · exact ⟨g * t, .inl (by rw [mul_smul])⟩
    · exact ⟨g * t, .inr (by rw [mul_smul, smul_set_compl])⟩
  · obtain ⟨t, rfl | rfl⟩ := hE
    · exact ⟨t, .inr rfl⟩
    · exact ⟨t, .inl (compl_compl _)⟩
  · obtain ⟨t, rfl | rfl⟩ := hmem hE
    exacts [(hne t).1, (hne t).2]
  · -- reduce to the level set and one translate
    have key : ∀ g : G, ∀ E ∈ ({h.level, h.levelᶜ} : Set (Set W)),
        ∀ E' ∈ ({g • h.level, (g • h.level)ᶜ} : Set (Set W)),
        E ⊆ E' ∨ E' ⊆ E ∨ Disjoint E E' ∨ E ∪ E' = univ := by
      intro g
      have hone : ∃ E ∈ ({h.level, h.levelᶜ} : Set (Set W)),
          ∃ E' ∈ ({g • h.level, (g • h.level)ᶜ} : Set (Set W)), Disjoint E E' := by
        by_cases hg : g ∈ A
        · rcases le_total (χ g) 0 with h0 | h0
          · refine ⟨h.level, by simp, (g • h.level)ᶜ, by simp, disjoint_compl_right_iff_subset.2 ?_⟩
            intro u hu
            rw [h.mem_smul_level hg]
            rw [h.mem_level] at hu
            linarith
          · refine ⟨h.levelᶜ, by simp, g • h.level, by simp, disjoint_compl_left_iff_subset.2 ?_⟩
            intro u hu
            rw [h.mem_smul_level hg] at hu
            rw [h.mem_level]
            linarith
        · exact h.exists_disjoint hg
      obtain ⟨E₀, hE₀, E₀', hE₀', hd⟩ := hone
      intro E hE E' hE'
      simp only [mem_insert_iff, mem_singleton_iff] at hE₀ hE₀' hE hE'
      rcases hE₀ with rfl | rfl <;> rcases hE₀' with rfl | rfl <;> rcases hE with rfl | rfl <;>
        rcases hE' with rfl | rfl <;>
        simp only [Set.disjoint_left, Set.subset_def, eq_univ_iff_forall, mem_union,
          mem_compl_iff] at hd ⊢ <;> grind
    obtain ⟨t, ht⟩ := hE
    obtain ⟨t', ht'⟩ := hE'
    have h1 := key (t⁻¹ * t') (t⁻¹ • E) (by rcases ht with rfl | rfl <;> simp [smul_set_compl])
      (t⁻¹ • E') (by rcases ht' with rfl | rfl <;> simp [smul_set_compl, mul_smul])
    rcases h1 with e | e | e | e
    · exact .inl (by simpa using smul_set_mono (a := t) e)
    · exact .inr (.inl (by simpa using smul_set_mono (a := t) e))
    · exact .inr (.inr (.inl (disjoint_smul_set.1 e)))
    · refine .inr (.inr (.inr ?_))
      simpa [smul_set_union] using congrArg (t • ·) e
  · obtain ⟨F, hF⟩ := h.isCut_level.2 w w'
    refine Set.Finite.subset ((F.finite_toSet.image fun f => f⁻¹ • h.level).union
      (F.finite_toSet.image fun f => (f⁻¹ • h.level)ᶜ)) ?_
    rintro E ⟨⟨g, hg⟩, hwE, hwE'⟩
    have hsep : ¬ (g⁻¹ • w ∈ h.level ↔ g⁻¹ • w' ∈ h.level) := fun e => by
      rw [← mem_smul_set_iff_inv_smul_mem, ← mem_smul_set_iff_inv_smul_mem] at e
      rcases hg with rfl | rfl
      exacts [hwE' (e.1 hwE), hwE (e.2 (not_not.1 hwE'))]
    obtain ⟨f, hf, hgf⟩ := hF g⁻¹ hsep
    have he : g • h.level = f⁻¹ • h.level := by
      rw [show g = f⁻¹ * (g⁻¹ * f⁻¹)⁻¹ by group, mul_smul,
        h.smul_level_eq_iff.2 (Subgroup.inv_mem _ hgf)]
    rcases hg with rfl | rfl
    · exact .inl ⟨f, hf, he.symm⟩
    · exact .inr ⟨f, hf, by rw [he]⟩

/-- The level set is a member. -/
theorem level_mem_family : h.level ∈ h.family :=
  ⟨1, .inl (one_smul G _).symm⟩

/-- The only members that separate `l` and `r` are the level set and its complement. -/
theorem eq_of_separates {E : Set W} (hE : E ∈ h.family) (hsep : ¬ (l ∈ E ↔ r ∈ E)) :
    E = h.level ∨ E = h.levelᶜ := by
  obtain ⟨g, hg⟩ := hE
  have hsep' : ¬ (l ∈ g • h.level ↔ r ∈ g • h.level) := by
    rcases hg with rfl | rfl
    exacts [hsep, fun e => hsep (not_congr e)]
  suffices he : g • h.level = h.level by
    rcases hg with rfl | rfl
    exacts [.inl he, .inr (by rw [he])]
  by_cases hgA : g ∈ A
  · obtain ⟨j, hj⟩ := h.multiple g hgA
    have hκ := sub_pos.2 h.jump_pos
    simp only [h.mem_smul_level hgA, hj] at hsep'
    suffices hj0 : j = 0 by
      ext u
      simp [h.mem_smul_level hgA, h.mem_level, hj, hj0]
    rcases lt_trichotomy j 0 with h0 | h0 | h0
    · have : (j : ℚ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      exact absurd (iff_of_true (by nlinarith) (by nlinarith)) hsep'
    · exact h0
    · have : (1 : ℚ) ≤ j := by exact_mod_cast h0
      exact absurd (iff_of_false (by nlinarith) (by nlinarith)) hsep'
  · refine absurd ?_ hsep'
    obtain ⟨i, hi⟩ := Set.Finite.exists_notMem (h.finite_setOf_side hgA r)
    simp only [mem_ofPred_eq, not_not, h.zpow_smul_right] at hi
    exact hi.symm

/-- **The tree of a strip potential.**  The parts `l` and `r` are at adjacent vertices, an element
that fixes both ends of an edge is conjugate to a power of `a`, and the level set is the side of
`r` of that edge. -/
theorem exists_tree : ∃ (V : Type u) (_ : MulAction G V) (T : SimpleGraph V), T.IsTree ∧
    (∀ (g : G) {x y : V}, T.Adj x y → T.Adj (g • x) (g • y)) ∧
    (∀ (g : G) {x y : V}, T.Adj x y → g • x = y → g • y ≠ x) ∧
    ∃ ν : W → V, (∀ (g : G) w, ν (g • w) = g • ν w) ∧ T.Adj (ν l) (ν r) ∧
      (∀ x y, T.Adj x y → ∀ g : G, g • x = x → g • y = y →
        ∃ t : G, t * g * t⁻¹ ∈ Subgroup.zpowers a) ∧
      (∀ g : G, g • ν l = ν l → g • ν r = ν r → g ∈ Subgroup.zpowers a) ∧
      ∃ side : V → Prop, (∀ w, side (ν w) ↔ w ∈ h.level) ∧
        ∀ x y, T.Adj x y → ¬ (x = ν r ∧ y = ν l) → ¬ (x = ν l ∧ y = ν r) →
          (side x ↔ side y) := by
  classical
  have hF := h.isNestedFamily
  have hZ := h.level_mem_family
  have hne : h.family.Nonempty := ⟨_, hZ⟩
  let _ := hF.endsAction
  choose ν hν using fun w => hF.exists_ends_eq hne w
  have hνg : ∀ (g : G) w, ν (g • w) = g • ν w := fun g w => NestedFamily.Ends.ext <| by
    show (ν (g • w)).sides = g • (ν w).sides
    rw [hν, hν]
    ext E
    simp only [mem_smul_set_iff_inv_smul_mem, mem_ofPred_eq, hF.smul_mem_iff]
    rw [inv_inv]
  -- the members at `r` are the head of the level set
  have hhead : ∀ {k p q}, k ∈ h.family → p ∈ k → q ∉ k →
      (∀ E ∈ h.family, ¬ (p ∈ E ↔ q ∈ E) → E = k ∨ E = kᶜ) →
      NestedFamily.head h.family k = {E ∈ h.family | p ∈ E} := by
    intro k p q hk hp hq honly
    have hsub : ∀ E ∈ h.family, p ∈ E → E ∈ NestedFamily.head h.family k := by
      intro E hE hpE
      refine ⟨hE, ?_⟩
      rcases hF.nested k hk E hE with e | e | e | e
      · exact .inl e
      · rcases honly E hE fun e' => hq (e (e'.1 hpE)) with rfl | rfl
        exacts [.inl subset_rfl, absurd hp hpE]
      · exact absurd hpE (Set.disjoint_left.1 e hp)
      · have hqE : q ∈ E := ((eq_univ_iff_forall.1 e) q).resolve_left hq
        refine .inr ⟨fun u hu => ((eq_univ_iff_forall.1 e) u).resolve_right hu, fun e' => ?_⟩
        exact e' hp hpE
    refine Subset.antisymm (fun E hE => ⟨hE.1, by_contra fun hn => ?_⟩) fun E hE =>
      hsub E hE.1 hE.2
    exact (hF.mem_head_iff hk hE.1).1 hE (hsub Eᶜ (hF.compl_mem E hE.1) hn)
  have hr : ν r = IsNestedFamily.headEnd hZ := NestedFamily.Ends.ext <| by
    rw [hν]
    exact (hhead hZ h.right_mem h.left_notMem fun E hE hs => h.eq_of_separates hE
      fun e => hs e.symm).symm
  have hl : ν l = IsNestedFamily.headEnd (hF.compl_mem _ hZ) := NestedFamily.Ends.ext <| by
    rw [hν]
    refine (hhead (hF.compl_mem _ hZ) h.left_notMem (not_not.2 h.right_mem) fun E hE hs => ?_).symm
    rw [compl_compl]
    exact (h.eq_of_separates hE hs).symm
  have hmember : ∀ {k}, k ∈ h.family → ∀ g : G, g • k = k →
      ∃ t : G, t * g * t⁻¹ ∈ Subgroup.zpowers a := by
    rintro k ⟨t, hk⟩ g hg
    refine ⟨t⁻¹, h.smul_level_eq_iff.1 ?_⟩
    have hgt : g • t • h.level = t • h.level := by
      rcases hk with rfl | rfl
      · exact hg
      · rw [smul_set_compl] at hg
        exact compl_injective hg
    rw [inv_inv, mul_smul, mul_smul, hgt, inv_smul_smul]
  refine ⟨_, hF.endsAction, hF.endsTree, hF.isTree_endsTree hne,
    fun g x y => hF.endsTree_adj_smul g, fun g x y hxy hx hy => ?_, ν, hνg, ?_, fun x y hxy g hx
      hy => ?_, fun g hgl hgr => ?_, fun U => h.level ∈ U.sides, fun w => ?_, fun x y hxy => ?_⟩
  · obtain ⟨k, hk, hxk, hyk⟩ := hF.endsTree_adj.1 hxy
    have e1 : g • NestedFamily.head h.family k = NestedFamily.head h.family kᶜ := by
      rw [← hxk, ← hyk]
      exact congrArg NestedFamily.Ends.sides hx
    have e2 : g • NestedFamily.head h.family kᶜ = NestedFamily.head h.family k := by
      rw [← hxk, ← hyk]
      exact congrArg NestedFamily.Ends.sides hy
    have hgk := hF.smul_eq_of_smul_ends g hk (hF.compl_mem k hk) e1 (by rw [compl_compl]; exact e2)
    obtain ⟨t, rfl | rfl⟩ := hk
    · refine h.smul_level_ne_compl (t⁻¹ * g * t) ?_
      rw [mul_smul, mul_smul, hgk, smul_set_compl, inv_smul_smul]
    · refine h.smul_level_ne_compl (t⁻¹ * g * t) ?_
      rw [smul_set_compl, compl_compl] at hgk
      have := congrArg (fun s : Set W => (t⁻¹ • s)ᶜ) hgk
      simp only [smul_set_compl, inv_smul_smul, compl_compl] at this
      rw [mul_smul, mul_smul]
      exact this
  · rw [hl, hr]
    exact (hF.endsTree_adj_headEnd hZ).symm
  · obtain ⟨k, hk, hxk, hyk⟩ := hF.endsTree_adj.1 hxy
    refine hmember hk g (hF.smul_eq_of_smul_ends g hk hk ?_ ?_)
    · rw [← hxk]; exact congrArg NestedFamily.Ends.sides hx
    · rw [← hyk]; exact congrArg NestedFamily.Ends.sides hy
  · rw [hr] at hgr
    rw [hl] at hgl
    exact h.smul_level_eq_iff.1 (hF.smul_eq_of_smul_ends g hZ hZ
      (congrArg NestedFamily.Ends.sides hgr) (congrArg NestedFamily.Ends.sides hgl))
  · show h.level ∈ (ν w).sides ↔ _
    rw [hν]
    exact ⟨fun e => e.2, fun e => ⟨hZ, e⟩⟩
  · intro hne₁ hne₂
    refine hF.mem_sides_iff hZ hxy (fun e => hne₁ ⟨e.1.trans hr.symm, e.2.trans hl.symm⟩)
      fun e => hne₂ ⟨e.2.trans hl.symm, e.1.trans hr.symm⟩

end IsStripPotential

end Manifold3
