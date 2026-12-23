/-
Groups acting on the line with finitely many orbits.
-/
import Canon.Other.Proofs.Lemmas.GroupTheory.TreeSplitting
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.GroupTheory.SpecificGroups.Dihedral

/-!
# Actions on a line

A tree in which each vertex has exactly two neighbours is the line with integer vertices.  A
group acting on it with finitely many orbits maps onto `ℤ` or onto the infinite dihedral group,
with the stabiliser of an edge for kernel.

## Main results

* `LowDimensionalTopology.Sol.exists_line`: the vertices numbered by the integers.
* `LowDimensionalTopology.Sol.exists_quotientHom_of_line`: the surjection.
-/

open Multiplicative DihedralGroup SimpleGraph Canon.TreeSplitting

namespace LowDimensionalTopology.Sol

variable {V : Type*} {T : SimpleGraph V}

/-- The far side of a neighbour is inside the side of the vertex away from another neighbour. -/
theorem half_subset_half (hT : T.IsTree) {x v y : V} (hxv : T.Adj x v) (hvy : T.Adj v y)
    (hxy : x ≠ y) : half T x v ⊆ half T v y := by
  classical
  intro z hz
  obtain ⟨p⟩ := id hz
  have hy : y ∈ half T v x := half_step (self_mem_half _ _) hvy fun he => by
    rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy h.symm
    · exact hxv.ne h.symm
  refine walk_mem_half (p.mapLe (deleteEdges_le _)) (fun hmem => ?_)
    (half_step (self_mem_half _ _) hxv.symm fun he => ?_)
  · simp only [Walk.support_mapLe_eq_support] at hmem
    exact notMem_half_symm hT hxv ⟨p.takeUntil y hmem⟩ hy
  · rcases Sym2.eq_iff.1 he with ⟨-, h⟩ | ⟨h, -⟩
    · exact hxy h
    · exact hvy.ne h

/-- **A tree with two neighbours at each vertex is the line.** -/
theorem exists_line (hT : T.IsTree) (h2 : ∀ v, ∃ a b, a ≠ b ∧ ∀ x, T.Adj v x ↔ x = a ∨ x = b)
    {u w : V} (huw : T.Adj u w) :
    ∃ f : ℤ ≃ V, f 0 = u ∧ f 1 = w ∧ ∀ m n, T.Adj (f m) (f n) ↔ n = m + 1 ∨ m = n + 1 := by
  classical
  -- the other neighbour
  have hex : ∀ p : {p : V × V // T.Adj p.1 p.2}, ∃ q : {q : V × V // T.Adj q.1 q.2},
      q.1.1 = p.1.2 ∧ q.1.2 ≠ p.1.1 ∧ ∀ x, T.Adj p.1.2 x → x = p.1.1 ∨ x = q.1.2 := by
    rintro ⟨⟨a, b⟩, hab⟩
    obtain ⟨y, z, hyz, hb⟩ := h2 b
    rcases (hb a).1 hab.symm with rfl | rfl
    · exact ⟨⟨(b, z), (hb z).2 (Or.inr rfl)⟩, rfl, hyz.symm, fun x hx => (hb x).1 hx⟩
    · exact ⟨⟨(b, y), (hb y).2 (Or.inl rfl)⟩, rfl, hyz, fun x hx => ((hb x).1 hx).symm⟩
  choose next h1 h3 h4 using hex
  let flip : {p : V × V // T.Adj p.1 p.2} → {p : V × V // T.Adj p.1 p.2} :=
    fun p => ⟨(p.1.2, p.1.1), p.2.symm⟩
  have hflip : ∀ p, next (flip (next p)) = flip p := fun p => by
    refine Subtype.ext (Prod.ext ((h1 _).trans (h1 p)) ?_)
    have hadj := (next (flip (next p))).2
    rw [h1 (flip (next p)), show (flip (next p)).1.2 = (next p).1.1 from rfl, h1 p] at hadj
    exact (h4 p _ hadj).resolve_right (h3 (flip (next p)))
  let e : Equiv.Perm {p : V × V // T.Adj p.1 p.2} :=
    { toFun := next
      invFun := fun p => flip (next (flip p))
      left_inv := fun p => congrArg flip (hflip p)
      right_inv := fun p => hflip (flip p) }
  let d : ℤ → {p : V × V // T.Adj p.1 p.2} := fun n => (e ^ n) ⟨(u, w), huw⟩
  let f : ℤ → V := fun n => (d n).1.1
  have hd : ∀ n, d (n + 1) = next (d n) := fun n => by
    show (e ^ (n + 1)) _ = e ((e ^ n) _)
    rw [add_comm, zpow_one_add]
    rfl
  have hsnd : ∀ n, (d n).1.2 = f (n + 1) := fun n => by
    show _ = (d (n + 1)).1.1
    rw [hd, h1]
  have hadj : ∀ n, T.Adj (f n) (f (n + 1)) := fun n => hsnd n ▸ (d n).2
  have hback : ∀ n, f (n + 1 + 1) ≠ f n := fun n => by
    rw [← hsnd, hd]
    exact h3 (d n)
  have hnb : ∀ n x, T.Adj (f n) x → x = f (n - 1) ∨ x = f (n + 1) := fun n x hx => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [← hsnd] at hx
    rw [add_sub_cancel_right, ← hsnd (m + 1), hd]
    exact h4 (d m) x hx
  have hside : ∀ (k : ℕ) (n : ℤ), f (n + 1 + k) ∈ half T (f (n + 1)) (f n) := by
    intro k
    induction k with
    | zero => intro n; simpa using self_mem_half _ _
    | succ k ih =>
      intro n
      refine half_subset_half hT (hadj (n + 1)).symm (hadj n).symm (hback n) ?_
      have := ih (n + 1)
      rwa [show n + 1 + 1 + (k : ℤ) = n + 1 + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at this
  have hlt : ∀ m n, m < n → f m ≠ f n := fun m n hmn h => by
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = m + 1 + k := ⟨(n - m - 1).toNat, by omega⟩
    exact right_notMem_half hT (hadj m).symm (h ▸ hside k m)
  have hinj : Function.Injective f := fun m n h => by
    rcases lt_trichotomy m n with h' | h' | h'
    · exact absurd h (hlt m n h')
    · exact h'
    · exact absurd h.symm (hlt n m h')
  have hsurj : Function.Surjective f := fun v => by
    obtain ⟨p⟩ := hT.1.preconnected u v
    suffices key : ∀ {a b : V}, T.Walk a b → (∃ n, f n = a) → ∃ n, f n = b from
      key p ⟨0, rfl⟩
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      rintro ⟨n, rfl⟩
      rcases hnb n _ h with rfl | rfl <;> exact ih ⟨_, rfl⟩
  refine ⟨Equiv.ofBijective f ⟨hinj, hsurj⟩, rfl, ?_, fun m n => ⟨fun h => ?_, ?_⟩⟩
  · show f 1 = w
    have := hsnd 0
    rw [zero_add] at this
    exact this.symm
  · rcases hnb m _ h with e | e
    · exact Or.inr (by have := hinj e; omega)
    · exact Or.inl (hinj e)
  · rintro (rfl | rfl)
    · exact hadj m
    · exact (hadj n).symm

/-- The infinite dihedral group as motions of the integers. -/
def lineAct : DihedralGroup 0 → ℤ → ℤ
  | .r i, n => n + (show ℤ from i)
  | .sr i, n => -(n + (show ℤ from i))

/-- The motions compose. -/
theorem lineAct_mul (x y : DihedralGroup 0) (n : ℤ) :
    lineAct (x * y) n = lineAct x (lineAct y n) := by
  rcases x with i | i <;> rcases y with j | j <;> change ℤ at i j
  · show n + (i + j) = n + j + i; ring
  · show -(n + (j - i)) = -(n + j) + i; ring
  · show -(n + (i + j)) = -(n + j + i); ring
  · show n + (j - i) = -(-(n + j) + i); ring

/-- A motion is known from the images of two neighbours. -/
theorem lineAct_injective {x y : DihedralGroup 0} (h0 : lineAct x 0 = lineAct y 0)
    (h1 : lineAct x 1 = lineAct y 1) : x = y := by
  rcases x with i | i <;> rcases y with j | j <;> change ℤ at i j <;>
    simp only [lineAct] at h0 h1
  · exact congrArg _ (show i = j by omega)
  · omega
  · omega
  · exact congrArg _ (show i = j by omega)

variable {G : Type*} [Group G] [MulAction G V]

/-- **A group acting on the line with finitely many orbits** maps onto `ℤ` or onto the infinite
dihedral group, with the stabiliser of an edge for kernel. -/
theorem exists_quotientHom_of_line (hT : T.IsTree) (hadj : PreservesAdj G T)
    (h2 : ∀ v, ∃ a b, a ≠ b ∧ ∀ x, T.Adj v x ↔ x = a ∨ x = b) {u w : V} (huw : T.Adj u w)
    {R : Set V} (hR : R.Finite) (hRall : ∀ v : V, ∃ g : G, g • v ∈ R) :
    (∃ π : G →* Multiplicative ℤ, Function.Surjective π ∧
        ∀ g, π g = 1 ↔ g • u = u ∧ g • w = w) ∨
      ∃ π : G →* DihedralGroup 0, Function.Surjective π ∧
        ∀ g, π g = 1 ↔ g • u = u ∧ g • w = w := by
  classical
  obtain ⟨f, rfl, rfl, hf⟩ := exists_line hT h2 huw
  -- each element moves the numbers by a motion
  have hex : ∀ g : G, ∃ q : DihedralGroup 0, ∀ n, g • f n = f (lineAct q n) := fun g => by
    let σ : ℤ → ℤ := fun n => f.symm (g • f n)
    have hσ : ∀ n, g • f n = f (σ n) := fun n => (f.apply_symm_apply _).symm
    have hinj : Function.Injective σ := fun a b h =>
      f.injective (MulAction.injective g (f.symm.injective h))
    have hstep : ∀ n, σ (n + 1) = σ n + 1 ∨ σ n = σ (n + 1) + 1 := fun n => by
      rw [← hf, ← hσ, ← hσ]
      exact hadj g ((hf _ _).2 (Or.inl rfl))
    obtain ⟨q, q0, q1⟩ : ∃ q, lineAct q 0 = σ 0 ∧ lineAct q 1 = σ 1 := by
      rcases hstep 0 with e | e <;> rw [zero_add] at e
      · exact ⟨.r (σ 0), zero_add _, by rw [e]; exact add_comm _ _⟩
      · exact ⟨.sr (-σ 0), by show -(0 + -σ 0) = σ 0; ring,
          by show -(1 + -σ 0) = σ 1; omega⟩
    have hqstep : ∀ n, lineAct q (n + 1) - lineAct q n = lineAct q 1 - lineAct q 0 := fun n => by
      rcases q with i | i <;> change ℤ at i <;> simp only [lineAct] <;> ring
    suffices key : ∀ n, σ n = lineAct q n ∧ σ (n + 1) = lineAct q (n + 1) from
      ⟨q, fun n => by rw [hσ, (key n).1]⟩
    intro n
    induction n using Int.induction_on with
    | zero => exact ⟨q0.symm, q1.symm⟩
    | succ k ih =>
      obtain ⟨a, b⟩ := ih
      refine ⟨b, ?_⟩
      have := hqstep k
      have := hqstep (k + 1)
      have := hqstep 0
      have hne : σ (k + 1 + 1) ≠ σ k := fun e => by have := hinj e; omega
      have := hstep k
      have := hstep (k + 1)
      omega
    | pred k ih =>
      obtain ⟨a, b⟩ := ih
      rw [sub_add_cancel]
      refine ⟨?_, a⟩
      have h' := hqstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h'
      have := hqstep (-(k : ℤ))
      have hne : σ (-(k : ℤ) - 1) ≠ σ (-(k : ℤ) + 1) := fun e => by have := hinj e; omega
      have := hstep (-(k : ℤ))
      have h'' := hstep (-(k : ℤ) - 1)
      rw [sub_add_cancel] at h''
      omega
  choose mot hmot using hex
  have huniq : ∀ g q, g • f 0 = f (lineAct q 0) → g • f 1 = f (lineAct q 1) → mot g = q :=
    fun g q e0 e1 => lineAct_injective (f.injective ((hmot g 0).symm.trans e0))
      (f.injective ((hmot g 1).symm.trans e1))
  let ρ : G →* DihedralGroup 0 := MonoidHom.mk' mot fun g k => by
    refine huniq _ _ ?_ ?_ <;> rw [lineAct_mul, mul_smul, hmot k, hmot g]
  have hker : ∀ g, ρ g = 1 ↔ g • f 0 = f 0 ∧ g • f 1 = f 1 := fun g => by
    have h1 : ∀ n, lineAct 1 n = n := fun n => by
      rw [← r_zero]
      exact add_zero n
    refine ⟨fun h => ?_, fun ⟨e0, e1⟩ => huniq g 1 (by rw [h1]; exact e0) (by rw [h1]; exact e1)⟩
    have h' : mot g = 1 := h
    exact ⟨by rw [hmot, h', h1], by rw [hmot, h', h1]⟩
  -- the translations in the image
  let τ : Multiplicative ℤ →* DihedralGroup 0 :=
    MonoidHom.mk' (fun k => .r (toAdd k)) fun a b => by rw [r_mul_r]; rfl
  obtain ⟨m, hm⟩ := Int.subgroup_cyclic ((ρ.range.comap τ).toAddSubgroup')
  have hmem : ∀ i : ℤ, (DihedralGroup.r i : DihedralGroup 0) ∈ ρ.range ↔ ∃ k : ℤ, k * m = i := by
    intro i
    show i ∈ (ρ.range.comap τ).toAddSubgroup' ↔ _
    rw [hm, AddSubgroup.mem_closure_singleton]
    simp only [smul_eq_mul]
  -- not every motion is a reflection
  have hm0 : m ≠ 0 := by
    rintro rfl
    refine Set.infinite_univ (α := ℤ) ?_
    by_cases hrefl : ∃ i, (DihedralGroup.sr i : DihedralGroup 0) ∈ ρ.range
    · obtain ⟨i, hi⟩ := hrefl
      refine ((hR.preimage f.injective.injOn).union
        ((hR.preimage f.injective.injOn).image (lineAct (.sr i)))).subset fun n _ => ?_
      obtain ⟨g, hg⟩ := hRall (f n)
      rw [hmot] at hg
      rcases hq : mot g with j | j <;> rw [hq] at hg
      · have hj : (DihedralGroup.r j : DihedralGroup 0) = 1 := by
          obtain ⟨k, hk⟩ := (hmem j).1 ⟨g, hq⟩
          rw [mul_zero] at hk
          rw [← r_zero, ← hk]
          rfl
        rw [hj, ← r_zero] at hg
        exact Or.inl (by simpa [lineAct, show (show ℤ from (0 : ZMod 0)) = 0 from rfl] using hg)
      · have hij : (DihedralGroup.sr j : DihedralGroup 0) = .sr i := by
          have hmul := Subgroup.mul_mem _ hi (show DihedralGroup.sr j ∈ ρ.range from ⟨g, hq⟩)
          rw [sr_mul_sr] at hmul
          obtain ⟨k, hk⟩ := (hmem _).1 hmul
          rw [mul_zero] at hk
          change ℤ at i j
          have hk : (0 : ℤ) = j - i := hk
          exact congrArg _ (show j = i by omega)
        rw [hij] at hg
        refine Or.inr ⟨lineAct (.sr i) n, hg, ?_⟩
        rw [← lineAct_mul, sr_mul_self, ← r_zero]
        exact add_zero n
    · refine (hR.preimage f.injective.injOn).subset fun n _ => ?_
      obtain ⟨g, hg⟩ := hRall (f n)
      rw [hmot] at hg
      rcases hq : mot g with j | j <;> rw [hq] at hg
      · obtain ⟨k, hk⟩ := (hmem j).1 ⟨g, hq⟩
        rw [mul_zero] at hk
        rw [show lineAct (.r j) n = n from by rw [← hk]; exact add_zero n] at hg
        exact hg
      · exact absurd ⟨j, g, hq⟩ hrefl
  by_cases hrefl : ∃ i, (DihedralGroup.sr i : DihedralGroup 0) ∈ ρ.range
  · right
    obtain ⟨i₀, hi₀⟩ := hrefl
    let ψ : DihedralGroup 0 → DihedralGroup 0
      | .r k => .r ((show ℤ from k) * m : ℤ)
      | .sr k => .sr ((show ℤ from i₀) + (show ℤ from k) * m : ℤ)
    let Ψ : DihedralGroup 0 →* DihedralGroup 0 := MonoidHom.mk' ψ fun x y => by
      rcases x with a | a <;> rcases y with b | b <;> change ℤ at a b
      · show DihedralGroup.r ((a + b) * m : ℤ) = .r (a * m : ℤ) * .r (b * m : ℤ)
        rw [r_mul_r]; exact congrArg _ (add_mul a b m)
      · show DihedralGroup.sr (_ + (b - a) * m : ℤ) = .r (a * m : ℤ) * .sr (_ + b * m : ℤ)
        rw [r_mul_sr]; congr 1
        show (show ℤ from i₀) + (b - a) * m = ((show ℤ from i₀) + b * m) - a * m
        ring
      · show DihedralGroup.sr (_ + (a + b) * m : ℤ) = .sr (_ + a * m : ℤ) * .r (b * m : ℤ)
        rw [sr_mul_r]; congr 1
        show (show ℤ from i₀) + (a + b) * m = ((show ℤ from i₀) + a * m) + b * m
        ring
      · show DihedralGroup.r ((b - a) * m : ℤ) = .sr (_ + a * m : ℤ) * .sr (_ + b * m : ℤ)
        rw [sr_mul_sr]; congr 1
        show (b - a) * m = ((show ℤ from i₀) + b * m) - ((show ℤ from i₀) + a * m)
        ring
    have hΨ : Function.Injective Ψ := fun x y h => by
      rcases x with a | a <;> rcases y with b | b <;> change ℤ at a b
      · exact congrArg _ (mul_right_cancel₀ hm0 (DihedralGroup.r.inj h))
      · exact absurd h nofun
      · exact absurd h nofun
      · exact congrArg _ (mul_right_cancel₀ hm0 (add_left_cancel (DihedralGroup.sr.inj h :)))
    have hrange : Ψ.range = ρ.range := by
      refine le_antisymm ?_ fun x hx => ?_
      · rintro _ ⟨x, rfl⟩
        rcases x with k | k <;> change ℤ at k
        · exact (hmem _).2 ⟨k, rfl⟩
        · exact Subgroup.mul_mem _ hi₀ ((hmem (k * m)).2 ⟨k, rfl⟩)
      · rcases x with j | j <;> change ℤ at j
        · obtain ⟨k, rfl⟩ := (hmem j).1 hx
          exact ⟨.r (show ℤ from k), rfl⟩
        · obtain ⟨k, hk⟩ := (hmem (j - (show ℤ from i₀))).1 (Subgroup.mul_mem _ hi₀ hx)
          exact ⟨.sr (show ℤ from k), congrArg DihedralGroup.sr
            (show (show ℤ from i₀) + k * m = j by omega)⟩
    let E := (MonoidHom.ofInjective hΨ).trans (MulEquiv.subgroupCongr hrange)
    exact ⟨E.symm.toMonoidHom.comp ρ.rangeRestrict,
      E.symm.surjective.comp ρ.rangeRestrict_surjective, fun g => by
        rw [← hker]
        show E.symm (ρ.rangeRestrict g) = 1 ↔ _
        rw [map_eq_one_iff _ E.symm.injective]
        exact Subtype.ext_iff⟩
  · left
    let ψ : Multiplicative ℤ →* DihedralGroup 0 :=
      MonoidHom.mk' (fun k => .r ((toAdd k * m : ℤ))) fun a b =>
        congrArg DihedralGroup.r (add_mul (toAdd a) (toAdd b) m)
    have hψ : Function.Injective ψ := fun a b h =>
      toAdd.injective (mul_right_cancel₀ hm0 (DihedralGroup.r.inj h))
    have hrange : ψ.range = ρ.range := by
      refine le_antisymm ?_ fun x hx => ?_
      · rintro _ ⟨k, rfl⟩
        exact (hmem _).2 ⟨toAdd k, rfl⟩
      · rcases x with j | j
        · obtain ⟨k, hk⟩ := (hmem j).1 hx
          exact ⟨ofAdd k, congrArg DihedralGroup.r hk⟩
        · exact absurd ⟨j, hx⟩ hrefl
    let E := (MonoidHom.ofInjective hψ).trans (MulEquiv.subgroupCongr hrange)
    exact ⟨E.symm.toMonoidHom.comp ρ.rangeRestrict,
      E.symm.surjective.comp ρ.rangeRestrict_surjective, fun g => by
        rw [← hker]
        show E.symm (ρ.rangeRestrict g) = 1 ↔ _
        rw [map_eq_one_iff _ E.symm.injective]
        exact Subtype.ext_iff⟩

end LowDimensionalTopology.Sol
