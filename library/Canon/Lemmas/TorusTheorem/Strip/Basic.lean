/-
Two elements of a plane stabiliser that are independent.
-/
import Canon.Lemmas.TorusTheorem.Ends
import Mathlib.GroupTheory.NoncommCoprod
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Independent elements of a plane stabiliser

An element `a` is independent of `g` when no power of `a` other than the trivial one is a power
of `g`.  If both fix a plane then their powers make up a subgroup of finite index in its
stabiliser, so a plane is determined by them as soon as planes with commensurable stabilisers
agree, and a set in finitely many cosets of the powers of `g` meets a line `n ↦ a ^ n * y`
finitely often.

## Main results

* `TorusTheorem.exists_cover`: the translations carrying a point to the plane.
* `TorusTheorem.eq_of_independent`: two independent elements fix at most one plane.
-/

open Set

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- No nontrivial power of `a` is a power of `g`. -/
def Independent (g a : G) : Prop :=
  ∀ n : ℤ, a ^ n ∈ Subgroup.zpowers g → n = 0

namespace Independent

variable {g a : G}

/-- Inversion keeps independence. -/
theorem inv (h : Independent g a) : Independent g a⁻¹ := fun n hn => by
  rw [inv_zpow'] at hn
  exact neg_eq_zero.1 (h _ hn)

/-- A line meets a set in finitely many cosets of the powers of `g` finitely often. -/
theorem finite_setOf_mem (h : Independent g a) {S : Set G}
    (hS : CosetFinite (Subgroup.zpowers g) S) (y : G) : {n : ℤ | a ^ n * y ∈ S}.Finite := by
  obtain ⟨T, hT⟩ := hS
  refine (T.finite_toSet.biUnion (t := fun f => {n : ℤ | a ^ n * y * f⁻¹ ∈ Subgroup.zpowers g})
    fun f _ => Set.Subsingleton.finite fun m hm n hn => ?_).subset fun n hn => ?_
  · rw [Set.mem_ofPred_eq] at hm hn
    have := Subgroup.mul_mem _ hm (Subgroup.inv_mem _ hn)
    simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel_left] at this
    rw [mul_inv_cancel_left, ← zpow_neg, ← zpow_add] at this
    have := h _ this
    omega
  · obtain ⟨f, hf, hnf⟩ := hT _ hn
    exact mem_biUnion hf hnf

end Independent

/-- A subgroup of finite index covers the group by finitely many of its cosets. -/
theorem cosetFinite_of_relIndex_ne_zero {K H : Subgroup G} (h : K.relIndex H ≠ 0) :
    CosetFinite K (H : Set G) := by
  classical
  have : (K.subgroupOf H).FiniteIndex := ⟨h⟩
  have := Fintype.ofFinite (H ⧸ K.subgroupOf H)
  refine ⟨(Finset.univ : Finset (H ⧸ K.subgroupOf H)).image fun q => ((q.out : H) : G)⁻¹,
    fun x hx => ?_⟩
  let x' : H := ⟨x, hx⟩⁻¹
  refine ⟨((QuotientGroup.mk x' : H ⧸ K.subgroupOf H).out : G)⁻¹,
    Finset.mem_image_of_mem (fun q : H ⧸ K.subgroupOf H => ((q.out : H) : G)⁻¹)
      (Finset.mem_univ _), ?_⟩
  obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (K.subgroupOf H) x'
  rw [hk]
  simpa [x'] using (Subgroup.mem_subgroupOf.1 k.2)

variable (hS : IsPlaneSystem G W) {g a : G} {p : W}
include hS

/-- Elements fixing one plane commute. -/
theorem commute_of_smul_eq {x y : G} (hx : x • p = p) (hy : y • p = p) : Commute x y :=
  let ⟨e⟩ := hS.stabilizer_equiv p
  let ⟨F⟩ := nonempty_frame e
  F.commute hx hy

/-- The subgroup of two independent elements fixing a plane has finite index in the stabiliser. -/
theorem relIndex_ne_zero_of_independent (hg : g ≠ 1) (hgp : g • p = p) (hap : a • p = p)
    (ha : Independent g a) :
    (Subgroup.zpowers g ⊔ Subgroup.zpowers a).relIndex (MulAction.stabilizer G p) ≠ 0 := by
  obtain ⟨e⟩ := hS.stabilizer_equiv p
  refine (exists_frame_or_relIndex_ne_zero e (sup_le (Subgroup.zpowers_le.2 hgp)
    (Subgroup.zpowers_le.2 hap))).resolve_left ?_
  rintro ⟨F, hF⟩
  obtain ⟨i, hi⟩ := Subgroup.mem_zpowers_iff.1
    (hF (Subgroup.mem_sup_left (Subgroup.mem_zpowers g)))
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.1
    (hF (Subgroup.mem_sup_right (Subgroup.mem_zpowers a)))
  have : a ^ i ∈ Subgroup.zpowers g :=
    Subgroup.mem_zpowers_iff.2 ⟨j, by rw [← hi, ← hj, ← zpow_mul, ← zpow_mul, mul_comm]⟩
  exact hg (by rw [← hi, ha i this, zpow_zero])

/-- A plane fixed by `g` is fixed by an element independent of `g`. -/
theorem exists_independent (hgp : g • p = p) : ∃ a : G, a • p = p ∧ Independent g a := by
  obtain ⟨e⟩ := hS.stabilizer_equiv p
  obtain ⟨F⟩ := nonempty_frame e
  obtain ⟨i, j, rfl⟩ := F.exists_elt (show g ∈ MulAction.stabilizer G p from hgp)
  by_cases hi : i = 0
  · refine ⟨F.a, F.a_mem, fun n hn => ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [F.elt_zpow, F.a_zpow, hi, zero_mul] at hk
    exact (F.elt_injective hk).1.symm
  · refine ⟨F.b, F.b_mem, fun n hn => ?_⟩
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 hn
    rw [F.elt_zpow, F.b_zpow] at hk
    obtain ⟨h1, h2⟩ := F.elt_injective hk
    rw [← h2, (mul_eq_zero.1 h1).resolve_left hi, mul_zero]

/-- The translations carrying a point to the plane lie on finitely many lines. -/
theorem exists_cover (hg : g ≠ 1) (hgp : g • p = p) (hap : a • p = p) (ha : Independent g a)
    (u : W) : ∃ T : Finset G, ∀ x : G, x • u = p →
      ∃ f ∈ T, ∃ i n : ℤ, x = g ^ i * (a ^ n * f) := by
  classical
  by_cases hu : ∃ x₁ : G, x₁ • u = p
  swap
  · exact ⟨∅, fun x hx => (hu ⟨x, hx⟩).elim⟩
  obtain ⟨x₁, hx₁⟩ := hu
  obtain ⟨T, hT⟩ := (cosetFinite_of_relIndex_ne_zero
    (relIndex_ne_zero_of_independent hS hg hgp hap ha)).mul_right x₁
  refine ⟨T, fun x hx => ?_⟩
  obtain ⟨f, hf, hxf⟩ := hT x (show x * x₁⁻¹ ∈ MulAction.stabilizer G p by
    rw [MulAction.mem_stabilizer_iff, mul_smul, ← hx₁, inv_smul_smul, hx, hx₁])
  have hc : Commute g a := commute_of_smul_eq hS hgp hap
  have hc' : ∀ (m n : Multiplicative ℤ), Commute (zpowersHom G g m) (zpowersHom G a n) :=
    fun m n => by simpa using hc.zpow_zpow m.toAdd n.toAdd
  rw [← Subgroup.range_zpowersHom g, ← Subgroup.range_zpowersHom a,
    ← MonoidHom.noncommCoprod_range (f := zpowersHom G g) (g := zpowersHom G a) (comm := hc')]
    at hxf
  obtain ⟨⟨m, n⟩, hmn⟩ := hxf
  refine ⟨f, hf, m.toAdd, n.toAdd, ?_⟩
  rw [← mul_assoc, ← eq_mul_inv_iff_mul_eq.1 hmn]
  simp

/-- On the lines over a plane the translations with a property rare on each line are few. -/
theorem cosetFinite_smul_eq (hg : g ≠ 1) (hgp : g • p = p) (hap : a • p = p) (ha : Independent g a) (u : W) {P : G → Prop}
    (hP : ∀ (i : ℤ) x, P (g ^ i * x) → P x) (hfin : ∀ f, {n : ℤ | P (a ^ n * f)}.Finite) :
    CosetFinite (Subgroup.zpowers g) {x | x • u = p ∧ P x} := by
  classical
  obtain ⟨T, hT⟩ := exists_cover hS hg hgp hap ha u
  refine ⟨T.biUnion fun f => (hfin f).toFinset.image fun n => a ^ n * f, fun x hx => ?_⟩
  obtain ⟨f, hf, i, n, rfl⟩ := hT x hx.1
  refine ⟨a ^ n * f, Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_image_of_mem _
    ((hfin f).mem_toFinset.2 (hP _ _ hx.2))⟩, ?_⟩
  rw [mul_inv_cancel_right]
  exact Subgroup.mem_zpowers_iff.2 ⟨i, rfl⟩

/-- Two independent elements fix at most one plane, if planes with commensurable stabilisers
agree. -/
theorem eq_of_independent
    (hnv : ∀ p q : W, (MulAction.stabilizer G p).relIndex (MulAction.stabilizer G q) ≠ 0 → p = q)
    (hg : g ≠ 1) {q : W} (hgp : g • p = p) (hap : a • p = p) (hgq : g • q = q) (haq : a • q = q)
    (ha : Independent g a) : p = q :=
  hnv p q fun h => relIndex_ne_zero_of_independent hS hg hgq haq ha
    (Subgroup.relIndex_eq_zero_of_le_left (sup_le (Subgroup.zpowers_le.2 hgp)
      (Subgroup.zpowers_le.2 hap)) h)

end TorusTheorem
