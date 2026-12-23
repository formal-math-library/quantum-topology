/-
Cuspidal elements of the vertex groups of a tree of pieces.
-/
import Canon.Lemmas.GroupTheory.TreeTranslation
import Canon.Lemmas.Manifold3.Pattern.KeptFaces
import Mathlib.Algebra.Group.Subgroup.Ker

/-!
# Cuspidal elements of the vertex groups

Where a cusp of the parent is cut by the surface, the child has an annular cusp: an element of
infinite order of the vertex stabiliser fixes two faces of the child that are not adjacent.  With
the product of their reflections it spans a free abelian subgroup of rank two of the reflection
group of the child, so it is cuspidal.  For new faces on two different edges this is automatic.

An element of a free abelian subgroup of rank two of the parent's group that lies in a vertex
group is cuspidal if the whole subgroup does, and otherwise it lies in the group of an edge at
the vertex, up to conjugation in the vertex group.

## Main results

* `CoxeterExtension.eq_zero_of_gen_mul_gen_zpow`: the reflections of two nonadjacent faces
  generate an infinite dihedral group.
* `Manifold3.Pattern.TreeOfPieces.isCuspidal_of_fixed_faces`: the element is cuspidal.
-/

attribute [-simp] CoxeterMatrix.toCoxeterSystem_simple

open Function

noncomputable section

namespace CoxeterExtension

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} (hD : IsInvariant G D)

/-- The reflections of two nonadjacent vertices have a product of infinite order. -/
theorem eq_zero_of_gen_mul_gen_zpow {u v : F} (hne : u ≠ v) (hadj : ¬ D.Adj u v) {j : ℤ}
    (h : (gen hD u * gen hD v) ^ j = 1) : j = 0 := by
  classical
  let f : F → Equiv.Perm ℤ := fun x =>
    if x = u then Equiv.neg ℤ else if x = v then Equiv.subLeft 1 else 1
  have h₂ : ∀ x, f x * f x = 1 := fun x => by
    simp only [f]
    split_ifs <;> ext n <;> simp
  have hc : ∀ x y, D.Adj x y → Commute (f x) (f y) := fun x y hxy => by
    by_cases hx : x = u ∨ x = v
    · by_cases hy : y = u ∨ y = v
      · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        exacts [.refl _, absurd hxy hadj, absurd hxy.symm hadj, .refl _]
      · rw [not_or] at hy
        simp [f, hy.1, hy.2]
    · rw [not_or] at hx
      simp [f, hx.1, hx.2]
  have h' : (gen hD u * gen hD v).left ^ j = 1 := by
    have hi : gen hD u * gen hD v = SemidirectProduct.inl (gen hD u * gen hD v).left := by
      ext <;> simp
    rw [hi, ← map_zpow, ← map_one (SemidirectProduct.inl (φ := autHom hD))] at h
    exact SemidirectProduct.inl_injective h
  have hl : (gen hD u * gen hD v).left =
      D.coxeterMatrix.toCoxeterSystem.simple u * D.coxeterMatrix.toCoxeterSystem.simple v := by
    simp [gen]
  have key := congrArg (D.coxeterLift f h₂ hc) h'
  rw [map_zpow, hl, map_mul, SimpleGraph.coxeterLift_simple, SimpleGraph.coxeterLift_simple,
    map_one] at key
  have hshift : f u * f v = Equiv.addRight (-1) := by
    ext n
    simp [f, hne.symm]
    omega
  rw [hshift] at key
  have hz := congrArg (fun e : Equiv.Perm ℤ => e 0) key
  simpa using hz

/-- Every element is a product of elements of the acting group and reflections. -/
theorem exists_list_prod_eq (z : Ext hD) :
    ∃ l : List (G ⊕ F), (l.map (Sum.elim (fun g => incl hD g) fun x => gen hD x)).prod = z := by
  rw [← SemidirectProduct.inl_left_mul_inr_right z]
  obtain ⟨l, hl⟩ : ∃ l : List (G ⊕ F),
      (l.map (Sum.elim (fun g => incl hD g) fun x => gen hD x)).prod =
        SemidirectProduct.inl z.left := by
    induction z.left using D.coxeterMatrix.toCoxeterSystem.simple_induction_left with
    | one => exact ⟨[], by simp⟩
    | mul_simple_left w x ih =>
      obtain ⟨l, hl⟩ := ih
      exact ⟨.inr x :: l, by rw [List.map_cons, List.prod_cons, hl, map_mul]; rfl⟩
  exact ⟨l ++ [.inl z.right], by
    rw [List.map_append, List.prod_append, hl]
    simp [incl]⟩

end CoxeterExtension

namespace Manifold3.Pattern.TreeOfPieces

open CoxeterExtension

variable {G F V K N : Type} [Group G] [MulAction G F] {D : SimpleGraph F}
  {s : F → F → F → SignType} [MulAction G V] [MulAction G K] [MulAction G N]
  (𝒯 : TreeOfPieces G D s V K N) (hD : IsInvariant G D)

/-- An element of infinite order that fixes two nonadjacent faces of a child is cuspidal. -/
theorem isCuspidal_of_fixed_faces {x : V} (g : MulAction.stabilizer G x) {a b : 𝒯.Child x}
    (hab : a ≠ b) (hadj : ¬ (𝒯.childGraph x).Adj a b) (ha : g • a = a) (hb : g • b = b)
    (hord : ∀ i : ℤ, g ^ i = 1 → i = 0) : 𝒯.IsCuspidal hD x (incl hD (g : G)) := by
  set hx := 𝒯.isInvariant_childGraph x
  let p : Ext hx := gen hx a * gen hx b
  have hcomm : Commute (incl hx g) p := by
    refine Commute.mul_right ?_ ?_ <;>
      · rw [commute_iff_eq, ← mul_inv_eq_iff_eq_mul, incl_mul_gen_mul_inv]
        simp [ha, hb]
  let f : Multiplicative (ℤ × ℤ) →* Ext hx :=
    { toFun := fun q => incl hx g ^ q.toAdd.1 * p ^ q.toAdd.2
      map_one' := by simp
      map_mul' := fun q r => by
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add]
        rw [mul_assoc, mul_assoc, ← mul_assoc (incl hx g ^ r.toAdd.1),
          (hcomm.zpow_zpow r.toAdd.1 q.toAdd.2).eq, mul_assoc] }
  have hf : Injective f := (injective_iff_map_eq_one f).2 fun q hq => by
    obtain ⟨⟨i, j⟩, rfl⟩ := Multiplicative.ofAdd.surjective q
    change incl hx g ^ i * p ^ j = 1 at hq
    have hi : i = 0 := by
      have := congrArg SemidirectProduct.rightHom hq
      rw [map_mul, map_zpow, map_zpow, map_one] at this
      refine hord i ?_
      simpa [p] using this
    subst hi
    rw [zpow_zero, one_mul] at hq
    obtain rfl : j = 0 := eq_zero_of_gen_mul_gen_zpow hx hab hadj hq
    rfl
  refine ⟨[.inl g], by simp, f.range, 1, one_ne_zero, ⟨(MonoidHom.ofInjective hf).symm⟩,
    Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ)), ?_⟩
  simp [f]

/-- An element of the group of the kept faces with a nonzero power in a free abelian subgroup of
rank two of the child's group is cuspidal. -/
theorem isCuspidal_of_keptToChild_pow_mem {x : V} (z : Ext (𝒯.isInvariant_keptGraph x))
    {f : Multiplicative (ℤ × ℤ) →* Ext (𝒯.isInvariant_childGraph x)} (hf : Injective f)
    {n : ℕ} (hn : n ≠ 0) (h : 𝒯.keptToChild x z ^ n ∈ f.range) :
    𝒯.IsCuspidal hD x (𝒯.keptToParent hD x z) := by
  obtain ⟨l, rfl⟩ := exists_list_prod_eq (𝒯.isInvariant_keptGraph x) z
  refine ⟨l, ?_, f.range, n, hn, ⟨(MonoidHom.ofInjective hf).symm⟩, ?_⟩
  · rw [map_list_prod, List.map_map]
    congr 2
    funext a
    cases a <;> simp
  · rw [map_list_prod, List.map_map] at h
    refine (congrArg (fun m : List _ => m.prod ^ n ∈ f.range) ?_).mpr h
    refine congrArg (fun φ => l.map φ) (funext fun a => ?_)
    cases a <;> simp

end Manifold3.Pattern.TreeOfPieces

end
