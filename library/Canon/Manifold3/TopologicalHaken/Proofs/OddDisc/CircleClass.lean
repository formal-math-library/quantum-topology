/-
Classes mod two of triangulated surfaces and maps of them to the circle.
-/
import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.Coherent
import Canon.Other.Proofs.Lemmas.Manifold.PL.Face
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.RootCocycle
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Pi

/-!
# Classes mod two of oriented surfaces as circle valued maps

A chain of edges that bounds no triangles mod two has an odd total for some edge function that is
even on every triangle.  On a closed surface with coherently oriented triangles the edges where such
a function is one form circles in the dual graph, so their crossings with signs give an integral
function.  Read as an angle, affine on every triangle, it is a nowhere zero complex function; a
square root of it on a cycle of edges makes the total there even.

## Main results

* `NormalSurfaces.Haken.exists_cocycle_sum_eq_one`.
* `NormalSurfaces.Haken.exists_integer_lift`.
* `NormalSurfaces.Haken.exists_angleMap`.
-/

open Finset
open Canon Canon.TriangleSurface

namespace NormalSurfaces.Haken

/-- The total on the three sides of a triangle. -/
theorem sum_powersetCard_triangle {α : Type*} [DecidableEq α] {x y w : α} (hxy : x ≠ y)
    (hyw : y ≠ w) (hxw : x ≠ w) (f : Finset α → ZMod 2) :
    ∑ e ∈ ({x, y, w} : Finset α).powersetCard 2, f e = f {x, y} + f {y, w} + f {x, w} := by
  have hset : ({x, y, w} : Finset α).powersetCard 2 = {{x, y}, {y, w}, {x, w}} := by
    ext e
    simp only [mem_powersetCard, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hsub, hc⟩
      obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hc
      simp only [insert_subset_iff, singleton_subset_iff, mem_insert, mem_singleton] at hsub
      rcases hsub with ⟨rfl | rfl | rfl, rfl | rfl | rfl⟩ <;>
        first | exact absurd rfl hpq | simp [pair_comm]
    · rintro (rfl | rfl | rfl) <;> simp [insert_subset_iff, hxy, hyw, hxw]
  have hne : ∀ {p q r s v : α}, v ∈ ({p, q} : Finset α) → v ∉ ({r, s} : Finset α) →
      ({p, q} : Finset α) ≠ {r, s} := fun h h' e => h' (e ▸ h)
  have h₁ : ({x, y} : Finset α) ≠ {y, w} := hne (v := x) (by simp) (by simp [hxy, hxw])
  have h₂ : ({x, y} : Finset α) ≠ {x, w} := hne (v := y) (by simp) (by simp [hxy.symm, hyw])
  have h₃ : ({y, w} : Finset α) ≠ {x, w} := hne (v := y) (by simp) (by simp [hxy.symm, hyw])
  rw [hset, sum_insert (by simp [h₁, h₂]), sum_pair h₃, add_assoc]

/-- Two involutions without fixed points of a finite type have a colour that both change. -/
theorem exists_alternation {ι : Type*} [Fintype ι] {a b : ι → ι} (ha : Function.Involutive a)
    (ha' : ∀ i, a i ≠ i) (hb : Function.Involutive b) (hb' : ∀ i, b i ≠ i) :
    ∃ D : ι → Prop, ∀ i, (D (a i) ↔ ¬ D i) ∧ (D (b i) ↔ ¬ D i) := by
  classical
  set σ : Equiv.Perm ι := ha.toPerm * hb.toPerm with hσdef
  have hσ : ∀ i, σ i = a (b i) := fun i => rfl
  have hrev : ∀ (m : ℤ) i, a ((σ ^ m) i) = (σ ^ (-m)) (a i) := by
    have hinv : ha.toPerm * σ * ha.toPerm⁻¹ = σ⁻¹ := Equiv.ext fun i => by
      simp [hσdef, Function.Involutive.toPerm_symm, Equiv.Perm.inv_def, ha _]
    intro m i
    have h := conj_zpow (i := m) (a := ha.toPerm) (b := σ)
    rw [hinv, inv_zpow'] at h
    simp [h, Function.Involutive.toPerm_symm, Equiv.Perm.inv_def, ha _]
  -- the two cycles of an incidence and of its image differ
  have hne : ∀ i, ¬ σ.SameCycle i (a i) := by
    rintro i ⟨k, hk⟩
    obtain ⟨m, rfl | rfl⟩ := Int.even_or_odd' k
    · refine ha' ((σ ^ m) i) ?_
      rw [hrev, ← hk, ← Equiv.Perm.mul_apply, ← zpow_add, show -m + 2 * m = m by ring]
    · refine hb' ((σ ^ m) i) (ha.injective ?_)
      rw [← hσ, ← Equiv.Perm.mul_apply, ← zpow_one_add, hrev, ← hk, ← Equiv.Perm.mul_apply,
        ← zpow_add, show -m + (2 * m + 1) = 1 + m by ring]
  let cls : ι → Finset ι := fun i => univ.filter (σ.SameCycle i)
  have hcls : ∀ {i j}, σ.SameCycle i j → cls i = cls j := fun h => by
    ext x
    simpa [cls] using ⟨fun hx => h.symm.trans hx, fun hx => h.trans hx⟩
  have hdiff : ∀ i, cls i ≠ cls (a i) := fun i h => hne i (by
    have hm : a i ∈ cls i := h ▸ by simp [cls, Equiv.Perm.SameCycle.refl]
    simpa [cls] using hm)
  let n : ι → ℕ := fun i => (Fintype.equivFin (Finset ι) (cls i)).val
  refine ⟨fun i => n i < n (a i), fun i => ?_⟩
  have hlt : n i ≠ n (a i) := fun h =>
    hdiff i ((Fintype.equivFin (Finset ι)).injective (Fin.ext h))
  have hb₁ : n (b i) = n (a i) := by
    simp only [n]
    rw [hcls (i := b i) (j := a i) ⟨1, by rw [zpow_one, hσ, hb i]⟩]
  have hb₂ : n (a (b i)) = n i := by
    simp only [n]
    rw [← hσ, hcls (i := σ i) (j := i) ⟨-1, by simp⟩]
  refine ⟨?_, ?_⟩
  · show n (a i) < n (a (a i)) ↔ ¬ n i < n (a i)
    rw [ha i]
    omega
  · show n (b i) < n (a (b i)) ↔ ¬ n i < n (a i)
    rw [hb₁, hb₂]
    omega

variable {α : Type*} [DecidableEq α] {S T : Finset (Finset α)}

/-- A chain of edges that bounds no triangles has an odd total for some cocycle. -/
theorem exists_cocycle_sum_eq_one {z : Finset α → ZMod 2}
    (h : ¬ ∃ R, ∀ e ∈ edges T, coboundary T R e = z e) :
    ∃ f : Finset α → ZMod 2, (∀ t ∈ T, ∑ e ∈ t.powersetCard 2, f e = 0) ∧
      ∑ e ∈ edges T, z e * f e = 1 := by
  classical
  let A : (T → ZMod 2) →ₗ[ZMod 2] (edges T → ZMod 2) :=
    (Matrix.of fun (e : edges T) (t : T) => if e.1 ⊆ t.1 then (1 : ZMod 2) else 0).mulVecLin
  have hA : ∀ (r : T → ZMod 2) (e : edges T),
      A r e = ∑ t : T, if e.1 ⊆ t.1 then r t else 0 := fun r e => by
    simp [A, Matrix.mulVec, dotProduct]
  have hz : (fun e : edges T => z e.1) ∉ LinearMap.range A := by
    rintro ⟨r, hr⟩
    refine h ⟨fun t => if ht : t ∈ T then r ⟨t, ht⟩ else 0, fun e he => ?_⟩
    rw [← congrFun hr ⟨e, he⟩, hA, coboundary, sum_filter, ← sum_coe_sort T]
    simp
  obtain ⟨φ, hφz, hφ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hz inferInstance
  let f : Finset α → ZMod 2 := fun e =>
    if he : e ∈ edges T then φ fun e' => if (⟨e, he⟩ : edges T) = e' then 1 else 0 else 0
  have hφf : ∀ y : edges T → ZMod 2, φ y = ∑ e : edges T, y e * f e.1 := fun y => by
    rw [φ.pi_apply_eq_sum_univ y]
    exact sum_congr rfl fun e _ => by simp [f, e.2]
  refine ⟨f, fun t ht => ?_, ?_⟩
  · have h0 : φ (A (Pi.single ⟨t, ht⟩ 1)) = 0 :=
      (Submodule.eq_bot_iff _).1 hφ _ ⟨_, LinearMap.mem_range_self _ _, rfl⟩
    rw [hφf] at h0
    have hset : t.powersetCard 2 = (edges T).filter (· ⊆ t) := by
      ext e
      simp only [mem_powersetCard, mem_filter, mem_edges]
      exact ⟨fun he => ⟨⟨he.2, t, ht, he.1⟩, he.1⟩, fun he => ⟨he.2, he.1.1⟩⟩
    rw [hset, sum_filter, ← sum_coe_sort (edges T)]
    refine Eq.trans ?_ h0
    refine sum_congr rfl fun e _ => ?_
    rw [hA, sum_eq_single (⟨t, ht⟩ : T) (fun u _ hu => by simp [hu]) fun hn =>
      absurd (mem_univ _) hn]
    simp
  · rw [← sum_coe_sort (edges T), ← hφf fun e => z e.1]
    exact (by decide : ∀ r : ZMod 2, r ≠ 0 → r = 1) _ hφz

/-- A member of a pair has one companion. -/
private theorem existsUnique_ne {γ : Type*} [DecidableEq γ] {s : Finset γ} {x : γ}
    (hs : s.card = 2) (hx : x ∈ s) : ∃! y, y ∈ s ∧ y ≠ x := by
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hs
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨q, ⟨by simp, hpq.symm⟩, fun y hy => by simpa [hy.2] using hy.1⟩
  · obtain rfl := mem_singleton.1 hx
    exact ⟨p, ⟨by simp, hpq⟩, fun y hy => by simpa [hy.2] using hy.1⟩

omit [DecidableEq α] in
/-- A triangle with even total has two odd edges when it has one. -/
private theorem card_oddEdges {t : Finset α} (ht : t.card = 3) {f : Finset α → ZMod 2}
    (hf : ∑ e ∈ t.powersetCard 2, f e = 0) {e : Finset α} (he : e ∈ t.powersetCard 2)
    (h1 : f e = 1) : ((t.powersetCard 2).filter fun e => f e = 1).card = 2 := by
  have hle : ((t.powersetCard 2).filter fun e => f e = 1).card ≤ 3 := by
    refine (card_filter_le _ _).trans ?_
    rw [card_powersetCard, ht]
    rfl
  have hpos : 0 < ((t.powersetCard 2).filter fun e => f e = 1).card :=
    card_pos.2 ⟨e, mem_filter.2 ⟨he, h1⟩⟩
  rw [← sum_filter_add_sum_filter_not _ (fun e => f e = 1),
    sum_congr rfl fun e he => (mem_filter.1 he).2, sum_eq_zero (s := filter _ _) fun e he =>
      (by decide : ∀ r : ZMod 2, r ≠ 1 → r = 0) _ (mem_filter.1 he).2, add_zero, sum_const,
    nsmul_one, ZMod.natCast_eq_zero_iff_even] at hf
  obtain ⟨k, hk⟩ := hf
  omega

/-- An even edge function on a closed surface has a choice at the incidences of its odd edges that
changes across every such edge and inside every triangle. -/
private theorem exists_crossing (h3 : ∀ t ∈ S, t.card = 3) (h2 : ∀ e ∈ edges S, degree S e = 2)
    {f : Finset α → ZMod 2} (hf : ∀ t ∈ S, ∑ e ∈ t.powersetCard 2, f e = 0) :
    ∃ D : Finset α → Finset α → Prop,
      (∀ e ∈ edges S, f e = 1 → ∀ t ∈ S, e ⊆ t → ∀ t' ∈ S, e ⊆ t' → t' ≠ t →
        (D e t' ↔ ¬ D e t)) ∧
      ∀ t ∈ S, ∀ e ∈ t.powersetCard 2, f e = 1 → ∀ e' ∈ t.powersetCard 2, f e' = 1 → e' ≠ e →
        (D e' t ↔ ¬ D e t) := by
  classical
  let ι := ↥((edges S ×ˢ S).filter fun p => p.1 ⊆ p.2 ∧ f p.1 = 1)
  have hι : ∀ i : ι, i.1.1 ∈ edges S ∧ i.1.2 ∈ S ∧ i.1.1 ⊆ i.1.2 ∧ f i.1.1 = 1 := fun i => by
    obtain ⟨h, h'⟩ := mem_filter.1 i.2
    exact ⟨(mem_product.1 h).1, (mem_product.1 h).2, h'⟩
  have hpow : ∀ i : ι, i.1.1 ∈ (i.1.2).powersetCard 2 := fun i =>
    mem_powersetCard.2 ⟨(hι i).2.2.1, (mem_edges.1 (hι i).1).1⟩
  have hmk : ∀ t ∈ S, ∀ e ∈ t.powersetCard 2, f e = 1 →
      (e, t) ∈ (edges S ×ˢ S).filter fun p => p.1 ⊆ p.2 ∧ f p.1 = 1 := fun t ht e he h1 => by
    obtain ⟨hsub, hc⟩ := mem_powersetCard.1 he
    exact mem_filter.2 ⟨mem_product.2 ⟨mem_edges.2 ⟨hc, t, ht, hsub⟩, ht⟩, hsub, h1⟩
  -- the other triangle at an edge and the other odd edge of a triangle
  have hα : ∀ i : ι, ∃! u, u ∈ S.filter (i.1.1 ⊆ ·) ∧ u ≠ i.1.2 := fun i =>
    existsUnique_ne (h2 _ (hι i).1) (mem_filter.2 ⟨(hι i).2.1, (hι i).2.2.1⟩)
  have hβ : ∀ i : ι, ∃! e, e ∈ (i.1.2.powersetCard 2).filter (f · = 1) ∧ e ≠ i.1.1 := fun i =>
    existsUnique_ne (card_oddEdges (h3 _ (hι i).2.1) (hf _ (hι i).2.1) (hpow i) (hι i).2.2.2)
      (mem_filter.2 ⟨hpow i, (hι i).2.2.2⟩)
  choose u hu hu' using hα
  choose e he he' using hβ
  have hu₀ := fun i => mem_filter.1 (hu i).1
  have he₀ := fun i => mem_filter.1 (he i).1
  let a : ι → ι := fun i => ⟨(i.1.1, u i), mem_filter.2
    ⟨mem_product.2 ⟨(hι i).1, (hu₀ i).1⟩, (hu₀ i).2, (hι i).2.2.2⟩⟩
  let b : ι → ι := fun i => ⟨(e i, i.1.2), hmk _ (hι i).2.1 _ (he₀ i).1 (he₀ i).2⟩
  obtain ⟨D, hD⟩ := exists_alternation (a := a) (b := b)
    (fun i => Subtype.ext (Prod.ext rfl (hu' (a i) i.1.2
      ⟨mem_filter.2 ⟨(hι i).2.1, (hι i).2.2.1⟩, fun h => (hu i).2 h.symm⟩).symm))
    (fun i h => (hu i).2 (congrArg (fun j : ι => j.1.2) h))
    (fun i => Subtype.ext (Prod.ext (he' (b i) i.1.1
      ⟨mem_filter.2 ⟨hpow i, (hι i).2.2.2⟩, fun h => (he i).2 h.symm⟩).symm rfl))
    (fun i h => (he i).2 (congrArg (fun j : ι => j.1.1) h))
  let D' : Finset α → Finset α → Prop := fun e t =>
    if h : (e, t) ∈ (edges S ×ˢ S).filter fun p => p.1 ⊆ p.2 ∧ f p.1 = 1 then D ⟨_, h⟩ else False
  refine ⟨D', fun d hd h1 t ht hdt t' ht' hdt' hne => ?_, fun t ht d hd h1 d' hd' h1' hne => ?_⟩
  · have hp := fun t ht (h : d ⊆ t) => hmk t ht d (mem_powersetCard.2 ⟨h, (mem_edges.1 hd).1⟩) h1
    simp only [D', dif_pos (hp t ht hdt), dif_pos (hp t' ht' hdt')]
    have hi : (⟨_, hp t' ht' hdt'⟩ : ι) = a ⟨_, hp t ht hdt⟩ :=
      Subtype.ext (Prod.ext rfl (hu' _ t' ⟨mem_filter.2 ⟨ht', hdt'⟩, hne⟩))
    rw [hi]
    exact (hD _).1
  · simp only [D', dif_pos (hmk t ht d hd h1), dif_pos (hmk t ht d' hd' h1')]
    have hi : (⟨_, hmk t ht d' hd' h1'⟩ : ι) = b ⟨_, hmk t ht d hd h1⟩ :=
      Subtype.ext (Prod.ext (he' _ d' ⟨mem_filter.2 ⟨hd', h1'⟩, hne⟩) rfl)
    rw [hi]
    exact (hD _).2

/-- A coherent orientation turns cyclically. -/
private theorem coherent_rotate_iff {P : α → α → α → Prop} (hP : IsCoherent S P) {x y w : α}
    (h : ({x, y, w} : Finset α) ∈ S) : P x y w ↔ P y w x := by
  have e₁ : ({y, w, x} : Finset α) = {x, y, w} := by
    ext z; simp only [mem_insert, mem_singleton]; tauto
  have e₂ : ({w, x, y} : Finset α) = {x, y, w} := by
    ext z; simp only [mem_insert, mem_singleton]; tauto
  exact ⟨hP.rotate _ _ _ h, fun h' => hP.rotate _ _ _ (e₂ ▸ h) (hP.rotate _ _ _ (e₁ ▸ h) h')⟩

open scoped Classical in
/-- Signed crossings of odd edges that change inside every triangle add up on it. -/
private theorem add_eq_of_crossing {P : α → α → α → Prop} (hP : IsCoherent S P)
    {f : Finset α → ZMod 2} {D : Finset α → Finset α → Prop}
    (hflip : ∀ t ∈ S, ∀ e ∈ t.powersetCard 2, f e = 1 → ∀ e' ∈ t.powersetCard 2, f e' = 1 →
      e' ≠ e → (D e' t ↔ ¬ D e t))
    {C : α → α → ℤ} (hzero : ∀ {x y}, f {x, y} ≠ 1 → C x y = 0)
    (hval : ∀ {x y w : α}, ({x, y, w} : Finset α) ∈ S → f {x, y} = 1 →
      C x y = if D {x, y} {x, y, w} ↔ P x y w then 1 else -1)
    {x y w : α} (ht : ({x, y, w} : Finset α) ∈ S) (hxy : x ≠ y) (hyw : y ≠ w) (hxw : x ≠ w)
    (hsum : ∑ e ∈ ({x, y, w} : Finset α).powersetCard 2, f e = 0) : C x y + C y w = C x w := by
  rw [sum_powersetCard_triangle hxy hyw hxw, add_assoc] at hsum
  have hne : ∀ {p q r s v : α}, v ∈ ({p, q} : Finset α) → v ∉ ({r, s} : Finset α) →
      ({p, q} : Finset α) ≠ {r, s} := fun h h' e => h' (e ▸ h)
  have h1 : ({x, y} : Finset α) ≠ {y, w} := hne (v := x) (by simp) (by simp [hxy, hxw])
  have h2 : ({x, y} : Finset α) ≠ {x, w} := hne (v := y) (by simp) (by simp [hxy.symm, hyw])
  have h3 : ({y, w} : Finset α) ≠ {x, w} := hne (v := y) (by simp) (by simp [hxy.symm, hyw])
  have mxy : ({x, y} : Finset α) ∈ ({x, y, w} : Finset α).powersetCard 2 :=
    mem_powersetCard.2 ⟨by simp [insert_subset_iff], card_pair hxy⟩
  have myw : ({y, w} : Finset α) ∈ ({x, y, w} : Finset α).powersetCard 2 :=
    mem_powersetCard.2 ⟨by simp, card_pair hyw⟩
  have mxw : ({x, w} : Finset α) ∈ ({x, y, w} : Finset α).powersetCard 2 :=
    mem_powersetCard.2 ⟨by simp [insert_subset_iff], card_pair hxw⟩
  have hyzx : ({y, w, x} : Finset α) = {x, y, w} := by
    ext z; simp only [mem_insert, mem_singleton]; tauto
  have hwxy : ({w, x, y} : Finset α) = {x, y, w} := by
    ext z; simp only [mem_insert, mem_singleton]; tauto
  have hxwy : ({x, w, y} : Finset α) = {x, y, w} := by rw [pair_comm w y]
  have hPyzx : P y w x ↔ P x y w := (coherent_rotate_iff hP ht).symm
  have hPxwy : P x w y ↔ ¬ P x y w := by
    have h₁ := coherent_rotate_iff hP (hwxy.symm ▸ ht : ({w, x, y} : Finset α) ∈ S)
    have h₂ := hP.swap w x y (hwxy.symm ▸ ht)
    have h₃ := coherent_rotate_iff hP (hyzx.symm ▸ ht : ({y, w, x} : Finset α) ∈ S)
    tauto
  have vxy := hval ht
  have vyw := hval (hyzx.symm ▸ ht : ({y, w, x} : Finset α) ∈ S)
  have vxw := hval (hxwy.symm ▸ ht : ({x, w, y} : Finset α) ∈ S)
  simp only [hyzx, hPyzx] at vyw
  simp only [hxwy, hPxwy] at vxw
  rcases (by decide : ∀ r s u : ZMod 2, r + (s + u) = 0 →
      (r = 1 ∧ s = 1 ∧ u ≠ 1) ∨ (r = 1 ∧ s ≠ 1 ∧ u = 1) ∨ (r ≠ 1 ∧ s = 1 ∧ u = 1) ∨
        (r ≠ 1 ∧ s ≠ 1 ∧ u ≠ 1)) _ _ _ hsum with
    ⟨fxy, fyw, fxw⟩ | ⟨fxy, fyw, fxw⟩ | ⟨fxy, fyw, fxw⟩ | ⟨fxy, fyw, fxw⟩
  · have hd := hflip _ ht _ mxy fxy _ myw fyw h1.symm
    by_cases hD : D {x, y} {x, y, w} <;> by_cases hp : P x y w <;>
      simp [vxy fxy, vyw fyw, hzero fxw, hD, hp, hd]
  · have hd := hflip _ ht _ mxy fxy _ mxw fxw h2.symm
    by_cases hD : D {x, y} {x, y, w} <;> by_cases hp : P x y w <;>
      simp [vxy fxy, vxw fxw, hzero fyw, hD, hp, hd]
  · have hd := hflip _ ht _ myw fyw _ mxw fxw h3.symm
    by_cases hD : D {y, w} {x, y, w} <;> by_cases hp : P x y w <;>
      simp [vyw fyw, vxw fxw, hzero fxy, hD, hp, hd]
  · rw [hzero fxy, hzero fyw, hzero fxw, add_zero]

/-- An edge function that is even on the triangles of a coherently oriented closed surface is the
parity of an integral function of the pairs of vertices that adds up on every triangle. -/
theorem exists_integer_lift {P : α → α → α → Prop} (hP : IsCoherent S P)
    (h3 : ∀ t ∈ S, t.card = 3) (h2 : ∀ e ∈ edges S, degree S e = 2) {f : Finset α → ZMod 2}
    (hf : ∀ t ∈ S, ∑ e ∈ t.powersetCard 2, f e = 0) :
    ∃ C : α → α → ℤ, (∀ t ∈ S, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, C a b + C b c = C a c) ∧
      ∀ a b, a ≠ b → {a, b} ∈ edges S → (C a b : ZMod 2) = f {a, b} := by
  classical
  obtain ⟨D, hacross, hflip⟩ := exists_crossing h3 h2 hf
  -- the direction in which an edge is crossed
  let Pos : α → α → Prop := fun x y =>
    ∃ w, ({x, y, w} : Finset α) ∈ S ∧ (D {x, y} {x, y, w} ↔ P x y w)
  let C : α → α → ℤ := fun x y =>
    if x ≠ y ∧ f {x, y} = 1 then (if Pos x y then 1 else -1) else 0
  have hiff : ∀ {x y w : α}, ({x, y, w} : Finset α) ∈ S → f {x, y} = 1 →
      (Pos x y ↔ (D {x, y} {x, y, w} ↔ P x y w)) := by
    intro x y w ht h1
    refine ⟨fun ⟨v, hv, hj⟩ => ?_, fun h => ⟨w, ht, h⟩⟩
    by_cases hwv : w = v
    · subst hwv
      exact hj
    obtain ⟨hxy, -, -⟩ := ne_of_card_eq_three (h3 _ ht)
    have hne : ({x, y, v} : Finset α) ≠ {x, y, w} := fun h => hwv (by
      obtain ⟨-, hyw, hxw⟩ := ne_of_card_eq_three (h3 _ ht)
      have hm : w ∈ ({x, y, v} : Finset α) := h ▸ (by simp)
      simpa [hxw.symm, hyw.symm] using hm)
    have hd := hacross _ (mem_edges.2 ⟨card_pair hxy, _, ht, by simp [insert_subset_iff]⟩) h1 _ ht
      (by simp [insert_subset_iff]) _ hv (by simp [insert_subset_iff]) hne
    rw [hP.opposite x y w v ht hv hwv]
    tauto
  have hC : ∀ {x y w : α}, ({x, y, w} : Finset α) ∈ S → f {x, y} = 1 →
      C x y = if D {x, y} {x, y, w} ↔ P x y w then 1 else -1 := fun ht h1 => by
    simp only [C, if_pos (And.intro (ne_of_card_eq_three (h3 _ ht)).1 h1)]
    exact if_congr (hiff ht h1) rfl rfl
  have hzero : ∀ {x y}, ¬ (x ≠ y ∧ f {x, y} = 1) → C x y = 0 := fun h => if_neg h
  refine ⟨C, fun t ht x hx y hy w hw => ?_, fun x y hxy he => ?_⟩
  swap
  · rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) (f {x, y}) with h | h
    · rw [hzero (fun h' => by simp [h] at h'), h, Int.cast_zero]
    · simp only [C, if_pos (And.intro hxy h), h]
      split_ifs <;> simp
  have hanti : ∀ {x y : α}, x ∈ t → y ∈ t → C y x = -C x y := by
    intro x y hx hy
    by_cases h : x ≠ y ∧ f {x, y} = 1
    swap
    · rw [hzero h, hzero fun h' => h ⟨h'.1.symm, by rw [pair_comm]; exact h'.2⟩, neg_zero]
    obtain ⟨v, hv⟩ : ∃ v, t = {x, y, v} := by
      obtain ⟨v, -, hv⟩ := exists_eq_insert (u := {x, y}) (q := t)
        (by simp [insert_subset_iff, hx, hy]) (by rw [h3 t ht, card_pair h.1])
      exact ⟨v, hv.trans (by ext z; simp only [mem_insert, mem_singleton]; tauto)⟩
    have ht' : ({x, y, v} : Finset α) ∈ S := hv ▸ ht
    rw [hC ht' h.2, hC (w := v) (by rwa [insert_comm]) (by rw [pair_comm]; exact h.2),
      pair_comm y x, insert_comm y x]
    have := hP.swap x y v ht'
    by_cases hd : D {x, y} {x, y, v} <;> by_cases hp : P x y v <;> simp [hd, hp, this]
  have hdiag : ∀ x, C x x = 0 := fun x => hzero fun h => h.1 rfl
  rcases eq_or_ne x y with rfl | hxy
  · rw [hdiag, zero_add]
  rcases eq_or_ne y w with rfl | hyw
  · rw [hdiag, add_zero]
  rcases eq_or_ne x w with rfl | hxw
  · rw [hanti hx hy, add_neg_cancel, hdiag]
  obtain rfl : t = {x, y, w} := (eq_of_subset_of_card_le (by simp [insert_subset_iff, hx, hy, hw])
    (by rw [h3 t ht, card_eq_three.2 ⟨x, y, w, hxy, hxw, hyw, rfl⟩])).symm
  exact add_eq_of_crossing hP hflip (fun h => hzero fun h' => h h'.2)
    (fun ht h1 => hC ht h1) ht hxy hyw hxw (hf _ ht)

/-- Against an edge function that is even at every vertex, sums over the ends of the edges
vanish. -/
theorem sum_edges_mul_eq_zero {Z : Finset (Finset α)} {z : Finset α → ZMod 2}
    (hz : ∀ v, edgeSum Z z v = 0) (φ : α → ZMod 2) : ∑ e ∈ Z, ∑ v ∈ e, z e * φ v = 0 := by
  rw [sum_comm' (t' := vertices Z) (s' := fun v => Z.filter (v ∈ ·))]
  · refine sum_eq_zero fun v _ => ?_
    rw [← sum_mul, show ∑ e ∈ Z.filter (v ∈ ·), z e = 0 from hz v, zero_mul]
  · intro e v
    simp only [mem_filter, mem_vertices]
    exact ⟨fun h => ⟨⟨h.1, h.2⟩, e, h.1, h.2⟩, fun h => h.1⟩

section Angle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : Geometry.SimplicialComplex ℝ E}

omit [FiniteDimensional ℝ E] in
/-- On a point of two faces the angles taken from any of their vertices differ by whole
turns. -/
private theorem exp_angle_congr {F : Finset (Finset E)} (hF : ∀ t ∈ F, t ∈ K.faces)
    {C : E → E → ℤ} (hC : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, C a b + C b c = C a c)
    {t t' : Finset E} (ht : t ∈ F) (ht' : t' ∈ F) {x : E} (hx : x ∈ convexHull ℝ (t : Set E))
    (hx' : x ∈ convexHull ℝ (t' : Set E)) {v v' : E} (hv : v ∈ t) (hv' : v' ∈ t') :
    Complex.exp ((2 * Real.pi * vertexMap K (fun u => (C v u : ℝ)) x : ℝ) * Complex.I) =
      Complex.exp ((2 * Real.pi * vertexMap K (fun u => (C v' u : ℝ)) x : ℝ) * Complex.I) := by
  obtain ⟨-, h0, h1, -⟩ := bary_spec (hF t ht) hx
  obtain ⟨-, h0', -, -⟩ := bary_spec (hF _ ht') hx'
  have hsub : ∀ (u : Finset E) (g : E → ℝ), (∀ y, y ∉ u → bary K y x = 0) →
      t ∩ t' ⊆ u → ∑ y ∈ u, bary K y x • g y = ∑ y ∈ t ∩ t', bary K y x • g y :=
    fun u g _ hu => (sum_subset hu fun y _ hy => by
      rcases not_and_or.1 (fun h => hy (mem_inter.2 h)) with h | h
      · simp [h0 y h]
      · simp [h0' y h]).symm
  have h1' : ∑ y ∈ t ∩ t', bary K y x = 1 := by
    rw [← h1]
    simpa using (hsub t (fun _ => 1) h0 inter_subset_left).symm
  obtain ⟨w, hw⟩ : (t ∩ t').Nonempty := nonempty_of_sum_ne_zero (h1'.symm ▸ one_ne_zero)
  obtain ⟨hwt, hwp⟩ := mem_inter.1 hw
  have key : ∀ (u : Finset E) (z : E), u ∈ F → z ∈ u → w ∈ u → x ∈ convexHull ℝ (u : Set E) →
      (∀ y, y ∉ u → bary K y x = 0) → t ∩ t' ⊆ u → vertexMap K (fun u => (C z u : ℝ)) x =
        (C z w : ℝ) + ∑ y ∈ t ∩ t', bary K y x • (C w y : ℝ) := by
    intro u z hu hz hwu hxu h0u hsu
    rw [vertexMap_eq_sum (hF u hu) hxu, hsub u _ h0u hsu, sum_congr rfl fun y hy => by
      rw [← hC u hu z hz w hwu y (hsu hy), Int.cast_add, smul_add], sum_add_distrib, ← sum_smul,
      h1', one_smul]
  rw [key t v ht hv hwt hx h0 inter_subset_left,
    key t' v' ht' hv' hwp hx' h0' inter_subset_right, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨C v w - C v' w, by push_cast; ring⟩

/-- An integral function that adds up on some faces gives a nowhere zero function, affine as an
angle on each of them, which has no square root along a cycle of edges with odd total. -/
theorem exists_angleMap (hK : K.faces.Finite) {F : Finset (Finset E)} (hF : ∀ t ∈ F, t ∈ K.faces)
    {C : E → E → ℤ} (hC : ∀ t ∈ F, ∀ a ∈ t, ∀ b ∈ t, ∀ c ∈ t, C a b + C b c = C a c)
    {f : Finset E → ZMod 2} (hf : ∀ a b, a ≠ b → {a, b} ∈ edges F → (C a b : ZMod 2) = f {a, b}) :
    ∃ θ : E → ℂ, ContinuousOn θ (⋃ t ∈ F, convexHull ℝ (t : Set E)) ∧ (∀ x, θ x ≠ 0) ∧
      ∀ Z ⊆ edges F, (∀ v, edgeSum Z (fun _ => 1) v = 0) →
        (∃ h : E → ℂ, ContinuousOn h (⋃ e ∈ Z, convexHull ℝ (e : Set E)) ∧
          ∀ x ∈ ⋃ e ∈ Z, convexHull ℝ (e : Set E), h x ^ 2 = θ x) →
        ∑ e ∈ Z, f e = 0 := by
  classical
  let ang : E → E → ℝ := fun v x => vertexMap K (fun u => (C v u : ℝ)) x
  let e2 : ℝ → ℂ := fun r => Complex.exp ((2 * Real.pi * r : ℝ) * Complex.I)
  let θ : E → ℂ := fun x =>
    if h : ∃ p : Finset E × E, p.1 ∈ F ∧ x ∈ convexHull ℝ (p.1 : Set E) ∧ p.2 ∈ p.1 then
      e2 (ang h.choose.2 x) else 1
  -- the same angle from every vertex of every triangle at the point
  have hθ : ∀ t ∈ F, ∀ x ∈ convexHull ℝ (t : Set E), ∀ v ∈ t, θ x = e2 (ang v x) := by
    intro t ht x hx v hv
    have h : ∃ p : Finset E × E, p.1 ∈ F ∧ x ∈ convexHull ℝ (p.1 : Set E) ∧ p.2 ∈ p.1 :=
      ⟨(t, v), ht, hx, hv⟩
    simp only [θ, dif_pos h]
    obtain ⟨ht', hx', hv'⟩ := h.choose_spec
    exact exp_angle_congr hF hC ht' ht hx' hx hv' hv
  have hcont : ∀ t ∈ F, ContinuousOn θ (convexHull ℝ (t : Set E)) := by
    intro t ht
    obtain ⟨v, hv⟩ := K.nonempty_of_mem_faces (hF t ht)
    refine ContinuousOn.congr ?_ fun x hx => hθ t ht x hx v hv
    refine (Continuous.comp_continuousOn (g := e2) (by fun_prop)
      ((isPiecewiseAffineOn_vertexMap hK fun u => (C v u : ℝ)).1.mono ?_))
    exact fun x hx => Geometry.SimplicialComplex.mem_space_iff.2 ⟨t, hF t ht, hx⟩
  refine ⟨θ, ?_, fun x => ?_, fun Z hZ heven ⟨h, hh, hroot⟩ => ?_⟩
  · have : Finite {t // t ∈ F} := inferInstance
    rw [show (⋃ t ∈ F, convexHull ℝ (t : Set E)) =
        ⋃ t : {t // t ∈ F}, convexHull ℝ (t.1 : Set E) from
      (Set.iUnion_subtype (fun t => t ∈ F) fun t => convexHull ℝ (t.1 : Set E)).symm]
    exact (locallyFinite_of_finite _).continuousOn_iUnion
      (fun t => t.1.finite_toSet.isClosed_convexHull ℝ) fun t => hcont t.1 t.2
  · simp only [θ, e2]
    split_ifs
    exacts [Complex.exp_ne_zero _, one_ne_zero]
  -- the signs of the root at the vertices
  let s : E → ZMod 2 := fun v => if h v = 1 then 0 else 1
  have hedge : ∀ e ∈ Z, f e = ∑ v ∈ e, s v := by
    intro e he
    obtain ⟨hc, t, ht, het⟩ := mem_edges.1 (hZ he)
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 hc
    rw [sum_pair hab, ← hf a b hab (hZ he)]
    simp only [insert_subset_iff, singleton_subset_iff] at het
    set σ : Set E := convexHull ℝ (({a, b} : Finset E) : Set E)
    have hσt : σ ⊆ convexHull ℝ (t : Set E) :=
      convexHull_mono (by simpa [Set.insert_subset_iff] using het)
    have hσU : σ ⊆ ⋃ e ∈ Z, convexHull ℝ (e : Set E) :=
      Set.subset_biUnion_of_mem (u := fun e : Finset E => convexHull ℝ (e : Set E)) he
    have haσ : a ∈ σ := subset_convexHull ℝ _ (by simp)
    have hbσ : b ∈ σ := subset_convexHull ℝ _ (by simp)
    let g : E → ℂ := fun x => Complex.exp ((Real.pi * ang a x : ℝ) * Complex.I)
    have hg : ∀ x ∈ σ, g x * g x = θ x := fun x hx => by
      rw [hθ t ht x (hσt hx) a het.1]
      simp only [g, e2, ← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hgc : ContinuousOn g σ := Continuous.comp_continuousOn
      (g := fun r : ℝ => Complex.exp ((Real.pi * r : ℝ) * Complex.I)) (by fun_prop)
      ((isPiecewiseAffineOn_vertexMap hK fun u => (C a u : ℝ)).1.mono fun x hx =>
        Geometry.SimplicialComplex.mem_space_iff.2 ⟨t, hF t ht, hσt hx⟩)
    obtain ⟨r, hr⟩ := exists_rootSign_eqOn (convex_convexHull ℝ _).isPreconnected hgc (hh.mono hσU)
      (fun x hx => by rw [hg x hx, ← hroot x (hσU hx), pow_two]) fun x _ => Complex.exp_ne_zero _
    have hval : ∀ v ∈ t, ang a v = C a v := fun v hv =>
      vertexMap_vertex (hF t ht) hv fun u => (C a u : ℝ)
    have haa : C a a = 0 := by have := hC t ht a het.1 a het.1 a het.1; omega
    have hga : g a = 1 := by simp [g, hval a het.1, haa]
    have hgb : g b = rootSign (C a b : ZMod 2) := by
      simp only [g, hval b het.2]
      rw [show ((Real.pi * (C a b : ℝ) : ℝ) : ℂ) * Complex.I =
        (C a b : ℂ) * (Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul,
        Complex.exp_pi_mul_I]
      rcases Int.even_or_odd (C a b) with he | ho
      · rw [he.neg_one_zpow, (ZMod.intCast_eq_zero_iff_even).2 he]
        simp [rootSign]
      · rw [ho.neg_one_zpow, (ZMod.intCast_eq_one_iff_odd).2 ho]
        simp [rootSign]
    have hsv : ∀ q : ZMod 2, (if rootSign q = 1 then 0 else 1 : ZMod 2) = q := fun q => by
      rcases (by decide : ∀ q : ZMod 2, q = 0 ∨ q = 1) q with rfl | rfl
      · simp [rootSign]
      · norm_num [rootSign]
    simp only [s]
    rw [hr a haσ, hr b hbσ, hga, hgb, mul_one, ← rootSign_add, hsv, hsv]
    exact (by decide : ∀ q r : ZMod 2, q = r + (r + q)) _ _
  rw [sum_congr rfl hedge]
  simpa using sum_edges_mul_eq_zero heven s

end Angle

end NormalSurfaces.Haken
