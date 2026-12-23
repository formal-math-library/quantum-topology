/-
A product beside a closed set, absorbed into its collar.
-/
import Mathlib.Topology.Order.ProjIcc
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.Ring.Real

/-!
# A product absorbed into a collar

A compact space is a product `f : K × [0, 1] → X` and a closed set `B` meeting at the bottom of the
product, where `B` has a collar `e`. The space is homeomorphic to `B`: the product goes onto the
first half of the collar, upside down, and the collar onto its second half.

## Main results

* `Manifold3.SeifertIsotopy.exists_absorb`: the homeomorphism, with its values.
-/

open Set Function Topology
open scoped unitInterval

namespace Manifold3.SeifertIsotopy

/-- **Absorption.** A product beside a closed set goes into the collar of that set. -/
theorem exists_absorb {X K : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [TopologicalSpace K] [CompactSpace K] {B : Set X} (hB : IsClosed B) {f : K × I → X}
    (hf : IsEmbedding f) (hcov : range f ∪ B = univ) (hfB : ∀ a t, f (a, t) ∈ B ↔ t = 0)
    {e : K × I → X} (he : IsEmbedding e) (he0 : ∀ a, e (a, 0) = f (a, 0))
    (heB : range e ⊆ B) {O : Set X} (hO : IsOpen O) (heO : ∀ a t, t ≠ 1 → e (a, t) ∈ O)
    (hOe : O ∩ B ⊆ range e) :
    ∃ H : X ≃ₜ B, (∀ (a : K) (t t' : I), (t' : ℝ) = (1 - t) / 2 → (H (f (a, t)) : X) = e (a, t')) ∧
      (∀ (a : K) (t t' : I), (t' : ℝ) = (1 + t) / 2 → (H (e (a, t)) : X) = e (a, t')) ∧
      ∀ x, x ∉ range f → x ∉ range e → (H x : X) = x := by
  classical
  let lo : I → I := fun t => ⟨(1 - t) / 2, by linarith [t.2.2], by linarith [t.2.1]⟩
  let hi : I → I := fun t => ⟨(1 + t) / 2, by linarith [t.2.1], by linarith [t.2.2]⟩
  let ef := hf.toHomeomorph
  let ee := he.toHomeomorph
  let h : X → X := fun x =>
    if hx : x ∈ range f then e ((ef.symm ⟨x, hx⟩).1, lo (ef.symm ⟨x, hx⟩).2)
    else if hx' : x ∈ range e then e ((ee.symm ⟨x, hx'⟩).1, hi (ee.symm ⟨x, hx'⟩).2) else x
  have hF : ∀ a t, h (f (a, t)) = e (a, lo t) := fun a t => by
    simp only [h, dif_pos (mem_range_self (a, t))]
    rw [show ef.symm ⟨f (a, t), mem_range_self _⟩ = (a, t) from ef.symm_apply_apply _]
  have hE : ∀ a t, h (e (a, t)) = e (a, hi t) := fun a t => by
    by_cases hx : e (a, t) ∈ range f
    · obtain ⟨⟨a', t'⟩, ha'⟩ := hx
      obtain rfl : t' = 0 := (hfB a' t').1 (ha' ▸ heB (mem_range_self _))
      rw [← he0] at ha'
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (he.injective ha')
      rw [he0, hF]
      exact congrArg (fun t => e (a', t)) (Subtype.ext (by simp [lo, hi]))
    · simp only [h, dif_neg hx, dif_pos (mem_range_self (a, t))]
      rw [show ee.symm ⟨e (a, t), mem_range_self _⟩ = (a, t) from ee.symm_apply_apply _]
  have hI : ∀ x, x ∉ range f → x ∉ range e → h x = x := fun x hx hx' => by
    simp only [h, dif_neg hx, dif_neg hx']
  have hmem : ∀ x, h x ∈ B := fun x => by
    by_cases hx : x ∈ range f
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx
      exact hF a t ▸ heB (mem_range_self _)
    by_cases hx' : x ∈ range e
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx'
      exact hE a t ▸ heB (mem_range_self _)
    · rw [hI x hx hx']
      exact (hcov.superset (mem_univ x)).resolve_left hx
  have hlo : Continuous lo := by fun_prop
  have hhi : Continuous hi := by fun_prop
  have hc : Continuous h := by
    have hfc : IsClosed (range f) := (isCompact_range hf.continuous).isClosed
    have hec : IsClosed (range e) := (isCompact_range he.continuous).isClosed
    have h3 : ContinuousOn h (B \ O) := continuousOn_id.congr fun x hx => by
      by_cases hxf : x ∈ range f
      · obtain ⟨⟨a, t⟩, rfl⟩ := hxf
        obtain rfl : t = 0 := (hfB a t).1 hx.1
        exact absurd (he0 a ▸ heO a 0 (by simp)) hx.2
      by_cases hxe : x ∈ range e
      · obtain ⟨⟨a, t⟩, rfl⟩ := hxe
        have ht : t = 1 := by_contra fun ht => hx.2 (heO a t ht)
        rw [hE, show hi t = t from Subtype.ext (by simp [hi, ht])]
        rfl
      · exact hI x hxf hxe
    have h1 : ContinuousOn h (range f) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert he.continuous.comp (ef.symm.continuous.fst.prodMk
        (hlo.comp ef.symm.continuous.snd)) using 1
      funext x
      exact dif_pos x.2
    have h2 : ContinuousOn h (range e) := by
      rw [continuousOn_iff_continuous_domRestrict]
      convert he.continuous.comp (ee.symm.continuous.fst.prodMk
        (hhi.comp ee.symm.continuous.snd)) using 1
      funext ⟨x, hx⟩
      obtain ⟨⟨a, t⟩, rfl⟩ := hx
      show h (e (a, t)) = _
      rw [hE]
      simp only [comp_apply]
      rw [show ee.symm ⟨e (a, t), _⟩ = (a, t) from ee.symm_apply_apply _]
    rw [← continuousOn_univ]
    refine ((h1.union_of_isClosed h2 hfc hec).union_of_isClosed h3 (hfc.union hec)
      (hB.sdiff hO)).mono fun x _ => ?_
    by_cases hx : x ∈ range f
    · exact Or.inl (Or.inl hx)
    have hxB := (hcov.superset (mem_univ x)).resolve_left hx
    by_cases hxO : x ∈ O
    exacts [Or.inl (Or.inr (hOe ⟨hxO, hxB⟩)), Or.inr ⟨hxB, hxO⟩]
  have hlo_hi : ∀ t t' : I, lo t = hi t' → t = 0 ∧ t' = 0 := fun t t' h' => by
    have := congrArg Subtype.val h'
    simp only [lo, hi] at this
    constructor <;> refine Subtype.ext ?_ <;> show ((_ : I) : ℝ) = 0 <;>
      linarith [t.2.1, t'.2.1]
  have hinj : Injective h := by
    intro x y hxy
    by_cases hx : x ∈ range f <;> by_cases hy : y ∈ range f
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx
      obtain ⟨⟨b, u⟩, rfl⟩ := hy
      rw [hF, hF] at hxy
      obtain ⟨rfl, h'⟩ := Prod.mk.inj (he.injective hxy)
      have := congrArg Subtype.val h'
      simp only [lo] at this
      exact congrArg f (Prod.ext rfl (Subtype.ext (by linarith)))
    · obtain ⟨⟨a, t⟩, rfl⟩ := hx
      by_cases hy' : y ∈ range e
      · obtain ⟨⟨b, u⟩, rfl⟩ := hy'
        rw [hF, hE] at hxy
        obtain ⟨rfl, h'⟩ := Prod.mk.inj (he.injective hxy)
        obtain ⟨rfl, rfl⟩ := hlo_hi _ _ h'
        exact (he0 a).symm
      · rw [hF, hI y hy hy'] at hxy
        exact absurd ⟨_, hxy⟩ hy'
    · obtain ⟨⟨b, u⟩, rfl⟩ := hy
      by_cases hx' : x ∈ range e
      · obtain ⟨⟨a, t⟩, rfl⟩ := hx'
        rw [hF, hE] at hxy
        obtain ⟨rfl, h'⟩ := Prod.mk.inj (he.injective hxy)
        obtain ⟨rfl, rfl⟩ := hlo_hi _ _ h'.symm
        exact he0 a
      · rw [hF, hI x hx hx'] at hxy
        exact absurd ⟨_, hxy.symm⟩ hx'
    · by_cases hx' : x ∈ range e <;> by_cases hy' : y ∈ range e
      · obtain ⟨⟨a, t⟩, rfl⟩ := hx'
        obtain ⟨⟨b, u⟩, rfl⟩ := hy'
        rw [hE, hE] at hxy
        obtain ⟨rfl, h'⟩ := Prod.mk.inj (he.injective hxy)
        have := congrArg Subtype.val h'
        simp only [hi] at this
        exact congrArg e (Prod.ext rfl (Subtype.ext (by linarith)))
      · obtain ⟨⟨a, t⟩, rfl⟩ := hx'
        rw [hE, hI y hy hy'] at hxy
        exact absurd ⟨_, hxy⟩ hy'
      · obtain ⟨⟨b, u⟩, rfl⟩ := hy'
        rw [hE, hI x hx hx'] at hxy
        exact absurd ⟨_, hxy.symm⟩ hx'
      · rwa [hI x hx hx', hI y hy hy'] at hxy
  have hsurj : B ⊆ range h := fun x hxB => by
    by_cases hxe : x ∈ range e
    · obtain ⟨⟨a, s⟩, rfl⟩ := hxe
      rcases le_total (s : ℝ) (1 / 2) with hs | hs
      · refine ⟨f (a, ⟨1 - 2 * s, by linarith, by linarith [s.2.1]⟩), ?_⟩
        rw [hF]
        exact congrArg e (Prod.ext rfl (Subtype.ext (by simp [lo])))
      · refine ⟨e (a, ⟨2 * s - 1, by linarith, by linarith [s.2.2]⟩), ?_⟩
        rw [hE]
        exact congrArg e (Prod.ext rfl (Subtype.ext (by simp [hi])))
    · refine ⟨x, hI x ?_ hxe⟩
      rintro ⟨⟨a, t⟩, rfl⟩
      obtain rfl : t = 0 := (hfB a t).1 hxB
      exact hxe ⟨(a, 0), he0 a⟩
  let H : X ≃ₜ B := Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun x => (⟨h x, hmem x⟩ : B))
      ⟨fun x y e' => hinj (congrArg Subtype.val e'), fun ⟨y, hy⟩ =>
        (hsurj hy).imp fun x hx => Subtype.ext hx⟩) (hc.subtype_mk hmem)
  exact ⟨H, fun a t t' ht => (hF a t).trans (congrArg (fun s => e (a, s)) (Subtype.ext ht.symm)),
    fun a t t' ht => (hE a t).trans (congrArg (fun s => e (a, s)) (Subtype.ext ht.symm)), hI⟩

end Manifold3.SeifertIsotopy
