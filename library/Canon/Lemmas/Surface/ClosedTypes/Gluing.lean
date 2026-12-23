/-
Compact surfaces with all boundary circles glued.
-/
import Canon.Lemmas.Surface.BoundaryGluing.Defs
import Canon.Lemmas.Surface.DiscType
import Mathlib.Topology.Separation.Regular

/-!
# Gluing all boundary circles of a compact surface

A quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff; hence
boundary circles of a compact Hausdorff space can be glued, antipodally or in pairs, with compact
Hausdorff result, and the result is determined up to homeomorphism by the fibres.

* `Surface.t2Space_quotient_of_isClosed_setOf`: the quotient statement.
* `Surface.exists_circle_gluing`: gluings exist.
* `Surface.IsClosedGluing X g a b`: the space `X` is the image of a surface of type
  `(g, a + 2 b, 0)` whose boundary circles are glued, `a` of them antipodally and the others in
  `b` pairs.
-/

open Set Function Topology

namespace Surface

/-- A quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
theorem t2Space_quotient_of_isClosed_setOf {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] (s : Setoid Z) (h : IsClosed {p : Z × Z | s.r p.1 p.2}) :
    T2Space (Quotient s) := by
  have hq : IsClosedMap (Quotient.mk s) := by
    intro K hK
    refine (isQuotientMap_quotient_mk'.isClosed_preimage).1 ?_
    have heq : Quotient.mk s ⁻¹' (Quotient.mk s '' K) =
        Prod.snd '' ({p : Z × Z | s.r p.1 p.2} ∩ K ×ˢ univ) := by
      ext y
      constructor
      · rintro ⟨x, hx, hxy⟩
        exact ⟨(x, y), ⟨Quotient.exact hxy, hx, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨x, y⟩, ⟨hxy, hx, -⟩, rfl⟩
        exact ⟨x, hx, Quotient.sound hxy⟩
    exact heq ▸ ((h.inter (hK.prod isClosed_univ)).isCompact.image continuous_snd).isClosed
  refine ⟨fun x y hxy => ?_⟩
  have hcl : ∀ x : Quotient s, IsClosed (Quotient.mk s ⁻¹' {x}) := by
    intro x
    obtain ⟨a, rfl⟩ := Quotient.exists_rep x
    have : IsClosed ({Quotient.mk s a} : Set (Quotient s)) := by
      simpa using hq _ (isClosed_singleton (x := a))
    exact this.preimage continuous_quotient_mk'
  obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := normal_separation (hcl x) (hcl y)
    (disjoint_left.2 fun a ha hb => hxy (ha.symm.trans hb))
  refine ⟨(Quotient.mk s '' Uᶜ)ᶜ, (Quotient.mk s '' Vᶜ)ᶜ, (hq _ hU.isClosed_compl).isOpen_compl,
    (hq _ hV.isClosed_compl).isOpen_compl, ?_, ?_, disjoint_left.2 ?_⟩
  · rintro ⟨a, ha, hax⟩
    exact ha (hxU hax)
  · rintro ⟨a, ha, hax⟩
    exact ha (hyV hax)
  · intro z hzU hzV
    obtain ⟨a, rfl⟩ := Quotient.exists_rep z
    have haU : a ∈ U := by
      by_contra ha
      exact hzU ⟨a, ha, rfl⟩
    have haV : a ∈ V := by
      by_contra ha
      exact hzV ⟨a, ha, rfl⟩
    exact disjoint_left.1 hUV haU haV

variable {P : Type*} [TopologicalSpace P]

/-- Disjoint embedded circles of a compact Hausdorff space can be glued, some antipodally and
others in pairs, with compact Hausdorff result. -/
theorem exists_circle_gluing.{u} {P : Type u} [TopologicalSpace P] [CompactSpace P] [T2Space P]
    {a b : ℕ} (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P)
    (hc : ∀ k, Continuous (gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) k))
    (hi : ∀ k, Injective (gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) k))
    (hd : Pairwise fun k l =>
      Disjoint (range (gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) k))
        (range (gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) l))) :
    ∃ (Y : Type u) (_ : TopologicalSpace Y) (_ : CompactSpace Y) (_ : T2Space Y) (q : P → Y),
      Continuous q ∧ Surjective q ∧
      ∀ x y, q x = q y ↔ x = y ∨ (∃ i z, x = γfold i z ∧ y = γfold i (-z)) ∨
        ∃ i s z, x = γtube i s z ∧ y = γtube i (!s) z := by
  -- two circles with a common point are one circle, at one parameter
  have key : ∀ {k l z w}, gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) k z =
      gluingCircles γfold γtube (fun i : Fin 0 => i.elim0) l w → k = l ∧ z = w := by
    intro k l z w h
    have hkl : k = l := by
      by_contra hne
      exact disjoint_left.1 (hd hne) ⟨z, rfl⟩ ⟨w, h.symm⟩
    subst hkl
    exact ⟨rfl, hi k h⟩
  have kff : ∀ {i j : Fin a} {z w}, γfold i z = γfold j w → i = j ∧ z = w := fun {i j z w} h => by
    obtain ⟨h1, h2⟩ := key (k := Sum.inl i) (l := Sum.inl j) h
    exact ⟨Sum.inl_injective h1, h2⟩
  have kft : ∀ {i : Fin a} {j : Fin b} {s z w}, γfold i z ≠ γtube j s w := fun {i j s z w} h => by
    exact absurd (key (k := Sum.inl i) (l := Sum.inr (Sum.inl (j, s))) h).1 Sum.inl_ne_inr
  have ktt : ∀ {i j : Fin b} {s t z w}, γtube i s z = γtube j t w → i = j ∧ s = t ∧ z = w :=
    fun {i j s t z w} h => by
      obtain ⟨h1, h2⟩ := key (k := Sum.inr (Sum.inl (i, s))) (l := Sum.inr (Sum.inl (j, t))) h
      simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h1
      exact ⟨h1.1, h1.2, h2⟩
  let R : P → P → Prop := fun x y => x = y ∨ (∃ i z, x = γfold i z ∧ y = γfold i (-z)) ∨
    ∃ i s z, x = γtube i s z ∧ y = γtube i (!s) z
  have hsymm : ∀ {x y}, R x y → R y x := by
    rintro x y (rfl | ⟨i, z, rfl, rfl⟩ | ⟨i, s, z, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨i, -z, rfl, by rw [neg_neg]⟩)
    · exact Or.inr (Or.inr ⟨i, !s, z, rfl, by rw [Bool.not_not]⟩)
  have htrans : ∀ {x y w}, R x y → R y w → R x w := by
    rintro x y w (rfl | ⟨i, z, rfl, hy⟩ | ⟨i, s, z, rfl, hy⟩) h2
    · exact h2
    · rcases h2 with rfl | ⟨j, z', hy', rfl⟩ | ⟨j, t, z', hy', rfl⟩
      · exact Or.inr (Or.inl ⟨i, z, rfl, hy⟩)
      · obtain ⟨rfl, rfl⟩ := kff (hy.symm.trans hy')
        exact Or.inl (by rw [neg_neg])
      · exact absurd (hy.symm.trans hy') kft
    · rcases h2 with rfl | ⟨j, z', hy', rfl⟩ | ⟨j, t, z', hy', rfl⟩
      · exact Or.inr (Or.inr ⟨i, s, z, rfl, hy⟩)
      · exact absurd (hy'.symm.trans hy) kft
      · obtain ⟨rfl, rfl, rfl⟩ := ktt (hy.symm.trans hy')
        exact Or.inl (by rw [Bool.not_not])
  let S : Setoid P := ⟨R, fun x => Or.inl rfl, hsymm, htrans⟩
  have hclosed : IsClosed {p : P × P | S.r p.1 p.2} := by
    have h1 : {p : P × P | S.r p.1 p.2} = diagonal P ∪
        ((⋃ i, range fun z => (γfold i z, γfold i (-z))) ∪
          ⋃ p : Fin b × Bool, range fun z => (γtube p.1 p.2 z, γtube p.1 (!p.2) z)) := by
      ext ⟨x, y⟩
      simp only [mem_ofPred_eq, mem_union, mem_diagonal_iff, mem_iUnion, mem_range, Prod.mk.injEq]
      constructor
      · rintro (h | ⟨i, z, rfl, rfl⟩ | ⟨i, s, z, rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨i, z, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨(i, s), z, rfl, rfl⟩)
      · rintro (h | ⟨i, z, rfl, rfl⟩ | ⟨⟨i, s⟩, z, rfl, rfl⟩)
        · exact Or.inl h
        · exact Or.inr (Or.inl ⟨i, z, rfl, rfl⟩)
        · exact Or.inr (Or.inr ⟨i, s, z, rfl, rfl⟩)
    rw [h1]
    refine isClosed_diagonal.union ((isClosed_iUnion_of_finite fun i => ?_).union
      (isClosed_iUnion_of_finite fun p => ?_))
    · exact (isCompact_range ((hc (Sum.inl i)).prodMk
        ((hc (Sum.inl i)).comp continuous_neg))).isClosed
    · exact (isCompact_range ((hc (Sum.inr (Sum.inl (p.1, p.2)))).prodMk
        (hc (Sum.inr (Sum.inl (p.1, !p.2)))))).isClosed
  exact ⟨Quotient S, inferInstance, Quotient.compactSpace,
    t2Space_quotient_of_isClosed_setOf S hclosed, Quotient.mk S, continuous_quotient_mk',
    Quotient.mk_surjective, fun x y => Quotient.eq⟩

/-- The space `X` is the image of a compact surface of type `(g, a + 2 b, 0)` whose boundary
circles are glued, `a` of them antipodally and the others in `b` pairs. -/
def IsClosedGluing (X : Type*) [TopologicalSpace X] (g a b : ℕ) : Prop :=
  ∃ (P : Type) (_ : TopologicalSpace P) (_ : CompactSpace P) (_ : T2Space P)
    (γfold : Fin a → Circle → P) (γtube : Fin b → Bool → Circle → P) (q : P → X),
    IsOfType P g (a + 2 * b) 0 ∧ IsCircleGluing γfold γtube (fun i : Fin 0 => i.elim0) q ∧
      Surjective q

/-- Two gluings with the same fibres on one compact space have homeomorphic images. -/
theorem exists_homeomorph_of_fibres_eq [CompactSpace P] {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T2Space X] [T2Space Y] {q : P → X} {r : P → Y} (hq : Continuous q)
    (hqs : Surjective q) (hr : Continuous r) (hrs : Surjective r)
    (h : ∀ x y, q x = q y ↔ r x = r y) : ∃ H : X ≃ₜ Y, ∀ x, H (q x) = r x := by
  have : CompactSpace X := ⟨hqs.range_eq ▸ isCompact_range hq⟩
  choose s hs using hqs
  let e : X ≃ Y := Equiv.ofBijective (fun x => r (s x))
    ⟨fun x y hxy => by rw [← hs x, ← hs y]; exact (h _ _).2 hxy,
      fun y => by
        obtain ⟨p, rfl⟩ := hrs y
        exact ⟨q p, (h _ _).1 (hs _)⟩⟩
  have he : ∀ p, e (q p) = r p := fun p => (h _ _).1 (hs _)
  have hqq : IsQuotientMap q :=
    (IsClosedMap.isQuotientMap hq.isClosedMap hq fun x => ⟨s x, hs x⟩)
  have hec : Continuous e := hqq.continuous_iff.2 ((funext he : e ∘ q = r) ▸ hr)
  exact ⟨hec.homeoOfEquivCompactToT2, he⟩

/-- A homeomorphic copy of a gluing is a gluing. -/
theorem IsClosedGluing.of_homeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {g a b : ℕ} (h : IsClosedGluing X g a b) (e : X ≃ₜ Y) : IsClosedGluing Y g a b := by
  obtain ⟨P, i₁, i₂, i₃, γf, γt, q, hP, hq, hs⟩ := h
  exact ⟨P, i₁, i₂, i₃, γf, γt, e ∘ q, hP,
    { hq with
      continuous := e.continuous.comp hq.continuous
      eq_iff := fun x y => e.injective.eq_iff.trans (hq.eq_iff x y) },
    e.surjective.comp hs⟩

/-- With nothing glued, a gluing is the surface itself. -/
theorem IsClosedGluing.isOfType {X : Type*} [TopologicalSpace X] [T2Space X] {g : ℕ}
    (h : IsClosedGluing X g 0 0) : IsOfType X g 0 0 := by
  obtain ⟨P, i₁, i₂, i₃, γf, γt, q, hP, hq, hs⟩ := h
  have hi : Injective q := fun x y hxy => by
    rcases (hq.eq_iff x y).1 hxy with h1 | ⟨i, -⟩ | ⟨i, -⟩
    · exact h1
    · exact i.elim0
    · exact i.elim0
  exact hP.of_homeomorph (hq.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q ⟨hi, hs⟩))

end Surface
