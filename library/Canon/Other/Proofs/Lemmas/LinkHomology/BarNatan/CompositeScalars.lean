import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.Homogeneous
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.TangleBracket
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Undotted

/-!
# Scalars that kill the value of a composite

Between markless smoothings a cobordism without dots whose components have boundary and genus at
most one has a power of two among its coefficients, so where two is no zero divisor only zero
kills it. This covers the composites of two cobordisms whose negative degrees add up to at most
one each, such as edges of a cube.

## Main results

* `BarNatan.eq_zero_of_smul_comp`;
* `UnorientedVirtualTangleDiagram.negativeDegree_stateSaddle`.
-/

noncomputable section

open scoped Classical

namespace Canon.BarNatan

open ComponentData Cobordism Sum LinkHomology

variable {k : Type*} [CommRing k] {S T U : Smoothing 0}

/-- The sum of the negative degrees of the components. -/
def Cobordism.negativeDegree (f : Cobordism S T) : ℤ :=
  (f.components.map fun p => min p.degree 0).sum

/-- Surfaces of genus at most one without dots and closed parts have a power of two among their
coefficients. -/
theorem exists_cobordismCoeff_eq_two_pow (f : Cobordism S T) (hu : f.IsUndotted)
    (hne : ∀ p ∈ f.components, p.boundary.Nonempty) (hg : ∀ p ∈ f.components, p.genus ≤ 1) :
    ∃ x y, ∃ m : ℕ, cobordismCoeff k f x y = 2 ^ m := by
  let R : Atom S T → Prop := fun a =>
    ∃ p, ∃ hp : p ∈ f.components, p.genus = 0 ∧ a = (hne p hp).choose
  refine ⟨fun c => if R (inl c) then .x else .one, fun c => if R (inr (inl c)) then .one else .x,
    (f.components.map ComponentData.genus).sum, ?_⟩
  have hpow : ∀ F : Multiset (ComponentData (Atom S T)),
      (F.map fun p => (2 : k) ^ p.genus).prod = 2 ^ (F.map ComponentData.genus).sum := fun F => by
    induction F using Multiset.induction with
    | empty => simp
    | cons p F ih => simp [ih, pow_add]
  rw [cobordismCoeff, stateValue, ← hpow]
  refine congrArg Multiset.prod (Multiset.map_congr rfl fun p hp => ?_)
  have hw : ∀ a, labelWeight (fun c => if R (inl c) then KhovanovLabel.x else .one)
      (fun c => if R (inr (inl c)) then KhovanovLabel.one else .x) a = if R a then 1 else 0 := by
    rintro (c | c | i)
    · by_cases h : R (inl c) <;> simp [labelWeight, h]
    · by_cases h : R (inr (inl c)) <;> simp [labelWeight, h]
    · exact i.elim0
  have hown : ∀ a ∈ p.boundary, R a ↔ p.genus = 0 ∧ a = (hne p hp).choose := by
    refine fun a ha => ⟨?_, fun h => ⟨p, hp, h.1, h.2⟩⟩
    rintro ⟨q, hq, hq0, rfl⟩
    obtain rfl : q = p :=
      (Cobordism.isSeparated f).eq_of_mem hq hp (hne q hq).choose_spec ha
    exact ⟨hq0, rfl⟩
  have hsum : ∑ a ∈ p.boundary, (if R a then 1 else 0 : ℕ) = 1 - p.genus := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hg p hp) with h0 | h1
    · rw [Finset.sum_eq_single (hne p hp).choose,
        if_pos ((hown _ (hne p hp).choose_spec).2 ⟨h0, rfl⟩), h0]
      · exact fun a ha hne' => if_neg fun hR => hne' ((hown a ha).1 hR).2
      · exact fun h => absurd (hne p hp).choose_spec h
    · rw [h1, Nat.sub_self]
      exact Finset.sum_eq_zero fun a ha => if_neg fun hR =>
        one_ne_zero (h1.symm.trans ((hown a ha).1 hR).1)
  rw [componentValue, hu p hp, Finset.sum_congr rfl fun a _ => hw a, hsum,
    if_pos (by have := hg p hp; omega)]

/-- Where two is no zero divisor, only zero kills the value of a cobordism without dots whose
components have boundary and genus at most one. -/
theorem eq_zero_of_smul_of_genus_le_one (h2 : ∀ c : k, 2 * c = 0 → c = 0) {f : Cobordism S T}
    (hu : f.IsUndotted) (hne : ∀ p ∈ f.components, p.boundary.Nonempty)
    (hg : ∀ p ∈ f.components, p.genus ≤ 1) {c : k}
    (h : localValue k S T (c • localClass _ f) = 0) : c = 0 := by
  obtain ⟨x, y, m, hxy⟩ := exists_cobordismCoeff_eq_two_pow (k := k) f hu hne hg
  have h' := congrArg (fun v => v (Pi.single x 1) y) h
  simp only [map_smul, LinearMap.smul_apply, LinearMap.zero_apply, Pi.smul_apply,
    Pi.zero_apply, smul_eq_mul, localValue_single, hxy] at h'
  clear hxy
  induction m with
  | zero => simpa using h'
  | succ m ih => exact ih (h2 _ (by linear_combination h'))

/-- Where two is no zero divisor, only zero kills the value of a composite of cobordisms without
dots whose negative degrees are at most one each, the lower with boundary on every component, the
upper with a target circle on every component. -/
theorem eq_zero_of_smul_comp (h2 : ∀ c : k, 2 * c = 0 → c = 0) {f : Cobordism S T}
    {g : Cobordism T U} (hu : f.IsUndotted) (hv : g.IsUndotted)
    (hf : -1 ≤ f.negativeDegree) (hg : -1 ≤ g.negativeDegree)
    (hne : ∀ p ∈ f.components, p.boundary.Nonempty)
    (htop : ∀ p ∈ g.components, ∃ C, inr (inl C) ∈ p.boundary) {c : k}
    (h : localValue k S U (c • localClass _ (f.comp g)) = 0) : c = 0 := by
  set X := f.components.map (ComponentData.map (lowerIncl (U := U))) +
    g.components.map (ComponentData.map (upperIncl (S := S))) with hX
  have hXne : ∀ p ∈ X, p.boundary.Nonempty := fun p hp => by
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · exact (hne q hq).image _
    · obtain ⟨C, hC⟩ := htop q hq
      exact ⟨_, Finset.mem_image_of_mem _ hC⟩
  have hboundary : ∀ p ∈ (f.comp g).components, p.boundary.Nonempty := by
    intro p hp
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨a, ha⟩ := nonempty_of_mem_amalgamate hXne hQ
    rcases a with C | a
    · exact ⟨inl C, (ComponentData.mem_comap_boundary _).2 ha⟩
    rcases a with C | a
    · -- a middle circle: the piece of the upper cobordism through it reaches the target
      obtain ⟨q, hq, hCq⟩ := Multiset.countP_pos.1
        ((g.countP_eq_one (inl C)).symm ▸ Nat.one_pos :)
      obtain ⟨C', hC'⟩ := htop q hq
      exact ⟨inr (inl C'), (ComponentData.mem_comap_boundary _).2 (mem_boundary_of_share hQ
        (Multiset.mem_add.2 (.inr (Multiset.mem_map_of_mem _ hq)))
        (Finset.mem_image_of_mem _ hCq) (Finset.mem_image_of_mem upperIncl hC') ha)⟩
    rcases a with C | i
    · exact ⟨inr (inl C), (ComponentData.mem_comap_boundary _).2 ha⟩
    · exact i.elim0
  refine eq_zero_of_smul_of_genus_le_one h2 (hu.comp hv) hboundary (fun p hp => ?_) h
  obtain ⟨g₀, hg₀⟩ := (isSurface_zero_iff _).1 ((f.comp g).isSurface p hp)
  rw [genus_eq hg₀]
  have hcard := Finset.card_pos.2 (hboundary p hp)
  have hdeg : -2 ≤ p.degree := by
    obtain ⟨Q, hQ, rfl⟩ := Multiset.mem_map.1 hp
    obtain ⟨P, hP, rfl, -⟩ := exists_pieces_of_mem_amalgamate hQ
    obtain ⟨P', hP'⟩ := exists_add_of_le hP
    have hle : (P.map fun q => min q.degree 0).sum ≤ (P.map ComponentData.degree).sum :=
      Multiset.sum_map_le_sum_map _ _ fun q _ => min_le_left _ _
    have hrest : (P'.map fun q => min q.degree 0).sum ≤ 0 := by
      refine (Multiset.sum_map_le_sum_map _ (fun _ => (0 : ℤ)) fun q _ =>
        min_le_right _ _).trans (by simp)
    have hall : (X.map fun q => min q.degree 0).sum = f.negativeDegree + g.negativeDegree := by
      simp [hX, Cobordism.negativeDegree, Multiset.map_map, Function.comp_def]
    rw [show X = P + P' from hX.trans hP', Multiset.map_add, Multiset.sum_add] at hall
    rw [comap_degree, degree_sum]
    omega
  omega

end Canon.BarNatan

namespace Canon.UnorientedVirtualTangleDiagram

open BarNatan

variable {D : UnorientedVirtualTangleDiagram 0} {B B' : Finset (Fin D.numCrossings)}

/-- An edge of the cube has negative degree one. -/
theorem negativeDegree_stateSaddle (hD : D.IsPlanar) (h : B ⋖ B') :
    (stateSaddle hD h).negativeDegree = -1 := by
  rw [← degree_stateSaddle hD h, Cobordism.IsUndotted.degree_eq (isUndotted_stateSaddle hD h),
    Cobordism.negativeDegree]
  refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => min_eq_left ?_)
  obtain ⟨a, rfl⟩ := (mem_sweepComponents hD).1 hp
  rcases atomPiece hD B B' a with P | P <;> simp

end Canon.UnorientedVirtualTangleDiagram

end
