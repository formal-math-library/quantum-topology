/-
The orientation of the prism over an oriented triangulation.
-/
import Canon.Lemmas.Triangulation.Prism
import Canon.Lemmas.Triangulation.PrismBoundary

/-!
# The orientation of the prism over an oriented triangulation

Let `T` be a triangulation oriented in dimension `d` by the signs `ε`, with no simplices of
dimension above `d`.  With the sign `(-1) ^ i * ε (a₀ … a_d)` on the simplex
`a₀⁰ … aᵢ⁰ aᵢ¹ … a_d¹` of the prism over `T`, the boundary of the signed sum of the
`(d + 1)`-simplices of the prism is the top copy of the cycle `∑ ε(s) • s` minus its bottom copy
(`TriangulationB.finsum_sum_erase_prismSign`).  So the prism is an oriented triangulated cylinder,
and this is its only orientation.

## Main definitions and results

* `TriangulationB.prismOrientation`: the orientation of the prism over an oriented triangulation.
* `TriangulationB.prismOrientation_sign`: its signs.
* `TriangulationB.Cylinder.Orientation.eq_prismOrientation`,
  `TriangulationB.Cylinder.Orientation.sign_prism`: it is the only orientation of the prism: the
  prism has no cycles in the top dimension, by induction on the number of bottom vertices.
-/

namespace TriangulationB

section Orientation

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- The **orientation of the prism** over a triangulation `T` oriented by `o` in dimension `d`,
when `T` has no simplices of dimension above `d`: a `(d + 1)`-simplex of the prism has the sign
of the `d`-simplex of `T` under it, times `(-1) ^ (i + 1)`, where `i` is the number of its bottom
vertices. -/
noncomputable def prismOrientation (o : T.Orientation d) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) :
    T.prism.Orientation o where
  sign Δ := prismSign o Δ.1
  boundary_eq t ht := finsum_sum_erase_prismSign _ o hT t ht

/-- The signs of the orientation of the prism: a `(d + 1)`-simplex `Δ` of the prism over the
`d`-simplex `s` has the sign of `s` times `(-1) ^ (i + 1)`, where `i` is the number of the bottom
vertices of `Δ`. -/
theorem prismOrientation_sign (o : T.Orientation d) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (Δ : T.prism.toTriangulationB.Simplex (d + 1)) (s : T.Simplex d)
    (hs : Finset.image (prismProj T.numVertices) Δ.1 = s.1) :
    (T.prismOrientation o hT).sign Δ =
      (-1) ^ ((prismBottom (n := T.numVertices) Δ.1).card + 1) * o.sign s := by
  have h : Finset.image (prismProj T.numVertices) Δ.1 ∈ T.complex.faces ∧
      (Finset.image (prismProj T.numVertices) Δ.1).card = d + 1 := hs ▸ s.2
  change prismSign o Δ.1 = _
  unfold prismSign
  rw [dif_pos h]
  exact congrArg (fun x => (-1) ^ ((prismBottom (n := T.numVertices) Δ.1).card + 1) * o.sign x)
    (Subtype.ext hs)

end Orientation

section Unique

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {d : ℕ}

/-- A `(d + 1)`-simplex of the prism over a triangulation without `(d + 1)`-simplices contains
both copies of some vertex. -/
theorem exists_castAdd_mem_and_natAdd_mem (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    {S : Finset (Fin (T.numVertices + T.numVertices))} (hS : S ∈ T.prismFaces)
    (hc : S.card = d + 2) :
    ∃ a, Fin.castAdd T.numVertices a ∈ S ∧ Fin.natAdd T.numVertices a ∈ S := by
  have h1 := card_image_prismProj hT hS hc
  rw [image_prismProj] at h1
  rw [card_eq_card_prismBottom_add] at hc
  have hu := Finset.card_union_add_card_inter (prismBottom S) (prismTop S)
  have hpos : 0 < (prismBottom S ∩ prismTop S).card := by omega
  obtain ⟨a, ha⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_inter, mem_prismBottom, mem_prismTop] at ha
  exact ⟨a, ha⟩

/-- A chain of `(d + 1)`-simplices of the prism over a triangulation without `(d + 1)`-simplices
whose boundary vanishes is zero: the prism has no cycles in the top dimension. -/
theorem eq_zero_of_sum_insert_eq_zero (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (D : Finset (Fin (T.numVertices + T.numVertices)) → ℤ)
    (hD : ∀ S, D S ≠ 0 → S ∈ T.prismFaces ∧ S.card = d + 2)
    (h0 : ∀ t ∈ T.prismFaces, ∑ v : Fin (T.numVertices + T.numVertices),
      (if v ∈ t then 0 else (-1) ^ (t.filter (· < v)).card * D (insert v t)) = 0)
    (S : Finset (Fin (T.numVertices + T.numVertices))) : D S = 0 := by
  induction hm : (prismBottom S).card using Nat.strong_induction_on generalizing S with
  | _ m ih =>
    by_contra hne
    obtain ⟨hS, hc⟩ := hD S hne
    obtain ⟨a₀, ha0, ha1⟩ := exists_castAdd_mem_and_natAdd_mem hT hS hc
    have hne01 : Fin.natAdd T.numVertices a₀ ≠ Fin.castAdd T.numVertices a₀ :=
      fun h => castAdd_ne_natAdd a₀ a₀ h.symm
    have ht : S.erase (Fin.castAdd T.numVertices a₀) ∈ T.prismFaces :=
      (T.prismComplex.isRelLowerSet_faces hS).2 (Finset.erase_subset _ _)
        ⟨_, Finset.mem_erase.2 ⟨hne01, ha1⟩⟩
    have h2 := h0 _ ht
    rw [Finset.sum_eq_single (Fin.castAdd T.numVertices a₀)] at h2
    · rw [if_neg (Finset.notMem_erase _ _), Finset.insert_erase ha0] at h2
      rcases mul_eq_zero.1 h2 with h | h
      · exact pow_ne_zero _ (by norm_num) h
      · exact hne h
    · intro v _ hv
      split_ifs with hvt
      · rfl
      · refine mul_eq_zero_of_right _ ?_
        by_contra hne'
        obtain ⟨hS', hc'⟩ := hD _ hne'
        induction v using Fin.addCases with
        | left c =>
          have hca : c ≠ a₀ := fun h => hv (by rw [h])
          obtain ⟨x, hx0, hx1⟩ := exists_castAdd_mem_and_natAdd_mem hT hS' hc'
          have hx1' : Fin.natAdd T.numVertices x ∈ S := by
            rcases Finset.mem_insert.1 hx1 with h | h
            · exact absurd h.symm (castAdd_ne_natAdd c x)
            · exact Finset.mem_of_mem_erase h
          have hax : a₀ ≤ x := hS.2 x a₀ hx1' ha0
          rcases Finset.mem_insert.1 hx0 with h | h
          · have hxc : x = c := Fin.castAdd_inj.1 h
            have hca' : c ≤ a₀ := hS'.2 a₀ c
              (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hne01, ha1⟩))
              (Finset.mem_insert_self _ _)
            exact hca (le_antisymm hca' (hxc ▸ hax))
          · have hx0' := Finset.mem_erase.1 h
            have hxa : x ≤ a₀ := hS.2 a₀ x ha1 hx0'.2
            exact hx0'.1 (by rw [le_antisymm hxa hax])
        | right c =>
          refine hne' (ih _ ?_ _ rfl)
          rw [prismBottom_insert_natAdd, ← hm]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun a ha => ?_, fun h => ?_⟩)
          · exact mem_prismBottom.2 (Finset.mem_of_mem_erase (mem_prismBottom.1 ha))
          · have : a₀ ∈ prismBottom (S.erase (Fin.castAdd T.numVertices a₀)) := by
              rw [h]
              exact mem_prismBottom.2 ha0
            exact Finset.notMem_erase _ _ (mem_prismBottom.1 this)
    · intro h
      exact absurd (Finset.mem_univ _) h

/-- Signs on the `(d + 1)`-simplices of the prism over a triangulation oriented in dimension `d`,
without `(d + 1)`-simplices, whose signed sum has as boundary the top copy of the cycle of the
orientation minus its bottom copy, are the signs of the prism operator. -/
theorem eq_prismSign_of_boundary_eq {Z : Type*} [TopologicalSpace Z]
    (e : T.prismComplex.stdRealization ≃ₜ Z) (o : T.Orientation d)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1)
    (sign : (TriangulationB.ofHomeomorph T.prismComplex e).Simplex (d + 1) → ℤˣ)
    (hsign : ∀ t ∈ T.prismFaces,
      ∑ᶠ s : (TriangulationB.ofHomeomorph T.prismComplex e).Simplex (d + 1), ∑ i : Fin (d + 2),
        (if s.1.erase (s.vertex i) = t then (-1) ^ (i : ℕ) * ((sign s : ℤˣ) : ℤ) else 0) =
      ∑ᶠ s : T.Simplex d,
        ((if s.1.map (Fin.natAddOrderEmb T.numVertices).toEmbedding = t then
            ((o.sign s : ℤˣ) : ℤ) else 0) -
          (if s.1.map (Fin.castAddOrderEmb T.numVertices).toEmbedding = t then
            ((o.sign s : ℤˣ) : ℤ) else 0)))
    (Δ : (TriangulationB.ofHomeomorph T.prismComplex e).Simplex (d + 1)) :
    sign Δ = prismSign o Δ.1 := by
  classical
  have h0 : ∀ t ∈ T.prismFaces, ∑ v : Fin (T.numVertices + T.numVertices),
      (if v ∈ t then 0 else (-1) ^ (t.filter (· < v)).card *
        (TriangulationB.ofHomeomorph T.prismComplex e).extendSimplex (k := d + 1)
          (fun s => ((sign s : ℤˣ) : ℤ) - ((prismSign o s.1 : ℤˣ) : ℤ)) (insert v t)) = 0 := by
    intro t ht
    refine (finsum_sum_erase_eq_sum_insert (TriangulationB.ofHomeomorph T.prismComplex e)
      (k := d + 1) (fun s => ((sign s : ℤˣ) : ℤ) - ((prismSign o s.1 : ℤˣ) : ℤ)) t).symm.trans ?_
    have h1 := hsign t ht
    have h2 := finsum_sum_erase_prismSign e o hT t ht
    rw [finsum_eq_sum_of_fintype] at h1 h2 ⊢
    rw [← sub_eq_zero, ← h2, ← Finset.sum_sub_distrib] at h1
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) h1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs
    · rw [mul_sub]
    · rw [sub_zero]
  have hD := eq_zero_of_sum_insert_eq_zero hT _
    (fun S hS => (TriangulationB.ofHomeomorph T.prismComplex e).extendSimplex_ne_zero _ hS) h0 Δ.1
  rw [extendSimplex_coe, sub_eq_zero] at hD
  exact Units.ext hD

/-- Every orientation of the prism over a triangulation `T` oriented in dimension `d`, without
`(d + 1)`-simplices, has the signs of the prism operator: a `(d + 1)`-simplex `Δ` of the prism
over the `d`-simplex `s` has the sign of `s` times `(-1) ^ (i + 1)`, where `i` is the number of
the bottom vertices of `Δ`. -/
theorem Cylinder.Orientation.sign_prism {o : T.Orientation d} (ε : T.prism.Orientation o)
    (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) (Δ : T.prism.toTriangulationB.Simplex (d + 1))
    (s : T.Simplex d) (hs : Finset.image (prismProj T.numVertices) Δ.1 = s.1) :
    ε.sign Δ = (-1) ^ ((prismBottom (n := T.numVertices) Δ.1).card + 1) * o.sign s :=
  (eq_prismSign_of_boundary_eq _ o hT ε.sign ε.boundary_eq Δ).trans
    (prismOrientation_sign o hT Δ s hs)

/-- The prism over a triangulation oriented in dimension `d`, without `(d + 1)`-simplices, has
exactly one orientation. -/
theorem Cylinder.Orientation.eq_prismOrientation {o : T.Orientation d}
    (ε : T.prism.Orientation o) (hT : ∀ s ∈ T.faces, s.card ≤ d + 1) :
    ε = T.prismOrientation o hT := by
  have h : ε.sign = (T.prismOrientation o hT).sign :=
    funext fun Δ => eq_prismSign_of_boundary_eq _ o hT ε.sign ε.boundary_eq Δ
  cases ε
  cases h
  rfl

end Unique

end TriangulationB
