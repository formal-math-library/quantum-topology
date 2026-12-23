/-
State sums over a lattice quotient and the projection that forgets one weight.
-/
import Canon.Lemmas.KnotResurgence.TetrahedronIdentities.Summation
import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Forgetting the weight of a new edge

`L'` is a lattice of weights on `Option κ` that projects bijectively onto the lattice `L` of
weights on `κ`.  A summable family on the quotient by `L'` then has the same sum as a family on the
quotient by `L`, whose member at `k` is the sum over the weight at `none` above `k`.
-/

noncomputable section

open HahnSeries

namespace ThreeDIndex.Moves

variable {κ : Type*}

/-- The weights that are `z` at `none` and `k` elsewhere. -/
def extendWeight (k : κ → ℤ) (z : ℤ) (o : Option κ) : ℤ :=
  o.elim z k

/-- `none` carries the new weight. -/
theorem extendWeight_none (k : κ → ℤ) (z : ℤ) : extendWeight k z none = z := rfl

/-- The other weights are unchanged. -/
theorem extendWeight_some (k : κ → ℤ) (z : ℤ) (e : κ) : extendWeight k z (some e) = k e := rfl

/-- Sums over the weight at `none` give a family on the smaller quotient with the same sum. -/
theorem exists_projection {L' : AddSubgroup (Option κ → ℤ)} {L : AddSubgroup (κ → ℤ)}
    (hres : ∀ w ∈ L', (fun e => w (some e)) ∈ L)
    (hext : ∀ w ∈ L, ∃! z, extendWeight w z ∈ L')
    (s : SummableFamily ℤ ℤ ((Option κ → ℤ) ⧸ L')) :
    ∃ t : SummableFamily ℤ ℤ ((κ → ℤ) ⧸ L), t.hsum = s.hsum ∧ ∀ k : κ → ℤ,
      ∃ u : SummableFamily ℤ ℤ ℤ,
        (∀ z, u z = s (QuotientAddGroup.mk (extendWeight k z))) ∧
          t (QuotientAddGroup.mk k) = u.hsum := by
  let g : (Option κ → ℤ) ⧸ L' → (κ → ℤ) ⧸ L := Quotient.lift
    (fun w => QuotientAddGroup.mk fun e => w (some e)) fun w w' h => by
      rw [QuotientAddGroup.eq]
      exact hres _ (QuotientAddGroup.leftRel_apply.1 h)
  obtain ⟨t, ht, hsum⟩ := exists_fiberwise s g
  refine ⟨t, hsum, fun k => ?_⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : ℤ → (Option κ → ℤ) ⧸ L', ∀ z,
      φ z = QuotientAddGroup.mk (extendWeight k z) := ⟨_, fun _ => rfl⟩
  have hinj : Function.Injective φ := fun z z' h => by
    rw [hφ, hφ, QuotientAddGroup.eq] at h
    have e : -extendWeight k z + extendWeight k z' = extendWeight (0 : κ → ℤ) (-z + z') := by
      funext o
      cases o <;> simp [extendWeight]
    rw [e] at h
    have h0 : extendWeight (0 : κ → ℤ) 0 ∈ L' := by
      convert L'.zero_mem using 1
      funext o
      cases o <;> rfl
    have := (hext 0 L.zero_mem).unique h h0
    omega
  have hrange : Set.range φ = g ⁻¹' {QuotientAddGroup.mk k} := by
    ext q
    obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective q
    refine ⟨?_, fun hw => ?_⟩
    · rintro ⟨z, hz⟩
      rw [← hz, hφ]
      rfl
    · have hd : -(fun e => w (some e)) + k ∈ L := QuotientAddGroup.eq.1 hw
      obtain ⟨z, hz, -⟩ := hext _ hd
      refine ⟨w none + z, ?_⟩
      rw [hφ, QuotientAddGroup.eq]
      convert L'.neg_mem hz using 1
      funext o
      cases o <;> simp [extendWeight]
  obtain ⟨u, hu⟩ := exists_family_of_finite (fun z => s (φ z)) fun D =>
    ((finite_of_family s D).preimage hinj.injOn).subset fun z hz => hz
  exact ⟨u, fun z => (hu z).trans (by rw [hφ]),
    eq_hsum_of_fiber ht _ u φ hinj hrange fun z => (hu z).symm⟩

end ThreeDIndex.Moves

end
