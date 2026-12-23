import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.BracketListing
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.KhSimple.CloseUp
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SingleEntries
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StateSweep
import Canon.Other.Proofs.LinkHomology.BarNatan.TangleBracket
import Mathlib.Algebra.Homology.Additive

/-!
# Maps into a bracket fixed up to one sign

Two chain maps into the bracket of a planar tangle diagram that send each summand to one state by
the same isomorphism, up to a sign for each state, differ by one sign, as over the integers no
edge of the cube is its own negative.

## Main results

* `Canon.BarNatan.eq_or_eq_neg_of_entries`
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram

variable {l : ℕ} {D : VirtualTangleDiagram l} (hD : D.IsPlanar)

/-- An edge of the cube of a planar diagram is not its own negative. -/
theorem edgeEntry_ne_neg {B B' : Finset (Fin D.numCrossings)} (h : B ⋖ B') :
    edgeEntry ℤ hD B B' ≠ -edgeEntry ℤ hD B B' := by
  intro he
  unfold edgeEntry at he
  rw [dif_pos h] at he
  have he' : ((-1) ^ (∑ a ∈ B' \ B, (B.filter fun c => c < a).card) : ℤ) •
      localClass (localRelations ℤ) (stateSaddle hD h) =
      -(((-1) ^ (∑ a ∈ B' \ B, (B.filter fun c => c < a).card) : ℤ) •
        localClass (localRelations ℤ) (stateSaddle hD h)) := congrArg Subtype.val he
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at he'
  have h₀ := eq_zero_of_smul_localClass (isUndotted_stateSaddle hD h)
    (fun p hp => nonempty_of_mem_sweepComponents hD hp)
    (fun p hp => by
      have hg := (hD.genus_zero_sweepComponents h hp).2
      have hw := ((stateSaddle hD h).isSurface p hp).two_mul_numArcs
      omega) he'
  rcases neg_one_pow_eq_or ℤ (∑ a ∈ B' \ B, (B.filter fun c => c < a).card) with hs | hs <;>
    rw [hs] at h₀ <;> omega

/-- Two such maps differ by one sign. -/
theorem eq_or_eq_neg_of_entries {K : CochainComplex (Mat_ (UndottedCob ℤ l)) ℤ}
    (φ ψ : K ⟶ D.bracket ℤ hD) (σ : ∀ r, (K.X r).ι ≃ D.Layer r)
    (e : ∀ r x, (K.X r).X x ≅ ((D.bracket ℤ hD).X r).X (σ r x))
    (hψ : ∀ r x, ψ.f r x (σ r x) = (e r x).hom) (hψ0 : ∀ r x B, B ≠ σ r x → ψ.f r x B = 0)
    (hφ : ∀ r x, φ.f r x (σ r x) = (e r x).hom ∨ φ.f r x (σ r x) = -(e r x).hom)
    (hφ0 : ∀ r x B, B ≠ σ r x → φ.f r x B = 0) : φ = ψ ∨ φ = -ψ := by
  classical
  -- the sign is passed on along each edge of the cube
  have hedge : ∀ r (x : (K.X r).ι) (y : (K.X (r + 1)).ι), (σ r x).1 ⋖ (σ (r + 1) y).1 →
      ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) → φ.f r x (σ r x) = s • (e r x).hom →
        φ.f (r + 1) y (σ (r + 1) y) = t • (e (r + 1) y).hom → s = t := by
    intro r x y hcov s t hs ht hx hy
    have key : ∀ f : K ⟶ D.bracket ℤ hD, (∀ B, B ≠ σ r x → f.f r x B = 0) →
        (∀ z, z ≠ y → f.f (r + 1) z (σ (r + 1) y) = 0) →
        f.f r x (σ r x) ≫ (D.bracket ℤ hD).d r (r + 1) (σ r x) (σ (r + 1) y) =
          K.d r (r + 1) x y ≫ f.f (r + 1) y (σ (r + 1) y) := fun f h0 h1 =>
      (entry_comp (f.f r) ((D.bracket ℤ hD).d r (r + 1)) x (σ r x) (σ (r + 1) y) h0).symm.trans
        ((congrFun (congrFun (f.comm r (r + 1)) x) (σ (r + 1) y)).trans
          (comp_entry (K.d r (r + 1)) (f.f (r + 1)) x y (σ (r + 1) y) h1))
    have hne : ∀ z, z ≠ y → σ (r + 1) y ≠ σ (r + 1) z := fun z hz h =>
      hz ((σ (r + 1)).injective h).symm
    have h₁ := key ψ (hψ0 r x) fun z hz => hψ0 _ z _ (hne z hz)
    have h₂ := key φ (hφ0 r x) fun z hz => hφ0 _ z _ (hne z hz)
    rw [hψ, hψ] at h₁
    rw [hx, hy, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← h₁] at h₂
    by_contra hst
    have hd : (D.bracket ℤ hD).d r (r + 1) (σ r x) (σ (r + 1) y) =
        edgeEntry ℤ hD (σ r x).1 (σ (r + 1) y).1 :=
      VirtualTangleDiagram.bracketAlong_d hD (fun _ => Equiv.refl _) r _ _
    refine edgeEntry_ne_neg hD hcov (hd.symm.trans (Eq.trans ?_ (congrArg Neg.neg hd)))
    refine (cancel_epi (e r x).hom).1 ?_
    refine Eq.trans ?_ (Preadditive.comp_neg _ _).symm
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hst
    · exact (one_smul ℤ _).symm.trans (h₂.trans (neg_one_smul ℤ _))
    · exact (one_smul ℤ _).symm.trans (h₂.symm.trans (neg_one_smul ℤ _))
    · exact absurd rfl hst
  -- the sign of a state is that of the state without crossings
  let P : Finset (Fin D.numCrossings) → ℤ → Prop := fun B s => ∀ r x, (σ r x).1 = B →
    φ.f r x (σ r x) = s • (e r x).hom
  have hP : ∀ B, ∃ s, (s = 1 ∨ s = -1) ∧ P B s := by
    intro B
    let r₀ : ℤ := (B.card : ℤ) - D.numNegative
    let x₀ := (σ r₀).symm ⟨B, rfl⟩
    have hu : ∀ r x, (σ r x).1 = B → ∃ h : r₀ = r, h ▸ x₀ = x := by
      intro r x hx
      obtain rfl : r₀ = r := by
        show (B.card : ℤ) - D.numNegative = r
        rw [← hx]
        exact (σ r x).2
      exact ⟨rfl, (σ r₀).symm_apply_eq.2 (Subtype.ext hx.symm)⟩
    rcases hφ r₀ x₀ with h | h
    · refine ⟨1, .inl rfl, fun r x hx => ?_⟩
      obtain ⟨rfl, rfl⟩ := hu r x hx
      exact h.trans (one_smul ℤ _).symm
    · refine ⟨-1, .inr rfl, fun r x hx => ?_⟩
      obtain ⟨rfl, rfl⟩ := hu r x hx
      exact h.trans (neg_one_smul ℤ _).symm
  obtain ⟨s, hs, hs₀⟩ := hP ∅
  have hall : ∀ B, P B s := by
    intro B
    induction B using Finset.induction with
    | empty => exact hs₀
    | insert a B ha ih =>
      obtain ⟨t, ht, ht'⟩ := hP (insert a B)
      obtain rfl : s = t := by
        let x := (σ ((B.card : ℤ) - D.numNegative)).symm ⟨B, rfl⟩
        let y := (σ ((B.card : ℤ) - D.numNegative + 1)).symm ⟨insert a B, by
          rw [Finset.card_insert_of_notMem ha]; push_cast; ring⟩
        exact hedge _ x y (by simpa [x, y] using Finset.covBy_insert ha) s t hs ht
          (ih _ x (by simp [x])) (ht' _ y (by simp [y]))
      exact ht'
  have hφψ : φ = s • ψ := by
    refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x B => ?_
    show φ.f r x B = s • ψ.f r x B
    by_cases hB : B = σ r x
    · subst hB
      rw [hψ]
      exact hall _ r x rfl
    · rw [hψ0 r x B hB, hφ0 r x B hB, smul_zero]
  rcases hs with rfl | rfl
  · exact .inl (hφψ.trans (one_smul ℤ _))
  · exact .inr (hφψ.trans (neg_one_smul ℤ _))

end Canon.BarNatan

end
