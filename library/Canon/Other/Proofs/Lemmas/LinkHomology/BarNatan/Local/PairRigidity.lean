import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.SignRigidity

/-!
# Maps with two entries in each row fixed up to one sign

A chain map of brackets that sends each state to a straight state, by isomorphisms that follow the
edges, and to a second state is fixed up to one sign by its entries up to sign, when the straight
state and the second one have an edge each into one corner that the map does not reach.

## Main results

* `Canon.BarNatan.eq_or_eq_neg_of_pair_entries`.
-/

noncomputable section

namespace Canon.BarNatan

open CategoryTheory UnorientedVirtualTangleDiagram

variable {D₀ D : VirtualTangleDiagram 0} {hD₀ : D₀.IsPlanar} (hD : D.IsPlanar)

/-- A sum of two signed terms vanishes for opposite signs only if the first is its own negative. -/
theorem eq_neg_of_signed_add {M : Type*} [AddCommGroup M] {a b : M} (h : a + b = 0) {s t : ℤ}
    (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) (hst : s ≠ t) (h' : s • a + t • b = 0) :
    a = -a := by
  obtain rfl : t = -s := by omega
  have hb : b = -a := eq_neg_of_add_eq_zero_right h
  rw [hb, neg_smul, smul_neg, neg_neg] at h'
  rcases hs with rfl | rfl
  · rw [one_smul] at h'
    exact eq_neg_of_add_eq_zero_left h'
  · rw [neg_one_smul, ← neg_add, neg_eq_zero] at h'
    exact eq_neg_of_add_eq_zero_left h'

/-- Two such maps differ by one sign. -/
theorem eq_or_eq_neg_of_pair_entries (φ ψ : D₀.bracket ℤ hD₀ ⟶ D.bracket ℤ hD)
    (σ τ : ∀ r, D₀.Layer r → D.Layer r)
    (e : ∀ r x, ((D₀.bracket ℤ hD₀).X r).X x ≅ ((D.bracket ℤ hD).X r).X (σ r x))
    (hσcov : ∀ r x y, x.1 ⋖ y.1 → (σ r x).1 ⋖ (σ (r + 1) y).1)
    (hσ : ∀ r, Function.Injective (σ r))
    (hστ : ∀ r x y, σ r x ≠ τ r y)
    (hτσ : ∀ r x y, ¬ (τ r x).1 ⋖ (σ (r + 1) y).1)
    (υ : ∀ r, D₀.Layer r → D.Layer (r + 1))
    (hυσ : ∀ r x, (σ r x).1 ⋖ (υ r x).1) (hυ : ∀ r x z, υ r x ≠ σ (r + 1) z ∧ υ r x ≠ τ (r + 1) z)
    (hψσ : ∀ r x, ψ.f r x (σ r x) = (e r x).hom)
    (hφσ : ∀ r x, φ.f r x (σ r x) = (e r x).hom ∨ φ.f r x (σ r x) = -(e r x).hom)
    (hφτ : ∀ r x, φ.f r x (τ r x) = ψ.f r x (τ r x) ∨ φ.f r x (τ r x) = -ψ.f r x (τ r x))
    (hψ0 : ∀ r x B, B ≠ σ r x → B ≠ τ r x → ψ.f r x B = 0)
    (hφ0 : ∀ r x B, B ≠ σ r x → B ≠ τ r x → φ.f r x B = 0) : φ = ψ ∨ φ = -ψ := by
  classical
  have hd : ∀ r (B : D.Layer r) (B' : D.Layer (r + 1)),
      (D.bracket ℤ hD).d r (r + 1) B B' = edgeEntry ℤ hD B.1 B'.1 := fun r B B' =>
    VirtualTangleDiagram.bracketAlong_d hD (fun _ => Equiv.refl _) r _ _
  -- a row of the product with the differential has two terms
  have hrow : ∀ (f : D₀.bracket ℤ hD₀ ⟶ D.bracket ℤ hD),
      (∀ r x B, B ≠ σ r x → B ≠ τ r x → f.f r x B = 0) → ∀ r x (w : D.Layer (r + 1)),
      (f.f r ≫ (D.bracket ℤ hD).d r (r + 1)) x w =
        f.f r x (σ r x) ≫ (D.bracket ℤ hD).d r (r + 1) (σ r x) w +
          f.f r x (τ r x) ≫ (D.bracket ℤ hD).d r (r + 1) (τ r x) w := fun f hf r x w => by
    refine (Mat_.comp_apply (f.f r) ((D.bracket ℤ hD).d r (r + 1)) x w).trans ?_
    refine Finset.sum_eq_add (s := Finset.univ) (f := fun z : ((D.bracket ℤ hD).X r).ι =>
      f.f r x z ≫ (D.bracket ℤ hD).d r (r + 1) z w) (σ r x) (τ r x) (hστ r x x) ?_ ?_ ?_
    · intro z _ hz
      show f.f r x z ≫ _ = 0
      rw [hf r x z hz.1 hz.2, Limits.zero_comp]
    · exact fun h => absurd (Finset.mem_univ _) h
    · exact fun h => absurd (Finset.mem_univ _) h
  -- the sign at the straight state is passed on along the edges of the source
  have hedge : ∀ r x y, x.1 ⋖ y.1 → ∀ s t : ℤ, (s = 1 ∨ s = -1) → (t = 1 ∨ t = -1) →
      φ.f r x (σ r x) = s • (e r x).hom → φ.f (r + 1) y (σ (r + 1) y) = t • (e (r + 1) y).hom →
        s = t := by
    intro r x y hcov s t hs ht hx hy
    have key : ∀ f : D₀.bracket ℤ hD₀ ⟶ D.bracket ℤ hD,
        (∀ r x B, B ≠ σ r x → B ≠ τ r x → f.f r x B = 0) →
        f.f r x (σ r x) ≫ (D.bracket ℤ hD).d r (r + 1) (σ r x) (σ (r + 1) y) =
          (D₀.bracket ℤ hD₀).d r (r + 1) x y ≫ f.f (r + 1) y (σ (r + 1) y) := fun f hf => by
      have h₁ := (hrow f hf r x (σ (r + 1) y)).trans ((congrArg (_ + ·)
        ((congrArg (_ ≫ ·) ((hd _ _ _).trans (edgeEntry_of_not_covBy (hτσ r x y)))).trans
          Limits.comp_zero)).trans (add_zero _))
      exact h₁.symm.trans ((congrFun (congrFun (f.comm r (r + 1)) x) (σ (r + 1) y)).trans
        (comp_entry ((D₀.bracket ℤ hD₀).d r (r + 1)) (f.f (r + 1)) x y (σ (r + 1) y) fun z hz =>
          hf _ z _ (fun h => hz (hσ _ h).symm) (hστ _ _ _)))
    have h₁ := key ψ hψ0
    have h₂ := key φ hφ0
    rw [hψσ, hψσ] at h₁
    rw [hx, hy, Preadditive.zsmul_comp, Preadditive.comp_zsmul, ← h₁] at h₂
    by_contra hst
    refine edgeEntry_ne_neg hD (hσcov r x y hcov)
      ((hd _ _ _).symm.trans (Eq.trans ?_ (congrArg Neg.neg (hd _ _ _))))
    refine (cancel_epi (e r x).hom).1 (Eq.trans ?_ (Preadditive.comp_neg _ _).symm)
    rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
    · exact absurd rfl hst
    · exact (one_smul ℤ _).symm.trans (h₂.trans (neg_one_smul ℤ _))
    · exact (one_smul ℤ _).symm.trans (h₂.symm.trans (neg_one_smul ℤ _))
    · exact absurd rfl hst
  let P : Finset (Fin D₀.numCrossings) → ℤ → Prop := fun B s => ∀ r (x : D₀.Layer r), x.1 = B →
    φ.f r x (σ r x) = s • (e r x).hom
  have hP : ∀ B, ∃ s, (s = 1 ∨ s = -1) ∧ P B s := by
    intro B
    let x₀ : D₀.Layer ((B.card : ℤ) - D₀.numNegative) := ⟨B, rfl⟩
    have hu : ∀ r (x : D₀.Layer r), x.1 = B →
        ∃ h : (B.card : ℤ) - D₀.numNegative = r, h ▸ x₀ = x := by
      intro r x hx
      obtain rfl : (B.card : ℤ) - D₀.numNegative = r := by rw [← hx]; exact x.2
      exact ⟨rfl, Subtype.ext hx.symm⟩
    rcases hφσ _ x₀ with h | h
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
        let x : D₀.Layer ((B.card : ℤ) - D₀.numNegative) := ⟨B, rfl⟩
        let y : D₀.Layer ((B.card : ℤ) - D₀.numNegative + 1) := ⟨insert a B, by
          rw [Finset.card_insert_of_notMem ha]; push_cast; ring⟩
        exact hedge _ x y (Finset.covBy_insert ha) s t hs ht (ih _ x rfl) (ht' _ y rfl)
      exact ht'
  -- at each state the corner fixes the sign of the second entry
  have hsecond : ∀ r x, φ.f r x (τ r x) = s • ψ.f r x (τ r x) := by
    intro r x
    obtain ⟨t, ht, htτ⟩ : ∃ t : ℤ, (t = 1 ∨ t = -1) ∧ φ.f r x (τ r x) = t • ψ.f r x (τ r x) :=
      (hφτ r x).elim (fun h => ⟨1, .inl rfl, h.trans (one_smul ℤ _).symm⟩)
        fun h => ⟨-1, .inr rfl, h.trans (neg_one_smul ℤ _).symm⟩
    by_cases hst : s = t
    · rwa [hst]
    have key : ∀ f : D₀.bracket ℤ hD₀ ⟶ D.bracket ℤ hD,
        (∀ r x B, B ≠ σ r x → B ≠ τ r x → f.f r x B = 0) →
        f.f r x (σ r x) ≫ (D.bracket ℤ hD).d r (r + 1) (σ r x) (υ r x) +
          f.f r x (τ r x) ≫ (D.bracket ℤ hD).d r (r + 1) (τ r x) (υ r x) = 0 := fun f hf => by
      refine (hrow f hf r x (υ r x)).symm.trans
        ((congrFun (congrFun (f.comm r (r + 1)) x) (υ r x)).trans ?_)
      refine (Mat_.comp_apply _ _ x _).trans (Finset.sum_eq_zero fun z _ => ?_)
      rw [hf _ z _ (hυ r x z).1 (hυ r x z).2, Limits.comp_zero]
    have h₁ := key ψ hψ0
    have h₂ := key φ hφ0
    rw [hψσ] at h₁
    rw [hall _ r x rfl, htτ, Preadditive.zsmul_comp, Preadditive.zsmul_comp] at h₂
    refine absurd ?_ (edgeEntry_ne_neg hD (hυσ r x))
    refine (hd _ _ _).symm.trans (Eq.trans ?_ (congrArg Neg.neg (hd _ _ _)))
    exact (cancel_epi (e r x).hom).1
      ((eq_neg_of_signed_add h₁ hs ht hst h₂).trans (Preadditive.comp_neg _ _).symm)
  have hφψ : φ = s • ψ := by
    refine HomologicalComplex.hom_ext _ _ fun r => Mat_.hom_ext _ _ fun x B => ?_
    show φ.f r x B = s • ψ.f r x B
    by_cases hB : B = σ r x
    · subst hB
      rw [hψσ]
      exact hall _ r x rfl
    by_cases hB' : B = τ r x
    · subst hB'
      exact hsecond r x
    · rw [hψ0 r x B hB hB', hφ0 r x B hB hB', smul_zero]
  rcases hs with rfl | rfl
  · exact .inl (hφψ.trans (one_smul ℤ _))
  · exact .inr (hφψ.trans (neg_one_smul ℤ _))

end Canon.BarNatan

end
