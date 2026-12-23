/-
The Pieri rule determines the labels of the objects.
-/
import Canon.Lemmas.Published5.OneBox
import Canon.Published5.PieriLabelling
import Mathlib.CategoryTheory.Preadditive.Schur

/-!
# The Pieri rule determines the labels

Two families of objects that obey the Pieri rule for tensoring with the same object agree up to
isomorphism (`Published5.IsPieriLabelling.nonempty_iso`), provided that in one of them the objects
of different diagrams with equally many boxes are not isomorphic. The only possible exchange would
be the one of rows and columns, and the bound on the number of rows excludes it.
-/

namespace Published5

open CategoryTheory CategoryTheory.Limits MonoidalCategory OneBox

variable {C : Type*} [Category C] [Preadditive C] [HasKernels C]

/-- A simple object that maps nontrivially to a direct sum of simple objects is one of them. -/
theorem exists_iso_of_ne_zero {J : Type*} {f : J → C} [HasBiproduct f] (hf : ∀ j, Simple (f j))
    {Z : C} [Simple Z] {i : Z ⟶ ⨁ f} (hi : i ≠ 0) : ∃ j, Nonempty (Z ≅ f j) := by
  by_contra! H
  refine hi (biproduct.hom_ext _ _ fun j => ?_)
  rw [zero_comp]
  by_contra h
  have := hf j
  have := isIso_of_hom_simple h
  exact (H j).false (asIso (i ≫ biproduct.π f j))

/-- If a direct sum of pairwise different simple objects has two nontrivial maps from and to the
same summand, then their composite is not zero. -/
theorem comp_ne_zero_of_iso {J : Type*} {f : J → C} [HasBiproduct f] (hf : ∀ j, Simple (f j))
    (hne : ∀ j j', Nonempty (f j ≅ f j') → j = j') {Z Z' : C} [Simple Z] [Simple Z'] {j₀ : J}
    (e : Z ≅ f j₀) (e' : Z' ≅ f j₀) {i : Z ⟶ ⨁ f} (hi : i ≠ 0) {p : ⨁ f ⟶ Z'} (hp : p ≠ 0) :
    i ≫ p ≠ 0 := by
  have := hf
  have h1 : ∀ j, j ≠ j₀ → i ≫ biproduct.π f j = 0 := fun j hj => by
    by_contra h
    have := isIso_of_hom_simple h
    exact hj (hne _ _ ⟨(asIso (i ≫ biproduct.π f j)).symm ≪≫ e⟩)
  have h2 : ∀ j, j ≠ j₀ → biproduct.ι f j ≫ p = 0 := fun j hj => by
    by_contra h
    have := isIso_of_hom_simple h
    exact hj (hne _ _ ⟨asIso (biproduct.ι f j ≫ p) ≪≫ e'⟩)
  have h3 : i = (i ≫ biproduct.π f j₀) ≫ biproduct.ι f j₀ := biproduct.hom_ext _ _ fun j => by
    by_cases hj : j = j₀
    · subst hj
      rw [Category.assoc, biproduct.ι_π_self, Category.comp_id]
    · rw [h1 j hj, Category.assoc, biproduct.ι_π_ne _ (Ne.symm hj), comp_zero]
  have h4 : i ≫ biproduct.π f j₀ ≠ 0 := fun h => hi (by rw [h3, h, zero_comp])
  have h5 : biproduct.ι f j₀ ≫ p ≠ 0 := fun h => hp (biproduct.hom_ext' _ _ fun j => by
    by_cases hj : j = j₀
    · subst hj
      rw [h, comp_zero]
    · rw [h2 j hj, comp_zero])
  have := isIso_of_hom_simple h4
  have := isIso_of_hom_simple h5
  rw [h3, Category.assoc]
  exact (isIso_iff_nonzero _).1 inferInstance

omit [HasKernels C] in
/-- A simple summand of a direct sum has a nontrivial inclusion. -/
theorem ι_comp_ne_zero {J : Type*} {f : J → C} [HasBiproduct f] {W : C} (E : ⨁ f ≅ W) {j : J}
    (hj : Simple (f j)) : biproduct.ι f j ≫ E.hom ≠ 0 := fun h => id_nonzero (f j) (by
  rw [← biproduct.ι_π_self f j, ← E.hom_inv_id_assoc (biproduct.π f j), ← Category.assoc, h,
    zero_comp])

omit [HasKernels C] in
/-- A simple summand of a direct sum has a nontrivial projection. -/
theorem comp_π_ne_zero {J : Type*} {f : J → C} [HasBiproduct f] {W : C} (E : ⨁ f ≅ W) {j : J}
    (hj : Simple (f j)) : E.inv ≫ biproduct.π f j ≠ 0 := fun h => id_nonzero (f j) (by
  rw [← biproduct.ι_π_self f j, ← E.hom_inv_id_assoc (biproduct.π f j), h, comp_zero, comp_zero])

namespace IsPieriLabelling

variable [MonoidalCategory C] {n : ℕ} {V : C} {X S : YoungDiagram → C}

/-- If an object of one family is isomorphic to an object of another, then so are the summands of
their tensor products with `V`. -/
theorem exists_next (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V X)
    (hS : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V S)
    {μ κ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hκ : κ.colLen 0 ≤ n) (e : X μ ≅ S κ)
    {ν : YoungDiagram} (hν : Adds μ ν) (hνn : ν.colLen 0 ≤ n) :
    ∃ κ', Adds κ κ' ∧ κ'.colLen 0 ≤ n ∧ Nonempty (X ν ≅ S κ') := by
  obtain ⟨_, ⟨a⟩⟩ := hX.tensor μ hμ
  obtain ⟨_, ⟨b⟩⟩ := hS.tensor κ hκ
  have := hX.simple ν hνn
  have hi := ι_comp_ne_zero (a.symm ≪≫ whiskerRightIso e V ≪≫ b) (j := ⟨ν, hνn, hν.1, hν.2⟩) this
  obtain ⟨⟨κ', h1, h2⟩, h⟩ := exists_iso_of_ne_zero (fun j => hS.simple _ j.2.1) hi
  exact ⟨κ', h2, h1, h⟩

/-- Two different summands of `X μ ⊗ V` are not isomorphic to the same summand of `S κ ⊗ V`, if the
summands of `S κ ⊗ V` are pairwise different. -/
theorem next_ne (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V X)
    (hS : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V S)
    (hne : ∀ κ κ' : YoungDiagram, κ.colLen 0 ≤ n → κ'.colLen 0 ≤ n → κ.card = κ'.card →
      Nonempty (S κ ≅ S κ') → κ = κ')
    {μ κ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) (hκ : κ.colLen 0 ≤ n) (e : X μ ≅ S κ)
    {ν ν' κ' : YoungDiagram} (hν : Adds μ ν) (hνn : ν.colLen 0 ≤ n) (hν' : Adds μ ν')
    (hνn' : ν'.colLen 0 ≤ n) (hκ' : Adds κ κ') (hκn' : κ'.colLen 0 ≤ n) (f : X ν ≅ S κ')
    (f' : X ν' ≅ S κ') : ν = ν' := by
  by_contra h
  obtain ⟨_, ⟨a⟩⟩ := hX.tensor μ hμ
  obtain ⟨_, ⟨b⟩⟩ := hS.tensor κ hκ
  have := hX.simple ν hνn
  have := hX.simple ν' hνn'
  let E := a.symm ≪≫ whiskerRightIso e V ≪≫ b
  refine comp_ne_zero_of_iso (fun j => hS.simple _ j.2.1) (fun i i' h => Subtype.ext
    (hne _ _ i.2.1 i'.2.1 (i.2.2.2.trans i'.2.2.2.symm) h)) (j₀ := ⟨κ', hκn', hκ'⟩) f f'
    (ι_comp_ne_zero E (j := ⟨ν, hνn, hν⟩) (hX.simple ν hνn))
    (comp_π_ne_zero E (j := ⟨ν', hνn', hν'⟩) (hX.simple ν' hνn')) ?_
  rw [Category.assoc, E.hom_inv_id_assoc, biproduct.ι_π_ne _ fun e => h (congrArg Subtype.val e)]

/-- If a symmetry `σ` of the Young diagrams matches the two families on the diagrams with `m` boxes,
where `2 ≤ m`, then it does so on the diagrams with `m + 1` boxes. -/
theorem nonempty_iso_succ (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V X)
    (hS : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V S)
    (hne : ∀ κ κ' : YoungDiagram, κ.colLen 0 ≤ n → κ'.colLen 0 ≤ n → κ.card = κ'.card →
      Nonempty (S κ ≅ S κ') → κ = κ')
    {σ : YoungDiagram → YoungDiagram} (hσ : ∀ μ, σ (σ μ) = μ) (hσc : ∀ μ, (σ μ).card = μ.card)
    (hadd : ∀ μ ν, Adds μ ν → Adds (σ μ) (σ ν)) {m : ℕ} (hm : 2 ≤ m)
    (hrows : ∀ κ : YoungDiagram, m ≤ κ.card → κ.card ≤ m + 1 → κ.colLen 0 ≤ n →
      (σ κ).colLen 0 ≤ n)
    (h : ∀ μ : YoungDiagram, μ.card = m → μ.colLen 0 ≤ n → Nonempty (X μ ≅ S (σ μ)))
    {ν : YoungDiagram} (hν : ν.card = m + 1) (hνn : ν.colLen 0 ≤ n) :
    Nonempty (X ν ≅ S (σ ν)) := by
  have hcard : ∀ {μ ν : YoungDiagram}, Adds μ ν → ν.card = m + 1 → μ.card = m := fun h h' => by
    have := h.2
    omega
  have hnext : ∀ μ ν : YoungDiagram, Adds μ ν → ν.card = m + 1 → ν.colLen 0 ≤ n →
      ∃ κ, Adds μ κ ∧ (σ κ).colLen 0 ≤ n ∧ Nonempty (X ν ≅ S (σ κ)) := by
    intro μ ν hμν hν hνn
    have hμn := (colLen_mono hμν.1).trans hνn
    obtain ⟨e⟩ := h μ (hcard hμν hν) hμn
    obtain ⟨κ, h1, h2, h3⟩ := exists_next hX hS hμn
      (hrows μ (hcard hμν hν).ge ((hcard hμν hν).le.trans (Nat.le_succ m)) hμn) e hμν hνn
    refine ⟨σ κ, ?_, by rwa [hσ], by rwa [hσ]⟩
    have := hadd _ _ h1
    rwa [hσ] at this
  have htwo : ∀ μ μ' ν : YoungDiagram, μ ≠ μ' → Adds μ ν → Adds μ' ν → ν.card = m + 1 →
      ν.colLen 0 ≤ n → Nonempty (X ν ≅ S (σ ν)) := by
    intro μ μ' ν hμ hμν hμν' hν hνn
    obtain ⟨κ, h1, h2, ⟨e⟩⟩ := hnext μ ν hμν hν hνn
    obtain ⟨κ', h1', h2', ⟨e'⟩⟩ := hnext μ' ν hμν' hν hνn
    have hκ : κ.card = m + 1 := by rw [h1.2, hcard hμν hν]
    have hκ' : κ'.card = m + 1 := by rw [h1'.2, hcard hμν' hν]
    have heq : κ = κ' := by
      rw [← hσ κ, ← hσ κ', hne _ _ h2 h2' (by rw [hσc, hσc, hκ, hκ']) ⟨e.symm ≪≫ e'⟩]
    rw [eq_of_adds hμ hμν hμν' h1 (heq ▸ h1')]
    exact ⟨eqToIso (congrArg X (eq_of_adds hμ hμν hμν' h1 (heq ▸ h1')).symm) ≪≫ e⟩
  obtain ⟨μ, hμν⟩ := exists_adds (hν.trans_ne (Nat.succ_ne_zero m))
  have hμ := hcard hμν hν
  obtain ⟨κ, h1, h2, ⟨e⟩⟩ := hnext μ ν hμν hν hνn
  by_cases hνκ : ν = κ
  · subst hνκ
    exact ⟨e⟩
  obtain ⟨μ', hμ', h' | h'⟩ := exists_other hμν h1 hνκ (hm.trans hμ.ge)
  · exact htwo μ μ' ν hμ'.symm hμν h' hν hνn
  · have hκ : κ.card = m + 1 := by rw [h1.2, hμ]
    have hκn : κ.colLen 0 ≤ n := by
      have := hrows (σ κ) (by rw [hσc, hκ]; exact Nat.le_succ m) (by rw [hσc, hκ]) h2
      rwa [hσ] at this
    obtain ⟨e'⟩ := htwo μ μ' κ hμ'.symm h1 h' hκ hκn
    have hμn := (colLen_mono hμν.1).trans hνn
    obtain ⟨e₀⟩ := h μ hμ hμn
    exact absurd (next_ne hX hS hne hμn (hrows μ hμ.ge (hμ.le.trans (Nat.le_succ m)) hμn) e₀ hμν hνn
      h1 hκn (hadd _ _ h1) h2 e e') hνκ

/-- On the diagrams with two boxes the two families cannot be matched by exchanging rows and
columns. -/
theorem not_transpose (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V X)
    (hS : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V S)
    (hne : ∀ κ κ' : YoungDiagram, κ.colLen 0 ≤ n → κ'.colLen 0 ≤ n → κ.card = κ'.card →
      Nonempty (S κ ≅ S κ') → κ = κ') (hn : 2 ≤ n)
    (h : ∀ μ : YoungDiagram, μ.card = 2 → Nonempty (X μ ≅ S μ.transpose)) : False := by
  have key : ∀ m, 2 ≤ m → m ≤ n → ∀ μ : YoungDiagram, μ.card = m →
      Nonempty (X μ ≅ S μ.transpose) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact fun _ => h
    | succ m hm ih =>
      exact fun hmn μ hμ => nonempty_iso_succ hX hS hne YoungDiagram.transpose_transpose
        card_transpose (fun _ _ => Adds.transpose) hm
        (fun κ _ hκ _ => (colLen_le_card _).trans ((card_transpose κ).le.trans (hκ.trans hmn)))
        (fun μ hμ _ => ih ((Nat.le_succ m).trans hmn) μ hμ) hμ
        ((colLen_le_card μ).trans (hμ.le.trans hmn))
  obtain ⟨e⟩ := key n hn le_rfl (column n) (card_column n)
  have hcol : (column n).colLen 0 ≤ n := (colLen_le_card _).trans (card_column n).le
  have hrow : (column n).transpose.colLen 0 ≤ n :=
    (colLen_le_card _).trans ((card_transpose _).trans (card_column n)).le
  obtain ⟨ν, κ, hνκ, hν, hκ, hν2, hκ2⟩ := exists_adds_row (n := n) (by omega)
  obtain ⟨ρ, h1, h2, ⟨f⟩⟩ := exists_next hS hX hrow hcol e.symm hν (hν2.trans hn)
  obtain ⟨ρ', h1', h2', ⟨f'⟩⟩ := exists_next hS hX hrow hcol e.symm hκ (hκ2.trans hn)
  obtain rfl := eq_of_adds_column h1 h2 h1' h2'
  exact hνκ (hne _ _ (hν2.trans hn) (hκ2.trans hn) (hν.2.trans hκ.2.symm) ⟨f ≪≫ f'.symm⟩)

/-- **The Pieri rule determines the labels.** Two families of objects that obey the Pieri rule for
the same object `V` are isomorphic, if in one of them the objects of different diagrams with equally
many boxes are not isomorphic. -/
theorem nonempty_iso (hX : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V X)
    (hS : IsPieriLabelling {μ | μ.colLen 0 ≤ n} V S)
    (hne : ∀ κ κ' : YoungDiagram, κ.colLen 0 ≤ n → κ'.colLen 0 ≤ n → κ.card = κ'.card →
      Nonempty (S κ ≅ S κ') → κ = κ')
    {μ : YoungDiagram} (hμ : μ.colLen 0 ≤ n) : Nonempty (X μ ≅ S μ) := by
  have h0 : ∀ μ : YoungDiagram, μ.card = 0 → Nonempty (X μ ≅ S μ) := fun μ hμ => by
    obtain rfl : μ = ⊥ := YoungDiagram.ext (Finset.card_eq_zero.1 hμ)
    exact ⟨hX.unit.2.some.symm ≪≫ hS.unit.2.some⟩
  have h1 : ∀ μ : YoungDiagram, μ.card = 1 → μ.colLen 0 ≤ n → Nonempty (X μ ≅ S μ) :=
    fun μ hμ hμn => by
      obtain ⟨ρ, hρ⟩ := exists_adds (hμ.trans_ne one_ne_zero)
      have hρ0 : ρ.card = 0 := by have := hρ.2; omega
      have hρn := (colLen_mono hρ.1).trans hμn
      obtain ⟨κ, h1, -, h3⟩ := exists_next hX hS hρn hρn (h0 ρ hρ0).some hρ hμn
      rwa [eq_column_of_card_one (h1.2.trans (by rw [hρ0])), ← eq_column_of_card_one hμ] at h3
  have h2 : ∀ μ : YoungDiagram, μ.card = 2 → μ.colLen 0 ≤ n → Nonempty (X μ ≅ S μ) := by
    by_contra! H
    obtain ⟨ν, hν, hνn, hνi⟩ := H
    have htr : ∀ {μ κ : YoungDiagram}, μ.card = 2 → κ.card = 2 → μ ≠ κ → κ = μ.transpose := by
      intro μ κ hμ hκ hμκ
      rcases eq_column_or_of_card_two hμ with rfl | rfl <;>
        rcases eq_column_or_of_card_two hκ with rfl | rfl <;> simp at hμκ ⊢
    have hadd : ∀ μ : YoungDiagram, μ.card = 2 → Adds (column 1) μ := fun μ hμ => by
      obtain ⟨ρ, hρ⟩ := exists_adds (hμ.trans_ne two_ne_zero)
      rwa [← eq_column_of_card_one (by have := hρ.2; omega : ρ.card = 1)]
    have hcol := (colLen_mono (hadd ν hν).1).trans hνn
    obtain ⟨e⟩ := h1 (column 1) (card_column 1) hcol
    have hcard : ∀ {κ}, Adds (column 1) κ → κ.card = 2 := fun h => by rw [h.2, card_column]
    obtain ⟨κ, hκ, hκn, ⟨f⟩⟩ := exists_next hX hS hcol hcol e (hadd ν hν) hνn
    have hνκ : ν ≠ κ := fun h => hνi.false (f ≪≫ eqToIso (congrArg S h.symm))
    have hrows : ∀ μ : YoungDiagram, μ.card = 2 → μ.colLen 0 ≤ n := fun μ hμ => by
      by_cases h : μ = ν
      · exact h ▸ hνn
      · rwa [htr hν hμ (Ne.symm h), ← htr hν (hcard hκ) hνκ]
    have hn : 2 ≤ n := (YoungDiagram.mem_iff_lt_colLen.1
      (mem_column.2 ⟨Nat.one_lt_two, rfl⟩ : (1, 0) ∈ column 2)).trans_le
        (hrows (column 2) (card_column 2))
    refine not_transpose hX hS hne hn fun μ hμ => ?_
    by_cases h : μ = ν
    · subst h
      rw [← htr hν (hcard hκ) hνκ]
      exact ⟨f⟩
    · obtain ⟨κ', hκ', hκn', ⟨f'⟩⟩ := exists_next hX hS hcol hcol e (hadd μ hμ) (hrows μ hμ)
      by_cases h' : μ = κ'
      · subst h'
        have h5 : κ = μ := (htr hν (hcard hκ) hνκ).trans (htr hν hμ (Ne.symm h)).symm
        subst h5
        exact absurd (next_ne hX hS hne hcol hcol e (hadd κ hμ) (hrows κ hμ) (hadd ν hν) hνn hκ hκn
          f' f) h
      · rw [← htr hμ (hcard hκ') h']
        exact ⟨f'⟩
  have h3 : ∀ m, 2 ≤ m → ∀ μ : YoungDiagram, μ.card = m → μ.colLen 0 ≤ n →
      Nonempty (X μ ≅ S μ) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base => exact h2
    | succ m hm ih =>
      exact fun μ hμ hμn => nonempty_iso_succ hX hS hne (σ := id) (fun _ => rfl) (fun _ => rfl)
        (fun _ _ h => h) hm (fun _ _ _ h => h) ih hμ hμn
  rcases lt_or_ge μ.card 2 with h | h
  · interval_cases hc : μ.card
    · exact h0 μ hc
    · exact h1 μ hc hμ
  · exact h3 _ h μ rfl hμ

end IsPieriLabelling

end Published5
