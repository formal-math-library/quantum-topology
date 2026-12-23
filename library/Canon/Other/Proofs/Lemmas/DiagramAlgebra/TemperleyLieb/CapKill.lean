import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.Algebra

/-!
# Elements killed by the generators of the Temperley–Lieb algebra

An endomorphism that composes to zero with every generator composes to zero with every diagram
that has an arc on the side in question.
-/

noncomputable section

namespace Canon.TL

open CategoryTheory Sum

variable {R : Type*} [CommRing R] {δ : R} {n m k : ℕ}

/-- Among at least two positions, every one has a neighbour. -/
theorem exists_neighbour (i : Fin (n + 2)) :
    ∃ j : Fin (n + 2), (j : ℕ) = i + 1 ∨ (i : ℕ) = j + 1 := by
  rcases Nat.eq_zero_or_pos i with h | h
  · exact ⟨1, .inl (by simp [h])⟩
  · exact ⟨⟨i - 1, by omega⟩, .inr (by simp; omega)⟩

/-- There is at most one matching from two points to none. -/
theorem subsingleton_planarMatching_two_zero : Subsingleton (PlanarMatching 2 0) :=
  ⟨fun D E => PlanarMatching.ext (funext fun x => by
    rcases x with i | i
    · rcases hD : D.partner (inl i) with a | a
      · rcases hE : E.partner (inl i) with b | b
        · have h₁ := D.partner_ne (inl i)
          have h₂ := E.partner_ne (inl i)
          rw [hD] at h₁
          rw [hE] at h₂
          simp only [ne_eq, inl.injEq, Fin.ext_iff] at h₁ h₂ ⊢
          omega
        · exact b.elim0
      · exact a.elim0
    · exact i.elim0)⟩

/-- There is at most one matching from no points to two. -/
theorem subsingleton_planarMatching_zero_two : Subsingleton (PlanarMatching 0 2) :=
  ⟨fun D E => by
    rw [← D.reflect_reflect, ← E.reflect_reflect,
      subsingleton_planarMatching_two_zero.elim D.reflect E.reflect]⟩

/-- If there is only one diagram between two objects, every morphism is a multiple of it. -/
theorem eq_smul_diagram [Subsingleton (PlanarMatching n m)] (D : PlanarMatching n m)
    (g : TLCat.of δ n ⟶ TLCat.of δ m) : ∃ a : R, g = a • diagram δ D := by
  refine ⟨(basis δ n m).repr g D, ?_⟩
  have : Unique (PlanarMatching n m) := uniqueOfSubsingleton D
  conv_lhs => rw [← (basis δ n m).sum_repr g, Fintype.sum_unique]
  rw [Subsingleton.elim D default, basis_apply]

/-- A multiple of a cap-cup diagram vanishes only if the scalar does. -/
theorem smul_e_eq_zero {i : Fin (n - 1)} {a : R}
    (h : a • diagram δ (PlanarMatching.capCup i) = 0) : a = 0 := by
  have := congrArg (fun v => (basis δ n n).repr v (PlanarMatching.capCup i)) h
  simpa [← basis_apply] using this

/-- If `f` composes to zero with every generator after it, then also with every cap. -/
theorem comp_capAt_eq_zero {f : TLCat.of δ (n + 2) ⟶ TLCat.of δ (n + 2)}
    (hf : ∀ i, f ≫ (e δ i : TLCat.of δ (n + 2) ⟶ TLCat.of δ (n + 2)) = 0) (i : Fin (n + 1)) :
    f ≫ diagram δ (PlanarMatching.capAt i) = 0 := by
  cases n with
  | zero =>
    have : Subsingleton (PlanarMatching (0 + 2) 0) := subsingleton_planarMatching_two_zero
    obtain ⟨a, ha⟩ := eq_smul_diagram (PlanarMatching.capAt i)
      (f ≫ diagram δ (PlanarMatching.capAt i))
    have h0 := hf i
    rw [← capAt_cupAt, ← Category.assoc, ha, Linear.smul_comp,
      capAt_cupAt] at h0
    rw [ha, smul_e_eq_zero h0, zero_smul]
  | succ n =>
    obtain ⟨j, hj⟩ := exists_neighbour i
    calc f ≫ diagram δ (PlanarMatching.capAt i)
        = (f ≫ diagram δ (PlanarMatching.capAt i) ≫ diagram δ (PlanarMatching.cupAt i)) ≫
            diagram δ (PlanarMatching.capAt j) := by
          simp [Category.assoc, cupAt_capAt_adjacent hj]
      _ = 0 := by rw [capAt_cupAt, hf, Limits.zero_comp]

/-- If `f` composes to zero with every generator before it, then also with every cup. -/
theorem cupAt_comp_eq_zero {f : TLCat.of δ (n + 2) ⟶ TLCat.of δ (n + 2)}
    (hf : ∀ i, (e δ i : TLCat.of δ (n + 2) ⟶ TLCat.of δ (n + 2)) ≫ f = 0) (i : Fin (n + 1)) :
    diagram δ (PlanarMatching.cupAt i) ≫ f = 0 := by
  cases n with
  | zero =>
    have : Subsingleton (PlanarMatching 0 (0 + 2)) := subsingleton_planarMatching_zero_two
    obtain ⟨a, ha⟩ := eq_smul_diagram (PlanarMatching.cupAt i)
      (diagram δ (PlanarMatching.cupAt i) ≫ f)
    have h0 := hf i
    rw [← capAt_cupAt, Category.assoc, ha, Linear.comp_smul,
      capAt_cupAt] at h0
    rw [ha, smul_e_eq_zero h0, zero_smul]
  | succ n =>
    obtain ⟨j, hj⟩ := exists_neighbour i
    calc diagram δ (PlanarMatching.cupAt i) ≫ f
        = diagram δ (PlanarMatching.cupAt j) ≫
            (diagram δ (PlanarMatching.capAt i) ≫ diagram δ (PlanarMatching.cupAt i)) ≫ f := by
          rw [Category.assoc, ← Category.assoc,
            cupAt_capAt_adjacent hj.symm, Category.id_comp]
      _ = 0 := by rw [capAt_cupAt, hf, Limits.comp_zero]

/-- A diagram with an arc between two bottom points begins with a cap. -/
theorem exists_diagram_eq_capAt_comp (D : PlanarMatching (n + 2) m) {a b : Fin (n + 2)}
    (h : D.partner (inl a) = inl b) :
    ∃ (i : Fin (n + 1)) (D' : PlanarMatching n m),
      diagram δ D = diagram δ (PlanarMatching.capAt i) ≫ diagram δ D' := by
  obtain ⟨c, c', hc, hD⟩ := D.exists_adjacent_of_partner_eq_inl h
  have hlt : (c : ℕ) < n + 1 := by omega
  obtain ⟨D', rfl⟩ := D.exists_eq_insertCap ⟨c, hlt⟩ (by
    rw [show (⟨c, hlt⟩ : Fin (n + 1)).castSucc = c from Fin.ext rfl,
      show (⟨c, hlt⟩ : Fin (n + 1)).succ = c' from Fin.ext hc.symm, hD])
  exact ⟨_, D', (diagram_comp_of_eq (PlanarMatching.capAt_comp _ D').1
    (PlanarMatching.capAt_comp _ D').2).symm⟩

/-- A diagram with an arc between neighbouring top points ends with the cup there. -/
theorem exists_diagram_eq_comp_cupAt_of_adjacent (D : PlanarMatching m (n + 2)) (i : Fin (n + 1))
    (h : D.partner (inr i.castSucc) = inr i.succ) :
    ∃ D' : PlanarMatching m n,
      diagram δ D = diagram δ D' ≫ diagram δ (PlanarMatching.cupAt i) := by
  obtain ⟨D', hD'⟩ := D.reflect.exists_eq_insertCap i (by simp [h])
  refine ⟨D'.reflect, (diagram_comp_of_eq ?_ ?_).symm⟩
  · rw [← D.reflect_reflect, hD', ← (PlanarMatching.capAt_comp _ D').1,
      PlanarMatching.reflect_comp, PlanarMatching.cupAt]
  · rw [PlanarMatching.cupAt, PlanarMatching.loopCount_reflect]
    exact (PlanarMatching.capAt_comp _ D').2

/-- A diagram with an arc between two top points ends with a cup. -/
theorem exists_diagram_eq_comp_cupAt (D : PlanarMatching m (n + 2)) {a b : Fin (n + 2)}
    (h : D.partner (inr a) = inr b) :
    ∃ (i : Fin (n + 1)) (D' : PlanarMatching m n),
      diagram δ D = diagram δ D' ≫ diagram δ (PlanarMatching.cupAt i) := by
  obtain ⟨c, c', hc, hD⟩ := D.reflect.exists_adjacent_of_partner_eq_inl (a := a) (b := b)
    (by simp [h])
  have hlt : (c : ℕ) < n + 1 := by omega
  refine ⟨⟨c, hlt⟩, exists_diagram_eq_comp_cupAt_of_adjacent D ⟨c, hlt⟩ ?_⟩
  rw [show (⟨c, hlt⟩ : Fin (n + 1)).castSucc = c from Fin.ext rfl,
    show (⟨c, hlt⟩ : Fin (n + 1)).succ = c' from Fin.ext hc.symm]
  simpa using congrArg Sum.swap hD

/-- An element killed by the generators on one side kills the diagrams with a bottom arc. -/
theorem comp_diagram_eq_zero {f : TLCat.of δ n ⟶ TLCat.of δ n}
    (hf : ∀ i, f ≫ (e δ i : TLCat.of δ n ⟶ TLCat.of δ n) = 0)
    (D : PlanarMatching n m) {a b : Fin n} (h : D.partner (inl a) = inl b) :
    f ≫ diagram δ D = 0 := by
  have hne : a ≠ b := fun e => D.partner_ne (inl a) (by rw [h, e])
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := by
    have := Fin.val_injective.ne hne
    exact ⟨n - 2, by omega⟩
  obtain ⟨i, D', hD⟩ := exists_diagram_eq_capAt_comp (δ := δ) D h
  rw [hD, ← Category.assoc, comp_capAt_eq_zero hf, Limits.zero_comp]

/-- An element killed by the generators on the other side kills the diagrams with a top arc. -/
theorem diagram_comp_eq_zero {f : TLCat.of δ n ⟶ TLCat.of δ n}
    (hf : ∀ i, (e δ i : TLCat.of δ n ⟶ TLCat.of δ n) ≫ f = 0)
    (D : PlanarMatching m n) {a b : Fin n} (h : D.partner (inr a) = inr b) :
    diagram δ D ≫ f = 0 := by
  have hne : a ≠ b := fun e => D.partner_ne (inr a) (by rw [h, e])
  obtain ⟨l, rfl⟩ : ∃ l, n = l + 2 := by
    have := Fin.val_injective.ne hne
    exact ⟨n - 2, by omega⟩
  obtain ⟨i, D', hD⟩ := exists_diagram_eq_comp_cupAt (δ := δ) D h
  rw [hD, Category.assoc, cupAt_comp_eq_zero hf, Limits.comp_zero]

end Canon.TL
