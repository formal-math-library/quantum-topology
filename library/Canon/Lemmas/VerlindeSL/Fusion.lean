/-
The Verlinde category of `SL_n` is a fusion category.
-/
import Canon.Lemmas.TensorCat.SemisimpleExact
import Canon.Lemmas.VerlindeSL.AlcovePieri
import Canon.Lemmas.VerlindeSL.Rigid
import Canon.Lemmas.VerlindeSL.VectorSpaces

/-!
# The Verlinde category is a fusion category

For `n ≥ 2` and `q ^ 2` of order `l ≥ n` the Verlinde category `Ver q n` is a fusion category
(`VerlindeSL.Ver.isFusion`). The point that remains after semisimplicity and rigidity is that it
has finitely many simple objects. For `l > n` these are the objects of the alcove diagrams; the
tensor power `lpow V m` is a retract of `lpow V (n + m)`, which matches the diagrams with `m`
cells injectively with those with `n + m` cells, and beyond `n * (l - n)` cells every diagram has
a full column, so that there are no more of the latter than of the former.
-/

open CategoryTheory MonoidalCategory

namespace KazhdanWenzl.Alc

variable {n l : ℕ}

/-- An alcove diagram with more than `n * (l - n)` cells has a full column. -/
theorem rowLen_pos_of_lt_card {m : ℕ} (hm : n * (l - n) < m) (μ : Alc n l m) :
    0 < μ.1.1.rowLen (n - 1) := by
  by_contra h
  have h0 := μ.2
  have hsub : μ.1.1.cells ⊆ Finset.range n ×ˢ Finset.range (l - n) := by
    intro x hx
    rw [YoungDiagram.mem_cells] at hx
    have h1 : (0, x.2) ∈ μ.1.1 := μ.1.1.up_left_mem (Nat.zero_le _) le_rfl hx
    rw [YoungDiagram.mem_iff_lt_rowLen] at h1
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    exact ⟨μ.fst_lt hx, by omega⟩
  have h2 := Finset.card_le_card hsub
  have h3 := μ.1.2.1
  rw [Finset.card_product, Finset.card_range, Finset.card_range] at h2
  unfold YoungDiagram.card at h3
  omega

/-- Beyond `n * (l - n)` cells, adding a column gives all alcove diagrams. -/
theorem addCol_surjective (hn : 1 ≤ n) {m : ℕ} (hm : n * (l - n) < n + m) :
    Function.Surjective (addCol : Alc n l m → Alc n l (n + m)) := fun μ => by
  obtain ⟨m', κ, hm', hκ⟩ := exists_addCol_eq hn μ (rowLen_pos_of_lt_card hm μ)
  obtain rfl : m' = m := by omega
  exact ⟨κ, ext hκ⟩

end KazhdanWenzl.Alc

namespace VerlindeSL

open KazhdanWenzl

variable {q : ℂˣ} {n : ℕ}

/-- At positive level the object of a diagram with `m` cells is that of a diagram with `n + m`
cells, the determinant being the unit object. -/
theorem Ver.exists_iso_add (hn : 2 ≤ n) {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl)) (m : ℕ) (μ : Alc n l m) :
    ∃ ν : Alc n l (n + m), Nonempty (P.T m μ ≅ P.T (n + m) ν) := by
  classical
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have := TensorCat.IsLocallyFinite.hasKernels ℂ (Ver q n).1
  have hpath := Alc.nonempty_pieriPath (n := n) (l := l) hn hnl
  obtain ⟨e⟩ := hP.det
  obtain ⟨p⟩ := hpath n (Alc.colLabel n l hnl le_rfl)
  let u : Retract (𝟙_ (Ver q n).1) (lpow (Ver.vectorObj q n) n) :=
    (Retract.ofIso e.symm).trans (P.retract p)
  obtain ⟨s⟩ := hpath m μ
  let w : Retract (P.T m μ) (lpow (Ver.vectorObj q n) (n + m)) :=
    (P.retract s).trans <| (Retract.ofIso (λ_ _).symm).trans <|
      (u.map (tensorRight (lpow (Ver.vectorObj q n) m))).trans
        (Retract.ofIso (lpowAdd (Ver.vectorObj q n) n m))
  have hw : w.i ≠ 0 := fun h => P.ne_zero m μ (by rw [← w.retract, h, Limits.zero_comp])
  by_contra h
  refine hw (P.hom_ext_proj fun ν r => ?_)
  rw [Limits.zero_comp]
  by_contra h0
  have := P.simple_T m μ
  have := P.simple_T (n + m) ν
  have := isIso_of_hom_simple h0
  exact h ⟨ν, ⟨asIso (w.i ≫ P.proj (n + m) ν r)⟩⟩

/-- Beyond `n * (l - n)` cells the object of every diagram is that of a diagram with `n` cells
fewer. -/
theorem Ver.exists_iso_sub (hn : 2 ≤ n) {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l)
    {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl)) {m : ℕ} (hm : n * (l - n) < n + m)
    (ν : Alc n l (n + m)) : ∃ μ : Alc n l m, Nonempty (P.T (n + m) ν ≅ P.T m μ) := by
  classical
  choose f hf using Ver.exists_iso_add hn hl hnl hP m
  have hinj : Function.Injective f := by
    intro μ μ' h
    by_contra hne
    obtain ⟨a⟩ := hf μ
    obtain ⟨b⟩ := hf μ'
    let c : P.T m μ ≅ P.T m μ' := a ≪≫ eqToIso (congrArg (P.T (n + m)) h) ≪≫ b.symm
    have h0 : c.hom = 0 := P.hom_eq_zero hne c.hom
    exact P.ne_zero m μ (by rw [← c.hom_inv_id, h0, Limits.zero_comp])
  have hcard := Fintype.card_le_of_surjective _ (Alc.addCol_surjective (l := l) (by omega) hm)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).2
      ⟨hinj, le_antisymm (Fintype.card_le_of_injective f hinj) hcard⟩
  obtain ⟨μ, rfl⟩ := hbij.2 ν
  exact ⟨μ, (hf μ).map Iso.symm⟩

/-- The Verlinde category at positive level has only finitely many simple objects up to
isomorphism. -/
theorem Ver.finite_simples (hn : 2 ≤ n) {l : ℕ} (hl : orderOf (q ^ 2) = l) (hnl : n < l) :
    ∃ (N : ℕ) (S : Fin N → (Ver q n).1),
      (∀ i, Simple (S i)) ∧ ∀ X : (Ver q n).1, Simple X → ∃ i, Nonempty (X ≅ S i) := by
  classical
  have : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  obtain ⟨P, hP, -⟩ := Ver.exists_alcovePieri q n hn hl hnl
  have hsimple : ∀ m μ, Simple (P.T m μ) := fun m μ => P.simple_T m μ
  let M := n * (l - n) + 1
  have hlow : ∀ (m : ℕ) (μ : Alc n l m),
      ∃ j : Σ i : Fin M, Alc n l i, Nonempty (P.T m μ ≅ P.T j.1 j.2) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro μ
      by_cases hm : m < M
      · exact ⟨⟨⟨m, hm⟩, μ⟩, ⟨Iso.refl _⟩⟩
      · have hnm : n ≤ n * (l - n) := Nat.le_mul_of_pos_right n (by omega)
        obtain ⟨k, rfl⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
        obtain ⟨κ, ⟨a⟩⟩ := Ver.exists_iso_sub hn hl hnl hP (by omega : n * (l - n) < n + k) μ
        obtain ⟨j, ⟨b⟩⟩ := ih k (by omega) κ
        exact ⟨j, ⟨a ≪≫ b⟩⟩
  let E := Fintype.equivFin (Σ i : Fin M, Alc n l i)
  refine ⟨_, fun i => P.T (E.symm i).1 (E.symm i).2, fun i => hsimple _ _, fun X hX => ?_⟩
  obtain ⟨m, μ, ⟨a⟩⟩ := hP.exhaust X hX
  obtain ⟨j, ⟨b⟩⟩ := hlow m μ
  exact ⟨E j, ⟨a ≪≫ b ≪≫ eqToIso (congrArg (fun i => P.T i.1 i.2) (E.symm_apply_apply j).symm)⟩⟩

/-- The Verlinde category of `SL_n` is a fusion category when `q ^ 2` has order at least
`n ≥ 2`. -/
theorem Ver.isFusion (q : ℂˣ) (n : ℕ) (hn : 2 ≤ n) (hl : n ≤ orderOf (q ^ 2)) :
    TensorCat.IsFusion ℂ (Ver q n).1 := by
  rcases hl.eq_or_lt with h0 | hnl
  · exact Ver.isFusion_of_orderOf_eq hn h0.symm
  · have hT : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn hl
    have hS : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
    exact
      { toIsMultitensor := hT.toIsMultitensor
        toIsSemisimple := hS
        enoughProjectives := ⟨fun X =>
          have : Projective X := TensorCat.projective_of_isSemisimple_of_isLocallyFinite (k := ℂ) X
          ⟨({ p := X, f := 𝟙 X } : ProjectivePresentation X)⟩⟩
        finite_simples := Ver.finite_simples hn rfl hnl
        unit_end := hT.unit_end }

end VerlindeSL
