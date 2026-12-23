/-
The tensor square of the vector object at positive level and the simple objects at level two.
-/
import Canon.Lemmas.VerlindeSL.AlcovePieri

/-!
# The Verlinde category of `SL_2` at level two and above

Let `q ^ 2` have order `l ≥ 4` and let `X` be the vector object of the Verlinde category of
`SL_2` at `q`. The Pieri system of `X` on the alcove diagrams says that `X ⊗ X` is the direct
sum of the unit object and of a second simple object `S`, that of the row with two cells. When
`l = 4` there is one diagram with three cells, so that `S ⊗ X` is isomorphic to `X`, and by
induction on the number of cells every simple object is the unit object, `X` or `S`.

* `VerlindeSL.Ver.exists_simples_of_le_orderOf`: the summand `S` for every `l ≥ 4`, and the
  three simple objects and the product `S ⊗ X` for `l = 4`.
-/

universe v u

open CategoryTheory MonoidalCategory TensorCat QuantumGroup KazhdanWenzl

namespace VerlindeSL

namespace Ver

variable {q : ℂˣ} {l : ℕ}

/-- An alcove diagram with one cell is the column with one cell. -/
theorem eq_colChain_one (hl : 2 + 2 ≤ l) (i : Alc 2 l 1) :
    i = (Alc.colChain 2 l le_rfl hl).c 1 := by
  rw [Alc.colChain_c 2 l le_rfl hl (by omega)]
  exact Alc.ext (eq_colDiagram_one i.1.2.1)

/-- An alcove diagram with two cells is the column or the row with two cells. -/
theorem eq_colChain_two (hl : 2 + 2 ≤ l) (i : Alc 2 l 2) :
    i = (Alc.colChain 2 l le_rfl hl).c 2 ∨ i = (Alc.colChain 2 l le_rfl hl).h 1 := by
  obtain ⟨μ, hμ⟩ := Alc.exists_edge 2 l (by omega) 1 i
  rw [eq_colChain_one hl μ] at hμ
  exact (((Alc.colChain 2 l le_rfl hl).succ 1 le_rfl (by norm_num) i).1 hμ).imp And.left id

/-- A retraction onto a simple object from a simple object is an isomorphism. -/
theorem nonempty_iso_of_retract {C : Type u} [Category.{v} C] [Preadditive C]
    [Limits.HasKernels C] {A B : C} [Simple A] [Simple B] (i : A ⟶ B) (r : B ⟶ A)
    (h : i ≫ r = 𝟙 A) : Nonempty (A ≅ B) := by
  have hi : i ≠ 0 := fun h0 => id_nonzero A (by rw [← h, h0, Limits.zero_comp])
  have := isIso_of_hom_simple hi
  exact ⟨asIso i⟩

/-- The tensor square of the vector object of `Ver q 2` is the direct sum of the unit object and
of a simple object that is isomorphic neither to the unit object nor to the vector object, when
`q ^ 2` has order at least `4`; for order `4` the product of this object with the vector object
is the vector object, and every simple object is one of the three. -/
theorem exists_simples_of_le_orderOf (hl : orderOf (q ^ 2) = l) (h4 : 4 ≤ l) :
    ∃ (S : (Ver q 2).1) (b : Limits.BinaryBicone (𝟙_ (Ver q 2).1) S),
      Simple S ∧ Nonempty b.IsBilimit ∧ b.pt = vectorObj q 2 ⊗ vectorObj q 2 ∧
      IsEmpty (S ≅ 𝟙_ (Ver q 2).1) ∧ IsEmpty (S ≅ vectorObj q 2) ∧
      (l = 4 → Nonempty (S ⊗ vectorObj q 2 ≅ vectorObj q 2) ∧ ∀ Z : (Ver q 2).1, Simple Z →
        Nonempty (Z ≅ 𝟙_ (Ver q 2).1) ∨ Nonempty (Z ≅ vectorObj q 2) ∨ Nonempty (Z ≅ S)) := by
  obtain ⟨P, hP, -⟩ := Ver.exists_alcovePieri q 2 le_rfl hl (by omega : 2 < l)
  have hlf : IsLocallyFinite ℂ (Ver q 2).1 := Ver.isLocallyFinite
  have hss : IsSemisimple (Ver q 2).1 := Ver.isSemisimple
  have := IsLocallyFinite.hasKernels ℂ (Ver q 2).1
  have hsimple : ∀ m (μ : Alc 2 l m), Simple (P.T m μ) := fun m μ => P.simple_T m μ
  set lc := Alc.colChain 2 l le_rfl (by omega : 2 + 2 ≤ l)
  -- the object of the column with one cell is the vector object
  have hedge1 : Alc.edge 2 l 0 P.root (lc.c 1) := by
    rw [← P.root_unique (lc.c 0)]
    exact (lc.succ_zero _).2 rfl
  let e1 : P.T 1 (lc.c 1) ≅ P.T 0 P.root ⊗ vectorObj q 2 :=
    { hom := P.inclR P.root (lc.c 1)
      inv := P.projR P.root (lc.c 1)
      hom_inv_id := P.inclR_projR _ _ hedge1
      inv_hom_id := by
        rw [← P.sum_projR_inclR P.root,
          Fintype.sum_eq_single (lc.c 1) fun j hj => absurd (eq_colChain_one _ j) hj] }
  let eX : P.T 1 (lc.c 1) ≅ vectorObj q 2 := e1 ≪≫ whiskerRightIso P.unitIso _ ≪≫ λ_ _
  have : Simple (vectorObj q 2) := Simple.of_iso eX.symm
  -- the column with two cells gives the unit object
  obtain ⟨det⟩ := hP.det
  have hc2 : lc.c 2 = Alc.colLabel 2 l (by omega) le_rfl := Alc.colChain_c 2 l _ _ le_rfl
  let eU : P.T 2 (lc.c 2) ≅ 𝟙_ (Ver q 2).1 := eqToIso (by rw [hc2]) ≪≫ det
  have : Simple (𝟙_ (Ver q 2).1) := Simple.of_iso eU.symm
  have hne : lc.c 2 ≠ lc.h 1 := (lc.h_ne 1 le_rfl (by norm_num)).symm
  have hedgec : Alc.edge 2 l 1 (lc.c 1) (lc.c 2) :=
    (lc.succ 1 le_rfl (by norm_num) _).2 (Or.inl ⟨rfl, by norm_num⟩)
  have hedgeh : Alc.edge 2 l 1 (lc.c 1) (lc.h 1) :=
    (lc.succ 1 le_rfl (by norm_num) _).2 (Or.inr rfl)
  let eXX : P.T 1 (lc.c 1) ⊗ vectorObj q 2 ≅ vectorObj q 2 ⊗ vectorObj q 2 :=
    whiskerRightIso eX _
  let b : Limits.BinaryBicone (𝟙_ (Ver q 2).1) (P.T 2 (lc.h 1)) :=
    { pt := vectorObj q 2 ⊗ vectorObj q 2
      fst := eXX.inv ≫ P.projR (lc.c 1) (lc.c 2) ≫ eU.hom
      snd := eXX.inv ≫ P.projR (lc.c 1) (lc.h 1)
      inl := eU.inv ≫ P.inclR (lc.c 1) (lc.c 2) ≫ eXX.hom
      inr := P.inclR (lc.c 1) (lc.h 1) ≫ eXX.hom
      inl_fst := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc (P.inclR _ _), P.inclR_projR _ _ hedgec, Category.id_comp,
          Iso.inv_hom_id]
      inl_snd := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [(P.orth 2).eq_zero hne (P.inclR _ _ ≫ P.projR _ _), Limits.comp_zero]
      inr_fst := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        rw [← Category.assoc, (P.orth 2).eq_zero hne.symm (P.inclR _ _ ≫ P.projR _ _),
          Limits.zero_comp]
      inr_snd := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc]
        exact P.inclR_projR _ _ hedgeh }
  have hsum : P.projR (lc.c 1) (lc.c 2) ≫ P.inclR (lc.c 1) (lc.c 2) +
      P.projR (lc.c 1) (lc.h 1) ≫ P.inclR (lc.c 1) (lc.h 1) = 𝟙 _ := by
    rw [← P.sum_projR_inclR (lc.c 1)]
    classical
    rw [← Finset.sum_pair hne (f := fun j => P.projR (lc.c 1) j ≫ P.inclR (lc.c 1) j)]
    exact Finset.sum_congr (Finset.ext fun j => by simpa using eq_colChain_two _ j) fun _ _ => rfl
  have htot : b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt := by
    have h := congrArg (fun f => eXX.inv ≫ f ≫ eXX.hom) hsum
    simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc, Category.id_comp,
      Iso.inv_hom_id] at h
    change (eXX.inv ≫ P.projR _ _ ≫ eU.hom) ≫ eU.inv ≫ P.inclR _ _ ≫ eXX.hom +
      (eXX.inv ≫ P.projR _ _) ≫ P.inclR _ _ ≫ eXX.hom = _
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact h
  refine ⟨P.T 2 (lc.h 1), b, hsimple _ _, ⟨Limits.isBinaryBilimitOfTotal b htot⟩, rfl,
    ⟨fun e => ?_⟩, ⟨fun e => ?_⟩, ?_⟩
  · have h0 := (P.orth 2).eq_zero hne.symm (e ≪≫ eU.symm).hom
    exact id_nonzero (P.T 2 (lc.h 1))
      (by rw [← (e ≪≫ eU.symm).hom_inv_id, h0, Limits.zero_comp])
  · refine absurd (hP.level 2 1 (lc.h 1) (lc.c 1) (e ≪≫ eX.symm).hom fun h0 => ?_) (by decide)
    exact id_nonzero (P.T 2 (lc.h 1))
      (by rw [← (e ≪≫ eX.symm).hom_inv_id, h0, Limits.zero_comp])
  intro hl4
  subst hl4
  -- one diagram with three cells
  have hmem : ∀ μ : Alc 2 4 3, (1, 0) ∈ μ.1.1 ∧ (0, 1) ∈ μ.1.1 := by
    intro μ
    have hcard : μ.1.1.cells.card = 3 := μ.1.2.1
    constructor
    · by_contra h
      refine h (μ.mem_of_mem (c := 0) (by_contra fun h2 => ?_))
      have hsub : μ.1.1.cells ⊆ {(0, 0), (0, 1)} := fun x hx => by
        have hx' := (YoungDiagram.mem_cells _).1 hx
        rcases x with ⟨i, j⟩
        have hi : i = 0 := by
          by_contra hi
          exact h (μ.1.1.up_left_mem (Nat.one_le_iff_ne_zero.2 hi) (Nat.zero_le _) hx')
        have hj : j < 2 := by
          by_contra hj
          exact h2 (μ.1.1.up_left_mem (Nat.zero_le i) (by omega) hx')
        subst hi
        interval_cases j <;> simp
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
    · by_contra h
      have hsub : μ.1.1.cells ⊆ {(0, 0), (1, 0)} := fun x hx => by
        have hx' := (YoungDiagram.mem_cells _).1 hx
        rcases x with ⟨i, j⟩
        have hj : j = 0 := by
          by_contra hj
          exact h (μ.1.1.up_left_mem (Nat.zero_le i) (Nat.one_le_iff_ne_zero.2 hj) hx')
        have hi : i < 2 := μ.fst_lt hx'
        subst hj
        interval_cases i <;> simp
      have := (Finset.card_le_card hsub).trans Finset.card_le_two
      omega
  have hedge3 : ∀ μ : Alc 2 4 3, Alc.edge 2 4 2 (lc.c 2) μ ∧ Alc.edge 2 4 2 (lc.h 1) μ := by
    intro μ
    constructor
    · rw [hc2]
      intro x hx
      obtain ⟨h1, h2⟩ := mem_colDiagram.1 hx
      exact μ.1.1.up_left_mem (by omega) (by omega) (hmem μ).1
    · intro x hx
      have hx' : x ∈ colHook 0 := hx
      rw [mem_colHook] at hx'
      rcases hx' with ⟨h1, h2⟩ | rfl
      · exact μ.1.1.up_left_mem (by omega) (by omega) (hmem μ).2
      · exact (hmem μ).2
  have hsub3 : ∀ μ ν : Alc 2 4 3, μ = ν := by
    have key : ∀ μ : Alc 2 4 3, μ.1.1.cells = {(0, 0), (1, 0), (0, 1)} := by
      intro μ
      symm
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · rw [YoungDiagram.mem_cells]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact μ.1.1.up_left_mem le_rfl (Nat.zero_le _) (hmem μ).2
        · exact (hmem μ).1
        · exact (hmem μ).2
      · rw [show μ.1.1.cells.card = 3 from μ.1.2.1]
        rfl
    exact fun μ ν => Alc.ext (YoungDiagram.ext ((key μ).trans (key ν).symm))
  set ν := Alc.fill 2 4 (by omega) (by omega) 3
  let iso3 : ∀ a, Alc.edge 2 4 2 a ν → (P.T 3 ν ≅ P.T 2 a ⊗ vectorObj q 2) := fun a ha =>
    { hom := P.inclR a ν
      inv := P.projR a ν
      hom_inv_id := P.inclR_projR _ _ ha
      inv_hom_id := by
        rw [← P.sum_projR_inclR a, Fintype.sum_eq_single ν fun j hj => absurd (hsub3 j ν) hj] }
  let e3 : P.T 3 ν ≅ vectorObj q 2 :=
    iso3 _ (hedge3 ν).1 ≪≫ whiskerRightIso eU _ ≪≫ λ_ _
  let eSX : P.T 2 (lc.h 1) ⊗ vectorObj q 2 ≅ vectorObj q 2 := (iso3 _ (hedge3 ν).2).symm ≪≫ e3
  refine ⟨⟨eSX⟩, fun Z hZ => ?_⟩
  suffices key : ∀ m (μ : Alc 2 4 m), Nonempty (P.T m μ ≅ 𝟙_ (Ver q 2).1) ∨
      Nonempty (P.T m μ ≅ vectorObj q 2) ∨ Nonempty (P.T m μ ≅ P.T 2 (lc.h 1)) by
    obtain ⟨m, μ, ⟨e⟩⟩ := hP.exhaust Z hZ
    exact (key m μ).imp (fun ⟨f⟩ => ⟨e ≪≫ f⟩)
      (Or.imp (fun ⟨f⟩ => ⟨e ≪≫ f⟩) fun ⟨f⟩ => ⟨e ≪≫ f⟩)
  intro m
  induction m with
  | zero => exact fun μ => Or.inl ⟨eqToIso (by rw [P.root_unique μ]) ≪≫ P.unitIso⟩
  | succ m ih =>
    intro μ
    have := hsimple (m + 1) μ
    have := hsimple 2 (lc.h 1)
    obtain ⟨μ', hμ'⟩ := Alc.exists_edge 2 4 (by omega) m μ
    have hret : ∀ {W : (Ver q 2).1}, (P.T m μ' ⊗ vectorObj q 2 ≅ W) →
        ∃ (i : P.T (m + 1) μ ⟶ W) (r : W ⟶ P.T (m + 1) μ), i ≫ r = 𝟙 _ := fun {W} w =>
      ⟨P.inclR μ' μ ≫ w.hom, w.inv ≫ P.projR μ' μ, by
        rw [Category.assoc, Iso.hom_inv_id_assoc, P.inclR_projR _ _ hμ']⟩
    rcases ih μ' with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · obtain ⟨i, r, h⟩ := hret (whiskerRightIso e _ ≪≫ λ_ _)
      exact Or.inr (Or.inl (nonempty_iso_of_retract i r h))
    · obtain ⟨i, r, h⟩ := hret (whiskerRightIso e _)
      by_cases h0 : i ≫ b.fst = 0
      · refine Or.inr (Or.inr ?_)
        have h1 : i ≫ b.snd ≠ 0 := fun h1 => id_nonzero (P.T (m + 1) μ) <| by
          rw [← h, ← Category.comp_id i, ← htot, Preadditive.comp_add, ← Category.assoc i b.fst,
            ← Category.assoc i b.snd, h0, h1, Limits.zero_comp, Limits.zero_comp, add_zero,
            Limits.zero_comp]
        have := isIso_of_hom_simple h1
        exact ⟨asIso (i ≫ b.snd)⟩
      · have := isIso_of_hom_simple h0
        exact Or.inl ⟨asIso (i ≫ b.fst)⟩
    · obtain ⟨i, r, h⟩ := hret (whiskerRightIso e _ ≪≫ eSX)
      exact Or.inr (Or.inl (nonempty_iso_of_retract i r h))

end Ver

end VerlindeSL
