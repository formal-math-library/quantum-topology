/-
Glued maps of marked ends carried by homomorphisms and read at the glued words.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphCode.PieceCode
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.GluedEnds

/-!
# Glued maps

A relation that holds along the map of a matrix between two marks is carried by homomorphisms of
the groups and by the inverse matrix to the opposite pair, and it holds at the glued words.

## Main results

* `LowDimensionalTopology.MarkedCode.exists_isMarkOf`: every mark is given by words.
* `LowDimensionalTopology.MarkedCode.IsGluedMap.symm`.
* `LowDimensionalTopology.MarkedCode.HasMarks.rel_of_mem_pairs`.

This file contains auxiliary lemmas only.
-/

open NormalSurfaces.Conjugacy (GenWord)
open DihedralGroup LowDimensionalTopology.AffineGluing LowDimensionalTopology.GraphSystems

namespace LowDimensionalTopology

/-- The coordinates in the image of a marked end. -/
theorem coordVal_map {G K : Type*} [Group G] [Group K] (φ : G →* K) (m : MarkedEnd G)
    (p : ℤ × ℤ) : coordVal (m.map φ) p = φ (coordVal m p) := by
  rcases m with m | m <;> rfl

/-- The coordinates nought give the identity. -/
theorem coordVal_zero {G : Type*} [Group G] (m : MarkedEnd G) : coordVal m (0, 0) = 1 := by
  simpa using (PieceCode.coordVal_zpow m (0, 0) 0).symm

/-- An injective map keeps a mark injective. -/
theorem injective_markedEnd_map {G K : Type*} [Group G] [Group K] {φ : G →* K}
    (hφ : Function.Injective φ) {m : MarkedEnd G} (hm : m.Injective) :
    (m.map φ).Injective := by
  rcases m with m | m <;> exact hφ.comp hm

namespace MarkedCode

/-- **Every mark is given by words.** -/
theorem exists_isMarkOf {P : Presentation} (m : MarkedEnd (listedGroup P)) :
    ∃ w, IsMarkOf P w m := by
  rcases m with m | m
  · obtain ⟨a, ha⟩ := exists_listedVal_eq (m (torusGen 0))
    obtain ⟨b, hb⟩ := exists_listedVal_eq (m (torusGen 1))
    exact ⟨(false, a, b, []), rfl, ha.symm, hb.symm⟩
  · obtain ⟨a, ha⟩ := exists_listedVal_eq (m annulusGen)
    obtain ⟨b, hb⟩ := exists_listedVal_eq (m (1, sr 0))
    obtain ⟨d, hd⟩ := exists_listedVal_eq (m (1, sr 1))
    exact ⟨(true, a, b, d), rfl, ha.symm, hb.symm, hd.symm⟩

variable {P Q P' Q' : Presentation}

/-- A map that keeps the words keeps the words of a mark. -/
theorem IsMarkOf.map {w : EndWords} {m : MarkedEnd (listedGroup P)} (h : IsMarkOf P w m)
    {φ : listedGroup P →* listedGroup P'} (hφ : ∀ v, φ (listedVal P v) = listedVal P' v) :
    IsMarkOf P' w (m.map φ) := by
  rcases m with m | m
  · exact ⟨h.1, by simp [h.2.1, hφ], by simp [h.2.2, hφ]⟩
  · exact ⟨h.1, by simp [h.2.1, hφ], by simp [h.2.2.1, hφ], by simp [h.2.2.2, hφ]⟩

/-- The kind of a marked end is in its words. -/
theorem IsMarkOf.fst_eq {w : EndWords} {m : MarkedEnd (listedGroup P)} (h : IsMarkOf P w m) :
    w.1 = m.isRight := by
  cases m with
  | inl m =>
    obtain ⟨h1, -⟩ := h
    rw [Sum.isRight_inl, h1]
  | inr m =>
    obtain ⟨h1, -⟩ := h
    rw [Sum.isRight_inr, h1]

variable {g : Constants} {m : MarkedEnd (listedGroup P)} {m' : MarkedEnd (listedGroup Q)}
  {R : listedGroup P → listedGroup Q → Prop}

/-- The ends of a glued map are of one kind. -/
theorem IsGluedMap.isRight_eq (h : IsGluedMap g m m' R) : m.isRight = m'.isRight := by
  rcases m with m | m <;> rcases m' with m' | m' <;>
    simp only [IsGluedMap, Sum.isRight_inl, Sum.isRight_inr] at h ⊢

/-- A glued map is carried by homomorphisms that carry the relation. -/
theorem IsGluedMap.map (h : IsGluedMap g m m' R) (φ : listedGroup P →* listedGroup P')
    (φ' : listedGroup Q →* listedGroup Q') {R' : listedGroup P' → listedGroup Q' → Prop}
    (hR : ∀ a b, R a b → R' (φ a) (φ' b)) : IsGluedMap g (m.map φ) (m'.map φ') R' := by
  rcases m with m | m <;> rcases m' with m' | m' <;>
    first | exact h.elim | exact fun y => hR _ _ (h y)

/-- **The opposite pair is glued by the inverse matrix.** -/
theorem IsGluedMap.symm (h : IsGluedMap g m m' R) (hdet : IsUnit (const g).det)
    (hoff : m.isRight → g.1.2 = 0 ∧ g.2.1 = 0) :
    IsGluedMap (constantsInv g) m' m fun b a => R a b := by
  obtain ⟨hinv, -, hdet', hoff'⟩ := const_mul_constantsInv hdet
  rcases m with m | m <;> rcases m' with m' | m'
  · intro y
    have hy := h (torusMap (const (constantsInv g)) y)
    rw [show torusMap (const g) (torusMap (const (constantsInv g)) y) = y by
      rw [← MonoidHom.comp_apply, ← torusMap_mul, hinv, torusMap_one]; rfl] at hy
    exact hy
  · exact h.elim
  · exact h.elim
  · intro y
    obtain ⟨s, t, -, hM⟩ := exists_signMatrix hdet (hoff rfl)
    obtain ⟨s', t', -, hM'⟩ := exists_signMatrix hdet' (hoff' (hoff rfl))
    have hy := h (annulusMatrixMap (const (constantsInv g)) y)
    rw [show annulusMatrixMap (const g) (annulusMatrixMap (const (constantsInv g)) y) = y by
      rw [← MonoidHom.comp_apply, ← isEndModel_annulus.map_matrix_mul ⟨s, t, hM⟩ ⟨s', t', hM'⟩,
        hinv, show (1 : Matrix (Fin 2) (Fin 2) ℤ) = signMatrix 1 1 by
          simp [signMatrix, Matrix.one_fin_two], annulusMatrixMap_signMatrix, annulusMap_one]
      rfl] at hy
    exact hy

variable {c : MarkedCode} {m : ∀ e : ℕ × ℕ, MarkedEnd (listedGroup (c.toGraphCode.vertex e.1))}

/-- **A glued map holds at the glued words.** -/
theorem HasMarks.rel_of_mem_pairs (hm : HasMarks c m) {d : MarkedGlue} (ht : c.glueTest d = true)
    {R : listedGroup (c.toGraphCode.vertex d.1.1.1) →
      listedGroup (c.toGraphCode.vertex d.1.2.1) → Prop}
    (h : IsGluedMap d.2 (m d.1.1) (m d.1.2) R) {q : GenWord × GenWord} (hq : q ∈ c.pairs d) :
    R (listedVal _ q.1) (listedVal _ q.2) := by
  obtain ⟨A, _, f, f', S, hf, -, -, hpairs, -, hrange, hmap⟩ := hm.exists_model ht
  obtain ⟨x, -, hx, hx'⟩ := hpairs q hq
  have h0 := hmap (fun a b => ∃ z, f z = a ∧ f' z = b) fun z => ⟨z, rfl, rfl⟩
  have hx0 : f x ∈ (m d.1.1).range := hrange ▸ ⟨x, rfl⟩
  rw [← hx, ← hx']
  revert h h0 hx0
  generalize m d.1.1 = a, m d.1.2 = b
  intro h h0 hx0
  rcases a with a | a <;> rcases b with b | b <;> first | exact h.elim | skip
  all_goals
    obtain ⟨y, hy⟩ := hx0
    obtain ⟨z, hz, hz'⟩ := h0 y
    rw [hy] at hz
    obtain rfl := hf hz
    rw [← hy, hz']
    exact h y

/-- **The first words of a glued pair generate the first end.** -/
theorem HasMarks.closure_pairs (hm : HasMarks c m) {d : MarkedGlue} (ht : c.glueTest d = true) :
    Subgroup.closure {a | ∃ q ∈ c.pairs d, a = listedVal _ q.1} = (m d.1.1).range := by
  obtain ⟨A, _, f, f', S, -, -, hS, hpairs, hgens, hrange, -⟩ := hm.exists_model ht
  rw [← hrange, MonoidHom.range_eq_map, ← hS, MonoidHom.map_closure]
  congr 1
  ext a
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨x, hxS, hx, -⟩ := hpairs q hq
    exact ⟨x, hxS, hx⟩
  · rintro ⟨x, hxS, rfl⟩
    obtain ⟨q, hq, hx, -⟩ := hgens x hxS
    exact ⟨q, hq, hx⟩

end MarkedCode

end LowDimensionalTopology
