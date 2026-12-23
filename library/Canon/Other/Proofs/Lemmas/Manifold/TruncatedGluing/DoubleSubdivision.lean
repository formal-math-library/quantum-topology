import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Barycentric
import Canon.Other.Proofs.Manifold.Triangulation.Singular
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Order.Preorder.Chain

/-!
# The second barycentric subdivision of a gluing is an ordered simplicial complex

The vertices of the second subdivision are the cells of the first: a non-empty set `S` of labels
with a class of flags under the moves with numbers outside `S`. A tetrahedron of the second
subdivision is fixed by its four vertices, and so are its faces, so the second subdivision is the
complex of the chains of cells, ordered by the labels. For a signed gluing it is an oriented
singular 3-manifold.

## Main definitions

* `Canon.TetrahedralGluing.LabelCell`: the cells of the subdivision.
* `Canon.TetrahedralGluing.doubleSubdivision`: the oriented singular manifold of their chains.
* `Canon.TetrahedralGluing.doubleSubdivisionEquiv`: its tetrahedra are the flags of the
  subdivision.
-/

noncomputable section

open Finset
open Equiv (Perm swap)

namespace Canon

namespace TetrahedralGluing

variable (T : TetrahedralGluing)

/-- A cell of the barycentric subdivision: a non-empty set of labels with a class of flags under
the moves with the other numbers. -/
def LabelCell : Type := Σ S : {S : Finset (Fin 4) // S.Nonempty}, T.Cell S.1ᶜ

instance : DecidableEq T.LabelCell := Classical.decEq _

/-- The cell of the tetrahedron `x` at the levels in `S`. -/
def labelCell (S : Finset (Fin 4)) (hS : S.Nonempty) (x : T.Flag) : T.LabelCell :=
  ⟨⟨S, hS⟩, T.cell Sᶜ x⟩

instance : Finite T.LabelCell :=
  Finite.of_surjective
    (fun p : {S : Finset (Fin 4) // S.Nonempty} × T.Flag => T.labelCell p.1.1 p.1.2 p.2)
    fun a => by
      obtain ⟨S, q⟩ := a
      induction q using Quot.ind with
      | mk x => exact ⟨(S, x), rfl⟩

variable {T}

/-- The levels of a cell. -/
def LabelCell.levels (a : T.LabelCell) : Finset (Fin 4) := a.1.1

theorem LabelCell.levels_nonempty (a : T.LabelCell) : a.levels.Nonempty := a.1.2

theorem exists_cell_eq (a : T.LabelCell) : ∃ x, T.labelCell a.levels a.levels_nonempty x = a := by
  obtain ⟨S, q⟩ := a
  induction q using Quot.ind with
  | mk x => exact ⟨x, rfl⟩

theorem cell_congr {S R : Finset (Fin 4)} {hS : S.Nonempty} {hR : R.Nonempty} {x : T.Flag}
    (h : S = R) : T.labelCell S hS x = T.labelCell R hR x := by
  subst h
  rfl

theorem eqvGen_of_cell_eq {S : Finset (Fin 4)} {hS : S.Nonempty} {x y : T.Flag}
    (h : T.labelCell S hS x = T.labelCell S hS y) : Relation.EqvGen (T.CellRel Sᶜ) x y :=
  Quot.eqvGen_exact (eq_of_heq (Sigma.mk.inj h).2)

theorem cell_eq_of_eqvGen {S : Finset (Fin 4)} {hS : S.Nonempty} {x y : T.Flag}
    (h : Relation.EqvGen (T.CellRel Sᶜ) x y) : T.labelCell S hS x = T.labelCell S hS y :=
  congrArg (Sigma.mk _) (Quot.eqvGen_sound h)

theorem cell_eq_mono {S R : Finset (Fin 4)} {hS : S.Nonempty} {hR : R.Nonempty} {x y : T.Flag}
    (hSR : S ⊆ R) (h : T.labelCell R hR x = T.labelCell R hR y) :
    T.labelCell S hS x = T.labelCell S hS y :=
  cell_eq_of_eqvGen <| (eqvGen_of_cell_eq h).mono fun _ _ ⟨i, hi, e⟩ =>
    ⟨i, compl_subset_compl.2 hSR hi, e⟩

theorem eq_of_cell_univ_eq {hS : (univ : Finset (Fin 4)).Nonempty} {x y : T.Flag}
    (h : T.labelCell univ hS x = T.labelCell univ hS y) : x = y := by
  have h' := eqvGen_of_cell_eq h
  clear h
  induction h' with
  | rel _ _ h => obtain ⟨i, hi, -⟩ := h; exact absurd (mem_univ i) (mem_compl.1 hi)
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

instance : LE T.LabelCell where
  le a b := a.levels ⊆ b.levels ∧
    ∃ x, T.labelCell b.levels b.levels_nonempty x = b ∧ T.labelCell a.levels a.levels_nonempty x = a

/-- A cell below another contains every tetrahedron of that one. -/
theorem cell_eq_of_le {a b : T.LabelCell} (h : a ≤ b) {x : T.Flag}
    (hx : T.labelCell b.levels b.levels_nonempty x = b) :
    T.labelCell a.levels a.levels_nonempty x = a := by
  obtain ⟨hs, y, hy, hya⟩ := h
  exact (cell_eq_mono hs (hx.trans hy.symm)).trans hya

instance : PartialOrder T.LabelCell where
  le_refl a := by
    obtain ⟨x, hx⟩ := exists_cell_eq a
    exact ⟨Subset.rfl, x, hx, hx⟩
  le_trans a b c hab hbc := by
    obtain ⟨hs, y, hy, hyb⟩ := hbc
    exact ⟨hab.1.trans hs, y, hy, cell_eq_of_le hab hyb⟩
  le_antisymm a b hab hba := by
    obtain ⟨x, hx⟩ := exists_cell_eq b
    exact ((cell_eq_of_le hab hx).symm.trans
      (cell_congr (Subset.antisymm hab.1 hba.1))).trans hx

theorem levels_ssubset_of_lt {a b : T.LabelCell} (h : a < b) : a.levels ⊂ b.levels :=
  h.le.1.ssubset_of_ne fun e => h.ne <| by
    obtain ⟨x, hx⟩ := exists_cell_eq b
    exact ((cell_eq_of_le h.le hx).symm.trans (cell_congr e)).trans hx

variable (T)

/-- The cell at the first `d + 1` levels in the order `F.2` of the tetrahedron `F.1`. -/
def flagVertex (F : T.barycentric.Flag) (d : Fin 4) : T.LabelCell :=
  T.labelCell ((Iic d).map F.2.toEmbedding) (by simp) F.1

theorem levels_flagVertex (F : T.barycentric.Flag) (d : Fin 4) :
    (T.flagVertex F d).levels = (Iic d).map F.2.toEmbedding :=
  rfl

theorem card_levels_flagVertex (F : T.barycentric.Flag) (d : Fin 4) :
    (T.flagVertex F d).levels.card = d + 1 := by
  simp [levels_flagVertex]

theorem flagVertex_injective (F : T.barycentric.Flag) : Function.Injective (T.flagVertex F) := by
  intro d e h
  have := congrArg (fun a : T.LabelCell => a.levels.card) h
  simp only [card_levels_flagVertex] at this
  exact Fin.ext (by omega)

theorem flagVertex_le (F : T.barycentric.Flag) {d e : Fin 4} (h : d ≤ e) :
    T.flagVertex F d ≤ T.flagVertex F e :=
  ⟨map_subset_map.2 (Iic_subset_Iic.2 h), F.1, rfl, rfl⟩

theorem flagVertex_lt (F : T.barycentric.Flag) {d e : Fin 4} (h : d < e) :
    T.flagVertex F d < T.flagVertex F e :=
  (T.flagVertex_le F h.le).lt_of_ne fun he => h.ne (T.flagVertex_injective F he)

theorem isChain_range_flagVertex (F : T.barycentric.Flag) :
    IsChain (· ≤ ·) (Set.range (T.flagVertex F)) := by
  rintro _ ⟨d, rfl⟩ _ ⟨e, rfl⟩ -
  exact (le_total d e).imp (T.flagVertex_le F) (T.flagVertex_le F)

variable {T}

/-- A nested family of sets of levels is a family of beginnings of one order. -/
theorem exists_perm_of_nested (A : Finset (Finset (Fin 4)))
    (hA : ∀ s ∈ A, ∀ t ∈ A, s ⊆ t ∨ t ⊆ s) :
    ∃ π : Perm (Fin 4), ∀ s ∈ A, s.Nonempty → ∃ d, s = (Iic d).map π.toEmbedding := by
  set key : Fin 4 → ℕ := fun i => (A.filter fun s => i ∉ s).card with hkey
  refine ⟨Tuple.sort key, fun s hs hne => ?_⟩
  set π := Tuple.sort key
  have hlt : ∀ i ∈ s, ∀ j ∉ s, key i < key j := by
    intro i hi j hj
    refine card_lt_card ((ssubset_iff_of_subset fun t ht => ?_).2
      ⟨s, mem_filter.2 ⟨hs, hj⟩, fun h => (mem_filter.1 h).2 hi⟩)
    obtain ⟨ht, hit⟩ := mem_filter.1 ht
    refine mem_filter.2 ⟨ht, fun hjt => ?_⟩
    rcases hA s hs t ht with h | h
    · exact hit (h hi)
    · exact hj (h hjt)
  have hne' : (univ.filter fun d => π d ∈ s).Nonempty := by
    obtain ⟨i, hi⟩ := hne
    exact ⟨π.symm i, by simp [hi]⟩
  refine ⟨(univ.filter fun d => π d ∈ s).max' hne', Finset.ext fun i => ?_⟩
  rw [mem_map_equiv, mem_Iic]
  refine ⟨fun hi => le_max' _ (π.symm i) (by simp [hi]), fun h => ?_⟩
  by_contra hi
  have hmax := (mem_filter.1 (max'_mem _ hne')).2
  have := hlt _ hmax i hi
  have hmono : key (π (π.symm i)) ≤ key (π ((univ.filter fun d => π d ∈ s).max' hne')) :=
    Tuple.monotone_sort key h
  rw [Equiv.apply_symm_apply] at hmono
  omega

/-- Every chain of cells lies on one tetrahedron with an order of its levels. -/
theorem exists_flagVertex_of_isChain {C : Finset T.LabelCell} (hne : C.Nonempty)
    (hC : IsChain (· ≤ ·) (C : Set T.LabelCell)) :
    ∃ F, ∀ a ∈ C, ∃ d, T.flagVertex F d = a := by
  obtain ⟨m, hm, hmax⟩ := C.exists_max_image (fun a => a.levels.card) hne
  have hle : ∀ a ∈ C, a ≤ m := fun a ha => by
    rcases hC.total ha hm with h | h
    · exact h
    · rcases h.eq_or_lt with rfl | h
      · exact le_rfl
      · exact absurd (hmax a ha) (not_le.2 (card_lt_card (levels_ssubset_of_lt h)))
  obtain ⟨x, hx⟩ := exists_cell_eq m
  obtain ⟨π, hπ⟩ := exists_perm_of_nested (C.image LabelCell.levels) fun s hs t ht => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
    obtain ⟨b, hb, rfl⟩ := mem_image.1 ht
    exact (hC.total ha hb).imp (fun h => h.1) fun h => h.1
  refine ⟨(x, π), fun a ha => ?_⟩
  obtain ⟨d, hd⟩ := hπ _ (mem_image_of_mem _ ha) a.levels_nonempty
  exact ⟨d, (cell_congr hd.symm).trans (cell_eq_of_le (hle a ha) hx)⟩

variable (T)

/-- The chains of cells, ordered by inclusion of the levels. -/
def chainComplex : OrderedSimplicialComplex T.LabelCell where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (s : Set T.LabelCell)}
  isRelLowerSet_faces {s} hs :=
    ⟨hs.1, fun t hts ht => ⟨ht, hs.2.mono (coe_subset.2 hts)⟩⟩
  singleton_mem v := ⟨singleton_nonempty v, by simp⟩
  rel v w := v < w
  mem_of_rel {v w} h := ⟨insert_nonempty _ _, by
    rw [coe_insert, coe_singleton]
    exact IsChain.pair h.le⟩
  rel_irrefl v := lt_irrefl v
  rel_trans := fun _ _ _ _ _ _ _ => lt_trans
  rel_or_rel {_} hs v hv w hw hne :=
    (hs.2.total hv hw).imp (fun h => h.lt_of_ne hne) fun h => h.lt_of_ne hne.symm

theorem mem_faces_of_subset_flagVertices {s : Finset T.LabelCell} (hne : s.Nonempty)
    (F : T.barycentric.Flag) (h : ∀ a ∈ s, ∃ d, T.flagVertex F d = a) : s ∈ T.chainComplex.faces :=
  ⟨hne, (T.isChain_range_flagVertex F).mono fun a ha => h a ha⟩

/-- The tetrahedron of the chain complex on a tetrahedron with an order of its levels. -/
def simplex (F : T.barycentric.Flag) : T.chainComplex.Simplex 3 :=
  ⟨T.flagVertex F, fun _ _ h => T.flagVertex_lt F h,
    T.mem_faces_of_subset_flagVertices (univ_nonempty.image _) F fun a ha => by simpa using ha⟩

/-- The number of levels of a vertex of a tetrahedron of the chain complex. -/
theorem card_levels_simplex (t : T.chainComplex.Simplex 3) (d : Fin 4) :
    (t.1 d).levels.card = d + 1 := by
  have hlt : ∀ i j : Fin 4, i < j → (t.1 i).levels.card < (t.1 j).levels.card := fun i j h =>
    card_lt_card (levels_ssubset_of_lt (t.2.1 i j h))
  have h0 := (t.1 0).levels_nonempty.card_pos
  have h1 := hlt 0 1 (by decide)
  have h2 := hlt 1 2 (by decide)
  have h3 := hlt 2 3 (by decide)
  have h4 : (t.1 3).levels.card ≤ 4 := (card_le_univ _).trans (by simp)
  fin_cases d <;> simp <;> omega

theorem exists_simplex_eq (t : T.chainComplex.Simplex 3) : ∃ F, T.simplex F = t := by
  obtain ⟨F, hF⟩ := exists_flagVertex_of_isChain (C := univ.image t.1)
    (univ_nonempty.image _) t.2.2.2
  refine ⟨F, Subtype.ext (funext fun d => ?_)⟩
  obtain ⟨e, he⟩ := hF _ (mem_image_of_mem _ (mem_univ d))
  have := congrArg (fun a : T.LabelCell => a.levels.card) he
  rw [card_levels_flagVertex, card_levels_simplex] at this
  rw [show d = e from Fin.ext (by omega)] at he ⊢
  exact he

/-- An order of the levels is fixed by its beginnings. -/
theorem perm_eq_one_of_le : ∀ σ : Perm (Fin 4), (∀ a, σ a ≤ a) → σ = 1 := by
  decide

theorem inv_mul_le_of_map_Iic_eq {π ρ : Perm (Fin 4)} {e : Fin 4}
    (h : (Iic e).map ρ.toEmbedding = (Iic e).map π.toEmbedding) :
    ∀ a ≤ e, (π⁻¹ * ρ) a ≤ e := fun a ha => by
  have : ρ a ∈ (Iic e).map π.toEmbedding := h ▸ mem_map_of_mem _ (mem_Iic.2 ha)
  simpa [mem_map_equiv] using this

theorem simplex_injective : Function.Injective T.simplex := by
  rintro ⟨x, π⟩ ⟨y, ρ⟩ h
  have hv : ∀ d, T.flagVertex (x, π) d = T.flagVertex (y, ρ) d := congrFun (Subtype.ext_iff.1 h)
  obtain rfl : π = ρ := inv_mul_eq_one.1 <| perm_eq_one_of_le _ fun a =>
    inv_mul_le_of_map_Iic_eq (congrArg LabelCell.levels (hv a)).symm a le_rfl
  have h3 := hv 3
  have hu : (Iic (3 : Fin 4)).map π.toEmbedding = univ :=
    eq_univ_of_card _ (by rw [card_map, Fin.card_Iic, Fintype.card_fin]; rfl)
  exact Prod.ext (eq_of_cell_univ_eq (hS := univ_nonempty)
    ((cell_congr hu.symm).trans (h3.trans (cell_congr hu)))) rfl

/-- The tetrahedra of the chain complex are the tetrahedra with an order of their levels. -/
def doubleSubdivisionEquiv : T.barycentric.Flag ≃ T.chainComplex.Simplex 3 :=
  Equiv.ofBijective T.simplex ⟨T.simplex_injective, T.exists_simplex_eq⟩

theorem move_barycentric_last (F : T.barycentric.Flag) :
    T.barycentric.move (Fin.last 3) F = (T.move (F.2 (Fin.last 3)) F.1, F.2) :=
  (T.barycentric.move_three F).trans (Prod.ext rfl (one_mul _))

theorem move_barycentric_castSucc (F : T.barycentric.Flag) (i : Fin 3) :
    T.barycentric.move i.castSucc F = (F.1, F.2 * swap i.castSucc i.succ) := by
  rw [T.barycentric.move_of_ne i.castSucc_lt_last.ne, Fin.coeSucc_eq_succ]

theorem map_swap_Iic (i : Fin 3) {e : Fin 4} (h : e ≠ i.castSucc) :
    (Iic e).map (swap i.castSucc i.succ).toEmbedding = Iic e := by
  revert i e
  decide

theorem flagVertex_move_of_ne (F : T.barycentric.Flag) {d e : Fin 4} (h : e ≠ d) :
    T.flagVertex (T.barycentric.move d F) e = T.flagVertex F e := by
  induction d using Fin.lastCases with
  | last =>
    rw [move_barycentric_last]
    refine cell_eq_of_eqvGen (.rel _ _ ⟨F.2 (Fin.last 3), mem_compl.2 ?_, (T.move_move _ _).symm⟩)
    simpa [mem_map_equiv] using (Fin.lt_last_iff_ne_last.2 h).not_ge
  | cast i =>
    rw [move_barycentric_castSucc]
    refine cell_congr ?_
    rw [show (F.2 * swap i.castSucc i.succ).toEmbedding =
      (swap i.castSucc i.succ).toEmbedding.trans F.2.toEmbedding from rfl, ← map_map,
      map_swap_Iic i h]

theorem flagVertex_move_ne (F : T.barycentric.Flag) (d : Fin 4) :
    T.flagVertex (T.barycentric.move d F) d ≠ T.flagVertex F d := by
  intro h
  induction d using Fin.lastCases with
  | last =>
    rw [move_barycentric_last] at h
    have hu : (Iic (Fin.last 3)).map F.2.toEmbedding = univ :=
      eq_univ_of_card _ (by rw [card_map, Fin.card_Iic, Fintype.card_fin]; rfl)
    exact T.move_ne _ _ (eq_of_cell_univ_eq (hS := univ_nonempty)
      ((cell_congr hu.symm).trans (h.trans (cell_congr hu))))
  | cast i =>
    rw [move_barycentric_castSucc] at h
    have := inv_mul_le_of_map_Iic_eq (π := F.2) (ρ := F.2 * swap i.castSucc i.succ)
      (congrArg LabelCell.levels h) i.castSucc le_rfl
    rw [inv_mul_cancel_left, Equiv.swap_apply_left] at this
    exact absurd this (not_le.2 i.castSucc_lt_succ)

theorem perm_of_stable_but_one : ∀ (d : Fin 4) (σ : Perm (Fin 4)),
    (∀ e, e ≠ d → ∀ a ≤ e, σ a ≤ e) →
      σ = 1 ∨ ∃ i : Fin 3, i.castSucc = d ∧ σ = swap i.castSucc i.succ := by
  decide

theorem eq_or_eq_move {F F' : T.barycentric.Flag} {d : Fin 4}
    (h : ∀ e, e ≠ d → T.flagVertex F' e = T.flagVertex F e) : F' = F ∨
      F' = T.barycentric.move d F := by
  obtain ⟨x, π⟩ := F
  obtain ⟨y, ρ⟩ := F'
  have hσ := perm_of_stable_but_one d (π⁻¹ * ρ) fun e he =>
    inv_mul_le_of_map_Iic_eq (congrArg LabelCell.levels (h e he))
  induction d using Fin.lastCases with
  | cast i =>
    have hu : ∀ p : Perm (Fin 4), (Iic (Fin.last 3)).map p.toEmbedding = univ := fun p =>
      eq_univ_of_card _ (by rw [card_map, Fin.card_Iic, Fintype.card_fin]; rfl)
    obtain rfl : y = x := eq_of_cell_univ_eq (hS := univ_nonempty)
      ((cell_congr (hu ρ).symm).trans ((h _ i.castSucc_lt_last.ne').trans (cell_congr (hu π))))
    rcases hσ with hσ | ⟨j, hj, hσ⟩
    · exact .inl (by rw [← inv_mul_eq_one.1 hσ])
    · obtain rfl := Fin.castSucc_injective 3 hj
      exact .inr (by rw [move_barycentric_castSucc, ← hσ, mul_inv_cancel_left])
  | last =>
    rcases hσ with hσ | ⟨j, hj, -⟩
    · obtain rfl : π = ρ := inv_mul_eq_one.1 hσ
      have h2 := h 2 (by decide)
      have hS : (Iic (2 : Fin 4)).map π.toEmbedding = univ.erase (π (Fin.last 3)) := by
        rw [← Equiv.coe_toEmbedding π, ← map_univ_equiv π, ← map_erase]
        rfl
      have hmem : ∀ a b, Relation.EqvGen (T.CellRel ((Iic (2 : Fin 4)).map π.toEmbedding)ᶜ) a b →
          b = a ∨ b = T.move (π (Fin.last 3)) a := by
        intro a b hab
        induction hab with
        | rel a b hab =>
          obtain ⟨i, hi, rfl⟩ := hab
          rw [hS, mem_compl, mem_erase] at hi
          exact .inr (by rw [show i = π (Fin.last 3) by simpa using hi])
        | refl a => exact .inl rfl
        | symm a b _ ih =>
          rcases ih with rfl | rfl
          · exact .inl rfl
          · exact .inr (T.move_move _ _).symm
        | trans a b c _ _ ih ih' =>
          rcases ih with rfl | rfl <;> rcases ih' with rfl | rfl
          · exact .inl rfl
          · exact .inr rfl
          · exact .inr rfl
          · exact .inl (T.move_move _ _)
      rcases hmem x y (eqvGen_of_cell_eq h2.symm) with rfl | rfl
      · exact .inl rfl
      · exact .inr (T.move_barycentric_last (x, π)).symm
    · exact absurd hj j.castSucc_lt_last.ne

theorem exists_flagVertices {s : Finset T.LabelCell} (hs : s ∈ T.chainComplex.faces) :
    ∃ F : T.barycentric.Flag, ∃ D : Finset (Fin 4), s = D.image (T.flagVertex F) := by
  obtain ⟨F, hF⟩ := exists_flagVertex_of_isChain hs.1 hs.2
  refine ⟨F, univ.filter fun d => T.flagVertex F d ∈ s, Finset.ext fun a => ?_⟩
  simp only [mem_image, mem_filter, mem_univ, true_and]
  exact ⟨fun ha => by obtain ⟨d, rfl⟩ := hF a ha; exact ⟨d, ha, rfl⟩,
    fun ⟨d, hd, e⟩ => e ▸ hd⟩

/-- Two flags with a common vertex have it at the same position. -/
theorem eq_of_flagVertex_eq {F F' : T.barycentric.Flag} {d e : Fin 4}
    (h : T.flagVertex F d = T.flagVertex F' e) : d = e := by
  have := congrArg (fun a : T.LabelCell => a.levels.card) h
  simp only [card_levels_flagVertex] at this
  exact Fin.ext (by omega)

theorem exists_flagVertices_of_mem_link {F : T.barycentric.Flag} {D : Finset (Fin 4)}
    {v : T.LabelCell}
    (hv : v ∈ SimplicialComplex.linkVertices T.chainComplex.toAbstractSimplicialComplex
      (D.image (T.flagVertex F))) :
    ∃ F' p, p ∉ D ∧ T.flagVertex F' p = v ∧ ∀ e ∈ D, T.flagVertex F' e = T.flagVertex F e := by
  obtain ⟨hv, hf⟩ := hv
  obtain ⟨F', hF'⟩ := exists_flagVertex_of_isChain hf.1 hf.2
  have hD : ∀ e ∈ D, T.flagVertex F' e = T.flagVertex F e := fun e he => by
    obtain ⟨e', he'⟩ := hF' _ (mem_insert_of_mem (mem_image_of_mem _ he))
    rwa [T.eq_of_flagVertex_eq he'] at he'
  obtain ⟨p, rfl⟩ := hF' v (mem_insert_self _ _)
  exact ⟨F', p, fun hp => hv (mem_image.2 ⟨p, hp, (hD p hp).symm⟩), rfl, hD⟩

theorem flagVertex_mem_link {F : T.barycentric.Flag} {D : Finset (Fin 4)} {F' : T.barycentric.Flag}
    {p : Fin 4} (hD : ∀ e ∈ D, T.flagVertex F' e = T.flagVertex F e) (hp : p ∉ D) :
    T.flagVertex F' p ∈ SimplicialComplex.linkVertices T.chainComplex.toAbstractSimplicialComplex
      (D.image (T.flagVertex F)) := by
  refine ⟨fun h => ?_, T.mem_faces_of_subset_flagVertices (insert_nonempty _ _) F' fun a ha => ?_⟩
  · obtain ⟨e, he, hev⟩ := mem_image.1 h
    exact hp (T.eq_of_flagVertex_eq hev ▸ he)
  · rcases mem_insert.1 ha with rfl | ha
    · exact ⟨p, rfl⟩
    · obtain ⟨e, he, rfl⟩ := mem_image.1 ha
      exact ⟨e, hD e he⟩

theorem linkVertices_triangle (F : T.barycentric.Flag) (d : Fin 4) :
    SimplicialComplex.linkVertices T.chainComplex.toAbstractSimplicialComplex
      ((univ.erase d).image (T.flagVertex F)) = {T.flagVertex F d,
        T.flagVertex (T.barycentric.move d F) d} := by
  ext v
  constructor
  · intro hv
    obtain ⟨F', p, hp, rfl, hD⟩ := T.exists_flagVertices_of_mem_link hv
    obtain rfl : p = d := by simpa using hp
    rcases T.eq_or_eq_move (fun e he => hD e (by simpa using he)) with rfl | rfl
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rintro (rfl | rfl)
    · exact T.flagVertex_mem_link (fun _ _ => rfl) (notMem_erase _ _)
    · exact T.flagVertex_mem_link (fun e he => T.flagVertex_move_of_ne F (ne_of_mem_erase he))
        (notMem_erase _ _)

theorem ncard_linkVertices_triangle {s : Finset T.LabelCell} (hs : s ∈ T.chainComplex.faces)
    (h3 : s.card = 3) :
    (SimplicialComplex.linkVertices T.chainComplex.toAbstractSimplicialComplex s).ncard = 2 := by
  obtain ⟨F, D, rfl⟩ := T.exists_flagVertices hs
  rw [card_image_of_injective _ (T.flagVertex_injective F)] at h3
  obtain ⟨d, hd⟩ := card_eq_one.1
    (show Dᶜ.card = 1 by rw [card_compl, h3, Fintype.card_fin])
  rw [show D = univ.erase d by rw [← compl_compl D, hd]; ext a; simp, linkVertices_triangle,
    Set.ncard_pair (T.flagVertex_move_ne F d).symm]

theorem ncard_neighborSet {s : Finset T.LabelCell} (hs : s.card = 2)
    (v : SimplicialComplex.linkVertices T.chainComplex.toAbstractSimplicialComplex s) :
    ((SimplicialComplex.linkGraph T.chainComplex.toAbstractSimplicialComplex s).neighborSet
      v).ncard = 2 := by
  rw [← T.ncard_linkVertices_triangle v.2.2 (by rw [card_insert_of_notMem v.2.1, hs]),
    ← Set.ncard_image_of_injective _ Subtype.val_injective]
  congr 1
  ext w
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨hne, h⟩ := hw
    refine ⟨fun hm => ?_, ?_⟩
    · rcases mem_insert.1 hm with e | hm
      · exact hne (Subtype.ext e.symm)
      · exact w.2.1 hm
    · rcases h with h | h
      · rwa [Finset.insert_comm]
      · exact h
  · rintro ⟨hw, hwf⟩
    have hsw : insert w s ∈ T.chainComplex.faces :=
      ⟨insert_nonempty _ _, hwf.2.mono (coe_subset.2 (insert_subset_insert _ (subset_insert _ _)))⟩
    refine ⟨⟨w, fun h => hw (mem_insert_of_mem h), hsw⟩, ⟨fun e => hw ?_, .inr hwf⟩, rfl⟩
    rw [show w = v.1 from (congrArg Subtype.val e).symm]
    exact mem_insert_self _ _

/-- An order other than the given one has a descent, and undoing it lowers this weight. -/
theorem exists_descent : ∀ σ : Perm (Fin 4), σ = 1 ∨ ∃ i : Fin 3, σ i.succ < σ i.castSucc ∧
    ∑ a : Fin 4, (3 - (a : ℕ)) * (σ * swap i.castSucc i.succ) a <
      ∑ a : Fin 4, (3 - (a : ℕ)) * σ a := by
  decide

theorem swap_apply_le : ∀ (i : Fin 3) (d a : Fin 4), d ≠ i.castSucc → a ≤ d →
    swap i.castSucc i.succ a ≤ d := by
  decide

theorem le_of_apply_le (σ : Perm (Fin 4)) (d a : Fin 4) (h : ∀ c ≤ d, σ c ≤ d) (ha : σ a ≤ d) :
    a ≤ d := by
  obtain ⟨c, hc, hca⟩ := Finset.surjOn_of_injOn_of_card_le σ (s := Iic d) (t := Iic d)
    (fun c hc => mem_coe.2 (mem_Iic.2 (h c (mem_Iic.1 hc)))) σ.injective.injOn le_rfl
    (mem_coe.2 (mem_Iic.2 ha))
  exact σ.injective hca ▸ mem_Iic.1 hc

theorem eqvGen_move_perm {D : Finset (Fin 4)} (x : T.barycentric.Tetrahedron) {π ρ : Perm (Fin 4)}
    (h : ∀ d ∈ D, ∀ a ≤ d, (π⁻¹ * ρ) a ≤ d) :
    Relation.EqvGen (fun A B => ∃ e ∉ D, B = T.barycentric.move e A) (x, π) (x, ρ) := by
  induction hw : ∑ a : Fin 4, (3 - (a : ℕ)) * (π⁻¹ * ρ) a using Nat.strong_induction_on
    generalizing ρ with
  | _ w ih =>
    rcases exists_descent (π⁻¹ * ρ) with h1 | ⟨i, hi, hlt⟩
    · rw [inv_mul_eq_one.1 h1]
      exact .refl _
    have hiD : i.castSucc ∉ D := fun hm => by
      -- a position in `D` separates the two sides of the descent
      have h₁ := h _ hm _ le_rfl
      have hb : ∀ a : Fin 4, (π⁻¹ * ρ) a ≤ i.castSucc → a ≤ i.castSucc :=
        fun a => le_of_apply_le (π⁻¹ * ρ) i.castSucc a (h _ hm)
      exact absurd (hb _ (hi.le.trans h₁)) (not_le.2 i.castSucc_lt_succ)
    refine .trans _ (x, ρ * swap i.castSucc i.succ) _ (ih _ ?_ (fun d hd a ha => ?_) rfl)
      (.rel _ _ ⟨_, hiD, ?_⟩)
    · rw [← hw, ← mul_assoc]
      exact hlt
    · rw [← mul_assoc, Perm.mul_apply]
      exact h d hd _ (swap_apply_le i d a (fun e => hiD (e ▸ hd)) ha)
    · rw [move_barycentric_castSucc, mul_assoc, Equiv.swap_mul_self, mul_one]

/-- Flags with the same vertices at some positions are joined by moves at the other positions. -/
theorem eqvGen_move_of_flagVertex_eq {D : Finset (Fin 4)} (hD : D.Nonempty)
    {F F' : T.barycentric.Flag} (h : ∀ d ∈ D, T.flagVertex F d = T.flagVertex F' d) :
    Relation.EqvGen (fun A B => ∃ e ∉ D, B = T.barycentric.move e A) F F' := by
  obtain ⟨x, π⟩ := F
  obtain ⟨y, ρ⟩ := F'
  have hperm : ∀ d ∈ D, (Iic d).map π.toEmbedding = (Iic d).map ρ.toEmbedding :=
    fun d hd => congrArg LabelCell.levels (h d hd)
  set m := D.max' hD with hm
  have hmem : m ∈ D := D.max'_mem hD
  refine .trans _ (y, π) _ ?_ (T.eqvGen_move_perm y fun d hd =>
    inv_mul_le_of_map_Iic_eq (hperm d hd).symm)
  have hxy : Relation.EqvGen (T.CellRel ((Iic m).map π.toEmbedding)ᶜ) x y :=
    eqvGen_of_cell_eq (hS := (T.flagVertex (x, π) m).levels_nonempty)
      ((h m hmem).trans (cell_congr (hperm m hmem).symm))
  clear h hperm
  induction hxy with
  | rel a b hab =>
    obtain ⟨i, hi, rfl⟩ := hab
    rw [mem_compl, mem_map_equiv, mem_Iic, not_le] at hi
    set π' := π * swap (π.symm i) (Fin.last 3) with hπ'
    have hfix : ∀ d ∈ D, ∀ a ≤ d, swap (π.symm i) (Fin.last 3) a ≤ d := fun d hd a ha => by
      have hdm : a ≤ m := ha.trans (D.le_max' d hd)
      rw [Equiv.swap_apply_of_ne_of_ne (ne_of_lt (hdm.trans_lt hi))
        (ne_of_lt ((hdm.trans_lt hi).trans_le (Fin.le_last _)))]
      exact ha
    have hlast : Fin.last 3 ∉ D := fun hl =>
      absurd ((hi.trans_le (Fin.le_last _))) (not_lt.2 (D.le_max' _ hl))
    refine .trans _ (a, π') _ (T.eqvGen_move_perm a fun d hd c hc => ?_)
      (.trans _ (T.move i a, π') _ (.rel _ _ ⟨_, hlast, ?_⟩)
        (T.eqvGen_move_perm _ fun d hd c hc => ?_))
    · rw [hπ', inv_mul_cancel_left]
      exact hfix d hd c hc
    · rw [move_barycentric_last, show π' (Fin.last 3) = i by simp [hπ']]
    · rw [hπ', mul_inv_rev, inv_mul_cancel_right, Equiv.swap_inv]
      exact hfix d hd c hc
  | refl a => exact .refl _
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- The link of a vertex or of an edge is connected. -/
theorem connected_linkGraph {s : Finset T.LabelCell} (hs : s ∈ T.chainComplex.faces)
    (h2 : s.card ≤ 2) :
    (SimplicialComplex.linkGraph T.chainComplex.toAbstractSimplicialComplex s).Connected := by
  obtain ⟨F₀, D, rfl⟩ := T.exists_flagVertices hs
  have hD : D.Nonempty := image_nonempty.1 hs.1
  rw [card_image_of_injective _ (T.flagVertex_injective F₀)] at h2
  set Γ := SimplicialComplex.linkGraph T.chainComplex.toAbstractSimplicialComplex
    (D.image (T.flagVertex F₀))
  let Good (F : T.barycentric.Flag) : Prop := ∀ d ∈ D, T.flagVertex F d = T.flagVertex F₀ d
  let node (F : T.barycentric.Flag) (hF : Good F) (e : Fin 4) (he : e ∉ D) :
      SimplicialComplex.linkVertices T.chainComplex.toAbstractSimplicialComplex
        (D.image (T.flagVertex F₀)) :=
    ⟨T.flagVertex F e, T.flagVertex_mem_link hF he⟩
  have hone : ∀ F hF e he e' he', Γ.Reachable (node F hF e he) (node F hF e' he') := by
    intro F hF e he e' he'
    rcases eq_or_ne e e' with rfl | hne
    · exact .refl _
    refine SimpleGraph.Adj.reachable ⟨fun h => hne (T.flagVertex_injective F
      (congrArg Subtype.val h)),
      .inl (T.mem_faces_of_subset_flagVertices (insert_nonempty _ _) F fun a ha => ?_)⟩
    simp only [mem_insert, mem_image] at ha
    rcases ha with rfl | rfl | ⟨d, hd, rfl⟩
    exacts [⟨e, rfl⟩, ⟨e', rfl⟩, ⟨d, hF d hd⟩]
  have hout : ∀ e : Fin 4, ∃ f ∉ D, f ≠ e := fun e => by
    by_contra! h
    have := card_le_card (show (univ : Finset (Fin 4)) ⊆ insert e D from fun f _ => by
      by_cases hf : f ∈ D
      · exact mem_insert_of_mem hf
      · exact mem_insert.2 (.inl (h f hf)))
    have := (card_insert_le e D).trans (Nat.add_le_add_right h2 1)
    simp at *
    omega
  have key : ∀ A B, Relation.EqvGen (fun A B => ∃ e ∉ D, B = T.barycentric.move e A) A B →
      (Good A ↔ Good B) ∧
        ∀ hA hB e he e' he', Γ.Reachable (node A hA e he) (node B hB e' he') := by
    intro A B hAB
    induction hAB with
    | rel A B h =>
      obtain ⟨e₀, he₀, rfl⟩ := h
      have hkeep : ∀ d ∈ D, T.flagVertex (T.barycentric.move e₀ A) d = T.flagVertex A d :=
        fun d hd => T.flagVertex_move_of_ne A fun h => he₀ (h ▸ hd)
      refine ⟨forall₂_congr fun d hd => by rw [hkeep d hd], fun hA hB e he e' he' => ?_⟩
      obtain ⟨f, hf, hfe⟩ := hout e₀
      refine (hone A hA e he f hf).trans ?_
      rw [show node A hA f hf = node (T.barycentric.move e₀ A) hB f hf from
        Subtype.ext (T.flagVertex_move_of_ne A hfe).symm]
      exact hone _ hB f hf e' he'
    | refl A => exact ⟨Iff.rfl, fun hA _ => hone A hA⟩
    | symm A B _ ih => exact ⟨ih.1.symm, fun hB hA e he e' he' => (ih.2 hA hB e' he' e he).symm⟩
    | trans A B C _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, fun hA hC e he e' he' => ?_⟩
      exact (ih.2 hA (ih.1.1 hA) e he e he).trans (ih'.2 (ih.1.1 hA) hC e he e' he')
  obtain ⟨q, hq, -⟩ := hout 0
  refine @SimpleGraph.Connected.mk _ _ ?_ ⟨node F₀ (fun _ _ => rfl) q hq⟩
  suffices h : ∀ v, Γ.Reachable v (node F₀ (fun _ _ => rfl) q hq) from
    fun v w => (h v).trans (h w).symm
  rintro ⟨v, hv⟩
  obtain ⟨F, e, he, rfl, hF⟩ := T.exists_flagVertices_of_mem_link hv
  exact (key F F₀ (T.eqvGen_move_of_flagVertex_eq hD hF)).2 hF (fun _ _ => rfl) e he q hq

variable {σ : T.Tetrahedron → ℤˣ}

/-- The second subdivision of a signed gluing as an oriented singular 3-manifold. -/
def doubleSubdivision (hσ : T.IsSigned σ) : OrientedSingularManifold T.LabelCell where
  toOrderedSimplicialComplex := T.chainComplex
  isSingularManifold :=
    { card_le := fun s hs => by
        obtain ⟨F, D, rfl⟩ := T.exists_flagVertices hs
        exact card_image_le.trans ((card_le_univ D).trans (by simp))
      edge_link_connected := fun s hs h2 => T.connected_linkGraph hs h2.le
      edge_link_degree := fun s _ h2 v => T.ncard_neighborSet h2 v
      triangle_link := fun s hs h3 => T.ncard_linkVertices_triangle hs h3 }
  sign t := T.barycentric.flagSign (T.flagSign σ) (T.doubleSubdivisionEquiv.symm t)
  sign_coherent t t' i j hne h := by
    obtain ⟨F, rfl⟩ := T.doubleSubdivisionEquiv.surjective t
    obtain ⟨F', rfl⟩ := T.doubleSubdivisionEquiv.surjective t'
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
    have hv : ∀ l : Fin 3, T.flagVertex F (i.succAbove l) = T.flagVertex F' (j.succAbove l) :=
      congrFun (Subtype.ext_iff.1 h)
    obtain rfl : i = j :=
      (Fin.succAbove_left_injective (n := 3) (funext fun l => T.eq_of_flagVertex_eq (hv l)))
    rcases T.eq_or_eq_move (F := F) (F' := F') (d := i) (fun e he => by
      obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq he
      exact (hv l).symm) with rfl | rfl
    · exact absurd rfl hne
    · rw [flagSign_move (isSigned_flagSign hσ), neg_mul]

end TetrahedralGluing

end Canon

end
