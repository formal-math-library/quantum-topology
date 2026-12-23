import Canon.Other.Proofs.Lemmas.Manifold.SplitComplex
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoubleSubdivision
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.Iso
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex

/-!
# The second barycentric subdivision as the gluing of a complex

For a signed gluing the second barycentric subdivision is the gluing of an ordered complex with
ideal vertices: the complex of the chains of cells of the first subdivision, on numbered vertices,
the ideal ones being the centres of the ideal vertices. No two ideal vertices are adjacent and the
links of the vertices are connected.

## Main results

* `Canon.TetrahedralGluing.exists_iso_gluingOfComplex`.
-/

noncomputable section

open Finset
open Equiv (Perm swap)

namespace Canon

namespace TruncatedGluing

variable {V : Type} [DecidableEq V] [Fintype V] {S : OrientedSingularManifold V}

/-- Faces with the same number are glued with the numbers of the vertices kept. -/
theorem cofacePerm_eq_one {f : S.Simplex 3 × Fin 4} (h : (coface S f).2 = f.2) :
    cofacePerm S f = 1 := by
  rw [cofacePerm, h]
  exact Equiv.self_trans_symm _

end TruncatedGluing

namespace TetrahedralGluing

variable (T : TetrahedralGluing)

/-- The centres of the ideal vertices, as cells of the subdivision. -/
def idealCells : Set T.LabelCell :=
  {a | ∃ x : T.Flag, T.IsIdealCorner x.1 (x.2 0) ∧ T.labelCell {0} (singleton_nonempty 0) x = a}

theorem isIdealCorner_iff_of_cell_eq {x y : T.Flag}
    (h : T.labelCell {0} (singleton_nonempty 0) x = T.labelCell {0} (singleton_nonempty 0) y) :
    T.IsIdealCorner x.1 (x.2 0) ↔ T.IsIdealCorner y.1 (y.2 0) := by
  have h' := eqvGen_of_cell_eq h
  clear h
  induction h' with
  | rel a b hab =>
    obtain ⟨i, hi, rfl⟩ := hab
    have := T.barycentric.isIdealCorner_glue (a, i) 0
      (Ne.symm (by simpa using hi : i ≠ 0))
    exact ⟨fun ha => (this.1 ⟨rfl, ha⟩).2, fun hb => (this.2 ⟨rfl, hb⟩).2⟩
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

theorem flagVertex_mem_idealCells_iff (F : T.barycentric.Flag) (d : Fin 4) :
    T.flagVertex F d ∈ T.idealCells ↔ T.barycentric.barycentric.IsIdealCorner F d := by
  have hmap : (Iic (0 : Fin 4)).map F.2.toEmbedding = {F.2 0} := by
    rw [show Iic (0 : Fin 4) = {0} from rfl, map_singleton]
    rfl
  constructor
  · rintro ⟨x, hx, he⟩
    have hlev : ({0} : Finset (Fin 4)) = (Iic d).map F.2.toEmbedding :=
      congrArg LabelCell.levels he
    obtain rfl : d = 0 := Fin.ext <| by
      have := congrArg card hlev
      simp at this
      omega
    rw [hmap, singleton_inj] at hlev
    exact ⟨rfl, hlev.symm, (T.isIdealCorner_iff_of_cell_eq
      (he.trans (cell_congr (by rw [hmap, ← hlev])))).1 hx⟩
  · rintro ⟨rfl, hF, hid⟩
    exact ⟨F.1, hid, cell_congr (by rw [hmap, hF])⟩

theorem eq_of_mem_idealCells_of_le {a b : T.LabelCell} (ha : a ∈ T.idealCells)
    (hb : b ∈ T.idealCells) (h : a ≤ b) : a = b := by
  refine h.eq_or_lt.resolve_right fun hlt => ?_
  obtain ⟨x, -, rfl⟩ := ha
  obtain ⟨y, -, rfl⟩ := hb
  exact (levels_ssubset_of_lt hlt).ne rfl

/-- The second subdivision of a signed gluing is the gluing of an ordered complex with ideal
vertices, no two of which are adjacent, with connected links of the vertices, the signs of the
tetrahedra being kept. -/
theorem exists_iso_gluingOfComplex {σ : T.Tetrahedron → ℤˣ} (hσ : T.IsSigned σ) :
    ∃ (n : ℕ) (S : OrientedSingularManifold (Fin n)) (I : Set (Fin n))
      (f : T.barycentric.barycentric.Iso (TruncatedGluing.gluingOfComplex S I)),
      (∀ v, (SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v}).Connected) ∧
      (∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset (Fin n)) ∉ S.faces) ∧
      ∀ F, S.sign (f.tetrahedron F) = T.barycentric.flagSign (T.flagSign σ) F := by
  let S₀ := T.doubleSubdivision hσ
  let e := Finite.equivFin T.LabelCell
  let ι : Fin (Nat.card T.LabelCell) ↪ T.LabelCell := e.symm.toEmbedding
  have he : S₀.IsSplitBy (Set.range ι) := fun _ _ _ _ b _ _ => e.symm.surjective b
  let S := S₀.part ι he
  have hbij : ∀ m, Function.Bijective
      (OrderedSimplicialComplex.mapSimplex (K := S₀.toOrderedSimplicialComplex) ι (n := m)) :=
    fun m => ⟨OrderedSimplicialComplex.mapSimplex_injective ι m,
      fun s => OrderedSimplicialComplex.exists_mapSimplex_eq he s (e.symm.surjective _)⟩
  let E : T.barycentric.Flag ≃ S.Simplex 3 :=
    T.doubleSubdivisionEquiv.trans (Equiv.ofBijective _ (hbij 3)).symm
  have hmapE : ∀ F, OrderedSimplicialComplex.mapSimplex ι (E F) = T.simplex F :=
    fun F => (Equiv.ofBijective _ (hbij 3)).apply_symm_apply (T.simplex F)
  have hvert : ∀ F d, ι ((E F).1 d) = T.flagVertex F d := fun F d =>
    congrFun (congrArg Subtype.val (hmapE F)) d
  have hsign : ∀ F, S.sign (E F) = T.barycentric.flagSign (T.flagSign σ) F := fun F => by
    show S₀.sign (OrderedSimplicialComplex.mapSimplex ι (E F)) = _
    rw [hmapE]
    exact congrArg (T.barycentric.flagSign (T.flagSign σ))
      (T.doubleSubdivisionEquiv.symm_apply_apply F)
  have hcoface : ∀ F i, TruncatedGluing.coface S (E F, i) = (E (T.barycentric.move i F), i) := by
    intro F i
    refine (TruncatedGluing.eq_coface ?_ ?_).symm
    · exact Subtype.ext (funext fun l => ι.injective <| (hvert _ _).trans <|
        (T.flagVertex_move_of_ne F (i.succAbove_ne l)).trans (hvert _ _).symm)
    · show S.sign (E (T.barycentric.move i F)) * (-1) ^ (i : ℕ) = -(S.sign (E F) * (-1) ^ (i : ℕ))
      rw [hsign, hsign, flagSign_move (isSigned_flagSign hσ), neg_mul]
  have hperm : ∀ F i, TruncatedGluing.cofacePerm S (E F, i) = 1 := fun F i =>
    TruncatedGluing.cofacePerm_eq_one (by rw [hcoface])
  refine ⟨_, S, ι ⁻¹' T.idealCells, ⟨E, hcoface,
    hperm,
    fun F v => ?_⟩, fun v => ?_, fun v hv w hw hne hf => ?_, hsign⟩
  · exact (iff_of_eq (congrArg (· ∈ T.idealCells) (hvert F v))).trans
      (T.flagVertex_mem_idealCells_iff F v)
  · have hmap : ({v} : Finset (Fin _)).map ι = {ι v} := map_singleton ι v
    have hins : ∀ (a : Fin _) (s : Finset (Fin _)), (insert a s).map ι = insert (ι a) (s.map ι) :=
      fun a s => map_insert ι a s
    let f : SimplicialComplex.linkGraph S₀.toAbstractSimplicialComplex {ι v} →g
        SimplicialComplex.linkGraph S.toAbstractSimplicialComplex {v} :=
      { toFun := fun w => ⟨e w.1, fun h => w.2.1 (by
            simp only [mem_singleton] at h ⊢
            simp [ι, ← h]),
          show (insert (e w.1) {v} : Finset (Fin _)).map ι ∈ S₀.faces by
            rw [hins, hmap, show ι (e w.1) = w.1 from e.symm_apply_apply _]
            exact w.2.2⟩
        map_rel' := fun {u w} h => by
          simp only [SimplicialComplex.linkGraph, SimpleGraph.fromRel_adj] at h ⊢
          refine ⟨fun heq => h.1 (Subtype.ext (e.injective (congrArg Subtype.val heq))),
            h.2.imp (fun h => ?_) fun h => ?_⟩ <;>
          · show (insert (e _) (insert (e _) {v}) : Finset (Fin _)).map ι ∈ S₀.faces
            rwa [hins, hins, hmap, show ι (e _) = _ from e.symm_apply_apply _,
              show ι (e _) = _ from e.symm_apply_apply _] }
    refine (T.connected_linkGraph (S₀.singleton_mem (ι v)) (by simp)).map f fun w => ?_
    refine ⟨⟨ι w.1, fun h => w.2.1 (mem_singleton.2 (ι.injective (mem_singleton.1 h))), ?_⟩,
      Subtype.ext (e.apply_symm_apply _)⟩
    have h : (insert w.1 {v} : Finset (Fin _)).map ι ∈ S₀.faces := w.2.2
    rwa [hins, hmap] at h
  · have hf : (({v, w} : Finset (Fin _)).map ι) ∈ S₀.faces := hf
    rw [map_insert, map_singleton] at hf
    rcases hf.2.total (x := ι v) (y := ι w) (by simp) (by simp) with h | h
    · exact hne (ι.injective (T.eq_of_mem_idealCells_of_le hv hw h))
    · exact hne (ι.injective (T.eq_of_mem_idealCells_of_le hw hv h)).symm

end TetrahedralGluing

end Canon

end
