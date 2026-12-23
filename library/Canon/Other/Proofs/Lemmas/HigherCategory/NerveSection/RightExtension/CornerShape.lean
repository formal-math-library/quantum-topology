import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalenceTriangle
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.SpecialFace
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# The shape of a cut of a chain

A chain cut at its last vertex is prolonged by a left piece, a right piece and their common part:
a poset in which only the two pieces are incomparable. Its nerve is the union of the two biggest
faces of a simplex. Maps into a quasicategory defined on the chains missing a vertex of the given
part extend to it when the new last edges are equivalences.

## Main definitions

* `Canon.CornerVertex`

## Main results

* `Canon.CornerVertex.exists_extension_piece`
* `Canon.CornerVertex.exists_extension_pieces`
-/

open CategoryTheory Opposite Simplicial SSet.stdSimplex

universe u

namespace Canon

/-- The vertices of a chain cut at its last vertex: those of the chain, the two pieces and their
common part. -/
inductive CornerVertex (p : ℕ)
  | pre (i : Fin (p + 1))
  | left
  | right
  | mid
  deriving DecidableEq

namespace CornerVertex

variable {p : ℕ}

/-- The position of a vertex in the simplex holding the shape. -/
def rank : CornerVertex p → Fin (p + 4)
  | pre i => ⟨i, by omega⟩
  | left => ⟨p + 1, by omega⟩
  | right => ⟨p + 2, by omega⟩
  | mid => ⟨p + 3, by omega⟩

theorem rank_injective : Function.Injective (rank (p := p)) := by
  rintro (i | _ | _ | _) (j | _ | _ | _) h <;> simp [rank, Fin.ext_iff] at h ⊢ <;> omega

/-- The vertex at a position. -/
def ofRank (r : Fin (p + 4)) : CornerVertex p :=
  if h : (r : ℕ) < p + 1 then pre ⟨r, h⟩
  else if (r : ℕ) = p + 1 then left else if (r : ℕ) = p + 2 then right else mid

theorem rank_ofRank (r : Fin (p + 4)) : rank (ofRank r) = r := by
  unfold ofRank
  split_ifs <;> simp [rank, Fin.ext_iff] <;> omega

theorem ofRank_rank (a : CornerVertex p) : ofRank (rank a) = a :=
  rank_injective (rank_ofRank _)

/-- Two vertices are the two pieces. -/
def IsSplit (a b : CornerVertex p) : Prop :=
  a = left ∧ b = right

instance : PartialOrder (CornerVertex p) where
  le a b := rank a ≤ rank b ∧ ¬IsSplit a b
  le_refl a := ⟨le_rfl, fun h ↦ by
    simp [IsSplit] at h; obtain ⟨rfl, h⟩ := h; exact absurd h (by simp)⟩
  le_trans a b c hab hbc := ⟨hab.1.trans hbc.1, by
    rintro ⟨rfl, rfl⟩
    cases b with
    | pre i => have := Fin.le_def.1 hab.1; simp [rank] at this; omega
    | left => exact hbc.2 ⟨rfl, rfl⟩
    | right => exact hab.2 ⟨rfl, rfl⟩
    | mid => have := Fin.le_def.1 hbc.1; simp [rank] at this⟩
  le_antisymm a b hab hba := rank_injective (le_antisymm hab.1 hba.1)

theorem rank_monotone : Monotone (rank (p := p)) := fun _ _ h ↦ h.1

/-- The sets of positions of chains. -/
def noSplit (p : ℕ) : LowerSet (Finset (Fin (p + 4))) where
  carrier := {V | ¬(rank left ∈ V ∧ rank right ∈ V)}
  lower' _ _ h := fun hV hW ↦ hV ⟨h hW.1, h hW.2⟩

theorem mem_noSplit {V : Finset (Fin (p + 4))} :
    V ∈ noSplit p ↔ ¬(rank left ∈ V ∧ rank right ∈ V) :=
  Iff.rfl

/-- The positions of the given part. -/
def preSet (p : ℕ) : Finset (Fin (p + 4)) :=
  Finset.univ.filter fun r ↦ (r : ℕ) ≤ p

theorem mem_preSet {r : Fin (p + 4)} : r ∈ preSet p ↔ (r : ℕ) ≤ p := by
  simp [preSet]

/-- The sets of positions of chains in the given part and some others. -/
def within (U : Finset (Fin (p + 4))) : LowerSet (Finset (Fin (p + 4))) where
  carrier := {V | V ∈ noSplit p ∧ V ⊆ preSet p ∪ U}
  lower' _ _ h := fun hV ↦ ⟨(noSplit p).lower h hV.1, Finset.Subset.trans h hV.2⟩

/-- Of these, the sets missing a position of the given part. -/
def missing (U : Finset (Fin (p + 4))) : LowerSet (Finset (Fin (p + 4))) where
  carrier := {V | V ∈ within U ∧ ¬preSet p ⊆ V}
  lower' _ _ h := fun hV ↦
    ⟨(within U).lower h hV.1, fun h' ↦ hV.2 (Finset.Subset.trans h' h)⟩

theorem mem_within {U V : Finset (Fin (p + 4))} :
    V ∈ within U ↔ V ∈ noSplit p ∧ V ⊆ preSet p ∪ U :=
  Iff.rfl

theorem mem_missing {U V : Finset (Fin (p + 4))} :
    V ∈ missing U ↔ V ∈ within U ∧ ¬preSet p ⊆ V :=
  Iff.rfl

/-- The edges which have to be equivalences: from the last vertex of the given part to a piece and
from a piece to the common part. -/
def IsCornerEdge (a b : Fin (p + 4)) : Prop :=
  ((a : ℕ) = p ∧ p < b) ∨ (((a : ℕ) = p + 1 ∨ (a : ℕ) = p + 2) ∧ (b : ℕ) = p + 3)

variable {X : SSet.{u}} [SSet.Quasicategory X]

/-- The corner edges of a map are equivalences. -/
def HasCornerEquivalences {𝓕 : LowerSet (Finset (Fin (p + 4)))}
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ X) : Prop :=
  ∀ (y : (ofVertices.{u} 𝓕 : SSet.{u}) _⦋1⦌),
    IsCornerEdge (asOrderHom y.1 0) (asOrderHom y.1 1) →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (φ.app _ y))

omit [SSet.Quasicategory X] in
theorem HasCornerEquivalences.restrict {𝓕 𝓕' : LowerSet (Finset (Fin (p + 4)))} (h : 𝓕 ≤ 𝓕')
    {φ : (ofVertices.{u} 𝓕' : SSet.{u}) ⟶ X} (hφ : HasCornerEquivalences φ) :
    HasCornerEquivalences (SSet.Subcomplex.homOfLE (ofVertices_mono h) ≫ φ) :=
  fun y hy ↦ hφ ⟨y.1, h y.2⟩ hy

/-- One step: a face and its facet opposite to the last vertex. The corner edges of the face are
given, or are its last edge, or complete a triangle with the last edge and a given corner edge. -/
theorem exists_step {𝓕 : LowerSet (Finset (Fin (p + 4)))} {T : Finset (Fin (p + 4))}
    {a b : Fin (p + 4)} (ha : a ∈ T) (hb : b ∈ T) (hab : a < b)
    (hpred : ∀ i ∈ T, i = b ∨ i ≤ a) (hT : T.erase b ∉ 𝓕)
    (hA : ∀ i ∈ T, i ≠ b → T.erase i ∈ 𝓕) (hcorner : IsCornerEdge a b)
    (hnew : ∀ a' b', a' < b' → IsCornerEdge a' b' → a' ∈ T → b' ∈ T →
      ({a', b'} : Finset (Fin (p + 4))) ∈ 𝓕 ∨ (a' = a ∧ b' = b) ∨
        (b' = a ∧ IsCornerEdge a' b ∧ ({a', b} : Finset (Fin (p + 4))) ∈ 𝓕))
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ X) (hφ : HasCornerEquivalences φ) :
    ∃ ψ : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) ⟶ X,
      SSet.Subcomplex.homOfLE (ofVertices_mono le_sup_left) ≫ ψ = φ ∧
        HasCornerEquivalences ψ := by
  obtain ⟨ψ, hψ, hψe⟩ := SSet.exists_extension_insertFace_last 𝓕 T ha hb hab hpred hT hA φ
    fun y hy ↦ hφ y (by rw [hy.1, hy.2]; exact hcorner)
  have hold : ∀ (y : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) _⦋1⦌),
      IsCornerEdge (asOrderHom y.1 0) (asOrderHom y.1 1) →
      ({asOrderHom y.1 0, asOrderHom y.1 1} : Finset (Fin (p + 4))) ∈ 𝓕 →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (ψ.app _ y)) := fun ⟨y, hy⟩ hc h ↦ by
    have hy' : y ∈ (ofVertices.{u} 𝓕).obj _ := 𝓕.lower (fun i hi ↦ by
      obtain ⟨j, rfl⟩ := mem_vertices.1 hi
      fin_cases j <;> simp) h
    exact SSet.isEquivalenceEdge_of_edge_eq (ConcreteCategory.congr_hom
      (NatTrans.congr_app hψ (op ⦋1⦌)) ⟨y, hy'⟩).symm (hφ ⟨y, hy'⟩ hc)
  refine ⟨ψ, hψ, fun ⟨y, hy⟩ hc ↦ ?_⟩
  by_cases hy' : vertices y ∈ 𝓕
  · refine hold ⟨y, hy⟩ hc (𝓕.lower (fun i hi ↦ ?_) hy')
    rcases Finset.mem_insert.1 hi with rfl | h
    · exact mem_vertices.2 ⟨0, rfl⟩
    · exact mem_vertices.2 ⟨1, (Finset.mem_singleton.1 h).symm⟩
  have hmem : ∀ j, asOrderHom y j ∈ T := fun j ↦
    ((hy : vertices y ∈ 𝓕 ⊔ LowerSet.Iic T).resolve_left hy') (mem_vertices.2 ⟨j, rfl⟩)
  have hlt : asOrderHom y 0 < asOrderHom y 1 := by
    rw [Fin.lt_def]
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> dsimp only at h h' <;> omega
  rcases hnew _ _ hlt hc (hmem 0) (hmem 1) with h | h | ⟨h₁, hc', h₂⟩
  · exact hold ⟨y, hy⟩ hc h
  · exact hψe ⟨y, hy⟩ h
  let t : (Δ[p + 3] : SSet.{u}) _⦋2⦌ := objMk ⟨![asOrderHom y 0, asOrderHom y 1, b], by
    refine Fin.monotone_iff_le_succ.2 fun i ↦ ?_
    fin_cases i
    · exact hlt.le
    · simpa [h₁] using hab.le⟩
  have ht : t ∈ (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T)).obj _ := Or.inr fun i hi ↦ by
    obtain ⟨j, rfl⟩ := mem_vertices.1 hi
    fin_cases j
    exacts [hmem 0, hmem 1, hb]
  let τ : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}) _⦋2⦌ := ⟨t, ht⟩
  have hd : ∀ (i : Fin 3), ψ.app _ ((ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}).δ i τ) =
      X.δ i (ψ.app _ τ) := fun i ↦ NatTrans.naturality_apply ψ _ τ
  have h₀ := hψe ((ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}).δ 0 τ)
    ⟨h₁, rfl⟩
  have h₁' := hold ((ofVertices.{u} (𝓕 ⊔ LowerSet.Iic T) : SSet.{u}).δ 1 τ) hc' h₂
  rw [hd] at h₀ h₁'
  refine SSet.isEquivalenceEdge_of_edge_eq ?_ ((isEquivalenceEdge_triangle _ h₀).2 h₁')
  refine (hd 2).symm.trans (congrArg (ψ.app _) (Subtype.ext ?_))
  ext i : 1
  fin_cases i <;> rfl

/-- A map on the chains missing a vertex of the given part extends over one piece. -/
theorem exists_extension_piece (x : Fin (p + 4)) (hx : (x : ℕ) = p + 1 ∨ (x : ℕ) = p + 2)
    (φ : (ofVertices.{u} (missing {x}) : SSet.{u}) ⟶ X) (hφ : HasCornerEquivalences φ) :
    ∃ ψ : (ofVertices.{u} (within {x}) : SSet.{u}) ⟶ X,
      (∀ (m : SimplexCategoryᵒᵖ) (y : (ofVertices.{u} (missing {x}) : SSet.{u}).obj m),
        ψ.app m ⟨y.1, y.2.1⟩ = φ.app m y) ∧ HasCornerEquivalences ψ := by
  let a : Fin (p + 4) := ⟨p, by omega⟩
  let T : Finset (Fin (p + 4)) := preSet p ∪ {x}
  have hT : ∀ {r : Fin (p + 4)}, r ∈ T ↔ (r : ℕ) ≤ p ∨ r = x := fun {r} ↦ by
    simp [T, mem_preSet, or_comm]
  have hin : ∀ {V : Finset (Fin (p + 4))}, V ⊆ T → V ∈ within {x} := fun {V} h ↦
    mem_within.2 ⟨mem_noSplit.2 fun hV ↦ by
      have h₁ := hT.1 (h hV.1)
      have h₂ := hT.1 (h hV.2)
      simp [rank, Fin.ext_iff] at h₁ h₂
      omega, h⟩
  obtain ⟨ψ, hψ, hψe⟩ := exists_step (T := T) (a := a) (b := x)
    (hT.2 (Or.inl le_rfl)) (hT.2 (Or.inr rfl)) (by rw [Fin.lt_def]; simp [a]; omega)
    (fun i hi ↦ (hT.1 hi).elim (fun h ↦ Or.inr (Fin.le_def.2 h)) Or.inl)
    (fun h ↦ (mem_missing.1 h).2 fun r hr ↦ Finset.mem_erase.2 ⟨fun e ↦ by
      subst e; have := mem_preSet.1 hr; omega, Finset.mem_union_left _ hr⟩)
    (fun i hi hix ↦ mem_missing.2 ⟨hin (Finset.erase_subset _ _), fun h ↦
      (Finset.mem_erase.1 (h (mem_preSet.2 ((hT.1 hi).resolve_right hix)))).1 rfl⟩)
    (Or.inl ⟨rfl, by omega⟩)
    (fun a' b' hlt hc ha' hb' ↦ Or.inr (Or.inl (by
      have := hT.1 ha'
      have := hT.1 hb'
      rw [Fin.lt_def] at hlt
      simp only [Fin.ext_iff] at *
      rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> simp only [a] <;> omega)))
    φ hφ
  have hle : within {x} ≤ missing {x} ⊔ LowerSet.Iic T := fun V hV ↦ Or.inr hV.2
  exact ⟨SSet.Subcomplex.homOfLE (ofVertices_mono hle) ≫ ψ,
    fun m y ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hψ m) y, hψe.restrict hle⟩

/-- The positions of the given part and of the common part. -/
def preMid (p : ℕ) : Finset (Fin (p + 4)) :=
  Finset.univ.filter fun r ↦ (r : ℕ) ≤ p ∨ (r : ℕ) = p + 3

/-- The positions of the given part, a piece and the common part. -/
def prePiece (p x : ℕ) : Finset (Fin (p + 4)) :=
  Finset.univ.filter fun r ↦ (r : ℕ) ≤ p ∨ (r : ℕ) = x ∨ (r : ℕ) = p + 3

theorem mem_preMid {r : Fin (p + 4)} : r ∈ preMid p ↔ (r : ℕ) ≤ p ∨ (r : ℕ) = p + 3 := by
  simp [preMid]

theorem mem_prePiece {x : ℕ} {r : Fin (p + 4)} :
    r ∈ prePiece p x ↔ (r : ℕ) ≤ p ∨ (r : ℕ) = x ∨ (r : ℕ) = p + 3 := by
  simp [prePiece]

/-- Sets of positions in the given part, at most one piece and the common part split no chain. -/
theorem mem_noSplit_of_subset_prePiece {x : ℕ}
    {V : Finset (Fin (p + 4))} (h : V ⊆ prePiece p x) : V ∈ noSplit p :=
  mem_noSplit.2 fun hV ↦ by
    have h₁ := mem_prePiece.1 (h hV.1)
    have h₂ := mem_prePiece.1 (h hV.2)
    simp [rank] at h₁ h₂
    omega

theorem mem_missing_univ {V : Finset (Fin (p + 4))} (hV : V ∈ noSplit p) (h : ¬preSet p ⊆ V) :
    V ∈ missing (Finset.univ : Finset (Fin (p + 4))) :=
  mem_missing.2 ⟨mem_within.2 ⟨hV, fun r _ ↦ Finset.mem_union_right _ (Finset.mem_univ r)⟩, h⟩

/-- The step over one piece and the common part. -/
theorem exists_step_piece {𝓕 : LowerSet (Finset (Fin (p + 4)))} {x : Fin (p + 4)}
    (hx : (x : ℕ) = p + 1 ∨ (x : ℕ) = p + 2)
    (hB : missing (Finset.univ : Finset (Fin (p + 4))) ⊔ LowerSet.Iic (preMid p) ≤ 𝓕)
    (hT : (prePiece p x).erase ⟨p + 3, by omega⟩ ∉ 𝓕)
    (φ : (ofVertices.{u} 𝓕 : SSet.{u}) ⟶ X) (hφ : HasCornerEquivalences φ) :
    ∃ ψ : (ofVertices.{u} (𝓕 ⊔ LowerSet.Iic (prePiece p x)) : SSet.{u}) ⟶ X,
      SSet.Subcomplex.homOfLE (ofVertices_mono le_sup_left) ≫ ψ = φ ∧
        HasCornerEquivalences ψ := by
  refine exists_step (T := prePiece p x) (a := x) (b := ⟨p + 3, by omega⟩)
    (mem_prePiece.2 (by simp)) (mem_prePiece.2 (by simp)) (by rw [Fin.lt_def]; simp only; omega)
    (fun i hi ↦ by
      have := mem_prePiece.1 hi
      simp only [Fin.ext_iff, Fin.le_def]
      omega) hT (fun i hi hib ↦ ?_) (Or.inr ⟨hx, rfl⟩) (fun a' b' hlt hc ha' hb' ↦ ?_) φ hφ
  · refine hB ?_
    simp only [ne_eq, Fin.ext_iff] at hib
    by_cases hix : (i : ℕ) ≤ p
    · exact Or.inl (mem_missing_univ
        (mem_noSplit_of_subset_prePiece (Finset.erase_subset _ _))
        fun h ↦ (Finset.mem_erase.1 (h (mem_preSet.2 hix))).1 rfl)
    · refine Or.inr fun r hr ↦ mem_preMid.2 ?_
      obtain ⟨hne, hr⟩ := Finset.mem_erase.1 hr
      have := mem_prePiece.1 hr
      have := mem_prePiece.1 hi
      simp only [ne_eq, Fin.ext_iff] at hne
      omega
  · have h₁ := mem_prePiece.1 ha'
    have h₂ := mem_prePiece.1 hb'
    rw [Fin.lt_def] at hlt
    rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩
    · by_cases hb : (b' : ℕ) = p + 3
      · refine Or.inl (hB (Or.inr fun r hr ↦ mem_preMid.2 ?_))
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hr
        omega
      · refine Or.inr (Or.inr ⟨Fin.ext (by omega), Or.inl ⟨h, by simp⟩, hB (Or.inr fun r hr ↦
          mem_preMid.2 ?_)⟩)
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hr
        omega
    · exact Or.inr (Or.inl ⟨Fin.ext (by omega), Fin.ext h'⟩)

/-- A map on the chains missing a vertex of the given part extends over both pieces and their
common part. -/
theorem exists_extension_pieces
    (φ : (ofVertices.{u} (missing (Finset.univ : Finset (Fin (p + 4)))) : SSet.{u}) ⟶ X)
    (hφ : HasCornerEquivalences φ) :
    ∃ ψ : (ofVertices.{u} (within (Finset.univ : Finset (Fin (p + 4)))) : SSet.{u}) ⟶ X,
      (∀ (m : SimplexCategoryᵒᵖ)
        (y : (ofVertices.{u} (missing (Finset.univ : Finset (Fin (p + 4)))) : SSet.{u}).obj m),
        ψ.app m ⟨y.1, y.2.1⟩ = φ.app m y) ∧ HasCornerEquivalences ψ := by
  let M : Fin (p + 4) := ⟨p + 3, by omega⟩
  have hpre : preSet p ⊆ (preMid p).erase M := fun r hr ↦ Finset.mem_erase.2
    ⟨fun e ↦ by subst e; simp [M, mem_preSet] at hr, mem_preMid.2 (Or.inl (mem_preSet.1 hr))⟩
  have hpre' : ∀ x : ℕ, preSet p ⊆ (prePiece p x).erase M := fun x r hr ↦
    Finset.mem_erase.2
      ⟨fun e ↦ by subst e; simp [M, mem_preSet] at hr,
        mem_prePiece.2 (Or.inl (mem_preSet.1 hr))⟩
  obtain ⟨ψ₁, hψ₁, hψ₁e⟩ := exists_step (T := preMid p) (a := ⟨p, by omega⟩) (b := M)
    (mem_preMid.2 (Or.inl le_rfl)) (mem_preMid.2 (Or.inr rfl)) (by simp [M, Fin.lt_def])
    (fun i hi ↦ by
      have := mem_preMid.1 hi
      simp only [M, Fin.ext_iff, Fin.le_def]
      omega)
    (fun h ↦ (mem_missing.1 h).2 hpre)
    (fun i hi hiM ↦ mem_missing_univ
      (mem_noSplit_of_subset_prePiece (x := p + 1) fun r hr ↦ mem_prePiece.2 (by
        have := mem_preMid.1 (Finset.mem_of_mem_erase hr)
        omega))
      fun h ↦ (Finset.mem_erase.1 (h (mem_preSet.2 ((mem_preMid.1 hi).resolve_right
        fun e ↦ hiM (Fin.ext e))))).1 rfl)
    (Or.inl ⟨rfl, by simp [M]⟩)
    (fun a' b' hlt hc ha' hb' ↦ Or.inr (Or.inl (by
      have := mem_preMid.1 ha'
      have := mem_preMid.1 hb'
      rw [Fin.lt_def] at hlt
      simp only [M, Fin.ext_iff]
      rcases hc with ⟨h, h'⟩ | ⟨h, h'⟩ <;> omega)))
    φ hφ
  have hL : (⟨p + 1, by omega⟩ : Fin (p + 4)) ∈ (prePiece p (p + 1)).erase M :=
    Finset.mem_erase.2 ⟨by simp [M, Fin.ext_iff], mem_prePiece.2 (by simp)⟩
  have hR : (⟨p + 2, by omega⟩ : Fin (p + 4)) ∈ (prePiece p (p + 2)).erase M :=
    Finset.mem_erase.2 ⟨by simp [M, Fin.ext_iff], mem_prePiece.2 (by simp)⟩
  obtain ⟨ψ₂, hψ₂, hψ₂e⟩ := exists_step_piece (x := ⟨p + 1, by omega⟩) (Or.inl rfl) le_rfl (by
    rintro (h | h)
    · exact (mem_missing.1 h).2 (hpre' _)
    · simpa [mem_preMid] using h hL) ψ₁ hψ₁e
  obtain ⟨ψ₃, hψ₃, hψ₃e⟩ := exists_step_piece (x := ⟨p + 2, by omega⟩) (Or.inr rfl) le_sup_left (by
    rintro ((h | h) | h)
    · exact (mem_missing.1 h).2 (hpre' _)
    · simpa [mem_preMid] using h hR
    · simpa [mem_prePiece] using h hR) ψ₂ hψ₂e
  have hle : within (Finset.univ : Finset (Fin (p + 4))) ≤
      missing Finset.univ ⊔ LowerSet.Iic (preMid p) ⊔ LowerSet.Iic (prePiece p (p + 1)) ⊔
        LowerSet.Iic (prePiece p (p + 2)) := fun V hV ↦ by
    have hV' : ¬(rank left ∈ V ∧ rank right ∈ V) := hV.1
    by_cases hR' : rank right ∈ V
    · refine Or.inr fun r hr ↦ mem_prePiece.2 ?_
      have : (r : ℕ) ≠ p + 1 := fun e ↦ hV' ⟨(Fin.ext e : r = rank left) ▸ hr, hR'⟩
      omega
    · refine Or.inl (Or.inr fun r hr ↦ mem_prePiece.2 ?_)
      have : (r : ℕ) ≠ p + 2 := fun e ↦ hR' ((Fin.ext e : r = rank right) ▸ hr)
      omega
  refine ⟨SSet.Subcomplex.homOfLE (ofVertices_mono hle) ≫ ψ₃, fun m y ↦ ?_, hψ₃e.restrict hle⟩
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₃ m) ⟨y.1, Or.inl (Or.inl y.2)⟩).trans
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hψ₂ m) ⟨y.1, Or.inl y.2⟩).trans
      (ConcreteCategory.congr_hom (NatTrans.congr_app hψ₁ m) y))

end CornerVertex

end Canon
