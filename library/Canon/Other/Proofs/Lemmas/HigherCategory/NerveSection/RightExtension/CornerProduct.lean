import Canon.Other.Proofs.HigherCategory.Quasicategory.Section
import Canon.Other.Proofs.Lemmas.HigherCategory.NerveSection.RightExtension.CornerShape
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Sections over a cut in products over cells

Over a cut, let the value at a vertex be the product of quasicategories indexed by the cells seen
from it: all cells from the given part, those of a piece from that piece and the common ones from
the common part. Then a section on the chains missing a vertex of the given part extends to all
chains, with corner edges kept equivalences.

## Main definitions

* `Canon.CornerVertex.missingChains`, `Canon.CornerVertex.cells`, `Canon.CornerVertex.cellProduct`

## Main results

* `Canon.CornerVertex.exists_extension_cellProduct`
-/

open CategoryTheory Opposite Simplicial Limits SSet.stdSimplex

universe u

namespace Canon.CornerVertex

variable {p : ℕ}

/-- The simplex of positions of a chain. -/
def rankSimplex {m : SimplexCategoryᵒᵖ} (y : (nerve (CornerVertex p)).obj m) :
    (Δ[p + 3] : SSet.{u}).obj m :=
  objEquiv.symm (SimplexCategory.Hom.mk (b := ⦋p + 3⦌)
    ⟨fun k ↦ rank ((y : ComposableArrows (CornerVertex p) m.unop.len).obj k),
      fun _ _ h ↦ rank_monotone
        (leOfHom ((y : ComposableArrows (CornerVertex p) m.unop.len).map (homOfLE h)))⟩)

theorem mem_vertices_rankSimplex {m : SimplexCategoryᵒᵖ} {y : (nerve (CornerVertex p)).obj m}
    {r : Fin (p + 4)} : r ∈ vertices (rankSimplex.{u} y) ↔
      ∃ k, rank ((y : ComposableArrows (CornerVertex p) m.unop.len).obj k) = r :=
  mem_vertices

theorem rankSimplex_mem_noSplit {m : SimplexCategoryᵒᵖ} (y : (nerve (CornerVertex p)).obj m) :
    vertices (rankSimplex.{u} y) ∈ noSplit p := by
  rintro ⟨hl, hr⟩
  obtain ⟨k, hk⟩ := mem_vertices_rankSimplex.1 hl
  obtain ⟨k', hk'⟩ := mem_vertices_rankSimplex.1 hr
  let z : ComposableArrows (CornerVertex p) m.unop.len := y
  rcases le_total k k' with h | h
  · exact (leOfHom (z.map (homOfLE h))).2 ⟨rank_injective hk, rank_injective hk'⟩
  · have := Fin.le_def.1 (rank_monotone (leOfHom (z.map (homOfLE h))))
    rw [hk, hk'] at this
    simp [rank] at this

/-- The chain at the positions of a simplex. -/
def toChain {m : SimplexCategoryᵒᵖ} (x : (Δ[p + 3] : SSet.{u}).obj m)
    (h : vertices x ∈ noSplit p) : (nerve (CornerVertex p)).obj m :=
  (Monotone.functor (f := fun k : Fin (m.unop.len + 1) ↦ ofRank (asOrderHom x k))
    fun k l hkl ↦ ⟨by simpa [rank_ofRank] using (asOrderHom x).monotone hkl, fun ⟨hk, hl⟩ ↦
      (mem_noSplit.1 h) ⟨mem_vertices.2 ⟨k, by rw [← hk, rank_ofRank]⟩,
        mem_vertices.2 ⟨l, by rw [← hl, rank_ofRank]⟩⟩⟩ :
    ComposableArrows (CornerVertex p) m.unop.len)

theorem toChain_rankSimplex {m : SimplexCategoryᵒᵖ} (y : (nerve (CornerVertex p)).obj m) :
    toChain (rankSimplex.{u} y) (rankSimplex_mem_noSplit y) = y :=
  CategoryTheory.Functor.ext (fun _ ↦ ofRank_rank _) fun _ _ _ ↦ Subsingleton.elim _ _

/-- The chains missing a vertex of the given part. -/
def missingChains (p : ℕ) : (nerve (CornerVertex p)).Subcomplex where
  obj m := {y | ∃ i, ∀ k, (y : ComposableArrows (CornerVertex p) m.unop.len).obj k ≠ pre i}
  map _ _ := fun ⟨i, hi⟩ ↦ ⟨i, fun _ ↦ hi _⟩

/-- A chain with positions missing one of the given part misses a vertex of it. -/
theorem toChain_mem_missingChains {m : SimplexCategoryᵒᵖ} {x : (Δ[p + 3] : SSet.{u}).obj m}
    (h : vertices x ∈ noSplit p) (h' : ¬preSet p ⊆ vertices x) :
    toChain x h ∈ (missingChains p).obj m := by
  obtain ⟨r, hr, hr'⟩ := Finset.not_subset.1 h'
  refine ⟨⟨r, Nat.lt_succ_of_le (mem_preSet.1 hr)⟩, fun k hk ↦ hr' (mem_vertices.2 ⟨k, ?_⟩)⟩
  exact (rank_ofRank _).symm.trans ((congrArg rank hk).trans rfl)

theorem not_preSet_subset {m : SimplexCategoryᵒᵖ} {y : (nerve (CornerVertex p)).obj m}
    (hy : y ∈ (missingChains p).obj m) : ¬preSet p ⊆ vertices (rankSimplex.{u} y) := fun h ↦ by
  obtain ⟨i, hi⟩ := hy
  obtain ⟨k, hk⟩ := mem_vertices_rankSimplex.1 (h (mem_preSet.2 (Nat.le_of_lt_succ i.2) :
    (⟨i, by omega⟩ : Fin (p + 4)) ∈ preSet p))
  exact hi k (rank_injective hk)

/-- The edge is a corner edge. -/
def IsCornerChain (y : (nerve (CornerVertex p)) _⦋1⦌) : Prop :=
  IsCornerEdge (rank ((y : ComposableArrows (CornerVertex p) 1).obj 0))
    (rank ((y : ComposableArrows (CornerVertex p) 1).obj 1))

variable {κ : Type} (Kl Kr : Set κ)

/-- The cells seen from a vertex. -/
def cells : CornerVertex p → Set κ
  | pre _ => Set.univ
  | left => Kl
  | right => Kr
  | mid => Kl ∩ Kr

theorem cells_antitone {a b : CornerVertex p} (h : a ≤ b) : cells Kl Kr b ⊆ cells Kl Kr a := by
  have := Fin.le_def.1 h.1
  have h' := h.2
  cases a <;> cases b <;> simp [cells, rank, IsSplit] at * <;> omega

/-- A cell seen from the last vertex of a chain is seen from all of them. -/
theorem mem_cells_obj {k : ℕ} (y : ComposableArrows (CornerVertex p) k) {c : κ}
    (h : c ∈ cells Kl Kr y.right) (i : Fin (k + 1)) : c ∈ cells Kl Kr (y.obj i) :=
  cells_antitone Kl Kr (leOfHom (y.map (homOfLE (Fin.le_last i)))) h

theorem mem_cells_map {m m' : SimplexCategoryᵒᵖ} (g : m ⟶ m') (y : (nerve (CornerVertex p)).obj m)
    {c : κ} (h : c ∈ cells Kl Kr (y : ComposableArrows (CornerVertex p) m.unop.len).right) :
    c ∈ cells Kl Kr
      ((nerve (CornerVertex p)).map g y : ComposableArrows (CornerVertex p) _).right :=
  mem_cells_obj Kl Kr _ h _

variable (A : κ → SSet.{u})

/-- The products over the cells seen from the vertices. -/
noncomputable def cellProduct : CornerVertex p ⥤ SSet.{u} where
  obj a := ∏ᶜ fun c : cells Kl Kr a ↦ A c.1
  map {a b} h := Pi.lift fun c : cells Kl Kr b ↦
    Pi.π (fun c : cells Kl Kr a ↦ A c.1) ⟨c.1, cells_antitone Kl Kr (leOfHom h) c.2⟩
  map_id a := Pi.hom_ext _ _ fun c ↦ by simp
  map_comp f g := Pi.hom_ext _ _ fun c ↦ by simp

variable {Kl Kr A}

theorem π_cellProduct_map {a b : CornerVertex p} (h : a ⟶ b) (c : cells Kl Kr b)
    {m : SimplexCategoryᵒᵖ} (z : ((cellProduct Kl Kr A).obj a).obj m) :
    (Pi.π (fun c : cells Kl Kr b ↦ A c.1) c).app m (((cellProduct Kl Kr A).map h).app m z) =
      (Pi.π (fun c : cells Kl Kr a ↦ A c.1) ⟨c.1, cells_antitone Kl Kr (leOfHom h) c.2⟩).app m z :=
  ConcreteCategory.congr_hom (NatTrans.congr_app
    (Pi.lift_π (fun c ↦ Pi.π (fun c : cells Kl Kr a ↦ A c.1)
      ⟨c.1, cells_antitone Kl Kr (leOfHom h) c.2⟩) c) m) z

theorem π_congr {a : CornerVertex p} {b : CornerVertex p} (e : a = b) {c : κ}
    (ha : c ∈ cells Kl Kr a)
    (hb : c ∈ cells Kl Kr b) {m : SimplexCategoryᵒᵖ} {z : ((cellProduct Kl Kr A).obj a).obj m}
    {z' : ((cellProduct Kl Kr A).obj b).obj m} (h : HEq z z') :
    (Pi.π (fun c : cells Kl Kr a ↦ A c.1) ⟨c, ha⟩).app m z =
      (Pi.π (fun c : cells Kl Kr b ↦ A c.1) ⟨c, hb⟩).app m z' := by
  subst e
  rw [eq_of_heq h]

/-- The sets of positions of the vertices seeing a cell. -/
theorem exists_positions (hcover : ∀ c, c ∈ Kl ∨ c ∈ Kr) (c : κ) :
    ∃ U : Finset (Fin (p + 4)), ((U = Finset.univ) ∨
        ∃ x : Fin (p + 4), ((x : ℕ) = p + 1 ∨ (x : ℕ) = p + 2) ∧ U = {x}) ∧
      ∀ a : CornerVertex p, rank a ∈ preSet p ∪ U ↔ c ∈ cells Kl Kr a := by
  by_cases hl : c ∈ Kl <;> by_cases hr : c ∈ Kr
  · exact ⟨_, Or.inl rfl, fun a ↦ by cases a <;> simp [cells, hl, hr]⟩
  · refine ⟨_, Or.inr ⟨⟨p + 1, by omega⟩, Or.inl rfl, rfl⟩, fun a ↦ ?_⟩
    cases a <;> simp [cells, hl, hr, mem_preSet, rank, Fin.ext_iff]
    omega
  · refine ⟨_, Or.inr ⟨⟨p + 2, by omega⟩, Or.inr rfl, rfl⟩, fun a ↦ ?_⟩
    cases a <;> simp [cells, hl, hr, mem_preSet, rank, Fin.ext_iff]
    omega
  · exact ((hcover c).elim hl hr).elim

/-- A section in products over cells on the chains missing a vertex of the given part extends to
all chains; corner edges stay equivalences. -/
theorem exists_extension_cellProduct (hA : ∀ c, SSet.Quasicategory (A c))
    (hcover : ∀ c, c ∈ Kl ∨ c ∈ Kr)
    (t : NerveSection (missingChains p).ι (cellProduct Kl Kr A))
    (ht : ∀ y : (missingChains p : SSet) _⦋1⦌, IsCornerChain y.1 →
      SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t.app y))) :
    ∃ t' : NerveSection (𝟙 (nerve (CornerVertex p))) (cellProduct Kl Kr A),
      (∀ {m : SimplexCategoryᵒᵖ} (y : (missingChains p : SSet).obj m), t'.app y.1 = t.app y) ∧
      ∀ y : (nerve (CornerVertex p)) _⦋1⦌, IsCornerChain y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (t'.app y)) := by
  have main : ∀ c : κ, ∃ g : ∀ {m : SimplexCategoryᵒᵖ} (y : (nerve (CornerVertex p)).obj m)
      (_ : c ∈ cells Kl Kr (y : ComposableArrows (CornerVertex p) m.unop.len).right), (A c).obj m,
      (∀ {m m' : SimplexCategoryᵒᵖ} (a : m ⟶ m') (y : (nerve (CornerVertex p)).obj m) (hy),
        g ((nerve (CornerVertex p)).map a y) (mem_cells_map Kl Kr a y hy) = (A c).map a (g y hy)) ∧
      (∀ {m : SimplexCategoryᵒᵖ} (y : (missingChains p : SSet).obj m) (hy), g y.1 hy =
        (Pi.π (fun c' : cells Kl Kr _ ↦ A c'.1) ⟨c, hy⟩).app m (t.app y)) ∧
      ∀ (y : (nerve (CornerVertex p)) _⦋1⦌) (hy), IsCornerChain y →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (g y hy)) := fun c ↦ by
    have := hA c
    obtain ⟨U, hU, hiff⟩ := exists_positions (p := p) hcover c
    have hmiss : ∀ {m} (x : (ofVertices.{u} (missing U) : SSet.{u}).obj m),
        toChain x.1 x.2.1.1 ∈ (missingChains p).obj m := fun x ↦
      toChain_mem_missingChains x.2.1.1 x.2.2
    have hlast : ∀ {m} (x : (Δ[p + 3] : SSet.{u}).obj m) (h : vertices x ∈ within U),
        c ∈ cells Kl Kr
          (toChain x h.1 : ComposableArrows (CornerVertex p) m.unop.len).right := fun {m} x h ↦
      (hiff _).1 (h.2 (mem_vertices.2 ⟨Fin.last _, (rank_ofRank _).symm⟩))
    let φ : (ofVertices.{u} (missing U) : SSet.{u}) ⟶ A c :=
      { app := fun m ↦ ↾fun x ↦ (Pi.π (fun c' : cells Kl Kr _ ↦ A c'.1) ⟨c, hlast x.1 x.2.1⟩).app m
          (t.app ⟨_, hmiss x⟩)
        naturality := fun m m' a ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
          let y : (missingChains p : SSet).obj m := ⟨_, hmiss x⟩
          refine Eq.trans ?_ (NatTrans.naturality_apply (Pi.π (fun c' : cells Kl Kr _ ↦ A c'.1)
            ⟨c, hlast x.1 x.2.1⟩) a (t.app y))
          refine Eq.trans ?_ (congrArg _ (t.compat a y))
          exact Eq.trans (by rfl) (π_cellProduct_map
            (NerveSection.lastHom (missingChains p).ι a y) ⟨c, hlast x.1 x.2.1⟩
            (t.app ((missingChains p : SSet).map a y))).symm }
    have hφ : HasCornerEquivalences φ := fun x hx ↦
      SSet.isEquivalenceEdge_mk'_app (ht ⟨_, hmiss x⟩ (by
        show IsCornerEdge (rank (ofRank _)) (rank (ofRank _))
        rw [rank_ofRank, rank_ofRank]
        exact hx)) _
    obtain ⟨ψ, hψ, hψe⟩ : ∃ ψ : (ofVertices.{u} (within U) : SSet.{u}) ⟶ A c,
        (∀ (m : SimplexCategoryᵒᵖ) (x : (ofVertices.{u} (missing U) : SSet.{u}).obj m),
          ψ.app m ⟨x.1, x.2.1⟩ = φ.app m x) ∧ HasCornerEquivalences ψ := by
      rcases hU with rfl | ⟨x, hx, rfl⟩
      exacts [exists_extension_pieces φ hφ, exists_extension_piece x hx φ hφ]
    have hin : ∀ {m} (y : (nerve (CornerVertex p)).obj m),
        c ∈ cells Kl Kr (y : ComposableArrows (CornerVertex p) m.unop.len).right →
          vertices (rankSimplex.{u} y) ∈ within U := fun {m} y hy ↦ by
      refine mem_within.2 ⟨rankSimplex_mem_noSplit y, fun r hr ↦ ?_⟩
      obtain ⟨k, rfl⟩ := mem_vertices_rankSimplex.1 hr
      exact (hiff _).2 (mem_cells_obj Kl Kr _ hy k)
    refine ⟨fun {m} y hy ↦ ψ.app m ⟨rankSimplex y, hin y hy⟩, fun {m m'} a y hy ↦
      NatTrans.naturality_apply ψ a (⟨rankSimplex y, hin y hy⟩ :
        (ofVertices.{u} (within U) : SSet.{u}).obj m),
      fun {m} y hy ↦ ?_, fun y hy hc ↦ hψe ⟨rankSimplex y, hin y hy⟩ hc⟩
    refine (hψ m ⟨rankSimplex y.1, hin y.1 hy, not_preSet_subset y.2⟩).trans ?_
    have e : (⟨_, hmiss (⟨rankSimplex y.1, hin y.1 hy, not_preSet_subset y.2⟩ :
        (ofVertices.{u} (missing U) : SSet.{u}).obj m)⟩ : (missingChains p : SSet).obj m) = y :=
      Subtype.ext (toChain_rankSimplex.{u} y.1)
    exact π_congr (congrArg (fun z : (missingChains p : SSet).obj m ↦
      (z.1 : ComposableArrows (CornerVertex p) m.unop.len).right) e) _ _ (by
        revert e
        generalize (⟨_, hmiss (⟨rankSimplex y.1, hin y.1 hy, not_preSet_subset y.2⟩ :
          (ofVertices.{u} (missing U) : SSet.{u}).obj m)⟩ : (missingChains p : SSet).obj m) = z
        rintro rfl
        rfl)
  choose g hg hgt hge using main
  choose v hv using fun (m : SimplexCategoryᵒᵖ) (y : (nerve (CornerVertex p)).obj m) ↦
    SSet.exists_piObj (A := fun c : cells Kl Kr
      (y : ComposableArrows (CornerVertex p) m.unop.len).right ↦ A c.1) fun c ↦ g c.1 y c.2
  refine ⟨⟨fun {m} y ↦ v m y, fun {m m'} a y ↦ SSet.piObj_ext fun c ↦ ?_⟩,
    fun {m} y ↦ SSet.piObj_ext fun c ↦ (hv m y.1 c).trans (hgt c.1 y c.2),
    fun y hy ↦ SSet.isEquivalenceEdge_pi _ fun c ↦ ?_⟩
  · refine (π_cellProduct_map (A := A) (NerveSection.lastHom (𝟙 (nerve (CornerVertex p))) a y) c
      (v m' ((nerve (CornerVertex p)).map a y))).trans ?_
    refine ((hv _ _ ⟨c.1, mem_cells_map Kl Kr a y c.2⟩).trans ((hg c.1 a y c.2).trans ?_))
    refine (congrArg ((A c.1).map a) (hv _ y c).symm).trans ?_
    exact (NatTrans.naturality_apply (Pi.π (fun c : cells Kl Kr
      (y : ComposableArrows (CornerVertex p) m.unop.len).right ↦ A c.1) c) a (v m y)).symm
  · refine SSet.isEquivalenceEdge_of_edge_eq ?_ (hge c.1 y c.2 hy)
    exact (hv _ y c).symm

end Canon.CornerVertex
