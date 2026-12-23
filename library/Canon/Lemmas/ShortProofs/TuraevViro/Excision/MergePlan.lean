/-
Ordinary 2-cells merged one after another by the erasure of the edges between them.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.EdgeErasure
import Canon.Lemmas.StringNet.RebaseTrans

/-!
# Plans for merging 2-cells

A band of 2-cells is turned into one 2-cell by erasing the edges between them one after another.
A plan for this is written on a type of darts of the band alone, with the list of the sides of
every 2-cell of the band; it determines the vertex of the merged 2-cell from the vertices of the
2-cells of the band and the signs and colours of their sides, so that two surfaces with the same
band merge it alike.

* `TuraevViro.Excision.MergePlan`, `MergePlan.vertex`: plans and their merged vertices.
* `TuraevViro.Excision.MergePlan.IsBand`, `MergePlan.IsMerged`: a band in a cell decomposition,
  and a decomposition in which it is merged.
* `TuraevViro.Excision.MergePlan.mergedVertices`: the vertices with the band merged.
-/

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

universe w v u t s

noncomputable section

namespace TuraevViro.Excision

/-- A way to merge some of the lists of sides `word j` into one list. -/
inductive MergePlan {α : Type t} {J : Type s} (word : J → List α) : List α → Type (max t s)
  /-- Start with one 2-cell. -/
  | start (j : J) : MergePlan word (word j)
  /-- Start the merged 2-cell at another side. -/
  | turn (L₁ L₂ : List α) (P : MergePlan word (L₁ ++ L₂)) : MergePlan word (L₂ ++ L₁)
  /-- Erase the edge whose sides are the first side of the merged 2-cell and a side of another
  one. -/
  | merge {a : α} {L : List α} (j : J) (R₁ : List α) (b : α) (R₂ : List α)
      (h : word j = R₁ ++ b :: R₂) (P : MergePlan word (a :: L)) :
      MergePlan word (L ++ (R₂ ++ R₁))

namespace MergePlan

variable {α : Type t} {J : Type s} {word : J → List α}

/-- The 2-cells used by a plan. -/
def faces {L : List α} : MergePlan word L → List J
  | .start j => [j]
  | .turn _ _ P => P.faces
  | .merge j _ _ _ _ P => j :: P.faces

/-- The pairs of sides of the edges erased by a plan. -/
def spokes {L : List α} : MergePlan word L → List (α × α)
  | .start _ => []
  | .turn _ _ P => P.spokes
  | @MergePlan.merge _ _ _ a _ _ _ b _ _ P => (a, b) :: P.spokes

/-- The sides of the merged 2-cell are sides of the 2-cells used. -/
theorem exists_mem_word {L : List α} (P : MergePlan word L) {x : α} (hx : x ∈ L) :
    ∃ j ∈ P.faces, x ∈ word j := by
  induction P with
  | start j => exact ⟨j, List.mem_singleton_self j, hx⟩
  | turn L₁ L₂ P ih => exact ih (List.perm_append_comm.mem_iff.1 hx)
  | merge j R₁ b R₂ h P ih =>
    rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨i, hi, hi'⟩ := ih (List.mem_cons_of_mem _ hx)
      exact ⟨i, List.mem_cons_of_mem _ hi, hi'⟩
    · refine ⟨j, List.mem_cons_self, ?_⟩
      rw [h]
      exact List.perm_append_comm.mem_iff.1
        (List.mem_cons_of_mem b hx : x ∈ (b :: R₂) ++ R₁)

/-- The sides of the erased edges are sides of the 2-cells used. -/
theorem exists_mem_word_spoke {L : List α} (P : MergePlan word L) {p : α × α}
    (hp : p ∈ P.spokes) : (∃ j ∈ P.faces, p.1 ∈ word j) ∧ ∃ j ∈ P.faces, p.2 ∈ word j := by
  induction P with
  | start j => exact absurd hp List.not_mem_nil
  | turn L₁ L₂ P ih => exact ih hp
  | merge j R₁ b R₂ h P ih =>
    rcases List.mem_cons.1 hp with rfl | hp
    · obtain ⟨i, hi, hi'⟩ := P.exists_mem_word List.mem_cons_self
      refine ⟨⟨i, List.mem_cons_of_mem _ hi, hi'⟩, j, List.mem_cons_self, ?_⟩
      simp [h]
    · obtain ⟨⟨i, hi, hi'⟩, i₂, hi₂, hi₂'⟩ := ih hp
      exact ⟨⟨i, List.mem_cons_of_mem _ hi, hi'⟩, i₂, List.mem_cons_of_mem _ hi₂, hi₂'⟩

section Vertex

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [RightRigidCategory C]
  [PivotalCategoryB C] (σ : α → Bool) (X : α → C)

/-- The pairing across an edge with sides `a` and `b`, zero when they are not its two sides. -/
def spokePairing (a b : α) : signed (σ b) (X b) ⊗ signed (σ a) (X a) ⟶ 𝟙_ C :=
  open Classical in
  if h : σ b = !σ a ∧ X b = X a then
    eqToHom (congrArg₂ (fun c Z => signed c Z ⊗ signed (σ a) (X a)) h.1 h.2) ≫
      signedPairing (σ a) (X a)
  else 0

/-- **The vertex of the merged 2-cell**: the contraction of the vertices along the erased
edges. -/
def vertex (χ : ∀ j, 𝟙_ C ⟶ listObj (fun x => signed (σ x) (X x)) (word j)) {L : List α} :
    MergePlan word L → (𝟙_ C ⟶ listObj (fun x => signed (σ x) (X x)) L)
  | .start j => χ j
  | .turn L₁ L₂ P => turnList (fun x => signed (σ x) (X x)) L₁ L₂ rfl rfl (P.vertex χ)
  | @MergePlan.merge _ _ _ a L j R₁ b R₂ h P =>
    turnList (fun x => signed (σ x) (X x)) R₁ (b :: R₂) h
        (rfl : b :: (R₂ ++ R₁) = (b :: R₂) ++ R₁) (χ j) ≫
      contractLeg (spokePairing σ X a b) (P.vertex χ) ▷
        listObj (fun x => signed (σ x) (X x)) (R₂ ++ R₁) ≫
      (appIso (fun x => signed (σ x) (X x)) L (R₂ ++ R₁)).inv

end Vertex

section Band

variable {D V E F D' V' E' F' : Type t} [Finite D] [Finite D'] {L : List α}

/-- The plan describes a band of 2-cells of `M`: their sides are the given ones and the erased
edges join two different vertices. -/
structure IsBand (P : MergePlan word L) (M : CombinatorialMapB D V E F) (base : F → D)
    (emb : α → D) (cell : J → F) : Prop where
  cell_injective : Function.Injective cell
  nodup : P.faces.Nodup
  walk_eq : ∀ j, (word j).map emb = walk M (base (cell j))
  flip_eq : ∀ p ∈ P.spokes, M.flip (emb p.1) = emb p.2
  vert_ne : ∀ p ∈ P.spokes, M.vert (emb p.1) ≠ M.vert (emb p.2)

/-- The decomposition `M'` is `M` with the band merged into the 2-cell `f₀`: it has the darts off
the erased edges, and every other 2-cell `f'` has the sides of the 2-cell `keep f'` of `M`. -/
structure IsMerged (P : MergePlan word L) (M : CombinatorialMapB D V E F) (base : F → D)
    (emb : α → D) (cell : J → F) (M' : CombinatorialMapB D' V' E' F') (base' : F' → D')
    (ι : D' → D) (f₀ : F') (keep : F' → F) (em : E' → E) : Prop where
  injective : Function.Injective ι
  range_eq : Set.range ι = {x | ∀ p ∈ P.spokes, x ≠ emb p.1 ∧ x ≠ emb p.2}
  flip_apply : ∀ x, ι (M'.flip x) = M.flip (ι x)
  edge_apply : ∀ x, em (M'.edge x) = M.edge (ι x)
  face_base : ∀ f, M'.face (base' f) = f
  walk_merged : (walk M' (base' f₀)).map ι = L.map emb
  walk_kept : ∀ f, f ≠ f₀ → (walk M' (base' f)).map ι = walk M (base (keep f))
  keep_ne : ∀ f, f ≠ f₀ → ∀ j ∈ P.faces, keep f ≠ cell j

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [RightRigidCategory C]
  [PivotalCategoryB C] {P : MergePlan word L} {M : CombinatorialMapB D V E F} {base : F → D}
  {emb : α → D} {cell : J → F} {M' : CombinatorialMapB D' V' E' F'} {base' : F' → D'}
  {ι : D' → D} {f₀ : F'} {keep : F' → F} {em : E' → E}
  {o : Orientation M} {o' : Orientation M'} (ho : ∀ x, o'.1 x = o.1 (ι x))

omit [Preadditive C] [PivotalCategoryB C] in
/-- The legs of the sides kept are those of the old decomposition. -/
theorem IsMerged.leg_eq (h : P.IsMerged M base emb cell M' base' ι f₀ keep em)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (X : E → C) (x : D') :
    leg M' o' (fun e => X (em e)) x = leg M o X (ι x) := by
  simp only [leg, ho x, h.edge_apply x]

omit [Preadditive C] [PivotalCategoryB C] in
/-- The word of the merged 2-cell. -/
theorem IsMerged.word_merged (h : P.IsMerged M base emb cell M' base' ι f₀ keep em)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (X : E → C) :
    listObj (fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) L =
      boundaryWord M' o' base' (fun e => X (em e)) f₀ :=
  (listObj_eq_of_map (P := leg M o X) (fun _ => rfl) h.walk_merged.symm).trans
    (listObj_eq_of_map (h.leg_eq ho X) rfl).symm

omit [Preadditive C] [PivotalCategoryB C] in
/-- The word of another 2-cell. -/
theorem IsMerged.word_kept (h : P.IsMerged M base emb cell M' base' ι f₀ keep em)
    (ho : ∀ x, o'.1 x = o.1 (ι x)) (X : E → C) {f : F'} (hf : f ≠ f₀) :
    boundaryWord M o base X (keep f) = boundaryWord M' o' base' (fun e => X (em e)) f :=
  (listObj_eq_of_map (h.leg_eq ho X) (h.walk_kept f hf)).symm

/-- The vertices of the 2-cells of the band, read on the darts of the band. -/
def bandVertices (hP : P.IsBand M base emb cell) (Y : F → Option (Center C)) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) (j : J) :
    𝟙_ C ⟶ listObj (fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) (word j) :=
  discHollow Y ψ (cell j) ≫ eqToHom (listObj_eq_of_map
    (P' := fun x => signed (o.1 (emb x)) (X (M.edge (emb x)))) (P := leg M o X)
    (fun _ => rfl) (hP.walk_eq j)).symm

/-- The vertices with the band merged: the merged 2-cell has the merged vertex, the others keep
theirs. -/
def mergedVertices (hP : P.IsBand M base emb cell)
    (h : P.IsMerged M base emb cell M' base' ι f₀ keep em) (Y : F → Option (Center C))
    {Y' : F' → Option (Center C)} (hY₀ : Y' f₀ = none) (hYk : ∀ f, f ≠ f₀ → Y' f = Y (keep f))
    (X : E → C) (ψ : ∀ f, 𝟙_ C ⟶ discWord (Y f) (boundaryWord M o base X f)) (f : F') :
    𝟙_ C ⟶ discWord (Y' f) (boundaryWord M' o' base' (fun e => X (em e)) f) :=
  open Classical in
  if hf : f = f₀ then
    P.vertex (fun x => o.1 (emb x)) (fun x => X (M.edge (emb x))) (bandVertices hP Y X ψ) ≫
      eqToHom (by rw [hf, discWord_of_eq_none hY₀, h.word_merged ho X])
  else ψ (keep f) ≫ eqToHom (congrArg₂ discWord (hYk f hf).symm (h.word_kept ho X hf))

end Band

end MergePlan

end TuraevViro.Excision
