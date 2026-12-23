/-
One cell around a band whose rim is the word of a subdivided plane tree.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.BandTreeEquiv
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.AssociatorSpheres
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ChainTurns
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ErasureChainExists
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.TreeWordSphere

/-!
# Subdivided plane trees as rims of bands

When the rim of one cell around a band runs around a plane tree whose edges and loops are
subdivided, erasing the inner vertices of the paths leaves the tree sphere.  All conditions are
conditions on the shape, the pairing and the list of erased sides, so they hold for every
decomposition into one cell around a band of that shape.

## Main definitions

* `IsKeptSide`: the side is left by the erasures.
* `IsTreePathShape`: the rim is the word of a subdivided tree.

## Main results

* `IsTreePathShape.isTreeSphere_of_chain`: a chain at the listed sides leaves the tree sphere.
* `IsTreePathShape.exists_tree`: the erasures leave the tree sphere, with its block.
-/

universe w v u t

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory hiding SimpleClass
open MonoidalCategory Autonomous TensorCat StringNet
open TuraevViro.Excision (leftDualColours)

namespace TreeShape

variable {ι ι' : Type t} (s : ι → ι) (s' : ι' → ι') (j : ι → ι')

/-- Branches that close up are carried to such branches. -/
theorem paired_map {fl : ι → ι} {fl' : ι' → ι'} : ∀ (T : TreeShape) (n : ℕ) {i : ι} {i' : ι'},
    (∀ m < T.len n, j (s^[m] i) = s'^[m] i') → T.Paired s fl i →
    (∀ x ∈ T.spikes s i, fl' (j x) = j (fl x)) → T.Paired s' fl' i'
  | nil, _, _, _, _, _, _ => trivial
  | leaf r, n, _, _, hj, hp, hf =>
    paired_map r n (fun m hm => hj (m + 1) (by simp only [len]; omega)) hp hf
  | spike a r, n, i, _, hj, hp, hf =>
    ⟨paired_map a _ (map_branch s s' j hj) hp.1 fun x hx =>
        hf x (List.mem_cons_of_mem _ (List.mem_append_left _ hx)),
      paired_map r n (map_rest s s' j hj) hp.2.1 fun x hx =>
        hf x (List.mem_cons_of_mem _ (List.mem_append_right _ hx)),
      ((map_last s s' j a (r.len n) (map_branch s s' j hj)).symm.trans
        ((congrArg j hp.2.2).trans (hf i List.mem_cons_self).symm)).trans
          (congrArg fl' (hj 0 (by simp only [len]; omega)))⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The product of the colours depends only on those of the leaves. -/
theorem block_congr {z z' : ι → Center C} : ∀ (T : TreeShape) (i : ι),
    (∀ x ∈ T.leaves s i, z x = z' x) → T.block s z i = T.block s z' i
  | nil, _, _ => rfl
  | leaf r, i, h => congrArg₂ (· ⊗ ·) (h i List.mem_cons_self)
      (block_congr r _ fun x hx => h x (List.mem_cons_of_mem _ hx))
  | spike a r, _, h => congrArg₂ (· ⊗ ·)
      (block_congr a _ fun x hx => h x (List.mem_append_left _ hx))
      (block_congr r _ fun x hx => h x (List.mem_append_right _ hx))

end TreeShape

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {Rm : Type t} {κ : Type t} (S : BandShape C Rm κ) (pair : Rm → Rm) (l : List Rm)

/-- The side `b` of the rim is at none of the vertices erased at the sides `l`: it is none of
these sides and none of their partners around these vertices. -/
def IsKeptSide (b : Rm) : Prop :=
  b ∉ l ∧ ∀ a ∈ l, pair (S.next a) ≠ S.next a → b ≠ pair (S.next a)

open Classical in
/-- The rim read backwards from `b₀` is the word of the tree `T` with its edges and loops
subdivided: the sides `l` are at the inner vertices of the paths, each of which is left by two
darts with one orientation along the path; the successor `σ` reads the kept sides, the branches
close up with the partner `p`, the paths join an edge to its partner and the loop of the leaf `b`
runs around the disc `d b`, once around each disc. -/
structure IsTreePathShape (b₀ : Rm) (T : TreeShape) (σ p : Rm → Rm) (d : Rm → κ) : Prop where
  valency : ∀ a ∈ l,
    (pair (S.next a) ≠ S.next a ∧ pair a ≠ a ∧ pair (S.next (pair (S.next a))) = a) ∨
      (pair (S.next a) = S.next a ∧ ∃ c u v, S.side c = u ++ a :: S.next a :: v)
  ne_rot : ∀ a ∈ l, pair (S.next a) ≠ a
  sign_eq : ∀ a ∈ l, S.sign (S.next a) = S.sign a
  nodup : l.Nodup ∧ ∀ a ∈ l, ∀ a' ∈ l, pair (S.next a) ≠ S.next a → a' ≠ pair (S.next a)
  head_ne : ∀ i, ∀ a ∈ l, (S.side i).head? ≠ some (S.next a)
  root_kept : IsKeptSide S pair l b₀
  path : ∀ (u : List Rm) (a : Rm) (v : List Rm), l = u ++ a :: v →
    (∃ a' ∈ u, S.next a' = a) ∨ ((∀ a' ∈ l, S.next a' ≠ a) ∧ (pair a ≠ a → pair a ∉ l))
  word : (List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀)).filter
      (fun b => decide (IsKeptSide S pair l b)) = List.iterate σ b₀ (T.len 0)
  paired : T.Paired σ p b₀
  spike : ∀ b ∈ T.spikes σ b₀, pair b ≠ b ∧ ∃ n, (⇑S.next)^[n] (pair b) = p b ∧
    ∀ m < n, ¬IsKeptSide S pair l ((⇑S.next)^[m] (pair b))
  leaf : ∀ b ∈ T.leaves σ b₀, ∃ h rest, S.side (d b) = h :: rest ∧
    (∀ x ∈ rest, ∃ a ∈ l, S.next a = x) ∧
      ∃ n, (⇑S.next)^[n] h = b ∧ ∀ m < n, ¬IsKeptSide S pair l ((⇑S.next)^[m] h)
  covered : ∀ i, ∃ b ∈ T.leaves σ b₀, d b = i

variable {S pair l} {b₀ : Rm} {T : TreeShape} {σ p : Rm → Rm} {d : Rm → κ} [Finite Rm]

namespace IsOneCellBand

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
  {j : Rm → D} {disc : κ → F} (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc)
include h

/-- The next dart around the vertex of a side of the rim. -/
theorem rot_rim (a : Rm) : M.rot (j a) = M.flip (j (S.next a)) :=
  (congrArg M.rot (h.step_rim a)).symm.trans (M.rot.apply_symm_apply _)

/-- The far side of a side along a disc is in the cell of the disc. -/
theorem face_flip_side {i : κ} {x : Rm} (hx : x ∈ S.side i) :
    M.face (M.flip (j x)) = disc i := by
  have hm : M.flip (j x) ∈ walk M (base.1 (disc i)) := by
    rw [← h.band.side_eq]
    exact List.mem_map_of_mem hx
  exact ((mem_walk_iff M _ _).1 hm).trans (base.2 _)

/-- The sides along the discs have no partners. -/
theorem pair_side {i : κ} {x : Rm} (hx : x ∈ S.side i) : pair x = x := by
  by_contra hne
  have := h.face_flip_side hx
  rw [h.flip_pair x hne] at this
  exact Option.some_ne_none _
    ((h.band.colour_eq i).symm.trans (this ▸ h.band.cutRim.face_rim (pair x)))

/-- The first side of a disc is across its first side of the rim. -/
theorem exists_side_head (i : κ) :
    ∃ x rest, S.side i = x :: rest ∧ base.1 (disc i) = M.flip (j x) := by
  have e := h.band.side_eq i
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
    (walk_period_pos (M := M) (base.1 (disc i))).ne'
  have hw : ∃ rest, walk M (base.1 (disc i)) = base.1 (disc i) :: rest :=
    ⟨_, by rw [walk, hm]; rfl⟩
  obtain ⟨rest, hw⟩ := hw
  rcases hs : S.side i with _ | ⟨x, xs⟩
  · rw [hs, List.map_nil, hw] at e
    exact absurd e (List.cons_ne_nil _ _).symm
  · rw [hs, List.map_cons, hw, List.cons.injEq] at e
    exact ⟨x, xs, rfl, e.1.symm⟩

/-- A side of the rim is no side of a disc. -/
theorem ne_flip_side (a : Rm) {b : Rm} (hb : pair b = b) : j a ≠ M.flip (j b) := fun e =>
  h.flip_self b hb (e ▸ h.band.cutRim.face_rim a)

/-- The sides that are left are those whose darts are left. -/
theorem isKeptSide_iff (b : Rm) :
    IsKeptSide S pair l b ↔ ∀ v ∈ l.map j, j b ≠ v ∧ j b ≠ M.rot v := by
  have hinj := h.band.cutRim.injective
  simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, h.rot_rim,
    hinj.ne_iff, IsKeptSide]
  refine ⟨fun ⟨h₁, h₂⟩ a ha => ⟨fun e => h₁ (e ▸ ha), fun e => ?_⟩,
    fun h₁ => ⟨fun hb => (h₁ b hb).1 rfl, fun a ha hne e => (h₁ a ha).2 ?_⟩⟩
  · by_cases hd : pair (S.next a) = S.next a
    · exact h.ne_flip_side b hd e
    · exact h₂ a ha hd (hinj (e.trans (h.flip_pair _ hd)))
  · rw [h.flip_pair _ hne, e]

end IsOneCellBand

open Classical in
/-- The first sides of one cell around the band avoid the erased vertices. -/
theorem IsTreePathShape.base_ne (hS : IsTreePathShape S pair l b₀ T σ p d)
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) (f : F) :
    ∀ v ∈ l.map j, base.1 f ≠ v ∧ base.1 f ≠ M.rot v := by
  intro v hv'
  have hkeep := h.isKeptSide_iff (l := l)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
  by_cases hf : Y f = none
  · obtain rfl := h.eq_of_none f _ hf (h.band.cutRim.face_rim b₀)
    rw [h.base_root]
    exact (hkeep b₀).1 hS.root_kept _ (List.mem_map_of_mem ha)
  · obtain ⟨i, rfl⟩ := h.band.exists_disc f hf
    obtain ⟨x, rest, hs, hb⟩ := h.exists_side_head i
    rw [hb, h.rot_rim]
    exact ⟨(h.ne_flip_side a (h.pair_side (hs ▸ List.mem_cons_self : x ∈ S.side i))).symm,
      fun e => hS.head_ne i a ha
        (by rw [hs, List.head?_cons, h.band.cutRim.injective (M.flip.injective e)])⟩

open Classical in
/-- **A chain at the listed sides leads to the tree sphere**: the word of the tree is read from the
kept sides, and the colour across a leaf is that of its disc. -/
theorem IsTreePathShape.isTreeSphere_of_chain (hS : IsTreePathShape S pair l b₀ T σ p d)
    {D V E F D₁ V₁ E₁ F₁ : Type t} [Finite D] [Finite D₁] {M : CombinatorialMapB D V E F}
    {o : Orientation M} {base : {b : F → D // ∀ f, M.face (b f) = f}}
    {Y : F → Option (Center C)} {Γ : Set E} {j : Rm → D} {disc : κ → F}
    (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) {q : Orientation M}
    {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {o₁ : Orientation M₁} {base₁ : F₁ → D₁}
    {Z₁ : F₁ → Option (Center C)} {ι : D₁ → D}
    {L : extendedSpace k C M q base.1 (leftDualColours Y) →ₗ[k]
      extendedSpace k C M₁ o₁ base₁ Z₁}
    (P : VertexChain k M q base.1 (leftDualColours Y) M₁ o₁ base₁ Z₁ ι (l.map j) L) :
    ∃ (f₀ : F₁) (_ : IsTreeSphere M₁ base₁ Z₁ f₀ T),
      (∀ m < T.len 0, ι ((⇑(M₁.rot⁻¹ * M₁.flip))^[m] (base₁ f₀)) = j (σ^[m] b₀)) ∧
      (∀ m < T.len 0, σ^[m] b₀ ∈ T.leaves σ b₀ →
        Z₁ (M₁.face (M₁.flip ((⇑(M₁.rot⁻¹ * M₁.flip))^[m] (base₁ f₀)))) =
          leftDualColours (fun i => some (S.colour i)) (d (σ^[m] b₀))) ∧
      treeObject M₁ base₁ Z₁ f₀ T = (T.block σ
        (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀ :
          DrinfeldCenter C) := by
  have hinj := h.band.cutRim.injective
  have hnone : ∀ b, Y (M.face (j b)) = none := fun b => h.band.cutRim.face_rim b
  have hrotj := h.rot_rim
  have hdiscface := fun i x hx => h.face_flip_side (i := i) (x := x) hx
  have hside := fun i x hx => h.pair_side (i := i) (x := x) hx
  have hhead := h.exists_side_head
  have hne_disc := fun a b hb => h.ne_flip_side a (b := b) hb
  have hkeep := h.isKeptSide_iff (l := l)
  have hιinj := VertexChain.injective k P
  have hrange : ∀ b, j b ∈ Set.range ι ↔ IsKeptSide S pair l b := fun b =>
    (P.mem_range_iff k _).trans (hkeep b).symm
  obtain ⟨x₀, hx₀⟩ := (hrange b₀).2 hS.root_kept
  set f₀ := M₁.face x₀
  have hroot : ι (base₁ f₀) = j b₀ := by
    rw [← P.base_eq k base.2 f₀, (P.face_eq_iff k _ _).1 (P.face_base' k base.2 f₀), hx₀,
      h.base_root]
  have hx₀' : base₁ f₀ = x₀ := hιinj (hroot.trans hx₀.symm)
  have hord : Z₁ f₀ = none := by
    rw [← P.colour_eq k base.2 f₀, hroot, leftDualColours, hnone]
    rfl
  -- the word
  set s := ⇑(M₁.rot⁻¹ * M₁.flip)
  have hsj : ∀ n b, (⇑(M.rot⁻¹ * M.flip))^[n] (j b) = j ((⇑S.next⁻¹)^[n] b) := fun n b => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
      obtain ⟨c, hc⟩ := S.next.surjective ((⇑S.next⁻¹)^[n] b)
      rw [← hc, h.step_rim]
      exact congrArg j (S.next.symm_apply_apply c).symm
  have hperiod : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (j b₀) =
      Function.minimalPeriod (⇑S.next⁻¹) b₀ :=
    Function.minimalPeriod_eq_minimalPeriod_iff.2 fun n =>
      ⟨fun e => hinj ((hsj n b₀).symm.trans e), fun e => (hsj n b₀).trans (congrArg j e)⟩
  have hwalk : (walk M₁ x₀).map ι = (List.iterate σ b₀ (T.len 0)).map j := by
    rw [P.map_walk k, hx₀, walk, hperiod, ← hS.word,
      show List.iterate (⇑(M.rot⁻¹ * M.flip)) (j b₀) (Function.minimalPeriod (⇑S.next⁻¹) b₀) =
        (List.iterate (⇑S.next⁻¹) b₀ (Function.minimalPeriod (⇑S.next⁻¹) b₀)).map j from
        (TreeShape.map_iterate _ _ j fun m _ => (hsj m b₀).symm).symm, List.filter_map]
    exact congrArg _ (List.filter_congr fun b _ => decide_eq_decide.2 (hrange b))
  have hlen : Function.minimalPeriod s x₀ = T.len 0 := by
    have e := congrArg List.length hwalk
    rwa [List.length_map, List.length_map, walk, List.length_iterate, List.length_iterate] at e
  let z : Rm → D₁ := fun b => if hb : IsKeptSide S pair l b then ((hrange b).2 hb).choose else x₀
  have hz : ∀ b, IsKeptSide S pair l b → ι (z b) = j b := fun b hb => by
    simp only [z, dif_pos hb]
    exact ((hrange b).2 hb).choose_spec
  have hσkept : ∀ b ∈ List.iterate σ b₀ (T.len 0), IsKeptSide S pair l b := fun b hb => by
    rw [← hS.word] at hb
    exact of_decide_eq_true (List.mem_filter.1 hb).2
  have hzσ : ∀ m < T.len 0, z (σ^[m] b₀) = s^[m] x₀ := fun m hm => by
    have hk : IsKeptSide S pair l (σ^[m] b₀) :=
      hσkept _ (List.mem_iterate.2 ⟨m, hm, rfl⟩)
    refine hιinj ((hz _ hk).trans ?_)
    have := List.getElem_of_eq hwalk (i := m)
      (by rw [List.length_map, walk, List.length_iterate]; exact hlen.symm ▸ hm)
    simp only [List.getElem_map, walk, List.getElem_iterate] at this
    exact this.symm
  have hword := T.word_perm (s := σ) (fl := p) 0 b₀ hS.paired
  have hleafK : ∀ b ∈ T.leaves σ b₀, IsKeptSide S pair l b := fun b hb =>
    hσkept b (hword.mem_iff.2 (List.mem_append_left _ hb))
  have hspikeK : ∀ b ∈ T.spikes σ b₀, IsKeptSide S pair l b ∧ IsKeptSide S pair l (p b) :=
    fun b hb => ⟨hσkept b (hword.mem_iff.2 (List.mem_append_right _ (List.mem_append_left _ hb))),
      hσkept _ (hword.mem_iff.2 (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_map_of_mem hb)))))⟩
  -- the other ends
  have hpath : ∀ (x : D₁) (c b : Rm) n, M.flip (ι x) = j c → (⇑S.next)^[n] c = b →
      (∀ m < n, ¬IsKeptSide S pair l ((⇑S.next)^[m] c)) → IsKeptSide S pair l b →
      M₁.flip x = z b := by
    intro x c b n hc hn hm hb
    have hstep : ∀ m, (⇑(M.flip * M.rot))^[m] (j c) = j ((⇑S.next)^[m] c) := fun m => by
      induction m with
      | zero => rfl
      | succ m ih =>
        rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', Equiv.Perm.mul_apply,
          hrotj, M.flip_flip]
    exact P.flip_eq_of_path (n := n) (by rw [hc, hstep, hn, hz b hb])
      fun m hm' e => hm m hm' ((hrange _).1 (by rwa [hc, hstep] at e))
  -- the loops
  have hloop : ∀ b ∈ T.leaves σ b₀, walk M₁ (M₁.flip (z b)) = [M₁.flip (z b)] ∧
      M.face (ι (M₁.flip (z b))) = disc (d b) := by
    intro b hb
    obtain ⟨x, rest, hs, hrest, n, hn, hm⟩ := hS.leaf b hb
    obtain ⟨x', rest', hs', hbase⟩ := hhead (d b)
    obtain ⟨rfl, rfl⟩ := List.cons.inj (hs'.symm.trans hs)
    have hxp := hside (d b) x' (hs' ▸ List.mem_cons_self)
    obtain ⟨y, hy⟩ := (P.mem_range_iff k (M.flip (j x'))).2 (fun v hv' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv'
      rw [hrotj]
      exact ⟨(hne_disc a x' hxp).symm, fun e => hS.head_ne _ a ha
        (by rw [hs', List.head?_cons, hinj (M.flip.injective e)])⟩)
    have hfy : M₁.flip y = z b :=
      hpath y x' b n (by rw [hy, M.flip_flip]) hn hm (hleafK b hb)
    have hfz : M₁.flip (z b) = y := by rw [← hfy, M₁.flip_flip]
    rw [hfz, hy, hdiscface (d b) x' (hs' ▸ List.mem_cons_self)]
    refine ⟨List.map_injective_iff.2 hιinj ?_, rfl⟩
    rw [P.map_walk k, hy, List.map_singleton, hy, ← hbase, ← h.band.side_eq (d b), hs',
      List.map_cons, List.filter_cons, if_pos (by simpa using ⟨y, hy⟩), List.filter_eq_nil_iff.2 ?_,
      hbase]
    intro e he hmem
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 he
    obtain ⟨a, ha, rfl⟩ := hrest c hc
    exact ((P.mem_range_iff k _).1 (of_decide_eq_true hmem) _ (List.mem_map_of_mem ha)).2
      (hrotj a).symm
  have hface₀ : ∀ x, Y (M.face (ι x)) = none → M₁.face x = f₀ := fun x hx =>
    (P.face_eq_iff k x x₀).2 (h.eq_of_none _ _ hx (hx₀ ▸ hnone b₀))
  have hleaves : (T.leaves σ b₀).map z = T.leaves s x₀ :=
    TreeShape.map_leaves σ s z T 0 hzσ
  have hcolour : ∀ b ∈ T.leaves σ b₀, Z₁ (M₁.face (M₁.flip (z b))) =
      leftDualColours (fun i => some (S.colour i)) (d b) := fun b hb => by
    rw [← P.colour_eq k base.2, (P.face_eq_iff k _ _).1 (P.face_base' k base.2 _), (hloop b hb).2,
      leftDualColours, h.band.colour_eq]
  have hpaired : T.Paired s M₁.flip x₀ := TreeShape.paired_map σ s z T 0 hzσ hS.paired
    fun b hb => by
      obtain ⟨hne, n, hn, hm⟩ := hS.spike b hb
      exact hpath (z b) (pair b) (p b) n (by rw [hz b (hspikeK b hb).1, h.flip_pair b hne]) hn hm
        (hspikeK b hb).2
  have hcov : ∀ f, f ≠ f₀ → ∃ i ∈ T.leaves s x₀, M₁.face (M₁.flip i) = f := fun f hf => by
    obtain ⟨x, rfl⟩ := M₁.face_surjective f
    have hY : Y (M.face (ι x)) ≠ none := fun e => hf (hface₀ x e)
    obtain ⟨i, hi⟩ := h.band.exists_disc _ hY
    obtain ⟨b, hb, hbi⟩ := hS.covered i
    refine ⟨z b, hleaves ▸ List.mem_map_of_mem hb, (P.face_eq_iff k _ _).2 ?_⟩
    rw [(hloop b hb).2, hbi, hi]
  have hTree : IsTreeSphere M₁ base₁ Z₁ f₀ T := by
    refine isTreeSphere_of_word (P.face_base' k base.2) hord ?_ ?_ ?_ ?_ ?_ <;> rw [hx₀']
    · exact hlen
    · exact hpaired
    · rw [← hleaves]
      intro i hi
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
      exact (hloop b hb).1
    · rw [← hleaves]
      intro i hi e
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hi
      have e' := (P.face_eq_iff k _ x₀).1 e
      rw [(hloop b hb).2, hx₀] at e'
      exact Option.some_ne_none _ ((h.band.colour_eq _).symm.trans (e' ▸ hnone b₀))
    · exact hcov
  refine ⟨f₀, hTree, fun m hm => ?_, fun m hm hb => ?_, ?_⟩
  · rw [hx₀', ← hzσ m hm, hz _ (hσkept _ (List.mem_iterate.2 ⟨m, hm, rfl⟩))]
  · rw [hx₀', ← hzσ m hm]
    exact hcolour _ hb
  show treeBlock M₁ base₁ Z₁ f₀ T = _
  rw [show treeBlock M₁ base₁ Z₁ f₀ T =
    T.block s (fun i => treeColour (Z₁ (M₁.face (M₁.flip i)))) (base₁ f₀) from rfl, hx₀',
    ← TreeShape.block_map σ s z _ T 0 hzσ]
  exact TreeShape.block_congr σ T b₀ fun b hb => congrArg treeColour (hcolour b hb)

open Classical in
/-- **The erasures leave the tree sphere.**  This is the hypothesis on the shape in
`IsBandIn.exists_bandTreeEquiv`; the colours of the leaves are the left duals of those of their
discs, dualised in the centre. -/
theorem IsTreePathShape.exists_tree (hS : IsTreePathShape S pair l b₀ T σ p d)
    {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
    {base : {b : F → D // ∀ f, M.face (b f) = f}} {Y : F → Option (Center C)} {Γ : Set E}
    {j : Rm → D} {disc : κ → F} (h : IsOneCellBand k S pair b₀ M o base Y Γ j disc) :
    ∃ (D₁ V₁ E₁ F₁ : Type t) (_ : Finite D₁) (M₁ : CombinatorialMapB D₁ V₁ E₁ F₁)
      (o₁ : Orientation M₁) (base₁ : F₁ → D₁) (Z₁ : F₁ → Option (Center C)) (ι : D₁ → D)
      (L : extendedSpace k C M o base.1 (leftDualColours Y) →ₗ[k]
        extendedSpace k C M₁ o₁ base₁ Z₁) (f₀ : F₁) (_ : IsTreeSphere M₁ base₁ Z₁ f₀ T),
      VertexChain k M o base.1 (leftDualColours Y) M₁ o₁ base₁ Z₁ ι (l.map j) L ∧
        treeObject M₁ base₁ Z₁ f₀ T = (T.block σ
          (fun b => treeColour (leftDualColours (fun i => some (S.colour i)) (d b))) b₀ :
            DrinfeldCenter C) := by
  have hinj := h.band.cutRim.injective
  have hrotj := h.rot_rim
  have hne_disc := fun a b hb => h.ne_flip_side a (b := b) hb
  have hv : ∀ v ∈ l.map j, M.rot (M.rot v) = v ∧ M.rot v ≠ v ∧ o.1 (M.rot v) = !o.1 v := by
    rintro _ hv
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
    refine ⟨?_, fun e => ?_, ?_⟩
    · rcases hS.valency a ha with ⟨h₁, h₂, h₃⟩ | ⟨h₁, i, u, v, hs⟩
      · have h₄ : pair (S.next (pair (S.next a))) ≠ S.next (pair (S.next a)) := fun e => by
          rw [h₃] at e
          rw [← e] at h₃
          exact h₂ h₃
        rw [hrotj, h.flip_pair _ h₁, hrotj, h.flip_pair _ h₄, h₃]
      · have hit : ∀ m (hm : m < (S.side i).length), M.flip (j ((S.side i)[m])) =
            (⇑(M.rot⁻¹ * M.flip))^[m] (base.1 (disc i)) := fun m hm => by
          have e := List.getElem_of_eq (h.band.side_eq i) (i := m) (by simpa using hm)
          rw [List.getElem_map] at e
          exact e.trans (List.getElem_iterate ..)
        have hstep : (M.rot⁻¹ * M.flip) (M.flip (j a)) = M.flip (j (S.next a)) := by
          have e₁ := hit u.length (by simp [hs])
          have e₂ := hit (u.length + 1) (by simp [hs])
          simp only [hs, List.getElem_append_right, le_refl, Nat.sub_self,
            List.getElem_cons_zero] at e₁
          simp only [hs, List.getElem_append_right, Nat.le_add_right,
            Nat.add_sub_cancel_left, List.getElem_cons_succ, List.getElem_cons_zero] at e₂
          rw [e₂, Function.iterate_succ_apply', ← e₁]
        rw [hrotj, ← hstep, Equiv.Perm.mul_apply, M.flip_flip]
        exact M.rot.apply_symm_apply _
    · rw [hrotj] at e
      by_cases hd : pair (S.next a) = S.next a
      · exact hne_disc a _ hd e.symm
      · rw [h.flip_pair _ hd] at e
        exact hS.ne_rot a ha (hinj e)
    · rw [hrotj, h.band.sign_eq, hS.sign_eq a ha]
      have := o.2 (j a)
      rw [h.band.sign_eq] at this
      rw [← this]
  obtain ⟨D₁, V₁, E₁, F₁, _, M₁, o₁, base₁, Z₁, ι, L, P⟩ := exists_vertexChain k M o base.1 base.2
    (leftDualColours Y) (l.map j) hv (by
      rw [List.map_map]
      refine (List.nodup_map_iff_inj_on hS.nodup.1).2 fun a ha a' ha' e => ?_
      obtain ⟨n, hn⟩ := ((M.vert_eq_iff _ _).1 e).exists_nat_pow_eq
      obtain ⟨hrr, -, -⟩ := hv _ (List.mem_map_of_mem ha)
      have horb : ∀ m, (M.rot ^ m) (j a) = j a ∨ (M.rot ^ m) (j a) = M.rot (j a) := fun m => by
        induction m with
        | zero => exact Or.inl rfl
        | succ m ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          rcases ih with e | e <;> rw [e]
          exacts [Or.inr rfl, Or.inl hrr]
      rcases horb n with e' | e' <;> rw [hn] at e'
      · exact (hinj e').symm
      · rw [hrotj] at e'
        by_cases hd : pair (S.next a) = S.next a
        · exact absurd e' (hne_disc a' _ hd)
        · exact absurd (hinj (e'.trans (h.flip_pair _ hd))) (hS.nodup.2 a ha a' ha' hd))
    (hS.base_ne h)
    (fun u v w hl => by
      obtain ⟨u₀, r₀, hl₀, rfl, hr⟩ := List.map_eq_append_iff.1 hl
      obtain ⟨a, w₀, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.1 hr
      rcases hS.path u₀ a w₀ hl₀ with ⟨a', ha', e⟩ | ⟨h₁, h₂⟩
      · exact Or.inr ⟨_, List.mem_map_of_mem ha', by rw [hrotj, e]⟩
      · refine Or.inl fun v hv' => ?_
        obtain ⟨a', ha', rfl⟩ := List.mem_map.1 hv'
        refine ⟨fun e => ?_, fun e => h₁ a' ha' (hinj (M.flip.injective (e.trans (hrotj a')))).symm⟩
        by_cases hd : pair a = a
        · exact hne_disc a' a hd e.symm
        · exact h₂ hd (hinj ((h.flip_pair a hd).symm.trans e) ▸ ha'))
  obtain ⟨f₀, hT, -, -, hblock⟩ := hS.isTreeSphere_of_chain h P
  exact ⟨D₁, V₁, E₁, F₁, ‹_›, M₁, o₁, base₁, Z₁, ι, L, f₀, hT, P, hblock⟩

end ShortProofs.TuraevViroExtended
