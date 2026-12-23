/-
Sums over the indices of directed strands.
-/
import Canon.Lemmas.DefectTQFT.Bord.Cofaces
import Canon.Lemmas.Supplements.TrivialRT.StrandTensors

/-!
# Directed strands of the dual graph

A ribbon graph dual to a triangulated surface has a strand across every edge.  Its two ends may
carry one basis index, a basis vector at one of them and one of the dual basis at the other, or two
basis indices that the copairing joins.

## Main definitions

* `Supplements.Ribbonisation.IsDirection`: directions of the strands of a bordism.
* `Supplements.Ribbonisation.IsLineState`: basis indices along the lines that fit together.

## Main results

* `Supplements.Ribbonisation.finsum_directed`: both ways give the same state sum.
* `Supplements.Ribbonisation.isDirection_of_disjoint`: directions from the order of the vertices.
-/

universe u

open Finset DefectTQFT DefectTQFT.StratifiedComplex DefectTQFT.Ribbonisation

noncomputable section

namespace Supplements.Ribbonisation

/-- Two sums over indices of strands and lines agree if the sums over the strands do. -/
theorem finsum_states {Q Y : Type*} [Fintype Q] [DecidableEq Q] [Finite Y] {R : Type*}
    [AddCommMonoid R] {r : Q → ℕ} {L : Y → Prop} {P P' : (Q → ℕ) → Prop} [DecidablePred P]
    [DecidablePred P'] {C C' : (∀ q, Fin (r q)) × Y → Prop}
    (hC : ∀ c, C c ↔ P (fun q => c.1 q) ∧ L c.2) (hC' : ∀ c, C' c ↔ P' (fun q => c.1 q) ∧ L c.2)
    {F F' : (Q → ℕ) → Y → R}
    (h : ∀ y, L y → ∑ α ∈ (Fintype.piFinset fun q => range (r q)) with P α, F α y =
      ∑ α ∈ (Fintype.piFinset fun q => range (r q)) with P' α, F' α y) :
    ∑ᶠ c : {c // C c}, F (fun q => c.1.1 q) c.1.2 =
      ∑ᶠ c : {c // C' c}, F' (fun q => c.1.1 q) c.1.2 := by
  classical
  let _ := Fintype.ofFinite Y
  have key : ∀ (P : (Q → ℕ) → Prop) [DecidablePred P] (C : (∀ q, Fin (r q)) × Y → Prop)
      (_ : ∀ c, C c ↔ P (fun q => c.1 q) ∧ L c.2) (F : (Q → ℕ) → Y → R),
      ∑ᶠ c : {c // C c}, F (fun q => c.1.1 q) c.1.2 =
        ∑ y with L y, ∑ α ∈ (Fintype.piFinset fun q => range (r q)) with P α, F α y := by
    intro P _ C hC F
    let _ := Fintype.ofFinite {c // C c}
    rw [finsum_eq_sum_of_fintype, ← sum_product' (f := fun y α => F α y)]
    refine sum_bij (fun c _ => (c.1.2, fun q => (c.1.1 q : ℕ))) (fun c _ => ?_)
      (fun c _ c' _ h => ?_) (fun p hp => ?_) fun _ _ => rfl
    · simpa using ((hC _).1 c.2).symm
    · obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Subtype.ext (Prod.ext (funext fun q => Fin.ext (congrFun h₂ q)) h₁)
    · obtain ⟨h₁, h₂⟩ := mem_product.1 hp
      obtain ⟨h₂, h₃⟩ := mem_filter.1 h₂
      exact ⟨⟨(fun q => ⟨p.2 q, mem_range.1 (Fintype.mem_piFinset.1 h₂ q)⟩, p.1), (hC _).2 ⟨h₃,
        (mem_filter.1 h₁).2⟩⟩, mem_univ _, rfl⟩
  rw [key P C hC, key P' C' hC']
  exact sum_congr rfl fun y hy => h y (mem_filter.1 hy).2

variable {k : Type u} [Field k] {P : Type (u + 1)} {K : StratifiedComplex (trivialRTLabels k P) 0}
  {M N : StratifiedComplex (trivialRTLabels k P) 1} {f g : ℕ → ℕ} {μ : EndFraming M}
  {ν : EndFraming N}

/-- The conditions on the basis indices along the lines. -/
def IsLineState (a : EndColouring M) (b : EndColouring N) (f g : ℕ → ℕ)
    (x : ∀ e : LineCell K, Fin 2 → Fin e.label.rank) : Prop :=
  (∀ e s (p : LineCell M), p.cell.image f = {vertex e s} → (x e s : ℕ) = a.2 p) ∧
    (∀ e s (p : LineCell N), p.cell.image g = {vertex e s} → (x e s : ℕ) = b.2 p) ∧
    ∀ e e' s s', vertex e s = vertex e' s' → (x e s : ℕ) = x e' s'

variable (M N f g) in
/-- The bordism `K` without points has the ends `M` and `N`, which `f` and `g` embed, and `δ`
chooses one of the two strands at every edge inside its surfaces, no strand at the incoming end, all
strands at the outgoing end and any strands at the lines. -/
structure IsDirection (δ : Strand K → Prop) : Prop where
  hasFacets : K.HasFacets (ends M N f g)
  injOn_in : Set.InjOn f M.vertices
  injOn_out : Set.InjOn g N.vertices
  label_in : ∀ s ∈ M.faces, K.label (s.image f) = M.label s
  label_out : ∀ s ∈ N.faces, K.label (s.image g) = N.label s
  label_ne : ∀ s x, K.label s ≠ some ⟨0, x⟩
  not_of_in : ∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → ¬ δ q
  of_out : ∀ (s : SurfaceCell N) (q : Strand K), s.cell.image g = q.2.1 → δ q
  iff_not : ∀ q q' : Strand K, q ≠ q' → q.2.1 = q'.2.1 → (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) →
    (δ q ↔ ¬ δ q')

variable {δ : Strand K → Prop}

/-- The surface of an edge is that of all triangles at it. -/
theorem label_eq_of_frontier (hK : K.Frontier) {q : Strand K} {σ : SurfaceLabel k}
    (h : K.label q.2.1 = some ⟨2, σ⟩) : q.1.label = σ := by
  rcases hK q.1.label_eq q.2.2.1 h with h | h
  · exact (eq_of_heq (Sigma.mk.inj h).2).symm
  · exact absurd h (lt_irrefl _)

theorem IsDirection.label_eq (hδ : IsDirection M N f g δ) {q : Strand K} {σ : SurfaceLabel k}
    (h : K.label q.2.1 = some ⟨2, σ⟩) : q.1.label = σ :=
  label_eq_of_frontier hδ.hasFacets.frontier h

/-- A side of a triangle lies in a surface or in a line. -/
theorem IsDirection.exists_label (hδ : IsDirection M N f g δ) (q : Strand K) :
    (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ∨ ∃ e : LineCell K, e.cell = q.2.1 := by
  have hq : q.2.1 ∈ K.faces := K.isSome_of_subset (by rw [q.1.label_eq]; rfl) q.2.2.1
    (card_pos.1 (by rw [q.2.2.2]; norm_num))
  obtain ⟨⟨i, x⟩, hx⟩ := Option.isSome_iff_exists.1 (mem_faces.1 hq)
  have hi : i ≤ 2 := by
    rcases hδ.hasFacets.frontier q.1.label_eq q.2.2.1 hx with h | h
    · exact (congrArg Sigma.fst h).le
    · exact h.le
  match i, x, hx, hi with
  | 0, x, hx, _ => exact absurd hx (hδ.label_ne _ _)
  | 1, x, hx, _ => exact Or.inr ⟨LineCell.mk _ x hx q.2.2.2, rfl⟩
  | 2, x, hx, _ => exact Or.inl ⟨x, hx⟩

/-- A side of a triangle in a surface lies in an end, or another triangle has it too. -/
theorem IsDirection.exists_opposite (hδ : IsDirection M N f g δ) {q : Strand K}
    {σ : SurfaceLabel k} (h : K.label q.2.1 = some ⟨2, σ⟩) :
    (∃ s : SurfaceCell M, s.cell.image f = q.2.1) ∨ (∃ s : SurfaceCell N, s.cell.image g = q.2.1) ∨
      ∃ q' : Strand K, q' ≠ q ∧ q'.2.1 = q.2.1 := by
  by_cases hE : q.2.1 ∈ ends M N f g
  · have key : ∀ (O : StratifiedComplex (trivialRTLabels k P) 1) (e : ℕ → ℕ),
        Set.InjOn e O.vertices → (∀ s ∈ O.faces, K.label (s.image e) = O.label s) →
        ∀ s ∈ O.faces, s.image e = q.2.1 → ∃ t : SurfaceCell O, t.cell.image e = q.2.1 :=
      fun O e he hO s hs hq => ⟨SurfaceCell.mk s σ ((hO s hs).symm.trans (hq ▸ h)) (by
        rw [← card_image_of_injOn (he.mono fun v hv => mem_vertices_of_mem hs hv), hq, q.2.2.2]),
        hq⟩
    rcases hE with ⟨s, hs, hq⟩ | ⟨s, hs, hq⟩
    · exact Or.inl (key M f hδ.injOn_in hδ.label_in s hs hq)
    · exact Or.inr (Or.inl (key N g hδ.injOn_out hδ.label_out s hs hq))
  · obtain ⟨a, b, hab, hd, -⟩ := hδ.hasFacets.exists_two q.2.1 hE ⟨2, σ⟩ h q.2.2.2
    have key : ∀ c, c = a ∨ c = b → ∃ q' : Strand K, q'.1.cell = insert c q.2.1 ∧ q'.2.1 = q.2.1 :=
      fun c hc => by
        obtain ⟨h₁, h₂⟩ := (hd c).2 hc
        exact ⟨⟨SurfaceCell.mk (insert c q.2.1) σ (h₂.trans h) (by
          rw [card_insert_of_notMem h₁, q.2.2.2]), q.2.1, subset_insert _ _, q.2.2.2⟩, rfl, rfl⟩
    obtain ⟨qa, ha, ha'⟩ := key a (Or.inl rfl)
    obtain ⟨qb, hb, hb'⟩ := key b (Or.inr rfl)
    refine Or.inr (Or.inr ?_)
    by_cases hq : qa = q
    · refine ⟨qb, fun h' => hab ?_, hb'⟩
      have h₁ : insert a q.2.1 = insert b q.2.1 := ha.symm.trans ((hq.trans h'.symm) ▸ hb)
      have h₂ : a ∈ insert b q.2.1 := h₁ ▸ mem_insert_self a _
      exact (mem_insert.1 h₂).resolve_right ((hd a).2 (Or.inl rfl)).1
    · exact ⟨qa, hq, ha'⟩

theorem mem_faces_cell (s : SurfaceCell N) : s.cell ∈ N.faces :=
  mem_faces.2 (by rw [s.label_eq]; rfl)

theorem eq_of_image_cell (hg : Set.InjOn g N.vertices) {s s' : SurfaceCell N}
    (h : s.cell.image g = s'.cell.image g) : s = s' := by
  refine SurfaceCell.ext_cell (coe_injective ((hg.image_eq_image_iff ?_ ?_).1 ?_))
  · exact fun v hv => mem_vertices_of_mem (mem_faces_cell s) hv
  · exact fun v hv => mem_vertices_of_mem (mem_faces_cell s') hv
  · rw [← coe_image, h, coe_image]

/-- The index on a strand in a surface after its direction is forgotten, if the indices of the
triangles are `x`. -/
theorem IsDirection.exists_index (hδ : IsDirection M N f g δ) (b : EndColouring N)
    {x : Strand K → ℕ} (hx : ∀ q, x q < q.1.label.rank) {q : Strand K} {σ : SurfaceLabel k}
    (h : K.label q.2.1 = some ⟨2, σ⟩) :
    ∃ n < q.1.label.rank, (¬ δ q → n = x q) ∧
      (∀ s : SurfaceCell N, s.cell.image g = q.2.1 → n = b.1 s) ∧
      ∀ q' : Strand K, q' ≠ q → q'.2.1 = q.2.1 → δ q → n = x q' := by
  by_cases hq : δ q
  swap
  · exact ⟨x q, hx q, fun _ => rfl, fun s hs => absurd (hδ.of_out s q hs) hq,
      fun _ _ _ h => absurd h hq⟩
  rcases hδ.exists_opposite h with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨q', hne, he⟩
  · exact absurd hq (hδ.not_of_in s q hs)
  · refine ⟨b.1 s, ?_, absurd hq, fun s' hs' => ?_, fun q' hne he _ => ?_⟩
    · rw [hδ.label_eq (hs ▸ (hδ.label_out _ (mem_faces_cell s)).trans s.label_eq)]
      exact (b.1 s).2
    · rw [eq_of_image_cell hδ.injOn_out (hs'.trans hs.symm)]
    · exact absurd (hδ.of_out s q' (hs.trans he.symm))
        ((hδ.iff_not q q' hne.symm he.symm ⟨σ, h⟩).1 hq)
  · refine ⟨x q', ?_, absurd hq, fun s hs => ?_, fun q'' hne' he' _ => ?_⟩
    · rw [hδ.label_eq h, ← hδ.label_eq (q := q') (σ := σ) (he.symm ▸ h)]
      exact hx q'
    · exact absurd (hδ.of_out s q' (hs.trans he.symm))
        ((hδ.iff_not q q' hne.symm he.symm ⟨σ, h⟩).1 hq)
    · by_contra hx'
      have h₁ := (hδ.iff_not q q' hne.symm he.symm ⟨σ, h⟩).1 hq
      have h₂ := (hδ.iff_not q q'' hne'.symm he'.symm ⟨σ, h⟩).1 hq
      exact h₂ ((hδ.iff_not q'' q' (fun e => hx' (e ▸ rfl)) (he'.trans he.symm) ⟨σ, he' ▸ h⟩).2 h₁)

variable (g) in
/-- The copairings at the edges inside surfaces and in the outgoing end. -/
def edgeFactor (b : EndColouring N) (x : Strand K → ℕ) : k :=
  (∏ᶠ q : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
    (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
      q.1.1.1.label.coord (x q.1.2) (q.1.1.1.label.copairingVec (x q.1.1))) *
  ∏ᶠ q : {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1},
    q.1.2.1.label.coord (b.1 q.1.1) (q.1.2.1.label.copairingVec (x q.1.2))

/-- The factors at the strands in surfaces are those of the edges inside surfaces and in the
outgoing end. -/
theorem IsDirection.prod_surfaces [Fintype (Strand K)]
    [DecidablePred fun q : Strand K => ∃ σ, K.label q.2.1 = some ⟨2, σ⟩]
    (hδ : IsDirection M N f g δ) (b : EndColouring N) {x c : Strand K → ℕ}
    (hx : ∀ q, x q < q.1.label.rank)
    (hc : ∀ q σ, K.label q.2.1 = some ⟨2, σ⟩ → (¬ δ q → c q = x q) ∧
      (∀ s : SurfaceCell N, s.cell.image g = q.2.1 → c q = b.1 s) ∧
      ∀ q' : Strand K, q' ≠ q → q'.2.1 = q.2.1 → δ q → c q = x q') :
    ∏ q : Strand K with ∃ σ, K.label q.2.1 = some ⟨2, σ⟩,
      q.1.label.coord (x q) (strandVec q.1.label.toSurfaceAlgebra (δ q) (c q)) =
    edgeFactor g b x := by
  classical
  set m : Strand K → k := fun q =>
    q.1.label.coord (x q) (strandVec q.1.label.toSurfaceAlgebra (δ q) (c q)) with hm
  let Out (q : Strand K) : Prop := ∃ s : SurfaceCell N, s.cell.image g = q.2.1
  have hOut : ∀ q, Out q → ∃ σ, K.label q.2.1 = some ⟨2, σ⟩ := fun q ⟨s, hs⟩ =>
    ⟨s.label, hs ▸ (hδ.label_out _ (mem_faces_cell s)).trans s.label_eq⟩
  have hone : ∀ q, (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) → ¬ δ q → m q = 1 := by
    rintro q ⟨σ, h⟩ hq
    simp only [hm, strandVec, hq, if_false, (hc q σ h).1 hq]
    rw [coord_vec _ (hx q) (hx q), if_pos rfl]
  have hdual : ∀ q, δ q → m q = q.1.label.coord (c q) (q.1.label.copairingVec (x q)) := by
    intro q hq
    simp only [hm, strandVec, hq, if_true]
    exact coord_copairingVec_comm _ _ _
  have h₁ : ∏ q : Strand K with Out q, m q =
      ∏ᶠ q : {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1},
        q.1.2.1.label.coord (b.1 q.1.1) (q.1.2.1.label.copairingVec (x q.1.2)) := by
    rw [prod_subtype (p := Out) _ (by simp) m, ← finprod_eq_prod_of_fintype]
    refine (finprod_eq_of_bijective (fun p => ⟨p.1.2, p.1.1, p.2⟩) ⟨?_, ?_⟩ fun p => ?_).symm
    · rintro ⟨⟨s, q⟩, h⟩ ⟨⟨s', q'⟩, h'⟩ e
      obtain rfl : q = q' := congrArg Subtype.val e
      obtain rfl : s = s' := eq_of_image_cell hδ.injOn_out (h.trans h'.symm)
      rfl
    · rintro ⟨q, s, h⟩
      exact ⟨⟨(s, q), h⟩, rfl⟩
    · obtain ⟨σ, h⟩ := hOut p.1.2 ⟨p.1.1, p.2⟩
      rw [hdual _ (hδ.of_out _ _ p.2), (hc _ σ h).2.1 _ p.2]
  have h₂ : ∏ q : Strand K with (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ∧ ¬ Out q, m q =
      ∏ᶠ q : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
        (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
          q.1.1.1.label.coord (x q.1.2) (q.1.1.1.label.copairingVec (x q.1.1)) := by
    rw [← prod_filter_of_ne (p := δ) fun q hq h => by_contra fun hn =>
      h (hone q (mem_filter.1 hq).2.1 hn), filter_filter,
      prod_subtype (p := fun q => ((∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ∧ ¬ Out q) ∧ δ q) _
        (by simp) m, ← finprod_eq_prod_of_fintype]
    have hne : ∀ p : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
        (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
        δ p.1.1 ↔ ¬ δ p.1.2 := fun p =>
      hδ.iff_not _ _ (fun e => p.2.2.2.ne (by rw [e])) p.2.1 p.2.2.1
    refine (finprod_eq_of_bijective (fun p => if h : δ p.1.1 then
      ⟨p.1.1, ⟨p.2.2.1, fun ⟨s, hs⟩ => (hne p).1 h (hδ.of_out s _ (hs.trans p.2.1))⟩, h⟩ else
      ⟨p.1.2, ⟨p.2.1 ▸ p.2.2.1, fun ⟨s, hs⟩ => h (hδ.of_out s _ (hs.trans p.2.1.symm))⟩,
        not_not.1 fun h' => h ((hne p).2 h')⟩) ⟨?_, ?_⟩ fun p => ?_).symm
    · intro p p' e
      have huniq : ∀ q q' : Strand K, q.2.1 = q'.2.1 → (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) → ¬ δ q →
          ¬ δ q' → q = q' := fun q q' he h hq hq' =>
        by_contra fun hn => hq ((hδ.iff_not q q' hn he h).2 hq')
      have e' := congrArg Subtype.val e
      by_cases h : δ p.1.1 <;> by_cases h' : δ p'.1.1 <;>
        simp only [h, h', dif_pos, dif_neg, not_false_eq_true] at e'
      · exact Subtype.ext (Prod.ext e' (huniq _ _ (by rw [← p.2.1, e', p'.2.1]) (p.2.1 ▸ p.2.2.1)
          ((hne p).1 h) ((hne p').1 h')))
      · have := huniq _ _ (by rw [← p.2.1, e', p'.2.1]) (p.2.1 ▸ p.2.2.1) ((hne p).1 h) h'
        exact absurd p.2.2.2 (by rw [e', this]; exact p'.2.2.2.asymm)
      · have := huniq _ _ (by rw [p.2.1, e', p'.2.1]) p.2.2.1 h ((hne p').1 h')
        exact absurd p.2.2.2 (by rw [e', this]; exact p'.2.2.2.asymm)
      · exact Subtype.ext (Prod.ext (huniq _ _ (by rw [p.2.1, e', p'.2.1]) p.2.2.1 h h') e')
    · rintro ⟨q, ⟨⟨σ, h⟩, hn⟩, hq⟩
      obtain ⟨q', hne', he⟩ : ∃ q' : Strand K, q' ≠ q ∧ q'.2.1 = q.2.1 := by
        rcases hδ.exists_opposite h with ⟨s, hs⟩ | h' | h'
        exacts [absurd hq (hδ.not_of_in s q hs), absurd h' hn, h']
      have hq' : ¬ δ q' := (hδ.iff_not q q' hne'.symm he.symm ⟨σ, h⟩).1 hq
      rcases lt_trichotomy (toColex q.1.cell) (toColex q'.1.cell) with hlt | heq | hlt
      · exact ⟨⟨(q, q'), he.symm, ⟨σ, h⟩, hlt⟩, by simp [hq]⟩
      · exact absurd (strand_ext (SurfaceCell.ext_cell (toColex_inj.1 heq)) he.symm) hne'.symm
      · exact ⟨⟨(q', q), he, ⟨σ, he.symm ▸ h⟩, hlt⟩, by simp [hq']⟩
    · obtain ⟨σ, h⟩ := p.2.2.1
      have hl : p.1.1.1.label = p.1.2.1.label :=
        (hδ.label_eq h).trans (hδ.label_eq (p.2.1 ▸ h)).symm
      have hne' : p.1.1 ≠ p.1.2 := fun e => p.2.2.2.ne (by rw [e])
      by_cases hq : δ p.1.1
      · simp only [hq, dif_pos]
        rw [hdual _ hq, (hc _ σ h).2.2 _ hne'.symm p.2.1.symm hq]
      · have hq' : δ p.1.2 := not_not.1 fun h' => hq ((hne p).2 h')
        simp only [hq, dif_neg, not_false_eq_true]
        rw [hdual _ hq', (hc _ σ (p.2.1 ▸ h)).2.2 _ hne' p.2.1 hq', hl, coord_copairingVec_comm]
  rw [edgeFactor, ← h₁, ← h₂, ← prod_filter_mul_prod_filter_not _ Out, filter_filter,
    filter_filter, mul_comm]
  congr 2
  exact filter_congr fun q _ => ⟨fun h => h.2, fun h => ⟨hOut q h, h⟩⟩

/-- The sum over the indices of the directed strands, for given indices `x` of the triangles. -/
theorem IsDirection.sum_states [Fintype (Strand K)] [DecidableEq (Strand K)]
    [Fintype (LineCell K)] (hδ : IsDirection M N f g δ) (d : Framing K f g μ ν)
    (a : EndColouring M) (b : EndColouring N) (i j : LineCell K → ℕ) {x : Strand K → ℕ}
    (hx : ∀ q, x q < q.1.label.rank)
    {S : Finset (Strand K → ℕ)}
    (hS : ∀ α, α ∈ S ↔ (∀ q, α q < q.1.label.rank) ∧
      (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → α q = a.1 s) ∧
      (∀ (s : SurfaceCell N) (q : Strand K), s.cell.image g = q.2.1 → α q = b.1 s) ∧
      ∀ q q' : Strand K, q.2.1 = q'.2.1 → (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) → α q = α q')
    [Decidable (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → x q = a.1 s)] :
    ∑ α ∈ S, (∏ q : Strand K, q.1.label.coord (x q)
        (strandVec q.1.label.toSurfaceAlgebra (δ q) (α q))) *
      ∏ e : LineCell K, lineTensor d e (fun n =>
        strandVec (e.label.sheet n).surface.toSurfaceAlgebra (¬ δ (sheetStrand d e n))
          (α (sheetStrand d e n))) (i e) (j e) =
    if ∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → x q = a.1 s then
      edgeFactor g b x * ∏ e : LineCell K, lineTensor d e (fun n =>
        (e.label.sheet n).surface.copairingVec (x (sheetStrand d e n))) (i e) (j e)
    else 0 := by
  classical
  -- a summand that is not zero has the indices of the triangles where there is no dual vector
  have hzero : ∀ α ∈ S, (∏ q : Strand K, q.1.label.coord (x q)
      (strandVec q.1.label.toSurfaceAlgebra (δ q) (α q))) ≠ 0 → ∀ q, ¬ δ q → α q = x q := by
    intro α hα h q hq
    have h' := prod_ne_zero_iff.1 h q (mem_univ q)
    simp only [strandVec, hq, if_false] at h'
    rw [coord_vec _ (hx q) (((hS α).1 hα).1 q)] at h'
    exact (by_contra fun hn => h' (if_neg fun e => hn e.symm))
  split_ifs with hP
  swap
  · refine sum_eq_zero fun α hα => ?_
    by_contra h
    refine hP fun s q hs => ?_
    rw [← hzero α hα (left_ne_zero_of_mul h) q (hδ.not_of_in s q hs)]
    exact ((hS α).1 hα).2.1 s q hs
  -- the indices of the strands in surfaces
  have hc : ∀ q : Strand K, ∃ n, ∀ σ, K.label q.2.1 = some ⟨2, σ⟩ → n < q.1.label.rank ∧
      (¬ δ q → n = x q) ∧ (∀ s : SurfaceCell N, s.cell.image g = q.2.1 → n = b.1 s) ∧
      ∀ q' : Strand K, q' ≠ q → q'.2.1 = q.2.1 → δ q → n = x q' := by
    intro q
    by_cases h : ∃ σ, K.label q.2.1 = some ⟨2, σ⟩
    · obtain ⟨σ, h⟩ := h
      obtain ⟨n, hn⟩ := hδ.exists_index b hx h
      exact ⟨n, fun _ _ => hn⟩
    · exact ⟨0, fun σ hσ => absurd ⟨σ, hσ⟩ h⟩
  choose c hc using hc
  let ℓ : (Σ e : LineCell K, Fin e.label.size) → Strand K := fun p => sheetStrand d p.1 p.2
  have hℓ : Function.Injective ℓ := sheetStrand_injective d
  have hsurf : ∀ q : Strand K, (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) ↔ ¬ ∃ p, ℓ p = q := by
    intro q
    constructor
    · rintro ⟨σ, h⟩ ⟨p, rfl⟩
      exact label_sheetStrand d p.1 p.2 σ h
    · intro h
      refine (hδ.exists_label q).resolve_right fun ⟨e, he⟩ => h ?_
      obtain ⟨n, hn⟩ := exists_sheetStrand d he
      exact ⟨⟨e, n⟩, hn⟩
  obtain ⟨F, hin, hext⟩ : ∃ F : ((Σ e : LineCell K, Fin e.label.size) → ℕ) → Strand K → ℕ,
      (∀ z p, F z (ℓ p) = z p) ∧ ∀ z q, (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) → F z q = c q :=
    ⟨fun z => Function.extend ℓ z c, fun z p => hℓ.extend_apply _ _ p,
      fun z q hq => Function.extend_apply' _ _ _ ((hsurf q).1 hq)⟩
  rw [prod_lineTensor d δ hx, mul_sum]
  refine (sum_of_injOn F (fun z _ z' _ h => funext fun p => ?_) ?_ ?_ ?_).symm
  · rw [← hin z, h, hin]
  · intro z hz
    refine (hS _).2 ⟨fun q => ?_, fun s q hs => ?_, fun s q hs => ?_, fun q q' he hσ => ?_⟩
    · by_cases hq : ∃ p, ℓ p = q
      · obtain ⟨p, rfl⟩ := hq
        rw [hin, ← surface_sheet d p.1 p.2]
        exact mem_range.1 (Fintype.mem_piFinset.1 hz p)
      · obtain ⟨σ, h⟩ := (hsurf q).2 hq
        rw [hext z q ⟨σ, h⟩]
        exact (hc q σ h).1
    · have h : K.label q.2.1 = some ⟨2, s.label⟩ :=
        hs ▸ (hδ.label_in _ (mem_faces_cell s)).trans s.label_eq
      rw [hext z q ⟨_, h⟩, (hc q _ h).2.1 (hδ.not_of_in s q hs)]
      exact hP s q hs
    · have h : K.label q.2.1 = some ⟨2, s.label⟩ :=
        hs ▸ (hδ.label_out _ (mem_faces_cell s)).trans s.label_eq
      rw [hext z q ⟨_, h⟩, (hc q _ h).2.2.1 s hs]
    · obtain ⟨σ, h⟩ := hσ
      have h' : K.label q'.2.1 = some ⟨2, σ⟩ := he ▸ h
      rw [hext z q ⟨σ, h⟩, hext z q' ⟨σ, h'⟩]
      rcases eq_or_ne q q' with rfl | hne
      · rfl
      by_cases hq : δ q
      · rw [(hc q σ h).2.2.2 q' hne.symm he.symm hq,
          (hc q' σ h').2.1 ((hδ.iff_not q q' hne he ⟨σ, h⟩).1 hq)]
      · rw [(hc q σ h).2.1 hq, (hc q' σ h').2.2.2 q hne he
          (by_contra fun h'' => hq ((hδ.iff_not q q' hne he ⟨σ, h⟩).2 h''))]
  · intro α hα hn
    by_contra h
    have hz := hzero α hα (left_ne_zero_of_mul h)
    obtain ⟨hr, -, hout, hpair⟩ := (hS α).1 hα
    refine hn ⟨α ∘ ℓ, Fintype.mem_piFinset.2 fun p => mem_range.2 ?_, funext fun q => ?_⟩
    · rw [surface_sheet d p.1 p.2]
      exact hr (ℓ p)
    by_cases hq : ∃ p, ℓ p = q
    · obtain ⟨p, rfl⟩ := hq
      exact hin _ p
    obtain ⟨σ, h⟩ := (hsurf q).2 hq
    rw [hext _ q ⟨σ, h⟩]
    by_cases hδq : δ q
    swap
    · rw [(hc q σ h).2.1 hδq, hz q hδq]
    rcases hδ.exists_opposite h with ⟨s, hs⟩ | ⟨s, hs⟩ | ⟨q', hne, he⟩
    · exact absurd hδq (hδ.not_of_in s q hs)
    · rw [(hc q σ h).2.2.1 s hs, hout s q hs]
    · rw [(hc q σ h).2.2.2 q' hne he hδq, hpair q q' he.symm ⟨σ, h⟩,
        hz q' ((hδ.iff_not q q' hne.symm he.symm ⟨σ, h⟩).1 hδq)]
  · intro z _
    rw [← prod_filter_mul_prod_filter_not univ fun q : Strand K => ∃ σ, K.label q.2.1 = some ⟨2, σ⟩,
      ← hδ.prod_surfaces b hx (c := c) fun q σ h => (hc q σ h).2, mul_assoc]
    congr 1
    · exact prod_congr rfl fun q hq => by rw [hext z q (mem_filter.1 hq).2]
    congr 1
    · rw [show (univ.filter fun q : Strand K => ¬ ∃ σ, K.label q.2.1 = some ⟨2, σ⟩) =
        univ.image ℓ from ext fun q => by simp [hsurf], prod_image hℓ.injOn]
      exact prod_congr rfl fun p _ => by rw [hin]
    · refine prod_congr rfl fun e _ => ?_
      congr 1
      exact funext fun n => by rw [show sheetStrand d e n = ℓ ⟨e, n⟩ from rfl, hin]

/-- **Directed strands.**  The sum over one index for every strand, with dual basis vectors where
`δ` holds, is the sum over one index for every side of a triangle, with copairings at the edges
inside surfaces and in the outgoing end. -/
theorem finsum_directed (hδ : IsDirection M N f g δ) (d : Framing K f g μ ν) (a : EndColouring M)
    (b : EndColouring N) :
    ∑ᶠ c : {c : (∀ q : Strand K, Fin q.1.label.rank) ×
        (∀ e : LineCell K, Fin 2 → Fin e.label.rank) //
        (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → (c.1 q : ℕ) = a.1 s) ∧
        (∀ (s : SurfaceCell N) (q : Strand K), s.cell.image g = q.2.1 → (c.1 q : ℕ) = b.1 s) ∧
        (∀ q q' : Strand K, q.2.1 = q'.2.1 → (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) →
          (c.1 q : ℕ) = c.1 q') ∧ IsLineState a b f g c.2},
      (∏ᶠ t : SurfaceCell K, triangleTensor (ends M N f g) t fun i =>
        strandVec t.label.toSurfaceAlgebra (δ (side t i)) (c.1.1 (side t i))) *
      ∏ᶠ e : LineCell K, lineTensor d e (fun i =>
        strandVec (e.label.sheet i).surface.toSurfaceAlgebra (¬ δ (sheetStrand d e i))
          (c.1.1 (sheetStrand d e i))) (c.1.2 e 0) (c.1.2 e 1) =
    ∑ᶠ c : {c : (∀ q : Strand K, Fin q.1.label.rank) ×
        (∀ e : LineCell K, Fin 2 → Fin e.label.rank) //
        (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → (c.1 q : ℕ) = a.1 s) ∧
        IsLineState a b f g c.2},
      (∏ᶠ t : SurfaceCell K, triangleTensor (ends M N f g) t fun i =>
        t.label.vec (c.1.1 (side t i))) *
      (∏ᶠ q : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
        (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
          q.1.1.1.label.coord (c.1.1 q.1.2) (q.1.1.1.label.copairingVec (c.1.1 q.1.1))) *
      (∏ᶠ q : {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1},
        q.1.2.1.label.coord (b.1 q.1.1) (q.1.2.1.label.copairingVec (c.1.1 q.1.2))) *
      ∏ᶠ e : LineCell K, lineTensor d e (fun i => (e.label.sheet i).surface.copairingVec
        (c.1.1 (sheetStrand d e i))) (c.1.2 e 0) (c.1.2 e 1) := by
  classical
  have : Finite (Strand K) := Finite.of_surjective _ side_bijective.2
  let _ := Fintype.ofFinite (Strand K)
  let _ := Fintype.ofFinite (SurfaceCell K)
  let _ := Fintype.ofFinite (LineCell K)
  have hT : ∀ F : SurfaceCell K → k, ∏ᶠ t, F t = ∏ t, F t := finprod_eq_prod_of_fintype
  have hL : ∀ F : LineCell K → k, ∏ᶠ e, F e = ∏ e, F e := finprod_eq_prod_of_fintype
  simp only [hT, hL]
  refine finsum_states (r := fun q : Strand K => q.1.label.rank) (L := IsLineState a b f g)
    (P := fun α => (∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → α q = a.1 s) ∧
      (∀ (s : SurfaceCell N) (q : Strand K), s.cell.image g = q.2.1 → α q = b.1 s) ∧
      ∀ q q' : Strand K, q.2.1 = q'.2.1 → (∃ σ, K.label q.2.1 = some ⟨2, σ⟩) → α q = α q')
    (P' := fun α => ∀ (s : SurfaceCell M) (q : Strand K), s.cell.image f = q.2.1 → α q = a.1 s)
    (F := fun α y => (∏ t : SurfaceCell K, triangleTensor (ends M N f g) t fun i =>
        strandVec t.label.toSurfaceAlgebra (δ (side t i)) (α (side t i))) *
      ∏ e : LineCell K, lineTensor d e (fun i =>
        strandVec (e.label.sheet i).surface.toSurfaceAlgebra (¬ δ (sheetStrand d e i))
          (α (sheetStrand d e i))) (y e 0) (y e 1))
    (F' := fun x y => (∏ t : SurfaceCell K, triangleTensor (ends M N f g) t fun i =>
        t.label.vec (x (side t i))) *
      (∏ᶠ q : {q : Strand K × Strand K // q.1.2.1 = q.2.2.1 ∧
        (∃ σ, K.label q.1.2.1 = some ⟨2, σ⟩) ∧ toColex q.1.1.cell < toColex q.2.1.cell},
          q.1.1.1.label.coord (x q.1.2) (q.1.1.1.label.copairingVec (x q.1.1))) *
      (∏ᶠ q : {q : SurfaceCell N × Strand K // q.1.cell.image g = q.2.2.1},
        q.1.2.1.label.coord (b.1 q.1.1) (q.1.2.1.label.copairingVec (x q.1.2))) *
      ∏ e : LineCell K, lineTensor d e (fun i => (e.label.sheet i).surface.copairingVec
        (x (sheetStrand d e i))) (y e 0) (y e 1))
    (fun c => by simp only [and_assoc]) (fun c => Iff.rfl) fun y _ => ?_
  have hG := fun α : Strand K → ℕ => prod_triangleTensor (ends M N f g) fun q =>
    strandVec q.1.label.toSurfaceAlgebra (δ q) (α q)
  refine (sum_congr rfl fun α _ => congrArg (· * _) (hG α)).trans ?_
  simp only [sum_mul]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun x hx => ?_
  refine (sum_congr rfl fun α _ => mul_right_comm _ _ _).trans ((sum_mul _ _ _).symm.trans ?_)
  rw [hδ.sum_states d a b (fun e => y e 0) (fun e => y e 1)
    (fun q => mem_range.1 (Fintype.mem_piFinset.1 hx q)) fun α => by
      simp only [mem_filter, Fintype.mem_piFinset, mem_range], ite_mul, zero_mul]
  exact if_congr Iff.rfl (by rw [edgeFactor]; ring) rfl

/-- Strands may be directed by the order of the vertices of the edges that they cross: `δ` holds in
the outgoing end and for the strands inside whose triangle induces the negative sign on its side. -/
theorem isDirection_of_disjoint (hK : K.HasFacets (ends M N f g)) (hf : Set.InjOn f M.vertices)
    (hg : Set.InjOn g N.vertices) (hM : ∀ s ∈ M.faces, K.label (s.image f) = M.label s)
    (hN : ∀ s ∈ N.faces, K.label (s.image g) = N.label s)
    (hd : Disjoint (f '' M.vertices) (g '' N.vertices)) (h₀ : ∀ s x, K.label s ≠ some ⟨0, x⟩) :
    IsDirection M N f g fun q : Strand K => q.2.1 ∈ (·.image g) '' N.faces ∨
      q.2.1 ∉ ends M N f g ∧ K.orient q.1.cell * shuffleSign q.2.1 (q.1.cell \ q.2.1) = -1 where
  hasFacets := hK
  injOn_in := hf
  injOn_out := hg
  label_in := hM
  label_out := hN
  label_ne := h₀
  not_of_in s q hs := by
    rintro (⟨s', hs', h⟩ | h)
    · obtain ⟨v, hv⟩ := nonempty_of_mem_faces (mem_faces_cell s)
      obtain ⟨v', hv', h'⟩ := mem_image.1 ((h.trans hs.symm).symm ▸ mem_image_of_mem f hv)
      exact Set.disjoint_left.1 hd ⟨v, mem_vertices_of_mem (mem_faces_cell s) hv, rfl⟩
        ⟨v', mem_vertices_of_mem hs' hv', h'⟩
    · exact h.1 (Or.inl ⟨s.cell, mem_faces_cell s, hs⟩)
  of_out s q hs := Or.inl ⟨s.cell, mem_faces_cell s, hs⟩
  iff_not q q' hne he hσ := by
    obtain ⟨σ, h⟩ := hσ
    have key : ∀ q : Strand K, K.label q.2.1 = some ⟨2, σ⟩ → ∃ a, K.IsCoface q.2.1 a ∧
        q.1.cell = insert a q.2.1 ∧
          K.orient q.1.cell * shuffleSign q.2.1 (q.1.cell \ q.2.1) = K.cofaceSign q.2.1 a := by
      intro q h
      have hq : q.1.cell.card = 3 := q.1.card_eq
      obtain ⟨a, ha⟩ : ∃ a, q.1.cell \ q.2.1 = {a} := card_eq_one.1 (by
        rw [card_sdiff_of_subset q.2.2.1, q.2.2.2, hq])
      have hc : q.1.cell = insert a q.2.1 :=
        (sdiff_union_of_subset q.2.2.1).symm.trans (by rw [ha, singleton_union])
      have hn : a ∉ q.2.1 := (mem_sdiff.1 (ha ▸ mem_singleton_self a)).2
      refine ⟨a, ⟨hn, ?_⟩, hc, ?_⟩
      · rw [← hc, q.1.label_eq, h, label_eq_of_frontier hK.frontier h]
      · rw [cofaceSign_eq, ← hc, ha]
    obtain ⟨a, ha, hqa, hsa⟩ := key q h
    obtain ⟨b, hb, hqb, hsb⟩ := key q' (he ▸ h)
    have hab : a ≠ b := fun e =>
      hne (strand_ext (SurfaceCell.ext_cell (by rw [hqa, hqb, he, e])) he)
    rw [← he] at hb hsb
    by_cases hE : q.2.1 ∈ ends M N f g
    · obtain ⟨c, hc⟩ := hK.exists_one _ hE ⟨2, σ⟩ h q.2.2.2
      exact absurd (((hc a).1 ha).trans ((hc b).1 hb).symm) hab
    · obtain ⟨c, d, hcd, hc, hs⟩ := hK.exists_two _ hE ⟨2, σ⟩ h q.2.2.2
      have hs' : K.cofaceSign q.2.1 b = -K.cofaceSign q.2.1 a := by
        rcases (hc a).1 ha with rfl | rfl <;> rcases (hc b).1 hb with rfl | rfl
        exacts [absurd rfl hab, hs, by rw [hs, neg_neg], absurd rfl hab]
      have hN' : q.2.1 ∉ (·.image g) '' N.faces := fun h => hE (Or.inr h)
      rw [← he, hsa, hsb, hs']
      simp only [hE, hN', false_or, not_false_eq_true, true_and]
      rcases Int.units_eq_one_or (K.cofaceSign q.2.1 a) with e | e <;> rw [e] <;> decide

end Supplements.Ribbonisation
