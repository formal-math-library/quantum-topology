/-
The picture of a drawing with names for its edges as a union of closed sets.
-/
import Canon.Lemmas.PlaneMaps.Layer

/-!
# The parts of a picture with given names

The picture of a drawing with names for its edges is the union of closed sets, one for each name,
which meet at vertices only.

## Main definitions and results

* `CategoryTheory.PivotalCategoryB.HasNames.exists_parts`: these sets.
-/

open CategoryTheory MonoidalCategory StringDiagram Set

universe w t v u z

namespace CategoryTheory.PivotalCategoryB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {L : Type t}
  {obj : L → C} {X : Type w} {K : X → SignedCoupon obj} {E : Type z}

/-- The closed sets of a picture with names: one for each name, `u h` being the name of an isolated
vertex between the heights `h` and `h + 1`. -/
structure IsParts (u : ℕ → E) {a b : Drawings K} (d : a ⟶ b) (s : List ((L × Bool) × E))
    (T : List (NamedVertex obj E ⊕ E)) (A : E → Set ℂ) : Prop where
  /-- The sets are closed. -/
  isClosed : ∀ e, IsClosed (A e)
  /-- Finitely many sets have points. -/
  finite : {e | (A e).Nonempty}.Finite
  /-- Together they are the picture. -/
  picture_eq : picture K d = ⋃ e, A e
  /-- Two sets meet at vertices on both edges only. -/
  meet : ∀ e e' x, e ≠ e' → x ∈ A e → x ∈ A e' →
    x ∈ vertexPoints K d ∧ ∃ t ∈ T, e ∈ pieceNames t ∧ e' ∈ pieceNames t
  /-- The points of a set in the last row are the ends with its name. -/
  top : ∀ e, ∀ x ∈ A e, x.im ≤ d.length ∧ (x.im = d.length →
    ∃ i : ℕ, (s.map _root_.Prod.snd)[i]? = some e ∧ x = ⟨i, d.length⟩)
  /-- A piece lies in the sets of its names, one without names in the set named by `u`. -/
  piece : ∀ (k : ℕ) t, T[k]? = some t → (∀ e ∈ pieceNames t, ∃ x ∈ A e, x.im = k + 1 / 2) ∧
    (pieceNames t = [] → ∃ x ∈ A (u k), x.im = k + 1 / 2)
  /-- There is one piece in every layer. -/
  length : T.length = d.length
  /-- The vertices of the picture are those of the drawing. -/
  vertices : ∀ name : ℂ → E, (∀ e, ∀ x ∈ A e, x ∉ vertexPoints K d → name x = e) →
    drawnVertices K name d = verticesOf T

/-- The vertices lie half way between two rows. -/
theorem exists_im_of_mem_vertexPoints {a : Drawings K} : ∀ {b : Drawings K} (d : a ⟶ b) {x : ℂ},
    x ∈ vertexPoints K d → ∃ k : ℕ, k < d.length ∧ x.im = k + 1 / 2
  | _, .nil, _, hx => absurd hx (Set.notMem_empty _)
  | _, .cons d _, _, hx => by
    rcases hx with hx | hx
    · obtain ⟨k, hk, hx⟩ := exists_im_of_mem_vertexPoints d hx
      exact ⟨k, hk.trans (Nat.lt_succ_self _), hx⟩
    · exact ⟨d.length, Nat.lt_succ_self _, congrArg Complex.im hx.2⟩

/-- The ends of a row are no vertices. -/
theorem mk_natCast_notMem_vertexPoints {a b : Drawings K} (d : a ⟶ b) (x : ℝ) (n : ℕ) :
    (⟨x, n⟩ : ℂ) ∉ vertexPoints K d := by
  intro hx
  obtain ⟨k, -, hk⟩ := exists_im_of_mem_vertexPoints d hx
  have h : (2 * n : ℝ) = 2 * k + 1 := by
    simp only at hk
    linarith
  have h' : 2 * n = 2 * k + 1 := by exact_mod_cast h
  omega

/-- The parts with one layer more. -/
theorem IsParts.step {u : ℕ → E} {a b c : List (L × Bool)} {d : drawingRow K a ⟶ drawingRow K b}
    {P M N Q : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)} {A : E → Set ℂ}
    (hA : IsParts u d (P ++ (M ++ Q)) T A) {x : DrawingPiece obj X} {t : NamedVertex obj E ⊕ E}
    (ha : P.map _root_.Prod.fst ++ (pieceDom K x ++ Q.map _root_.Prod.fst) = b)
    (hb : P.map _root_.Prod.fst ++ (pieceCod K x ++ Q.map _root_.Prod.fst) = c)
    (hM : M.map _root_.Prod.fst = pieceDom K x) (hN : N.map _root_.Prod.fst = pieceCod K x)
    (ht : ∀ e, e ∈ pieceNames t ↔ e ∈ M.map _root_.Prod.snd ++ N.map _root_.Prod.snd)
    (hx : x.isLeft ∨ ∀ e ∈ pieceNames t, ∀ e' ∈ pieceNames t, e = e')
    (hv : ∀ name : ℂ → E, (∀ (i : ℕ) e, ((P ++ (N ++ Q)).map _root_.Prod.snd)[i]? = some e →
      name ⟨i, d.length + 1⟩ = e) → drawnVertices K name
        (d ≫ drawingLayer K (P.map _root_.Prod.fst) x (Q.map _root_.Prod.fst) b c ha hb) =
          drawnVertices K name d ++ verticesOf [t]) :
    ∃ A', IsParts u (d ≫ drawingLayer K (P.map _root_.Prod.fst) x (Q.map _root_.Prod.fst) b c ha hb)
      (P ++ (N ++ Q)) (T ++ [t]) A' := by
  have hp : (P.map _root_.Prod.fst).length = (P.map _root_.Prod.snd).length := by simp
  have hm : (pieceDom K x).length = (M.map _root_.Prod.snd).length := by simp [← hM]
  have hn : (pieceCod K x).length = (N.map _root_.Prod.snd).length := by simp [← hN]
  let S : E → Set ℂ := layerPart d.length (P.map _root_.Prod.snd).length
    (M.map _root_.Prod.snd).length (N.map _root_.Prod.snd).length
    (P.map _root_.Prod.snd ++ (M.map _root_.Prod.snd ++ Q.map _root_.Prod.snd))
    (P.map _root_.Prod.snd ++ (N.map _root_.Prod.snd ++ Q.map _root_.Prod.snd))
  let o : ℂ := ⟨(P.map _root_.Prod.snd).length, d.length + 1 / 2⟩
  let J : E → Set ℂ := fun e => {y | pieceNames t = [] ∧ e = u d.length ∧ y = o}
  have hlen :
      (d ≫ drawingLayer K (P.map _root_.Prod.fst) x (Q.map _root_.Prod.fst) b c ha hb).length =
        d.length + 1 := rfl
  have ho : ∀ e ∈ pieceNames t, o ∈ S e := fun e he => centre_mem_layerPart ((ht e).1 he)
  have hS : ∀ e, ∀ y ∈ S e, (d.length ≤ y.im ∧ y.im ≤ d.length + 1) ∧ (y.im = d.length →
      ∃ i : ℕ, ((P ++ (M ++ Q)).map _root_.Prod.snd)[i]? = some e ∧ y = ⟨i, d.length⟩) ∧
      (y.im = d.length + 1 →
        ∃ i : ℕ, ((P ++ (N ++ Q)).map _root_.Prod.snd)[i]? = some e ∧ y = ⟨i, d.length + 1⟩) := by
    intro e y hy
    have := im_of_mem_layerPart hy
    simpa only [List.map_append] using this
  have hV : vertexPoints K
      (d ≫ drawingLayer K (P.map _root_.Prod.fst) x (Q.map _root_.Prod.fst) b c ha hb) =
        vertexPoints K d ∪
          {y | x.isLeft ∧ y = ⟨(P.map _root_.Prod.fst).length, d.length + 1 / 2⟩} := rfl
  refine ⟨fun e => A e ∪ S e ∪ J e, ?_⟩
  constructor
  · intro e
    refine ((hA.isClosed e).union (isClosed_layerPart _ _ _ _ _ _ _)).union ?_
    exact ((Set.finite_singleton o).subset fun y hy => hy.2.2).isClosed
  · refine (hA.finite.union (((List.finite_toSet (P.map _root_.Prod.snd ++ (M.map _root_.Prod.snd ++
      Q.map _root_.Prod.snd))).union (List.finite_toSet (P.map _root_.Prod.snd ++
        (N.map _root_.Prod.snd ++ Q.map _root_.Prod.snd)))).union
          (Set.finite_singleton (u d.length)))).subset ?_
    rintro e ⟨y, (hy | hy) | hy⟩
    · exact .inl ⟨y, hy⟩
    · refine .inr (.inl ?_)
      rcases mem_layerPart_iff.1 hy with ⟨i, hi, -⟩ | ⟨i, hi, -⟩
      · exact .inl (List.mem_of_getElem? hi)
      · exact .inr (List.mem_of_getElem? hi)
    · exact .inr (.inr hy.2.1)
  · have h1 : picture K
        (d ≫ drawingLayer K (P.map _root_.Prod.fst) x (Q.map _root_.Prod.fst) b c ha hb) =
          picture K d ∪ layerPicture d.length (P.map _root_.Prod.fst).length (pieceDom K x).length
            (pieceCod K x).length b.length c.length := rfl
    have hb' : b.length = (P.map _root_.Prod.snd ++ (M.map _root_.Prod.snd ++
        Q.map _root_.Prod.snd)).length := by simp [← ha, ← hM]
    have hc' : c.length = (P.map _root_.Prod.snd ++ (N.map _root_.Prod.snd ++
        Q.map _root_.Prod.snd)).length := by simp [← hb, ← hN]
    rw [h1, hA.picture_eq, hp, hm, hn, hb', hc', layerPicture_eq]
    ext y
    simp only [mem_union, mem_iUnion, mem_singleton_iff]
    constructor
    · rintro (⟨e, hy⟩ | rfl | ⟨e, hy⟩)
      · exact ⟨e, .inl (.inl hy)⟩
      · by_cases h2 : pieceNames t = []
        · exact ⟨u d.length, .inr ⟨h2, rfl, rfl⟩⟩
        · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ h2
          exact ⟨e, .inl (.inr (ho e he))⟩
      · exact ⟨e, .inl (.inr hy)⟩
    · rintro ⟨e, (hy | hy) | hy⟩
      · exact .inl ⟨e, hy⟩
      · exact .inr (.inr ⟨e, hy⟩)
      · exact .inr (.inl hy.2.2)
  · have old : ∀ {e y}, y ∈ A e → y.im ≤ d.length := fun hy => (hA.top _ _ hy).1
    have hJ : ∀ {e e' y}, e ≠ e' → y ∈ J e → y ∉ A e' ∪ S e' ∪ J e' := by
      rintro e e' y hne ⟨h1, h2, rfl⟩ ((hy | hy) | hy)
      · have := old hy
        simp only [o] at this
        linarith
      · have := mem_of_centre_mem_layerPart hy
        rw [← ht, h1] at this
        exact absurd this List.not_mem_nil
      · exact hne (h2.trans hy.2.1.symm)
    have hAS : ∀ {e e' y}, e ≠ e' → y ∈ A e → y ∉ S e' := by
      intro e e' y hne hy hy'
      have h1 : y.im = d.length := le_antisymm (old hy) (hS _ _ hy').1.1
      obtain ⟨i, hi, h2⟩ := (hA.top _ _ hy).2 h1
      obtain ⟨j, hj, h3⟩ := (hS _ _ hy').2.1 h1
      have h4 : i = j := by
        have := congrArg Complex.re (h2.symm.trans h3)
        simpa using this
      subst h4
      exact hne (Option.some_injective _ (hi.symm.trans hj))
    rintro e e' y hne hy hy'
    rcases hy with (hy | hy) | hy
    · rcases hy' with (hy' | hy') | hy'
      · obtain ⟨h1, t', h2, h3⟩ := hA.meet e e' y hne hy hy'
        exact ⟨hV ▸ .inl h1, t', List.mem_append_left _ h2, h3⟩
      · exact absurd hy' (hAS hne hy)
      · exact absurd (.inl (.inl hy)) (hJ hne.symm hy')
    · rcases hy' with (hy' | hy') | hy'
      · exact absurd hy (hAS hne.symm hy')
      · obtain ⟨h1, h2, h3⟩ := eq_centre_of_mem_layerPart hne hy hy'
        rw [← ht] at h2 h3
        refine ⟨hV ▸ .inr ⟨?_, ?_⟩, t, by simp, h2, h3⟩
        · exact hx.resolve_right fun h4 => hne (h4 _ h2 _ h3)
        · rw [h1, hp]
      · exact absurd (.inl (.inr hy)) (hJ hne.symm hy')
    · exact absurd hy' (hJ hne hy)
  · rintro e y ((hy | hy) | ⟨-, -, rfl⟩)
    · have := (hA.top _ _ hy).1
      rw [hlen]
      push_cast
      exact ⟨by linarith, fun h1 => by linarith⟩
    · rw [hlen]
      push_cast
      exact ⟨(hS _ _ hy).1.2, (hS _ _ hy).2.2⟩
    · rw [hlen]
      push_cast
      simp only [o]
      exact ⟨by linarith, fun h1 => by linarith⟩
  · intro k t' hk
    rcases lt_or_ge k T.length with h1 | h1
    · rw [List.getElem?_append_left h1] at hk
      obtain ⟨h2, h3⟩ := hA.piece k t' hk
      exact ⟨fun e he => (h2 e he).imp fun y hy => ⟨.inl (.inl hy.1), hy.2⟩,
        fun he => (h3 he).imp fun y hy => ⟨.inl (.inl hy.1), hy.2⟩⟩
    · rw [List.getElem?_append_right h1, List.getElem?_singleton] at hk
      split_ifs at hk with h2
      obtain rfl : t = t' := Option.some_injective _ hk
      obtain rfl : k = d.length := by rw [← hA.length]; omega
      exact ⟨fun e he => ⟨o, .inl (.inr (ho e he)), rfl⟩, fun he => ⟨o, .inr ⟨he, rfl, rfl⟩, rfl⟩⟩
  · rw [hlen, List.length_append, hA.length]
    rfl
  · intro name hname
    rw [hv name, hA.vertices name]
    · exact (verticesOf_append _ _).symm
    · intro e y hy hy'
      refine hname e y (.inl (.inl hy)) ?_
      rw [hV]
      rintro (h1 | ⟨-, rfl⟩)
      · exact hy' h1
      · have := (hA.top _ _ hy).1
        simp only at this
        linarith
    · intro i e hi
      refine hname e _ (.inl (.inr (upper_mem_layerPart ?_).1)) ?_
      · simpa only [List.map_append] using hi
      · have := mk_natCast_notMem_vertexPoints
          (d ≫ drawingLayer K (P.map _root_.Prod.fst) x (Q.map _root_.Prod.fst) b c ha hb) i
            (d.length + 1)
        push_cast at this
        exact this

/-- **A picture with names is a union of closed sets** that meet at vertices only. -/
theorem HasNames.exists_parts (u : ℕ → E) {a b : Drawings K} {d : a ⟶ b}
    {r s : List ((L × Bool) × E)} {T : List (NamedVertex obj E ⊕ E)} (h : HasNames K d r s T)
    (hr : r = []) : ∃ A, IsParts u d s T A := by
  induction h with
  | id r =>
    subst hr
    refine ⟨fun _ => ∅, ?_⟩
    constructor
    · exact fun _ => isClosed_empty
    · simp
    · exact (Set.iUnion_empty (ι := E)).symm
    · simp
    · simp
    · simp
    · rfl
    · exact fun _ _ => rfl
  | vertex p q v ha hb h ih =>
    obtain ⟨A, hA⟩ := ih hr
    refine IsParts.step (M := []) (N := v.1) (t := .inl v) hA ha hb rfl rfl (by simp [pieceNames])
      (.inl rfl) fun name hname => ?_
    refine congrArg (drawnVertices _ name _ ++ [·]) (Sigma.ext ?_ (comp_eqToHom_heq _ _))
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp only [List.getElem_mapIdx, List.getElem_map, List.length_map]
    refine Prod.ext rfl ?_
    have := hname (p.length + j) v.1[j].2 (by
      rw [List.map_append, List.getElem?_append_right (by simp), List.map_append,
        List.getElem?_append_left (by simpa using h2)]
      simp [h2])
    push_cast at this
    exact this
  | cup p q x i e ha hb h ih =>
    obtain ⟨A, hA⟩ := ih hr
    exact IsParts.step (M := []) (N := [((x, i), e), ((x, !i), e)]) (t := .inr e) hA ha hb rfl rfl
      (by simp [pieceNames]) (.inr (by simp [pieceNames])) fun _ _ => (List.append_nil _).symm
  | cap p q x i e ha hb h ih =>
    obtain ⟨A, hA⟩ := ih hr
    exact IsParts.step (M := [((x, i), e), ((x, !i), e)]) (N := []) (t := .inr e) hA ha hb rfl rfl
      (by simp [pieceNames]) (.inr (by simp [pieceNames])) fun _ _ => (List.append_nil _).symm

end CategoryTheory.PivotalCategoryB
