/-
From a drawing on a decorated sphere to one with an equator.
-/
import Canon.Lemmas.FurtherTheory.RTDefect.Equator

/-!
# Surfaces with an equator from surfaces with punctures

If the tangent vectors of the punctures of a surface `R(S, τ)` point along two rows of edges in the
regions, with the same ends, these rows are an equator.

## Main results

* `Supplements.exists_isAround_cons`: one more neighbour divides the neighbours around a vertex.
* `Supplements.exists_equatorialSphere`: the surface with the equator.
-/

open DefectTQFT DefectTQFT.RTDefect CategoryTheory TensorCat

universe v

namespace Supplements

/-- One more neighbour divides the neighbours that are met around a vertex. -/
theorem exists_isAround_cons {L : Fin 4 → Type*} {S : StratifiedComplex L 1} {p t l : ℕ} {ε : ℤˣ}
    {A : List ℕ} (h : IsAround S p ε (t :: A)) (hl : l ≠ p) (hpl : {p, l} ∈ S.faces) (hlt : l ≠ t)
    (hlA : l ∉ A) : ∃ A₁ A₂, A₁ ++ A₂ = A ∧ IsAround S p ε (t :: A₁ ++ l :: A₂) := by
  obtain ⟨hw, star, hs, hn, hm, hc⟩ := h
  obtain ⟨s, T, rfl, hts, hT⟩ := List.cons_sublist_iff.1 hs
  obtain ⟨s₁, s₂, rfl⟩ := List.append_of_mem hts
  -- start at the tangent vector
  have hr : (s₁ ++ t :: s₂ ++ T).IsRotated (t :: (s₂ ++ T ++ s₁)) := by
    simpa using List.isRotated_append (l := s₁) (l' := t :: s₂ ++ T)
  have hlT : l ∈ s₂ ++ T ++ s₁ :=
    (List.mem_cons.1 (hr.mem_iff.1 ((hm l).2 ⟨hl, hpl⟩))).resolve_left hlt
  have hA : A.Sublist (s₂ ++ T ++ s₁) :=
    hT.trans ((List.sublist_append_right s₂ T).trans (List.sublist_append_left _ s₁))
  obtain ⟨T₁, T₂, hT'⟩ := List.append_of_mem hlT
  rw [hT'] at hr hA
  obtain ⟨A₁, A₂, rfl, h₁, h₂⟩ := List.sublist_append_iff.1 hA
  have h₂ : A₂.Sublist T₂ := by
    rcases List.sublist_cons_iff.1 h₂ with h₂ | ⟨r, rfl, -⟩
    · exact h₂
    · exact absurd (List.mem_append_right A₁ List.mem_cons_self) hlA
  refine ⟨A₁, A₂, rfl, fun u hu => ?_, t :: (T₁ ++ l :: T₂),
    (h₁.append (h₂.cons_cons l)).cons_cons t, hr.nodup_iff.1 hn,
    fun u => hr.mem_iff.symm.trans (hm u), Cycle.coe_eq_coe.2 hr ▸ hc⟩
  have h := hw u hu
  grind

variable {k : Type v} [Field k] {ι : Type (v + 1)} {C : ι → Type (v + 1)}
  [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)] [∀ i, Linear k (C i)]
  [∀ i, MonoidalCategory (C i)] [∀ i, BraidedCategory (C i)] {θ : ∀ i, 𝟭 (C i) ≅ 𝟭 (C i)}
  {P : ∀ i j, FoldedProduct k (θ i) (θ j)}
  {E : ∀ {n : ℕ} (f : Fin n → ι), RegionProduct k fun a => θ (f a)}

/-- The vertices of a row of punctures with its ends are different. -/
theorem nodup_row (d : SphereDrawing P E) {left right : ℕ} (hne : left ≠ right)
    (hends : ∀ v ∈ [left, right], ∃ c, d.sphere.label {v} = some ⟨3, c⟩) (b : Bool) :
    (left :: d.marks b ++ [right]).Nodup := by
  have hn : (d.marks b).Nodup := by
    have h := List.nodup_append.1 d.nodup_marks
    cases b
    exacts [h.1, h.2.1]
  have h {v : ℕ} (hv : v ∈ [left, right]) : v ∉ d.marks b := fun hv' =>
    let ⟨c, hc⟩ := hends v hv
    d.label_ne_region hv' c hc
  have h1 := h (v := left) (by simp)
  have h2 := h (v := right) (by simp)
  simp only [List.cons_append, List.nodup_cons, List.nodup_append, List.mem_append,
    List.mem_singleton, not_or]
  exact ⟨⟨h1, hne⟩, hn, by simp, fun a ha b hb e => h2 (by rwa [← hb, ← e])⟩

/-- **Two rows of punctures are an equator**, if the tangent vectors point along them and their
edges lie in the regions. -/
theorem exists_equatorialSphere (d : SphereDrawing P E) {left right : ℕ} (hne : left ≠ right)
    (hends : ∀ v ∈ [left, right], ∃ c, d.sphere.label {v} = some ⟨3, c⟩)
    (hc : ∀ b, (left :: d.marks b ++ [right]).IsChain fun u w =>
      ∃ c, d.sphere.label {u, w} = some ⟨3, c⟩)
    (ht : ∀ b i, [(d.marks b)[i], d.tangent b i] <:+: d.marks b ++ [right]) :
    ∃ d' : EquatorialSphere P E, d'.toSphereDrawing = d ∧ d'.left = left ∧ d'.right = right := by
  have key (b : Bool) (i : Fin (d.marks b).length) : ∃ (n : Bool → List ℕ) (l : ℕ),
      n true ++ n false = d.around b i ∧
        [l, (d.marks b)[i], d.tangent b i] <:+: left :: d.marks b ++ [right] ∧
          IsAround d.sphere (d.marks b)[i] (if b then 1 else -1)
            (d.tangent b i :: n true ++ l :: n false) := by
    obtain ⟨X, Y, hXY⟩ := ht b i
    obtain ⟨l, hl⟩ : ∃ l, [l, (d.marks b)[i], d.tangent b i] <:+: left :: d.marks b ++ [right] := by
      rw [List.cons_append, ← hXY]
      rcases X.eq_nil_or_concat' with rfl | ⟨X, l, rfl⟩
      · exact ⟨left, [], Y, by simp⟩
      · exact ⟨l, left :: X, Y, by simp⟩
    have hn := (nodup_row d hne hends b).sublist hl.sublist
    obtain ⟨c, hc⟩ := (List.isChain_cons_cons.1 (List.IsChain.infix (hc b) hl)).1
    have h := d.isPuncture b i
    have hlA : l ∉ d.around b i := fun hlA => by
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hlA
      have hw := (h.label_ends.get hj (h.label_ends.length_eq ▸ hj)).1
      rw [List.get_eq_getElem, Finset.pair_comm, hc] at hw
      simpa using congrArg (Option.map Sigma.fst) hw
    obtain ⟨A₁, A₂, hA, hA'⟩ := exists_isAround_cons h.isAround (l := l) (by grind)
      (StratifiedComplex.mem_faces.2 (by rw [Finset.pair_comm, hc]; rfl)) (by grind) hlA
    exact ⟨fun s => if s then A₁ else A₂, l, hA, hl, hA'⟩
  choose n l hn hl ha using key
  exact ⟨{ d with
    left := left
    right := right
    left_ne_right := hne
    label_ends := hends
    chain_circle := by
      have h := List.isChain_reverse.2 ((hc false).imp (S := fun u w => ∃ c,
        d.sphere.label {w, u} = some ⟨3, c⟩) fun u w h => by rwa [Finset.pair_comm])
      have e : left :: (d.marks true ++ right :: (d.marks false).reverse ++ [left]) =
        left :: d.marks true ++ right :: ((d.marks false).reverse ++ [left]) := by simp
      rw [List.cons_append, Cycle.chain_coe_cons, e, List.isChain_split]
      exact ⟨hc true, by simpa using h⟩
    next := n
    next_append := hn
    isAround := fun b i => ⟨l b i, hl b i, ha b i⟩ }, rfl, rfl, rfl⟩

end Supplements
