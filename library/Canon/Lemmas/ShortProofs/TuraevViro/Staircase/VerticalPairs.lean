/-
The states of the vertical triangles of a layer.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Projector.StarSplit
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.LayerCells

/-!
# The states of a vertical triangle

In the layer of `p` with the label `i` on the vertical edge, the states of the vertical triangle
over an edge from `p` to `w` with the colours `a` below and `a'` above are a dual pair between the
colour below tensored with the dual of `i` and the colour above.

## Main definitions

* `ShortProofs.TuraevViroExtended.pairLabels`: the labels of a labelled state on pairs of vertices.
* `ShortProofs.TuraevViroExtended.verticalSet`: the states of a vertical triangle.
* `ShortProofs.TuraevViroExtended.verticalProj`, `verticalInj`: their vectors and covectors.

## Main results

* `ShortProofs.TuraevViroExtended.isDualPair_vertical`: the dual pair.
* `ShortProofs.TuraevViroExtended.verticalPair_heq`: they are the states in a labelled layer.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat StateSum TensorNetwork PreAbstractSimplicialComplex
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]

section Pairs

variable {m : ℕ} {L : PreAbstractSimplicialComplex (Fin m)}

/-- The labels of a labelled state on pairs of vertices in either order. -/
def pairLabels (z : LabelledState k C L) (a b : Fin m) : SimpleClass C :=
  readLabels k z (min a b) (max a b)

theorem pairLabels_comm (z : LabelledState k C L) (a b : Fin m) :
    pairLabels k z a b = pairLabels k z b a := by
  rw [pairLabels, pairLabels, min_comm, max_comm]

/-- The label of an edge. -/
theorem pairLabels_edge (z : LabelledState k C L) (e : L.OrdEdge) {a b : Fin m}
    (h : e.1 = (a, b) ∨ e.1 = (b, a)) : pairLabels k z a b = z.1 e := by
  have hlt := e.2.1
  rcases h with h | h <;> rw [h] at hlt
  · rw [pairLabels, min_eq_left hlt.le, max_eq_right hlt.le, ← readLabels_edge k z e, h]
  · rw [pairLabels, min_eq_right hlt.le, max_eq_left hlt.le, ← readLabels_edge k z e, h]

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {f : Fin n → Fin m} (hf : StrictMono f)
  (hK : ∀ s ∈ K.faces, s.image f ∈ L.faces)

/-- The labels of a restriction. -/
theorem pairLabels_restrict (z : LabelledState k C L) {a b : Fin n} (h : a ≠ b)
    (hab : ({a, b} : Finset (Fin n)) ∈ K.faces) :
    pairLabels k z (f a) (f b) = pairLabels k (z.restrict f hf hK k) a b := by
  rcases h.lt_or_gt with hl | hl
  · rw [pairLabels_edge k (z.restrict f hf hK k) ⟨(a, b), hl, hab⟩ (Or.inl rfl),
      pairLabels_edge k z (mapEdge f hf hK ⟨(a, b), hl, hab⟩) (Or.inl rfl)]
    rfl
  · rw [pairLabels_edge k (z.restrict f hf hK k) ⟨(b, a), hl, by rwa [Finset.pair_comm]⟩
        (Or.inr rfl),
      pairLabels_edge k z (mapEdge f hf hK ⟨(b, a), hl, by rwa [Finset.pair_comm]⟩) (Or.inr rfl)]
    rfl

/-- The recorded states of a restriction. -/
theorem readStates_restrict (z : LabelledState k C L) {a b c : Fin n} (hab : a < b) (hbc : b < c)
    (habc : ({a, b, c} : Finset (Fin n)) ∈ K.faces) :
    readStates k z (f a) (f b) (f c) = readStates k (z.restrict f hf hK k) a b c :=
  (readStates_triangle k z (mapTriangle f hf hK ⟨(a, b, c), hab, hbc, habc⟩)).trans
    (readStates_triangle k (z.restrict f hf hK k) ⟨(a, b, c), hab, hbc, habc⟩).symm

end Pairs

variable {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} (p : Fin n)

/-- The states of the vertical triangle over the edge from `p` to `w` with the colours `a` below,
`a'` above and `i` on the vertical edge. -/
def verticalSet [Fintype (SimpleClass C)] (w : Fin n) (i a a' : SimpleClass C) :
    Finset (StateIndex k C) :=
  starStateSet k (highCopy p p) (fun _ _ => a) (lowCopy p p) (lowCopy p w) i a'

variable {p} {w : Fin n} (hw : w ≠ p)

include hw in
omit [Category.{v} C] in
/-- The orders at the two copies of `p`. -/
theorem copy_lt_copy_iff :
    (highCopy p p < lowCopy p w ↔ p < w) ∧ (lowCopy p p < lowCopy p w ↔ p < w) := by
  refine ⟨?_, strictMono_bottomCopy.lt_iff_lt⟩
  rw [← highCopy_of_ne hw]
  exact strictMono_topCopy.lt_iff_lt

include hw in
/-- The states of a vertical triangle record its labels. -/
theorem mem_verticalSet [Fintype (SimpleClass C)] (i a a' : SimpleClass C) (s : StateIndex k C) :
    s ∈ verticalSet k p w i a a' ↔
      s.labels = if p < w then (a', a, i) else (i, a', a) := by
  have hv : highCopy p p ≠ lowCopy p w := by
    rw [← highCopy_of_ne hw]; exact fun h => hw (highCopy_injective h).symm
  have hlw : lowCopy p p ≠ lowCopy p w := fun h => hw (lowCopy_injective h).symm
  have hll : lowCopy p p < highCopy p p := lowCopy_lt_highCopy
  have hg : ∀ g : Fin _ → SimpleClass C, g (lowCopy p p) = i → g (lowCopy p w) = a' →
      starLabels (highCopy p p) (fun _ _ => a) g (highCopy p p) (lowCopy p w) = a' ∧
      starLabels (highCopy p p) (fun _ _ => a) g (lowCopy p w) (highCopy p p) = a' ∧
      starLabels (highCopy p p) (fun _ _ => a) g (lowCopy p p) (lowCopy p w) = a ∧
      starLabels (highCopy p p) (fun _ _ => a) g (lowCopy p w) (lowCopy p p) = a ∧
      starLabels (highCopy p p) (fun _ _ => a) g (lowCopy p p) (highCopy p p) = i := by
    intro g h₁ h₂
    simp [starLabels, h₁, h₂, hv.symm, hll.ne]
  have hga : starColours (lowCopy p w) i a' (lowCopy p p) = i := by
    simp [starColours, hlw]
  have hgb : starColours (lowCopy p w) i a' (lowCopy p w) = a' := by
    simp [starColours]
  obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hg _ hga hgb
  by_cases hlt : p < w
  · rw [verticalSet, mem_starStateSet k _ _ hll.ne' hv hlw hga hgb hll
      ((copy_lt_copy_iff hw).1.2 hlt) (Set.insert_comm _ _ _), e₁, e₃, e₅, if_pos hlt]
  · have h' : lowCopy p w < lowCopy p p :=
      strictMono_bottomCopy (lt_of_le_of_ne (not_lt.1 hlt) hw)
    rw [verticalSet, mem_starStateSet k _ _ hll.ne' hv hlw hga hgb h' hll
      (by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor <;> rintro (h | h | h) <;> simp [h]), e₂, e₄, e₅, if_neg hlt]

variable (i a a' : SimpleClass C)

include hw in
omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The colour above. -/
theorem starObj_highCopy : starObj (highCopy p p) (lowCopy p w) a' = starObj p w a' := by
  simp only [starObj, (copy_lt_copy_iff hw).1]

include hw in
omit [IsAlgClosed k] [IsFusion k C] in
/-- The colour below. -/
theorem modelObj_lowCopy :
    (modelEdges k (fun _ _ : Fin (collapseCount (Finset.univ.erase p)) => a)).obj (lowCopy p p)
      (lowCopy p w) = starObj p w a := by
  rcases hw.lt_or_gt with h | h
  · rw [modelObj_of_gt k _ (strictMono_bottomCopy h), starObj, if_neg h.asymm]
  · rw [modelObj_of_lt k _ (strictMono_bottomCopy h), starObj, if_pos h]

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
/-- The colour of the vertical edge from the top. -/
theorem starObj_vertical : starObj (highCopy p p) (lowCopy p p) i = (i.outᘁ : C) := by
  simp [starObj, lowCopy_lt_highCopy.asymm]

/-- Any states off the vertical triangle. -/
def anyStates {V : Type} : V → V → V → StateIndex k C := fun _ _ _ => Classical.arbitrary _

/-- The vector of a state of a vertical triangle, read from the top. -/
def verticalProj (s : StateIndex k C) : starObj p w a' ⟶ starObj p w a ⊗ (i.outᘁ : C) :=
  eqToHom (starObj_highCopy hw a').symm ≫
    starNode k (highCopy p p) (fun _ _ => a) (anyStates k) (lowCopy p p) (lowCopy p w) i a' s ≫
      (eqToHom (modelObj_lowCopy k hw a) ⊗ₘ eqToHom (starObj_vertical i))

/-- The covector of a state of a vertical triangle, read from the top. -/
def verticalInj (s : StateIndex k C) : starObj p w a ⊗ (i.outᘁ : C) ⟶ starObj p w a' :=
  (eqToHom (modelObj_lowCopy k hw a).symm ⊗ₘ eqToHom (starObj_vertical i).symm) ≫
    starCovec k (highCopy p p) (fun _ _ => a) (anyStates k) (lowCopy p p) (lowCopy p w) i a' s ≫
      eqToHom (starObj_highCopy hw a')

/-- **The states of a vertical triangle form a dual pair.** -/
theorem isDualPair_vertical [Fintype (SimpleClass C)] :
    IsDualPair (tracePairing (scalarTraceForm k) (starObj p w a ⊗ (i.outᘁ : C)) (starObj p w a'))
      (fun s : verticalSet k p w i a a' => verticalInj k hw i a a' s)
      fun s : verticalSet k p w i a a' => verticalProj k hw i a a' s := by
  have hv : highCopy p p ≠ lowCopy p w := by
    rw [← highCopy_of_ne hw]; exact fun h => hw (highCopy_injective h).symm
  have h := StateSum.isDualPair_eqToHom (modelObj_lowCopy k hw a).symm
    (starObj_highCopy hw a').symm (starObj_vertical i).symm
    (starNode_span k (highCopy p p) (fun _ _ => a) (anyStates k) lowCopy_lt_highCopy.ne' hv
      (fun h => hw (lowCopy_injective h).symm) i a')
  exact h.map_flip LinearMap.id LinearMap.id Function.surjective_id Function.surjective_id
    fun f g => scalarTraceForm_comp_comm k g f

variable {i a a'}

/-- **The states of a vertical triangle in a labelled layer.** -/
theorem verticalPair_heq {s : StateIndex k C} (z : LabelledState k C (layerPre K p))
    (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) (he : edgeEnd p e.1 = w)
    (hi : pairLabels k z (highCopy p p) (lowCopy p p) = i)
    (ha : pairLabels k z (lowCopy p p) (lowCopy p w) = a)
    (ha' : pairLabels k z (highCopy p p) (lowCopy p w) = a')
    (hs : stateIndex k z.1 (verticalTriangle e) (z.2 _) = s) (h₁ h₂ h₃) :
    HEq (modelState k (pairLabels k z) (readStates k z) (highCopy p p) (lowCopy p p)
        (lowCopy p w) h₁ h₂ h₃).1 (verticalProj k hw i a a' s) ∧
      HEq (modelState k (pairLabels k z) (readStates k z) (highCopy p p) (lowCopy p p)
        (lowCopy p w) h₁ h₂ h₃).2 (verticalInj k hw i a a' s) := by
  set g := starColours (lowCopy p w) i a'
  have hga : g (lowCopy p p) = i := by simp [g, starColours, h₃]
  have hgb : g (lowCopy p w) = a' := by simp [g, starColours]
  have hχ : ∀ x ∈ ({highCopy p p, lowCopy p p, lowCopy p w} : Set _),
      ∀ y ∈ ({highCopy p p, lowCopy p p, lowCopy p w} : Set _), x ≠ y →
      pairLabels k z x y = starLabels (highCopy p p) (fun _ _ => a) g x y := by
    intro x hx y hy hxy
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hxy
      | simp [starLabels, hga, hgb, hi, ha, ha', h₁.symm, h₂.symm, pairLabels_comm k z (lowCopy p p) (highCopy p p), pairLabels_comm k z (lowCopy p w) (highCopy p p), pairLabels_comm k z (lowCopy p w) (lowCopy p p)]
  have hstates : ∀ x y t, x < y → y < t → ({x, y, t} : Set _) =
      {highCopy p p, lowCopy p p, lowCopy p w} →
      readStates k z x y t =
        starStates k (highCopy p p) (anyStates k) (fun _ => s) x y t := by
    intro x y t hxy hyt hset
    rw [starStates_eq k _ _ h₁ h₂ h₃ hxy hyt hset]
    obtain ⟨rfl, rfl, rfl⟩ : x = (verticalTriangle e).1.1 ∧ y = (verticalTriangle e).1.2.1 ∧
        t = (verticalTriangle e).1.2.2 := by
      have hset' := hset.trans (he ▸ (set_verticalTriangle e).symm)
      have t₁ := (verticalTriangle e).2.1
      have t₂ := (verticalTriangle e).2.2.1
      rcases sorted_cases hxy hyt t₁.ne (t₁.trans t₂).ne t₂.ne hset' with h | h | h | h | h | h
      · exact h
      all_goals
        obtain ⟨rfl, rfl, rfl⟩ := h
        order
    rw [readStates_triangle, hs]
  have hT := modelState_heq k h₁ h₂ h₃ hχ hstates
  have hobj : ∀ x ∈ ({highCopy p p, lowCopy p p, lowCopy p w} : Set _),
      ∀ y ∈ ({highCopy p p, lowCopy p p, lowCopy p w} : Set _), x ≠ y →
      (modelEdges k (pairLabels k z)).obj x y =
        (modelEdges k (starLabels (highCopy p p) (fun _ _ => a) g)).obj x y :=
    fun x hx y hy h => modelObj_congr k (hχ x hx y hy h) (hχ y hy x hx h.symm)
  obtain ⟨hp₁, hp₂⟩ := (heq_pair (hobj _ (by simp) _ (by simp) h₂) (hobj _ (by simp) _ (by simp) h₃)
    (hobj _ (by simp) _ (by simp) h₁)).1 hT
  refine ⟨hp₁.trans (HEq.trans ?_ (heq_conj_vector _ _ _ _).symm),
    hp₂.trans (HEq.trans ?_ (heq_conj_covector _ _ _ _).symm)⟩
  · exact (starNode_heq k _ _ _ h₁ h₂ h₃ hga hgb rfl).symm
  · exact (starCovec_heq k _ _ _ h₁ h₂ h₃ hga hgb rfl).symm

end ShortProofs.TuraevViroExtended
