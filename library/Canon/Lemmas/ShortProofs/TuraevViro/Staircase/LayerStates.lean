/-
The labelled states of a layer with given ends.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.LayerWeight

/-!
# The labelled states of a layer with given ends

A labelled state of the layer of `p` is its two ends, which agree off `p`, the label of the
vertical edge and the states of the vertical triangles.

## Main results

* `ShortProofs.TuraevViroExtended.exists_layerState`: all these data occur.
* `ShortProofs.TuraevViroExtended.layerState_ext`: and they determine the state.
* `ShortProofs.TuraevViroExtended.sum_layerStates`: a sum over the states with given ends.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open TuraevViro.RelativeComplex (LabelledState mapEdge mapTriangle mapEdge_injective
  mapTriangle_injective)
open ShortProofs.TuraevViroRelative (StateIndex stateIndex)

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {n : ℕ} {K : PreAbstractSimplicialComplex (Fin n)} {p : Fin n}

/-- An edge of both ends is one edge off `p`. -/
theorem mapEdge_lowCopy_eq_highCopy {e e' : K.OrdEdge}
    (h : mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) e =
      mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p) e') :
    e = e' ∧ ¬(e'.1.1 = p ∨ e'.1.2 = p) := by
  have h' := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
  obtain ⟨h₁, hp₁⟩ := lowCopy_eq_highCopy_iff.1 h'.1
  obtain ⟨h₂, hp₂⟩ := lowCopy_eq_highCopy_iff.1 h'.2
  exact ⟨Subtype.ext (Prod.ext h₁ h₂), not_or.2 ⟨hp₁, hp₂⟩⟩

/-- A triangle of both ends is one triangle off `p`. -/
theorem mapTriangle_lowCopy_eq_highCopy {t t' : K.OrdTriangle}
    (h : mapTriangle (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) t =
      mapTriangle (highCopy p) strictMono_topCopy (image_highCopy_mem K p) t') :
    t = t' ∧ ¬(t'.1.1 = p ∨ t'.1.2.1 = p ∨ t'.1.2.2 = p) := by
  have h' := Prod.ext_iff.1 (Subtype.ext_iff.1 h)
  have h'' := Prod.ext_iff.1 h'.2
  obtain ⟨h₁, hp₁⟩ := lowCopy_eq_highCopy_iff.1 h'.1
  obtain ⟨h₂, hp₂⟩ := lowCopy_eq_highCopy_iff.1 h''.1
  obtain ⟨h₃, hp₃⟩ := lowCopy_eq_highCopy_iff.1 h''.2
  exact ⟨Subtype.ext (Prod.ext h₁ (Prod.ext h₂ h₃)), not_or.2 ⟨hp₁, not_or.2 ⟨hp₂, hp₃⟩⟩⟩

/-- A vertical triangle is in neither end. -/
theorem verticalTriangle_ne (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) (t : K.OrdTriangle) :
    verticalTriangle e ≠ mapTriangle (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) t ∧
      verticalTriangle e ≠
        mapTriangle (highCopy p) strictMono_topCopy (image_highCopy_mem K p) t := by
  constructor <;> intro h <;> have hs := set_verticalTriangle e <;> rw [h] at hs
  · have hm : highCopy p p ∈ ({lowCopy p t.1.1, lowCopy p t.1.2.1, lowCopy p t.1.2.2} : Set _) :=
      hs.symm ▸ by simp
    rcases hm with h' | h' | h' <;> exact (lowCopy_eq_highCopy_iff.1 h'.symm).2 rfl
  · have hm : lowCopy p p ∈ ({highCopy p t.1.1, highCopy p t.1.2.1, highCopy p t.1.2.2} : Set _) :=
      hs.symm ▸ by simp
    rcases hm with h' | h' | h' <;>
      exact (lowCopy_eq_highCopy_iff.1 h').2 (lowCopy_eq_highCopy_iff.1 h').1.symm

/-- An edge at `p` from its other end. -/
theorem exists_edgeEnd_eq {w : Fin n} (hw : p ≠ w) (h : ({p, w} : Finset (Fin n)) ∈ K.faces) :
    ∃ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}, edgeEnd p e.1 = w := by
  rcases hw.lt_or_gt with hl | hl
  · exact ⟨⟨⟨(p, w), hl, h⟩, Or.inl rfl⟩, if_pos rfl⟩
  · exact ⟨⟨⟨(w, p), hl, by rwa [Finset.pair_comm]⟩, Or.inr rfl⟩, if_neg hw.symm⟩

/-- An edge at `p` has the label of the pair. -/
theorem pairLabels_edgeEnd (x : LabelledState k C K)
    (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    pairLabels k x p (edgeEnd p e.1) = x.1 e.1 :=
  pairLabels_edge k x e.1 (edge_eq_edgeEnd e)

/-- The edges of a vertical triangle. -/
theorem verticalTriangle_edges (hp : {p} ∈ K.faces)
    (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    if p < edgeEnd p e.1 then
      (verticalTriangle e).edge0 =
          mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p) e.1 ∧
        (verticalTriangle e).edge1 =
          mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) e.1 ∧
        (verticalTriangle e).edge2 = verticalEdge hp
    else
      (verticalTriangle e).edge0 = verticalEdge hp ∧
        (verticalTriangle e).edge1 =
          mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p) e.1 ∧
        (verticalTriangle e).edge2 =
          mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p) e.1 := by
  have hv := verticalTriangle_val e
  have hne := edgeEnd_ne e
  have htop : topCopy (Finset.univ.erase p) (edgeEnd p e.1) = lowCopy p (edgeEnd p e.1) :=
    highCopy_of_ne hne
  split_ifs at hv ⊢ with h
  · have he : e.1.1 = (p, edgeEnd p e.1) := (edge_eq_edgeEnd e).resolve_right fun h' => by
      have := e.1.2.1
      rw [h'] at this
      exact absurd h (not_lt.2 this.le)
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · show ((verticalTriangle e).1.2.1, (verticalTriangle e).1.2.2) = (topCopy _ e.1.1.1, topCopy _ e.1.1.2)
      rw [hv, he, htop]
    · show ((verticalTriangle e).1.1, (verticalTriangle e).1.2.2) = (bottomCopy _ e.1.1.1, bottomCopy _ e.1.1.2)
      rw [hv, he]
    · show ((verticalTriangle e).1.1, (verticalTriangle e).1.2.1) = (lowCopy p p, highCopy p p)
      rw [hv]
  · have he : e.1.1 = (edgeEnd p e.1, p) := (edge_eq_edgeEnd e).resolve_left fun h' => by
      have := e.1.2.1
      rw [h'] at this
      exact h this
    refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩
    · show ((verticalTriangle e).1.2.1, (verticalTriangle e).1.2.2) = (lowCopy p p, highCopy p p)
      rw [hv]
    · show ((verticalTriangle e).1.1, (verticalTriangle e).1.2.2) = (topCopy _ e.1.1.1, topCopy _ e.1.1.2)
      rw [hv, he, htop]
    · show ((verticalTriangle e).1.1, (verticalTriangle e).1.2.1) = (bottomCopy _ e.1.1.1, bottomCopy _ e.1.1.2)
      rw [hv, he]

/-- A recorded state from its labels and its number. -/
theorem stateIndex_congr {a b c a' b' c' : SimpleClass C}
    {j : Fin (ShortProofs.TuraevViroRelative.stateRank k a b c)}
    {j' : Fin (ShortProofs.TuraevViroRelative.stateRank k a' b' c')} (ha : a = a') (hb : b = b')
    (hc : c = c') (h : (j : ℕ) = j') :
    (⟨a, b, c, j⟩ : StateIndex k C) = ⟨a', b', c', j'⟩ := by
  subst ha hb hc
  rw [Fin.ext h]

/-- The states of a vertical triangle of a labelled layer lie in its set. -/
theorem stateIndex_verticalTriangle_mem [Fintype (SimpleClass C)] (hp : {p} ∈ K.faces)
    (z : LabelledState k C (layerPre K p)) (e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) :
    stateIndex k z.1 (verticalTriangle e) (z.2 _) ∈ verticalSet k p (edgeEnd p e.1)
      (pairLabels k z (highCopy p p) (lowCopy p p)) (pairLabels k (lowState k z) p (edgeEnd p e.1))
      (pairLabels k (highState k z) p (edgeEnd p e.1)) := by
  rw [mem_verticalSet k (edgeEnd_ne e), pairLabels_edgeEnd, pairLabels_edgeEnd,
    pairLabels_edge k z (verticalEdge hp) (a := highCopy p p) (b := lowCopy p p) (Or.inr rfl)]
  have h := verticalTriangle_edges hp e
  show (z.1 _, z.1 _, z.1 _) = _
  split_ifs at h ⊢ <;> rw [h.1, h.2.1, h.2.2] <;> rfl

/-- **The ends, the vertical label and the vertical states determine a state of the layer.** -/
theorem layerState_ext (hp : {p} ∈ K.faces) {z z' : LabelledState k C (layerPre K p)}
    (hlow : lowState k z = lowState k z') (hhigh : highState k z = highState k z')
    (hi : pairLabels k z (highCopy p p) (lowCopy p p) =
      pairLabels k z' (highCopy p p) (lowCopy p p))
    (hs : ∀ e, stateIndex k z.1 (verticalTriangle e) (z.2 _) =
      stateIndex k z'.1 (verticalTriangle e) (z'.2 _)) : z = z' := by
  refine LabelledState.ext' k (funext fun e => ?_) fun t => ?_
  · rcases layer_edge_cases hp e with ⟨e', rfl⟩ | ⟨e', rfl⟩ | rfl
    · exact congrArg (fun q : LabelledState k C K => q.1 e') hlow
    · exact congrArg (fun q : LabelledState k C K => q.1 e') hhigh
    · rwa [← pairLabels_edge k z (verticalEdge hp) (Or.inr rfl),
        ← pairLabels_edge k z' (verticalEdge hp) (Or.inr rfl)]
  · rcases layer_triangle_cases t with ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨e, rfl⟩
    · exact congrArg (fun q : LabelledState k C K => (q.2 t').val) hlow
    · exact congrArg (fun q : LabelledState k C K => (q.2 t').val) hhigh
    · exact congrArg (fun s : StateIndex k C => (s.2.2.2 : ℕ)) (hs e)

/-- **Ends that agree off `p`, a vertical label and vertical states give a state of the layer.** -/
theorem exists_layerState [Fintype (SimpleClass C)] (hp : {p} ∈ K.faces)
    (x y : LabelledState k C K)
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → x.1 e = y.1 e)
    (hσ : ∀ t : K.OrdTriangle, ¬(t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p) →
      (x.2 t : ℕ) = y.2 t)
    (i : SimpleClass C) (s : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p} → StateIndex k C)
    (hs : ∀ e, s e ∈ verticalSet k p (edgeEnd p e.1) i (pairLabels k x p (edgeEnd p e.1))
      (pairLabels k y p (edgeEnd p e.1))) :
    ∃ z : LabelledState k C (layerPre K p), lowState k z = x ∧ highState k z = y ∧
      pairLabels k z (highCopy p p) (lowCopy p p) = i ∧
      ∀ e, stateIndex k z.1 (verticalTriangle e) (z.2 _) = s e := by
  classical
  set lE := mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p)
  set hE := mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p)
  set lT := mapTriangle (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p)
  set hT := mapTriangle (highCopy p) strictMono_topCopy (image_highCopy_mem K p)
  let ℓ : (layerPre K p).OrdEdge → SimpleClass C := fun e =>
    if h : ∃ e', lE e' = e then x.1 h.choose
    else if h' : ∃ e', hE e' = e then y.1 h'.choose else i
  have hℓx : ∀ e, ℓ (lE e) = x.1 e := fun e => by
    have h : ∃ e', lE e' = lE e := ⟨e, rfl⟩
    simp only [ℓ, dif_pos h]
    exact congrArg x.1 (mapEdge_injective _ _ _ h.choose_spec)
  have hℓy : ∀ e, ℓ (hE e) = y.1 e := fun e => by
    by_cases h : ∃ e', lE e' = hE e
    · simp only [ℓ, dif_pos h]
      obtain ⟨h₁, h₂⟩ := mapEdge_lowCopy_eq_highCopy h.choose_spec
      rw [h₁, hl e h₂]
    · have h' : ∃ e', hE e' = hE e := ⟨e, rfl⟩
      simp only [ℓ, dif_neg h, dif_pos h']
      exact congrArg y.1 (mapEdge_injective _ _ _ h'.choose_spec)
  have hℓi : ℓ (verticalEdge hp) = i := by
    have h : ¬∃ e', lE e' = verticalEdge hp := fun ⟨e', h⟩ =>
      (lowCopy_eq_highCopy_iff.1 (congrArg (fun e => e.1.2) h)).2 rfl
    have h' : ¬∃ e', hE e' = verticalEdge hp := fun ⟨e', h⟩ => by
      obtain ⟨h₁, h₂⟩ := lowCopy_eq_highCopy_iff.1 (congrArg (fun e => e.1.1) h).symm
      exact h₂ h₁.symm
    simp only [ℓ, dif_neg h, dif_neg h']
  let σ : (layerPre K p).OrdTriangle → StateIndex k C := fun t =>
    if h : ∃ t', lT t' = t then stateIndex k x.1 h.choose (x.2 _)
    else if h' : ∃ t', hT t' = t then stateIndex k y.1 h'.choose (y.2 _)
    else if h'' : ∃ e, verticalTriangle e = t then s h''.choose else Classical.arbitrary _
  have hσx : ∀ t, σ (lT t) = stateIndex k x.1 t (x.2 t) := fun t => by
    have h : ∃ t', lT t' = lT t := ⟨t, rfl⟩
    simp only [σ, dif_pos h]
    rw [mapTriangle_injective _ _ _ h.choose_spec]
  have hσy : ∀ t, σ (hT t) = stateIndex k y.1 t (y.2 t) := fun t => by
    by_cases h : ∃ t', lT t' = hT t
    · simp only [σ, dif_pos h]
      obtain ⟨h₁, h₂⟩ := mapTriangle_lowCopy_eq_highCopy h.choose_spec
      rw [h₁]
      refine stateIndex_congr k (hl _ ?_) (hl _ ?_) (hl _ ?_) (hσ t h₂)
      all_goals
        rintro (h' | h') <;>
          simp [OrdTriangle.edge0, OrdTriangle.edge1, OrdTriangle.edge2] at h' <;> simp [h'] at h₂
    · have h' : ∃ t', hT t' = hT t := ⟨t, rfl⟩
      simp only [σ, dif_neg h, dif_pos h']
      rw [mapTriangle_injective _ _ _ h'.choose_spec]
  have hσs : ∀ e, σ (verticalTriangle e) = s e := fun e => by
    have h : ¬∃ t', lT t' = verticalTriangle e := fun ⟨t', h⟩ => (verticalTriangle_ne e t').1 h.symm
    have h' : ¬∃ t', hT t' = verticalTriangle e := fun ⟨t', h⟩ =>
      (verticalTriangle_ne e t').2 h.symm
    have h'' : ∃ e', verticalTriangle e' = verticalTriangle e := ⟨e, rfl⟩
    simp only [σ, dif_neg h, dif_neg h', dif_pos h'']
    exact congrArg s (verticalTriangle_injective h''.choose_spec)
  have hlab : ∀ t, (σ t).labels = (ℓ t.edge0, ℓ t.edge1, ℓ t.edge2) := by
    intro t
    rcases layer_triangle_cases t with ⟨t', rfl⟩ | ⟨t', rfl⟩ | ⟨e, rfl⟩
    · rw [hσx]
      exact Prod.ext (hℓx _).symm (Prod.ext (hℓx _).symm (hℓx _).symm)
    · rw [hσy]
      exact Prod.ext (hℓy _).symm (Prod.ext (hℓy _).symm (hℓy _).symm)
    · rw [hσs, (mem_verticalSet k (edgeEnd_ne e) _ _ _ _).1 (hs e), pairLabels_edgeEnd,
        pairLabels_edgeEnd]
      have h := verticalTriangle_edges hp e
      split_ifs at h ⊢ <;> rw [h.1, h.2.1, h.2.2, hℓx, hℓy, hℓi]
  choose j hj using fun t => exists_stateIndex_eq ℓ t (σ t) (hlab t)
  have hval : ∀ t, (j t : ℕ) = (σ t).2.2.2 := fun t =>
    congrArg (fun s : StateIndex k C => (s.2.2.2 : ℕ)) (hj t)
  refine ⟨⟨ℓ, j⟩, LabelledState.ext' k (funext hℓx) fun t => ?_,
    LabelledState.ext' k (funext hℓy) fun t => ?_, ?_, fun e => (hj _).trans (hσs e)⟩
  · exact (hval _).trans (congrArg (fun s : StateIndex k C => (s.2.2.2 : ℕ)) (hσx t))
  · exact (hval _).trans (congrArg (fun s : StateIndex k C => (s.2.2.2 : ℕ)) (hσy t))
  · exact (pairLabels_edge k _ (verticalEdge hp) (Or.inr rfl)).trans hℓi

open Classical in
/-- **A sum over the states of a layer with given ends.** -/
theorem sum_layerStates [Fintype (SimpleClass C)] [Fintype (LabelledState k C (layerPre K p))]
    [Fintype K.OrdEdge] (hp : {p} ∈ K.faces) (x y : LabelledState k C K)
    (hl : ∀ e : K.OrdEdge, ¬(e.1.1 = p ∨ e.1.2 = p) → x.1 e = y.1 e)
    (hσ : ∀ t : K.OrdTriangle, ¬(t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p) →
      (x.2 t : ℕ) = y.2 t)
    {M : Type*} [AddCommMonoid M] (G : LabelledState k C (layerPre K p) → M)
    (F : ∀ i, (∀ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}, verticalSet k p (edgeEnd p e.1) i
      (pairLabels k x p (edgeEnd p e.1)) (pairLabels k y p (edgeEnd p e.1))) → M)
    (hGF : ∀ z i s, lowState k z = x → highState k z = y →
      pairLabels k z (highCopy p p) (lowCopy p p) = i →
      (∀ e, stateIndex k z.1 (verticalTriangle e) (z.2 _) = (s e).1) → G z = F i s) :
    ∑ z with lowState k z = x ∧ highState k z = y, G z = ∑ i, ∑ s, F i s := by
  rw [Finset.sum_subtype _ (p := fun z => lowState k z = x ∧ highState k z = y) fun z => by simp,
    ← Fintype.sum_sigma']
  refine Fintype.sum_bijective (fun z => ⟨pairLabels k z.1 (highCopy p p) (lowCopy p p), fun e =>
    ⟨stateIndex k z.1.1 (verticalTriangle e) (z.1.2 _), by
      have h := stateIndex_verticalTriangle_mem k hp z.1 e
      rwa [z.2.1, z.2.2] at h⟩⟩) ⟨fun z z' h => ?_, fun q => ?_⟩ _ _
    fun z => hGF z.1 _ _ z.2.1 z.2.2 rfl fun e => rfl
  · exact Subtype.ext (layerState_ext k hp (z.2.1.trans z'.2.1.symm) (z.2.2.trans z'.2.2.symm)
      (congrArg Sigma.fst h) fun e => congrArg (fun q => (q.2 e).1) h)
  · obtain ⟨z, h₁, h₂, h₃, h₄⟩ := exists_layerState k hp x y hl hσ q.1 (fun e => (q.2 e).1)
      fun e => (q.2 e).2
    refine ⟨⟨z, h₁, h₂⟩, ?_⟩
    obtain ⟨i, s⟩ := q
    subst h₃
    exact Sigma.ext rfl (heq_of_eq (funext fun e => Subtype.ext (h₄ e)))

end ShortProofs.TuraevViroExtended
