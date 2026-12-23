import Canon.Lemmas.CombinatorialMap.DualFaceCut
import Canon.Lemmas.Supplements.LevinWen.HalvedGenus

/-!
# A disc of vertices in a map with halved edges

Let a combinatorial map on the sphere get a new vertex in the middle of every edge. A set of old
vertices that is cut out by a disc, with the middles of the edges inside the disc, is cut out by a
disc that crosses as many edges.

## Main definitions

* `Supplements.LevinWen.withMiddles`: a set of vertices with the middles of its edges.

## Main results

* `Supplements.LevinWen.isFaceCut_dual_halved`: the disc.
-/

universe t

namespace Supplements.LevinWen

open CombinatorialMapB

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F}

variable (M) in
/-- A set of vertices with the middles of the edges that have both ends in it. -/
def withMiddles (R : Set V) : Set (V ⊕ E) :=
  {x | Sum.elim (· ∈ R) (fun e => ∀ d, M.edge d = e → M.vert d ∈ R) x}

/-- The middle of an edge belongs to the set if both ends do. -/
theorem inr_mem_withMiddles {R : Set V} {d : D} :
    .inr (M.edge d) ∈ withMiddles M R ↔ M.vert d ∈ R ∧ M.vert (M.flip d) ∈ R := by
  refine ⟨fun h => ⟨h d rfl, h _ (M.edge_flip_eq d)⟩, fun h x hx => ?_⟩
  rcases (M.edge_eq_iff d x).1 hx.symm with rfl | rfl
  exacts [h.1, h.2]

/-- A path of edges gives the path of their halves. -/
theorem exists_isPath_halved {P : V ⊕ E → Prop} :
    ∀ {γ : List D} {v w : V}, M.IsPath γ v w →
      (∀ x ∈ γ, P (.inl (M.vert x)) ∧ P (.inr (M.edge x)) ∧ P (.inl (M.vert (M.flip x)))) →
        ∃ γ', (halved M).IsPath γ' (.inl v) (.inl w) ∧
          ∀ x ∈ γ', P ((halved M).vert x) ∧ P ((halved M).vert ((halved M).flip x))
  | [], v, w, h, _ => ⟨[], congrArg Sum.inl h, by simp⟩
  | d :: γ, v, w, h, hS => by
    obtain ⟨rfl, hγ⟩ : M.vert d = v ∧ M.IsPath γ (M.vert (M.flip d)) w := h
    obtain ⟨h₁, h₂, h₃⟩ := hS d List.mem_cons_self
    obtain ⟨γ', hγ', hP⟩ := exists_isPath_halved hγ fun x hx => hS x (List.mem_cons_of_mem d hx)
    have e : (halved M).vert (.inr (M.flip d)) = .inr (M.edge d) :=
      congrArg Sum.inr (M.edge_flip_eq d)
    refine ⟨.inl d :: .inr (M.flip d) :: γ', ⟨rfl, e, hγ'⟩, fun x hx => ?_⟩
    obtain rfl | hx := List.mem_cons.1 hx
    · exact ⟨h₁, h₂⟩
    obtain rfl | hx := List.mem_cons.1 hx
    · exact ⟨e ▸ h₂, h₃⟩
    · exact hP x hx

/-- A set of vertices is connected if every middle of an edge in it is next to an old vertex in it
and the old vertices are connected. -/
theorem reflTransGen_faceStep_halved {Q : Set (V ⊕ E)}
    (hQ : ∀ e, .inr e ∈ Q → ∃ d, M.edge d = e ∧ .inl (M.vert d) ∈ Q)
    (h : ∀ v w, .inl v ∈ Q → .inl w ∈ Q →
      Relation.ReflTransGen ((halved M).dual.FaceStep Q) (.inl v) (.inl w)) :
    ∀ x ∈ Q, ∀ y ∈ Q, Relation.ReflTransGen ((halved M).dual.FaceStep Q) x y := by
  have key (x) (hx : x ∈ Q) : ∃ v, .inl v ∈ Q ∧
      Relation.ReflTransGen ((halved M).dual.FaceStep Q) x (.inl v) ∧
        Relation.ReflTransGen ((halved M).dual.FaceStep Q) (.inl v) x := by
    obtain v | e := x
    · exact ⟨v, hx, .refl, .refl⟩
    · obtain ⟨d, rfl, hd⟩ := hQ e hx
      exact ⟨M.vert d, hd, .single ⟨.inl d, rfl, rfl, hx, hd⟩, .single ⟨.inr d, rfl, rfl, hd, hx⟩⟩
  intro x hx y hy
  obtain ⟨v, hv, hxv, -⟩ := key x hx
  obtain ⟨w, hw, -, hwy⟩ := key y hy
  exact hxv.trans ((h v w hv hw).trans hwy)

/-- **The face cut of a disc of vertices.** For a map on the sphere, a set `R` of vertices and its
complement, both non-empty and connected by paths inside them, with `n ≥ 2` edges from `R` to its
complement, form with the middles of the edges a face cut of the dual of the map with halved
edges. -/
theorem isFaceCut_dual_halved (hM : M.HasGenus 0) {R : Set V} (hne : R.Nonempty)
    (hne' : Rᶜ.Nonempty)
    (hR : ∀ v ∈ R, ∀ w ∈ R, ∃ γ, M.IsPath γ v w ∧
      ∀ x ∈ γ, M.vert x ∈ R ∧ M.vert (M.flip x) ∈ R)
    (hR' : ∀ v ∉ R, ∀ w ∉ R, ∃ γ, M.IsPath γ v w ∧
      ∀ x ∈ γ, M.vert x ∉ R ∧ M.vert (M.flip x) ∉ R)
    {n : ℕ} (hn : n = {h : D | M.vert h ∈ R ∧ M.vert (M.flip h) ∉ R}.ncard) (h2 : 2 ≤ n) :
    (halved M).dual.IsFaceCut (withMiddles M R) n where
  hasGenus := (hasGenus_halved hM).dual
  nonempty := hne.elim fun v hv => ⟨.inl v, hv⟩
  compl_nonempty := hne'.elim fun v hv => ⟨.inl v, hv⟩
  connected := by
    refine reflTransGen_faceStep_halved (fun e he => ?_) fun v w hv hw => ?_
    · obtain ⟨d, rfl⟩ := M.edge_surjective e
      exact ⟨d, rfl, he d rfl⟩
    · obtain ⟨γ, hγ, h⟩ := hR v hv w hw
      obtain ⟨γ', hγ', h'⟩ := exists_isPath_halved (P := (· ∈ withMiddles M R)) hγ fun x hx =>
        ⟨(h x hx).1, inr_mem_withMiddles.2 (h x hx), (h x hx).2⟩
      exact hγ'.reflTransGen_faceStep_dual h'
  connected_compl := by
    refine reflTransGen_faceStep_halved (fun e he => ?_) fun v w hv hw => ?_
    · by_contra h
      exact he fun d hd => by_contra fun h' => h ⟨d, hd, h'⟩
    · obtain ⟨γ, hγ, h⟩ := hR' v hv w hw
      obtain ⟨γ', hγ', h'⟩ := exists_isPath_halved (P := (· ∈ (withMiddles M R)ᶜ)) hγ
        fun x hx => ⟨(h x hx).1, fun h' => (h x hx).1 (inr_mem_withMiddles.1 h').1, (h x hx).2⟩
      exact hγ'.reflTransGen_faceStep_dual h'
  ncard_cutDarts := by
    rw [ncard_cutDarts_dual, hn, ← Set.ncard_image_of_injective
      {h : D | M.vert h ∈ R ∧ M.vert (M.flip h) ∉ R} (Sum.inl_injective (β := D))]
    refine congrArg Set.ncard (Set.ext fun x => ?_)
    obtain d | d := x
    · refine Iff.trans ?_ Sum.inl_injective.mem_set_image.symm
      exact and_congr_right fun h => not_congr (inr_mem_withMiddles.trans (and_iff_right h))
    · exact iff_of_false (fun h => h.2 (inr_mem_withMiddles.1 h.1).1) (by simp)
  two_le := h2

end Supplements.LevinWen
