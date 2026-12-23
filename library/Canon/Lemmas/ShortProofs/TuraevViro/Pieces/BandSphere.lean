/-
Two spheres joined by a band are a sphere.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DisjointUnion.SplitEuler
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.BandClosureSquare
import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.ComponentEuler
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandValue

/-!
# Two spheres joined by a band

A band between two circles erases one edge less than it has triangles, so it takes two from the
Euler count, and it joins the components of the two circles.  Two spheres joined by a band are
one sphere.

## Main results

* `TuraevViro.Excision.MergePlan.length_faces`: one triangle more than erased edges.
* `TuraevViro.Excision.IsBandClosure.euler_add_two`: **the count of a banded surface.**
* `TuraevViro.Excision.IsBandClosure.isSphere_of_union`: **two spheres joined are a sphere.**
-/

noncomputable section

open PreAbstractSimplicialComplex Function CombinatorialMapB

namespace ShortProofs.TuraevViroExtended

/-- The Euler characteristic of a connected map is that of its one component. -/
theorem componentEulerChar_eq_of_connected {D V E F : Type*} [Finite D]
    {M : CombinatorialMapB D V E F} (hconn : ∀ x y, M.component x = M.component y) (d : D) :
    M.componentEulerChar (M.component d) = (Nat.card V : ℤ) - Nat.card E + Nat.card F := by
  have hu : ∀ s : Set D, (∀ x, x ∈ s) → s = Set.univ := fun s h => Set.eq_univ_of_forall h
  rw [componentEulerChar, hu {x | M.component x = M.component d} fun x => hconn x d]
  simp [Set.image_univ, M.vert_surjective.range_eq, M.edge_surjective.range_eq,
    M.face_surjective.range_eq, Set.ncard_univ]

end ShortProofs.TuraevViroExtended

namespace TuraevViro.Excision

open ShortProofs.TuraevViroExtended
open ShortProofs.TuraevViro (IsDisjointUnion)

universe t s

/-- **A plan merges one triangle more than it erases edges.** -/
theorem MergePlan.length_faces {α : Type t} {J : Type s} {word : J → List α} {L : List α}
    (P : MergePlan word L) : P.faces.length = P.spokes.length + 1 := by
  induction P with
  | start j => rfl
  | turn L₁ L₂ P ih => exact ih
  | merge j R₁ b R₂ h P ih => exact congrArg (· + 1) ih

variable {n : ℕ} {ι₀ ι α J : Type} {word : J → List α} {L : List α} {Pl : MergePlan word L}
  {K₀ K : PreAbstractSimplicialComplex (Fin n)} {P₀ P : Set (Fin 3 → Fin n)}
  {v₀ : ι₀ → Fin n} {v : ι → Fin n} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v}
  {a b : ι₀} {jD : ι → ι₀} {emb : α → K.Dart} {tri : J → K.OrdTriangle} {c : K.Dart}

/-- **A band takes two from the Euler count.** -/
theorem IsBandClosure.euler_add_two [Finite ι₀] [Finite ι]
    (h : IsBandClosure Pl U T a b id jD emb tri c) :
    (n : ℤ) - Nat.card K.OrdEdge + Nat.card (K.OrdTriangle ⊕ ι) + 2 =
      (n : ℤ) - Nat.card K₀.OrdEdge + Nat.card (K₀.OrdTriangle ⊕ ι₀) := by
  classical
  have : Finite K.Dart := Subtype.finite
  have : Finite K.OrdTriangle := Subtype.finite
  have : Finite K.OrdEdge := Subtype.finite
  have : Finite K₀.OrdTriangle := Subtype.finite
  have : Finite K₀.OrdEdge := Subtype.finite
  have := Fintype.ofFinite K.OrdEdge
  have := Fintype.ofFinite K₀.OrdEdge
  have hT := h.isBandGluing
  have hm := hT.isMerged
  set M' := tubeMap U.toMap U.base hT.ne
  -- the edges are those of the tube and the erased ones
  have hnd := hT.isBand.nodup_sides T.base.2
  rw [List.map_append, List.nodup_append', List.map_flatMap] at hnd
  obtain ⟨-, hnd, -⟩ := hnd
  have hsp : (Pl.spokes.map fun p => T.toMap.edge (emb p.1)).Nodup := by
    rw [List.nodup_flatMap] at hnd
    refine List.pairwise_map.2 (hnd.2.imp_of_mem fun {p q} hp hq hpq e => ?_)
    rcases (T.toMap.edge_eq_iff _ _).1 e with e | e
    · exact hpq (a := emb p.1) (by simp) (by simp [e])
    · refine hpq (a := emb p.1) (by simp) ?_
      have := hT.isBand.flip_eq q hq
      rw [e, T.toMap.flip_flip] at this
      simp [this]
  have hedge : Nat.card K.OrdEdge =
      Nat.card (K₀.OrdEdge ⊕ PUnit.{1}) + Pl.spokes.length := by
    have he : (Finset.univ : Finset K.OrdEdge) = Finset.univ.image h.edgeMap ∪
        (Pl.spokes.map fun p => T.toMap.edge (emb p.1)).toFinset := by
      refine Eq.symm (Finset.eq_univ_of_forall fun e => ?_)
      obtain ⟨x, rfl⟩ := T.toMap.edge_surjective e
      by_cases hx : x ∈ Set.range h.dartMap
      · obtain ⟨z, rfl⟩ := hx
        exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨_, Finset.mem_univ _, hm.edge_apply z⟩)
      · refine Finset.mem_union_right _ (List.mem_toFinset.2 (List.mem_map.2 ?_))
        rw [hm.range_eq] at hx
        simp only [Set.mem_ofPred_eq, not_forall] at hx
        obtain ⟨p, hp, hx⟩ := hx
        refine ⟨p, hp, ?_⟩
        rcases (show x = emb p.1 ∨ x = emb p.2 by tauto) with rfl | rfl
        · rfl
        · rw [← hT.isBand.flip_eq p hp, T.toMap.edge_flip_eq]
    have hdisj : Disjoint (Finset.univ.image h.edgeMap)
        (Pl.spokes.map fun p => T.toMap.edge (emb p.1)).toFinset := by
      simp only [Finset.disjoint_left, Finset.mem_image, Finset.mem_univ, true_and,
        List.mem_toFinset, List.mem_map]
      rintro _ ⟨e, rfl⟩ ⟨p, hp, he⟩
      obtain ⟨z, rfl⟩ := M'.edge_surjective e
      have hrange : ∀ z, h.dartMap z ≠ emb p.1 ∧ h.dartMap z ≠ emb p.2 := fun z => by
        have := hm.range_eq.subset ⟨z, rfl⟩
        exact this p hp
      rw [hm.edge_apply] at he
      rcases (T.toMap.edge_eq_iff _ _).1 he with e | e
      · exact (hrange z).1 e
      · exact (hrange z).2 (e.trans (hT.isBand.flip_eq p hp))
    have hinj : Injective h.edgeMap := fun e e' he => by
      obtain ⟨z, rfl⟩ := M'.edge_surjective e
      obtain ⟨z', rfl⟩ := M'.edge_surjective e'
      rw [hm.edge_apply, hm.edge_apply] at he
      rcases (T.toMap.edge_eq_iff _ _).1 he with e | e
      · rw [hm.injective e]
      · rw [← hm.flip_apply] at e
        rw [hm.injective e, M'.edge_flip_eq]
    rw [Nat.card_eq_fintype_card, ← Finset.card_univ, he, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ hinj, List.toFinset_card_of_nodup hsp, List.length_map,
      Nat.card_eq_fintype_card, Finset.card_univ]
  -- the 2-cells are those kept and the triangles
  have hface : Nat.card (K.OrdTriangle ⊕ ι) + 2 =
      Nat.card (K₀.OrdTriangle ⊕ ι₀) + Pl.faces.length := by
    let Z := {f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} // f ≠ ⟨Sum.inr a, hT.ne⟩}
    have hbij : Bijective
        (Sum.elim (fun f : Z => h.keep f.1) fun i : {i // i ∈ Pl.faces} => Sum.inl (tri i.1)) := by
      refine ⟨Injective.sumElim
        (fun f g e => Subtype.ext (hm.keep_injective f.2 g.2 e))
        (fun i i' e => Subtype.ext (hT.isBand.cell_injective e))
        fun f i => hm.keep_ne f.1 f.2 i.1 i.2, fun f => ?_⟩
      by_cases hf : ∀ i ∈ Pl.faces, f ≠ Sum.inl (tri i)
      · obtain ⟨g, hg, he⟩ := hm.exists_keep_eq hT.isBand T.base.2 hf
        exact ⟨Sum.inl ⟨g, hg⟩, he⟩
      · simp only [not_forall, not_not] at hf
        obtain ⟨i, hi, rfl⟩ := hf
        exact ⟨Sum.inr ⟨i, hi⟩, rfl⟩
    have hZ : Nat.card Z + 2 = Nat.card (K₀.OrdTriangle ⊕ ι₀) := by
      have e₁ : Nat.card Z + 1 = Nat.card {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} := by
        rw [← Nat.card_congr (Equiv.optionSubtypeNe
          (⟨Sum.inr a, hT.ne⟩ : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b})), Finite.card_option]
      rw [show Nat.card Z + 2 = Nat.card Z + 1 + 1 from rfl, e₁,
        ← Nat.card_congr (Equiv.optionSubtypeNe (Sum.inr b : K₀.OrdTriangle ⊕ ι₀)),
        Finite.card_option]
    have hfc : Nat.card {i // i ∈ Pl.faces} = Pl.faces.length := by
      rw [← List.toFinset_card_of_nodup hT.isBand.nodup, Nat.subtype_card Pl.faces.toFinset]
      exact fun i => List.mem_toFinset
    rw [← Nat.card_congr (Equiv.ofBijective _ hbij), Nat.card_sum, hfc]
    omega
  rw [Nat.card_sum, Nat.card_unique (α := PUnit.{1})] at hedge
  rw [MergePlan.length_faces] at hface
  omega

variable {n₁ n₂ : ℕ} {ι₁ ι₂ : Type}
  {K₁ : PreAbstractSimplicialComplex (Fin n₁)} {P₁ : Set (Fin 3 → Fin n₁)} {v₁ : ι₁ → Fin n₁}
  {K₂ : PreAbstractSimplicialComplex (Fin n₂)} {P₂ : Set (Fin 3 → Fin n₂)} {v₂ : ι₂ → Fin n₂}
  {U₁ : DiscClosure K₁ P₁ v₁} {U₂ : DiscClosure K₂ P₂ v₂} {i₁ : Fin n₁ → Fin n}
  {i₂ : Fin n₂ → Fin n} {j₁ : ι₁ → ι₀} {j₂ : ι₂ → ι₀}

/-- **Two spheres joined by a band are a sphere**, when some edge runs from the one to the
other. -/
theorem IsBandClosure.isSphere_of_union [Finite ι₁] [Finite ι₂] [Finite ι]
    (h : IsBandClosure Pl U T a b id jD emb tri c) (hU : IsDisjointUnion U U₁ U₂ i₁ i₂ j₁ j₂)
    (hconn₁ : ∀ x y, U₁.toMap.component x = U₁.toMap.component y)
    (hχ₁ : ∀ x, U₁.toMap.componentEulerChar (U₁.toMap.component x) = 2)
    (hconn₂ : ∀ x y, U₂.toMap.component x = U₂.toMap.component y)
    (hχ₂ : ∀ x, U₂.toMap.componentEulerChar (U₂.toMap.component x) = 2) (d : K.Dart)
    (hd₁ : d.1.1 ∈ Set.range i₁) (hd₂ : d.1.2 ∈ Set.range i₂) :
    (∀ x y, T.toMap.component x = T.toMap.component y) ∧
      ∀ x, T.toMap.componentEulerChar (T.toMap.component x) = 2 := by
  have : Finite ι₀ := Finite.of_surjective _ hU.discs.2
  have : Finite K.Dart := Subtype.finite
  have : Finite K₁.Dart := Subtype.finite
  have : Finite K₂.Dart := Subtype.finite
  have hside : ∀ {m : ℕ} {κ : Type} {K' : PreAbstractSimplicialComplex (Fin m)}
      {P' : Set (Fin 3 → Fin m)} {w : κ → Fin m} (S : DiscClosure K' P' w) {i : Fin m → Fin n}
      {j : κ → ι₀} (hS : ShortProofs.TuraevViro.IsPart U S i j) (x y : K'.Dart),
      S.toMap.component x = S.toMap.component y →
        T.toMap.component (h.oldDart (hS.mapDart x)) =
          T.toMap.component (h.oldDart (hS.mapDart y)) := by
    intro m κ K' P' w S i j hS x y e
    have : Finite K'.Dart := Subtype.finite
    refine CombinatorialMapB.eq_of_component_eq
      (fun z => T.toMap.component (h.oldDart (hS.mapDart z))) (fun z => ?_) (fun z => ?_) e
    · refine component_eq_of_vert_eq ?_
      change i (S.toMap.vert (S.toMap.rot z)) = i (S.toMap.vert z)
      rw [CombinatorialMapB.vert_rot_eq]
    · exact (congrArg T.toMap.component (Subtype.ext rfl :
        h.oldDart (hS.mapDart (S.toMap.flip z)) = T.toMap.flip (h.oldDart (hS.mapDart z)))).trans
        (component_flip T.toMap (h.oldDart (hS.mapDart z)))
  obtain ⟨y₁, hy₁⟩ := hd₁
  obtain ⟨y₂, hy₂⟩ := hd₂
  obtain ⟨x₁, rfl⟩ := U₁.toMap.vert_surjective y₁
  obtain ⟨x₂, rfl⟩ := U₂.toMap.vert_surjective y₂
  have hconn : ∀ x, T.toMap.component x = T.toMap.component d := by
    intro x
    obtain ⟨z | z, hz⟩ := hU.bijective_vert.2 x.1.1
    · obtain ⟨e, rfl⟩ := U₁.toMap.vert_surjective z
      rw [component_eq_of_vert_eq (M := T.toMap) (x := x)
        (y := h.oldDart (hU.left.mapDart e)) hz.symm, hside U₁ hU.left e x₁ (hconn₁ _ _)]
      exact component_eq_of_vert_eq (M := T.toMap) hy₁
    · obtain ⟨e, rfl⟩ := U₂.toMap.vert_surjective z
      rw [component_eq_of_vert_eq (M := T.toMap) (x := x)
        (y := h.oldDart (hU.right.mapDart e)) hz.symm, hside U₂ hU.right e x₂ (hconn₂ _ _),
        ← component_flip T.toMap d]
      exact component_eq_of_vert_eq (M := T.toMap) hy₂
  refine ⟨fun x y => (hconn x).trans (hconn y).symm, fun x => ?_⟩
  rw [componentEulerChar_eq_of_connected (fun x y => (hconn x).trans (hconn y).symm), Nat.card_fin]
  have e₁ := (componentEulerChar_eq_of_connected hconn₁ x₁).symm.trans (hχ₁ x₁)
  have e₂ := (componentEulerChar_eq_of_connected hconn₂ x₂).symm.trans (hχ₂ x₂)
  rw [Nat.card_fin] at e₁ e₂
  have := h.euler_add_two
  have := hU.euler_add
  omega

end TuraevViro.Excision

end
