/-
The map of a band read on expansions.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Excision.IteratedBands
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.BandExpansion

/-!
# The value of a band

The map of a band takes the vertices of one labelling to the sum, over the colours of the new
edge and the summands of expansions of the tube vertex, of the vertices of the band and the
vertices kept.

## Main results

* `TuraevViro.Excision.IsBandGluing.bandMap_eq_sum`: **the map of a band on vertices.**
* `TuraevViro.Excision.IsBandGluing.exists_expansion`: the tube vertex has expansions.
* `TuraevViro.Excision.IsBandGluing.exists_summand`: the vertices of one summand exist.
-/

universe w v u

noncomputable section

namespace TuraevViro.Excision

open CategoryTheory MonoidalCategory Autonomous TensorCat PreAbstractSimplicialComplex StringNet
open ShortProofs.TuraevViroExtended
open scoped TensorProduct

variable {n₀ n : ℕ} {ι₀ ι α J : Type} {K₀ : PreAbstractSimplicialComplex (Fin n₀)}
  {P₀ : Set (Fin 3 → Fin n₀)} {v₀ : ι₀ → Fin n₀} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {word : J → List α} {L : List α}
  {Pl : MergePlan word L} {U : DiscClosure K₀ P₀ v₀} {T : DiscClosure K P v} {a b : ι₀}
  {j : ι → ι₀} {emb : α → K.Dart} {cell : J → K.OrdTriangle}
  {ιD : K₀.Dart ⊕ Bool → K.Dart}
  {keep : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} → K.OrdTriangle ⊕ ι}
  {em : K₀.OrdEdge ⊕ PUnit.{1} → K.OrdEdge}

/-- Morphisms equal after casts to one object are equal after a cast. -/
theorem comp_eqToHom_of_comp_eqToHom {C : Type u} [Category.{v} C] {X A B B' : C} {x : X ⟶ A}
    {y : X ⟶ B} {r : A = B'} {q : B = B'} (h : x ≫ eqToHom r = y ≫ eqToHom q) (p : A = B) :
    x ≫ eqToHom p = y := by
  subst p r
  simpa using h

/-- A morphism zero after a cast is zero. -/
theorem eq_zero_of_comp_eqToHom {C : Type u} [Category.{v} C] [Preadditive C] {X A B : C}
    {x : X ⟶ A} {p : A = B} (h : x ≫ eqToHom p = 0) : x = 0 := by
  subst p
  simpa using h

namespace IsBandGluing

section Cells

variable (hT : IsBandGluing Pl U T a b j emb cell ιD keep em)

include hT

/-- A 2-cell kept keeps its sides. -/
theorem walk_keep (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (hf : f.1 ≠ Sum.inr a) :
    (walk U.toMap (U.base.1 f.1)).map (fun d => ιD (Sum.inl d)) =
      walk T.toMap (T.base.1 (keep f)) := by
  rw [← hT.isMerged.walk_kept f fun e => hf (congrArg Subtype.val e)]
  show _ = (walk (tubeMap U.toMap U.base hT.ne) (Sum.inl (U.base.1 f.1))).map ιD
  rw [walk_tubeMap_of_ne _ _ _ hf f.2, List.map_map]
  rfl

/-- A side of a 2-cell kept lies in it. -/
theorem face_inl {d : K₀.Dart} (ha : U.toMap.face d ≠ Sum.inr a)
    (hb : U.toMap.face d ≠ Sum.inr b) :
    T.toMap.face (ιD (Sum.inl d)) = keep ⟨U.toMap.face d, hb⟩ := by
  refine (mem_walk_base_iff T.toMap T.base.2 _ _).1 ?_
  rw [← hT.walk_keep ⟨U.toMap.face d, hb⟩ ha]
  exact List.mem_map_of_mem (f := fun x => ιD (Sum.inl x))
    ((mem_walk_base_iff U.toMap U.base.2 _ _).2 rfl)

/-- The sides of the first surface keep their orientations. -/
theorem orientation_inl (d : K₀.Dart) :
    T.orientation.1 (ιD (Sum.inl d)) = U.orientation.1 d :=
  (hT.orientation_eq (Sum.inl d)).symm

/-- Every 2-cell is a triangle of the band or is kept. -/
theorem cell_or_keep (f : K.OrdTriangle ⊕ ι) :
    (∃ x, f = Sum.inl (cell x)) ∨
      ∃ g : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}, g.1 ≠ Sum.inr a ∧ keep g = f := by
  by_cases hf : ∃ x, f = Sum.inl (cell x)
  · exact Or.inl hf
  · obtain ⟨g, hg, he⟩ := hT.isMerged.exists_keep_eq hT.isBand T.base.2
      fun i _ hi => hf ⟨i, hi⟩
    exact Or.inr ⟨g, fun e => hg (Subtype.ext e), he⟩

/-- A side of a triangle of the band lies in it. -/
theorem face_emb {x : α} {i : J} (hx : x ∈ word i) :
    T.toMap.face (emb x) = Sum.inl (cell i) := by
  refine (mem_walk_base_iff T.toMap T.base.2 _ _).1 ?_
  rw [← hT.isBand.walk_eq i]
  exact List.mem_map_of_mem hx

/-- The two sides of the new edge are sides of the band. -/
theorem exists_inr (e : Bool) : ∃ x ∈ L, ιD (Sum.inr e) = emb x := by
  have hmem : Sum.inr e ∈ walk (tubeMap U.toMap U.base hT.ne)
      ((tubeBase U.toMap U.base hT.ne).1 ⟨Sum.inr a, hT.ne⟩) := by
    show Sum.inr e ∈ walk (tubeMap U.toMap U.base hT.ne) (Sum.inl (U.base.1 (Sum.inr a)))
    rw [walk_tubeMap]
    cases e <;> simp
  have h := List.mem_map_of_mem (f := ιD) hmem
  rw [hT.isMerged.walk_merged] at h
  obtain ⟨x, hx, he⟩ := List.mem_map.1 h
  exact ⟨x, hx, he.symm⟩

/-- Every edge is one of the first surface or of the band. -/
theorem edge_cases (e : K.OrdEdge) :
    (∃ x, T.toMap.edge (emb x) = e) ∨
      ∃ d, em (Sum.inl (U.toMap.edge d)) = e ∧ T.toMap.edge (ιD (Sum.inl d)) = e := by
  obtain ⟨x, rfl⟩ := T.toMap.edge_surjective e
  by_cases hx : x ∈ Set.range ιD
  · obtain ⟨d | s, rfl⟩ := hx
    · exact Or.inr ⟨d, hT.isMerged.edge_apply (Sum.inl d), rfl⟩
    · obtain ⟨y, -, hy⟩ := hT.exists_inr s
      exact Or.inl ⟨y, congrArg T.toMap.edge hy.symm⟩
  · rw [hT.isMerged.range_eq] at hx
    simp only [Set.mem_ofPred_eq, not_forall] at hx
    obtain ⟨p, -, hx⟩ := hx
    rcases (show x = emb p.1 ∨ x = emb p.2 by tauto) with rfl | rfl
    exacts [Or.inl ⟨p.1, rfl⟩, Or.inl ⟨p.2, rfl⟩]

/-- The colours of the sides of the band given by colours of the tube. -/
theorem exists_colours {S : Type*} [Nonempty S] (m : K₀.OrdEdge ⊕ PUnit.{1} → S) :
    ∃ μ : α → S, ∀ z x, x ∈ L → ιD z = emb x →
      μ x = m ((tubeMap U.toMap U.base hT.ne).edge z) := by
  classical
  refine ⟨fun x => if h : ∃ z, ιD z = emb x then
    m ((tubeMap U.toMap U.base hT.ne).edge h.choose) else Classical.arbitrary S,
    fun z x _ h => ?_⟩
  have he : ∃ z, ιD z = emb x := ⟨z, h⟩
  refine (dif_pos he).trans ?_
  rw [hT.isMerged.injective (he.choose_spec.trans h.symm)]

end Cells

section Value

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (hT : IsBandGluing Pl U T a b j emb cell ιD keep em) (hs : Pl.spokes ≠ [])
  (Y₀ : ι₀ → Center C)
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (π : Y₀ b ⊗ Y₀ a ⟶ 𝟙_ (Center C)) (l : K₀.OrdEdge → SimpleClass C)
  (ψ : ∀ f, 𝟙_ C ⟶ cellWord U.toMap U.orientation U.base (U.colours Y₀) l f)
  (σ : α → Bool) (hσ : ∀ x, T.orientation.1 (emb x) = σ x)

include hσ hs in
/-- **Expansions of the tube vertex exist** when the vertices kept are nonzero. -/
theorem exists_expansion (hψ : ∀ f, f ≠ Sum.inr a → f ≠ Sum.inr b → ψ f ≠ 0) (κ : SimpleClass C)
    (μ : α → SimpleClass C)
    (hμ : ∀ z x, x ∈ L → ιD z = emb x →
      μ x = Sum.elim l (fun _ => κ) ((tubeMap U.toMap U.base hT.ne).edge z))
    (t : 𝟙_ C ⟶ listObj (fun x => signed (σ x) (μ x).out) L) :
    Nonempty (MergePlan.Expansion k Pl r.1 σ μ t) := by
  classical
  obtain rfl : σ = fun x => T.orientation.1 (emb x) := funext fun x => (hσ x).symm
  refine MergePlan.nonempty_expansion k (hT.mergeEquiv k hs Y₀ r).toLinearMap
    (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := T.colours (Y₀ ∘ j))
      (base' := tubeBase U.toMap U.base hT.ne) hT.isBand hs hT.isMerged hT.orientation_eq
      (fun _ _ => rfl) (if_pos rfl) (hT.colours_keep Y₀)).choose_spec.2 hμ
    (hT.mergeEquiv k hs Y₀ r).surjective
    (fun f => if hf : f.1 = Sum.inr a then 0 else ψ f.1 ≫ eqToHom
      (discWord_tubeMap_of_ne U.orientation hT.ne (U.colours Y₀)
        (fun e => (Sum.elim l (fun _ => κ) e).out) f hf))
    (fun f hf => ?_) t
  have hfa : f.1 ≠ Sum.inr a := fun e => hf (Subtype.ext e)
  rw [dif_neg hfa]
  exact fun h => hψ f.1 hfa f.2 (eq_zero_of_comp_eqToHom h)

include hσ in
/-- **The map of a band on vertices.** -/
theorem bandMap_eq_sum [Fintype (SimpleClass C)]
    (μ : SimpleClass C → α → SimpleClass C)
    (hμ : ∀ κ z x, x ∈ L → ιD z = emb x →
      μ κ x = Sum.elim l (fun _ => κ) ((tubeMap U.toMap U.base hT.ne).edge z))
    (t : ∀ κ, 𝟙_ C ⟶ listObj (fun x => signed (σ x) (μ κ x).out) L)
    (ht : ∀ κ p, (r.1 κ • tubeVertex U.orientation hT.ne (U.colours Y₀)
      (fun e => (Sum.elim l (fun _ => κ) e).out) rfl rfl π
      (ψ (Sum.inr a)) (ψ (Sum.inr b))) ≫ eqToHom p = t κ)
    (e : ∀ κ, MergePlan.Expansion k Pl r.1 σ (μ κ) (t κ))
    (lab : ∀ κ, Fin (e κ).size → K.OrdEdge → SimpleClass C)
    (hem : ∀ κ i s, lab κ i (em s) = Sum.elim l (fun _ => κ) s)
    (hl : ∀ κ i x, lab κ i (T.toMap.edge (emb x)) = (e κ).label i x)
    (Z : ∀ κ i f, 𝟙_ C ⟶
      cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) (lab κ i) f)
    (hZb : ∀ κ i x p, Z κ i (Sum.inl (cell x)) ≫ eqToHom p = (e κ).vertex i x)
    (hZk : ∀ κ i (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (_ : f.1 ≠ Sum.inr a) p,
      Z κ i (keep f) ≫ eqToHom p = ψ f.1) :
    hT.bandMap k hs Y₀ r π (discLabelIncl k U.toMap U.orientation U.base (U.colours Y₀) l
        (PiTensorProduct.tprod k ψ)) =
      ∑ κ, ∑ i, (e κ).coeff i • discLabelIncl k T.toMap T.orientation T.base
        (T.colours (Y₀ ∘ j)) (lab κ i) (PiTensorProduct.tprod k (Z κ i)) := by
  classical
  obtain rfl : σ = fun x => T.orientation.1 (emb x) := funext fun x => (hσ x).symm
  simp only [bandMap, LinearMap.comp_apply, LinearEquiv.coe_coe]
  rw [LinearEquiv.symm_apply_eq]
  refine (tubeInsertion_tprod k U.orientation hT.ne rfl rfl π r.1 l ψ).trans ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun κ _ => ?_
  rw [← map_smul, ← MultilinearMap.map_update_smul]
  refine (MergePlan.map_sum_expansion k (hT.mergeEquiv k hs Y₀ r).toLinearMap
    (MergePlan.exists_mergeEquiv k r (base := T.base) (Y := T.colours (Y₀ ∘ j))
      (base' := tubeBase U.toMap U.base hT.ne) hT.isBand hs hT.isMerged hT.orientation_eq
      (fun _ _ => rfl) (if_pos rfl) (hT.colours_keep Y₀)).choose_spec.2 (hμ κ) (e κ) (lab κ)
    (hem κ) (hl κ) (Z κ) (fun i x => ?_) _ (fun p => ?_) (fun i f hf p => ?_)).symm
  · simp only [MergePlan.bandVertices, discHollow,
      dif_pos (show T.colours (Y₀ ∘ j) (Sum.inl (cell x)) = none from rfl), Category.assoc,
      eqToHom_trans]
    rw [← hZb κ i x ((discWord_of_eq_none rfl _).trans
      (MergePlan.listObj_eq_of_map_map (f := id) (g := emb)
        ((List.map_id _).trans (hT.isBand.walk_eq x).symm) fun d _ y _ he => by
          obtain rfl : d = emb y := he
          simp only [leg, hl]))]
    exact ((Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))).symm
  · refine (@Function.update_self _ _ (_) _ _ _).trans ?_
    rw [← ht κ p.symm]
    simp
  · refine Eq.trans ?_ (@Function.update_of_ne _ _ (_) _ _ hf _
      (fun s : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b} => ψ s.1 ≫ oldWord U.orientation hT.ne
        (U.colours Y₀) (fun e => (Sum.elim l (fun _ => κ) e).out) s)).symm
    have hfa : f.1 ≠ Sum.inr a := fun h => hf (Subtype.ext h)
    simp only [oldWord, dif_neg hfa]
    refine Eq.trans ?_ (congrArg (· ≫ eqToHom (discWord_tubeMap_of_ne U.orientation hT.ne
      (U.colours Y₀) (fun s => (Sum.elim l (fun _ => κ) s).out) f hfa))
        (hZk κ i f hfa (p.trans (discWord_tubeMap_of_ne U.orientation hT.ne (U.colours Y₀)
          (fun s => (Sum.elim l (fun _ => κ) s).out) f hfa).symm)))
    exact ((Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))).symm

omit [MonoidalPreadditive C] [PivotalCategoryB C] [IsSpherical C] in
include hσ in
/-- **The vertices of one summand exist.** -/
theorem exists_summand (hall : ∀ i, i ∈ Pl.faces) (hcov : ∀ x, ∃ i, x ∈ word i)
    (κ : SimpleClass C) (μ : α → SimpleClass C)
    (hμ : ∀ z x, x ∈ L → ιD z = emb x →
      μ x = Sum.elim l (fun _ => κ) ((tubeMap U.toMap U.base hT.ne).edge z))
    (lab' : α → SimpleClass C) (hL : ∀ x ∈ L, lab' x = μ x)
    (hS : ∀ p ∈ Pl.spokes, lab' p.1 = lab' p.2)
    (χ : ∀ i, 𝟙_ C ⟶ listObj (fun x => signed (σ x) (lab' x).out) (word i)) :
    ∃ (lab : K.OrdEdge → SimpleClass C)
      (Z : ∀ f, 𝟙_ C ⟶ cellWord T.toMap T.orientation T.base (T.colours (Y₀ ∘ j)) lab f),
      (∀ s, lab (em s) = Sum.elim l (fun _ => κ) s) ∧
      (∀ x, lab (T.toMap.edge (emb x)) = lab' x) ∧
      (∀ x p, Z (Sum.inl (cell x)) ≫ eqToHom p = χ x) ∧
      ∀ (f : {f : K₀.OrdTriangle ⊕ ι₀ // f ≠ Sum.inr b}) (_ : f.1 ≠ Sum.inr a) p,
        Z (keep f) ≫ eqToHom p = ψ f.1 := by
  classical
  obtain rfl : σ = fun x => T.orientation.1 (emb x) := funext fun x => (hσ x).symm
  obtain ⟨lab, hlab, hlab'⟩ := MergePlan.exists_labels hT.isBand hall hcov T.base.2 hT.isMerged
    (Sum.elim l fun _ => κ) lab'
    (fun z x hx hz => (hL x hx).trans (hμ z x hx hz)) hS
  obtain ⟨Z, hZ, hZ'⟩ := MergePlan.exists_vertices (h := hT.isMerged) (hP := hT.isBand)
    (Y := T.colours (Y₀ ∘ j)) hall (fun _ => rfl) hlab' hlab χ
    (fun f => if hf : f.1 = Sum.inr a then 0 else ψ f.1 ≫ eqToHom
      (discWord_tubeMap_of_ne U.orientation hT.ne (U.colours Y₀)
        (fun e => (Sum.elim l (fun _ => κ) e).out) f hf))
    hT.orientation_eq (hT.colours_keep Y₀)
  refine ⟨lab, Z, hlab, hlab', fun x p => ?_, fun f hf p => ?_⟩
  · have h := hZ x
    simp only [MergePlan.bandVertices, discHollow,
      dif_pos (show T.colours (Y₀ ∘ j) (Sum.inl (cell x)) = none from rfl), Category.assoc,
      eqToHom_trans] at h
    exact comp_eqToHom_of_comp_eqToHom h p
  · exact comp_eqToHom_of_comp_eqToHom
      ((hZ' f (fun e => hf (congrArg Subtype.val e))
        (p.trans (discWord_tubeMap_of_ne U.orientation hT.ne (U.colours Y₀)
          (fun e => (Sum.elim l (fun _ => κ) e).out) f hf))).trans (dif_neg hf)) p

end Value

end IsBandGluing

end TuraevViro.Excision
