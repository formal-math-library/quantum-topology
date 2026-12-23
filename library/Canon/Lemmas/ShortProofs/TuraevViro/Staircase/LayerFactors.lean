/-
The weight of a labelled state of a layer.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Staircase.LayerStates

/-!
# The weight of a labelled state of a layer

Off `p` every cell of the layer lies in both ends and weighs one; the two copies of `p` weigh
the inverse of the dimension of the category, the vertical edge the dimension of its label, the
edges at `p` of either end square roots, and there is one tetrahedron for a triangle at `p`.

## Main results

* `ShortProofs.TuraevViroExtended.layerEnds_weight`: the weight.
-/

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat PreAbstractSimplicialComplex
open _root_.TuraevViro _root_.TuraevViro.RelativeComplex _root_.TuraevViro.Excision

variable {n : ℕ} {ι : Type} {K : PreAbstractSimplicialComplex (Fin n)}
  {P : Set (Fin 3 → Fin n)} {v : ι → Fin n} {S : DiscClosure K P v} {p : Fin n}
  (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (r : {r : SimpleClass C → k // ∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

omit [IsAlgClosed k] [MonoidalPreadditive C] [MonoidalLinear k C] in
open Classical in
/-- The factors of the two copies of `p`. -/
theorem prod_cellFactor_vertex (a : k) :
    ∏ x, cellFactor k (x ∈ Set.range (bottomCopy (Finset.univ.erase p)))
        (x ∈ Set.range (topCopy (Finset.univ.erase p))) a D.1⁻¹ = D.1⁻¹ * D.1⁻¹ := by
  have hne : lowCopy p p ≠ highCopy p p := lowCopy_lt_highCopy.ne
  have h₁ : lowCopy p p ∉ Set.range (highCopy p) := fun ⟨b, hb⟩ =>
    (lowCopy_eq_highCopy_iff.1 hb.symm).2 (lowCopy_eq_highCopy_iff.1 hb.symm).1.symm
  have h₂ : highCopy p p ∉ Set.range (lowCopy p) := fun ⟨b, hb⟩ =>
    (lowCopy_eq_highCopy_iff.1 hb).2 rfl
  rw [Finset.prod_eq_mul (lowCopy p p) (highCopy p p) hne (fun x _ hx => ?_)
    (fun h => absurd (Finset.mem_univ _) h) fun h => absurd (Finset.mem_univ _) h]
  · simp only [cellFactor]
    rw [if_neg fun h => h₁ h.2, if_pos (Or.inl ⟨p, rfl⟩), if_neg fun h => h₂ h.1,
      if_pos (Or.inr ⟨p, rfl⟩)]
  · have hb := (eq_lowCopy_or_eq_highCopy x).resolve_right hx.2
    have hp : copyBase _ x ≠ p := fun h => hx.1 (hb.trans (congrArg (lowCopy p) h))
    exact if_pos ⟨⟨_, hb.symm⟩, ⟨copyBase _ x, (highCopy_of_ne hp).trans hb.symm⟩⟩

open Classical in
/-- The factors of the edges. -/
theorem prod_cellFactor_edge [Fintype (layerPre K p).OrdEdge]
    [Fintype {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}] (hp : {p} ∈ K.faces)
    (z : LabelledState k C (layerPre K p)) :
    ∏ e, cellFactor k
        (e ∈ Set.range (mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p)))
        (e ∈ Set.range (mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p)))
        (PivotalCategoryB.scalarDim k (z.1 e).out) (r.1 (z.1 e)) =
      PivotalCategoryB.scalarDim k (pairLabels k z (highCopy p p) (lowCopy p p)).out *
        ∏ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p},
          r.1 ((lowState k z).1 e.1) * r.1 ((highState k z).1 e.1) := by
  set lE := mapEdge (lowCopy p) strictMono_bottomCopy (image_lowCopy_mem K p)
  set hE := mapEdge (highCopy p) strictMono_topCopy (image_highCopy_mem K p)
  have hli : ∀ e', lE e' ≠ verticalEdge hp := fun e' h =>
    (lowCopy_eq_highCopy_iff.1 (congrArg (fun e => e.1.2) h)).2 rfl
  have hhi : ∀ e', hE e' ≠ verticalEdge hp := fun e' h => by
    obtain ⟨h₁, h₂⟩ := lowCopy_eq_highCopy_iff.1 (congrArg (fun e => e.1.1) h).symm
    exact h₂ h₁.symm
  let g : Option ({e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p} ⊕
      {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}) → (layerPre K p).OrdEdge := fun
    | none => verticalEdge hp
    | some (Sum.inl e) => lE e.1
    | some (Sum.inr e) => hE e.1
  have hg : Function.Injective g := by
    rintro (_ | (e | e)) (_ | (e' | e')) h
    · rfl
    · exact absurd h.symm (hli _)
    · exact absurd h.symm (hhi _)
    · exact absurd h (hli _)
    · rw [Subtype.ext (mapEdge_injective _ _ _ h)]
    · obtain ⟨-, h₂⟩ := mapEdge_lowCopy_eq_highCopy h
      exact absurd e'.2 h₂
    · exact absurd h (hhi _)
    · obtain ⟨-, h₂⟩ := mapEdge_lowCopy_eq_highCopy h.symm
      exact absurd e.2 h₂
    · rw [Subtype.ext (mapEdge_injective _ _ _ h)]
  rw [← Fintype.prod_of_injective g hg
    (fun q => cellFactor k (g q ∈ Set.range lE) (g q ∈ Set.range hE)
      (PivotalCategoryB.scalarDim k (z.1 (g q)).out) (r.1 (z.1 (g q)))) _
    (fun e he => ?_) fun q => rfl, Fintype.prod_option, Fintype.prod_sum_type,
    ← Finset.prod_mul_distrib]
  · refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun e _ => ?_)
    · simp only [cellFactor, g]
      rw [if_neg fun h => hli _ h.1.choose_spec, if_neg, pairLabels_edge k z (verticalEdge hp)
        (Or.inr rfl)]
      rintro (⟨e', h⟩ | ⟨e', h⟩)
      exacts [hli e' h, hhi e' h]
    · simp only [cellFactor, g]
      rw [if_neg fun h => ?_, if_pos (Or.inl ⟨e.1, rfl⟩), if_neg fun h => ?_,
        if_pos (Or.inr ⟨e.1, rfl⟩)]
      · rfl
      · obtain ⟨e', h'⟩ := h.1
        obtain ⟨h₁, h₂⟩ := mapEdge_lowCopy_eq_highCopy h'
        exact h₂ e.2
      · obtain ⟨e', h'⟩ := h.2
        obtain ⟨h₁, h₂⟩ := mapEdge_lowCopy_eq_highCopy h'.symm
        exact h₂ (h₁ ▸ e.2)
  · have hboth : ∀ e' : K.OrdEdge, ¬(e'.1.1 = p ∨ e'.1.2 = p) → lE e' = hE e' := fun e' h =>
      Subtype.ext (Prod.ext (highCopy_of_ne fun h' => h (Or.inl h')).symm
        (highCopy_of_ne fun h' => h (Or.inr h')).symm)
    rcases layer_edge_cases hp e with ⟨e', rfl⟩ | ⟨e', rfl⟩ | rfl
    · have hoff : ¬(e'.1.1 = p ∨ e'.1.2 = p) := fun h => he ⟨some (Sum.inl ⟨e', h⟩), rfl⟩
      exact if_pos ⟨⟨e', rfl⟩, ⟨e', (hboth e' hoff).symm⟩⟩
    · have hoff : ¬(e'.1.1 = p ∨ e'.1.2 = p) := fun h => he ⟨some (Sum.inr ⟨e', h⟩), rfl⟩
      exact if_pos ⟨⟨e', hboth e' hoff⟩, ⟨e', rfl⟩⟩
    · exact absurd ⟨none, rfl⟩ he

open Classical in
/-- **The weight of a labelled state of a layer.** -/
theorem layerEnds_weight [Fintype {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p}]
    [Fintype {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p}] (hp : {p} ∈ K.faces)
    (he : DiscsIn S (Finset.univ.erase p)) (z : LabelledState k C (layerPre K p)) :
    (stairEnds S he).weight k (stairSigns _ K P) r D z =
      (PivotalCategoryB.categoryDim k fun i : SimpleClass C => i.out)⁻¹ *
        PivotalCategoryB.scalarDim k (pairLabels k z (highCopy p p) (lowCopy p p)).out *
        (∏ e : {e : K.OrdEdge // e.1.1 = p ∨ e.1.2 = p},
          r.1 ((lowState k z).1 e.1) * r.1 ((highState k z).1 e.1)) *
        ∏ t : {t : K.OrdTriangle // t.1.1 = p ∨ t.1.2.1 = p ∨ t.1.2.2 = p},
          (StateSum.categoryModel k C).tetrahedronWeight (fun a b c => modelBasis k a b c)
            (stairSigns (Finset.univ.erase p) K P)ᶜ (fun e => label k (z.1 e)) z.2
            (layerTetrahedron t) := by
  let _ : Fintype (layerPre K p).OrdEdge := @Fintype.ofFinite _ Subtype.finite
  let _ : Fintype (layerPre K p).OrdTetrahedron := @Fintype.ofFinite _ Subtype.finite
  rw [SurfaceEnds.weight, finprod_eq_prod_of_fintype, finprod_eq_prod_of_fintype,
    finprod_eq_prod_of_fintype]
  refine congrArg₂ (· * ·) ((congrArg₂ (· * ·) ?_ (prod_cellFactor_edge k r hp z)).trans
    (mul_assoc _ _ _).symm)
    (Fintype.prod_bijective _ (bijective_layerTetrahedron S.card_le_three) _ _ fun t => rfl).symm
  refine (prod_cellFactor_vertex k D _).trans ?_
  rw [← mul_inv, ← sq, D.2]
  rfl

end ShortProofs.TuraevViroExtended
