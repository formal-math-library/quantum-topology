/-
Non-elliptic webs span the G2 spider.
-/
import Canon.Lemmas.Skein.Spider.G2.SingleRelations
import Canon.Lemmas.Skein.Spider.Reduction
import Canon.Skein.Spider.G2Spider

/-!
# Non-elliptic G2 webs span

A loop is a scalar and a face with at most five sides is a combination of webs with fewer
vertices, so the non-elliptic webs with given ends span the morphisms of the spider.

* `Skein.G2.span_nonElliptic_eq_top`: the spanning statement.
-/

universe u

open CategoryTheory PresentedBicategory

namespace Skein.G2

open PlanarWebSignature PlanarWebCategory

variable {K : Type u} [CommRing K] (v : Kˣ)

/-- The pictures that a non-elliptic web does not contain. -/
inductive Elliptic : ∀ {s t : List singleSignature.Colour}, singleSignature.Web s t → Prop
  /-- A loop. -/
  | loop : Elliptic (⟨_, loopLayers_isWeb⟩ : singleSignature.Web [] [])
  /-- A monogon. -/
  | monogon : Elliptic (⟨_, monogonLayers_isWeb⟩ : singleSignature.Web [] (strands 1))
  /-- A bigon. -/
  | bigon : Elliptic (⟨_, bigonLayers_isWeb⟩ : singleSignature.Web (strands 1) (strands 1))
  /-- A face with three, four or five sides. -/
  | polygon (m : Fin 3) :
      Elliptic (⟨_, polygonLayers_isWeb m⟩ : singleSignature.Web [] (strands (m.1 + 3)))

/-- The combinations of webs on `k` legs with fewer than `n` vertices. -/
def fewVertices (K : Type u) [CommRing K] (k n : ℕ) : Submodule K (singleSignature.Diagram K) :=
  Submodule.span K ((fun x : singleSignature.Web [] (strands k) => layerProd K x.1) ''
    {x | numVertices x.1 < n})

/-- A web with few vertices. -/
theorem layerProd_mem_fewVertices {k n : ℕ} {x : List singleSignature.Layer}
    (h : singleSignature.IsWeb [] (strands k) x) (hn : numVertices x < n) :
    layerProd K x ∈ fewVertices K k n :=
  Submodule.subset_span ⟨⟨x, h⟩, hn, rfl⟩

/-- Rotation keeps the number of vertices. -/
theorem rotated_mem_fewVertices {k n : ℕ} {a : singleSignature.Diagram K}
    (ha : a ∈ fewVertices K k n) : rotated k a ∈ fewVertices K k n := by
  have h : (fewVertices K k n) ≤ (fewVertices K k n).comap
      (((LinearMap.mulLeft K (layer (S := singleSignature) K [] (.cup ()) [])).comp
        (LinearMap.mulRight K (layer (S := singleSignature) K [] (.cap ()) (strands k)))).comp
          (whisk K (strands 1) (strands 1)).toLinearMap) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    have hweb : singleSignature.IsWeb [] (strands k)
        ([between 0 (.cup ()) 0] ++ whiskLayers (strands 1) (strands 1) x.1 ++
          [between 0 (.cap ()) k]) := by
      refine ((?_ : singleSignature.IsWeb [] (strands 1 ++ [] ++ strands 1) _).append
        (x.2.whisk (strands 1) (strands 1))).append ?_
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · refine ⟨rfl, rfl, ?_, ?_⟩
        · show strands 1 ++ strands k ++ strands 1 = strands 0 ++ strands 2 ++ strands k
          simp only [List.replicate_append_replicate]
          congr 1
          omega
        · simp [IsDiag, Piece.cod]
    have e : layer (S := singleSignature) K [] (.cup ()) [] *
        (whisk K (strands 1) (strands 1) (layerProd K x.1) *
          layer (S := singleSignature) K [] (.cap ()) (strands k)) =
        layerProd K ([between 0 (.cup ()) 0] ++ whiskLayers (strands 1) (strands 1) x.1 ++
          [between 0 (.cap ()) k]) := by
      simp [layerProd, layer, whisk_prod, whiskLayers]
      rfl
    show _ * (_ * _) ∈ fewVertices K k n
    refine e ▸ layerProd_mem_fewVertices hweb ?_
    simpa [numVertices, Piece.numVertices, whiskLayers, Function.comp_def] using hx
  simpa [rotated, mul_assoc] using h ha

/-- An iterated rotation keeps the number of vertices. -/
theorem rotated_iterate_mem_fewVertices {k n : ℕ} {a : singleSignature.Diagram K}
    (ha : a ∈ fewVertices K k n) (i : ℕ) : (rotated k)^[i] a ∈ fewVertices K k n := by
  induction i with
  | zero => exact ha
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact rotated_mem_fewVertices ih

/-- The non-elliptic webs span the morphisms of the G2 spider. -/
theorem span_nonElliptic_eq_top (s t : List singleSignature.Colour) :
    Submodule.span K (Set.range fun c : {c : singleSignature.WebClass s t // IsNonElliptic c} =>
      (ofWebClass c.1 : (⟨s⟩ : Spider v) ⟶ ⟨t⟩)) = ⊤ := by
  let good : Set (singleSignature.Web s t) := {x | IsNonElliptic (Quot.mk _ x)}
  have h := span_eq_top_of_layerProd_mem (rel := singleRelations v) (s := s) (t := t)
    (fun x : good => layerProd K x.1.1) (fun x => prod_mem_cells x.1.2) fun d => by
    refine SetLike.le_def.1 (sup_le_sup_right (α := Submodule K (singleSignature.Diagram K))
        (Submodule.span_mono ?_) (relSpan (singleRelations v) s t))
      (mem_span_irreducible_sup
      (layerProd K) (fun l r => (whisk K l r).toLinearMap) (relSpan (singleRelations v))
      (fun x y => by simp [layerProd]) (fun l r x => by simp [layerProd, whiskLayers, whisk_prod])
      (fun hx ha => mul_mem_ideal_of_mem_cells' (prod_mem_cells hx) ha)
      (fun ha hx => mul_mem_ideal_of_mem_cells ha (prod_mem_cells hx))
      (fun l r ha => whisk_mem_ideal l r ha)
      (fun hstep => Hom₂.mk_eq_mk_iff.1 (homMk_eq_of_isotopyStep
        (rel := singleRelations v) (s := ⟨_⟩) (t := ⟨_⟩) hstep))
      Elliptic ?_ d)
    · rintro _ ⟨x, hx, rfl⟩
      refine ⟨⟨x, fun x' hx' => ?_⟩, rfl⟩
      have hiso : Isotopic x' x := Quot.eqvGen_exact hx'
      exact ⟨hx x' _ _ _ hiso .loop, hx x' _ _ _ hiso .monogon, hx x' _ _ _ hiso .bigon,
        fun m => hx x' _ _ _ hiso (.polygon m)⟩
    intro s' t' w hw
    have rel_mem : ∀ {s t : List singleSignature.Colour} {a : singleSignature.Diagram K},
        a ∈ singleRelations v s t → a ∈ webSpan K s t → a ∈ relSpan (singleRelations v) s t :=
      fun ha hm => mem_ideal_of_mem (Or.inr ha) hm
    cases hw with
    | loop =>
      refine Or.inl ⟨(), power v 10 + power v 8 + power v 2 + 1 + power v (-2) + power v (-8) +
        power v (-10), rfl, rfl, rfl, ?_⟩
      refine rel_mem ?_ (Submodule.sub_mem _ (prod_mem_cells loopLayers_isWeb)
        (Submodule.smul_mem _ _ (one_mem_cells () _)))
      exact Relation.loop
    | monogon =>
      exact Or.inr (Submodule.mem_sup_right
        (rel_mem Relation.monogon (prod_mem_cells monogonLayers_isWeb)))
    | bigon =>
      refine Or.inr ?_
      have hrel := rel_mem (Relation.bigon (v := v)) (add_mem (prod_mem_cells bigonLayers_isWeb)
        (Submodule.smul_mem _ _ (one_mem_cells () _)))
      rw [← add_sub_cancel_right (layerProd K bigonLayers)
        ((power v 6 + power v 4 + power v 2 + power v (-2) + power v (-4) + power v (-6)) •
          (1 : singleSignature.Diagram K))]
      refine sub_mem (Submodule.mem_sup_right hrel) (Submodule.mem_sup_left
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨[], rfl⟩, ?_, rfl⟩)))
      simp [numVertices, Piece.numVertices, bigonLayers]
    | polygon m =>
      refine Or.inr ?_
      obtain ⟨b, hrel, hb⟩ : ∃ b, layerProd K (polygonLayers (m.1 + 1)) - b ∈
          singleRelations v [] (strands (m.1 + 3)) ∧
          b ∈ fewVertices K (m.1 + 3) (m.1 + 3) := by
        fin_cases m
        · exact ⟨_, Relation.triangle, Submodule.smul_mem _ _ (layerProd_mem_fewVertices
            (by repeat' constructor) (by simp [numVertices, Piece.numVertices]))⟩
        · refine ⟨layerProd K (polygonLayers 2) - _, by rw [sub_sub_cancel]; exact Relation.square,
              ?_⟩
          have htree : layerProd K treeLayers ∈ fewVertices K 4 4 :=
            layerProd_mem_fewVertices (by repeat' constructor)
              (by simp [numVertices, Piece.numVertices, treeLayers])
          rw [← sub_add, sub_add_cancel_left]
          refine add_mem (Submodule.neg_mem _ (Submodule.smul_mem _ _
            (add_mem htree (rotated_mem_fewVertices htree)))) (Submodule.smul_mem _ _ ?_)
          exact add_mem
            (layerProd_mem_fewVertices (by repeat' constructor)
              (by simp [numVertices, Piece.numVertices]))
            (layerProd_mem_fewVertices (by repeat' constructor)
              (by simp [numVertices, Piece.numVertices]))
        · exact ⟨_, Relation.pentagon, Submodule.sum_mem _ fun i _ =>
              rotated_iterate_mem_fewVertices
            (Submodule.sub_mem _
              (layerProd_mem_fewVertices (by repeat' constructor)
                (by simp [numVertices, Piece.numVertices, fiveTreeLayers]))
              (layerProd_mem_fewVertices (by repeat' constructor)
                (by simp [numVertices, Piece.numVertices, strandVertexLayers]))) i⟩
      have hn : numVertices (polygonLayers (m.1 + 1)) = m.1 + 3 := by
        fin_cases m <;> rfl
      have hmem : layerProd K (polygonLayers (m.1 + 1)) - b ∈ webSpan K [] (strands (m.1 + 3)) :=
        Submodule.sub_mem _ (prod_mem_cells (polygonLayers_isWeb m))
          ((Submodule.span_le.2 (by rintro _ ⟨x, -, rfl⟩; exact prod_mem_cells x.2) :
            fewVertices K (m.1 + 3) (m.1 + 3) ≤ webSpan K [] (strands (m.1 + 3))) hb)
      rw [← sub_add_cancel (layerProd K (polygonLayers (m.1 + 1))) b, hn]
      exact add_mem (Submodule.mem_sup_right (rel_mem hrel hmem)) (Submodule.mem_sup_left hb)
  refine eq_top_iff.2 (h.ge.trans (Submodule.span_le.2 ?_))
  rintro _ ⟨x, rfl⟩
  exact Submodule.subset_span ⟨⟨_, x.2⟩, rfl⟩

end Skein.G2
