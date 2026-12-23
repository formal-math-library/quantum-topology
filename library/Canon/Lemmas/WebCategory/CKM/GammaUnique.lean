/-
The functor `Γ_n` is determined by its values.
-/
import Canon.Lemmas.WebCategory.CKM.Image
import Canon.Lemmas.WebCategory.FunctorUnique

/-!
# The functor `Γ_n` is unique

Two functors of CKM type agree on the strands and on the merges, splits, tags, cups and caps.  As
every `SL_n` web is made from these, the functors are isomorphic as monoidal functors.

## Main results

* `Skein.CKM.GammaFunctor.exists_iso`: this isomorphism.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace Skein.CKM.GammaFunctor

open PlanarWebSignature PlanarWebCategory

variable {K : Type} [Field K] {n : ℕ} {q : Kˣ} [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

variable (Γ Γ' : GammaFunctor n q)

/-- The comparison of two functors of CKM type is natural at the morphism `g`. -/
abbrev Natural {X Y : Spider n q} (g : X ⟶ Y) : Prop :=
  IsNaturalAt Γ.functor Γ'.functor Γ.colourIso Γ'.colourIso g

/-- The comparison on a strand `k⁺`. -/
theorem comparison_up (k : Label n) :
    (comparison Γ.functor Γ'.functor Γ.colourIso Γ'.colourIso (Spider.up q k)).hom =
      (Γ.upIso k).hom ≫ (Γ'.upIso k).inv := by
  rw [comparison_ofColour]
  simp [colourIso]

/-- The comparison on a strand `k⁻`. -/
theorem comparison_down (k : Label n) :
    (comparison Γ.functor Γ'.functor Γ.colourIso Γ'.colourIso (Spider.down q k)).hom =
      (Γ.downIso k).hom ≫ (Γ'.downIso k).inv := by
  rw [comparison_ofColour]
  simp [colourIso]

/-- The comparison on the empty word. -/
theorem comparison_unit :
    (comparison Γ.functor Γ'.functor Γ.colourIso Γ'.colourIso (𝟙_ (Spider n q))).hom =
      (Functor.Monoidal.εIso Γ.functor).symm.hom ≫ (Functor.Monoidal.εIso Γ'.functor).symm.inv :=
  rfl

/-- The comparison is natural at the cups. -/
theorem natural_cup (c : (signature n).Colour) : Γ.Natural Γ' (piece _ (.cup c)) := by
  obtain ⟨k, e⟩ := c
  obtain rfl | rfl := Int.units_eq_one_or e
  · have h : Γ.Natural Γ' (Spider.cupUp q k) := .of_coordinates (Γ.comparison_unit Γ')
      (comparison_tensor (Γ.comparison_up Γ' k) (Γ.comparison_down Γ' k)) (by
        simpa using (Γ.map_cupUp k).trans (Γ'.map_cupUp k).symm)
    exact h
  · have h : Γ.Natural Γ' (Spider.cupDown q k) := .of_coordinates (Γ.comparison_unit Γ')
      (comparison_tensor (Γ.comparison_down Γ' k) (Γ.comparison_up Γ' k)) (by
        simpa using Hopf.FDRep.hom_ext ((Γ.map_cupDown k).trans (Γ'.map_cupDown k).symm))
    exact h

/-- The comparison is natural at the caps. -/
theorem natural_cap (c : (signature n).Colour) : Γ.Natural Γ' (piece _ (.cap c)) := by
  obtain ⟨k, e⟩ := c
  obtain rfl | rfl := Int.units_eq_one_or e
  · have h : Γ.Natural Γ' (Spider.capUp q k) := .of_coordinates
      (comparison_tensor (Γ.comparison_up Γ' k) (Γ.comparison_down Γ' k)) (Γ.comparison_unit Γ') (by
        simpa using Hopf.FDRep.hom_ext ((Γ.map_capUp k).trans (Γ'.map_capUp k).symm))
    exact h
  · have h : Γ.Natural Γ' (Spider.capDown q k) := .of_coordinates
      (comparison_tensor (Γ.comparison_down Γ' k) (Γ.comparison_up Γ' k)) (Γ.comparison_unit Γ') (by
        simpa using (Γ.map_capDown k).trans (Γ'.map_capDown k).symm)
    exact h

/-- The comparison is natural at the merges. -/
theorem natural_merge (k l : Label n) (h : k.1 + l.1 < n) :
    Γ.Natural Γ' (Spider.mergeHom q k l h) :=
  .of_coordinates (comparison_tensor (Γ.comparison_up Γ' k) (Γ.comparison_up Γ' l))
    (Γ.comparison_up Γ' _) (by
      simpa using Hopf.FDRep.hom_ext ((Γ.map_merge k l h).trans (Γ'.map_merge k l h).symm))

/-- The comparison is natural at the splits. -/
theorem natural_split (k l : Label n) (h : k.1 + l.1 < n) :
    Γ.Natural Γ' (Spider.splitHom q k l h) :=
  .of_coordinates (Γ.comparison_up Γ' _)
    (comparison_tensor (Γ.comparison_up Γ' k) (Γ.comparison_up Γ' l)) (by
      simpa using Hopf.FDRep.hom_ext ((Γ.map_split k l h).trans (Γ'.map_split k l h).symm))

/-- The comparison is natural at the tags. -/
theorem natural_tag (k : Label n) : Γ.Natural Γ' (Spider.tagHom q k) :=
  .of_coordinates (Γ.comparison_up Γ' k) (Γ.comparison_down Γ' _) (by
      simpa using Hopf.FDRep.hom_ext ((Γ.map_tag k).trans (Γ'.map_tag k).symm))

/-- The comparison is natural at the splits of `n`. -/
theorem natural_splitTop (k : Label n) : Γ.Natural Γ' (Spider.splitTop q k) :=
  .of_coordinates (Γ.comparison_unit Γ')
    (comparison_tensor (Γ.comparison_up Γ' k) (Γ.comparison_up Γ' _)) (by
      simpa using Hopf.FDRep.hom_ext (LinearMap.ext_ring
        ((Γ.map_splitTop k).trans (Γ'.map_splitTop k).symm)))

/-- The comparison is natural at the vertex of a merge. -/
theorem natural_mergeVertex (k l : Label n) (h : k.1 + l.1 < n) :
    Γ.Natural Γ' (piece (relations n q) (.vertex (⟨.merge k l h, (0 : Fin 3)⟩ : Vertex n))) := by
  have e : mergeWeb K k.1 l.1 = PresentedBicategory.whisk K [upward k] []
      (PresentedBicategory.whisk K [upward l] []
        (layer K [] (.vertex (⟨.merge k l h, (0 : Fin 3)⟩ : Vertex n)) []) *
          layer K [] (.cap (upward l)) [downward k, upward (k.add l h)]) *
        layer K [] (.cap (upward k)) [upward (k.add l h)] := by
    rw [mergeWeb, if_neg (by omega), dif_pos ⟨k.2.1, l.2.1⟩, dif_pos h]
    simp only [map_mul, whisk_layer, List.append_nil]
    rfl
  exact IsNaturalAt.of_bend (a := downward l) (x := []) (w := [downward k, upward (k.add l h)])
    (Γ.natural_cup Γ' _) (IsNaturalAt.of_bend (a := downward k) (x := [upward l])
      (w := [upward (k.add l h)]) (Γ.natural_cup Γ' _)
        ((Γ.natural_merge Γ' k l h).of_diagEq (.of_eq (mergeHom_mem K k l h) e)))

/-- The comparison is natural at the vertex of a split. -/
theorem natural_splitVertex (k l : Label n) (h : k.1 + l.1 < n) :
    Γ.Natural Γ' (piece (relations n q) (.vertex (⟨.split k l h, (0 : Fin 3)⟩ : Vertex n))) := by
  have e : splitWeb K k.1 l.1 = PresentedBicategory.whisk K [upward (k.add l h)] []
      (layer K [] (.vertex (⟨.split k l h, (0 : Fin 3)⟩ : Vertex n)) []) *
        layer K [] (.cap (upward (k.add l h))) [upward k, upward l] := by
    rw [splitWeb, if_neg (by omega), dif_pos ⟨k.2.1, l.2.1⟩, dif_pos h]
    simp only [whisk_layer, List.append_nil]
    rfl
  exact IsNaturalAt.of_bend (a := downward (k.add l h)) (x := []) (w := [upward k, upward l])
    (Γ.natural_cup Γ' _) ((Γ.natural_split Γ' k l h).of_diagEq (.of_eq (splitHom_mem K k l h) e))

/-- The comparison is natural at the tags that both strands enter. -/
theorem natural_tagInVertex (k : Label n) :
    Γ.Natural Γ' (piece (relations n q) (.vertex (⟨.tagIn k, (0 : Fin 2)⟩ : Vertex n))) := by
  have e : tagWeb K k = PresentedBicategory.whisk K [upward k] []
      (layer K [] (.vertex (⟨.tagIn k, (0 : Fin 2)⟩ : Vertex n)) []) *
        layer K [] (.cap (upward k)) [downward k.compl] := by
    simp only [whisk_layer, List.append_nil]
    rfl
  exact IsNaturalAt.of_bend (a := downward k) (x := []) (w := [downward k.compl])
    (Γ.natural_cup Γ' _) ((Γ.natural_tag Γ' k).of_diagEq (.of_eq
      (PresentedBicategory.mul_mem_cells (layer_mem _ _ _ rfl rfl) (layer_mem _ _ _ rfl rfl)) e))

/-- The comparison is natural at the tags that both strands leave. -/
theorem natural_tagOutVertex (k : Label n) :
    Γ.Natural Γ' (piece (relations n q) (.vertex (⟨.tagOut k.compl, (1 : Fin 2)⟩ : Vertex n))) := by
  have ht : (signature n).legs (⟨.tagOut k.compl, (1 : Fin 2)⟩ : Vertex n) =
      [upward k, upward k.compl] := by
    simp [signature, VertexKind.baseLegs, Label.compl_compl]
  have hm : layer K [] (.vertex (⟨.tagOut k.compl, (1 : Fin 2)⟩ : Vertex n)) [] ∈
      webSpan K [] (upward k :: [upward k.compl]) := layer_mem_webSpan rfl (by simp [Piece.cod, ht])
  have e : splitWeb K k.1 k.compl.1 = layer K [] (.cup (upward k)) [] *
      PresentedBicategory.whisk K [upward k] [] (PresentedBicategory.whisk K [downward k] []
        (layer K [] (.vertex (⟨.tagOut k.compl, (1 : Fin 2)⟩ : Vertex n)) []) *
          layer K [] (.cap (downward k)) [upward k.compl]) := by
    have hk := k.2
    have hc : k.compl.1 = n - k.1 := rfl
    rw [splitWeb, if_neg (by omega), dif_pos ⟨k.2.1, k.compl.2.1⟩, dif_neg (by omega),
      dif_pos ⟨k.2.2, k.compl.2.2⟩]
    simp only [whisk_layer, List.append_nil]
    rfl
  exact .of_legs ht ((Γ.natural_splitTop Γ' k).of_diagEq
    ((DiagEq.of_eq (splitTop_mem K k) e).trans (cup_bend (relations n q) hm)))

/-- The comparison is natural at every vertex. -/
theorem natural_vertex (v : Vertex n) : Γ.Natural Γ' (piece (relations n q) (.vertex v)) := by
  have turn : ∀ v : Vertex n, Γ.Natural Γ' (piece (relations n q) (.vertex v)) →
      Γ.Natural Γ' (piece (relations n q) (.vertex ((signature n).turn v))) := fun v h =>
    h.turn (Γ.natural_cup Γ') (Γ.natural_cap Γ')
  obtain ⟨x, i⟩ := v
  cases x with
  | merge k l h =>
    have h₀ := Γ.natural_mergeVertex Γ' k l h
    have h₁ := turn _ h₀
    have h₂ := turn _ h₁
    fin_cases i
    exacts [h₀, h₁, h₂]
  | split k l h =>
    have h₀ := Γ.natural_splitVertex Γ' k l h
    have h₁ := turn _ h₀
    have h₂ := turn _ h₁
    fin_cases i
    exacts [h₀, h₁, h₂]
  | tagIn k =>
    have h₀ := Γ.natural_tagInVertex Γ' k
    have h₁ := turn _ h₀
    fin_cases i
    exacts [h₀, h₁]
  | tagOut k =>
    have h₁ := Γ.natural_tagOutVertex Γ' k.compl
    rw [k.compl_compl] at h₁
    have h₀ := turn _ h₁
    rw [show (signature n).turn (⟨.tagOut k, (1 : Fin 2)⟩ : Vertex n) =
      (⟨.tagOut k, (0 : Fin 2)⟩ : Vertex n) from
        congrArg (fun i : Fin 2 => (⟨.tagOut k, i⟩ : Vertex n)) (show (1 : Fin 2) + 1 = 0 from rfl)]
      at h₀
    fin_cases i
    exacts [h₀, h₁]

/-- **The functor `Γ_n` is unique**: two functors of CKM type are isomorphic as monoidal functors,
by an isomorphism that respects the identifications of their values on the strands. -/
theorem exists_iso : ∃ θ : Γ.functor ≅ Γ'.functor, θ.hom.IsMonoidal ∧
    (∀ k, θ.hom.app (Spider.up q k) = (Γ.upIso k).hom ≫ (Γ'.upIso k).inv) ∧
      ∀ k, θ.hom.app (Spider.down q k) = (Γ.downIso k).hom ≫ (Γ'.downIso k).inv := by
  obtain ⟨θ, h, hθ⟩ := exists_iso_of_pieces (F := Γ.functor) (F' := Γ'.functor) (e := Γ.colourIso)
    (e' := Γ'.colourIso) fun p => by
      cases p with
      | cup c => exact Γ.natural_cup Γ' c
      | cap c => exact Γ.natural_cap Γ' c
      | vertex v => exact Γ.natural_vertex Γ' v
  refine ⟨θ, h, fun k => (hθ _).trans ?_, fun k => (hθ _).trans ?_⟩ <;> simp [colourIso]

end Skein.CKM.GammaFunctor
