import Canon.Lemmas.Autonomous.ListTensor
import Canon.Published3.StringNet.PlanarGraphValue

/-!
# Contracting several edges of a planar graph at once

Two vertices that are joined by several neighbouring edges may be replaced by one vertex, with the
composition of their colours along all these edges.

## Main results

* `Published3.PlanarGraph.HasValue.glue`: several edges between two vertices.
* `Published3.PlanarGraph.HasValue.isolated`: a vertex without half-edges is a factor.
* `Published3.PlanarGraph.HasValue.induction_closed`: induction for graphs without legs.
* `Published3.PlanarGraph.HasValue.append`: a disjoint union.
-/

namespace Published3.PlanarGraph

open CategoryTheory MonoidalCategory BordismPresentation.StringNet Autonomous

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w} {F : κ → C}

/-- The same vertex with its word written in another way. -/
theorem vertex_cast {L L' : List (κ × Bool)} (h : L = L')
    (c : 𝟙_ C ⟶ lineObj (L.map (outgoing F))) :
    (⟨L', c ≫ castLine (congrArg (List.map (outgoing F)) h)⟩ : Vertex F) = ⟨L, c⟩ := by
  subst h
  simp

/-- Between no strands a morphism is inserted as it is. -/
theorem insertLine_nil {m : List (C × Bool)} (f : 𝟙_ C ⟶ lineObj m) :
    insertLine [] [] f ≫ castLine (List.append_nil m) = f := by
  have h := appIso_nil_right_inv (fun a : C × Bool => _root_.StringNet.signed a.2 a.1) m
  have h' : (castIso (fun a : C × Bool => _root_.StringNet.signed a.2 a.1)
      (List.append_nil m)).hom = castLine (List.append_nil m) := rfl
  rw [h'] at h
  have h1 : insertLine [] [] f = (λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫
      (appIso (fun a : C × Bool => _root_.StringNet.signed a.2 a.1) m []).inv := by
    change (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).inv ≫ f ▷ 𝟙_ C ≫
      (appIso (fun a : C × Bool => _root_.StringNet.signed a.2 a.1) m []).inv) ≫ (λ_ _).hom = _
    rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
  rw [h1, Category.assoc, Category.assoc]
  erw [h]
  rw [rightUnitor_naturality, unitors_inv_equal, Iso.inv_hom_id_assoc]

theorem insertLine_cast {l l' m m' : List (C × Bool)} (h : l = l') (k : m = m')
    (f : 𝟙_ C ⟶ lineObj m) :
    insertLine l [] f =
      castLine (by rw [h]) ≫ insertLine l' [] (f ≫ castLine k) ≫ castLine (by rw [h, k]) := by
  subst h k
  simp

/-- An endomorphism of the unit put in as the vector of a vertex without half-edges is a factor. -/
theorem Vertex.insert_nil (c z : 𝟙_ C ⟶ 𝟙_ C) :
    Vertex.insert (F := F) [] [] [] z c = ⟨[], c ≫ z⟩ := by
  refine congrArg (fun x => (⟨[], x⟩ : Vertex F)) ?_
  have h : insertLine (C := C) [] [] (m := []) c = c := by
    change (λ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ ((λ_ (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫
      (λ_ (𝟙_ C)).hom = c
    calc _ = 𝟙 _ ⊗≫ c ⊗≫ 𝟙 _ := by monoidal
      _ = c := by monoidal
  calc _ = z ≫ c := by
        change z ≫ 𝟙 _ ≫ insertLine [] [] (m := []) c ≫ 𝟙 _ = _
        rw [h, Category.id_comp, Category.comp_id]
    _ = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ z ≫ c ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
        monoidal
    _ = (λ_ (𝟙_ C)).inv ≫ (c ▷ 𝟙_ C ≫ 𝟙_ C ◁ z) ≫ (λ_ (𝟙_ C)).hom := by
        rw [whisker_exchange]
    _ = c ≫ z := by monoidal

variable [PivotalCategoryB C]

theorem glueLines_cast {U U' X X' W W' : List (C × Bool)} (hU : U = U') (hX : X = X')
    (hW : W = W') (f : 𝟙_ C ⟶ lineObj (U ++ X)) (g : 𝟙_ C ⟶ lineObj (oppositeLine X ++ W)) :
    glueLines U X W f g = glueLines U' X' W' (f ≫ castLine (by rw [hU, hX]))
      (g ≫ castLine (by rw [hX, hW])) ≫ castLine (by rw [hU, hW]) := by
  subst hU hX hW
  simp

/-- The composition along several edges contracts the first edge last. -/
theorem glueLines_cons (a : C × Bool) (X U W : List (C × Bool))
    (f : 𝟙_ C ⟶ lineObj (U ++ a :: X)) (g : 𝟙_ C ⟶ lineObj (oppositeLine (a :: X) ++ W)) :
    glueLines U (a :: X) W f g =
      glueLines (U ++ [a]) X (opposite a :: W) (f ≫ castLine (by simp))
        (g ≫ castLine (by simp [oppositeLine])) ≫
        castLine (show _ = U ++ ([a, opposite a] ++ W) by simp) ≫ removeLine U W (turnOff a) := by
  simp only [glueLines, contractLines, Category.assoc]
  rw [insertLine_cast (show U ++ a :: X = (U ++ [a]) ++ X by simp)
    (show oppositeLine (a :: X) ++ W = oppositeLine X ++ opposite a :: W by simp [oppositeLine])]
  simp

/-- The other halves of the edges of a word, in the reverse order. -/
abbrev otherHalves (X : List (κ × Bool)) : List (κ × Bool) :=
  (X.map otherHalf).reverse

/-- Several edges between two vertices are contracted at once: the word of the first vertex ends
with their halves, and the word of the second begins with the other halves in the reverse order. -/
theorem HasValue.glue {S : List (Vertex F)} {v : Vertex F} (X : List (κ × Bool)) (b : κ × Bool)
    (U W : List (κ × Bool)) (c : 𝟙_ C ⟶ lineObj ((U ++ (X ++ [b])).map (outgoing F)))
    (d : 𝟙_ C ⟶ lineObj ((otherHalves (X ++ [b]) ++ W).map (outgoing F)))
    (h : HasValue ((⟨U ++ W, glueLines (U.map (outgoing F)) ((X ++ [b]).map (outgoing F))
      (W.map (outgoing F)) (c ≫ castLine (by simp))
      (d ≫ castLine (by simp [otherHalves, oppositeLine, opposite])) ≫
        castLine (by simp)⟩ : Vertex F) :: S) v) :
    HasValue (⟨U ++ (X ++ [b]), c⟩ :: ⟨otherHalves (X ++ [b]) ++ W, d⟩ :: S) v := by
  induction X generalizing U W with
  | nil => exact HasValue.join U b W c d h
  | cons a X ih =>
    rw [← vertex_cast (F := F) (show U ++ (a :: X ++ [b]) = (U ++ [a]) ++ (X ++ [b]) by simp) c,
      ← vertex_cast (F := F) (show otherHalves (a :: X ++ [b]) ++ W =
        otherHalves (X ++ [b]) ++ (otherHalf a :: W) by simp [otherHalves]) d]
    refine ih (U ++ [a]) (otherHalf a :: W) _ _ ?_
    rw [← vertex_cast (F := F)
      (show (U ++ [a]) ++ (otherHalf a :: W) = U ++ a :: otherHalf a :: W by simp)]
    refine HasValue.loop _ _ _ _ ?_
    convert h using 2
    simp only [Vertex.eraseLoop]
    congr 1
    refine Eq.trans ?_ (congrArg (· ≫ castLine _) (glueLines_cons (outgoing F a)
      ((X ++ [b]).map (outgoing F)) (U.map (outgoing F)) (W.map (outgoing F)) _ _)).symm
    rw [glueLines_cast
      (show (U ++ [a]).map (outgoing F) = U.map (outgoing F) ++ [outgoing F a] by simp) rfl
      (show (otherHalf a :: W).map (outgoing F) = opposite (outgoing F a) :: W.map (outgoing F) by
        simp [opposite])]
    simp

/-- An isolated vertex is a factor of the value. -/
theorem HasValue.isolated {S : List (Vertex F)} {z : 𝟙_ C ⟶ 𝟙_ C} (c : 𝟙_ C ⟶ 𝟙_ C)
    (h : HasValue S ⟨[], z⟩) : HasValue (⟨[], c⟩ :: S) ⟨[], c ≫ z⟩ :=
  Vertex.insert_nil (F := F) c z ▸ HasValue.insert [] [] [] z c (by simp) h

/-- **Induction for graphs without legs.** The value of a graph without legs is found without the
legs of any vertex. -/
theorem HasValue.induction_closed {P : List (Vertex F) → (𝟙_ C ⟶ 𝟙_ C) → Prop}
    (empty : P [] (𝟙 (𝟙_ C)))
    (isolated : ∀ {S z} (c : 𝟙_ C ⟶ 𝟙_ C), HasValue S ⟨[], z⟩ → P S z → P (⟨[], c⟩ :: S) (c ≫ z))
    (perm : ∀ {S T z}, S.Perm T → HasValue S ⟨[], z⟩ → P S z → P T z)
    (rotate : ∀ {S z} (a : κ × Bool) (L : List (κ × Bool))
      (c : 𝟙_ C ⟶ lineObj ((a :: L).map (outgoing F))),
      HasValue (Vertex.rotate a L c :: S) ⟨[], z⟩ → P (Vertex.rotate a L c :: S) z →
        P (⟨a :: L, c⟩ :: S) z)
    (join : ∀ {S z} (U : List (κ × Bool)) (a : κ × Bool) (W : List (κ × Bool))
      (c : 𝟙_ C ⟶ lineObj ((U ++ [a]).map (outgoing F)))
      (d : 𝟙_ C ⟶ lineObj ((otherHalf a :: W).map (outgoing F))),
      HasValue (Vertex.join U a W c d :: S) ⟨[], z⟩ → P (Vertex.join U a W c d :: S) z →
        P (⟨U ++ [a], c⟩ :: ⟨otherHalf a :: W, d⟩ :: S) z)
    (loop : ∀ {S z} (U : List (κ × Bool)) (a : κ × Bool) (W : List (κ × Bool))
      (c : 𝟙_ C ⟶ lineObj ((U ++ a :: otherHalf a :: W).map (outgoing F))),
      HasValue (Vertex.eraseLoop U a W c :: S) ⟨[], z⟩ → P (Vertex.eraseLoop U a W c :: S) z →
        P (⟨U ++ a :: otherHalf a :: W, c⟩ :: S) z)
    {S : List (Vertex F)} {z : 𝟙_ C ⟶ 𝟙_ C} (h : HasValue S ⟨[], z⟩) : P S z := by
  generalize hv : (⟨[], z⟩ : Vertex F) = v at h
  induction h generalizing z with
  | empty =>
    obtain rfl : z = 𝟙 _ := by simpa using hv
    exact empty
  | insert U V W c d _ h ih =>
    have h0 := congrArg Sigma.fst hv
    obtain ⟨rfl, rfl, rfl⟩ : U = [] ∧ V = [] ∧ W = [] := by simpa [Vertex.insert] using h0.symm
    obtain rfl : z = d ≫ c := by simpa using hv.trans (Vertex.insert_nil (F := F) d c)
    exact isolated d h (ih rfl)
  | perm hST h ih => exact perm hST (hv ▸ h) (ih hv)
  | rotate a L c h ih => exact rotate a L c (hv ▸ h) (ih hv)
  | join U a W c d h ih => exact join U a W c d (hv ▸ h) (ih hv)
  | loop U a W c h ih => exact loop U a W c (hv ▸ h) (ih hv)

/-- The value of a disjoint union of graphs without legs is the product of the values. -/
theorem HasValue.append {S T : List (Vertex F)} {z w : 𝟙_ C ⟶ 𝟙_ C} (hS : HasValue S ⟨[], z⟩)
    (hT : HasValue T ⟨[], w⟩) : HasValue (S ++ T) ⟨[], z ≫ w⟩ := by
  refine HasValue.induction_closed (P := fun S z => HasValue (S ++ T) ⟨[], z ≫ w⟩) ?_
    (fun c _ ih => ?_) (fun h _ ih => .perm (h.append_right T) ih)
    (fun a L c _ ih => .rotate a L c ih) (fun U a W c d _ ih => .join U a W c d ih)
    (fun U a W c _ ih => .loop U a W c ih) hS
  · rwa [Category.id_comp]
  · rw [Category.assoc]
    exact .isolated c ih

end Published3.PlanarGraph
