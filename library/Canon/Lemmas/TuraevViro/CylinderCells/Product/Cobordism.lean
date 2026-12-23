/-
The product of a combinatorial surface with an interval.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Classes
import Canon.TuraevViro.Cobordism

/-!
# The product cobordism

The prisms over the faces of a combinatorial surface, glued along the squares over its edges, are a
cobordism from the surface to itself.

## Main definitions

* `TuraevViro.CombinatorialCobordism.product`: the product of a surface with an interval.
-/

open Function Equiv.Perm

namespace TuraevViro

/-- The link of a vertex is a disc when one interior edge and as many free 2-cells as edges on the
boundary start there. -/
theorem CellGluing.twiceLinkEulerChar_eq_two (G : CellGluing) {v : G.MVertex} {D : Type} [Finite D]
    {A : Set D} (hA : A.Nonempty) {L U B : D → Σ p, G.Dart p} {W : D → Σ p, G.Vertex p}
    (hL : Injective L) (hU : Injective U) (hB : Injective B) (hW : Injective W)
    (hint : {d | G.vertexOf d = v ∧ G.IsInterior d} = L '' A ∪ U '' A)
    (hfree : {d | G.vertexOf d = v ∧ ¬ G.IsInterior d} = B '' A)
    (hver : {w | Quot.mk G.SameVertex w = v} = W '' A)
    (hLL : Injective fun x => Quot.mk G.SameDirection (L x))
    (hLB : ∀ x, Quot.mk G.SameDirection (B x) = Quot.mk G.SameDirection (L x))
    (hUU : ∀ x ∈ A, ∀ y ∈ A, Quot.mk G.SameDirection (U x) = Quot.mk G.SameDirection (U y))
    (hLU : ∀ x y, Quot.mk G.SameDirection (L x) ≠ Quot.mk G.SameDirection (U y)) :
    G.twiceLinkEulerChar v = 2 := by
  obtain ⟨x₀, hx₀⟩ := hA
  have hd : Quot.mk G.SameDirection '' {d | G.vertexOf d = v} =
      (fun x => Quot.mk G.SameDirection (L x)) '' A ∪ {Quot.mk G.SameDirection (U x₀)} := by
    have h : {d | G.vertexOf d = v} = L '' A ∪ U '' A ∪ B '' A := by
      rw [← hint, ← hfree]
      ext d
      exact ⟨fun h => (em (G.IsInterior d)).imp (⟨h, ·⟩) (⟨h, ·⟩),
        fun h => h.elim And.left And.left⟩
    rw [h, Set.image_union, Set.image_union, Set.image_image, Set.image_image, Set.image_image]
    ext e
    constructor
    · rintro ((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩)
      · exact .inl ⟨x, hx, rfl⟩
      · exact .inr (hUU x hx x₀ hx₀)
      · exact .inl ⟨x, hx, (hLB x).symm⟩
    · rintro (h | rfl)
      · exact .inl (.inl h)
      · exact .inl (.inr ⟨x₀, hx₀, rfl⟩)
  have hLU' : Disjoint (L '' A) (U '' A) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, _, rfl⟩ ⟨y, _, h⟩
    exact hLU x y (congrArg _ h.symm)
  rw [twiceLinkEulerChar, hint, hfree, hver, hd, Set.ncard_union_eq hLU' (Set.toFinite _)
    (Set.toFinite _), Set.ncard_image_of_injective _ hL, Set.ncard_image_of_injective _ hU,
    Set.ncard_image_of_injective _ hB, Set.ncard_image_of_injective _ hW, Set.ncard_union_eq ?_
    (Set.toFinite _) (Set.toFinite _), Set.ncard_image_of_injective _ hLL, Set.ncard_singleton]
  · push_cast
    ring
  · rw [Set.disjoint_singleton_right]
    rintro ⟨x, _, h⟩
    exact hLU x x₀ h

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F)

theorem productDart_inj {k l : PrismDart} {x y : D} :
    productDart N k x = productDart N l y ↔ k = l ∧ x = y :=
  ((productDart_injective N).eq_iff (a := (k, x)) (b := (l, y))).trans Prod.mk_inj

/-- The name of the vertex at which a dart of a product starts. -/
theorem productVertexEquiv_vertexOf (k : PrismDart) (x : D) :
    productVertexEquiv N ((productCells N).vertexOf (productDart N k x)) =
      match k with
      | .bottom => (N.vert (N.flip x), false)
      | .lower => (N.vert x, false)
      | .up => (N.vert x, false)
      | .top => (N.vert x, true)
      | .upper => (N.vert (N.flip x), true)
      | .down => (N.vert x, true) := by
  cases k
  · exact congrArg (·, false) (vert_rot_symm_eq N (N.flip x))
  · rfl
  · rfl
  · exact congrArg (·, true) (vert_rot_symm_eq N (N.flip x))
  · rfl
  · rfl

/-- The links of the vertices of a product are discs. -/
theorem twiceLinkEulerChar_productCells (v : (productCells N).MVertex) :
    (productCells N).twiceLinkEulerChar v = 2 := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (productVertexEquiv N).symm.surjective v
  have hA : {x | N.vert x = a}.Nonempty := N.vert_surjective a
  have hinj (k : PrismDart) : Injective (productDart N k) := fun x y h =>
    ((productDart_inj N).1 h).2
  have hW : Injective fun x => (⟨N.face x, ⟨x, rfl⟩, b⟩ : Σ f, (productCells N).Vertex f) :=
    fun x y h => congrArg (fun w : Σ f, {x // N.face x = f} × Bool => w.2.1.1) h
  have hver : {w | Quot.mk (productCells N).SameVertex w = (productVertexEquiv N).symm (a, b)} =
      (fun x => ⟨N.face x, ⟨x, rfl⟩, b⟩) '' {x | N.vert x = a} := by
    ext w
    obtain ⟨_, ⟨x, rfl⟩, b'⟩ := w
    refine (Equiv.eq_symm_apply _).trans ⟨fun h => ?_, ?_⟩
    · obtain ⟨hx, rfl⟩ := Prod.mk.inj h
      exact ⟨x, hx, rfl⟩
    · rintro ⟨y, rfl, h⟩
      exact (congrArg (fun w : Σ f, {x // N.face x = f} × Bool => (N.vert w.2.1, w.2.2)) h).symm
  have hv (k : PrismDart) (x : D) : (productCells N).vertexOf (productDart N k x) =
      (productVertexEquiv N).symm (a, b) ↔ _ = (a, b) :=
    (Equiv.eq_symm_apply _).trans (iff_of_eq (congrArg (· = (a, b))
      (productVertexEquiv_vertexOf N k x)))
  have hi (k : PrismDart) (x : D) := isInterior_productCells N (d := productDart N k x)
  have hflip (x : D) : (∃ y, N.vert y = a ∧ N.flip y = x) ↔ N.vert (N.flip x) = a :=
    ⟨by rintro ⟨y, rfl, rfl⟩; rw [N.flip_flip], fun h => ⟨_, h, N.flip_flip x⟩⟩
  cases b
  · refine CellGluing.twiceLinkEulerChar_eq_two _ hA (L := productDart N .lower)
      (U := productDart N .up) (B := fun x => productDart N .bottom (N.flip x)) (hinj _) (hinj _)
      ((hinj _).comp N.flip.injective) hW ?_ ?_ hver ?_ ?_ ?_ ?_
    · ext d
      obtain ⟨k, x, rfl⟩ := exists_productDart N d
      refine (and_congr (hv k x) (hi k x)).trans ?_
      change _ ↔ (∃ y, N.vert y = a ∧ productDart N .lower y = productDart N k x) ∨
        ∃ y, N.vert y = a ∧ productDart N .up y = productDart N k x
      simp only [productDart_inj]
      cases k <;> simp [productDart]
    · ext d
      obtain ⟨k, x, rfl⟩ := exists_productDart N d
      refine (and_congr (hv k x) (not_congr (hi k x))).trans ?_
      change _ ↔ ∃ y, N.vert y = a ∧ productDart N .bottom (N.flip y) = productDart N k x
      simp only [productDart_inj]
      cases k <;> simp [productDart, hflip]
    · exact fun x y h => congrArg Prod.fst (Sum.inl_injective (congrArg (productDirection N) h))
    · exact fun x => (direction_lower N x).symm
    · exact fun x hx y hy => direction_up N (hx.trans hy.symm)
    · exact fun x y h => Sum.inl_ne_inr (congrArg (productDirection N) h)
  · refine CellGluing.twiceLinkEulerChar_eq_two _ hA
      (L := fun x => productDart N .upper (N.flip x))
      (U := productDart N .down) (B := productDart N .top) ((hinj _).comp N.flip.injective) (hinj _)
      (hinj _) hW ?_ ?_ hver ?_ ?_ ?_ ?_
    · ext d
      obtain ⟨k, x, rfl⟩ := exists_productDart N d
      refine (and_congr (hv k x) (hi k x)).trans ?_
      change _ ↔ (∃ y, N.vert y = a ∧ productDart N .upper (N.flip y) = productDart N k x) ∨
        ∃ y, N.vert y = a ∧ productDart N .down y = productDart N k x
      simp only [productDart_inj]
      cases k <;> simp [productDart, hflip]
    · ext d
      obtain ⟨k, x, rfl⟩ := exists_productDart N d
      refine (and_congr (hv k x) (not_congr (hi k x))).trans ?_
      change _ ↔ ∃ y, N.vert y = a ∧ productDart N .top y = productDart N k x
      simp only [productDart_inj]
      cases k <;> simp [productDart]
    · exact fun x y h => N.flip.injective (N.flip.injective (congrArg Prod.fst
        (Sum.inl_injective (congrArg (productDirection N) h))))
    · exact fun x => ((direction_upper N (N.flip x)).trans (congrArg (fun x => (Quot.mk _
        (productDart N .top x) : (productCells N).OrientedEdge)) (N.flip_flip x))).symm
    · exact fun x hx y hy => direction_down N (hx.trans hy.symm)
    · exact fun x y h => Sum.inl_ne_inr (congrArg (productDirection N) h)

/-- Every vertex of a product lies on the boundary. -/
theorem isBoundaryVertex_productCells (v : (productCells N).MVertex) :
    (productCells N).IsBoundaryVertex v := by
  obtain ⟨⟨a, b⟩, rfl⟩ := (productVertexEquiv N).symm.surjective v
  obtain ⟨x, rfl⟩ := N.vert_surjective a
  cases b
  · refine ⟨productDart N .bottom (N.flip x), fun h => h rfl, (Equiv.eq_symm_apply _).2 ?_⟩
    exact (productVertexEquiv_vertexOf N .bottom (N.flip x)).trans
      (congrArg (fun x => (N.vert x, false)) (N.flip_flip x))
  · exact ⟨productDart N .top x, fun h => h rfl, (Equiv.eq_symm_apply _).2
      (productVertexEquiv_vertexOf N .top x)⟩

/-- The free sides of a product: those of the polygons at the bottom, named by the other dart, and
at the top. -/
def productSide : D ⊕ D → {d : Σ f, (productCells N).Dart f // ¬ (productCells N).IsInterior d}
  | .inl x => ⟨productDart N .bottom (N.flip x), fun h => h rfl⟩
  | .inr x => ⟨productDart N .top x, fun h => h rfl⟩

theorem bijective_productSide : Bijective (productSide N) := by
  constructor
  · rintro (x | x) (y | y) h
    · exact congrArg _ (N.flip.injective ((productDart_inj N).1 (congrArg Subtype.val h)).2)
    · exact nomatch ((productDart_inj N).1 (congrArg Subtype.val h)).1
    · exact nomatch ((productDart_inj N).1 (congrArg Subtype.val h)).1
    · exact congrArg _ ((productDart_inj N).1 (congrArg Subtype.val h)).2
  · rintro ⟨d, hd⟩
    obtain ⟨k, x, rfl⟩ := exists_productDart N d
    obtain rfl | rfl := (productGlue_eq_iff N _).1 (not_not.1 hd)
    · exact ⟨.inl (N.flip x), Subtype.ext (congrArg (productDart N .bottom) (N.flip_flip x))⟩
    · exact ⟨.inr x, rfl⟩

/-- The product of a combinatorial surface with an interval, as a cobordism from the surface to
itself: a prism over every face, glued along the squares over the edges. -/
noncomputable def CombinatorialCobordism.product : CombinatorialCobordism N N where
  manifold :=
    { toCellGluing := productCells N
      twiceLinkEulerChar_eq := fun v => ⟨fun _ => twiceLinkEulerChar_productCells N v,
        fun h => absurd (isBoundaryVertex_productCells N v) h⟩ }
  side := Equiv.ofBijective _ (bijective_productSide N)
  step_inl d := by
    refine Eq.trans ?_ (mk_eq_productDart N _ .bottom _).symm
    exact congrArg (productDart N .bottom) (N.flip.symm_apply_eq.2 (N.flip_flip _).symm).symm
  step_inr d := (mk_eq_productDart N _ .top (nextSide N _ ⟨d, rfl⟩)).symm
  flip_class x := x.rec
    (fun d => (Relation.EqvGen.rel (productDart N .lower (N.flip d)) _
      ⟨(isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl⟩).symm)
    fun d => (Relation.EqvGen.rel (productDart N .upper d) _
      ⟨(isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl⟩).symm

end TuraevViro
