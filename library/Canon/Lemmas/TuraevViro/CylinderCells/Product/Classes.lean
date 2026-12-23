/-
The vertices and edges of the prisms over a surface, glued along the squares.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Cells

/-!
# The vertices and edges of a product

The vertices of the product of a combinatorial surface with an interval are the vertices of the
surface at the bottom and at the top, and its edges are those of the surface at the bottom and at
the top and a vertical edge over every vertex.

## Main definitions

* `TuraevViro.productVertexEquiv`, `productEdgeEquiv`: the vertices and edges of a product.
* `TuraevViro.productDirection`: the names of its oriented edges.
-/

open Function Equiv.Perm

/-- A function whose values name the classes of a relation is a bijection from the quotient. -/
theorem Quot.bijective_lift {α β : Type*} {r : α → α → Prop} {f : α → β}
    (h : ∀ a b, r a b → f a = f b) (hf : Surjective f)
    (hr : ∀ a b, f a = f b → Quot.mk r a = Quot.mk r b) : Bijective (Quot.lift f h) :=
  ⟨by rintro ⟨a⟩ ⟨b⟩ hab; exact hr a b hab, fun b => (hf b).elim fun a ha => ⟨Quot.mk r a, ha⟩⟩

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F)

theorem vert_rot_symm_eq (x : D) : N.vert (N.rot.symm x) = N.vert x := by
  rw [← N.vert_rot_eq, N.rot.apply_symm_apply]

theorem vert_rot_symm_flip_flip (x : D) : N.vert (N.rot.symm (N.flip (N.flip x))) = N.vert x := by
  rw [N.flip_flip, vert_rot_symm_eq]

/-- The sides of the squares are interior. -/
theorem isInterior_productCells {d : Σ f, PrismDart × {x // N.face x = f}} :
    (productCells N).IsInterior d ↔ d.2.1 ≠ .bottom ∧ d.2.1 ≠ .top :=
  (not_congr (productGlue_eq_iff N d)).trans not_or

/-- The name of the vertex of a prism in the product. -/
def productVertexName (w : Σ f, {x // N.face x = f} × Bool) : V × Bool :=
  (N.vert w.2.1.1, w.2.2)

theorem productVertexName_eq (v w : Σ f, {x // N.face x = f} × Bool)
    (h : (productCells N).SameVertex v w) : productVertexName N v = productVertexName N w := by
  obtain ⟨d, hd, rfl, rfl⟩ := h
  obtain ⟨_ | _ | _ | _ | _ | _, x, rfl⟩ := exists_productDart N d
  · exact absurd rfl hd
  · exact absurd rfl hd
  · exact congrArg (·, false) (vert_rot_symm_flip_flip N x).symm
  · exact congrArg (·, true) (vert_rot_symm_eq N (N.flip x))
  · exact congrArg (·, false) (N.vert_rot_eq x).symm
  · exact congrArg (·, true) (vert_rot_symm_eq N x).symm

/-- The vertices of a product: those of the surface at the bottom and at the top. -/
noncomputable def productVertexEquiv : (productCells N).MVertex ≃ V × Bool :=
  Equiv.ofBijective _ <| Quot.bijective_lift (productVertexName_eq N)
    (fun v => (N.vert_surjective v.1).elim fun x hx =>
      ⟨⟨N.face x, ⟨x, rfl⟩, v.2⟩, congrArg (·, v.2) hx⟩) <| by
    rintro ⟨_, ⟨x, rfl⟩, b⟩ ⟨_, ⟨y, rfl⟩, b'⟩ h
    obtain rfl : b = b' := congrArg Prod.snd h
    refine CombinatorialMapB.apply_eq_of_sameCycle (g := fun x =>
      (Quot.mk _ ⟨N.face x, ⟨x, rfl⟩, b⟩ : (productCells N).MVertex)) (fun x => ?_)
      ((N.vert_eq_iff x y).1 (congrArg Prod.fst h))
    cases b
    · exact (Quot.sound ⟨productDart N .up x, (isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl,
        rfl⟩).symm
    · exact Quot.sound ⟨productDart N .down (N.rot x),
        (isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl,
        congrArg (fun x => (⟨N.face x, ⟨x, rfl⟩, true⟩ : Σ f, {x // N.face x = f} × Bool))
          (N.rot.symm_apply_apply x).symm⟩

/-- The name of the edge of a prism in the product. -/
def productEdgeName (e : Σ f, {x // N.face x = f} × Bool ⊕ {x // N.face x = f}) : E × Bool ⊕ V :=
  e.2.map (fun x => (N.edge x.1, x.2)) fun x => N.vert x

theorem productEdgeName_eq (e e' : Σ f, {x // N.face x = f} × Bool ⊕ {x // N.face x = f})
    (h : (productCells N).SameEdge e e') : productEdgeName N e = productEdgeName N e' := by
  obtain ⟨d, hd, rfl, rfl⟩ := h
  obtain ⟨_ | _ | _ | _ | _ | _, x, rfl⟩ := exists_productDart N d
  · exact absurd rfl hd
  · exact absurd rfl hd
  · exact congrArg (fun y => Sum.inl (y, false)) (N.edge_flip_eq x).symm
  · exact congrArg (fun y => Sum.inl (y, true)) (N.edge_flip_eq x).symm
  · exact congrArg Sum.inr (N.vert_rot_eq x).symm
  · exact congrArg Sum.inr (vert_rot_symm_eq N x).symm

/-- The edges of a product: those of the surface at the bottom and at the top, and a vertical edge
over every vertex. -/
noncomputable def productEdgeEquiv : (productCells N).MEdge ≃ E × Bool ⊕ V :=
  Equiv.ofBijective _ <| Quot.bijective_lift (productEdgeName_eq N) (fun e => by
    obtain ⟨e, b⟩ | v := e
    · obtain ⟨x, rfl⟩ := N.edge_surjective e
      exact ⟨⟨N.face x, .inl (⟨x, rfl⟩, b)⟩, rfl⟩
    · obtain ⟨x, rfl⟩ := N.vert_surjective v
      exact ⟨⟨N.face x, .inr ⟨x, rfl⟩⟩, rfl⟩) <| by
    rintro ⟨_, ⟨⟨x, rfl⟩, b⟩ | ⟨x, rfl⟩⟩ ⟨_, ⟨⟨y, rfl⟩, b'⟩ | ⟨y, rfl⟩⟩ h
    · obtain ⟨he, rfl⟩ := Prod.mk.inj (Sum.inl_injective h)
      obtain rfl | rfl := (N.edge_eq_iff x y).1 he
      · rfl
      · cases b
        · exact Quot.sound ⟨productDart N .lower x, (isInterior_productCells N).2 ⟨nofun, nofun⟩,
            rfl, rfl⟩
        · exact Quot.sound ⟨productDart N .upper x, (isInterior_productCells N).2 ⟨nofun, nofun⟩,
            rfl, rfl⟩
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inr_ne_inl
    · refine CombinatorialMapB.apply_eq_of_sameCycle (g := fun x =>
        (Quot.mk _ ⟨N.face x, .inr ⟨x, rfl⟩⟩ : (productCells N).MEdge)) (fun x => ?_)
        ((N.vert_eq_iff x y).1 (Sum.inr_injective h))
      exact (Quot.sound ⟨productDart N .up x, (isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl,
        rfl⟩).symm

/-- The name of the direction of a dart in the product. -/
def productDirectionName (d : Σ f, PrismDart × {x // N.face x = f}) : D × Bool ⊕ V × Bool :=
  match d.2 with
  | (.bottom, x) => .inl (N.flip x, false)
  | (.lower, x) => .inl (x, false)
  | (.top, x) => .inl (x, true)
  | (.upper, x) => .inl (N.flip x, true)
  | (.up, x) => .inr (N.vert x, false)
  | (.down, x) => .inr (N.vert x, true)

theorem productDirectionName_eq (d d' : Σ f, PrismDart × {x // N.face x = f})
    (h : (productCells N).SameDirection d d') :
    productDirectionName N d = productDirectionName N d' := by
  obtain ⟨hd, rfl⟩ := h
  obtain ⟨_ | _ | _ | _ | _ | _, x, rfl⟩ := exists_productDart N d
  · exact absurd rfl hd
  · exact absurd rfl hd
  · exact congrArg (fun y => Sum.inl (y, false)) (N.flip_flip x).symm
  · rfl
  · exact congrArg (fun y => Sum.inr (y, false)) (N.vert_rot_eq x).symm
  · exact congrArg (fun y => Sum.inr (y, true)) (vert_rot_symm_eq N x).symm

/-- The name of an oriented edge of a product: an oriented edge of the surface, at the bottom
(`false`) or at the top, or the vertical edge over a vertex, from the bottom or from the top. -/
def productDirection : (productCells N).OrientedEdge → D × Bool ⊕ V × Bool :=
  Quot.lift (productDirectionName N) (productDirectionName_eq N)

theorem direction_lower (x : D) : (Quot.mk _ (productDart N .lower x) :
    (productCells N).OrientedEdge) = Quot.mk _ (productDart N .bottom (N.flip x)) :=
  Quot.sound ⟨(isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl⟩

theorem direction_upper (x : D) : (Quot.mk _ (productDart N .upper x) :
    (productCells N).OrientedEdge) = Quot.mk _ (productDart N .top (N.flip x)) :=
  Quot.sound ⟨(isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl⟩

theorem direction_up {x y : D} (h : N.vert x = N.vert y) : (Quot.mk _ (productDart N .up x) :
    (productCells N).OrientedEdge) = Quot.mk _ (productDart N .up y) :=
  CombinatorialMapB.apply_eq_of_sameCycle (g := fun x => (Quot.mk _ (productDart N .up x) :
    (productCells N).OrientedEdge)) (fun _ => (Quot.sound
      ⟨(isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl⟩).symm) ((N.vert_eq_iff x y).1 h)

theorem direction_down {x y : D} (h : N.vert x = N.vert y) : (Quot.mk _ (productDart N .down x) :
    (productCells N).OrientedEdge) = Quot.mk _ (productDart N .down y) :=
  CombinatorialMapB.apply_eq_of_sameCycle (f := N.rot⁻¹)
    (g := fun x => (Quot.mk _ (productDart N .down x) : (productCells N).OrientedEdge))
    (fun _ => (Quot.sound ⟨(isInterior_productCells N).2 ⟨nofun, nofun⟩, rfl⟩).symm)
    (sameCycle_inv.2 ((N.vert_eq_iff x y).1 h))

end TuraevViro
