/-
The prisms over the faces of a surface, glued along the squares.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Prism
import Canon.TuraevViro.CombinatorialManifold

/-!
# The cells of a product

The prisms over the faces of a combinatorial surface are glued along the squares over its edges.

## Main definitions

* `TuraevViro.productCells`: the prisms, glued along the squares.
-/

open Function Equiv.Perm

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F)

/-- The next side of a face. -/
def nextSide (f : F) : Equiv.Perm {x // N.face x = f} :=
  (N.rot⁻¹ * N.flip).subtypePerm fun x => by
    rw [(N.face_eq_iff ((N.rot⁻¹ * N.flip) x) x).2 (sameCycle_apply_left.2 (.refl _ _))]

theorem sameCycle_nextSide (f : F) (x y : {x // N.face x = f}) :
    (nextSide N f).SameCycle x y :=
  sameCycle_subtypePerm.2 ((N.face_eq_iff x.1 y.1).1 (x.2.trans y.2.symm))

instance (f : F) : Nonempty {x // N.face x = f} :=
  (N.face_surjective f).elim fun x hx => ⟨⟨x, hx⟩⟩

/-- A dart of the prisms. -/
def productDart (k : PrismDart) (x : D) : Σ f, PrismDart × {x // N.face x = f} :=
  ⟨N.face x, k, x, rfl⟩

theorem productDart_injective : Injective fun d : PrismDart × D => productDart N d.1 d.2 := by
  rintro ⟨k, x⟩ ⟨l, y⟩ h
  exact congrArg (fun d : Σ f, PrismDart × {x // N.face x = f} => (d.2.1, d.2.2.1)) h

theorem mk_eq_productDart (f : F) (k : PrismDart) (x : {x // N.face x = f}) :
    (⟨f, k, x⟩ : Σ f, PrismDart × {x // N.face x = f}) = productDart N k x := by
  obtain ⟨x, rfl⟩ := x
  rfl

theorem exists_productDart (d : Σ f, PrismDart × {x // N.face x = f}) :
    ∃ k x, productDart N k x = d := by
  obtain ⟨f, k, x, rfl⟩ := d
  exact ⟨k, x, rfl⟩

/-- The squares over the two sides of an edge are glued. -/
def productGlue : Equiv.Perm (Σ f, PrismDart × {x // N.face x = f}) :=
  Involutive.toPerm
    (fun
      | ⟨f, .bottom, x⟩ => ⟨f, .bottom, x⟩
      | ⟨f, .top, x⟩ => ⟨f, .top, x⟩
      | ⟨_, .lower, x⟩ => productDart N .lower (N.flip x)
      | ⟨_, .upper, x⟩ => productDart N .upper (N.flip x)
      | ⟨_, .down, x⟩ => productDart N .up (N.rot.symm x)
      | ⟨_, .up, x⟩ => productDart N .down (N.rot x)) <| by
    rintro ⟨f, _ | _ | _ | _ | _ | _, x, rfl⟩
    · rfl
    · rfl
    · exact congrArg (productDart N .lower) (N.flip_flip x)
    · exact congrArg (productDart N .upper) (N.flip_flip x)
    · exact congrArg (productDart N .up) (N.rot.symm_apply_apply x)
    · exact congrArg (productDart N .down) (N.rot.apply_symm_apply x)

/-- The sides of the polygons at the bottom and at the top are not glued. -/
theorem productGlue_eq_iff (d : Σ f, PrismDart × {x // N.face x = f}) :
    productGlue N d = d ↔ d.2.1 = .bottom ∨ d.2.1 = .top := by
  have hx : ∀ k x, productDart N k (N.flip x) ≠ productDart N k x := fun k x h =>
    N.flip_ne x (congrArg Prod.snd (productDart_injective N (a₁ := (k, _)) (a₂ := (k, _)) h))
  obtain ⟨f, _ | _ | _ | _ | _ | _, x, rfl⟩ := d
  · exact iff_of_true rfl (.inl rfl)
  · exact iff_of_true rfl (.inr rfl)
  · exact iff_of_false (hx _ x) nofun
  · exact iff_of_false (hx _ x) nofun
  · exact iff_of_false (fun h => nomatch congrArg (fun d : Σ f, PrismDart × _ => d.2.1) h) nofun
  · exact iff_of_false (fun h => nomatch congrArg (fun d : Σ f, PrismDart × _ => d.2.1) h) nofun

/-- The prisms over the faces of a surface, glued along the squares. -/
def productCells : CellGluing where
  Cell := F
  Dart f := PrismDart × {x // N.face x = f}
  Vertex f := {x // N.face x = f} × Bool
  Edge f := {x // N.face x = f} × Bool ⊕ {x // N.face x = f}
  Face f := Bool ⊕ {x // N.face x = f}
  finiteCell := Finite.of_surjective _ N.face_surjective
  sphere f := prism (nextSide N f) (sameCycle_nextSide N f)
  hasGenus_sphere f := hasGenus_prism (sameCycle_nextSide N f)
  glue := productGlue N
  glue_glue := (productGlue N).symm_apply_apply
  glue_next_eq_iff d := by
    rw [productGlue_eq_iff, productGlue_eq_iff]
    obtain ⟨f, _ | _ | _ | _ | _ | _, x⟩ := d <;>
      simp [prism, prismRot, prismFlip, PrismDart.flip]
  next_glue_next := by
    rintro ⟨f, _ | _ | _ | _ | _ | _, x, rfl⟩ hd
    · exact absurd rfl hd
    · exact absurd rfl hd
    · exact congrArg (productDart N .lower) (N.rot.apply_symm_apply (N.flip x))
    · refine (mk_eq_productDart N _ .upper _).trans (congrArg (productDart N .upper) ?_)
      refine (congrArg N.flip.symm (N.rot.apply_symm_apply x)).trans ?_
      exact N.flip.symm_apply_eq.2 (N.flip_flip x).symm
    · exact congrArg (productDart N .down) (N.flip.apply_symm_apply (N.rot x))
    · refine (mk_eq_productDart N _ .up _).trans (congrArg (productDart N .up) ?_)
      exact congrArg N.rot.symm (N.flip_flip x)
  face_glue_ne := by
    have hne : ∀ x, N.flip.symm x ≠ x := fun x hx => N.flip_ne x (N.flip.symm_apply_eq.1 hx).symm
    rintro ⟨f, _ | _ | _ | _ | _ | _, x, rfl⟩ hd h
    · exact hd rfl
    · exact hd rfl
    all_goals replace h := Sum.inr_injective (congrArg (fun d : Σ f, Bool ⊕ {x // N.face x = f} =>
      Sum.map id Subtype.val d.2) h)
    · exact N.flip_ne x h
    · exact N.flip_ne x h
    · exact hne _ h.symm
    · exact hne x ((congrArg N.flip.symm (N.rot.apply_symm_apply x)).symm.trans h)

end TuraevViro
