/-
Orientations and first sides on the product of a surface with an interval.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.LabelHom
import Canon.Lemmas.TuraevViro.CylinderCells.Product.Cobordism

/-!
# Choices on a product

An orientation of the edges and first sides of the faces of a surface give such choices on its
product with an interval, with the vertical edges oriented upwards.

## Main definitions

* `TuraevViro.productOrientation`, `productFirstSides`: the choices on the product.

## Main results

* `TuraevViro.restricts_product`: they restrict to the given choices on both ends.
-/

open Function Equiv.Perm StringNet

namespace TuraevViro

variable {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (o : Orientation N)

/-- The orientation of the edges of a product, with the vertical edges oriented upwards. -/
def productOrientation : (CombinatorialCobordism.product N).manifold.EdgeOrientation :=
  ⟨fun d : Σ f, PrismDart × {x // N.face x = f} => match d.2 with
    | (.bottom, x) => !o.1 x
    | (.lower, x) => o.1 x
    | (.top, x) => o.1 x
    | (.upper, x) => !o.1 x
    | (.up, _) => true
    | (.down, _) => false, fun d => by
    obtain ⟨_ | _ | _ | _ | _ | _, x, rfl⟩ := exists_productDart N d
    · exact (Bool.not_not _).symm
    · rfl
    · rfl
    · exact (Bool.not_not _).symm
    · rfl
    · rfl, fun d hd => by
    obtain ⟨_ | _ | _ | _ | _ | _, x, rfl⟩ := exists_productDart N d
    · exact absurd rfl hd
    · exact absurd rfl hd
    · exact o.2 x
    · exact congrArg not (o.2 x)
    · rfl
    · rfl⟩

variable (b : {s : F → D // ∀ f, N.face (s f) = f})

/-- The first sides of the 2-cells on the boundary of a prism. -/
def prismBase (f : F) : Bool ⊕ {x // N.face x = f} → PrismDart × {x // N.face x = f}
  | .inl false => (.bottom, (nextSide N f).symm ⟨b.1 f, b.2 f⟩)
  | .inl true => (.top, ⟨b.1 f, b.2 f⟩)
  | .inr x => bif o.1 x then (.lower, x) else (.up, nextSide N f x)

theorem prismBase_inr_of_pos {f : F} {x : {x // N.face x = f}} (h : o.1 x = true) :
    prismBase N o b f (.inr x) = (.lower, x) :=
  congrArg (fun a => bif a then _ else _) h

theorem prismBase_inr_of_neg {f : F} {x : {x // N.face x = f}} (h : o.1 x = false) :
    prismBase N o b f (.inr x) = (.up, nextSide N f x) :=
  congrArg (fun a => bif a then _ else _) h

/-- The first sides of the 2-cells of a product. -/
def productFirstSides : (CombinatorialCobordism.product N).manifold.FirstSides :=
  ⟨fun f => ⟨prismBase N o b f, fun s => by
    obtain (_ | _) | x := s
    · rfl
    · rfl
    · change prismFace (nextSide N f) (prismBase N o b f (.inr x)) = .inr x
      cases h : o.1 x
      · rw [prismBase_inr_of_neg N o b h]
        exact congrArg Sum.inr ((nextSide N f).symm_apply_apply x)
      · rw [prismBase_inr_of_pos N o b h]
        rfl⟩, fun (f : F) s (g : F) d hi hd => by
    obtain (_ | _) | ⟨x, rfl⟩ := s
    · exact absurd rfl hi
    · exact absurd rfl hi
    · have key : ∀ e, prismBase N o b _ (.inr ⟨x, rfl⟩) = e →
          productGlue N ((productCells N).step.symm ⟨N.face x, e⟩) = ⟨g, d⟩ := by
        rintro _ rfl
        exact hd
      cases h : o.1 x
      · have hx : productDart N .lower (N.flip ((nextSide N _).symm (nextSide N _ ⟨x, rfl⟩)).1) =
            ⟨g, d⟩ := key _ (prismBase_inr_of_neg N o b (x := ⟨x, rfl⟩) h)
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
        obtain rfl := eq_of_heq hx
        refine prismBase_inr_of_pos N o b ?_
        rw [o.2, Equiv.symm_apply_apply, h]
        rfl
      · have hx : productDart N .up (N.rot.symm x) = ⟨g, d⟩ :=
          key _ (prismBase_inr_of_pos N o b (x := ⟨x, rfl⟩) h)
        obtain ⟨rfl, hx⟩ := Sigma.mk.inj hx
        obtain rfl := eq_of_heq hx
        refine (prismBase_inr_of_neg N o b ?_).trans
          (congrArg (PrismDart.up, ·) ((nextSide N _).apply_symm_apply ⟨N.rot.symm x, rfl⟩))
        have hx : N.flip (N.flip.symm (N.rot (N.rot.symm x))) = x := by
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        have ho := o.2 (N.flip.symm (N.rot (N.rot.symm x)))
        rw [hx, h] at ho
        exact (Bool.not_eq_eq_eq_not.1 ho.symm).trans rfl⟩

/-- The first side of every face at the top. -/
theorem target_base_product :
    (CombinatorialCobordism.product N).target.base (productFirstSides N o b) = b := by
  refine Subtype.ext (funext fun f => (CombinatorialCobordism.product N).target.injective
    (Subtype.ext ?_))
  refine ((CombinatorialCobordism.product N).target.exists_base _ f).choose_spec.2.trans ?_
  have h := (CombinatorialCobordism.product N).target.face_apply (b.1 f)
  rw [b.2 f] at h
  rw [h]
  exact (mk_eq_productDart N _ .top _).trans
    (congrArg (fun f => productDart N .top (b.1 f)) (b.2 f))

/-- The first side of every face at the bottom. -/
theorem source_base_product :
    (CombinatorialCobordism.product N).source.base (productFirstSides N o b) = mirrorBase N b := by
  refine Subtype.ext (funext fun f => (CombinatorialCobordism.product N).source.injective
    (Subtype.ext ?_))
  refine ((CombinatorialCobordism.product N).source.exists_base _ f).choose_spec.2.trans ?_
  have h := (CombinatorialCobordism.product N).source.face_apply ((mirrorBase N b).1 f)
  rw [(mirrorBase N b).2 f] at h
  rw [h]
  refine (mk_eq_productDart N _ .bottom _).trans (congrArg (productDart N .bottom) ?_)
  refine (congrArg (fun f => N.flip.symm (N.rot (b.1 f))) ((mirrorBase N b).2 f)).trans ?_
  exact N.flip.symm_apply_eq.2 (N.flip_flip _).symm

/-- The choices on a product restrict to the given ones on both ends. -/
theorem restricts_product : (CombinatorialCobordism.product N).Restricts (productOrientation N o)
    (productFirstSides N o b) o b o b where
  sourceOrientation_eq := Subtype.ext (funext fun d =>
    (congrArg not (o.2 d)).trans (Bool.not_not _))
  sourceBase_eq := by
    refine Subtype.ext (Eq.trans (congrArg (fun b f => N.rot⁻¹ (b.1 f))
      (source_base_product N o b)) ?_)
    exact funext fun f => N.rot.symm_apply_apply (b.1 f)
  targetOrientation_eq := rfl
  targetBase_eq := target_base_product N o b

end TuraevViro
