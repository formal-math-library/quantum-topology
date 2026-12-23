import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.Subfunctor

/-!
# Full embeddings of cube functors

A cube functor sits fully in another when its generators are some of those of the other and its
span elements are exactly the span elements between them. Subfunctors and quotient functors do.
-/

noncomputable section

namespace Canon.LinkHomology.BurnsideCubeFunctor

variable {n : ℕ}

/-- An injection of generators and, for each morphism, a bijection of the span elements onto
those with both ends among the images, compatible with composition. -/
structure FullEmbedding (G F : BurnsideCubeFunctor n) where
  /-- The map of generators. -/
  obj : ∀ v, G.obj v → F.obj v
  obj_injective : ∀ v, Function.Injective (obj v)
  /-- The map of span elements. -/
  hom : ∀ {u v : CubeVertex n} (h : v < u), G.hom u v h → F.hom u v h
  hom_injective : ∀ {u v : CubeVertex n} (h : v < u), Function.Injective (hom h)
  src_hom : ∀ {u v : CubeVertex n} (h : v < u) (a : G.hom u v h),
    F.src (hom h a) = obj u (G.src a)
  tgt_hom : ∀ {u v : CubeVertex n} (h : v < u) (a : G.hom u v h),
    F.tgt (hom h a) = obj v (G.tgt a)
  exists_hom : ∀ {u v : CubeVertex n} (h : v < u) (a : F.hom u v h) (x : G.obj u) (y : G.obj v),
    obj u x = F.src a → obj v y = F.tgt a → ∃ b, hom h b = a
  comp_hom : ∀ {u v w : CubeVertex n} (huv : v < u) (hvw : w < v) (a : G.hom u v huv)
    (b : G.hom v w hvw) (hab : G.src b = G.tgt a),
    hom (hvw.trans huv) (G.comp huv hvw ⟨(b, a), hab⟩) =
      F.comp huv hvw ⟨(hom hvw b, hom huv a), by rw [src_hom, tgt_hom, hab]⟩

namespace FullEmbedding

variable {F G H : BurnsideCubeFunctor n}

/-- The identity embedding. -/
def refl (F : BurnsideCubeFunctor n) : FullEmbedding F F where
  obj _ x := x
  obj_injective _ _ _ h := h
  hom _ a := a
  hom_injective _ _ _ h := h
  src_hom _ _ := rfl
  tgt_hom _ _ := rfl
  exists_hom _ a _ _ _ _ := ⟨a, rfl⟩
  comp_hom _ _ _ _ _ := rfl

/-- The composite of two embeddings. -/
def trans (e : FullEmbedding G F) (f : FullEmbedding F H) : FullEmbedding G H where
  obj v x := f.obj v (e.obj v x)
  obj_injective v := (f.obj_injective v).comp (e.obj_injective v)
  hom h a := f.hom h (e.hom h a)
  hom_injective h := (f.hom_injective h).comp (e.hom_injective h)
  src_hom h a := by rw [f.src_hom, e.src_hom]
  tgt_hom h a := by rw [f.tgt_hom, e.tgt_hom]
  exists_hom h a x y hx hy := by
    obtain ⟨b, rfl⟩ := f.exists_hom h a _ _ hx hy
    rw [f.src_hom] at hx
    rw [f.tgt_hom] at hy
    obtain ⟨c, rfl⟩ := e.exists_hom h b x y (f.obj_injective _ hx) (f.obj_injective _ hy)
    exact ⟨c, rfl⟩
  comp_hom huv hvw a b hab := by rw [e.comp_hom, f.comp_hom]

/-- A subfunctor is fully embedded. -/
def sub {S : ∀ v, Set (F.obj v)} (hS : F.IsStable S) :
    FullEmbedding (BurnsideCubeFunctor.sub hS) F where
  obj _ x := x.1
  obj_injective _ := Subtype.val_injective
  hom _ a := a.1
  hom_injective _ := Subtype.val_injective
  src_hom _ _ := rfl
  tgt_hom _ _ := rfl
  exists_hom _ a x _ hx _ := ⟨⟨a, hx ▸ x.2⟩, rfl⟩
  comp_hom _ _ _ _ _ := rfl

/-- A quotient functor is fully embedded. -/
def quot {S : ∀ v, Set (F.obj v)} (hS : F.IsStable S) :
    FullEmbedding (BurnsideCubeFunctor.quot hS) F where
  obj _ x := x.1
  obj_injective _ := Subtype.val_injective
  hom _ a := a.1
  hom_injective _ := Subtype.val_injective
  src_hom _ _ := rfl
  tgt_hom _ _ := rfl
  exists_hom _ a _ y _ hy := ⟨⟨a, hy ▸ y.2⟩, rfl⟩
  comp_hom _ _ _ _ _ := rfl

end FullEmbedding

end Canon.LinkHomology.BurnsideCubeFunctor

end
