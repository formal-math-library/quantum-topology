import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.ExchangeInvolution
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.StructureCubes

/-!
# Naturality of exchanges past a further factor

The squares which carry exchanges of three factors past a fourth one commute with squares of
structure cells in the four factors.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory SymmetricMonoidalBicategory

universe w v u

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategory M]

/-- The comparison of composites tensored on the right is natural. -/
theorem isCompatible_compTensorRight {a a' b b' c c' x x' : M} {u : a ⟶ b} {v : a' ⟶ b'}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (s : BicatSquare u v f g) (t : BicatSquare u' v' g h) (k : x ⟶ x') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s (BicatSquare.id k))
        (BicatSquare.tensor t (BicatSquare.id k)))
      (BicatSquare.tensor (BicatSquare.paste s t) (BicatSquare.id k))
      (compTensorRight u u' x) (compTensorRight v v' x') :=
  (BicatSquare.isCompatible_tensor_paste s t (BicatSquare.id k) (BicatSquare.id k)).symm.trans
    ((BicatSquare.isCompatible_refl _).tensor (BicatSquare.isCompatible_id_paste _))

/-- The comparison of composites tensored on the left is natural. -/
theorem isCompatible_compTensorLeft {a a' b b' c c' x x' : M} {u : a ⟶ b} {v : a' ⟶ b'}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {f : a ⟶ a'} {g : b ⟶ b'} {h : c ⟶ c'}
    (k : x ⟶ x') (s : BicatSquare u v f g) (t : BicatSquare u' v' g h) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id k) s)
        (BicatSquare.tensor (BicatSquare.id k) t))
      (BicatSquare.tensor (BicatSquare.id k) (BicatSquare.paste s t))
      (compTensorLeft x u u') (compTensorLeft x' v v') :=
  (BicatSquare.isCompatible_tensor_paste (BicatSquare.id k) (BicatSquare.id k) s t).symm.trans
    ((BicatSquare.isCompatible_id_paste _).tensor (BicatSquare.isCompatible_refl _))

/-- The comparison of composites of three tensored on the right is natural. -/
theorem isCompatible_comp₃TensorRight {a a' b b' c c' d d' x x' : M} {u : a ⟶ b} {v : a' ⟶ b'}
    {u' : b ⟶ c} {v' : b' ⟶ c'} {u'' : c ⟶ d} {v'' : c' ⟶ d'} {f : a ⟶ a'} {g : b ⟶ b'}
    {h : c ⟶ c'} {l : d ⟶ d'} (s : BicatSquare u v f g) (t : BicatSquare u' v' g h)
    (r : BicatSquare u'' v'' h l) (k : x ⟶ x') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s (BicatSquare.id k))
        (BicatSquare.paste (BicatSquare.tensor t (BicatSquare.id k))
          (BicatSquare.tensor r (BicatSquare.id k))))
      (BicatSquare.tensor (BicatSquare.paste s (BicatSquare.paste t r)) (BicatSquare.id k))
      (comp₃TensorRight u u' u'' x) (comp₃TensorRight v v' v'' x') :=
  ((isCompatible_compTensorRight t r k).pasteLeft _).trans
    (isCompatible_compTensorRight s (BicatSquare.paste t r) k)

/-- A tensored mate and square cancel along the counit of the tensored inverse. -/
theorem isCompatible_mate_paste_tensorRight {a a' b b' x x' : M} {e : a ≌ b} {e' : a' ≌ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (s : BicatSquare e.hom e'.hom f g) (k : x ⟶ x') :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor s.mate (BicatSquare.id k))
        (BicatSquare.tensor s (BicatSquare.id k)))
      (BicatSquare.id (tensorHom g k))
      ((WeakInverse.ofEquivalence e).tensorRight x).counit
      ((WeakInverse.ofEquivalence e').tensorRight x').counit :=
  (isCompatible_compTensorRight s.mate s k).trans
    (((BicatSquare.isCompatible_mate_paste s).tensor (BicatSquare.isCompatible_refl _)).trans
      (BicatSquare.isCompatible_tensor_id g k))

/-- A tensored square and mate cancel along the unit of the inverse tensored on the left. -/
theorem isCompatible_paste_mate_tensorLeft {a a' b b' x x' : M} {e : a ≌ b} {e' : a' ≌ b'}
    {f : a ⟶ a'} {g : b ⟶ b'} (k : x ⟶ x') (s : BicatSquare e.hom e'.hom f g) :
    BicatSquare.IsCompatible (BicatSquare.id (tensorHom k f))
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.id k) s)
        (BicatSquare.tensor (BicatSquare.id k) s.mate))
      (WeakInverse.tensorLeft x (.ofEquivalence e)).unit
      (WeakInverse.tensorLeft x' (.ofEquivalence e')).unit :=
  (BicatSquare.isCompatible_tensor_id k f).symm.trans
    (((BicatSquare.isCompatible_refl _).tensor (BicatSquare.isCompatible_paste_mate s).symm).trans
      (isCompatible_compTensorLeft k s s.mate).symm)

/-- A tensor product of two cubes is a cube. -/
theorem isCompatible_tensor_faces {a a' b b' x x' y y' c c' d d' p p' q q' : M} {u : a ⟶ b}
    {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'} {U : x ⟶ y} {V : x' ⟶ y'} {F : x ⟶ x'} {G : y ⟶ y'}
    {ha : a ⟶ x} {ha' : a' ⟶ x'} {hb : b ⟶ y} {hb' : b' ⟶ y'}
    {φ : BicatSquare f F ha ha'} {ν : BicatSquare v V ha' hb'} {μ : BicatSquare u U ha hb}
    {γ : BicatSquare g G hb hb'} {s : BicatSquare u v f g} {S : BicatSquare U V F G}
    {u₂ : c ⟶ d} {v₂ : c' ⟶ d'} {f₂ : c ⟶ c'} {g₂ : d ⟶ d'} {U₂ : p ⟶ q} {V₂ : p' ⟶ q'}
    {F₂ : p ⟶ p'} {G₂ : q ⟶ q'} {hc : c ⟶ p} {hc' : c' ⟶ p'} {hd : d ⟶ q} {hd' : d' ⟶ q'}
    {φ₂ : BicatSquare f₂ F₂ hc hc'} {ν₂ : BicatSquare v₂ V₂ hc' hd'}
    {μ₂ : BicatSquare u₂ U₂ hc hd} {γ₂ : BicatSquare g₂ G₂ hd hd'}
    {t : BicatSquare u₂ v₂ f₂ g₂} {T : BicatSquare U₂ V₂ F₂ G₂}
    (h : BicatSquare.IsCompatible (BicatSquare.paste φ ν) (BicatSquare.paste μ γ) s S)
    (h₂ : BicatSquare.IsCompatible (BicatSquare.paste φ₂ ν₂) (BicatSquare.paste μ₂ γ₂) t T) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor φ φ₂) (BicatSquare.tensor ν ν₂))
      (BicatSquare.paste (BicatSquare.tensor μ μ₂) (BicatSquare.tensor γ γ₂))
      (BicatSquare.tensor s t) (BicatSquare.tensor S T) :=
  (BicatSquare.isCompatible_tensor_paste φ ν φ₂ ν₂).symm.trans
    ((h.tensor h₂).trans (BicatSquare.isCompatible_tensor_paste μ γ μ₂ γ₂))

variable {a a' b b' c c' d d' : M} (f : a ⟶ a') (g : b ⟶ b') (h : c ⟶ c') (k : d ⟶ d')

/-- The bracketing of four factors is natural. -/
abbrev chartTripleNat :
    BicatSquare (chartTriple a b c d) (chartTriple a' b' c' d')
      (tensorHom (tensorHom f (tensorHom g h)) k) (tensorHom f (tensorHom g (tensorHom h k))) :=
  BicatSquare.paste (associatorNat f (tensorHom g h) k)
    (BicatSquare.tensor (BicatSquare.id f) (associatorNat g h k))

/-- The associator square in the first variable commutes with a square there. -/
theorem isCompatible_associatorNatFirst {u : a ⟶ b} {v : a' ⟶ b'} {f : a ⟶ a'} {g : b ⟶ b'}
    (s : BicatSquare u v f g) :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (BicatSquare.tensor s (BicatSquare.id h))
        (BicatSquare.id k)) (associatorNat g h k))
      (BicatSquare.paste (associatorNat f h k)
        (BicatSquare.tensor s (BicatSquare.id (tensorHom h k))))
      (associatorNatFirst u c d) (associatorNatFirst v c' d') := by
  have e : ∀ {p q r t : M} (l : p ⟶ q),
      (associatorNatFirst l r t : BicatSquare (associator p r t).hom (associator q r t).hom _ _) =
        BicatSquare.changeSides (Iso.refl _) (tensorIso (Iso.refl l) (tensorId r t))
          (associatorNat l (𝟙 r) (𝟙 t)) := fun l => by ext; simp
  rw [e u, e v]
  exact (isCompatible_associatorNat_squares s (BicatSquare.id h) (BicatSquare.id k)).changeFaces
    (BicatSquare.isCompatible_refl _)
    ((BicatSquare.isCompatible_refl s).tensor (BicatSquare.isCompatible_tensor_id h k))

/-- The exchange of the first two of three factors past a fourth is natural. -/
theorem chartTripleHead_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste (BicatSquare.tensor (swapHeadNat f g h) (BicatSquare.id k))
        (chartTripleNat g f h k))
      (BicatSquare.paste (chartTripleNat f g h k) (swapHeadNat f g (tensorHom h k)))
      (chartTripleHead a b c d) (chartTripleHead a' b' c' d') := by
  have P : ∀ {p p' q q' r r' t t' : M} (i : p ⟶ p') (j : q ⟶ q') (l : r ⟶ r') (m : t ⟶ t'),
      BicatSquare.IsCompatible
        (BicatSquare.paste (BicatSquare.tensor (associatorNat i j l) (BicatSquare.id m))
          (chartTripleNat i j l m))
        (BicatSquare.paste (associatorNat (tensorHom i j) l m) (associatorNat i j (tensorHom l m)))
        (pentagonator p q r t) (pentagonator p' q' r' t') :=
    fun i j l m => isModification.pentagonator_natural i j l m
  exact ((BicatSquare.IsCompatible.invertFaces (P f g h k)
      (isCompatible_mate_paste_tensorRight (associatorNat f g h) k)
      (BicatSquare.isCompatible_paste_mate (associatorNat f g (tensorHom h k))).symm).compFaces
    ((isCompatible_associatorNatFirst h k (braidingNat f g)).compFaces
      (P g f h k))).changeFaces
    (isCompatible_comp₃TensorRight (associatorInvNat f g h)
      (BicatSquare.tensor (braidingNat f g) (BicatSquare.id h)) (associatorNat g f h) k)
    (BicatSquare.isCompatible_refl _)

/-- The exchange of the last two of three factors past a fourth is natural. -/
theorem chartTripleTail_natural :
    BicatSquare.IsCompatible
      (BicatSquare.paste
        (BicatSquare.tensor (BicatSquare.tensor (BicatSquare.id f) (braidingNat g h))
          (BicatSquare.id k))
        (chartTripleNat f h g k))
      (BicatSquare.paste (chartTripleNat f g h k)
        (BicatSquare.tensor (BicatSquare.id f) (swapHeadNat g h k)))
      (chartTripleTail a b c d) (chartTripleTail a' b' c' d') := by
  have q := (BicatSquare.isCompatible_id_paste (BicatSquare.paste
      (BicatSquare.tensor (braidingNat g h) (BicatSquare.id k)) (associatorNat h g k))).symm.trans
    (((BicatSquare.isCompatible_paste_mate (associatorNat g h k)).symm.pasteRight
        (BicatSquare.paste (BicatSquare.tensor (braidingNat g h) (BicatSquare.id k))
          (associatorNat h g k))).trans
      (BicatSquare.isCompatible_paste_assoc (associatorNat g h k) (associatorInvNat g h k)
        (BicatSquare.paste (BicatSquare.tensor (braidingNat g h) (BicatSquare.id k))
          (associatorNat h g k))))
  exact (isCompatible_associatorNat_squares (BicatSquare.id f) (braidingNat g h)
      (BicatSquare.id k)).pasteFaces
    (isCompatible_tensor_faces (BicatSquare.isCompatible_id_faces (BicatSquare.id f)) q)

end Canon.SymmetricMonoidalBicategoryData
