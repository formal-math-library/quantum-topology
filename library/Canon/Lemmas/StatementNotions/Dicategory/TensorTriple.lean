/-
Associators of objects with given tensor decompositions.
-/
import Canon.Lemmas.StatementNotions.Dicategory.TensorIso

/-!
# Associators of tensor decompositions

An object isomorphic to a threefold tensor product in one bracketing is isomorphic to one that is so
in the other bracketing. Symmetric monoidal functors preserve this isomorphism.

## Main definitions

* `StatementNotions.assocIso`: the isomorphism.

## Main results

* `StatementNotions.Smc.map_assocIso`: its image under a symmetric monoidal functor.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

attribute [local instance] Smc.monoidal Smc.symmetric Smc.braided

section

variable {A : Type*} [Category A] [MonoidalCategory A] {x y x' y' a b c : A}

/-- The associator between an object `x` with an isomorphism to `(a ⊗ b) ⊗ c` in two steps and an
object `x'` with one to `a ⊗ (b ⊗ c)`. -/
def assocIso (e : x ≅ y ⊗ c) (e' : y ≅ a ⊗ b) (f : x' ≅ a ⊗ y') (f' : y' ≅ b ⊗ c) : x ≅ x' :=
  e ≪≫ (e' ⊗ᵢ Iso.refl c) ≪≫ α_ a b c ≪≫ (Iso.refl a ⊗ᵢ f'.symm) ≪≫ f.symm

/-- Between tensor products it is the associator. -/
theorem assocIso_refl (a b c : A) : assocIso (.refl ((a ⊗ b) ⊗ c)) (.refl (a ⊗ b))
    (.refl (a ⊗ (b ⊗ c))) (.refl (b ⊗ c)) = α_ a b c := by
  ext
  simp [assocIso]

/-- Equal isomorphisms have equal associators. -/
theorem assocIso_congr {e e₁ : x ≅ y ⊗ c} {e' e₁' : y ≅ a ⊗ b} {f f₁ : x' ≅ a ⊗ y'}
    {f' f₁' : y' ≅ b ⊗ c} (h : e = e₁) (h' : e' = e₁') (k : f = f₁) (k' : f' = f₁') :
    (assocIso e e' f f').hom = (assocIso e₁ e₁' f₁ f₁').hom := by
  rw [h, h', k, k']

/-- Equal decompositions have equal associators. -/
theorem isEqUpTo_assocIso {x₁ y₁ x₁' y₁' a₁ b₁ c₁ : A} {e : x ≅ y ⊗ c} {e' : y ≅ a ⊗ b}
    {f : x' ≅ a ⊗ y'} {f' : y' ≅ b ⊗ c} {e₁ : x₁ ≅ y₁ ⊗ c₁} {e₁' : y₁ ≅ a₁ ⊗ b₁}
    {f₁ : x₁' ≅ a₁ ⊗ y₁'} {f₁' : y₁' ≅ b₁ ⊗ c₁} (ha : a = a₁) (hb : b = b₁) (hc : c = c₁)
    (he : IsEqUpTo e.hom e₁.hom) (he' : IsEqUpTo e'.hom e₁'.hom) (hf : IsEqUpTo f.hom f₁.hom)
    (hf' : IsEqUpTo f'.hom f₁'.hom) :
    IsEqUpTo (assocIso e e' f f').hom (assocIso e₁ e₁' f₁ f₁').hom := by
  subst ha hb hc
  obtain rfl := he.left
  obtain rfl := he'.left
  obtain rfl := hf.left
  obtain rfl := hf'.left
  obtain rfl : e = e₁ := Iso.ext (eq_of_isEqUpTo he)
  obtain rfl : e' = e₁' := Iso.ext (eq_of_isEqUpTo he')
  obtain rfl : f = f₁ := Iso.ext (eq_of_isEqUpTo hf)
  obtain rfl : f' = f₁' := Iso.ext (eq_of_isEqUpTo hf')
  exact isEqUpTo_refl _

/-- Two decompositions of one kind, compared before or after the associator. -/
theorem comp_assocIso {x₀ y₀ x₀' y₀' : A} (e : x ≅ y ⊗ c) (e' : y ≅ a ⊗ b) (f : x' ≅ a ⊗ y')
    (f' : y' ≅ b ⊗ c) (e₀ : x₀ ≅ y₀ ⊗ c) (e₀' : y₀ ≅ a ⊗ b) (f₀ : x₀' ≅ a ⊗ y₀')
    (f₀' : y₀' ≅ b ⊗ c) :
    (e ≪≫ ((e' ≪≫ e₀'.symm) ⊗ᵢ Iso.refl c) ≪≫ e₀.symm).hom ≫ (assocIso e₀ e₀' f₀ f₀').hom =
      (assocIso e e' f f').hom ≫ (f ≪≫ (Iso.refl a ⊗ᵢ (f' ≪≫ f₀'.symm)) ≪≫ f₀.symm).hom := by
  simp [assocIso]

/-- The associators of tensor decompositions satisfy the pentagon identity. -/
theorem assocIso_pentagon {d e f g de ef fg d_e_f d_ef ef_g e_fg p q r s t : A}
    (t₁ : p ≅ d_e_f ⊗ g) (t₂ : d_e_f ≅ de ⊗ f) (t₃ : de ≅ d ⊗ e) (t₄ : d_ef ≅ d ⊗ ef)
    (t₅ : ef ≅ e ⊗ f) (t₆ : q ≅ d_ef ⊗ g) (t₇ : r ≅ d ⊗ ef_g) (t₈ : ef_g ≅ ef ⊗ g)
    (t₉ : e_fg ≅ e ⊗ fg) (t₁₀ : fg ≅ f ⊗ g) (t₁₁ : s ≅ d ⊗ e_fg) (t₁₂ : t ≅ de ⊗ fg) :
    (t₁.hom ≫ ((assocIso t₂ t₃ t₄ t₅).hom ⊗ₘ 𝟙 g) ≫ t₆.inv) ≫ (assocIso t₆ t₄ t₇ t₈).hom ≫
      (t₇.hom ≫ (𝟙 d ⊗ₘ (assocIso t₈ t₅ t₉ t₁₀).hom) ≫ t₁₁.inv) =
    (assocIso t₁ t₂ t₁₂ t₁₀).hom ≫ (assocIso t₁₂ t₃ t₁₁ t₉).hom := by
  simp [assocIso, whisker_exchange_assoc]

end

namespace Smc

variable {X Y : smc.{u, v}.Obj}

/-- A symmetric monoidal functor preserves associators of tensor decompositions. -/
theorem map_assocIso (m : X ⟶ Y) {x y x' y' a b c : X.carrier} (e : x ≅ y ⊗ c) (e' : y ≅ a ⊗ b)
    (f : x' ≅ a ⊗ y') (f' : y' ≅ b ⊗ c) :
    m.toFunctor.map (assocIso e e' f f').hom = (assocIso (mapTensorIso m e) (mapTensorIso m e')
      (mapTensorIso m f) (mapTensorIso m f')).hom := by
  simp only [assocIso, mapTensorIso, tensorator, Iso.trans_hom, Functor.map_comp, tensorIso_hom,
    Functor.mapIso_hom, Iso.symm_hom, Functor.Monoidal.map_tensor, Functor.Monoidal.map_associator,
    Functor.Monoidal.μIso_hom, Functor.Monoidal.μIso_inv, Iso.refl_hom, Functor.map_id,
    Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv]
  simp

end Smc

namespace HomBicategory

open CellClasses Smc

variable {C : Dicategory smc.{u, v}} {x x' y y' a b c z z' t t' p q r : C.C₁.carrier}

/-- The composite of two associators of tensor decompositions is that of the composites. -/
theorem mapH_assocIso (e : x ≅ y ⊗ c) (e' : y ≅ a ⊗ b) (f : x' ≅ a ⊗ y') (f' : y' ≅ b ⊗ c)
    (g : z ≅ t ⊗ r) (g' : t ≅ p ⊗ q) (k : z' ≅ p ⊗ t') (k' : t' ≅ q ⊗ r)
    (hx : C.tgt₀ x = C.src₀ z) (hy : C.tgt₀ y = C.src₀ t) (hx' : C.tgt₀ x' = C.src₀ z')
    (hy' : C.tgt₀ y' = C.src₀ t') (ha : C.tgt₀ a = C.src₀ p) (hb : C.tgt₀ b = C.src₀ q)
    (hc : C.tgt₀ c = C.src₀ r)
    (w : IsEqUpTo (C.t₀.toFunctor.map (assocIso e e' f f').hom)
      (C.s₀.toFunctor.map (assocIso g g' k k').hom))
    (w₁ : IsEqUpTo (mapTensorIso C.t₀ e).hom (mapTensorIso C.s₀ g).hom)
    (w₂ : IsEqUpTo (mapTensorIso C.t₀ e').hom (mapTensorIso C.s₀ g').hom)
    (w₃ : IsEqUpTo (mapTensorIso C.t₀ f).hom (mapTensorIso C.s₀ k).hom)
    (w₄ : IsEqUpTo (mapTensorIso C.t₀ f').hom (mapTensorIso C.s₀ k').hom) :
    mapH (assocIso e e' f f').hom (assocIso g g' k k').hom w =
      (assocIso (hcompTensorIso e g hx hy hc w₁) (hcompTensorIso e' g' hy ha hb w₂)
        (hcompTensorIso f k hx' ha hy' w₃) (hcompTensorIso f' k' hy' hb hc w₄)).hom := by
  let i := pairTensorIso (x := ⟨x, z, hx⟩) (a := ⟨y, t, hy⟩) (b := ⟨c, r, hc⟩) e g w₁
  let i' := pairTensorIso (x := ⟨y, t, hy⟩) (a := ⟨a, p, ha⟩) (b := ⟨b, q, hb⟩) e' g' w₂
  let j := pairTensorIso (x := ⟨x', z', hx'⟩) (a := ⟨a, p, ha⟩) (b := ⟨y', t', hy'⟩) f k w₃
  let j' := pairTensorIso (x := ⟨y', t', hy'⟩) (a := ⟨b, q, hb⟩) (b := ⟨c, r, hc⟩) f' k' w₄
  refine Eq.trans (congrArg C.hcomp.toFunctor.map (StrictPullback.hom_ext ?_ ?_))
    (map_assocIso C.hcomp i i' j j')
  · exact ((map_assocIso (fst C.t₀ C.s₀) i i' j j').trans
      (assocIso_congr (mapTensorIso_fst_pairTensorIso ..) (mapTensorIso_fst_pairTensorIso ..)
        (mapTensorIso_fst_pairTensorIso ..) (mapTensorIso_fst_pairTensorIso ..))).symm
  · exact ((map_assocIso (snd C.t₀ C.s₀) i i' j j').trans
      (assocIso_congr (mapTensorIso_snd_pairTensorIso ..) (mapTensorIso_snd_pairTensorIso ..)
        (mapTensorIso_snd_pairTensorIso ..) (mapTensorIso_snd_pairTensorIso ..))).symm

end HomBicategory

end StatementNotions
