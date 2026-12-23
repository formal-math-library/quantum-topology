/-
Graded vector spaces in the matrix model: the multiplication functor `Vec_{G × G} ⥤ Vec_G`.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.CategoryTheory.Monoidal.TensorExchange
import Canon.Lemmas.TensorCat.VecG.Braided
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.External
import Canon.Lemmas.TensorCat.VecG.Pushforward

/-!
# The multiplication functor of graded vector spaces

Let `ζ = (ω, c)` be an abelian 3-cocycle on an abelian group `G` with trivial associator `ω`,
so that `c` is a bicharacter.  Relabelling degrees along the multiplication `G × G → G` is a
functor `TensorCat.VecG.multiplication` from `Vec_{G × G}` to `Vec_G`, and its composite with
the external product `Vec_G × Vec_G ⥤ Vec_{G × G}` is the tensor product of `Vec_G`
(`TensorCat.VecG.multiplicationIso`).  Every bicharacter `b` of `G` gives it a monoidal
structure (`TensorCat.VecG.multiplicationMonoidal`; `TensorCat.VecG.multiplicationOf` is the
functor with this structure as an instance): the tensorator on the pair of
`δ_{x₁} ⊠ δ_{y₁}` and `δ_{x₂} ⊠ δ_{y₂}` is the scalar `b x₂ y₁`, read from the tensor product
of the images to the image of the tensor product as its inverse.

* `TensorCat.VecG.exchange`: the exchange of the middle factors of a fourfold tensor product
  with the scalars `b x₂ y₁`; for `b = c` it is Mathlib's `tensorμ`
  (`tensorμ_eq_exchange`), and for `b x y = (c y x)⁻¹` it is `tensorδ` with the middle
  arguments exchanged (`tensorδ_eq_exchange`).
* `TensorCat.VecG.μ_comp_multiplicationIso_comp_exchange`: the comparison isomorphism carries
  the monoidal structure of `b` to the exchange with the scalars of `b`.
* `TensorCat.VecG.eq_braid_of_μ_map_eq_braiding_μ_map`: if the monoidal structure of `b` on
  the objects `δ_g ⊠ 𝟙` and `𝟙 ⊠ δ_h`, in the two orders, differs by the braiding of `Vec_G`,
  then `b g h = c g h`.
* `TensorCat.VecG.powBichar`: the bicharacter `(m, n) ↦ q ^ (m * n)` of the integers, which
  is not symmetric unless `q ^ 2 = 1`, and its abelian 3-cocycle `TensorCat.VecG.powCocycle`.
* `TensorCat.VecG.not_isDeligneProduct_tensor`: for a non-trivial group the tensor product
  of `Vec_G` is not a Deligne product functor.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G]

section Multiplication

variable (ζ : mulAbelianCocycles₃ G kˣ) (hζ : ∀ a b d : G, ζ.1.1 a b d = 1)

/-- Multiplication of `G` carries the trivial associator of `G` back to the trivial associator
of `G × G`. -/
def mulCocycleHom : CocycleHom (k := k) (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
    (mulAbelianCocycles₃.toCocycle ζ) where
  toMonoidHom := mulMonoidHom
  map_cocycle a b d := by
    change ζ.1.1 _ _ _ = ζ.1.1 _ _ _ * ζ.1.1 _ _ _
    rw [hζ, hζ, hζ, one_mul]

variable (b : G → G → kˣ)

/-- The 2-cochain on `G × G` of a function `b` of two variables: the inverse of
`b (x₂, y₁)` on the pair of `(x₁, y₁)` and `(x₂, y₂)`. -/
def mulCochain (a a' : G × G) : kˣ := (b a'.1 a.2)⁻¹

variable (hl : ∀ x y z : G, b (x * y) z = b x z * b y z)
  (hr : ∀ x y z : G, b x (y * z) = b x y * b x z)

include hl hr in
/-- The 2-cochain of a bicharacter has trivial coboundary: it carries every 3-cocycle on
`G × G` to itself. -/
theorem mulCochain_coboundary (ω : mulCocycles₃ (G × G) kˣ) (a a' a'' : G × G) :
    ω.1 a a' a'' * mulCochain b a' a'' * mulCochain b a (a' * a'') =
      ω.1 a a' a'' * mulCochain b a a' * mulCochain b (a * a') a'' := by
  simp only [mulCochain, Prod.fst_mul, Prod.snd_mul, hl, hr, mul_inv]
  rw [mul_assoc, mul_assoc]
  congr 1
  rw [mul_left_comm, mul_comm ((b a''.1 a'.2)⁻¹)]

/-- The multiplication functor from `Vec_{G × G}` to `Vec_G`, for an abelian 3-cocycle with
trivial associator: degrees are relabelled along the multiplication of `G`, matrices are
unchanged. -/
def multiplication :
    VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) ⥤
      VecG k (mulAbelianCocycles₃.toCocycle ζ) :=
  relabel (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) ⋙
    pushforward (mulCocycleHom ζ hζ)

include hl hr in
/-- The monoidal structure of the multiplication functor given by a bicharacter `b`: the
tensorator `M (δ_{x₁} ⊠ δ_{y₁}) ⊗ M (δ_{x₂} ⊠ δ_{y₂}) ⟶ M ((δ_{x₁} ⊠ δ_{y₁}) ⊗ (δ_{x₂} ⊠ δ_{y₂}))`
is the scalar `(b x₂ y₁)⁻¹`. -/
@[instance_reducible]
def multiplicationMonoidal : (multiplication ζ hζ).Monoidal :=
  letI := relabelMonoidal (ω := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
    (ω' := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (mulCochain b)
    (mulCochain_coboundary b hl hr _)
  (inferInstance : (relabel (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) ⋙
    pushforward (mulCocycleHom ζ hζ)).Monoidal)

/-- The multiplication functor, as a functor that remembers a bicharacter `b`: its monoidal
structure is the one of `b`. -/
def multiplicationOf (_b : G → G → kˣ) (_hl : ∀ x y z : G, _b (x * y) z = _b x z * _b y z)
    (_hr : ∀ x y z : G, _b x (y * z) = _b x y * _b x z) :
    VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) ⥤
      VecG k (mulAbelianCocycles₃.toCocycle ζ) :=
  multiplication ζ hζ

/-- The monoidal structure of the multiplication functor of a bicharacter `b`. -/
instance multiplicationOf_monoidal : (multiplicationOf ζ hζ b hl hr).Monoidal :=
  multiplicationMonoidal ζ hζ b hl hr

/-- The multiplication functor is additive. -/
instance multiplication_additive : (multiplication ζ hζ).Additive :=
  (inferInstance : (relabel (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) ⋙
    pushforward (mulCocycleHom ζ hζ)).Additive)

/-- The multiplication functor is linear. -/
instance multiplication_linear : (multiplication ζ hζ).Linear k :=
  (inferInstance : (relabel (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) ⋙
    pushforward (mulCocycleHom ζ hζ)).Linear k)

/-- The multiplication functor of a bicharacter is additive. -/
instance multiplicationOf_additive : (multiplicationOf ζ hζ b hl hr).Additive :=
  multiplication_additive ζ hζ

/-- The multiplication functor of a bicharacter is linear. -/
instance multiplicationOf_linear : (multiplicationOf ζ hζ b hl hr).Linear k :=
  multiplication_linear ζ hζ

section Iso

/-- The multiplication functor applied to an external product: pairs of basis vectors, with
the product of their degrees. -/
abbrev mulObj (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    VecG k (mulAbelianCocycles₃.toCocycle ζ) :=
  pushObj (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom
    (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
      (extObj ζ ζ X Y))

/-- The identity of pairs of basis vectors preserves degrees between the multiplication functor
applied to an external product and the tensor product. -/
theorem degPreserving_mulIso (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    Obj.DegPreserving (mulObj ζ hζ X Y) (X ⊗ Y) (Equiv.refl (X.ι × Y.ι)) :=
  fun _ => rfl

/-- The identity of pairs of basis vectors, as an isomorphism from the multiplication functor
applied to an external product to the tensor product. -/
def mulIso (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) : mulObj ζ hζ X Y ≅ X ⊗ Y :=
  monoIso (Equiv.refl (X.ι × Y.ι)) (degPreserving_mulIso ζ hζ X Y) (fun _ => 1)

/-- The comparison isomorphism is the monomial morphism of the identity bijection with
scalars `1`. -/
theorem mulIso_hom (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (mulIso ζ hζ X Y).hom =
      mono (Equiv.refl (X.ι × Y.ι)) (degPreserving_mulIso ζ hζ X Y) (fun _ => 1) :=
  mono_congr (he := degPreserving_mulIso ζ hζ X Y) (fun _ => rfl) (fun _ => Units.val_one)

/-- The comparison isomorphism is natural. -/
theorem mulIso_naturality {X Y X' Y' : VecG k (mulAbelianCocycles₃.toCocycle ζ)} (f : X ⟶ X')
    (g : Y ⟶ Y') :
    pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom
        (relabelMap (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
          (extMap f g)) ≫ (mulIso ζ hζ X' Y').hom =
      (mulIso ζ hζ X Y).hom ≫ (f ⊗ₘ g) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [mulIso_hom, mulIso_hom, mat_comp_mono, mat_mono_comp, mul_one, one_mul]
  rfl

/-- The comparison isomorphism of the multiplication functor applied to an external
product with the tensor product: the identity of pairs of basis vectors. -/
def multiplicationIso :
    external ζ ζ ⋙ multiplication ζ hζ ≅ tensor (VecG k (mulAbelianCocycles₃.toCocycle ζ)) :=
  NatIso.ofComponents (fun p => mulIso ζ hζ p.1 p.2)
    (fun f => mulIso_naturality ζ hζ f.1 f.2)

/-- The components of the comparison isomorphism. -/
theorem multiplicationIso_hom_app (X Y : VecG k (mulAbelianCocycles₃.toCocycle ζ)) :
    (multiplicationIso ζ hζ).hom.app (X, Y) = (mulIso ζ hζ X Y).hom := rfl

end Iso

section Exchange

variable {ζ} (X₁ X₂ Y₁ Y₂ : VecG k (mulAbelianCocycles₃.toCocycle ζ))

/-- The exchange of the middle factors preserves degrees. -/
theorem degPreserving_exchange :
    Obj.DegPreserving ((X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂) ((X₁ ⊗ Y₁) ⊗ X₂ ⊗ Y₂)
      (Equiv.prodProdProdComm X₁.ι X₂.ι Y₁.ι Y₂.ι) :=
  fun _ => mul_mul_mul_comm _ _ _ _

/-- The exchange of the two middle factors of a fourfold tensor product, multiplied on the
basis vector `((i₁, i₂), (j₁, j₂))` by the scalar `b (deg i₂) (deg j₁)`. -/
def exchange (b : G → G → kˣ) : (X₁ ⊗ X₂) ⊗ Y₁ ⊗ Y₂ ⟶ (X₁ ⊗ Y₁) ⊗ X₂ ⊗ Y₂ :=
  mono (Equiv.prodProdProdComm X₁.ι X₂.ι Y₁.ι Y₂.ι) (degPreserving_exchange X₁ X₂ Y₁ Y₂)
    (fun p => (b (X₂.deg p.1.2) (Y₁.deg p.2.1) : k))

include hζ in
/-- For a trivial associator, Mathlib's exchange of the middle factors by the braiding
`c_{X₂,Y₁}` is the exchange with the braiding scalars. -/
theorem tensorμ_eq_exchange : tensorμ X₁ X₂ Y₁ Y₂ = exchange X₁ X₂ Y₁ Y₂ ζ.1.2 := by
  rw [tensorμ, exchange, associator_hom_eq, associator_inv_eq, associator_hom_eq,
    associator_inv_eq, braiding_hom_eq, mono_whiskerRight, whiskerLeft_mono, whiskerLeft_mono,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
  have hζ' : ∀ a b d : G, (mulAbelianCocycles₃.toCocycle ζ).1 a b d = 1 := hζ
  simp only [hζ', Units.val_one, inv_one, one_mul, mul_one]
  rfl

include hζ in
/-- For a trivial associator, the exchange of the middle factors by the inverse of the
braiding `c_{Y₁,X₂}` is the exchange with the scalars `(c y x)⁻¹`. -/
theorem tensorδ_eq_exchange :
    tensorδ X₁ Y₁ X₂ Y₂ = exchange X₁ X₂ Y₁ Y₂ (fun x y => (ζ.1.2 y x)⁻¹) := by
  rw [tensorδ, exchange, associator_hom_eq, associator_inv_eq, associator_hom_eq,
    associator_inv_eq, braiding_inv_eq, mono_whiskerRight, whiskerLeft_mono, whiskerLeft_mono,
    whiskerLeft_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨i₁, i₂⟩, ⟨j₁, j₂⟩⟩
  have hζ' : ∀ a b d : G, (mulAbelianCocycles₃.toCocycle ζ).1 a b d = 1 := hζ
  simp only [hζ', Units.val_one, inv_one, one_mul, mul_one]
  rfl

variable (ζ)

/-- The comparison isomorphism carries the tensor structure of the multiplication functor
with the tensorator of `b`, followed by the exchange with the scalars of `b`, to the product
of its components. -/
theorem μ_comp_multiplicationIso_comp_exchange :
    letI := multiplicationMonoidal ζ hζ b hl hr
    Functor.LaxMonoidal.μ (external ζ ζ ⋙ multiplication ζ hζ) (X₁, Y₁) (X₂, Y₂) ≫
        (multiplicationIso ζ hζ).hom.app (X₁ ⊗ X₂, Y₁ ⊗ Y₂) ≫ exchange X₁ X₂ Y₁ Y₂ b =
      (multiplicationIso ζ hζ).hom.app (X₁, Y₁) ⊗ₘ (multiplicationIso ζ hζ).hom.app (X₂, Y₂) := by
  change (((pushμ (mulCocycleHom ζ hζ)
        (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
          (extObj ζ ζ X₁ Y₁))
        (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
          (extObj ζ ζ X₂ Y₂))).hom ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom
        (tensorator (ω' := mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
          (mulCochain b) (extObj ζ ζ X₁ Y₁) (extObj ζ ζ X₂ Y₂)).hom) ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom
        (relabelMap (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))
          (extμ ζ ζ X₁ X₂ Y₁ Y₂).hom)) ≫
      (mulIso ζ hζ (X₁ ⊗ X₂) (Y₁ ⊗ Y₂)).hom ≫ exchange X₁ X₂ Y₁ Y₂ b =
    (mulIso ζ hζ X₁ Y₁).hom ⊗ₘ (mulIso ζ hζ X₂ Y₂).hom
  rw [pushμ_hom_eq, tensorator_hom, extμ_hom_eq, relabelMap_mono, pushMap_mono, pushMap_mono,
    mulIso_hom, mulIso_hom, mulIso_hom, exchange, tensorHom_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
  simp only [one_mul, mul_one]
  change ((mulCochain b (X₁.deg i₁, Y₁.deg j₁) (X₂.deg i₂, Y₂.deg j₂) : kˣ) : k) *
    ((b (X₂.deg i₂) (Y₁.deg j₁) : kˣ) : k) = 1
  rw [← Units.val_mul, mulCochain, inv_mul_cancel, Units.val_one]

include hl in
/-- A bicharacter is trivial on the unit in its first variable. -/
theorem bichar_one_left (z : G) : b 1 z = 1 := by
  have h := hl 1 1 z
  rw [mul_one] at h
  exact (mul_eq_left.mp h.symm)

/-- If the two comparison morphisms of the multiplication functor with the tensorator of `b`
on the objects `δ_g ⊠ 𝟙` and `𝟙 ⊠ δ_h`, in the two orders, differ by the braiding, then
`b g h` is the braiding scalar of `g` and `h`. -/
theorem eq_braid_of_μ_map_eq_braiding_μ_map (g h : G)
    (H : letI := multiplicationMonoidal ζ hζ b hl hr
      Functor.LaxMonoidal.μ (external ζ ζ ⋙ multiplication ζ hζ)
          (single k (mulAbelianCocycles₃.toCocycle ζ) g, 𝟙_ _)
          (𝟙_ _, single k (mulAbelianCocycles₃.toCocycle ζ) h) ≫
        (external ζ ζ ⋙ multiplication ζ hζ).map
          (Prod.mkHom (ρ_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom
            (λ_ (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom) =
      (β_ ((external ζ ζ ⋙ multiplication ζ hζ).obj
            (single k (mulAbelianCocycles₃.toCocycle ζ) g, 𝟙_ _))
          ((external ζ ζ ⋙ multiplication ζ hζ).obj
            (𝟙_ _, single k (mulAbelianCocycles₃.toCocycle ζ) h))).hom ≫
        Functor.LaxMonoidal.μ (external ζ ζ ⋙ multiplication ζ hζ)
          (𝟙_ _, single k (mulAbelianCocycles₃.toCocycle ζ) h)
          (single k (mulAbelianCocycles₃.toCocycle ζ) g, 𝟙_ _) ≫
        (external ζ ζ ⋙ multiplication ζ hζ).map
          (Prod.mkHom (λ_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom
            (ρ_ (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom)) :
    b g h = ζ.1.2 g h := by
  change ((((pushμ (mulCocycleHom ζ hζ) (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extObj ζ ζ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))))) (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extObj ζ ζ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) h)))).hom ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom (tensorator (ω' := (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))) (mulCochain b) (extObj ζ ζ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) (extObj ζ ζ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) h))).hom) ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom (relabelMap (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extμ ζ ζ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom)) ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom (relabelMap (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extMap (ρ_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom (λ_ (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom))) =
    (β_ (mulObj ζ hζ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))) (mulObj ζ hζ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) h))).hom ≫
      ((((pushμ (mulCocycleHom ζ hζ) (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extObj ζ ζ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) h))) (relabelObj (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extObj ζ ζ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))))).hom ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom (tensorator (ω' := (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ))) (mulCochain b) (extObj ζ ζ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) h)) (extObj ζ ζ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))))).hom) ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom (relabelMap (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extμ ζ ζ (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (single k (mulAbelianCocycles₃.toCocycle ζ) g) (single k (mulAbelianCocycles₃.toCocycle ζ) h) (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))).hom)) ≫
      pushMap (mulAbelianCocycles₃.toCocycle ζ) (mulCocycleHom ζ hζ).toMonoidHom (relabelMap (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ)) (extMap (λ_ (single k (mulAbelianCocycles₃.toCocycle ζ) g)).hom (ρ_ (single k (mulAbelianCocycles₃.toCocycle ζ) h)).hom))) at H
  rw [pushμ_hom_eq, pushμ_hom_eq, tensorator_hom, tensorator_hom, extμ_hom_eq, extμ_hom_eq,
    leftUnitor_hom_eq, rightUnitor_hom_eq, leftUnitor_hom_eq, rightUnitor_hom_eq, extMap_mono,
    extMap_mono, relabelMap_mono, relabelMap_mono, relabelMap_mono, relabelMap_mono,
    pushMap_mono, pushMap_mono, pushMap_mono, pushMap_mono, pushMap_mono, pushMap_mono,
    braiding_hom_eq, mono_comp_mono, mono_comp_mono, mono_comp_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono] at H
  have H' := congrArg (fun f => mat f ((PUnit.unit, PUnit.unit), (PUnit.unit, PUnit.unit))
    (PUnit.unit, PUnit.unit)) H
  simp only [mat_mono_apply] at H'
  have hζ' : ∀ a b d : G, (mulAbelianCocycles₃.toCocycle ζ).1 a b d = 1 := hζ
  dsimp at H'
  simp only [hζ', Units.val_one, inv_one, one_mul, mul_one] at H'
  change ((mulCochain b (g, 1) (1, h) : kˣ) : k) =
    ((ζ.1.2 (g * 1) (1 * h) : kˣ) : k) * ((mulCochain b (1, h) (g, 1) : kˣ) : k) at H'
  rw [← Units.val_mul] at H'
  have H'' := Units.ext H'
  simp only [mulCochain, bichar_one_left b hl, inv_one, mul_one, one_mul] at H''
  exact (mul_inv_eq_one.mp H''.symm).symm

end Exchange

end Multiplication

section Power

/-- The function `(m, n) ↦ q ^ (m * n)` of two integers, for a unit `q`. -/
def powBichar (q : kˣ) (m n : Multiplicative ℤ) : kˣ := q ^ (m.toAdd * n.toAdd)

/-- `(m, n) ↦ q ^ (m * n)` is multiplicative in its first variable. -/
theorem powBichar_mul_left (q : kˣ) (x y z : Multiplicative ℤ) :
    powBichar q (x * y) z = powBichar q x z * powBichar q y z := by
  simp only [powBichar, toAdd_mul, add_mul, zpow_add]

/-- `(m, n) ↦ q ^ (m * n)` is multiplicative in its second variable. -/
theorem powBichar_mul_right (q : kˣ) (x y z : Multiplicative ℤ) :
    powBichar q x (y * z) = powBichar q x y * powBichar q x z := by
  simp only [powBichar, toAdd_mul, mul_add, zpow_add]

/-- The value of `(m, n) ↦ q ^ (m * n)` at `(1, 1)` is `q`. -/
theorem powBichar_one_one (q : kˣ) :
    powBichar q (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1) = q := by
  simp [powBichar]

/-- The abelian 3-cocycle on the integers with trivial associator and braiding scalars
`q ^ (m * n)`. -/
def powCocycle (q : kˣ) : mulAbelianCocycles₃ (Multiplicative ℤ) kˣ :=
  mulAbelianCocycles₃.ofBicharacter (powBichar q) (powBichar_mul_left q) (powBichar_mul_right q)

/-- The associator of the abelian 3-cocycle of `q` is trivial. -/
theorem powCocycle_assoc (q : kˣ) (x y z : Multiplicative ℤ) : (powCocycle q).1.1 x y z = 1 :=
  rfl

/-- The braiding scalars of the abelian 3-cocycle of `q`. -/
theorem powCocycle_braid (q : kˣ) : (powCocycle q).1.2 = powBichar q := rfl

end Power

section Swap

variable (b : G → G → kˣ)

/-- The transpose inverse of a bicharacter is multiplicative in its first variable. -/
theorem swapInv_mul_left (hr : ∀ x y z : G, b x (y * z) = b x y * b x z) (x y z : G) :
    (b z (x * y))⁻¹ = (b z x)⁻¹ * (b z y)⁻¹ := by
  rw [hr, mul_inv]

/-- The transpose inverse of a bicharacter is multiplicative in its second variable. -/
theorem swapInv_mul_right (hl : ∀ x y z : G, b (x * y) z = b x z * b y z) (x y z : G) :
    (b (y * z) x)⁻¹ = (b y x)⁻¹ * (b z x)⁻¹ := by
  rw [hl, mul_inv]

end Swap

section NotDeligne

/-- For a non-trivial group `G`, the tensor product of `Vec_G` does not exhibit `Vec_G` as
its own Deligne square: there is a non-zero morphism `δ_g ⊗ δ_{g⁻¹} ⟶ 𝟙 ⊗ 𝟙`, and none from
`δ_g` to `𝟙` for `g ≠ 1`. -/
theorem not_isDeligneProduct_tensor {k : Type u} [Field k] {G : Type v} [CommGroup G]
    [Nontrivial G] (ζ : mulAbelianCocycles₃ G kˣ) :
    ¬ IsDeligneProduct k (tensor (VecG k (mulAbelianCocycles₃.toCocycle ζ))) := by
  intro h
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨e, -⟩ := h.exists_homEquiv (single k _ g) (𝟙_ _) (single k _ g⁻¹) (𝟙_ _)
  have h0 : ∀ f : single k (mulAbelianCocycles₃.toCocycle ζ) g ⟶ 𝟙_ _, f = 0 := fun f =>
    hom_ext fun i j => mat_eq_zero f hg
  have hsub : ∀ t : TensorProduct k (single k (mulAbelianCocycles₃.toCocycle ζ) g ⟶ 𝟙_ _)
      (single k (mulAbelianCocycles₃.toCocycle ζ) g⁻¹ ⟶ 𝟙_ _), t = 0 := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => rfl
    | tmul f f' => rw [h0 f, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  have hdeg : Obj.DegPreserving
      (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
        single k (mulAbelianCocycles₃.toCocycle ζ) g⁻¹)
      (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
        𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ))) (Equiv.refl (PUnit × PUnit)) :=
    fun _ => (mul_one (1 : G)).trans (mul_inv_cancel g).symm
  obtain ⟨m, hm⟩ : ∃ m : (tensor (VecG k (mulAbelianCocycles₃.toCocycle ζ))).obj
        (single k _ g, single k _ g⁻¹) ⟶
      (tensor (VecG k (mulAbelianCocycles₃.toCocycle ζ))).obj (𝟙_ _, 𝟙_ _),
      mat m (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit) = 1 :=
    ⟨mono (X := single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗
        single k (mulAbelianCocycles₃.toCocycle ζ) g⁻¹)
      (Y := 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)) ⊗
        𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle ζ)))
      (Equiv.refl (PUnit × PUnit)) hdeg (fun _ => (1 : k)),
      (mat_mono_apply _ _ _ _ _).trans (if_pos rfl)⟩
  have h1 : m = 0 := by
    rw [← e.apply_symm_apply m, hsub (e.symm m), map_zero]
  rw [h1] at hm
  exact zero_ne_one hm

end NotDeligne

end VecG

end TensorCat
