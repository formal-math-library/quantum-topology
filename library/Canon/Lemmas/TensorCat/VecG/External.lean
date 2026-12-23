/-
Graded vector spaces in the matrix model: the external product of two categories of graded
vector spaces.
-/
import Canon.Lemmas.TensorCat.VecG.DirectSum
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.TensorCat.Deligne
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The external product `Vec_G ⊠ Vec_H = Vec_{G × H}`

For abelian 3-cocycles `ζ` on `G` and `ζ'` on `H` the componentwise product
`groupCohomology.mulAbelianCocycles₃.prod ζ ζ'` is an abelian 3-cocycle on `G × H`.  The
external product functor

`TensorCat.VecG.external ζ ζ' : Vec_G^ζ × Vec_H^ζ' ⥤ Vec_{G × H}^{ζ × ζ'}`

takes pairs of basis vectors, with the pair of their degrees, and Kronecker products of
matrices.  It is monoidal, braided for the direct product braiding
(`TensorCat.VecG.isProdBraided_external`), and over a field it exhibits its target as the
Deligne product of the two factors (`TensorCat.VecG.isDeligneProduct_external`).
-/

universe u v₁ v₂

open CategoryTheory MonoidalCategory

namespace groupCohomology

variable {G H A : Type*} [CommGroup G] [CommGroup H] [CommGroup A]

/-- The product of two abelian 3-cocycles, an abelian 3-cocycle on the product of the two
groups: both components are multiplied componentwise. -/
def mulAbelianCocycles₃.prod (ζ : mulAbelianCocycles₃ G A) (ζ' : mulAbelianCocycles₃ H A) :
    mulAbelianCocycles₃ (G × H) A :=
  ⟨(fun a b d => ζ.1.1 a.1 b.1 d.1 * ζ'.1.1 a.2 b.2 d.2,
      fun a b => ζ.1.2 a.1 b.1 * ζ'.1.2 a.2 b.2),
    (ζ.2.comp (MonoidHom.fst G H)).mul (ζ'.2.comp (MonoidHom.snd G H))⟩

theorem mulAbelianCocycles₃.prod_assoc (ζ : mulAbelianCocycles₃ G A)
    (ζ' : mulAbelianCocycles₃ H A) (a b d : G × H) :
    (mulAbelianCocycles₃.prod ζ ζ').1.1 a b d = ζ.1.1 a.1 b.1 d.1 * ζ'.1.1 a.2 b.2 d.2 := rfl

theorem mulAbelianCocycles₃.prod_braid (ζ : mulAbelianCocycles₃ G A)
    (ζ' : mulAbelianCocycles₃ H A) (a b : G × H) :
    (mulAbelianCocycles₃.prod ζ ζ').1.2 a b = ζ.1.2 a.1 b.1 * ζ'.1.2 a.2 b.2 := rfl

end groupCohomology

namespace TensorCat

namespace VecG

open groupCohomology

variable {k : Type u} [CommRing k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ)

attribute [local ext (iff := false)] hom_ext

section Functor

/-- The external product of two graded vector spaces: pairs of basis vectors, with the pair of
their degrees. -/
abbrev extObj (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (Y : VecG k (mulAbelianCocycles₃.toCocycle ζ')) :
    VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ')) :=
  Obj.of k _ (X.ι × Y.ι) fun p => (X.deg p.1, Y.deg p.2)

variable {ζ ζ'}
variable {X X' X'' : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
  {Y Y' Y'' : VecG k (mulAbelianCocycles₃.toCocycle ζ')}

/-- The external product of two morphisms: the Kronecker product of their matrices. -/
def extMap (f : X ⟶ X') (g : Y ⟶ Y') : extObj ζ ζ' X Y ⟶ extObj ζ ζ' X' Y' :=
  ofMat (X := extObj ζ ζ' X Y) (Y := extObj ζ ζ' X' Y')
    (Matrix.kroneckerMap (fun a b => a * b) (mat f) (mat g)) (by
      intro p q h
      change mat f p.1 q.1 * mat g p.2 q.2 = 0
      by_cases h1 : X.deg p.1 = X'.deg q.1
      · have h2 : Y.deg p.2 ≠ Y'.deg q.2 := fun h2 => h (Prod.ext h1 h2)
        rw [mat_eq_zero g h2, mul_zero]
      · rw [mat_eq_zero f h1, zero_mul])

theorem mat_extMap (f : X ⟶ X') (g : Y ⟶ Y') (p : X.ι × Y.ι) (q : X'.ι × Y'.ι) :
    mat (extMap f g) p q = mat f p.1 q.1 * mat g p.2 q.2 := rfl

theorem extMap_comp (f : X ⟶ X') (f' : X' ⟶ X'') (g : Y ⟶ Y') (g' : Y' ⟶ Y'') :
    extMap (f ≫ f') (g ≫ g') = extMap f g ≫ extMap f' g' :=
  mat_injective (Matrix.mul_kronecker_mul (mat f) (mat f') (mat g) (mat g'))

theorem degPreserving_ext {e : X.ι ≃ X'.ι} {e' : Y.ι ≃ Y'.ι}
    (he : Obj.DegPreserving X X' e) (he' : Obj.DegPreserving Y Y' e') :
    Obj.DegPreserving (extObj ζ ζ' X Y) (extObj ζ ζ' X' Y') (Equiv.prodCongr e e') :=
  fun p => Prod.ext (he p.1) (he' p.2)

theorem extMap_mono (e : X.ι ≃ X'.ι) (he : Obj.DegPreserving X X' e) (s : X.ι → k)
    (e' : Y.ι ≃ Y'.ι) (he' : Obj.DegPreserving Y Y' e') (s' : Y.ι → k) :
    extMap (mono e he s) (mono e' he' s') =
      mono (X := extObj ζ ζ' X Y) (Y := extObj ζ ζ' X' Y') (Equiv.prodCongr e e')
        (degPreserving_ext he he') (fun p => s p.1 * s' p.2) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  change (if e i = i' then s i else 0) * (if e' j = j' then s' j else 0) =
    if (e i, e' j) = (i', j') then s i * s' j else 0
  simp only [Prod.mk.injEq]
  by_cases h1 : e i = i' <;> by_cases h2 : e' j = j' <;> simp [h1, h2]

theorem extMap_id (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (Y : VecG k (mulAbelianCocycles₃.toCocycle ζ')) :
    extMap (𝟙 X) (𝟙 Y) = 𝟙 (extObj ζ ζ' X Y) := by
  rw [id_eq_mono, id_eq_mono, extMap_mono, id_eq_mono]
  exact mono_congr (fun _ => rfl) (fun _ => by simp)

variable (ζ ζ')

/-- The external product functor `Vec_G × Vec_H ⥤ Vec_{G × H}`. -/
def external :
    VecG k (mulAbelianCocycles₃.toCocycle ζ) × VecG k (mulAbelianCocycles₃.toCocycle ζ') ⥤
    VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ')) where
  obj p := extObj ζ ζ' p.1 p.2
  map f := extMap f.1 f.2
  map_id p := extMap_id p.1 p.2
  map_comp f g := extMap_comp f.1 g.1 f.2 g.2

theorem external_obj (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (Y : VecG k (mulAbelianCocycles₃.toCocycle ζ')) :
    (external ζ ζ').obj (X, Y) = extObj ζ ζ' X Y := rfl

theorem external_map (f : X ⟶ X') (g : Y ⟶ Y') :
    (external ζ ζ').map (Prod.mkHom f g) = extMap f g := rfl

end Functor

section Monoidal

variable (X X' X'' : VecG k (mulAbelianCocycles₃.toCocycle ζ))
  (Y Y' Y'' : VecG k (mulAbelianCocycles₃.toCocycle ζ'))

theorem degPreserving_extUnit :
    Obj.DegPreserving (𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))))
      (extObj ζ ζ' (𝟙_ _) (𝟙_ _)) (Equiv.prodPUnit PUnit).symm :=
  fun _ => rfl

theorem degPreserving_extTensor :
    Obj.DegPreserving (extObj ζ ζ' X Y ⊗ extObj ζ ζ' X' Y') (extObj ζ ζ' (X ⊗ X') (Y ⊗ Y'))
      (Equiv.prodProdProdComm X.ι Y.ι X'.ι Y'.ι) :=
  fun _ => rfl

/-- The comparison `𝟙 ≅ 𝟙 ⊠ 𝟙` of the external product functor. -/
def extε : 𝟙_ (VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))) ≅
    extObj ζ ζ' (𝟙_ _) (𝟙_ _) :=
  monoIso (Equiv.prodPUnit PUnit).symm (degPreserving_extUnit ζ ζ') (fun _ => 1)

/-- The comparison `(X ⊠ Y) ⊗ (X' ⊠ Y') ≅ (X ⊗ X') ⊠ (Y ⊗ Y')` of the external product
functor: the exchange of the two middle factors. -/
def extμ : extObj ζ ζ' X Y ⊗ extObj ζ ζ' X' Y' ≅ extObj ζ ζ' (X ⊗ X') (Y ⊗ Y') :=
  monoIso (Equiv.prodProdProdComm X.ι Y.ι X'.ι Y'.ι) (degPreserving_extTensor ζ ζ' X X' Y Y')
    (fun _ => 1)

theorem extε_hom_eq :
    (extε ζ ζ').hom = mono (Equiv.prodPUnit PUnit).symm (degPreserving_extUnit ζ ζ') (fun _ => 1) :=
  mono_congr (he := degPreserving_extUnit ζ ζ') (fun _ => rfl) (fun _ => Units.val_one)

theorem extμ_hom_eq :
    (extμ ζ ζ' X X' Y Y').hom =
      mono (Equiv.prodProdProdComm X.ι Y.ι X'.ι Y'.ι) (degPreserving_extTensor ζ ζ' X X' Y Y')
        (fun _ => 1) :=
  mono_congr (he := degPreserving_extTensor ζ ζ' X X' Y Y') (fun _ => rfl)
    (fun _ => Units.val_one)

variable {ζ ζ' X X' X'' Y Y' Y''}

theorem mat_extμ_hom_comp
    {W : VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))}
    (f : extObj ζ ζ' (X ⊗ X') (Y ⊗ Y') ⟶ W) (p : (X.ι × Y.ι) × X'.ι × Y'.ι) (w : W.ι) :
    mat ((extμ ζ ζ' X X' Y Y').hom ≫ f) p w = mat f ((p.1.1, p.2.1), (p.1.2, p.2.2)) w := by
  rw [extμ_hom_eq, mat_mono_comp, one_mul]
  rfl

theorem mat_comp_extμ_hom
    {W : VecG k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ'))}
    (f : W ⟶ extObj ζ ζ' X Y ⊗ extObj ζ ζ' X' Y') (w : W.ι) (q : (X.ι × X'.ι) × Y.ι × Y'.ι) :
    mat (f ≫ (extμ ζ ζ' X X' Y Y').hom) w q = mat f w ((q.1.1, q.2.1), (q.1.2, q.2.2)) := by
  rw [extμ_hom_eq, mat_comp_mono, mul_one]
  rfl

theorem extμ_natural_left {X₂ : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {Y₂ : VecG k (mulAbelianCocycles₃.toCocycle ζ')} (f : X ⟶ X₂) (g : Y ⟶ Y₂)
    (X' : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (Y' : VecG k (mulAbelianCocycles₃.toCocycle ζ')) :
    extMap f g ▷ extObj ζ ζ' X' Y' ≫ (extμ ζ ζ' X₂ X' Y₂ Y').hom =
      (extμ ζ ζ' X X' Y Y').hom ≫ extMap (f ▷ X') (g ▷ Y') := by
  ext ⟨⟨i, j⟩, ⟨i', j'⟩⟩ ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
  rw [mat_comp_extμ_hom, mat_extμ_hom_comp, mat_whiskerRight, mat_extMap, mat_extMap,
    mat_whiskerRight, mat_whiskerRight]
  change (if ((i', j') : X'.ι × Y'.ι) = (a', b') then mat f i a * mat g j b else 0) =
    (if i' = a' then mat f i a else 0) * (if j' = b' then mat g j b else 0)
  simp only [Prod.mk.injEq]
  by_cases h1 : i' = a' <;> by_cases h2 : j' = b' <;> simp [h1, h2]

theorem extμ_natural_right (X : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (Y : VecG k (mulAbelianCocycles₃.toCocycle ζ'))
    {X₂ : VecG k (mulAbelianCocycles₃.toCocycle ζ)}
    {Y₂ : VecG k (mulAbelianCocycles₃.toCocycle ζ')} (f : X' ⟶ X₂) (g : Y' ⟶ Y₂) :
    extObj ζ ζ' X Y ◁ extMap f g ≫ (extμ ζ ζ' X X₂ Y Y₂).hom =
      (extμ ζ ζ' X X' Y Y').hom ≫ extMap (X ◁ f) (Y ◁ g) := by
  ext ⟨⟨i, j⟩, ⟨i', j'⟩⟩ ⟨⟨a, a'⟩, ⟨b, b'⟩⟩
  rw [mat_comp_extμ_hom, mat_extμ_hom_comp, mat_whiskerLeft, mat_extMap, mat_extMap,
    mat_whiskerLeft, mat_whiskerLeft]
  change (if ((i, j) : X.ι × Y.ι) = (a, b) then mat f i' a' * mat g j' b' else 0) =
    (if i = a then mat f i' a' else 0) * (if j = b then mat g j' b' else 0)
  simp only [Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : j = b <;> simp [h1, h2]

variable (ζ ζ' X X' X'' Y Y' Y'')

theorem ext_associativity :
    (extμ ζ ζ' X X' Y Y').hom ▷ extObj ζ ζ' X'' Y'' ≫ (extμ ζ ζ' (X ⊗ X') X'' (Y ⊗ Y') Y'').hom ≫
        extMap (α_ X X' X'').hom (α_ Y Y' Y'').hom =
      (α_ (extObj ζ ζ' X Y) (extObj ζ ζ' X' Y') (extObj ζ ζ' X'' Y'')).hom ≫
        extObj ζ ζ' X Y ◁ (extμ ζ ζ' X' X'' Y' Y'').hom ≫
          (extμ ζ ζ' X (X' ⊗ X'') Y (Y' ⊗ Y'')).hom := by
  rw [extμ_hom_eq, extμ_hom_eq, extμ_hom_eq, extμ_hom_eq, associator_hom_eq, associator_hom_eq,
    associator_hom_eq, extMap_mono, mono_whiskerRight, whiskerLeft_mono, mono_comp_mono,
    mono_comp_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨⟨x, y⟩, ⟨x', y'⟩⟩, ⟨x'', y''⟩⟩
  simp only [one_mul, mul_one]
  exact (Units.val_mul _ _).symm

theorem ext_left_unitality :
    (λ_ (extObj ζ ζ' X Y)).hom =
      (extε ζ ζ').hom ▷ extObj ζ ζ' X Y ≫ (extμ ζ ζ' (𝟙_ _) X (𝟙_ _) Y).hom ≫
        extMap (λ_ X).hom (λ_ Y).hom := by
  rw [extμ_hom_eq, extε_hom_eq, leftUnitor_hom_eq, leftUnitor_hom_eq, leftUnitor_hom_eq,
    extMap_mono, mono_whiskerRight, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨u, ⟨x, y⟩⟩
  simp only [one_mul]
  rw [← Units.val_mul, ← mul_inv]
  rfl

theorem ext_right_unitality :
    (ρ_ (extObj ζ ζ' X Y)).hom =
      extObj ζ ζ' X Y ◁ (extε ζ ζ').hom ≫ (extμ ζ ζ' X (𝟙_ _) Y (𝟙_ _)).hom ≫
        extMap (ρ_ X).hom (ρ_ Y).hom := by
  rw [extμ_hom_eq, extε_hom_eq, rightUnitor_hom_eq, rightUnitor_hom_eq, rightUnitor_hom_eq,
    extMap_mono, whiskerLeft_mono, mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, y⟩, u⟩
  simp only [one_mul]
  exact (Units.val_mul _ _).symm

/-- The monoidal structure of the external product functor. -/
def externalCoreMonoidal : (external ζ ζ').CoreMonoidal where
  εIso := extε ζ ζ'
  μIso p q := extμ ζ ζ' p.1 q.1 p.2 q.2
  μIso_hom_natural_left f q := extμ_natural_left f.1 f.2 q.1 q.2
  μIso_hom_natural_right p f := extμ_natural_right p.1 p.2 f.1 f.2
  associativity p q r := ext_associativity ζ ζ' p.1 q.1 r.1 p.2 q.2 r.2
  left_unitality p := ext_left_unitality ζ ζ' p.1 p.2
  right_unitality p := ext_right_unitality ζ ζ' p.1 p.2

instance external_monoidal : (external ζ ζ').Monoidal :=
  (externalCoreMonoidal ζ ζ').toMonoidal

theorem μ_external (X X' : VecG k (mulAbelianCocycles₃.toCocycle ζ))
    (Y Y' : VecG k (mulAbelianCocycles₃.toCocycle ζ')) :
    Functor.LaxMonoidal.μ (external ζ ζ') (X, Y) (X', Y') = (extμ ζ ζ' X X' Y Y').hom := rfl

theorem ε_external :
    Functor.LaxMonoidal.ε (external ζ ζ') = (extε ζ ζ').hom := rfl

/-- **The external product functor is braided** for the direct product braiding of
`Vec_G × Vec_H`. -/
theorem isProdBraided_external : IsProdBraided (external ζ ζ') := by
  intro X X' Y Y'
  change (extμ ζ ζ' X X' Y Y').hom ≫ extMap (β_ X X').hom (β_ Y Y').hom =
    (β_ (extObj ζ ζ' X Y) (extObj ζ ζ' X' Y')).hom ≫ (extμ ζ ζ' X' X Y' Y).hom
  rw [extμ_hom_eq, extμ_hom_eq, braiding_hom_eq, braiding_hom_eq, braiding_hom_eq, extMap_mono,
    mono_comp_mono, mono_comp_mono]
  refine mono_congr (fun _ => rfl) ?_
  rintro ⟨⟨x, y⟩, ⟨x', y'⟩⟩
  simp only [one_mul, mul_one]
  exact (Units.val_mul _ _).symm

end Monoidal

section HomBasis

variable {k : Type u} [CommRing k] {G : Type v₁} [Group G] {ω : mulCocycles₃ G kˣ}

/-- The pairs of basis vectors of the same degree: they index the matrix entries of a
morphism that need not vanish. -/
abbrev HomIdx (X Y : VecG k ω) : Type :=
  {p : X.ι × Y.ι // X.deg p.1 = Y.deg p.2}

open Classical in
/-- A morphism is given by its matrix entries at the pairs of basis vectors of the same
degree. -/
noncomputable def homEquivFun (X Y : VecG k ω) : (X ⟶ Y) ≃ₗ[k] (HomIdx X Y → k) where
  toFun f p := mat f p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ := ofMat (Matrix.of fun i j => if h : X.deg i = Y.deg j then φ ⟨(i, j), h⟩ else 0)
    (fun _ _ h => dif_neg h)
  left_inv f := by
    ext i j
    change (if h : X.deg i = Y.deg j then mat f i j else 0) = mat f i j
    split_ifs with h
    · rfl
    · exact (mat_eq_zero f h).symm
  right_inv φ := by
    funext ⟨⟨i, j⟩, h⟩
    exact dif_pos h

/-- The basis of a space of morphisms: the matrices with a single entry `1`, at a pair of
basis vectors of the same degree. -/
noncomputable def homBasis (X Y : VecG k ω) : Module.Basis (HomIdx X Y) k (X ⟶ Y) :=
  Module.Basis.ofEquivFun (homEquivFun X Y)

theorem mat_homBasis (X Y : VecG k ω) (p : HomIdx X Y) (i : X.ι) (j : Y.ι) :
    mat (homBasis X Y p) i j = if (i, j) = p.1 then 1 else 0 := by
  classical
  rw [homBasis, Module.Basis.coe_ofEquivFun]
  change (if h : X.deg i = Y.deg j then (Pi.single p (1 : k) : HomIdx X Y → k) ⟨(i, j), h⟩
    else 0) = _
  by_cases hp : (i, j) = p.1
  · have h : X.deg i = Y.deg j := by
      have := p.2
      rw [← hp] at this
      exact this
    rw [dif_pos h, if_pos hp]
    have : (⟨(i, j), h⟩ : HomIdx X Y) = p := Subtype.ext hp
    rw [this, Pi.single_eq_same]
  · rw [if_neg hp]
    split_ifs with h
    · exact Pi.single_eq_of_ne (fun h' => hp (congrArg Subtype.val h')) _
    · rfl

end HomBasis

section Deligne

variable {k : Type u} [Field k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ)
  (X X' : VecG k (mulAbelianCocycles₃.toCocycle ζ))
  (Y Y' : VecG k (mulAbelianCocycles₃.toCocycle ζ'))

/-- A pair of basis vectors of the same degree of `X ⊠ Y` and `X' ⊠ Y'` is a pair of such
pairs for `X`, `X'` and for `Y`, `Y'`. -/
def homIdxProd : HomIdx X X' × HomIdx Y Y' ≃ HomIdx (extObj ζ ζ' X Y) (extObj ζ ζ' X' Y') where
  toFun q := ⟨((q.1.1.1, q.2.1.1), (q.1.1.2, q.2.1.2)), Prod.ext q.1.2 q.2.2⟩
  invFun r := (⟨(r.1.1.1, r.1.2.1), congrArg Prod.fst r.2⟩,
    ⟨(r.1.1.2, r.1.2.2), congrArg Prod.snd r.2⟩)
  left_inv _ := rfl
  right_inv _ := rfl

variable {X X' Y Y'}

theorem extMap_homBasis (p : HomIdx X X') (q : HomIdx Y Y') :
    extMap (ζ := ζ) (ζ' := ζ') (homBasis X X' p) (homBasis Y Y' q) =
      homBasis (extObj ζ ζ' X Y) (extObj ζ ζ' X' Y') (homIdxProd ζ ζ' X X' Y Y' (p, q)) := by
  apply hom_ext
  rintro ⟨i, j⟩ ⟨i', j'⟩
  rw [mat_extMap, mat_homBasis, mat_homBasis, mat_homBasis]
  obtain ⟨⟨a, a'⟩, hp⟩ := p
  obtain ⟨⟨b, b'⟩, hq⟩ := q
  change (if ((i, i') : X.ι × X'.ι) = (a, a') then (1 : k) else 0) *
      (if ((j, j') : Y.ι × Y'.ι) = (b, b') then 1 else 0) =
    if (((i, j), (i', j')) : (X.ι × Y.ι) × (X'.ι × Y'.ι)) = ((a, b), (a', b')) then 1 else 0
  simp only [Prod.mk.injEq]
  by_cases h1 : i = a <;> by_cases h2 : i' = a' <;> by_cases h3 : j = b <;>
    by_cases h4 : j' = b' <;> simp [h1, h2, h3, h4]

theorem extMap_add_left (f f' : X ⟶ X') (g : Y ⟶ Y') :
    extMap (ζ := ζ) (ζ' := ζ') (f + f') g = extMap f g + extMap f' g := by
  apply hom_ext
  intro p q
  rw [mat_add_apply, mat_extMap, mat_extMap, mat_extMap, mat_add_apply, add_mul]

theorem extMap_add_right (f : X ⟶ X') (g g' : Y ⟶ Y') :
    extMap (ζ := ζ) (ζ' := ζ') f (g + g') = extMap f g + extMap f g' := by
  apply hom_ext
  intro p q
  rw [mat_add_apply, mat_extMap, mat_extMap, mat_extMap, mat_add_apply, mul_add]

theorem extMap_smul_left (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    extMap (ζ := ζ) (ζ' := ζ') (a • f) g = a • extMap f g := by
  apply hom_ext
  intro p q
  rw [mat_smul_apply, mat_extMap, mat_extMap, mat_smul_apply, mul_assoc]

theorem extMap_smul_right (a : k) (f : X ⟶ X') (g : Y ⟶ Y') :
    extMap (ζ := ζ) (ζ' := ζ') f (a • g) = a • extMap f g := by
  apply hom_ext
  intro p q
  rw [mat_smul_apply, mat_extMap, mat_extMap, mat_smul_apply, mul_left_comm]

variable (X X' Y Y')

/-- The external product of morphisms, as a bilinear map. -/
def extBilin : (X ⟶ X') →ₗ[k] (Y ⟶ Y') →ₗ[k] (extObj ζ ζ' X Y ⟶ extObj ζ ζ' X' Y') :=
  LinearMap.mk₂ k (fun f g => extMap f g) (extMap_add_left ζ ζ') (extMap_smul_left ζ ζ')
    (extMap_add_right ζ ζ') (extMap_smul_right ζ ζ')

open TensorProduct in
/-- The external product of morphisms is an isomorphism from the tensor product of the two
spaces of morphisms onto the space of morphisms of the external products. -/
theorem exists_homEquiv_external :
    ∃ e : ((X ⟶ X') ⊗[k] (Y ⟶ Y')) ≃ₗ[k] (extObj ζ ζ' X Y ⟶ extObj ζ ζ' X' Y'),
      ∀ (f : X ⟶ X') (g : Y ⟶ Y'), e (f ⊗ₜ[k] g) = extMap f g := by
  let e := ((homBasis X X').tensorProduct (homBasis Y Y')).equiv
    (homBasis (extObj ζ ζ' X Y) (extObj ζ ζ' X' Y')) (homIdxProd ζ ζ' X X' Y Y')
  have he : e.toLinearMap = TensorProduct.lift (extBilin ζ ζ' X X' Y Y') := by
    refine ((homBasis X X').tensorProduct (homBasis Y Y')).ext fun pq => ?_
    obtain ⟨p, q⟩ := pq
    rw [LinearEquiv.coe_coe, Module.Basis.equiv_apply, Module.Basis.tensorProduct_apply,
      TensorProduct.lift.tmul]
    exact (extMap_homBasis ζ ζ' p q).symm
  refine ⟨e, fun f g => ?_⟩
  have h := LinearMap.congr_fun he (f ⊗ₜ[k] g)
  rw [LinearEquiv.coe_coe, TensorProduct.lift.tmul] at h
  exact h

end Deligne

section Biproduct

open CategoryTheory.Limits

variable {C : Type*} [Category C] [Preadditive C]

/-- A bilimit bicone of a finite family gives one, with the same point, of any family of
objects isomorphic to its members. -/
theorem exists_bicone_of_iso {J : Type} [Fintype J] {F F' : J → C} (b : Bicone F)
    (hb : b.IsBilimit) (φ : ∀ j, F' j ≅ F j) :
    ∃ b' : Bicone F', Nonempty b'.IsBilimit ∧ b'.pt = b.pt := by
  classical
  let b' : Bicone F' :=
    { pt := b.pt
      π := fun j => b.π j ≫ (φ j).inv
      ι := fun j => (φ j).hom ≫ b.ι j
      ι_π := fun j j' => by
        by_cases hj : j = j'
        · subst hj
          rw [dif_pos rfl, eqToHom_refl, Category.assoc, ← Category.assoc (b.ι j), b.ι_π,
            dif_pos rfl, eqToHom_refl, Category.id_comp, Iso.hom_inv_id]
        · rw [dif_neg hj, Category.assoc, ← Category.assoc (b.ι j), b.ι_π, dif_neg hj,
            zero_comp, comp_zero] }
  refine ⟨b', ⟨isBilimitOfTotal b' ?_⟩, rfl⟩
  have ht := IsBilimit.total hb
  simp only [b', Category.assoc]
  rw [← ht]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Iso.inv_hom_id_assoc]

end Biproduct

section Deligne

open CategoryTheory.Limits

variable {k : Type u} [Field k] {G : Type v₁} [CommGroup G] {H : Type v₂} [CommGroup H]
  (ζ : mulAbelianCocycles₃ G kˣ) (ζ' : mulAbelianCocycles₃ H kˣ)

theorem degPreserving_extSingle (g : G) (h : H) :
    Obj.DegPreserving (extObj ζ ζ' (single k _ g) (single k _ h))
      (single k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ')) (g, h))
      (Equiv.prodPUnit PUnit) :=
  fun _ => rfl

/-- The external product of two one-dimensional objects is the one-dimensional object of the
pair of their degrees. -/
def extSingleIso (g : G) (h : H) :
    extObj ζ ζ' (single k _ g) (single k _ h) ≅
      single k (mulAbelianCocycles₃.toCocycle (mulAbelianCocycles₃.prod ζ ζ')) (g, h) :=
  monoIso (Equiv.prodPUnit PUnit) (degPreserving_extSingle ζ ζ' g h) (fun _ => 1)

/-- **The external product is the Deligne product**: over a field, the external product
functor exhibits `Vec_{G × H}` as the Deligne product of `Vec_G` and `Vec_H`. -/
theorem isDeligneProduct_external : IsDeligneProduct k (external ζ ζ') where
  hasFiniteBiproducts := inferInstance
  exists_homEquiv X X' Y Y' := exists_homEquiv_external ζ ζ' X X' Y Y'
  exists_biproduct Z := by
    obtain ⟨n, c, b, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_single Z
    obtain ⟨b', hb', hpt⟩ := exists_bicone_of_iso
      (F' := fun a => (external ζ ζ').obj (single k _ (c a).1, single k _ (c a).2)) b hb
      (fun a => extSingleIso ζ ζ' (c a).1 (c a).2)
    exact ⟨n, fun a => single k _ (c a).1, fun a => single k _ (c a).2, b', hb',
      ⟨eqToIso hpt ≪≫ i.symm⟩⟩

end Deligne

end VecG

end TensorCat
