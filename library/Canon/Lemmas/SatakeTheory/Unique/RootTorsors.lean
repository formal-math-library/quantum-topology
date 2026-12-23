import Canon.Lemmas.SatakeTheory.Unique.CharacterPoints
import Canon.Lemmas.SatakeTheory.Unique.RestrictedTorsors

/-!
# Torsors of a product of cyclic groups from torsors of the multiplicative group

A diagram of trivial torsors is a cocycle of group elements.  Let powers of diagrams of trivial
torsors of the multiplicative group be trivial by sections that have roots.  Then the diagrams come
from one diagram of trivial torsors of the group whose characters are the product of the cyclic
groups of these orders.

## Main definitions

* `SatakeTheory.cocycleTorsors`: the diagram of torsors of a cocycle.

## Main results

* `SatakeTheory.exists_rootTorsors`: the diagram of torsors of a product of cyclic groups.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory

section Cocycle

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {I : Type (u + 1)}
  [Category.{u} I] (D : I ⥤ CommAlgCat.{u} k)

/-- The trivial torsors with the elements of a cocycle as maps. -/
def cocycleTorsors (x : ∀ ⦃a b : I⦄, (a ⟶ b) → (affineGroupFunctor k H).obj (D.obj b))
    (h₁ : ∀ a, x (𝟙 a) = 1) (h₂ : ∀ ⦃a b c : I⦄ (f : a ⟶ b) (g : b ⟶ c),
      x (f ≫ g) = x g * (affineGroupFunctor k H).map (D.map g) (x f)) : I ⥤ TrivialTorsors k H where
  obj a := Translation.torsor (D.obj a)
  map f := ⟨D.map f, x f, rfl⟩
  map_id a := ActedFunctor.QuotientPoint.Hom.ext (D.map_id a) (h₁ a)
  map_comp f g := ActedFunctor.QuotientPoint.Hom.ext (D.map_comp f g) (h₂ f g)

variable {D}

/-- Every diagram of trivial torsors is that of a cocycle. -/
theorem exists_eq_cocycleTorsors {c : I ⥤ TrivialTorsors k H}
    (hc : c ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k H)).p = D) :
    ∃ (x : ∀ ⦃a b : I⦄, (a ⟶ b) → (affineGroupFunctor k H).obj (D.obj b)) (h₁ : _) (h₂ : _),
      c = cocycleTorsors D x h₁ h₂ := by
  subst hc
  refine ⟨fun _ _ f => (c.map f).elem, fun a => ?_, fun _ _ _ f g => ?_, rfl⟩
  · exact congrArg ActedFunctor.QuotientPoint.Hom.elem (c.map_id a)
  · exact congrArg ActedFunctor.QuotientPoint.Hom.elem (c.map_comp f g)

variable {x y : ∀ ⦃a b : I⦄, (a ⟶ b) → (affineGroupFunctor k H).obj (D.obj b)}
  {h₁ : ∀ a, x (𝟙 a) = 1} {h₂ : ∀ ⦃a b c : I⦄ (f : a ⟶ b) (g : b ⟶ c),
    x (f ≫ g) = x g * (affineGroupFunctor k H).map (D.map g) (x f)}
  {h₁' : ∀ a, y (𝟙 a) = 1} {h₂' : ∀ ⦃a b c : I⦄ (f : a ⟶ b) (g : b ⟶ c),
    y (f ≫ g) = y g * (affineGroupFunctor k H).map (D.map g) (y f)}

/-- The elements of a transformation of diagrams of torsors. -/
def componentElem (α : cocycleTorsors D x h₁ h₂ ⟶ cocycleTorsors D y h₁' h₂') (a : I) :
    (affineGroupFunctor k H).obj (D.obj a) :=
  (α.app a).elem

/-- The elements of a transformation over the identities relate the cocycles. -/
theorem componentElem_mul (α : cocycleTorsors D x h₁ h₂ ⟶ cocycleTorsors D y h₁' h₂')
    (hα : ∀ a, (α.app a).base = 𝟙 (D.obj a)) {a b : I} (f : a ⟶ b) :
    componentElem α b * x f =
      y f * (affineGroupFunctor k H).map (D.map f) (componentElem α a) := by
  have e : (affineGroupFunctor k H).map (α.app b).base (x f) = x f :=
    congrArg (fun t : D.obj b ⟶ D.obj b => (affineGroupFunctor k H).map t (x f)) (hα b)
  exact (congrArg (componentElem α b * ·) e).symm.trans
    (congrArg ActedFunctor.QuotientPoint.Hom.elem (α.naturality f))

end Cocycle

section Roots

variable {k : Type u} [Field k] {I : Type (u + 1)} [Category.{u} I] {D : I ⥤ CommAlgCat.{u} k}
  {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}

variable (k) in
/-- The homomorphism of diagonalisable groups of a homomorphism of characters, on functions. -/
abbrev charactersHom {X Y : Type} [AddCommGroup X] [AddCommGroup Y] (φ : X →+ Y) :
    AddMonoidAlgebra k X →ₐc[k] AddMonoidAlgebra k Y :=
  AddMonoidAlgebra.mapDomainBialgHom k φ

/-- A point of the multiplicative group is its value. -/
theorem characterValue_one_injective {R : CommAlgCat.{u} k} :
    Function.Injective (characterValue (1 : ℤ) R) := fun _ _ h =>
  characterHom_injective (AddMonoidHom.ext_int (congrArg Additive.ofMul h))

/-- Every unit is the value of a point of the multiplicative group. -/
theorem exists_characterValue_one {R : CommAlgCat.{u} k} (v : Rˣ) :
    ∃ g, characterValue (1 : ℤ) R g = v := by
  obtain ⟨g, hg⟩ := characterHom_surjective (zmultiplesHom (Additive Rˣ) (.ofMul v))
  exact ⟨g, (congrArg Additive.toMul (DFunLike.congr_fun hg (1 : ℤ))).trans (zpow_one v)⟩

/-- The value at a multiple of a character. -/
theorem characterValue_nsmul {X : Type} [AddCommGroup X] (m : ℕ) (χ : X) {R : CommAlgCat.{u} k}
    (g : (affineGroupFunctor k (AddMonoidAlgebra k X)).obj R) :
    characterValue (m • χ) R g = characterValue χ R g ^ m :=
  congrArg Additive.toMul (map_nsmul (characterHom g) m χ)

/-- **Diagrams of torsors of the multiplicative group with roots of trivialisations of powers come
from one diagram of torsors** of the group whose characters are the product of the cyclic groups of
these orders. -/
theorem exists_rootTorsors {c : ι → I ⥤ TrivialTorsors k (AddMonoidAlgebra k ℤ)}
    (hc : ∀ i, c i ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k _)).p = D)
    (α : ∀ i, c i ⋙ torsorsAlong (charactersHom k (n i • AddMonoidHom.id ℤ)) ⟶
      c i ⋙ torsorsAlong (charactersHom k (0 : ℤ →+ ℤ)))
    (hα : ∀ i a, ((α i).app a).base = 𝟙 ((c i).obj a).base)
    (hr : ∀ i a, ∃ r : ((c i).obj a).baseˣ, r ^ n i = characterValue (1 : ℤ) _ ((α i).app a).elem) :
    ∃ c' : I ⥤ TrivialTorsors k (AddMonoidAlgebra k (∀ i, ZMod (n i))),
      c' ⋙ (ClassicalPrestack.classifying (affineGroupFunctor k _)).p = D ∧
        ∀ i, ∃ (γ : c' ⋙ torsorsAlong (charactersHom k (zmultiplesHom _ (Pi.single i 1))) ⟶ c i)
          (h : _), Functor.whiskerRight γ
            (ClassicalPrestack.classifying (affineGroupFunctor k _)).p = eqToHom h := by
  choose x h₁ h₂ e using fun i => exists_eq_cocycleTorsors (hc i)
  obtain rfl : c = fun i => cocycleTorsors D (x i) (h₁ i) (h₂ i) := funext e
  choose r' hr' using hr
  let G := affineGroupFunctor k (AddMonoidAlgebra k ℤ)
  let r : ∀ i a, (D.obj a)ˣ := r'
  have hr : ∀ i a, r i a ^ n i = characterValue (1 : ℤ) (D.obj a) ((α i).app a).elem := hr'
  let m : ∀ ⦃a b : I⦄, (a ⟶ b) → ((D.obj a)ˣ →* (D.obj b)ˣ) := fun _ _ f =>
    Units.map (D.map f).hom.toRingHom.toMonoidHom
  have hm₁ : ∀ a v, m (𝟙 a) v = v := fun a v => Units.ext (by simp [m])
  have hm₂ : ∀ {a b c : I} (f : a ⟶ b) (g : b ⟶ c) v, m (f ≫ g) v = m g (m f v) := fun f g v =>
    Units.ext (by simp [m])
  let u : ∀ i ⦃a b : I⦄, (a ⟶ b) → (D.obj b)ˣ := fun i _ _ f => characterValue (1 : ℤ) _ (x i f)
  have hu₁ : ∀ i a, u i (𝟙 a) = 1 := fun i a => by simp only [u]; rw [h₁, map_one]
  have hu₂ : ∀ i {a b c : I} (f : a ⟶ b) (g : b ⟶ c), u i (f ≫ g) = u i g * m g (u i f) :=
    fun i _ _ _ f g => by simp only [u]; rw [h₂, map_mul, characterValue_map]
  have hβ : ∀ i {a b : I} (f : a ⟶ b), r i b ^ n i * u i f ^ n i = m f (r i a) ^ n i := by
    intro i a b f
    let P := fun φ : ℤ →+ ℤ =>
      cocycleTorsors D (x i) (h₁ i) (h₂ i) ⋙ torsorsAlong (charactersHom k φ)
    have hP₁ := fun φ a => congrArg ActedFunctor.QuotientPoint.Hom.elem ((P φ).map_id a)
    have hP₂ := fun φ (a b c : I) (f : a ⟶ b) (g : b ⟶ c) =>
      congrArg ActedFunctor.QuotientPoint.Hom.elem ((P φ).map_comp f g)
    have h := congrArg (characterValue (1 : ℤ) (D.obj b)) (componentElem_mul
      (x := fun _ _ f => pointsPrecomp (charactersHom k (n i • AddMonoidHom.id ℤ)) _ (x i f))
      (y := fun _ _ f => pointsPrecomp (charactersHom k (0 : ℤ →+ ℤ)) _ (x i f))
      (h₁ := hP₁ _) (h₂ := hP₂ _) (h₁' := hP₁ _) (h₂' := hP₂ _) (α i) (hα i) f)
    have hl : characterValue (1 : ℤ) (D.obj b)
        (pointsPrecomp (charactersHom k (n i • AddMonoidHom.id ℤ)) _ (x i f)) = u i f ^ n i :=
      (characterValue_pointsPrecomp (n i • AddMonoidHom.id ℤ) 1 _ (x i f)).trans
        (characterValue_nsmul (n i) (1 : ℤ) (x i f))
    have hz : characterValue (1 : ℤ) (D.obj b)
        (pointsPrecomp (charactersHom k (0 : ℤ →+ ℤ)) _ (x i f)) = 1 :=
      (characterValue_pointsPrecomp 0 1 _ (x i f)).trans
        (congrArg Additive.toMul (map_zero (characterHom (x i f))))
    refine (congrArg₂ (· * ·) (hr i b) hl.symm).trans ((map_mul _ _ _).symm.trans (h.trans
      ((map_mul _ _ _).trans ((congrArg₂ (· * ·) hz (characterValue_map _ _ _)).trans
        ((one_mul _).trans ?_)))))
    exact (congrArg (m f) (hr i a)).symm.trans (map_pow _ _ _)
  -- the units of finite order
  let v : ∀ i ⦃a b : I⦄, (a ⟶ b) → (D.obj b)ˣ := fun i a b f => r i b * u i f * (m f (r i a))⁻¹
  have hv : ∀ i {a b : I} (f : a ⟶ b), v i f ^ n i = 1 := fun i a b f => by
    simp only [v]
    rw [mul_pow, mul_pow, hβ, inv_pow, mul_inv_cancel]
  have hv₁ : ∀ i a, v i (𝟙 a) = 1 := fun i a => by
    simp only [v]
    rw [hu₁, hm₁, mul_one, mul_inv_cancel]
  have hv₂ : ∀ i {a b c : I} (f : a ⟶ b) (g : b ⟶ c), v i (f ≫ g) = v i g * m g (v i f) :=
    fun i a b c f g => by
      simp only [v]
      rw [hu₂, hm₂, map_mul, map_mul, map_inv]
      group
  have hy : ∀ {a b : I} (f : a ⟶ b), ∃ y : (affineGroupFunctor k
      (AddMonoidAlgebra k (∀ i, ZMod (n i)))).obj (D.obj b),
        ∀ i, characterValue (Pi.single i 1) (D.obj b) y = v i f := fun {a b} f => by
    obtain ⟨F, hF⟩ := exists_hom_piZMod (n := n) (v := fun i => Additive.ofMul (v i f))
      fun i => congrArg Additive.ofMul (hv i f)
    obtain ⟨y, hy⟩ := characterHom_surjective F
    exact ⟨y, fun i => congrArg Additive.toMul ((DFunLike.congr_fun hy _).trans (hF i))⟩
  choose y hy using @hy
  have hext : ∀ {R : CommAlgCat.{u} k} {z z' : (affineGroupFunctor k
      (AddMonoidAlgebra k (∀ i, ZMod (n i)))).obj R}, (∀ i, characterValue (Pi.single i 1) R z =
        characterValue (Pi.single i 1) R z') → z = z' := fun h =>
    characterHom_injective (hom_ext_piZMod fun i => congrArg Additive.ofMul (h i))
  let c' := cocycleTorsors D (fun _ _ f => y f)
    (fun a => hext fun i => (hy _ i).trans ((hv₁ i a).trans (map_one _).symm))
    fun _ _ _ f g => hext fun i => (hy _ i).trans ((hv₂ i f g).trans
      ((congrArg₂ (· * ·) (hy g i).symm ((congrArg (m g) (hy f i)).symm.trans
        (characterValue_map _ _ _).symm)).trans (map_mul _ _ _).symm))
  choose s hs using fun i a => exists_characterValue_one (k := k) (r i a)⁻¹
  refine ⟨c', rfl, fun i => ⟨⟨fun a => ⟨𝟙 (D.obj a), s i a, rfl⟩, fun a b f => ?_⟩, rfl, rfl⟩⟩
  refine ActedFunctor.QuotientPoint.Hom.ext ?_ (characterValue_one_injective ?_)
  · exact (Category.comp_id (D.map f)).trans (Category.id_comp (D.map f)).symm
  · have h₁ : characterValue (1 : ℤ) (D.obj b) (pointsPrecomp (charactersHom k
        (zmultiplesHom _ (Pi.single i 1))) _ (y f)) = v i f :=
      (characterValue_pointsPrecomp _ 1 _ (y f)).trans ((congrArg
        (fun χ => characterValue χ (D.obj b) (y f)) (one_zsmul _)).trans (hy f i))
    have h₂ : characterValue (1 : ℤ) (D.obj b) (G.map (D.map f) (s i a)) = (m f (r i a))⁻¹ :=
      (characterValue_map _ _ _).trans ((congrArg (m f) (hs i a)).trans (map_inv _ _))
    refine (map_mul (characterValue (1 : ℤ) (D.obj b)) (s i b) _).trans (Eq.trans ?_
      (map_mul (characterValue (1 : ℤ) (D.obj b)) (x i f) _).symm)
    refine (congrArg₂ (· * ·) (hs i b) h₁).trans (Eq.trans ?_ (congrArg (u i f * ·) h₂.symm))
    simp only [v]
    group

end Roots

end SatakeTheory

end
