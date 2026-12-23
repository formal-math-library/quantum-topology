import Canon.Lemmas.MainEquivalence.Local.KilledFamilyMaps

/-!
# Maps over an operation, and transports

Let a map over one object of the base and a map over another one form a square with two cocartesian
arrows.  Then the second map is isomorphic to the transport of the first.

## Main results

* `CategoryTheory.Functor.exists_transport_square`: squares in a category over a base.
* `SatakeTheory.exists_fibreTransport_square`: squares in a family of stable infinity-categories.
-/

universe u

open CategoryTheory SSet InfinityCat Simplicial

noncomputable section

namespace CategoryTheory.Functor

variable {𝒳 𝒮 A B : Type*} [Category* 𝒳] [Category* 𝒮] [Category* A] [Category* B] {P : 𝒳 ⥤ 𝒮}
  {R S : 𝒮} {f : R ⟶ S} {ιA : A ⥤ 𝒳} {ιB : B ⥤ 𝒳} {G : A ⥤ B}

/-- Isomorphisms over the identity are isomorphisms of the fibre. -/
theorem IsFibreModel.exists_iso (h : P.IsFibreModel S ιB) {x y : B} (j : ιB.obj x ≅ ιB.obj y)
    (hj : P.IsHomLift (𝟙 S) j.hom) : ∃ i : x ≅ y, ιB.map i.hom = j.hom := by
  obtain ⟨m, hm⟩ := h.exists_map_eq j.hom hj
  obtain ⟨n, hn⟩ := h.exists_map_eq j.inv (IsHomLift.lift_id_inv P S j)
  exact ⟨⟨m, n, h.map_injective (by rw [ιB.map_comp, hm, hn, j.hom_inv_id, ιB.map_id]),
    h.map_injective (by rw [ιB.map_comp, hm, hn, j.inv_hom_id, ιB.map_id])⟩, hm⟩

/-- **Squares over a morphism of the base** are transports. -/
theorem exists_transport_square (hB : P.IsFibreModel S ιB)
    {τ : ∀ y : A, ιA.obj y ⟶ ιB.obj (G.obj y)} (hτ : ∀ y, P.IsStronglyCocartesian f (τ y))
    (hnat : ∀ {y y' : A} (m : y ⟶ y'), ιA.map m ≫ τ y' = τ y ≫ ιB.map (G.map m)) {a a' : A}
    {b b' : B} {m : ιA.obj a ⟶ ιB.obj b} {m' : ιA.obj a' ⟶ ιB.obj b'}
    (hm : P.IsStronglyCocartesian f m) (hm' : P.IsStronglyCocartesian f m') {t : a ⟶ a'}
    {g : b ⟶ b'} (h : ιA.map t ≫ m' = m ≫ ιB.map g) :
    ∃ (i : G.obj a ≅ b) (i' : G.obj a' ≅ b'), G.map t ≫ i'.hom = i.hom ≫ g := by
  have h₁ := hτ a
  have h₂ := hτ a'
  obtain ⟨j, hj, hj'⟩ := exists_iso_of_isStronglyCocartesian (π := P) (f := f) (τ a) m
  obtain ⟨k, hk, hk'⟩ := exists_iso_of_isStronglyCocartesian (π := P) (f := f) (τ a') m'
  obtain ⟨i, hi⟩ := hB.exists_iso j hj
  obtain ⟨i', hi'⟩ := hB.exists_iso k hk
  refine ⟨i, i', hB.map_injective ?_⟩
  have h₃ := hB.isHomLift (G.map t ≫ i'.hom)
  have h₄ := hB.isHomLift (i.hom ≫ g)
  refine IsStronglyCocartesian.ext P f (τ a) (𝟙 S) ?_
  rw [ιB.map_comp, ιB.map_comp, hi, hi', reassoc_of% hj', ← h, ← reassoc_of% (hnat t), hk']

/-- Cocartesian arrows between objects of fibres, for isomorphic objects. -/
theorem isStronglyCocartesian_of_iso {x y : P.Fiber R} {z w : P.Fiber S} (a : x ≅ y) (b : z ≅ w)
    {θ : y.1 ⟶ z.1} (hθ : P.IsStronglyCocartesian f θ) :
    P.IsStronglyCocartesian f (a.hom.1 ≫ θ ≫ b.hom.1) := by
  have := a.hom.2
  have := b.hom.2
  have : IsIso a.hom.1 := inferInstanceAs (IsIso (Fiber.fiberInclusion.map a.hom))
  have : IsIso b.hom.1 := inferInstanceAs (IsIso (Fiber.fiberInclusion.map b.hom))
  have := IsStronglyCocartesian.of_isIso P (𝟙 R) a.hom.1
  have := IsStronglyCocartesian.of_isIso P (𝟙 S) b.hom.1
  have h : P.IsStronglyCocartesian (𝟙 R ≫ f ≫ 𝟙 S) (a.hom.1 ≫ θ ≫ b.hom.1) := inferInstance
  rwa [Category.id_comp, Category.comp_id] at h

end CategoryTheory.Functor

namespace SatakeTheory

variable {O : Type u} [Category.{0} O] {E : SSet.{u}} {q : E ⟶ nerve O} [InnerFibration q]
  (hst : ∀ X : O, IsStableCategory (fibreQCat q X).obj)

/-- **Squares between objects of the fibres** are transports. -/
theorem exists_fibreTransport_square (hq : IsCoCartesianFibration q) {X Y : O} {r : X ⟶ Y}
    {x x' : (indexFunctor q).Fiber X} {z z' : (indexFunctor q).Fiber Y} {θ : x.1 ⟶ z.1}
    {θ' : x'.1 ⟶ z'.1} (hθ : (indexFunctor q).IsStronglyCocartesian r θ)
    (hθ' : (indexFunctor q).IsStronglyCocartesian r θ') {u : x ⟶ x'} {v : z ⟶ z'}
    (e : u.1 ≫ θ' = θ ≫ v.1) :
    ∃ (i : (fibreTransport hq hst r).obj ((hoFiber hst X).inv.obj x) ≅ (hoFiber hst Y).inv.obj z)
      (i' : (fibreTransport hq hst r).obj ((hoFiber hst X).inv.obj x') ≅
        (hoFiber hst Y).inv.obj z'),
      (fibreTransport hq hst r).map ((hoFiber hst X).inv.map u) ≫ i'.hom =
        i.hom ≫ (hoFiber hst Y).inv.map v := by
  let J := hoFiber hst X
  let K := hoFiber hst Y
  let a (x) : J.obj (J.inv.obj x) ≅ x := J.asEquivalence.counitIso.app x
  let b (z) : K.obj (K.inv.obj z) ≅ z := K.asEquivalence.counitIso.app z
  have ha : J.map (J.inv.map u) ≫ (a x').hom = (a x).hom ≫ u :=
    J.asEquivalence.counitIso.hom.naturality u
  have hb : (b z).inv ≫ K.map (K.inv.map v) = v ≫ (b z').inv :=
    (K.asEquivalence.counitIso.inv.naturality v).symm
  have h : (J.map (J.inv.map u)).1 ≫ (a x').hom.1 ≫ θ' ≫ (b z').inv.1 =
      ((a x).hom.1 ≫ θ ≫ (b z).inv.1) ≫ (K.map (K.inv.map v)).1 := by
    have h₁ : (J.map (J.inv.map u)).1 ≫ (a x').hom.1 = (a x).hom.1 ≫ u.1 := congrArg Subtype.val ha
    have h₂ : (b z).inv.1 ≫ (K.map (K.inv.map v)).1 = v.1 ≫ (b z').inv.1 := congrArg Subtype.val hb
    rw [Category.assoc, Category.assoc, h₂, ← reassoc_of% e, reassoc_of% h₁]
  exact Functor.exists_transport_square (isFibreModel_fibreHo (p := q) Y)
    (chosenTransport hq r).isStronglyCocartesian_arrowAt
    (fun m => (chosenTransport hq r).map_comp_arrowAt m)
    (Functor.isStronglyCocartesian_of_iso (a x) (b z).symm hθ)
    (Functor.isStronglyCocartesian_of_iso (a x') (b z').symm hθ') h

end SatakeTheory
