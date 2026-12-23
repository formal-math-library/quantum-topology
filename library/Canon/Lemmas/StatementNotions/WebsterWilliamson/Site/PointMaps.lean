import Canon.StatementNotions.WebsterWilliamson.Stalk

/-!
# Maps of points of a site

A map of points of a site gives a map of the stalks. It gives maps of the images of the points under
the Frobenius map, and the Frobenius isomorphisms of the stalks commute with them. The maps of the
stalks at geometric points preserve the values at the points.

## Main definitions

* `WebsterWilliamson.QuotientStack.GeometricPoint.mapGerm`: the germ at a geometric point of a map
  from an étale neighbourhood.

## Main results

* `WebsterWilliamson.QuotientStack.GeometricPoint.exists_hom`: a map of schemes gives a map from a
  geometric point to its image.
-/

open CategoryTheory Limits Opposite GrothendieckTopology Point

noncomputable section

namespace WebsterWilliamson.GrothendieckTopology.Point

open ofIsCofiltered

section

variable {C N : Type*} [Category* C] [Category* N] [LocallySmall.{0} C] [InitiallySmall.{0} N]
  [IsCofiltered N] {p : N ⥤ C}

/-- Two elements of a fibre are equal, if and only if they are on a further neighbourhood. -/
theorem fiberMk_eq_iff {U V : N} {X : C} {f : p.obj U ⟶ X} {g : p.obj V ⟶ X} :
    fiberMk.{0} f = fiberMk g ↔ ∃ (W : N) (a : W ⟶ U) (b : W ⟶ V), p.map a ≫ f = p.map b ≫ g := by
  constructor
  · intro h
    obtain ⟨W, a, b, -⟩ := IsCofilteredOrEmpty.cone_objs U V
    obtain ⟨W', c, hc⟩ := exists_of_fiberMk_eq_fiberMk (f₁ := p.map a ≫ f) (f₂ := p.map b ≫ g)
      (by simp [h])
    exact ⟨W', c ≫ a, c ≫ b, by simpa using hc⟩
  · rintro ⟨W, a, b, h⟩
    rw [← fiberMk_map_comp p a f, h, fiberMk_map_comp]

/-- The values on the neighbourhoods give a map from the fibres of a point. -/
theorem exists_fiber_hom {G : C ⥤ Type} (g : ∀ U : N, G.obj (p.obj U))
    (hg : ∀ {U V : N} (f : U ⟶ V), G.map (p.map f) (g U) = g V) :
    ∃ φ : ofIsCofiltered.fiber.{0} p ⟶ G, ∀ U : N, φ.app _ (fiberMk (𝟙 (p.obj U))) = g U := by
  choose U f hf using fun X (x : (ofIsCofiltered.fiber.{0} p).obj X) ↦ fiberMk_jointly_surjective x
  have key {V : N} {X : C} {x : (ofIsCofiltered.fiber.{0} p).obj X} (h : p.obj V ⟶ X)
      (hx : fiberMk h = x) : G.map (f X x) (g (U X x)) = G.map h (g V) := by
    obtain ⟨W, a, b, e⟩ := fiberMk_eq_iff.1 ((hf X x).trans hx.symm)
    rw [← hg a, ← hg b]
    simpa using congr(G.map $e (g W))
  refine ⟨{ app X := ↾fun x ↦ G.map (f X x) (g (U X x)), naturality X Y a := ?_ }, fun V ↦ ?_⟩
  · ext x
    exact (key (f X x ≫ a) ((fiber_map_fiberMk _ (f X x) a).symm.trans
      (congrArg _ (hf X x)))).trans (by simp)
  · exact (key (𝟙 _) rfl).trans (by simp)

end

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {Φ Ψ : Point.{0} J} (π : Φ ⟶ Ψ)

/-- The image of a germ under a map of points. -/
theorem toPresheafFiber_comp_presheafFiber {A : Type*} [Category* A] [HasColimitsOfSize.{0, 0} A]
    (P : Cᵒᵖ ⥤ A) {X : C} (x : Ψ.fiber.obj X) : Ψ.toPresheafFiber X x P ≫ π.presheafFiber.app P =
      Φ.toPresheafFiber X (π.hom.app X x) P := by
  simp

variable {D : Type*} [Category* D] [LocallySmall.{0} D] (F : C ⥤ D) (K : GrothendieckTopology D)
  [F.IsCocontinuous J K]

/-- A map of points gives a map of their images. -/
theorem exists_map_hom (A : Type*) [Category* A] [HasColimitsOfSize.{0, 0} A] :
    ∃ π' : Φ.map F K ⟶ Ψ.map F K, ∀ P : Dᵒᵖ ⥤ A,
      π'.presheafFiber.app P ≫ (Φ.presheafFiberMapObjIso F K P).hom =
        (Ψ.presheafFiberMapObjIso F K P).hom ≫ π.presheafFiber.app (F.op ⋙ P) := by
  let t := CategoryOfElements.map π.hom
  let p := CategoryOfElements.π Φ.fiber ⋙ F
  obtain ⟨φ, hφ⟩ := exists_fiber_hom (p := CategoryOfElements.π Ψ.fiber ⋙ F)
    (G := (Φ.map F K).fiber) (fun U ↦ fiberMk (p := p) (U := t.obj U) (𝟙 (F.obj U.1)))
    fun {U V} f ↦ (fiber_map_fiberMk p (U := t.obj U) _ _).trans
      ((congrArg _ (Category.id_comp _)).trans (fiberMk_map p (t.map f)))
  refine ⟨⟨φ⟩, fun P ↦ Ψ.presheafFiberMap_hom_ext F K fun X x ↦ ?_⟩
  have h₁ : Ψ.toPresheafFiberMap F K P X x ≫ (Hom.presheafFiber ⟨φ⟩).app P =
      Φ.toPresheafFiberMap F K P X (π.hom.app X x) :=
    (toPresheafFiber_comp_presheafFiber (Φ := Φ.map F K) (Ψ := Ψ.map F K) ⟨φ⟩ P _).trans
      (congrArg (fun x ↦ (Φ.map F K).toPresheafFiber (F.obj X) x P) (hφ (Ψ.fiber.elementsMk X x)))
  rw [reassoc_of% h₁, toPresheafFiberMap_presheafFiberMapObjIso_hom,
    toPresheafFiberMap_presheafFiberMapObjIso_hom_assoc, toPresheafFiber_comp_presheafFiber]

theorem sheafFiberMapIso_hom_app [F.IsContinuous J K] {A : Type*} [Category* A]
    [HasColimitsOfSize.{0, 0} A] (P : Sheaf K A) :
    (Φ.sheafFiberMapIso F K A).hom.app P = (Φ.presheafFiberMapObjIso F K P.obj).hom :=
  (congrArg (_ ≫ ·) ((Category.id_comp _).trans ((Category.comp_id _).trans
    (CategoryTheory.Functor.map_id _ _)))).trans (Category.comp_id _)

end WebsterWilliamson.GrothendieckTopology.Point

namespace WebsterWilliamson

open QuotientStack GrothendieckTopology.Point

/-- A map of points gives maps of their images under the powers of the Frobenius map, and the
Frobenius isomorphisms of the stalks commute with them. -/
theorem exists_iterate_frobeniusPoint_hom {k : Type} [Field k] [Fintype k] {S : QuotientStack k}
    {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R] (n : ℕ)
    {P Q : (lisseEtaleTopology S F).Point} (π : P ⟶ Q) :
    ∃ π' : frobeniusPoint^[n] P ⟶ frobeniusPoint^[n] Q, ∀ V : WeilSystem S F R,
      Functor.whiskerLeft V.obj.a π'.sheafFiber ≫ stalkFrobeniusPow V n P =
        stalkFrobeniusPow V n Q ≫ Functor.whiskerLeft V.obj.a π.sheafFiber := by
  induction n generalizing P Q with
  | zero => exact ⟨π, fun V ↦ (Category.comp_id _).trans (Category.id_comp _).symm⟩
  | succ n h =>
    obtain ⟨π₁, h₁⟩ := exists_map_hom π
      (LisseEtale.conj (FiniteField.frobeniusAlgEquivOfAlgebraic k F).symm) (lisseEtaleTopology S F)
      (ModuleCat.{0} R)
    obtain ⟨π', h'⟩ := h (P := frobeniusPoint P) (Q := frobeniusPoint Q) π₁
    refine ⟨π', fun V ↦ ?_⟩
    have h₂ : Functor.whiskerLeft V.obj.a π₁.sheafFiber ≫ stalkFrobenius V P =
        stalkFrobenius V Q ≫ Functor.whiskerLeft V.obj.a π.sheafFiber := by
      ext m : 2
      have e := h₁ (V.obj.a.obj m).obj
      rw [← sheafFiberMapIso_hom_app, ← sheafFiberMapIso_hom_app] at e
      exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc ..).trans
        ((congrArg (_ ≫ ·) (π.presheafFiber.naturality (V.obj.str.app m).hom).symm).trans
          (Category.assoc ..).symm)))
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ _) (h' V)).trans
      ((Category.assoc ..).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc ..).symm)))

namespace QuotientStack.GeometricPoint

open ofIsCofiltered

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F] [IsAlgClosure k F] {P Q : GeometricPoint S F} {X Y : LisseEtale S F}

/-- The germ at a geometric point of a map from an étale neighbourhood. -/
def mapGerm (V : Over P) (g : V.left.scheme ⟶ X) : P.toPoint.fiber.obj X :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  fiberMk (p := Over.forget P ⋙ forget) (U := V) g

theorem exists_mapGerm_eq (y : P.toPoint.fiber.obj X) :
    ∃ (V : Over P) (g : V.left.scheme ⟶ X), mapGerm V g = y :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  fiberMk_jointly_surjective y

theorem mapGerm_eq_iff {V W : Over P} {g : V.left.scheme ⟶ X} {h : W.left.scheme ⟶ X} :
    mapGerm V g = mapGerm W h ↔
      ∃ (V' : Over P) (a : V' ⟶ V) (b : V' ⟶ W), a.left.1 ≫ g = b.left.1 ≫ h :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  fiberMk_eq_iff (p := Over.forget P ⋙ forget)

theorem map_mapGerm (V : Over P) (g : V.left.scheme ⟶ X) (f : X ⟶ Y) :
    P.toPoint.fiber.map f (mapGerm V g) = mapGerm V (g ≫ f) :=
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  fiber_map_fiberMk (Over.forget P ⋙ forget) (U := V) g f

theorem mapGerm_comp {V W : Over P} (a : V ⟶ W) (g : W.left.scheme ⟶ X) :
    mapGerm V (a.left.1 ≫ g) = mapGerm W g :=
  mapGerm_eq_iff.2 ⟨V, 𝟙 V, a, Category.id_comp _⟩

theorem mapGerm_hom_comp (V : Over P) (f : P.scheme ⟶ X) :
    mapGerm V (V.hom.1 ≫ f) = mapGerm (Over.mk (𝟙 P)) f :=
  mapGerm_comp (W := Over.mk (𝟙 P)) (Over.homMk V.hom) f

/-- The germs of two maps to a scheme are equal, if the maps have the same values at the point and
their composites with an étale map have the same germ. -/
theorem mapGerm_eq_of_comp {f : X ⟶ Y} (hf : LisseEtale.IsEtale f) {V W : Over P}
    {g : V.left.scheme ⟶ X} {h : W.left.scheme ⟶ X}
    (e : V.left.value.comp g.algHom = W.left.value.comp h.algHom)
    (w : mapGerm V (g ≫ f) = mapGerm W (h ≫ f)) : mapGerm V g = mapGerm W h := by
  obtain ⟨V', a, b, w⟩ := mapGerm_eq_iff.1 w
  obtain ⟨Q, c, hc⟩ := V'.left.exists_comp_eq (f := a.left.1 ≫ g) (g := b.left.1 ≫ h) hf
    (by simpa using w) (by
      rw [LisseEtale.algHom_comp, LisseEtale.algHom_comp, ← AlgHom.comp_assoc, ← AlgHom.comp_assoc,
        a.left.2.2, b.left.2.2, e])
  exact mapGerm_eq_iff.2 ⟨Over.mk (c ≫ V'.hom), Over.homMk c ≫ a, Over.homMk c ≫ b,
    (Category.assoc ..).trans (hc.trans (Category.assoc ..).symm)⟩

/-- A map of schemes gives a map from a point to its image. -/
theorem exists_hom (f : P.scheme ⟶ Q.scheme) (hf : P.value.comp f.algHom = Q.value) :
    ∃ π : P.toPoint ⟶ Q.toPoint, ∀ W : Over Q, ∃ (V : Over P) (g : V.left.scheme ⟶ W.left.scheme),
      V.hom.1 ≫ f = g ≫ W.hom.1 ∧ π.hom.app _ (mapGerm W (𝟙 _)) = mapGerm V g := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  have h (W : Over Q) : ∃ (V : Over P) (g : V.left.scheme ⟶ W.left.scheme),
      V.hom.1 ≫ f = g ≫ W.hom.1 ∧ V.left.value.comp g.algHom = W.left.value := by
    obtain ⟨V, a, b, h, h'⟩ := P.exists_lift f W.hom.2.1 W.left.prime
      ((congrArg (fun z : _ →ₐ[k] F ↦ (⊥ : PrimeSpectrum F).comap z.toRingHom) hf).trans
        (comap_prime W.hom).symm)
    refine ⟨Over.mk a, b, h, W.left.eq_value ?_ h'⟩
    rw [AlgHom.comp_assoc, b.comp_structureMap]
    exact V.value_comp_structureMap
  choose V g hg hg' using h
  have h (W : Over Q) : mapGerm (V W) (g W ≫ W.hom.1) = mapGerm (Over.mk (𝟙 P)) f :=
    (congrArg (mapGerm (V W)) (hg W).symm).trans (mapGerm_hom_comp ..)
  obtain ⟨φ, hφ⟩ := GrothendieckTopology.Point.exists_fiber_hom
    (p := Over.forget Q ⋙ GeometricPoint.forget) (fun W ↦ mapGerm (V W) (g W))
      fun {W W'} a ↦ (map_mapGerm ..).trans (mapGerm_eq_of_comp W'.hom.2.1
        ((congrArg (AlgHom.comp · a.left.1.algHom) (hg' W)).trans (a.left.2.2.trans (hg' W').symm))
          ((congrArg (mapGerm (V W)) (Category.assoc (g W) a.left.1 W'.hom.1)).trans
            ((congrArg (fun b : W.left ⟶ Q ↦ mapGerm (V W) (g W ≫ b.1)) (Over.w a)).trans
              ((h W).trans (h W').symm))))
  exact ⟨⟨φ⟩, fun W ↦ ⟨V W, g W, hg W, hφ W⟩⟩

/-- The maps of the stalks at geometric points preserve the values at the points. -/
theorem value_comp_eq_of_hom (π : P.toPoint ⟶ Q.toPoint) {W : Over Q} {V : Over P}
    {g : V.left.scheme ⟶ W.left.scheme} (hg : π.hom.app _ (mapGerm W (𝟙 _)) = mapGerm V g) :
    V.left.value.comp g.algHom = W.left.value := by
  refine AlgHom.ext fun a ↦ by_contra fun h ↦ ?_
  let z := V.left.value.comp g.algHom
  let d := a - W.left.scheme.structureMap (z a)
  have hz : z.comp W.left.scheme.structureMap = AlgHom.id k F := by
    rw [AlgHom.comp_assoc, g.comp_structureMap, V.left.value_comp_structureMap]
  obtain ⟨W', b, hb⟩ := W.left.exists_isUnit (d := d) (by
    rw [map_sub]
    exact sub_ne_zero.2 fun h' ↦ h (h'.trans congr($W.left.value_comp_structureMap (z a))).symm)
  let W₁ : Over Q := Over.mk (b ≫ W.hom)
  obtain ⟨V', g', hg'⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm W₁ (𝟙 W'.scheme)))
  have h₁ : mapGerm W₁ b.1 = mapGerm W (𝟙 _) :=
    mapGerm_eq_iff.2 ⟨W₁, 𝟙 W₁, Over.homMk b, (Category.id_comp _).trans (Category.comp_id _).symm⟩
  have h₂ : mapGerm V g = mapGerm V' (g' ≫ b.1) := by
    rw [← hg, ← h₁, ← map_mapGerm, hg', ← NatTrans.naturality_apply, map_mapGerm]
    exact congr(π.hom.app _ (mapGerm W₁ $(Category.id_comp b.1))).symm
  obtain ⟨X, a₁, a₂, h₂⟩ := mapGerm_eq_iff.1 h₂
  have h₃ : z = (X.left.value.comp (a₂.left.1 ≫ g').algHom).comp b.1.algHom := by
    rw [AlgHom.comp_assoc, ← LisseEtale.algHom_comp, Category.assoc, ← h₂, LisseEtale.algHom_comp,
      ← AlgHom.comp_assoc, a₁.left.2.2]
  have h₄ : z d = 0 := by
    rw [map_sub, sub_eq_zero]
    exact congr($hz (z a)).symm
  refine not_isUnit_zero (M₀ := F) ?_
  rw [← h₄, h₃]
  exact hb.map (X.left.value.comp (a₂.left.1 ≫ g').algHom)

/-- The image of an étale neighbourhood under a map between geometric points. -/
theorem hom_app_mapGerm_eq (π : P.toPoint ⟶ Q.toPoint) {W : Over Q} {V : Over P}
    {g : V.left.scheme ⟶ W.left.scheme} (hg : V.left.value.comp g.algHom = W.left.value)
    (h : mapGerm V (X := Q.scheme) (g ≫ W.hom.1) =
      π.hom.app Q.scheme (mapGerm (Over.mk (𝟙 Q)) (𝟙 Q.scheme))) :
    π.hom.app _ (mapGerm W (𝟙 _)) = mapGerm V g := by
  obtain ⟨V', g', hg'⟩ := exists_mapGerm_eq (π.hom.app _ (mapGerm W (𝟙 _)))
  refine hg'.symm.trans (mapGerm_eq_of_comp (Y := Q.scheme) W.hom.2.1
    ((value_comp_eq_of_hom π hg'.symm).trans hg.symm) ?_)
  refine (map_mapGerm V' g' _).symm.trans (.trans ?_ h.symm)
  rw [hg', ← NatTrans.naturality_apply, map_mapGerm, Category.id_comp, ← mapGerm_hom_comp W]
  exact congr(π.hom.app Q.scheme (mapGerm W $(Category.comp_id W.hom.1))).symm

end QuotientStack.GeometricPoint

end WebsterWilliamson
