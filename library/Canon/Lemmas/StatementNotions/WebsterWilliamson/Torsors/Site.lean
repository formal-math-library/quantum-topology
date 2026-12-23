import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.Trivial

/-!
# The smooth maps from affine schemes to a quotient stack

The objects of the lisse-étale site of a quotient stack are smooth maps to it. Such a map is a
torsor for the group with an equivariant map to the space. It lifts to the space if the torsor is
trivial, and this is so on an étale covering.

## Main definitions

* `WebsterWilliamson.QuotientStack.SmoothScheme S F`: the category of the affine schemes of finite
  type over `F` with a smooth map to the quotient stack.
* `WebsterWilliamson.QuotientStack.LisseEtale.trivialTorsor S F`: the fully faithful inclusion of
  the maps that lift to the space.

## Main results

* `WebsterWilliamson.QuotientStack.LisseEtale.exists_etale_map`: every smooth map lifts to the space
  on an étale covering.
-/

open CategoryTheory TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

variable {k : Type} [Field k]

attribute [local instance] Torsor.mulAction

/-- An affine scheme of finite type over `F` with a smooth map to the quotient stack. -/
structure SmoothScheme (S : QuotientStack k) (F : Type) [Field F] [Algebra k F] where
  /-- The functions on the scheme. -/
  ring : CommAlgCat.{0} k
  /-- The map to the spectrum of `F`. -/
  structureMap : F →ₐ[k] ring
  finiteType : structureMap.toRingHom.FiniteType
  /-- The map to the quotient stack. -/
  torsor : Torsor S ring
  isSmooth : torsor.IsSmooth

namespace SmoothScheme

variable {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]

/-- A morphism of schemes over the quotient stack: a map over `F` and an equivariant map of the
torsors over it that respects the maps to the space. -/
structure Hom (p q : SmoothScheme S F) where
  /-- The map of functions. -/
  algHom : q.ring →ₐ[k] p.ring
  comp_structureMap : algHom.comp q.structureMap = p.structureMap
  /-- The map of the functions on the torsors. -/
  torsorHom : q.torsor.ring →ₐ[k] p.torsor.ring
  torsorHom_comp_base : torsorHom.comp q.torsor.base = p.torsor.base.comp algHom
  smul_comp_torsorHom {D : Type} [CommRing D] [Algebra k D] (g : S.Group D)
    (b : p.torsor.ring →ₐ[k] D) : (g • b).comp torsorHom = g • b.comp torsorHom
  mapPoint_torsorHom : mapPoint torsorHom q.torsor.point = p.torsor.point

instance : Category (SmoothScheme S F) where
  Hom := Hom
  id p :=
    { algHom := .id k _
      comp_structureMap := AlgHom.id_comp _
      torsorHom := .id k _
      torsorHom_comp_base := rfl
      smul_comp_torsorHom _ _ := rfl
      mapPoint_torsorHom := mapPoint_id _ }
  comp {p q r} f g :=
    { algHom := f.algHom.comp g.algHom
      comp_structureMap := by
        rw [AlgHom.comp_assoc, g.comp_structureMap, f.comp_structureMap]
      torsorHom := f.torsorHom.comp g.torsorHom
      torsorHom_comp_base := by
        rw [AlgHom.comp_assoc, g.torsorHom_comp_base, ← AlgHom.comp_assoc, f.torsorHom_comp_base,
          AlgHom.comp_assoc]
      smul_comp_torsorHom a b := by
        rw [← AlgHom.comp_assoc, f.smul_comp_torsorHom, g.smul_comp_torsorHom, AlgHom.comp_assoc]
      mapPoint_torsorHom := by
        rw [mapPoint_comp, g.mapPoint_torsorHom, f.mapPoint_torsorHom] }

variable {p q r : SmoothScheme S F}

/-- A morphism is determined by the map of the torsors. -/
theorem hom_ext {f g : p ⟶ q} (h : f.torsorHom = g.torsorHom) : f = g := by
  obtain ⟨a, _, b, h₁, _, _⟩ := f
  obtain ⟨a', _, b', h₁', _, _⟩ := g
  obtain rfl : b = b' := h
  obtain rfl : a = a' := AlgHom.ext fun x ↦ p.torsor.faithfullyFlat.injective
    congr($(h₁.symm.trans h₁') x)
  rfl

/-- A morphism is étale, if the map of functions is étale. -/
def IsEtale (f : p ⟶ q) : Prop := f.algHom.toRingHom.Etale

theorem IsEtale.id : IsEtale (𝟙 p) :=
  .of_bijective Function.bijective_id

theorem IsEtale.comp {f : p ⟶ q} {g : q ⟶ r} (hf : IsEtale f) (hg : IsEtale g) :
    IsEtale (f ≫ g) :=
  RingHom.Etale.stableUnderComposition _ _ hg hf

end SmoothScheme

section Trivial

variable {S : QuotientStack k} [S.IsAlgebraic] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsSeparable k F]

namespace LisseEtale

/-- An object of the site, with the trivial torsor. -/
def toSmoothScheme (p : LisseEtale S F) : SmoothScheme S F where
  ring := .of k p.ring
  structureMap := p.structureMap
  finiteType := p.finiteType
  torsor := .trivial p.point
  isSmooth := Torsor.isSmooth_trivial_iff.2 p.isSmooth

variable {p q : LisseEtale S F} {u : SmoothScheme S F}

/-- The section of the torsor of `u` that a morphism from an object with a trivial torsor gives. -/
def sectionOf (f : p.toSmoothScheme ⟶ u) : u.torsor.ring →ₐ[k] p.ring :=
  AlgHom.comp (pointsEquiv.symm (AlgHom.id k p.ring, 1)) f.torsorHom

theorem sectionOf_comp_base (f : p.toSmoothScheme ⟶ u) :
    (sectionOf f).comp u.torsor.base = f.algHom := by
  refine (AlgHom.comp_assoc ..).trans ((congrArg _ f.torsorHom_comp_base).trans ?_)
  refine (AlgHom.comp_assoc ..).symm.trans ?_
  exact (congrArg (AlgHom.comp · f.algHom) (congrArg Prod.fst
    (pointsEquiv.apply_symm_apply (AlgHom.id k p.ring, (1 : S.Group p.ring))))).trans
      (AlgHom.id_comp _)

theorem mapPoint_sectionOf (f : p.toSmoothScheme ⟶ u) :
    mapPoint (sectionOf f) u.torsor.point = p.point := by
  refine (mapPoint_comp ..).trans ((congrArg _ f.mapPoint_torsorHom).trans ?_)
  refine (mapPoint_trivialPoint _ _).trans ?_
  rw [Equiv.apply_symm_apply, one_smul, mapPoint_id]

theorem comp_torsorHom {D : Type} [CommRing D] [Algebra k D] (f : p.toSmoothScheme ⟶ u)
    (b : p.ring ⊗[k] groupRing S →ₐ[k] D) :
    AlgHom.comp b f.torsorHom = (pointsEquiv b).2 • (pointsEquiv b).1.comp (sectionOf f) :=
  (congrArg (AlgHom.comp · f.torsorHom) (Torsor.smul_comp_unitSection b).symm).trans
    (f.smul_comp_torsorHom _ _)

theorem sectionOf_injective {f g : p.toSmoothScheme ⟶ u} (h : sectionOf f = sectionOf g) :
    f = g := by
  refine SmoothScheme.hom_ext ?_
  have e := comp_torsorHom f (.id k _)
  rw [h, ← comp_torsorHom g] at e
  exact e

/-- A section of a torsor gives a morphism from the trivial torsor. -/
def ofSection (s : u.torsor.ring →ₐ[k] p.ring)
    (hs : (s.comp u.torsor.base).comp u.structureMap = p.structureMap)
    (hs' : mapPoint s u.torsor.point = p.point) : p.toSmoothScheme ⟶ u where
  algHom := s.comp u.torsor.base
  comp_structureMap := hs
  torsorHom := u.torsor.ofSection s
  torsorHom_comp_base := u.torsor.ofSection_comp_base s
  smul_comp_torsorHom g b := by
    refine (u.torsor.comp_ofSection s _).trans ?_
    refine Eq.trans ?_ (congrArg (g • ·) (u.torsor.comp_ofSection s b).symm)
    rw [← mul_smul]
    exact congr($(congrArg Prod.snd (Torsor.pointsEquiv_smul g b)) •
      $(congrArg Prod.fst (Torsor.pointsEquiv_smul g b)).comp s)
  mapPoint_torsorHom := (u.torsor.mapPoint_ofSection s).trans (congrArg trivialPoint hs')

theorem sectionOf_eq {f : p.toSmoothScheme ⟶ u} {s : u.torsor.ring →ₐ[k] p.ring}
    (h : f.torsorHom = u.torsor.ofSection s) : sectionOf f = s := by
  rw [sectionOf, h]
  refine (u.torsor.comp_ofSection s _).trans ?_
  rw [Equiv.apply_symm_apply, one_smul, AlgHom.id_comp]

theorem sectionOf_comp {h : p.toSmoothScheme ⟶ q.toSmoothScheme} {a : q.ring →ₐ[k] p.ring}
    {g : S.Group p.ring} (e : sectionOf h = pointsEquiv.symm (a, g)) (f : q.toSmoothScheme ⟶ u) :
    sectionOf (h ≫ f) = g • a.comp (sectionOf f) := by
  refine (comp_torsorHom f (sectionOf h)).trans ?_
  have e' : pointsEquiv (A := q.ring) (sectionOf h) = (a, g) :=
    (congrArg pointsEquiv e).trans (pointsEquiv.apply_symm_apply _)
  rw [e']

/-- The section of a trivial torsor that a morphism of the site gives. -/
def Hom.section (f : p ⟶ q) : q.ring ⊗[k] groupRing S →ₐ[k] p.ring :=
  pointsEquiv.symm (f.algHom, f.translation⁻¹)

attribute [local instance] Torsor.trivialAction in
theorem Hom.section_comp {r : LisseEtale S F} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).section = f.translation⁻¹ • f.algHom.comp g.section := by
  refine pointsEquiv.injective ?_
  rw [Torsor.pointsEquiv_smul, Hom.section, Hom.section, comp_pointsEquiv_symm,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply, algHom_comp, translation_comp, mul_inv_rev,
    map_inv]

variable (S F) in
/-- The objects of the site, with the trivial torsors. -/
def trivialTorsor : LisseEtale S F ⥤ SmoothScheme S F where
  obj := toSmoothScheme
  map {p q} f := ofSection (u := q.toSmoothScheme) f.section
    ((congrArg (AlgHom.comp · q.structureMap)
      (congrArg Prod.fst (pointsEquiv.apply_symm_apply (f.algHom, f.translation⁻¹)))).trans
        f.comp_structureMap)
    ((mapPoint_trivialPoint _ _).trans (by
      rw [Hom.section, Equiv.apply_symm_apply, inv_smul_eq_iff, f.translation_smul]))
  map_id p := sectionOf_injective <| (sectionOf_eq rfl).trans <|
    congrArg (fun g ↦ pointsEquiv.symm (AlgHom.id k p.ring, g)) inv_one
  map_comp {p q r} f g := sectionOf_injective <| (sectionOf_eq rfl).trans <| by
    refine (f.section_comp g).trans
      (Eq.trans ?_ (sectionOf_comp (u := r.toSmoothScheme) (sectionOf_eq rfl) _).symm)
    exact congrArg (fun s : r.toSmoothScheme.torsor.ring →ₐ[k] q.ring ↦
      f.translation⁻¹ • f.algHom.comp s) (sectionOf_eq (u := r.toSmoothScheme) rfl).symm

theorem sectionOf_map (f : p ⟶ q) :
    sectionOf (u := q.toSmoothScheme) ((trivialTorsor S F).map f) = f.section :=
  sectionOf_eq rfl

theorem algHom_map (f : p ⟶ q) :
    SmoothScheme.Hom.algHom ((trivialTorsor S F).map f) = f.algHom :=
  congrArg Prod.fst (pointsEquiv.apply_symm_apply (f.algHom, f.translation⁻¹))

theorem isEtale_map_iff (f : p ⟶ q) :
    SmoothScheme.IsEtale ((trivialTorsor S F).map f) ↔ IsEtale f :=
  iff_of_eq (congrArg (fun a : q.ring →ₐ[k] p.ring ↦ a.toRingHom.Etale) (algHom_map f))

instance : (trivialTorsor S F).Faithful where
  map_injective {p q} f g h := by
    have e : f.section = g.section :=
      (sectionOf_map f).symm.trans ((congrArg sectionOf h).trans (sectionOf_map g))
    have e := pointsEquiv.symm.injective e
    exact Hom.ext (congrArg Prod.fst e) (inv_injective (congrArg Prod.snd e))

instance : (trivialTorsor S F).Full where
  map_surjective {p q} f := by
    let s : q.ring ⊗[k] groupRing S →ₐ[k] p.ring := sectionOf f
    have h₁ : (pointsEquiv s).1.comp q.structureMap = p.structureMap :=
      (congrArg (AlgHom.comp · q.structureMap) (sectionOf_comp_base f)).trans f.comp_structureMap
    have h₂ : (pointsEquiv s).2 • mapPoint (pointsEquiv s).1 q.point = p.point :=
      (mapPoint_trivialPoint _ _).symm.trans (mapPoint_sectionOf f)
    refine ⟨.mk (pointsEquiv s).1 h₁ (pointsEquiv s).2⁻¹ (inv_smul_eq_iff.2 h₂.symm),
      sectionOf_injective (u := q.toSmoothScheme) ((sectionOf_map _).trans ?_)⟩
    exact (congrArg (fun g ↦ pointsEquiv.symm ((pointsEquiv s).1, g)) (inv_inv _)).trans
      (pointsEquiv.symm_apply_apply s)

/-- Every object of the site is étale locally one with a trivial torsor. -/
theorem exists_etale_map (u : SmoothScheme S F) : ∃ (p : LisseEtale S F) (f : p.toSmoothScheme ⟶ u),
    SmoothScheme.IsEtale f ∧ f.algHom.toRingHom.FaithfullyFlat := by
  obtain ⟨B, i, s, hi, hi', hs⟩ := u.torsor.exists_etale_section
  have h : i.toRingHom.FiniteType := by
    let := i.toRingHom.toAlgebra
    have : Algebra.Etale u.ring B := hi
    exact RingHom.finiteType_algebraMap.2 inferInstance
  let p : LisseEtale S F := ⟨⟨B, i.comp u.structureMap, mapPoint s u.torsor.point⟩,
    .comp h u.finiteType, u.isSmooth.isSmooth_mapPoint hi hs⟩
  subst hs
  exact ⟨p, ofSection (p := p) s rfl rfl, hi, hi'⟩

end LisseEtale

end Trivial

end WebsterWilliamson.QuotientStack
