import Canon.DerivedGeometry.QuotientPrestack
import Canon.Lemmas.SatakeTheory.RankOne.AffineGroup.Torsor.Trivial

/-!
# The prestack of locally trivial torsors

For an affine group `G = Spec H` over a field the torsors on affine schemes that are trivial
after an étale covering form a prestack in groupoids.  The trivial torsors give a fully faithful
morphism to it from the classifying prestack, and every torsor is in its image étale locally.

## Main definitions

* `DerivedGeometry.LocallyTrivialTorsor k H`, with its category structure.
* `DerivedGeometry.ClassicalPrestack.torsors k H`: the prestack of locally trivial torsors.
* `DerivedGeometry.classifyingToTorsors`: the trivial torsors, from the classifying prestack.

## Main results

* `DerivedGeometry.fullyFaithfulClassifyingFunctor`: it is fully faithful.
* `DerivedGeometry.LocallyTrivialTorsor.exists_hom_classifying`: it is étale locally surjective.
-/

noncomputable section

universe u

open CategoryTheory HopfAlgebra SatakeTheory.RankOne.HopfAlgebra

namespace SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

open SatakeTheory.RankOne _root_.HopfAlgebra.AffineTorsor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- A torsor is *locally trivial* if it acquires a trivialisation along an étale faithfully flat
map of the base. -/
def IsLocallyTrivial {B : Type u} [CommRing B] [Algebra k B] (U : AffineTorsor k H B) : Prop :=
  ∃ (S : Type u) (_ : CommRing S) (_ : Algebra k S) (f : B →ₐ[k] S),
    f.toRingHom.Etale ∧ f.toRingHom.FaithfullyFlat ∧
      ∃ V : AffineTorsor k H S,
        Nonempty (Hom f U V) ∧ Nonempty (Hom (Algebra.ofId k S) (unit k H) V)

variable (k H) in
/-- The trivial torsor over an algebra. -/
abbrev trivial (B : Type u) [CommRing B] [Algebra k B] : AffineTorsor k H B :=
  (unit k H).baseChange (Algebra.ofId k B)

variable (k H) in
/-- The trivialisation of the trivial torsor. -/
abbrev trivialisation (B : Type u) [CommRing B] [Algebra k B] :
    Hom (Algebra.ofId k B) (unit k H) (trivial k H B) :=
  (unit k H).baseChangeHom (Algebra.ofId k B)

variable {B C : Type u} [CommRing B] [Algebra k B] [CommRing C] [Algebra k C]

/-- A map of torsors carries trivialisations to trivialisations. -/
abbrev Hom.mapTrivialisation {χ : B →ₐ[k] C} {U : AffineTorsor k H B} {V : AffineTorsor k H C}
    (e : Hom χ U V) (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    Hom (Algebra.ofId k C) (unit k H) V :=
  e.comp φ fun c ↦ (χ.commutes c).symm

/-- Translation commutes with maps of torsors. -/
theorem Hom.mapTrivialisation_translateLeft {χ : B →ₐ[k] C} {U : AffineTorsor k H B}
    {V : AffineTorsor k H C} (e : Hom χ U V) (g : Points k H B)
    (φ : Hom (Algebra.ofId k B) (unit k H) U) :
    e.mapTrivialisation (translateLeft g φ) =
      translateLeft (pointsMap k H χ g) (e.mapTrivialisation φ) := by
  refine homPoint_injective V ?_
  have h : ∀ ψ : Hom (Algebra.ofId k B) (unit k H) U,
      homPoint (e.mapTrivialisation ψ) = pointsMap k H e.toAlgHom (homPoint ψ) := fun _ ↦ rfl
  rw [h, homPoint_translateLeft, homPoint_translateLeft, h, map_mul, pointsMap_pointsMap_apply,
    pointsMap_pointsMap_apply]
  exact congrArg (· * _) (congrArg (fun f ↦ pointsMap k H f g)
    (AlgHom.ext fun b ↦ e.map_algebraMap b))

/-- A map out of a trivial torsor is determined by the trivialisation it gives. -/
theorem hom_trivial_ext {χ : B →ₐ[k] C} {V : AffineTorsor k H C}
    {e e' : Hom χ (trivial k H B) V}
    (h : e.mapTrivialisation (trivialisation k H B) =
      e'.mapTrivialisation (trivialisation k H B)) : e = e' :=
  (trivialisation k H B).extend_unique (congrArg Hom.toAlgHom h)

/-- Trivialisations over the target of a map of bases are maps out of the trivial torsor. -/
theorem exists_hom_trivial (χ : B →ₐ[k] C) {V : AffineTorsor k H C}
    (ψ : Hom (Algebra.ofId k C) (unit k H) V) :
    ∃ e : Hom χ (trivial k H B) V, e.mapTrivialisation (trivialisation k H B) = ψ :=
  ((trivialisation k H B).existsUnique_extend (χ' := Algebra.ofId k C)
    (fun c ↦ (χ.commutes c).symm) ψ).exists.imp fun _ h ↦ Hom.ext h

/-- A trivial torsor is locally trivial. -/
theorem isLocallyTrivial_trivial (B : Type u) [CommRing B] [Algebra k B] :
    (trivial k H B).IsLocallyTrivial :=
  ⟨B, inferInstance, inferInstance, AlgHom.id k B, RingHom.Etale.of_bijective Function.bijective_id,
    RingHom.FaithfullyFlat.of_bijective Function.bijective_id, trivial k H B,
    ⟨Hom.id _⟩, ⟨trivialisation k H B⟩⟩

/-- The base change of a locally trivial torsor is locally trivial. -/
theorem IsLocallyTrivial.of_hom {χ : B →ₐ[k] C} {U : AffineTorsor k H B}
    (hU : U.IsLocallyTrivial) {U' : AffineTorsor k H C} (e : Hom χ U U') :
    U'.IsLocallyTrivial := by
  obtain ⟨S, _, _, f, hf₁, hf₂, V, ⟨u⟩, ⟨v⟩⟩ := hU
  let _ : Algebra B S := f.toRingHom.toAlgebra
  let _ : Algebra B C := χ.toRingHom.toAlgebra
  have : IsScalarTower k B C := .of_algebraMap_eq fun x ↦ (χ.commutes x).symm
  have : IsScalarTower k B S := .of_algebraMap_eq fun x ↦ (f.commutes x).symm
  have : Algebra.Etale B S := RingHom.etale_algebraMap.mp hf₁
  have : Module.FaithfullyFlat B S := RingHom.faithfullyFlat_algebraMap_iff.mp hf₂
  let j : S →ₐ[k] TensorProduct B C S :=
    (Algebra.TensorProduct.includeRight : S →ₐ[B] TensorProduct B C S).restrictScalars k
  let i : C →ₐ[k] TensorProduct B C S := IsScalarTower.toAlgHom k C _
  have hij : ∀ b, (j.comp f) b = i (χ b) := fun b ↦
    ((Algebra.TensorProduct.includeRight : S →ₐ[B] TensorProduct B C S).commutes b).trans
      (IsScalarTower.algebraMap_apply B C _ b)
  let c := V.baseChangeHom j
  obtain ⟨e', -⟩ := (e.existsUnique_extend (χ := i) (χ' := j.comp f) hij
    (c.comp u fun _ ↦ rfl)).exists
  exact ⟨_, inferInstance, inferInstance, i, RingHom.etale_algebraMap.mpr inferInstance,
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance, _, ⟨e'⟩, ⟨c.mapTrivialisation v⟩⟩

end SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry
open _root_.HopfAlgebra.AffineTorsor SatakeTheory.RankOne.HopfAlgebra.AffineTorsor

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- A locally trivial torsor over some algebra. -/
structure LocallyTrivialTorsor : Type (u + 1) where
  /-- The algebra. -/
  base : CommAlgCat.{u} k
  /-- The torsor. -/
  torsor : AffineTorsor k H base
  /-- It is locally trivial. -/
  isLocallyTrivial : torsor.IsLocallyTrivial

namespace LocallyTrivialTorsor

variable {k H}

/-- A morphism of torsors: a map of algebras and a map of torsors over it. -/
structure Hom (a b : LocallyTrivialTorsor k H) where
  /-- The map of algebras. -/
  base : a.base ⟶ b.base
  /-- The map of torsors. -/
  map : AffineTorsor.Hom base.hom a.torsor b.torsor

/-- Morphisms are equal when their two maps of algebras are. -/
@[ext]
theorem Hom.ext {a b : LocallyTrivialTorsor k H} {f g : Hom a b} (h : f.base = g.base)
    (h' : f.map.toAlgHom = g.map.toAlgHom) : f = g := by
  obtain ⟨fb, fm⟩ := f
  obtain ⟨gb, gm⟩ := g
  dsimp only at h
  subst h
  exact congrArg _ (AffineTorsor.Hom.ext h')

instance category : Category.{u} (LocallyTrivialTorsor k H) where
  Hom := Hom
  id a := ⟨𝟙 a.base, .id a.torsor⟩
  comp f g := ⟨f.base ≫ g.base, g.map.comp f.map fun _ ↦ rfl⟩
  id_comp _ := Hom.ext (Category.id_comp _) (AlgHom.comp_id _)
  comp_id _ := Hom.ext (Category.comp_id _) (AlgHom.id_comp _)
  assoc _ _ _ := Hom.ext (Category.assoc _ _ _) (AlgHom.comp_assoc _ _ _).symm

variable (k H) in
/-- The algebra under a torsor. -/
def forget : LocallyTrivialTorsor k H ⥤ CommAlgCat.{u} k where
  obj a := a.base
  map f := f.base

end LocallyTrivialTorsor

namespace ClassicalPrestack

open _root_.DerivedGeometry.ClassicalPrestack

/-- The prestack of locally trivial torsors under `Spec H`. -/
def torsors : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (LocallyTrivialTorsor.forget k H)
  exists_lift a S f :=
    let b : LocallyTrivialTorsor k H := ⟨S, a.torsor.baseChange f.hom,
      a.isLocallyTrivial.of_hom (a.torsor.baseChangeHom f.hom)⟩
    let φ : a ⟶ b := ⟨f, a.torsor.baseChangeHom f.hom⟩
    ⟨b, φ, IsHomLift.map (LocallyTrivialTorsor.forget k H) φ⟩
  isStronglyCocartesian {a b} φ := isStronglyCocartesian_of_unique _ φ fun {c} g ψ h => by
    obtain ⟨e, he, hu⟩ := φ.map.existsUnique_extend (χ := g.hom) (χ' := ψ.base.hom)
      (fun x ↦ DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom h) x) ψ.map
    refine ⟨⟨g, e⟩, ⟨rfl, LocallyTrivialTorsor.Hom.ext h.symm he⟩, fun χ hχ => ?_⟩
    obtain ⟨rfl, hc⟩ := hχ
    exact LocallyTrivialTorsor.Hom.ext rfl (congrArg AffineTorsor.Hom.toAlgHom
      (hu χ.map (congrArg (fun m : LocallyTrivialTorsor.Hom a c => m.map.toAlgHom) hc)))

end ClassicalPrestack

/-- The map of trivial torsors of a morphism of points of the classifying prestack. -/
def classifyingTrivialMap {a b : ActedFunctor.QuotientPoint
    (ActedFunctor.point (affineGroupFunctor k H))} (f : a ⟶ b) :
    AffineTorsor.Hom f.base.hom (AffineTorsor.trivial k H a.base)
      (AffineTorsor.trivial k H b.base) :=
  (exists_hom_trivial f.base.hom (translateLeft (f.elem : Points k H b.base)⁻¹
    (trivialisation k H b.base))).choose

/-- The trivialisation carried by the map of trivial torsors. -/
theorem classifyingTrivialMap_spec {a b : ActedFunctor.QuotientPoint
    (ActedFunctor.point (affineGroupFunctor k H))} (f : a ⟶ b) :
    (classifyingTrivialMap k H f).mapTrivialisation (trivialisation k H a.base) =
      translateLeft (f.elem : Points k H b.base)⁻¹ (trivialisation k H b.base) :=
  (exists_hom_trivial f.base.hom _).choose_spec

/-- The trivial torsors, as a functor on the points of the classifying prestack. -/
def torsorClassifyingFunctor :
    ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)) ⥤
      LocallyTrivialTorsor k H where
  obj a := ⟨a.base, AffineTorsor.trivial k H a.base, isLocallyTrivial_trivial a.base⟩
  map {a b} f := ⟨f.base, classifyingTrivialMap k H f⟩
  map_id a := by
    refine LocallyTrivialTorsor.Hom.ext rfl (congrArg Hom.toAlgHom (hom_trivial_ext ?_))
    refine (classifyingTrivialMap_spec k H (𝟙 a)).trans ?_
    refine Eq.trans ?_ (Hom.ext (AlgHom.id_comp _).symm)
    show translateLeft (1 : Points k H a.base)⁻¹ _ = _
    rw [inv_one, translateLeft_one]
  map_comp {a b c} f g := by
    refine LocallyTrivialTorsor.Hom.ext rfl (congrArg Hom.toAlgHom (hom_trivial_ext ?_))
    refine (classifyingTrivialMap_spec k H (f ≫ g)).trans ?_
    refine Eq.trans ?_ (Hom.ext (AlgHom.ext fun _ ↦ rfl) :
      (classifyingTrivialMap k H g).mapTrivialisation
        ((classifyingTrivialMap k H f).mapTrivialisation (trivialisation k H a.base)) = _)
    rw [classifyingTrivialMap_spec, Hom.mapTrivialisation_translateLeft,
      classifyingTrivialMap_spec, translateLeft_translateLeft]
    refine congrArg (fun h ↦ translateLeft h (trivialisation k H c.base)) ?_
    exact Eq.symm ((congrArg (· * (g.elem : Points k H c.base)⁻¹)
      (map_inv (pointsMap k H g.base.hom) (f.elem : Points k H b.base))).trans
      (mul_inv_rev _ _).symm)

/-- The trivial torsors, as a morphism from the classifying prestack. -/
def classifyingToTorsors :
    (ClassicalPrestack.classifying (affineGroupFunctor k H)).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.torsors k H).toBasedCategory where
  toFunctor := torsorClassifyingFunctor k H
  w := rfl

/-- The classifying prestack is the full subprestack of trivial torsors. -/
def fullyFaithfulClassifyingFunctor : (torsorClassifyingFunctor k H).FullyFaithful where
  preimage {a b} m :=
    { base := m.base
      elem := ((existsUnique_translateLeft_eq (trivialisation k H b.base)
        (m.map.mapTrivialisation (trivialisation k H a.base))).exists.choose)⁻¹
      act_map := rfl }
  map_preimage {a b} m := by
    refine LocallyTrivialTorsor.Hom.ext rfl (congrArg Hom.toAlgHom (hom_trivial_ext ?_))
    refine (classifyingTrivialMap_spec k H _).trans ?_
    refine (congrArg (fun g ↦ translateLeft g (trivialisation k H b.base)) ?_).trans
      (existsUnique_translateLeft_eq (trivialisation k H b.base)
        (m.map.mapTrivialisation (trivialisation k H a.base))).exists.choose_spec
    exact inv_inv (G := Points k H b.base) _
  preimage_map {a b} f := by
    refine ActedFunctor.QuotientPoint.Hom.ext rfl ?_
    refine (congrArg (·⁻¹) ?_).trans (inv_inv (f.elem : Points k H b.base))
    exact (existsUnique_translateLeft_eq (trivialisation k H b.base) _).unique
      (Classical.choose_spec (existsUnique_translateLeft_eq _ _).exists)
      (classifyingTrivialMap_spec k H f).symm

/-- Every locally trivial torsor maps to a trivial one over an étale covering of its base. -/
theorem LocallyTrivialTorsor.exists_hom_classifying (x : LocallyTrivialTorsor k H) :
    ∃ (a : ActedFunctor.QuotientPoint (ActedFunctor.point (affineGroupFunctor k H)))
      (m : x ⟶ (torsorClassifyingFunctor k H).obj a),
      m.base.hom.toRingHom.Etale ∧ m.base.hom.toRingHom.FaithfullyFlat := by
  obtain ⟨S, _, _, f, hf₁, hf₂, V, ⟨u⟩, ⟨v⟩⟩ := x.isLocallyTrivial
  obtain ⟨e, -⟩ := exists_hom_trivial (AlgHom.id k S) v
  exact ⟨⟨CommAlgCat.of k S, PUnit.unit⟩,
    ⟨CommAlgCat.ofHom f, (e.inv fun _ ↦ rfl).comp u fun _ ↦ rfl⟩, hf₁, hf₂⟩

end SatakeTheory.RankOne.DerivedGeometry
