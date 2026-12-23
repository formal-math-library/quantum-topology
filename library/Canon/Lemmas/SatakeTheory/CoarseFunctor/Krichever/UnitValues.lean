import Canon.Lemmas.DerivedGeometry.SmoothDescent.HeartSingleHomology
import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Functors to modules with a unit

Let `V` be a functor from a preadditive category to algebras with a module, additive on the modules,
that sends all maps to identities of algebras.  If its module at an object `O`
is free on an element, a map `O ⟶ K` has a value in the module at `K`, and an endomorphism of `O`
one in the algebra.  The values are linear over the endomorphisms, and transformations and functors
that keep the elements keep the values.

## Main definitions and results

* `DerivedGeometry.RingModule.HasUnit`
* `DerivedGeometry.RingModule.HasUnit.mapValue`, `DerivedGeometry.RingModule.HasUnit.endValue`
* `DerivedGeometry.RingModule.HasUnit.mapValue_comp`: linearity.
* `DerivedGeometry.RingModule.HasUnit.app_mapValue`: transformations.
* `DerivedGeometry.RingModule.HasUnit.eqToHom_mapValue`: functors.
-/

universe u v v' w w'

open CategoryTheory

noncomputable section

namespace DerivedGeometry.RingModule

variable {k : Type u} [CommRing k] {S : Type w} [Category.{v} S] [Preadditive S]

/-- The functor `V` is additive on modules, all maps are identities on the algebras, and the module
at `O` is free on `o`. -/
structure HasUnit (V : S ⥤ RingModule k) {O : S} (o : (V.obj O).module) : Prop where
  map_add {K L : S} (x y : K ⟶ L) (m : (V.obj K).module) :
    (V.map (x + y)).map m = (V.map x).map m + (V.map y).map m
  exists_ring_map {K L : S} (x : K ⟶ L) : ∃ e, (V.map x).ring = eqToHom e
  bijective_smul : Function.Bijective fun r : (V.obj O).ring => r • o

/-- Composites act on the modules by composites. -/
theorem comp_map {M N P : RingModule k} (f : M ⟶ N) (g : N ⟶ P) (m : M.module) :
    (f ≫ g).map m = g.map (f.map m) :=
  rfl

/-- Composites act on the algebras by composites. -/
theorem comp_ring_hom {M N P : RingModule k} (f : M ⟶ N) (g : N ⟶ P) (r : M.ring) :
    (f ≫ g).ring.hom r = g.ring.hom (f.ring.hom r) :=
  rfl

/-- Identities act on the modules as identities. -/
theorem id_map {M : RingModule k} (m : M.module) : Hom.map (𝟙 M) m = m :=
  rfl

/-- Identities act on the algebras as identities. -/
theorem id_ring_hom {M : RingModule k} (r : M.ring) : (Hom.ring (𝟙 M)).hom r = r :=
  rfl

namespace HasUnit

variable {V : S ⥤ RingModule k} {O : S} {o : (V.obj O).module} (h : HasUnit V o)

include h in
/-- All maps between two objects act on the algebras in one way. -/
theorem ring_map {K L : S} (x y : K ⟶ L) : (V.map x).ring = (V.map y).ring := by
  obtain ⟨_, hx⟩ := h.exists_ring_map x
  obtain ⟨_, hy⟩ := h.exists_ring_map y
  rw [hx, hy]

/-- The value of a map out of `O`. -/
def mapValue (K : S) : (O ⟶ K) →+ (V.obj K).module :=
  AddMonoidHom.mk' (fun x => (V.map x).map o) fun x y => h.map_add x y o

theorem mapValue_apply {K : S} (x : O ⟶ K) : h.mapValue K x = (V.map x).map o :=
  rfl

/-- The value of a composite. -/
theorem map_mapValue {K L : S} (x : O ⟶ K) (y : K ⟶ L) :
    (V.map y).map (h.mapValue K x) = h.mapValue L (x ≫ y) := by
  rw [mapValue_apply, mapValue_apply, V.map_comp, comp_map]

include h in
/-- An endomorphism of `O` acts on `o` through an element of the algebra. -/
theorem exists_unitValue :
    ∃ f : End O →+* (V.obj O).ring, ∀ a : O ⟶ O, f a • o = (V.map a).map o := by
  choose f hf using fun a : O ⟶ O => h.bijective_smul.2 ((V.map a).map o)
  dsimp only at hf
  have hb := h.bijective_smul.1
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := ?_, map_zero' := ?_, map_add' := ?_ }, hf⟩
  · refine hb ?_
    dsimp only
    rw [hf, one_smul, End.one_def, V.map_id, id_map]
  · refine fun a b => hb ?_
    dsimp only
    rw [hf, End.mul_def, V.map_comp, comp_map, ← hf b, Hom.map_smul, h.ring_map a (𝟙 O), V.map_id,
      id_ring_hom, ← hf a, smul_smul, mul_comm]
  · refine hb ?_
    dsimp only
    rw [hf, zero_smul]
    exact map_zero (h.mapValue O)
  · refine fun a b => hb ?_
    dsimp only
    rw [hf, add_smul, hf, hf]
    exact h.map_add a b o

/-- The value of an endomorphism of `O`, in the algebra at any object. -/
def endValue (K : S) : End O →+* (V.obj K).ring :=
  (V.map (0 : O ⟶ K)).ring.hom.toRingHom.comp h.exists_unitValue.choose

/-- The value of an endomorphism is an element of the algebra at `O`, moved along any map. -/
theorem exists_endValue_eq (a : End O) :
    ∃ r : (V.obj O).ring, r • o = (V.map a).map o ∧
      ∀ {K : S} (x : O ⟶ K), h.endValue K a = (V.map x).ring.hom r :=
  ⟨_, h.exists_unitValue.choose_spec a, fun x =>
    congrArg (fun f => f.hom (h.exists_unitValue.choose a)) (h.ring_map 0 x)⟩

/-- **The values are linear** over the endomorphisms of `O`. -/
theorem mapValue_comp {K : S} (a : End O) (x : O ⟶ K) :
    h.mapValue K (a ≫ x) = h.endValue K a • h.mapValue K x := by
  obtain ⟨r, hr, hr'⟩ := h.exists_endValue_eq a
  rw [hr' x, mapValue_apply, mapValue_apply, ← Hom.map_smul, hr, V.map_comp, comp_map]

/-- If `O` corepresents the modules, its endomorphisms are the elements of the algebras. -/
theorem bijective_endValue (hO : Function.Bijective (h.mapValue O)) (K : S) :
    Function.Bijective (h.endValue K) := by
  have key : ∀ {K L : S} (r : (V.obj K).ring),
      (V.map (0 : L ⟶ K)).ring.hom ((V.map (0 : K ⟶ L)).ring.hom r) = r := fun {K L} r => by
    rw [← comp_ring_hom, ← V.map_comp, h.ring_map ((0 : K ⟶ L) ≫ 0) (𝟙 K), V.map_id, id_ring_hom]
  refine (Function.bijective_iff_has_inverse.2 ⟨(V.map (0 : K ⟶ O)).ring.hom, key, key⟩).comp
    ((h.bijective_smul.of_comp_iff' _).1 ?_)
  have e : (fun r => r • o) ∘ h.exists_unitValue.choose = h.mapValue O :=
    funext h.exists_unitValue.choose_spec
  rwa [e]

section Along

variable {S' : Type w'} [Category.{v'} S'] [Preadditive S'] {V' : S' ⥤ RingModule k} {O' : S'}
  {o' : (V'.obj O').module} (h' : HasUnit V' o') {P : S ⥤ S'} (hV : V = P ⋙ V')
  (hO : P.obj O = O') (ho : ∀ e : V.obj O = V'.obj O', (eqToHom e).map o = o')

include hV ho

/-- **A functor that keeps the unit** keeps the values of maps. -/
theorem eqToHom_mapValue {K : S} (e : V'.obj (P.obj K) = V.obj K) (x : O ⟶ K) :
    (eqToHom e).map (h'.mapValue (P.obj K) (eqToHom hO.symm ≫ P.map x)) = h.mapValue K x := by
  subst hV hO
  obtain rfl : o = o' := ho rfl
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp]
  rfl

/-- **A functor that keeps the unit** keeps the values of endomorphisms. -/
theorem eqToHom_endValue {K : S} (e : V'.obj (P.obj K) = V.obj K) (a : End O) :
    (eqToHom e).ring.hom
        (h'.endValue (P.obj K) ((eqToHom hO.symm ≫ P.map a) ≫ eqToHom hO)) =
      h.endValue K a := by
  subst hV hO
  obtain rfl : o = o' := ho rfl
  obtain ⟨r, hr, hr'⟩ := h.exists_endValue_eq a
  obtain ⟨s, hs, hs'⟩ := h'.exists_endValue_eq (P.map a)
  obtain rfl : s = r := h'.bijective_smul.1 (hs.trans hr.symm)
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, hr' 0, hs' (P.map 0)]
  rfl

end Along

section Same

variable {W : S ⥤ RingModule k} {p : (W.obj O).module} (hW : HasUnit W p) (τ : V ⟶ W)
  (ho : (τ.app O).map o = p) {K : S}

include ho

/-- **A transformation that keeps the unit** keeps the values of maps. -/
theorem app_mapValue (x : O ⟶ K) : (τ.app K).map (h.mapValue K x) = hW.mapValue K x := by
  rw [mapValue_apply, mapValue_apply, ← ho, ← comp_map, ← comp_map, τ.naturality]

/-- **A transformation that keeps the unit** keeps the values of endomorphisms. -/
theorem app_endValue (a : End O) : (τ.app K).ring.hom (h.endValue K a) = hW.endValue K a := by
  obtain ⟨r, hr, hr'⟩ := h.exists_endValue_eq a
  obtain ⟨s, hs, hs'⟩ := hW.exists_endValue_eq a
  have e : (τ.app O).ring.hom r = s := hW.bijective_smul.1 <| by
    dsimp only
    rw [hs, ← ho, ← Hom.map_smul, hr, ← comp_map, ← comp_map, τ.naturality]
  rw [hr' 0, hs' 0, ← e, ← comp_ring_hom, ← comp_ring_hom, τ.naturality]

end Same

end HasUnit

section TwoVariables

variable {A : Type*} [Category* A] {V W : A ⥤ S ⥤ RingModule k} (hV : V = W) {a b : A} {O : S}
  {o : ((V.obj a).obj O).module}

/-- Equal functors have the same units. -/
theorem HasUnit.of_eq (h : HasUnit (V.obj a) o) :
    HasUnit (W.obj a) ((((eqToHom hV).app a).app O).map o) := by
  subst hV
  exact h

omit [Preadditive S] in
/-- Equal functors of two variables have the same maps. -/
theorem map_eqToHom_app_app (f : a ⟶ b) {o' : ((V.obj b).obj O).module}
    (h : ((V.map f).app O).map o = o') :
    ((W.map f).app O).map ((((eqToHom hV).app a).app O).map o) =
      (((eqToHom hV).app b).app O).map o' := by
  subst hV
  exact h

omit [Preadditive S] in
/-- Equal functors of two variables are corepresented by the same elements. -/
theorem bijective_map_of_eq {K : S}
    (h : Function.Bijective fun x : O ⟶ K => ((V.obj a).map x).map o) :
    Function.Bijective fun x : O ⟶ K =>
      ((W.obj a).map x).map ((((eqToHom hV).app a).app O).map o) := by
  subst hV
  exact h

omit [Preadditive S] in
/-- Equal functors of two variables have the same elements. -/
theorem eqToHom_map_app_app {A' : Type*} [Category* A'] {S' : Type*} [Category* S']
    {V' W' : A' ⥤ S' ⥤ RingModule k} (hV' : V' = W') {a' : A'} {O' : S'}
    {o' : ((V'.obj a').obj O').module}
    (h : ∀ e : (V.obj a).obj O = (V'.obj a').obj O', (eqToHom e).map o = o')
    (e : (W.obj a).obj O = (W'.obj a').obj O') :
    (eqToHom e).map ((((eqToHom hV).app a).app O).map o) =
      (((eqToHom hV').app a').app O').map o' := by
  subst hV hV'
  exact h e

end TwoVariables

end DerivedGeometry.RingModule

end
