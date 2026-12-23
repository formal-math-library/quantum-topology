import Canon.Lemmas.LanglandsSatake.StableSystem.DescendIso
import Canon.Lemmas.LanglandsStatement.Satake.ClassCupMap
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.CohomologyLinear

/-!
# The levels carry the cohomology of the Satake category

When the classes of a realisation are fundamental, an object and its member at a level past the
start have the same cohomology. Finiteness and faithfulness of the total pushforwards to the point
on Satake modules therefore pass to the Satake category, semisimple or not.

## Main results

* `LanglandsSatake.isIso_levelTransition`: fundamental classes have invertible Gysin maps.
* `LanglandsSatake.finite_cohomology_of_levels`, `LanglandsSatake.faithful_cohomology_of_levels`.
-/

noncomputable section

universe w u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry
  LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- A natural map of functors to vector spaces followed by a map of objects. -/
def levelStep {R : Type*} [Field R] {C D : Type*} [Category* C] [Category* D]
    {T : C ⥤ ModuleCat.{w} R} {K : D ⥤ ModuleCat.{w} R} {F : C ⥤ D} (t : T ⟶ F ⋙ K) {X : C} {Y : D}
    (i : F.obj X ⟶ Y) : T.obj X →ₗ[R] K.obj Y :=
  (K.map i).hom ∘ₗ (t.app X).hom

section LevelMap

universe t v u₁ v' u'

open CategoryTheory.StableSystemCat

variable {R : Type w} [CommRing R] {C : ℕ → Type u₁} [cC : ∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {k : Type t} [Field k]
  (H : ∀ n, C n ⥤ ModuleCat.{t} k) (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) {D : Type u'}
  [Category.{v'} D] (G : D ⥤ StableSystemCat R F) {n : ℕ} {K : D ⥤ ModuleCat.{t} k}
  (hK : K = G ⋙ descend (R := R) H τ) {E : Type u₁} [c : Category.{v} E] (hE : E = C n)
  (hc : HEq c (cC n)) {T : E ⥤ ModuleCat.{t} k} (hT : HEq T (H n)) {A : D} {X : E}
  (hX : HEq X (StableSystem.obj (G.obj A) n))

/-- The classes that come from level `n`, for functors and objects in any spelling. -/
def levelMap (h : StableSystem.start (G.obj A) ≤ n) : T.obj X →ₗ[k] K.obj A := by
  subst hE hK
  cases hc
  cases hT
  cases hX
  exact levelPrecomp H τ G A h

theorem bijective_levelMap [∀ n, IsIso (τ n)] (h : StableSystem.start (G.obj A) ≤ n) :
    Function.Bijective (levelMap H τ G hK hE hc hT hX h) := by
  subst hE hK
  cases hc
  cases hT
  cases hX
  exact bijective_levelPrecomp H τ G A h

theorem map_levelMap {B : D} {Y : E} (hY : HEq Y (StableSystem.obj (G.obj B) n)) (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies R (G.obj A) (G.obj B)) (hfi : germ f = G.map i)
    (hf : StableSystem.CompatibleFrom (G.obj A) (G.obj B) n f.1)
    {hA : StableSystem.start (G.obj A) ≤ n} {hB : StableSystem.start (G.obj B) ≤ n}
    {l : T.obj X →ₗ[k] K.obj A} (hl : l = levelMap H τ G hK hE hc hT hX hA)
    {l' : T.obj Y →ₗ[k] K.obj B} (hl' : l' = levelMap H τ G hK hE hc hT hY hB)
    {g : X ⟶ Y} (hg : HEq g (f.1 n)) (x : T.obj X) :
    (K.map i).hom (l x) = l' ((T.map g).hom x) := by
  subst hE hK hl hl'
  cases hc
  cases hT
  cases hX
  cases hY
  cases hg
  exact map_levelPrecomp H τ G i f hfi hf hA hB x

omit hE hc hT hX in
/-- The germ of an element is that of its image at the next level. -/
theorem spreadGerm_transition (A : StableSystem F) {m : ℕ} (hm : A.start ≤ m)
    (x : (H m).obj (A.obj m)) :
    spreadGerm H τ A (m := m + 1) (hm.trans (Nat.le_add_right m 1))
      ((transition H τ A m hm).hom x) = spreadGerm H τ A hm x := by
  refine germ_eq_iff.2 ⟨m + 1, fun n hn => ?_⟩
  change spread H τ A (m + 1) _ n = spread H τ A m x n
  induction n, hn using Nat.le_induction with
  | base => rw [spread_self, spread_succ H τ A x le_rfl hm, spread_self]
  | succ n hn ih =>
    rw [spread_succ H τ A _ hn (by omega), spread_succ H τ A x (by omega) (by omega), ih]

/-- The classes from a level are those of their images at the next. -/
theorem levelMap_levelStep {E' : Type u₁} [c' : Category.{v} E'] (hE' : E' = C (n + 1))
    (hc' : HEq c' (cC (n + 1))) {T' : E' ⥤ ModuleCat.{t} k} (hT' : HEq T' (H (n + 1))) {X' : E'}
    (hX' : HEq X' (StableSystem.obj (G.obj A) (n + 1))) {h : StableSystem.start (G.obj A) ≤ n}
    {h' : StableSystem.start (G.obj A) ≤ n + 1} {l : T.obj X →ₗ[k] K.obj A}
    (hl : l = levelMap H τ G hK hE hc hT hX h) {l' : T'.obj X' →ₗ[k] K.obj A}
    (hl' : l' = levelMap H τ G hK hE' hc' hT' hX' h') {Φ : E ⥤ E'} (hΦ : HEq Φ (F n))
    {t : T ⟶ Φ ⋙ T'} (ht : HEq t (τ n)) {i : Φ.obj X ⟶ X'}
    (hi : HEq i (StableSystem.iso (G.obj A) n h).hom) (y : T.obj X) :
    l' (levelStep t i y) = l y := by
  subst hE hE' hK hl hl'
  cases hc
  cases hc'
  cases hT
  cases hT'
  cases hX
  cases hX'
  cases hΦ
  cases ht
  cases hi
  exact spreadGerm_transition H τ (G.obj A) h y

variable {H τ} in
/-- A descended natural map is read at a level. -/
theorem app_hom_levelMap {η : ∀ n, H n ⟶ H n}
    (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    {t : K ⟶ K} (ht : HEq t (Functor.whiskerLeft G (descendMap (R := R) η hη)))
    {h : StableSystem.start (G.obj A) ≤ n} {l : T.obj X →ₗ[k] K.obj A}
    (hl : l = levelMap H τ G hK hE hc hT hX h) {ηn : T ⟶ T} (hηn : HEq ηn (η n)) (x : T.obj X) :
    (t.app A).hom (l x) = l ((ηn.app X).hom x) := by
  subst hE hK hl
  cases hc
  cases hT
  cases hX
  cases hηn
  obtain rfl := eq_of_heq ht
  exact descendMap_spreadGerm (R := R) η hη (G.obj A) h x

end LevelMap

section Iso

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] {g : X ⟶ Y} [PreservesFiniteLimits (pushforwardDModule g)]
  [PreservesFiniteColimits (pushforwardDModule g)]

/-- The total Gysin map of a fundamental class is invertible. -/
theorem isIso_totalGysinMap {c : ℕ}
    {γ : Abelian.Ext (structureModule Y) ((pushforwardDModule g).obj (structureModule X)) c}
    (hγ : IsFundamentalClass γ) : IsIso (totalGysinMap γ) := by
  have : ∀ M, IsIso ((totalGysinMap γ).app M) := fun M => by
    refine (ConcreteCategory.isIso_iff_bijective _).2 ?_
    let e : ∀ i, (pointPushforward X i).obj M ≃ₗ[k]
        (pointPushforward Y i).obj ((pushforwardDModule g).obj M) := fun i =>
      LinearEquiv.ofBijective ((gysinMap γ i).app M).hom (hγ i M)
    exact (DFinsupp.mapRange.linearEquiv e).bijective
  exact NatIso.isIso_of_isIso_app _

end Iso

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- The transition maps of cohomology for fundamental classes are invertible. -/
theorem isIso_levelTransition (n : ℕ) : IsIso (ρ.levelTransition γ n) := by
  rw [ρ.levelTransition_eq γ (hγ n)]
  exact isIso_totalGysinMap (hγ n)

/-- Cohomology is the descent of the total pushforwards to the point. -/
theorem cohomology_eq_comp : ρ.cohomology P γ = (ρ.IsSatakeSystem P).ι ⋙
    StableSystemCat.descend (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ) :=
  rfl

variable {P ρ} in
/-- The classes of an object that come from level `n`. -/
def cohomologyLevel (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n) :
    (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n) →ₗ[k]
      (ρ.cohomology P γ).obj A :=
  levelMap (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι
    (cohomology_eq_comp P ρ γ) (T := totalPointPushforward (ρ.latticeAmbient n k))
    (X := StableSystem.obj A.obj n) rfl HEq.rfl HEq.rfl HEq.rfl hn

include hγ in
/-- The cohomology of an object is that of any level from its start on. -/
theorem bijective_cohomologyLevel (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) : Function.Bijective (cohomologyLevel γ A hn) :=
  haveI := isIso_levelTransition ρ γ hγ
  bijective_levelMap (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι
    (cohomology_eq_comp P ρ γ) (T := totalPointPushforward (ρ.latticeAmbient n k))
    (X := StableSystem.obj A.obj n) rfl HEq.rfl HEq.rfl HEq.rfl hn

include hγ in
/-- **Cohomology is finite dimensional** when it is at the levels. -/
theorem finite_cohomology_of_levels
    (hfin : ∀ n M, ρ.IsSatakeModule P n M →
      _root_.Module.Finite k ((totalPointPushforward (ρ.latticeAmbient n k)).obj M))
    (A : ρ.SatakeCategory P) : _root_.Module.Finite k ((ρ.cohomology P γ).obj A) := by
  obtain ⟨N, hN⟩ := A.property
  let n := max N (StableSystem.start A.obj)
  have : _root_.Module.Finite k ((totalPointPushforward (ρ.latticeAmbient n k)).obj
      (StableSystem.obj A.obj n)) := hfin n _ (hN n (le_max_left _ _))
  exact Module.Finite.of_surjective (cohomologyLevel γ A (n := n) (le_max_right N _))
    (bijective_cohomologyLevel P ρ γ hγ A (n := n) (le_max_right N _)).2

/-- A compatible family acts on the classes from a level by its member there. -/
theorem cohomology_map_cohomologyLevel {A B : ρ.SatakeCategory P} (i : A ⟶ B)
    (f : StableSystem.compatibleFamilies k A.obj B.obj) (hfi : StableSystemCat.germ f = i.hom)
    {n : ℕ} (hf : StableSystem.CompatibleFrom A.obj B.obj n f.1)
    (hA : StableSystem.start A.obj ≤ n) (hB : StableSystem.start B.obj ≤ n) (x) :
    ((ρ.cohomology P γ).map i).hom (cohomologyLevel γ A hA x) =
      cohomologyLevel γ B hB
        (((totalPointPushforward (ρ.latticeAmbient n k)).map (f.1 n)).hom x) :=
  map_levelMap (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι
    (cohomology_eq_comp P ρ γ) (T := totalPointPushforward (ρ.latticeAmbient n k))
    (X := StableSystem.obj A.obj n) rfl HEq.rfl HEq.rfl HEq.rfl (Y := StableSystem.obj B.obj n)
    HEq.rfl i f hfi hf (hA := hA) (hB := hB) (l := cohomologyLevel γ A hA) rfl
    (l' := cohomologyLevel γ B hB) rfl (g := f.1 n) HEq.rfl x

variable {P ρ} in
/-- The classes from a level are those of their images at the next. -/
theorem cohomologyLevel_levelStep (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n) (hn' : StableSystem.start A.obj ≤ n + 1)
    (y : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    cohomologyLevel γ A hn'
        (levelStep (ρ.levelTransition γ n) (StableSystem.iso A.obj n hn).hom y) =
      cohomologyLevel γ A hn y :=
  levelMap_levelStep (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι (cohomology_eq_comp P ρ γ)
    (T := totalPointPushforward (ρ.latticeAmbient n k)) (X := StableSystem.obj A.obj n) rfl
    HEq.rfl HEq.rfl HEq.rfl (T' := totalPointPushforward (ρ.latticeAmbient (n + 1) k))
    (X' := StableSystem.obj A.obj (n + 1)) rfl HEq.rfl HEq.rfl HEq.rfl (h := hn) (h' := hn')
    (l := cohomologyLevel γ A hn) rfl (l' := cohomologyLevel γ A hn') rfl
    (Φ := pushforwardDModule (ρ.ambientInclusion n k)) HEq.rfl (t := ρ.levelTransition γ n) HEq.rfl
    (i := (StableSystem.iso A.obj n hn).hom) HEq.rfl y

variable {P ρ} in
/-- Cup product is read at a level. -/
theorem classCupMap_cohomologyLevel {e : ℕ}
    {cl : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
      (structureModule (ρ.latticeAmbient n k)) e}
    (hc : ρ.CommutesWithCup γ cl) (A : ρ.SatakeCategory P) {n : ℕ}
    (hn : StableSystem.start A.obj ≤ n)
    (x : (totalPointPushforward (ρ.latticeAmbient n k)).obj (StableSystem.obj A.obj n)) :
    ((ρ.classCupMap P hc).app A).hom (cohomologyLevel γ A hn x) =
      cohomologyLevel γ A hn (((pointPushforwardCup (ρ.latticeAmbient n k) (cl n)).app _).hom x) :=
  app_hom_levelMap (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι (cohomology_eq_comp P ρ γ)
    (T := totalPointPushforward (ρ.latticeAmbient n k)) (X := StableSystem.obj A.obj n) rfl
    HEq.rfl HEq.rfl HEq.rfl (η := fun n => pointPushforwardCup (ρ.latticeAmbient n k) (cl n)) hc
    (t := ρ.classCupMap P hc) HEq.rfl (h := hn) (l := cohomologyLevel γ A hn) rfl
    (ηn := pointPushforwardCup (ρ.latticeAmbient n k) (cl n)) HEq.rfl x

include hγ in
/-- **Cohomology is faithful** when it is at the levels. -/
theorem faithful_cohomology_of_levels
    (hfaith : ∀ n M N (f : M ⟶ N), ρ.IsSatakeModule P n M → ρ.IsSatakeModule P n N →
      (totalPointPushforward (ρ.latticeAmbient n k)).map f = 0 → f = 0) :
    (ρ.cohomology P γ).Faithful where
  map_injective {A B} i j hij := by
    have := additive_cohomology ρ P γ
    rw [← sub_eq_zero]
    have h0 : (ρ.cohomology P γ).map (i - j) = 0 := by rw [Functor.map_sub, hij, sub_self]
    generalize i - j = u at h0
    obtain ⟨f, hf⟩ := StableSystemCat.exists_germ_eq u.hom
    obtain ⟨m, hm⟩ := f.2
    obtain ⟨a, ha⟩ := A.property
    obtain ⟨b, hb⟩ := B.property
    refine ObjectProperty.hom_ext _ (hf.symm.trans ?_)
    refine (StableSystem.Hom.mk_eq_mk (g := 0)).2
      ⟨m + a + b + StableSystem.start A.obj + StableSystem.start B.obj, fun n hn => ?_⟩
    refine hfaith n _ _ _ (ha n (by omega)) (hb n (by omega))
      (ModuleCat.hom_ext (LinearMap.ext fun x =>
        (bijective_cohomologyLevel P ρ γ hγ B (n := n) (by omega)).1 ?_))
    rw [← cohomology_map_cohomologyLevel P ρ γ u f hf (fun r hr => hm r (by omega))
      (A := A) (by omega) (by omega) x, h0]
    exact (map_zero _).symm

end SatakePackage.LanglandsSatake

end
