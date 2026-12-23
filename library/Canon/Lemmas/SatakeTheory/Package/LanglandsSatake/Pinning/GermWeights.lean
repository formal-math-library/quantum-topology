import Canon.Lemmas.LanglandsStatement.Satake.ClassCupMap

/-!
# Germs in given submodules and the degree of cup product on the Satake category

Germs with representatives in given submodules vanish exactly when these submodules vanish at
arbitrarily high levels, if the transition maps are eventually injective and preserve them; a
natural map which raises the degree at every level raises it on germs. So cup product by the
class of degree `a` raises the degree of cohomology on the Satake category by `a`.

## Main results

* `LanglandsSatake.classCupMap_mem_part`: cup product raises the degree.
-/

noncomputable section

universe t w v u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakePackage.LanglandsSatake

section Germs

open StableSystemCat

variable {C : ℕ → Type v} [∀ n, Category.{w} (C n)]
  [∀ n, Preadditive (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive]
  {k : Type t} [CommRing k] {H : ∀ n, C n ⥤ ModuleCat.{t} k}
  {τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)} {A : StableSystem F}
  {S : ∀ n, Submodule k ((H n).obj (A.obj n))}

/-- A natural map of the descended functors takes germs in given submodules to germs in those
which receive them at every level. -/
theorem descendMap_mem_germsIn {R : Type*} [CommRing R] [∀ n, Linear R (C n)]
    [∀ n, (F n).Linear R] {H' : ∀ n, C n ⥤ ModuleCat.{t} k}
    {τ' : ∀ n, H' n ⟶ F n ⋙ H' (n + 1)} (η : ∀ n, H n ⟶ H' n)
    (hη : ∀ n, η n ≫ τ' n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    {S' : ∀ n, Submodule k ((H' n).obj (A.obj n))}
    (hS : ∀ n, ∀ x ∈ S n, ((η n).app (A.obj n)).hom x ∈ S' n)
    {z : Germ H τ A} (hz : z ∈ germsIn H τ A S) :
    ((descendMap (R := R) η hη).app A).hom z ∈ germsIn H' τ' A S' := by
  obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨m, hy⟩ := mk_mem_germsIn_iff.1 hz
  exact mk_mem_germsIn_iff.2 ⟨m, fun n hn => hS n _ (hy n hn)⟩

/-- A natural map to a composite keeps the degree. -/
def KeepsDegree {C D : Type*} [Category* C] [Category* D] {H : C ⥤ ModuleCat.{t} k} {F : C ⥤ D}
    {H' : D ⥤ ModuleCat.{t} k} (τ : H ⟶ F ⋙ H') (g : H.Grading ℤ) (g' : H'.Grading ℤ) : Prop :=
  ∀ (Y : C) (i : ℤ) (x : H.obj Y), x ∈ g.part Y i → (τ.app Y).hom x ∈ g'.part (F.obj Y) i

/-- A natural map raises the degree by `a`. -/
def RaisesDegree {C : Type*} [Category* C] {H : C ⥤ ModuleCat.{t} k} (η : H ⟶ H) (g : H.Grading ℤ)
    (a : ℤ) : Prop :=
  ∀ (Y : C) (i : ℤ) (x : H.obj Y), x ∈ g.part Y i → (η.app Y).hom x ∈ g.part Y (i + a)

/-- Read on a composite with the descended functor, a natural map which raises the degree by `a`
at every level raises the degree of germs by `a`. -/
theorem raisesDegree_whiskerLeft_descendMap {R : Type*} [CommRing R] [∀ n, Linear R (C n)]
    [∀ n, (F n).Linear R] {D : Type*} [Category* D] (G : D ⥤ StableSystemCat R F)
    {g : ∀ n, (H n).Grading ℤ} (hg : ∀ n, KeepsDegree (τ n) (g n) (g (n + 1)))
    {η : ∀ n, H n ⟶ H n} (hη : ∀ n, η n ≫ τ n = τ n ≫ Functor.whiskerLeft (F n) (η (n + 1)))
    {a : ℤ} (hdeg : ∀ n, RaisesDegree (η n) (g n) a) :
    RaisesDegree (Functor.whiskerLeft G (descendMap (R := R) η hη))
      ((descendGrading (R := R) H τ g fun n => hg n).precomp G) a :=
  fun _ e _ hz => descendMap_mem_germsIn (R := R) η hη (fun n y hy => hdeg n _ e y hy) hz

end Germs

section Cup

open LanglandsStatement LanglandsStatement.MatrixRealisation

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

attribute [local instance] smooth_latticeAmbient isProper_latticeAmbient SheafOfModules.hasExt

/-- The map of sums given by maps raising the index by `a` takes the part of degree `e` to that of
degree `e + a`. -/
theorem integerSumShift_mem_part {R : Type t} [CommRing R] {C : Type v} [Category.{w} C]
    {F : ℤ → C ⥤ ModuleCat.{t} R} (a : ℤ) (η : ∀ e, F e ⟶ F (e + a)) {M : C} {e : ℤ}
    {x : (Functor.integerSum F).obj M} (hx : x ∈ (Functor.integerSumGrading F).part M e) :
    ((Functor.integerSumShift a η).app M).hom x ∈ (Functor.integerSumGrading F).part M (e + a) := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨((η e).app M).hom y, (Functor.integerSumShiftApp_lof a η M e y).symm⟩

omit [IsAlgClosed k] in
/-- Cup product by a class of degree `a` takes the part of degree `e` to that of degree `e + a`. -/
theorem pointPushforwardCup_mem_part {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] {a : ℕ}
    (c : Abelian.Ext (structureModule Z) (structureModule Z) a)
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)} {e : ℤ}
    {x : (totalPointPushforward Z).obj M} (hx : x ∈ (totalPointPushforwardGrading Z).part M e) :
    ((pointPushforwardCup Z c).app M).hom x ∈
      (totalPointPushforwardGrading Z).part M (e + a) := by
  exact integerSumShift_mem_part (F := pointPushforward Z) (a : ℤ) _ hx

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)} {a : ℕ}
  {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) a}

variable (γ) in
/-- The transitions between the levels keep the degree. -/
theorem keepsDegree_levelTransition (n : ℕ) :
    KeepsDegree (ρ.levelTransition γ n) (totalPointPushforwardGrading (ρ.latticeAmbient n k))
      (totalPointPushforwardGrading (ρ.latticeAmbient (n + 1) k)) :=
  ρ.levelTransition_mem_part γ n

/-- Cup product by classes of degree `a` raises the degree of cohomology on the Satake category
by `a`. -/
theorem classCupMap_mem_part (hc : ρ.CommutesWithCup γ c) (A : ρ.SatakeCategory P) (e : ℤ)
    (x : (ρ.cohomology P γ).obj A) (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) :
    ((ρ.classCupMap P hc).app A).hom x ∈ (ρ.cohomologyGrading P γ).part A (e + a) :=
  have h : RaisesDegree (ρ.classCupMap P hc) (ρ.cohomologyGrading P γ) a :=
    raisesDegree_whiskerLeft_descendMap (R := k)
      (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
      (H := fun n => totalPointPushforward (ρ.latticeAmbient n k)) (τ := ρ.levelTransition γ)
      (ρ.IsSatakeSystem P).ι (g := fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k))
      (keepsDegree_levelTransition ρ γ)
      (η := fun n => pointPushforwardCup (ρ.latticeAmbient n k) (c n)) hc
      fun n _ _ _ => pointPushforwardCup_mem_part (c n)
  h A e x hx

end Cup

end SatakePackage.LanglandsSatake

end
