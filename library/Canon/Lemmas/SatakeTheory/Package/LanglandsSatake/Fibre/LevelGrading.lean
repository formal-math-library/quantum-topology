import Canon.Lemmas.LanglandsSatake.Semisimple.GermDecomposition
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.CohomologyLevel

/-!
# The grading of cohomology at a level

The germ of a class of degree `e` at a level has degree `e` in cohomology.

## Main results

* `LanglandsSatake.cohomologyLevel_mem_cohomologyGrading`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.StableSystemCat
  AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section Precomp

universe t w v u' u'' v'

variable {R : Type w} [CommRing R] {C : ℕ → Type u'} [∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {D : Type u''} [Category.{v'} D]
  {k : Type t} [CommRing k] (H : ∀ n, C n ⥤ ModuleCat.{t} k)
  (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) (G : D ⥤ StableSystemCat R F) (A : D)

/-- The germ of an element of a graded piece at a level lies in the graded piece of the colimit. -/
theorem levelPrecomp_mem_gradingPart {N : ℕ} (hN : StableSystem.start (G.obj A) ≤ N) {ι : Type*}
    (g : ∀ n, (H n).Grading ι)
    (hg : ∀ n (Z : C n) (i : ι) (x : (H n).obj Z),
      x ∈ (g n).part Z i → ((τ n).app Z).hom x ∈ (g (n + 1)).part ((F n).obj Z) i)
    {i : ι} {z : (H N).obj (StableSystem.obj (G.obj A) N)}
    (hz : z ∈ (g N).part (StableSystem.obj (G.obj A) N) i) :
    levelPrecomp (R := R) H τ G A hN z ∈
      ((descendGrading (R := R) H τ g hg).precomp G).part A i :=
  spreadGerm_mem_germsIn hN
    (fun n _ _ y hy => (g (n + 1)).map_mem _ (hg n _ i y hy)) hz

end Precomp

section LevelMap

universe t w v u₁ v' u'

variable {R : Type w} [CommRing R] {C : ℕ → Type u₁} [cC : ∀ n, Category.{v} (C n)]
  [∀ n, Preadditive (C n)] [∀ n, Linear R (C n)] {F : ∀ n, C n ⥤ C (n + 1)}
  [∀ n, (F n).Additive] [∀ n, (F n).Linear R] {k : Type t} [Field k]
  (H : ∀ n, C n ⥤ ModuleCat.{t} k) (τ : ∀ n, H n ⟶ F n ⋙ H (n + 1)) {D : Type u'}
  [Category.{v'} D] (G : D ⥤ StableSystemCat R F) {n : ℕ} {K : D ⥤ ModuleCat.{t} k}
  (hK : K = G ⋙ descend (R := R) H τ) {E : Type u₁} [c : Category.{v} E] (hE : E = C n)
  (hc : HEq c (cC n)) {T : E ⥤ ModuleCat.{t} k} (hT : HEq T (H n)) {A : D} {X : E}
  (hX : HEq X (StableSystem.obj (G.obj A) n))

/-- The same, for functors, gradings and objects in any spelling. -/
theorem levelMap_mem_gradingPart {h : StableSystem.start (G.obj A) ≤ n} {l : T.obj X →ₗ[k] K.obj A}
    (hl : l = levelMap H τ G hK hE hc hT hX h) {ι : Type*} (g : ∀ n, (H n).Grading ι)
    {hg : ∀ n (Z : C n) (i : ι) (x : (H n).obj Z),
      x ∈ (g n).part Z i → ((τ n).app Z).hom x ∈ (g (n + 1)).part ((F n).obj Z) i}
    {gr : K.Grading ι} (hgr : HEq gr ((descendGrading (R := R) H τ g hg).precomp G))
    {gn : T.Grading ι} (hgn : HEq gn (g n)) {i : ι} {z : T.obj X} (hz : z ∈ gn.part X i) :
    l z ∈ gr.part A i := by
  subst hE hK hl
  cases hc
  cases hT
  cases hX
  cases hgr
  cases hgn
  exact levelPrecomp_mem_gradingPart H τ G A h g hg hz

end LevelMap

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- A class of degree `e` from a level is of degree `e`. -/
theorem cohomologyLevel_mem_cohomologyGrading (A : ρ.SatakeCategory P) {N : ℕ}
    (hN : StableSystem.start A.obj ≤ N) (e : ℤ) {z}
    (hz : z ∈ (totalPointPushforwardGrading (ρ.latticeAmbient N k)).part
      (StableSystem.obj A.obj N) e) :
    cohomologyLevel γ A hN z ∈ (ρ.cohomologyGrading P γ).part A e :=
  levelMap_mem_gradingPart (R := k) (F := fun n => pushforwardDModule (ρ.ambientInclusion n k))
    (fun n => totalPointPushforward (ρ.latticeAmbient n k)) (ρ.levelTransition γ)
    (D := ρ.SatakeCategory P) (ρ.IsSatakeSystem P).ι (cohomology_eq_comp P ρ γ)
    (T := totalPointPushforward (ρ.latticeAmbient N k)) (X := StableSystem.obj A.obj N) rfl
    HEq.rfl HEq.rfl HEq.rfl (h := hN) (l := cohomologyLevel γ A hN) rfl
    (fun n => totalPointPushforwardGrading (ρ.latticeAmbient n k)) (gr := ρ.cohomologyGrading P γ)
    HEq.rfl (gn := totalPointPushforwardGrading (ρ.latticeAmbient N k)) HEq.rfl hz

end SatakePackage.LanglandsSatake

end
