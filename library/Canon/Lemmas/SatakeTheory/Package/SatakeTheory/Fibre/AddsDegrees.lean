import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomDegrees
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.AddsDegreesOfParts
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.SystemDegrees

/-!
# The products on cohomology add degrees at the windows of graphs

In the system of smooth spaces the classes of a family spelling, from some gap between the levels
on, the even part of a universal pairing lie on the parts of the compositions of graphs of one
codimension, the bottom classes keep
degrees and products add them, so every monoidal structure on cohomology with the formula of the
pairing adds degrees.

## Main results

* `SatakeTheory.familyAddsDegrees_systemBottom`
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake

namespace SatakePackage.SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [CharZero k]

omit [CharZero k] in
/-- Classes graded by codimension do not depend on the spelling of the source. -/
private theorem mem_codimensionClasses_of_heq {Y Y' Z : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] [Smooth Y'.hom] (eY : Y = Y') {g : Y ⟶ Z} {g' : Y' ⟶ Z} (hg : HEq g g') {δ : ℕ}
    {M : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {N' : SheafOfModules.{u} (differentialOperatorSheaf Y')} (hN : HEq N N')
    {z : ∀ n, Abelian.Ext ((transferBimodule g).sheafTensorOnSheaves.obj M) N n}
    {z' : ∀ n, Abelian.Ext ((transferBimodule g').sheafTensorOnSheaves.obj M) N' n}
    (hz : HEq z z') (h : z' ∈ codimensionClasses g' δ M N') :
    z ∈ codimensionClasses g δ M N := by
  subst eY
  obtain rfl := eq_of_heq hg
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hz
  exact h

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))

/-- The bottom classes in any spelling of the window keep degrees. -/
private theorem bottomClassesOn_mem_degreeClasses {Y : Over (Spec (CommRingCat.of k))}
    [Smooth Y.hom] {b : ℕ} (hY : Y = graphAmbient ρ 0 b) {A : ρ.SatakeCategory P}
    {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))} (hZ : HEq Z Z₀)
    (hM : HEq M ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)))
    (κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))
    {e : ℤ} {x : (ρ.cohomology P γ).obj A} (hx : x ∈ (ρ.cohomologyGrading P γ).part A e) :
    bottomClassesOn ρ γ hγ hY hZ hM κ x ∈ degreeClasses e Z M := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  exact bottomClasses_mem_degreeClasses ρ (bottomTheta ρ) κ γ hγ A hx

variable (k H) in
/-- The number of levels by which the pairing over the middle level `b` lowers degrees. -/
private def windowShift (b : ℕ) : ℤ :=
  jetsDimension k H (2 * b)

variable [MonoidalCategory (ρ.SatakeCategory P)]
  {ψ : ∀ (A B : ρ.SatakeCategory P) (a b c n : ℕ),
    Abelian.Ext ((modulePullback (graphComp ρ a b c)).obj
      ((graphLift ρ a c).obj (StableSystem.obj (A ⊗ B).obj c))) (liftPair ρ P A B a b c) n}
  {psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ P)}

/-- **The products on cohomology add degrees at the windows of graphs**, for any family that
spells the even part of a universal pairing from some gap between the levels on. -/
theorem familyAddsDegrees_systemBottom (hψ : IsUniversalPairing ρ P ψ)
    (hpsi : ∀ A B, ∃ n, ∀ a b c, a + n ≤ b → b + n ≤ c →
      HEq (psi A B a b c) (evenPairing ψ A B a b c))
    (h : PairingWindows.IsAssociativeMult (smoothAssociatorSystem k) (systemMult ρ))
    (he : PairingWindows.IsEvenFamily psi)
    (hn : PairingWindows.IsNaturalFamily (windowHom ρ P) psi)
    (ha : PairingWindows.IsAssociativeFamily (windowHom ρ P) h psi)
    {unit : (ρ.cohomology P γ).obj (𝟙_ (ρ.SatakeCategory P))}
    (hunit : unit ∈ (ρ.cohomologyGrading P γ).part (𝟙_ _) 0) :
    PairingWindows.FamilyAddsDegrees P ρ γ (U := systemPoints k) h (psi := psi)
      (hom := windowHom ρ P) (by exact he) (by exact hn) (by exact ha)
      (systemBottom P ρ γ hγ) unit := by
  refine familyAddsDegrees_of_parts h _ _ _ (systemBottom P ρ γ hγ) unit (@systemClasses k _)
    hunit (windowShift k H) (by simp [windowShift, jetsDimension])
    (fun Q A M => iSupIndep_systemClasses) (fun A => ⟨0, ?_⟩) (fun A B => ?_) ?_
  · intro b _ e x hx
    exact bottomClassesOn_mem_degreeClasses hγ _ _ _ _ hx
  · refine Exists.elim (exists_evenPairing_mem_codimensionClasses hψ A B) fun n hn' =>
      Exists.elim (hpsi A B) fun m hm => ⟨n + m, ?_⟩
    intro b c hb hc e z hz
    exact @actClasses_mem_degreeClasses k _ _ (systemPoints k).pt (systemPoints k).O
      (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ 0 b))
      (windowSpace ρ 0 c) (systemMult ρ 0 b c) ((systemPoints k).terminal.from _)
      ((systemPoints k).terminal.from _) ((systemPoints k).terminal.hom_ext _ _)
      (windowObj ρ P (A ⊗ B) 0 c)
      ((((smoothExternalSystem k).ext (windowSpace ρ b c) (windowSpace ρ 0 b)).obj
        (windowObj ρ P A b c)).obj (windowObj ρ P B 0 b))
      (jetsDimension k H (2 * b)) (psi A B 0 b c)
      (mem_codimensionClasses_of_heq
        (Y := (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
          (windowSpace ρ 0 b)).toOver)
        (Y' := (graphAmbient ρ b c ⨯ graphAmbient ρ 0 b)) (Z := (windowSpace ρ 0 c).toOver)
        rfl (g := (systemMult ρ 0 b c).map)
        (g' := graphComp ρ 0 b c) HEq.rfl (δ := jetsDimension k H (2 * b))
        (M := windowObj ρ P (A ⊗ B) 0 c)
        (N := (((smoothExternalSystem k).ext (windowSpace ρ b c) (windowSpace ρ 0 b)).obj
          (windowObj ρ P A b c)).obj (windowObj ρ P B 0 b)) (N' := liftPair ρ P A B 0 b c)
        (obj_obj_heq (modules_tensor_windowSpace ρ 0 b c) HEq.rfl (ext_windowSpace_heq ρ 0 b c)
          _ _) (z := psi A B 0 b c) (z' := evenPairing ψ A B 0 b c)
        (hm 0 b c (by omega) (by omega)) (hn' 0 b c (by omega) (by omega))) e z hz
  · intro S R A B x y e e' hy
    exact @pointBox_degrees k _ _ (systemPoints k).pt (systemPoints k).O S R _ _ _
      ((systemPoints k).iota S R) A B y e e' x hy

end SatakePackage.SatakeTheory

end
