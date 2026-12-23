import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.GraphStep
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.GraphBottom

/-!
# The realisation of the Satake category has a normalised step

For universal classes of the windows on the graphs and the delta object as unit, some step makes
the realisation of the Satake category along the windows one with a normalised step.

## Main results

* `SatakeTheory.exists_hasNormalisedStep_graph`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod smooth_graphLattice

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n)) {one : ρ.SatakeCategory P} {hone : satakeLevel ρ P one = 0}

section

variable [∀ b, PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b))]
  [∀ b, PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b))]
  {W : Window.ClassCategory (fun a b => (windowModules ρ P a b).FullSubcategory)
    (smoothPullbackSystem k).Classes} {U : W.pairing.Universal}
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)

/-- The theorem below for universal classes of any pairing. -/
private theorem exists_hasNormalisedStep_of_hasNormalisedIso
    (hs : HasNormalisedIso (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
      (moduleWindowLift ρ P) (graphMult ρ)
      (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
        fun b => jetsDimension k H (2 * b))
      (fun c => pushforwardDModule (ρ.ambientInclusion c k))
      (fun c => modulePullback (graphLattice ρ 0 c)) (fun c => (windowModules ρ P 0 c).ι)
      (bottomLift P ρ) γ (windowKappa ρ fun b => SmoothSpace.toPoint (windowSpace ρ 0 b))
      (fun c => stepPointModule ρ c) (L' := fun {_ _} h => memberFunctor ρ P h)
      (fun c A => (StableSystem.iso A.obj.obj c (start_le_of_satakeLevel_le A.property)).hom)
      U (unitMember hone)) :
    ∃ (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
        U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
            ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
          (satakeMember ρ P 0 (b + 1)).obj
            ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
      (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
        (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
        U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
          (step b hb A.1 A.2).hom ≫
            (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom)),
      HasNormalisedStep (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
        (moduleWindowLift ρ P) (graphMult ρ)
        (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
          fun b => jetsDimension k H (2 * b))
        (R := satakeRealisation ρ P U.product one hone β step step_naturality)
        (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
        (fun c => stepPointModule ρ c) (space := windowSpace ρ) (obj := windowObj ρ P)
        fun A b x => windowBottom ρ γ hγ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) A b x :=
    by
  have h := exists_hasNormalisedStep_ofUnit (smoothAssociatorSystem k) (systemPoints k)
    (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
    (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
      fun b => jetsDimension k H (2 * b))
    (fun c => pushforwardDModule (ρ.ambientInclusion c k))
    (fun c => modulePullback (graphLattice ρ 0 c)) (fun c => (windowModules ρ P 0 c).ι)
    (bottomLift P ρ) γ (windowKappa ρ fun b => SmoothSpace.toPoint (windowSpace ρ 0 b))
    (fun c => stepPointModule ρ c) (lev := satakeLevel ρ P)
    (L' := fun {_ _} h => memberFunctor ρ P h)
    (fun c A => (StableSystem.iso A.obj.obj c (start_le_of_satakeLevel_le A.property)).hom)
    (U := U) (Lr := satakeMember ρ P) (J := fun {a b} _ => windowModulesInclusion ρ P a b)
    (hJ := fun {a b} _ Y Y' => bijective_windowInclusion_map ρ P a b Y Y')
    (hL := fun c _ A B => bijective_satakeMember_map ρ P (Nat.zero_le c) A B) (β := β)
    (one := one) (hone := hone)
    (ι := fun {a b} h => Functor.isoWhiskerRight (satakeMemberIso ρ P h.le) _ ≪≫
      memberFunctorInclusionIso h.le ≪≫
        Functor.isoWhiskerLeft _ (satakeMemberIso ρ P (Nat.zero_le b)).symm)
    (fun h => satakeMemberIso ρ P h) (by exact hs) (space := windowSpace ρ) (obj := windowObj ρ P)
    (bottom := fun A b x =>
      windowBottom ρ γ hγ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) A b x)
    (by exact isRaisedBottom_windowBottom P ρ γ hγ)
  exact h

end

variable {hpent : (smoothAssociatorSystem k).IsPentagon}
  {U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal}
  (β : ∀ {a b : ℕ} (_ : 0 < a) (_ : a < b),
    (U.product.tensor 0 a b).flip.obj
        ((satakeMember ρ P 0 a).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩) ≅
      windowModulesInclusion ρ P a b)

/-- **The realisation of the Satake category has a normalised step** for some step. -/
theorem exists_hasNormalisedStep_graph (hs : HasGraphStep hone U γ) :
    ∃ (step : ∀ (b : ℕ) (_ : 0 < b) (A : ρ.SatakeCategory P) (hA : satakeLevel ρ P A ≤ b - 0),
        U.product.prod ((satakeMember ρ P b (b + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩)
            ((satakeMember ρ P 0 b).obj ⟨A, hA⟩) ≅
          (satakeMember ρ P 0 (b + 1)).obj
            ⟨A, Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ b) 0)⟩)
      (step_naturality : ∀ (b : ℕ) (hb : 0 < b)
        (A B : Window.Below (satakeLevel ρ P) (b - 0)) (f : A ⟶ B),
        U.product.wl _ ((satakeMember ρ P 0 b).map f) ≫ (step b hb B.1 B.2).hom =
          (step b hb A.1 A.2).hom ≫
            (satakeMember ρ P 0 (b + 1)).map (ObjectProperty.homMk f.hom)),
      HasNormalisedStep (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
        (moduleWindowLift ρ P) (graphMult ρ)
        (codimensionKinds (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
          fun b => jetsDimension k H (2 * b))
        (R := satakeRealisation ρ P U.product one hone β step step_naturality)
        (L' := fun {_ _} h => memberFunctor ρ P h) (fun h => satakeMemberIso ρ P h)
        (fun c => stepPointModule ρ c) (space := windowSpace ρ) (obj := windowObj ρ P)
        fun A b x => windowBottom ρ γ hγ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) A b x :=
    have : ∀ b, PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b)) :=
      fun _ => preservesFiniteLimits_transferPullback _
    have : ∀ b, PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b)) :=
      fun _ => preservesFiniteColimits_transferPullback _
    exists_hasNormalisedStep_of_hasNormalisedIso hγ β hs

end SatakePackage.SatakeTheory

end
