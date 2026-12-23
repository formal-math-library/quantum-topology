import Canon.Lemmas.LanglandsTheory.RunMul.RunCompositeAssociative
import Canon.Lemmas.LanglandsTheory.RunMul.RunSwap
import Canon.Lemmas.LanglandsTheory.RunPush.RunPushMap
import Canon.Lemmas.LanglandsTheory.SegalLocal.InputRuns
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Chains with roots from generators of relative determinants

Generators of the relative determinants of the runs of a chain, with composites, make the trivial
line a root of every run.  Morphisms of such chains with roots are morphisms of chains with units
for the runs, whose squares are the changes of the generators.

## Main definitions

* `SatakeTheory.RunGenerators`: generators for all runs of a chain, with composites.
* `SatakeTheory.RunGenerators.rooted`: the chain with the trivial roots.
* `SatakeTheory.RunGenerators.Scalars`, `SatakeTheory.RunGenerators.hom`: morphisms to another one.

## Main results

* `SatakeTheory.RunGenerators.hom_comp`: composites.
* `SatakeTheory.exists_runGenerators`: generators at runs of one input extend to all runs.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory
open SatakeTheory.Factorisation (IsRootProduct)
open scoped TensorProduct

namespace SatakeTheory

section Square

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The square of the trivial line: two functions go to their product times an element. -/
def unitSquare {T : ModuleCat.{u} R} (m : T) : ModuleCat.of R R ⊗[R] ModuleCat.of R R →ₗ[R] T :=
  LinearMap.toSpanSingleton R T m ∘ₗ (TensorProduct.lid R R).toLinearMap

/-- The square goes to all of a module with a generator. -/
theorem bijective_unitSquare {T : ModuleCat.{u} R} {m : T}
    (hm : Function.Bijective fun r : R => r • m) : Function.Bijective (unitSquare m) :=
  hm.comp (TensorProduct.lid R R).bijective

variable (R) in
/-- The product of trivial lines. -/
def unitMul : ModuleCat.of R R ⊗[R] ModuleCat.of R R →ₗ[R] ModuleCat.of R R :=
  (TensorProduct.lid R R).toLinearMap

variable (R) in
theorem bijective_unitMul : Function.Bijective (unitMul R) :=
  (TensorProduct.lid R R).bijective

/-- The image of a function times another one. -/
def unitMap (σ : R →+* S) (c : S) : ModuleCat.of R R →ₛₗ[σ] ModuleCat.of S S where
  toFun (x : R) := σ x * c
  map_add' (x : R) (y : R) := (congrArg (· * c) (map_add σ x y)).trans (add_mul _ _ _)
  map_smul' (a : R) (x : R) := (congrArg (· * c) (map_mul σ a x)).trans (mul_assoc _ _ _)

theorem span_range_unitMap (σ : R →+* S) (c : Sˣ) :
    Submodule.span S (Set.range (unitMap σ (c : S))) = ⊤ :=
  top_unique fun (z : S) _ => by
    have h : (c : S) ∈ Set.range (unitMap σ (c : S)) :=
      ⟨(1 : R), (congrArg (· * (c : S)) (map_one σ)).trans (one_mul _)⟩
    have h' := Submodule.smul_mem _ (z * (c⁻¹ : Sˣ)) (Submodule.subset_span (R := S) h)
    have e : (z * (c⁻¹ : Sˣ)) • (c : S) = z := by
      rw [smul_eq_mul, mul_assoc, Units.inv_mul, mul_one]
    exact e ▸ h'

theorem unitMap_unitMul (σ : R →+* S) {c d e : S} (he : e = c * d) (x y : ModuleCat.of R R) :
    unitMap σ e (unitMul R (x ⊗ₜ y)) = unitMul S (unitMap σ c x ⊗ₜ unitMap σ d y) := by
  subst he
  exact (congrArg (· * (c * d)) (map_mul σ _ _)).trans (mul_mul_mul_comm _ _ _ _)

theorem unitMap_unitMap {T : Type u} [CommRing T] (σ : R →+* S) (τ : S →+* T) {c : S} {d e : T}
    (he : e = τ c * d) (x : ModuleCat.of R R) :
    unitMap (τ.comp σ) e x = unitMap τ d (unitMap σ c x) := by
  subst he
  exact (mul_assoc _ _ _).symm.trans (congrArg (· * d) (map_mul τ _ _).symm)

end Square

section

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

/-- Generators of the relative determinants of all runs of a chain, with composites. -/
structure RunGenerators (C : ChainPoint.{u, w} X (hopfGroup k H)) where
  /-- The generator of a run. -/
  gen (D : RootSet C.operation) : C.RunDet D
  bijective_smul (D : RootSet C.operation) : Function.Bijective fun r : C.algebra => r • gen D
  isRunComposite {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    C.IsRunComposite h (gen D₁) (gen D₂) (gen D₃)

/-- Units for the runs of the part whose squares are the changes of the generators. -/
structure RunGenerators.Scalars {C C' : ChainPoint.{u, w} X (hopfGroup k H)} (g : RunGenerators C)
    (g' : RunGenerators C') (f : ChainPoint.Hom C C') where
  /-- The unit of a run. -/
  scalar (D : RootSet C'.operation) : C'.algebraˣ
  isRunPushed {D : RootSet C.operation} {D' : RootSet C'.operation}
    (h : RootSet.IsComap f.operation D D') :
    ChainPoint.IsRunPushed f h (g.gen D) ((scalar D' : C'.algebra) ^ 2 • g'.gen D')
  scalar_mul {D₁ D₂ D₃ : RootSet C'.operation} (h : RootSet.IsSplit D₁ D₂ D₃) :
    scalar D₃ = scalar D₁ * scalar D₂

namespace RunGenerators

variable {C C' : ChainPoint.{u, w} X (hopfGroup k H)} (g : RunGenerators C) {g' : RunGenerators C'}

/-- The composites of multiples of the generators. -/
def IsBilinear : Prop :=
  ∀ ⦃D₁ D₂ D₃ : RootSet C.operation⦄ (h : RootSet.IsSplit D₁ D₂ D₃) (a b : C.algebra),
    C.IsRunComposite h (a • g.gen D₁) (b • g.gen D₂) ((a * b) • g.gen D₃)

variable {g}

/-- The chain with the trivial line as root of every run, when composites are bilinear. -/
@[reducible] def rootedOf (hg : g.IsBilinear) : RootedChainPoint.{u, w} k H X where
  chain := C
  root _ := ModuleCat.of C.algebra C.algebra
  invertible _ := inferInstanceAs (Module.Invertible C.algebra C.algebra)
  square D := unitSquare (g.gen D)
  square_bijective D := bijective_unitSquare (g.bijective_smul D)
  mul _ := unitMul C.algebra
  mul_bijective _ := bijective_unitMul C.algebra
  square_mul h (x₁ : C.algebra) (y₁ : C.algebra) (x₂ : C.algebra) (y₂ : C.algebra) := by
    have e := hg h (x₁ * y₁) (x₂ * y₂)
    rw [mul_mul_mul_comm] at e
    exact e
  mul_mul _ _ _ _ (x : C.algebra) y z := mul_assoc x y z
  mul_swap _ _ (x : C.algebra) (y : C.algebra) := mul_comm y x

/-- Multiples by the units are square roots of the images of the generators. -/
def Scalars.IsRoot {f : ChainPoint.Hom C C'} (s : Scalars g g' f) : Prop :=
  ∀ ⦃D : RootSet C.operation⦄ ⦃D' : RootSet C'.operation⦄ (h : RootSet.IsComap f.operation D D'),
    ∀ x y, ChainPoint.IsRunPushed f h (unitSquare (g.gen D) (x ⊗ₜ y))
      (unitSquare (g'.gen D') (unitMap f.map.hom.toRingHom (s.scalar D' : C'.algebra) x ⊗ₜ
        unitMap f.map.hom.toRingHom (s.scalar D' : C'.algebra) y))

/-- The morphism of chains with roots of units whose squares are the changes of the generators. -/
def homOf (hg : g.IsBilinear) (hg' : g'.IsBilinear) {f : ChainPoint.Hom C C'} {s : Scalars g g' f}
    (hs : s.IsRoot) : rootedOf hg ⟶ rootedOf hg' where
  chain := f
  root {_ D'} _ := unitMap f.map.hom.toRingHom (s.scalar D' : C'.algebra)
  span_root {_ D'} _ := span_range_unitMap f.map.hom.toRingHom (s.scalar D')
  root_square h := hs h
  root_mul _ _ _ _ h' x y :=
    unitMap_unitMul f.map.hom.toRingHom (congrArg Units.val (s.scalar_mul h')) x y

end RunGenerators

end

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hH : HopfAlgebra.IsReductive k H)

namespace RunGenerators

variable {C C' C'' : ChainPoint.{u, w} X (hopfGroup k H)}

include hH in
/-- Composites are bilinear. -/
theorem isRunComposite_smul {D₁ D₂ D₃ : RootSet C.operation} (h : RootSet.IsSplit D₁ D₂ D₃)
    {ω₁ : C.RunDet D₁} {ω₂ : C.RunDet D₂} {ω₃ : C.RunDet D₃} (hω : C.IsRunComposite h ω₁ ω₂ ω₃)
    (a b : C.algebra) : C.IsRunComposite h (a • ω₁) (b • ω₂) ((a * b) • ω₃) := by
  obtain ⟨c, -, hc⟩ := RunMul.exists_bijective_runCompositeMap hH C h
  rw [hc, (hc _ _ _).1 hω, TensorProduct.smul_tmul_smul, map_smul]

include hH in
/-- Images of elements of relative determinants are semilinear. -/
theorem isRunPushed_smul (f : ChainPoint.Hom C C') {D : RootSet C.operation}
    {D' : RootSet C'.operation} (h : RootSet.IsComap f.operation D D') {ω : C.RunDet D}
    {ω' : C'.RunDet D'} (hω : ChainPoint.IsRunPushed f h ω ω') (a : C.algebra) :
    ChainPoint.IsRunPushed f h (a • ω) (f.map.hom.toRingHom a • ω') := by
  obtain ⟨p, -, hp⟩ := exists_runPushMap hH f h
  rw [hp, (hp _ _).1 hω, map_smulₛₗ]

include hH in
theorem isBilinear (g : RunGenerators C) : g.IsBilinear :=
  fun _ _ _ h a b => isRunComposite_smul hH h (g.isRunComposite h) a b

/-- **The chain with the trivial line as root of every run**, squaring to the generators. -/
@[reducible] def rooted (g : RunGenerators C) : RootedChainPoint.{u, w} k H X :=
  rootedOf (g.isBilinear hH)

variable {g : RunGenerators C} {g' : RunGenerators C'} {g'' : RunGenerators C''}

include hH in
/-- The images of the squares of roots are the squares of the images. -/
theorem Scalars.isRoot {f : ChainPoint.Hom C C'} (s : Scalars g g' f) : s.IsRoot :=
  fun _ _ h (x : C.algebra) (y : C.algebra) => by
    have e := isRunPushed_smul hH f h (s.isRunPushed h) (x * y)
    rw [smul_smul, map_mul, sq, mul_mul_mul_comm] at e
    exact e

/-- **The morphism of chains with roots** that takes a root to its image times the unit. -/
def hom {f : ChainPoint.Hom C C'} (s : Scalars g g' f) : g.rooted hH ⟶ g'.rooted hH :=
  homOf _ _ (s.isRoot hH)

/-- Morphisms of chains with trivial roots compose as their units do. -/
theorem hom_comp {f : ChainPoint.Hom C C'} {f' : ChainPoint.Hom C' C''} (s : Scalars g g' f)
    (s' : Scalars g' g'' f') {f'' : ChainPoint.Hom C C''} (s'' : Scalars g g'' f'')
    (hf : ChainPoint.Hom.comp f f' = f'')
    (hs : ∀ D, (s''.scalar D : C''.algebra) =
      f'.map.hom (s.scalar (RootSet.comap f'.operation D)) * s'.scalar D) :
    hom hH s ≫ hom hH s' = hom hH s'' := by
  subst hf
  exact RootedChainPoint.Hom.ext' rfl fun {D D''} h h' x =>
    (unitMap_unitMap f.map.hom.toRingHom f'.map.hom.toRingHom (hs D'') x).symm

end RunGenerators

include hH in
/-- **Generators at the runs of one input extend to all runs**, with composites. -/
theorem exists_runGenerators (C : ChainPoint.{u, w} X (hopfGroup k H))
    (γ : ∀ D : RootSet C.operation, D.carrier.Subsingleton → C.RunDet D)
    (hγ : ∀ D hD, Function.Bijective fun r : C.algebra => r • γ D hD) :
    ∃ g : RunGenerators C, ∀ D hD, g.gen D = γ D hD := by
  have hinv := invertible_runDet_chainPoint hH C
  choose c hcb hc using fun {D₁ D₂ D₃ : RootSet C.operation}
      (h : RootSet.IsSplit D₁ D₂ D₃) => RunMul.exists_bijective_runCompositeMap hH C h
  have hν : IsRootProduct (M := fun D => C.RunDet D) fun h => c h :=
    ⟨fun h₁₂ h h₂₃ h' x y z => (hc h' _ _ _).1
        (RunMul.isRunComposite_assoc hH C h₁₂ h h₂₃ h' ((hc h₁₂ _ _ _).2 rfl) ((hc h _ _ _).2 rfl)
          ((hc h₂₃ _ _ _).2 rfl)),
      fun h h' x y =>
        ((hc h' _ _ _).1 (RunMul.isRunComposite_swap C hH h h' ((hc h _ _ _).2 rfl))).symm⟩
  have hμ : IsRootProduct (ρ := C.operation) (R := C.algebra) (M := fun _ => C.algebra)
      fun _ => (TensorProduct.lid C.algebra C.algebra).toLinearMap :=
    ⟨fun _ _ _ _ x y z => mul_assoc x y z, fun _ _ x y => mul_comm y x⟩
  obtain ⟨r, ⟨hr₀, hr⟩, -⟩ := existsUnique_runMaps (σ := RingHom.id C.algebra) hμ
    (fun _ => (TensorProduct.lid C.algebra C.algebra).bijective) hν
    fun D hD => LinearMap.toSpanSingleton C.algebra (C.RunDet D) (γ D hD)
  have hrs : ∀ D, Function.Surjective (r D) := fun D => by
    induction D using runs_induction with
    | h₁ D hD => rw [hr₀ D hD]; exact (hγ D hD).2
    | @h₂ D₁ D₂ D₃ h e₁ e₂ =>
      intro z
      obtain ⟨t, rfl⟩ := (hcb h).2 z
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, by rw [map_zero, map_zero]⟩
      | add a b ha hb =>
        obtain ⟨a', ha⟩ := ha
        obtain ⟨b', hb⟩ := hb
        exact ⟨a' + b', by rw [map_add, map_add, ha, hb]⟩
      | tmul z₁ z₂ =>
        obtain ⟨t₁, rfl⟩ := e₁ z₁
        obtain ⟨t₂, rfl⟩ := e₂ z₂
        exact ⟨_, hr h t₁ t₂⟩
  have hr₁ : ∀ D (a : C.algebra), a • r D 1 = r D a := fun D a => by
    rw [← map_smul, smul_eq_mul, mul_one]
  refine ⟨⟨fun D => r D 1, fun D => ?_, fun h => (hc h _ _ _).2 ?_⟩, fun D hD => ?_⟩
  · have := hinv D
    rw [funext (hr₁ D)]
    exact Module.Invertible.bijective_of_surjective (hrs D)
  · rw [← hr h, LinearEquiv.coe_coe, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  · exact (LinearMap.congr_fun (hr₀ D hD) 1).trans (one_smul _ _)

end SatakeTheory
