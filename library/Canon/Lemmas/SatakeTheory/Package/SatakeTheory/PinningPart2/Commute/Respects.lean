import Canon.Lemmas.LanglandsSatake.Graph.LocusMaps
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.CompositeClassHoms
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothExternalSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PairingFamilies
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowBottom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowDeterminant
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.ClosedCohomology.PairedGrassmannian
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.Stability
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.LevelClassPart
import Canon.Lemmas.SatakeTheory.PinningPart2.Commute.Windows

/-!
# The action of a class respects relations between classes of windows

The classes on a bottom window are images of the classes on a level, along a smooth map to the
ambient variety of that level, followed by classes into a module over the part of the level.  Cup
product with a class of that part respects the relations between such images by classes that are
central.  So does the action of a class on the affine Grassmannian.

## Main definitions

* `SatakeTheory.IsCentralClass`: classes that pass classes into any object.
* `SatakeTheory.TakesCupProducts`: linear maps that take cup products with a class.

## Main results

* `SatakeTheory.gradedComp_pairing_eq`: relations between images along two functors.
* `SatakeTheory.respectsWindowClasses_ofFamilies`: classes on windows given by families.
* `SatakeTheory.gradedComp_windowBottom_eq`: the action at a map to one bottom window.
-/

noncomputable section

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsStatement
  LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake

open scoped DirectSum

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

section Abstract

/-- A class is central if before classes into any object it is a class of degree two after them. -/
def IsCentralClass {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C] {A : C}
    (u : ∀ n, Ext A A n) : Prop :=
  ∀ K : C, ∃ τ : Ext K K 2, ∀ y : ∀ n, Ext A K n, gradedComp u y = gradedComp y (gradedSingle τ)

/-- A sum of central classes is central. -/
theorem IsCentralClass.add {C : Type u₁} [Category.{v₁} C] [Abelian C] [HasExt.{w} C] {A : C}
    {u u' : ∀ n, Ext A A n} (hu : IsCentralClass u) (hu' : IsCentralClass u') :
    IsCentralClass (u + u') := fun K => by
  obtain ⟨τ, hτ⟩ := hu K
  obtain ⟨τ', hτ'⟩ := hu' K
  exact ⟨τ + τ', fun y => by rw [add_gradedComp, hτ, hτ', gradedSingle_add, gradedComp_add]⟩

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] [EnoughInjectives C] [HasExt.{w} C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [HasExt.{w} D]
  {E : Type u₃} [Category.{v₃} E] [Abelian E] [HasExt.{w} E]
  (L : C ⥤ D) [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
  (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (F : C ⥤ E) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (e : F ≅ L ⋙ G) {Z W : D} {O A : C} {Q K : E}
  (κ : Z ⟶ L.obj O) [IsIso κ] (θ : L.obj A ⟶ W) (cm : Q ⟶ G.obj Z) [IsIso cm]
  (ψ : ∀ n, Ext (G.obj W) K n)

include e in
/-- **Relations between images along two functors**, by a class before that is one after, come from
relations between images along their composite. -/
theorem gradedComp_pairing_eq (u : ∀ n, Ext Q Q n) {q : ℕ} (t : Ext K K q)
    (hu : ∀ y : ∀ n, Ext Q K n, gradedComp u y = gradedComp y (gradedSingle t))
    {x x' y y' : ∀ n, Ext O A n}
    (h : ∀ ψ' : ∀ n, Ext (F.obj A) K n,
      gradedComp (gradedComp (gradedMap F x) ψ') (gradedSingle t) =
          gradedComp (gradedMap F x') ψ' →
        gradedComp (gradedComp (gradedMap F y) ψ') (gradedSingle t) =
          gradedComp (gradedMap F y') ψ') :
    let p := fun z => gradedComp
      (gradedPre cm (gradedMap G (gradedPre κ (gradedPost (gradedMap L z) θ)))) ψ
    gradedComp u (p x) = p x' → gradedComp u (p y) = p y' := by
  let i : Q ⟶ F.obj O := cm ≫ G.map κ ≫ e.inv.app O
  let ψ' : ∀ n, Ext (F.obj A) K n := gradedPre (e.hom.app A ≫ G.map θ) ψ
  have hp : ∀ z : ∀ n, Ext O A n, gradedComp
      (gradedPre cm (gradedMap G (gradedPre κ (gradedPost (gradedMap L z) θ)))) ψ =
      gradedPre i (gradedComp (gradedMap F z) ψ') := fun z => by
    have ht := congrArg (gradedPre (e.inv.app O))
      (gradedMap_triangle L G (H := F) e.hom (A := O) (B := A) z)
    rw [gradedPre_gradedPre, e.inv_hom_id_app, gradedPre_id] at ht
    rw [gradedMap_gradedPre, gradedMap_gradedPost, gradedPre_gradedPre, gradedPre_gradedComp,
      gradedPost_gradedComp, ← ht, gradedPre_gradedComp, gradedPre_gradedPre,
      gradedPost_gradedComp, gradedPre_gradedPre, Category.assoc]
  have hi : IsIso i := inferInstanceAs (IsIso (cm ≫ G.map κ ≫ e.inv.app O))
  intro p hrel
  simp only [p, hp, hu, gradedPre_gradedComp] at hrel ⊢
  have hinj : Function.Injective (gradedPre (D := K) i) :=
    Function.LeftInverse.injective (g := gradedPre (inv i)) fun z => by
      rw [gradedPre_gradedPre, IsIso.inv_hom_id, gradedPre_id]
  exact congrArg (gradedPre i) (h ψ' (hinj hrel))

end Abstract

section Families

open PairingWindows

universe t v v' v'' u₄ u₅ u₆

variable {V : Type u₄} [Category.{v'} V] {M : V → Type u₅} [∀ P, Category.{v} (M P)]
  [∀ P, Abelian (M P)] {Φ : PullbackSystem M} {E : ExternalSystem Φ}
  [∀ P, HasExt.{w} (M P)] [∀ P, EnoughInjectives (M P)] {N : AssociatorSystem E}
  {U : PointProducts N} {C : Type u₆} [Category.{v''} C] [MonoidalCategory C] {k : Type t}
  [CommRing k] [∀ P, Linear k (M P)] [∀ {P Q : V} (f : P ⟶ Q), Functor.Linear k (Φ.pull f)]
  {space : ℕ → ℕ → V} {mult : MultFamily E space} {obj : C → ∀ a b, M (space a b)}
  {hom : ∀ {A B : C}, (A ⟶ B) → ∀ a b, obj A a b ⟶ obj B a b} (h : IsAssociativeMult N mult)
  {psi : PsiFamily mult obj} (he : IsEvenFamily psi) (hn : IsNaturalFamily hom psi)
  (ha : IsAssociativeFamily hom h psi) {F : C ⥤ ModuleCat.{t} k}
  (bottom : ∀ A b, F.obj A →ₗ[k]
    ∀ n, Ext.{w} ((Φ.pull (U.terminal.from (space 0 b))).obj U.O) (obj A 0 b) n)
  (c₁ c₂ : ∀ a b c n, Ext.{w}
    ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c)).obj (space a b)))).obj U.O)
    ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c)).obj (space a b)))).obj U.O) n)
  (η : F ⟶ F)

omit [∀ P, EnoughInjectives (M P)] in
/-- An endomorphism that respects the relations by central classes on windows given by families
respects the classes of these windows, if these are central. -/
theorem respectsWindowClasses_ofFamilies (h₁ : ∀ b c, IsCentralClass (c₁ 0 b c))
    (h₂ : ∀ b c, IsCentralClass (c₂ 0 b c))
    (hrel : ∀ A B : C, ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∀ u : ∀ m, Ext.{w}
        ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c)).obj (space 0 b)))).obj U.O)
        ((Φ.pull (U.terminal.from ((E.tensor.obj (space b c)).obj (space 0 b)))).obj U.O) m,
      IsCentralClass u → ∀ z z',
      let p := fun z => Φ.actClasses U.O (mult 0 b c) (U.terminal.from _) _
        (U.terminal.hom_ext _ _) (psi A B 0 b c) (bottom (A ⊗ B) c z)
      gradedComp u (p z) = p z' →
        gradedComp u (p ((η.app (A ⊗ B)).hom z)) = p ((η.app (A ⊗ B)).hom z')) :
    RespectsWindowClasses (k := k) (ofFamilies U mult hom h psi he hn ha) bottom c₁ c₂ η :=
  fun A B => (hrel A B).imp fun _ hr b c hb hc z z' =>
    ⟨hr b c hb hc _ ((h₁ b c).add (h₂ b c)) z z', hr b c hb hc _ (h₂ b c) z z'⟩

end Families

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

section Level

variable {k : Type u} [Field k] [CharZero k] {S : Over (Spec (CommRingCat.of k))} [Smooth S.hom]
  [IsProper S.hom] {Z : Set S.left} {hZ : IsClosed Z} {a : ℕ}
  {M : SheafOfModules.{u} (differentialOperatorSheaf S)}

/-- A linear map of the cohomology of a module takes cup products with a class. -/
def TakesCupProducts (x : Paired.closedCohomology S hZ a)
    (T : (totalPointPushforward S).obj M →ₗ[k] (totalPointPushforward S).obj M) : Prop :=
  ∀ (e : ℤ) (h : (pointPushforward S e).obj M),
    ∃ h' : (pointPushforward S (e + a)).obj M, Paired.IsCupProduct x h h' ∧
      T (DirectSum.lof k ℤ (fun e => ((pointPushforward S e).obj M : Type u)) e h) =
        DirectSum.lof k ℤ (fun e => ((pointPushforward S e).obj M : Type u)) (e + a) h'

/-- A linear map which takes cup products in the images of the classes of a module under a
bijection comes from one of these classes. -/
theorem exists_takesCupProducts {x : Paired.closedCohomology S hZ a} {V : Type*} [AddCommGroup V]
    [_root_.Module k V] {L : (totalPointPushforward S).obj M →ₗ[k] V} (hL : Function.Bijective L)
    (f : V →ₗ[k] V) (ℓ : ∀ e, (pointPushforward S e).obj M →ₗ[k] V)
    (hℓ : ∀ e, ℓ e = L ∘ₗ DirectSum.lof k ℤ (fun e => ((pointPushforward S e).obj M : Type u)) e)
    (hf : ∀ (e : ℤ) (h : (pointPushforward S e).obj M),
      ∃ h' : (pointPushforward S (e + a)).obj M,
        Paired.IsCupProduct x h h' ∧ f (ℓ e h) = ℓ (e + a) h') :
    ∃ T : (totalPointPushforward S).obj M →ₗ[k] (totalPointPushforward S).obj M,
      (∀ z, f (L z) = L (T z)) ∧ TakesCupProducts x T := by
  let E := LinearEquiv.ofBijective L hL
  refine ⟨E.symm.toLinearMap ∘ₗ f ∘ₗ E.toLinearMap, fun z => (E.apply_symm_apply _).symm,
    fun e h => ?_⟩
  obtain ⟨h', hcup, he⟩ := hf e h
  refine ⟨h', hcup, ?_⟩
  rw [hℓ, hℓ] at he
  exact (congrArg E.symm he).trans (E.symm_apply_apply _)

end Level

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

omit [CharZero k] in
/-- The part of a level is the closure of the points of the bounded loops of that level. -/
theorem grassmannianPart_eq_closure (n : ℕ) :
    grassmannianPart ρ n = closure (ρ.loopClosedPoint n '' {g | ρ.IsBounded n g}) := by
  simp [grassmannianPart, levelPoints]

omit [CharZero k] in
/-- The lattices of the loop graphs of level zero lie in the part of their level. -/
theorem graphLattice_mem_grassmannianPart {c m : ℕ} (hm : m = 0 + c)
    {p : (graphAmbient ρ 0 m).left} (hp : p ∈ graphLocus ρ 0 m) :
    (graphLattice ρ 0 m).left.base p ∈ grassmannianPart ρ m := by
  subst hm
  rw [grassmannianPart_eq_closure]
  refine closure_mono (Set.image_mono fun g hg => ?_)
    (graphLattice_mem_closure ρ 0 c ((coe_graphLocus ρ 0 c).subset hp))
  exact isBounded_mono ρ (Nat.le_add_left c 0) hg

variable {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))

include hγ in
/-- **The action of a class on a level**: a linear map that takes cup products. -/
theorem exists_levelMap_of_isActionOf {a : ℕ} {x : Paired.LevelClasses ρ a}
    {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : Paired.IsActionOf ρ γ P x η)
    (A : ρ.SatakeCategory P) {n : ℕ} (hn : StableSystem.start A.obj ≤ n)
    (hA : ρ.IsSatakeModule P n (StableSystem.obj A.obj n)) :
    ∃ T : (totalPointPushforward (ρ.latticeAmbient n k)).obj
          (StableSystem.obj A.obj n) →ₗ[k]
        (totalPointPushforward (ρ.latticeAmbient n k)).obj
          (StableSystem.obj A.obj n),
      (∀ z, (η.app A).hom (cohomologyLevel γ A hn z) = cohomologyLevel γ A hn (T z)) ∧
        TakesCupProducts (x n) T :=
  exists_takesCupProducts (bijective_cohomologyLevel P ρ γ hγ A hn) (η.app A).hom
    (levelClass ρ γ P A hn) (levelClass_eq_comp A hn) (hη A n hn hA)

section OnWindow

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {c : ℕ}
  (hY : Y = graphAmbient ρ 0 c) {D : ρ.SatakeCategory P}
  {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 c))} (hZ : HEq Z Z₀)
  (hM : HEq M ((graphLift ρ 0 c).obj (StableSystem.obj D.obj c)))
  {κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 c)).obj (structureModule (ρ.latticeAmbient c k))}
  (hκ : IsIso κ) {r : Y ⟶ ρ.latticeAmbient c k} (hr : HEq r (graphLattice ρ 0 c))
  {Q : Over (Spec (CommRingCat.of k))} [Smooth Q.hom] (hQ : smoothSeparated k Q) (μ : Q ⟶ Y)
  [Smooth μ.left] [PreservesFiniteLimits (modulePullback μ)]
  [PreservesFiniteColimits (modulePullback μ)]
  {K : SheafOfModules.{u} (differentialOperatorSheaf Q)} (hK : IsHolonomicDModule K)
  (hK0 : IsZeroOn K ((μ ≫ r).left ⁻¹ᵁ
    ⟨(grassmannianPart ρ c)ᶜ, (isClosed_grassmannianPart ρ c).isOpen_compl⟩))
  {N : SheafOfModules.{u} (differentialOperatorSheaf Q)} {cm : N ⟶ (modulePullback μ).obj Z}
  (hcm : IsIso cm) (ψ : ∀ n, Ext ((modulePullback μ).obj M) K n)

include hκ hr hQ hK hK0 hcm in
set_option maxHeartbeats 800000 in
-- the classes on the window are read through their components
/-- The action of a class respects the relations on a bottom window, in any spelling of it. -/
theorem gradedComp_bottomClassesOn_eq {a : ℕ} {x : Paired.LevelClasses ρ a}
    {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : Paired.IsActionOf ρ γ P x η)
    (hc : StableSystem.start D.obj ≤ c) (hD : ρ.IsSatakeModule P c (StableSystem.obj D.obj c))
    {u : ∀ n, Ext N N n} (hu : IsCentralClass u) (z z' : (ρ.cohomology P γ).obj D) :
    let p := fun z => gradedComp (gradedPre cm
      (gradedMap (modulePullback μ) (bottomClassesOn ρ γ hγ hY hZ hM κ z))) ψ
    gradedComp u (p z) = p z' →
      gradedComp u (p ((η.app D).hom z)) = p ((η.app D).hom z') := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hr
  obtain ⟨y, rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ D hc).2 z
  obtain ⟨y', rfl⟩ := (bijective_cohomologyLevel P ρ γ hγ D hc).2 z'
  obtain ⟨S, hS, hS'⟩ := exists_levelMap_of_isActionOf ρ γ hγ hη D hc hD
  rw [hS, hS]
  obtain ⟨τ, hτ⟩ := hu K
  let _ := fun S : Over (Spec (CommRingCat.of k)) =>
    HasDerivedCategory.standard (SheafOfModules.{u} (differentialOperatorSheaf S))
  have hM := supportedModules_of_isSatakeModule ρ hD
  obtain ⟨_, _, _⟩ := exact_modulePullback_graphLattice_zero ρ c
  have := isIso_graphLattice_zero ρ c
  have : IsIso (graphLattice ρ 0 c).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (graphLattice ρ 0 c)))
  have : Smooth (μ ≫ graphLattice ρ 0 c).left :=
    inferInstanceAs (Smooth (μ.left ≫ (graphLattice ρ 0 c).left))
  have := preservesFiniteLimits_transferPullback (μ ≫ graphLattice ρ 0 c)
  have := preservesFiniteColimits_transferPullback (μ ≫ graphLattice ρ 0 c)
  have hbottom : ∀ y, bottomClassesOn ρ γ hγ rfl HEq.rfl HEq.rfl κ (cohomologyLevel γ D hc y) =
      gradedPre κ (gradedPost
        (gradedMap (modulePullback (graphLattice ρ 0 c))
          (levelClasses (ρ.latticeAmbient c k) y))
        ((bottomTheta ρ c).hom.app ⟨_, hM⟩)) := fun y =>
    (bottomClasses_cohomologyLevel ρ (bottomTheta ρ) κ γ hγ D hc hM y).trans rfl
  intro p
  simp only [p, hbottom]
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf (ρ.latticeAmbient c k))
  refine gradedComp_pairing_eq (modulePullback (graphLattice ρ 0 c))
    (modulePullback μ) (modulePullback (μ ≫ graphLattice ρ 0 c))
    (transferPullbackCompareIso μ (graphLattice ρ 0 c) rfl) κ
    ((bottomTheta ρ c).hom.app ⟨_, hM⟩) cm ψ u τ hτ ?_
  intro ψ' he
  exact gradedComp_eq_of_isCupProduct hQ (smoothSeparated_latticeAmbient ρ c) _ hD.1
    (fun V hV O hO => hM O (hO.trans fun v hv h' =>
      Set.disjoint_left.1 hV hv ((grassmannianPart_eq_closure ρ c).symm ▸ h')))
    hK hK0 S hS' ψ' τ he

end OnWindow

include hγ in
/-- **The action of a class respects the relations on a bottom window mapped to.** -/
theorem gradedComp_windowBottom_eq {T : SmoothSpace k} (t : ∀ b, windowSpace ρ 0 b ⟶ T) {a : ℕ}
    {x : Paired.LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
    (hη : Paired.IsActionOf ρ γ P x η)
    (D : ρ.SatakeCategory P) {c : ℕ}
    (hc : StableSystem.start D.obj ≤ c) (hD : ρ.IsSatakeModule P c (StableSystem.obj D.obj c))
    {Q : SmoothSpace k} (hQ : smoothSeparated k Q.toOver) (μ : Q ⟶ windowSpace ρ 0 c) {q : Q ⟶ T}
    (h : μ ≫ t c = q) {K : Q.Modules} (hK : IsHolonomicDModule K)
    (hK0 : IsZeroOn K ((μ.map ≫ graphLattice ρ 0 c).left ⁻¹ᵁ
      ⟨(grassmannianPart ρ c)ᶜ, (isClosed_grassmannianPart ρ c).isOpen_compl⟩))
    (ψ : ∀ n, Ext (((smoothPullbackSystem k).pull μ).obj (windowObj ρ P D 0 c)) K n)
    {u : ∀ n, Ext (((smoothPullbackSystem k).pull q).obj (structureModule T.toOver))
      (((smoothPullbackSystem k).pull q).obj (structureModule T.toOver)) n}
    (hu : IsCentralClass u) (z z' : (ρ.cohomology P γ).obj D) :
    let p := fun z => (smoothPullbackSystem k).actClasses (structureModule T.toOver) μ (t c) q h ψ
      (windowBottom ρ γ hγ t D c z)
    gradedComp u (p z) = p z' →
      gradedComp u (p ((η.app D).hom z)) = p ((η.app D).hom z') :=
  have := SmoothSpace.preservesFiniteLimits_pullback μ
  have := SmoothSpace.preservesFiniteColimits_pullback μ
  gradedComp_bottomClassesOn_eq ρ γ hγ (Y := (windowSpace ρ 0 c).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t c)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t c)).obj (structureModule T.toOver))
    (M := windowObj ρ P D 0 c) HEq.rfl HEq.rfl (windowKappa ρ t c).isIso_hom
    (r := graphLattice ρ 0 c) HEq.rfl hQ μ.map hK hK0
    (isIso_compMap_app μ (t c) h (structureModule T.toOver)) ψ hη hc hD hu z z'

end SatakePackage.SatakeTheory

end
