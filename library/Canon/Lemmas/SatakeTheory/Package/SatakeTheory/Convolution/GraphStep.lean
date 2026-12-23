import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.DeltaMoveRight
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowStepAt
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.WindowTransition
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SystemPoints
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.BottomLift
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.NormalisedStep

/-!
# The normalised step of the windows on the graphs

For universal classes of the windows on the graphs, the product of the delta object at the window
`(c, c + 1)` with the members of level `c` is, naturally, the members one level up, by a step which
is normalised on cohomology: out of the point it moves the classes raised by the fundamental class
of the inclusion of windows, followed by one even class on the first factor, to the products of one
nonzero class with the classes.

## Main results

* `SatakeTheory.hasGraphStep`
-/

noncomputable section

universe u v'' u''

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation LanglandsSatake
  SatakePackage.LanglandsSatake LanglandsSatake.SmoothSpace
  SatakePackage.LanglandsSatake.SmoothSpace

namespace SatakePackage.SatakeTheory

open SatakePackage

section SystemPart

universe w v u' v' u₃ v₃ u₄ v₄

variable {V : Type u'} [Category.{v'} V] {M : V → Type (u + 1)} [∀ Q, Category.{v} (M Q)]
  [∀ Q, Abelian (M Q)] {Φ : PullbackSystem M} (E : ExternalSystem Φ) [∀ Q, HasExt.{w} (M Q)]
  {S : ℕ → ℕ → Type u''} [∀ a b, Category.{v''} (S a b)] {O : ℕ → ℕ → V}
  {L : ∀ a b, S a b ⥤ M (O a b)} {μ : ∀ a b c, (E.tensor.obj (O b c)).obj (O a b) ⟶ O a c}
  {K : ∀ {P Q : V} (f : P ⟶ Q) (_ : ℕ) (A : M Q) (B : M P),
    Set (∀ n, Ext.{w} ((Φ.pull f).obj A) B n)} {d : ℕ → ℕ}
  {A₀ : Type u₃} [Category.{v₃} A₀] [Abelian A₀] [HasExt.{w} A₀]
  {A₁ : Type u₄} [Category.{v₄} A₁] [Abelian A₁] [HasExt.{w} A₁]
  {H : A₀ ⥤ A₁} [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H] {c : ℕ}
  {inc : S 0 c ⥤ A₀} {O₀ : A₀} {O₁ : A₁} {e : ℕ} {γ : Ext.{w} O₁ (H.obj O₀) e} {δ ω : ℕ}

/-- A normalised step of a level is one in a system with the same modules and the same classes along
maps. -/
theorem HasStepAt.of_kindsAlong (Y : S c (c + 1)) {M₁ M₀ W D : Type (u + 1)}
    {iM₁ : Category.{v} M₁} {iM₀ : Category.{v} M₀} {iW : Category.{v} W} {iD : Category.{v} D}
    {aM₁ : Abelian M₁} {aM₀ : Abelian M₀} {aW : Abelian W} {aD : Abelian D}
    {_ : HasExt.{w} M₁} {_ : HasExt.{w} M₀} {_ : HasExt.{w} W} {_ : HasExt.{w} D}
    {LY : M₁} {L₀ : S 0 c ⥤ M₀} {L₁ : S 0 (c + 1) ⥤ W}
    {G : W ⥤ D} {_ : G.Additive} {_ : PreservesFiniteLimits G} {_ : PreservesFiniteColimits G}
    {B : M₁ ⥤ M₀ ⥤ D} {_ : ∀ M, (B.obj M).Additive} {_ : ∀ M, PreservesFiniteLimits (B.obj M)}
    {_ : ∀ M, PreservesFiniteColimits (B.obj M)} {_ : ∀ N, (B.flip.obj N).Additive}
    {_ : ∀ N, PreservesFiniteLimits (B.flip.obj N)}
    {_ : ∀ N, PreservesFiniteColimits (B.flip.obj N)}
    {κ : ∀ (A : W) (A' : D), Set (∀ n, Ext.{w} (G.obj A) A' n)}
    {p₁ : A₁ ⥤ W} {_ : p₁.Additive} {_ : PreservesFiniteLimits p₁} {_ : PreservesFiniteColimits p₁}
    {p₀ : A₀ ⥤ M₀} {_ : p₀.Additive} {_ : PreservesFiniteLimits p₀} {_ : PreservesFiniteColimits p₀}
    {l : L₀ ≅ inc ⋙ p₀} {OP D₁ : M₁}
    (h : HasStepAt LY L₀ L₁ G B (fun Z A => κ (L₁.obj Z) ((B.obj LY).obj (L₀.obj A))) H p₁ p₀ inc l
      γ OP D₁ δ ω)
    {p₁' : A₁ ⥤ M (O 0 (c + 1))} {_ : p₁'.Additive} {_ : PreservesFiniteLimits p₁'}
    {_ : PreservesFiniteColimits p₁'}
    {p₀' : A₀ ⥤ M (O 0 c)} {_ : p₀'.Additive} {_ : PreservesFiniteLimits p₀'}
    {_ : PreservesFiniteColimits p₀'} {l' : L 0 c ≅ inc ⋙ p₀'} {OP' D₁' : M (O c (c + 1))}
    (eM₁ : M₁ = M (O c (c + 1))) (eM₀ : M₀ = M (O 0 c)) (eW : W = M (O 0 (c + 1)))
    (eD : D = M ((E.tensor.obj (O c (c + 1))).obj (O 0 c)))
    (hiM₁ : HEq iM₁ (inferInstance : Category (M (O c (c + 1)))))
    (hiM₀ : HEq iM₀ (inferInstance : Category (M (O 0 c))))
    (hiW : HEq iW (inferInstance : Category (M (O 0 (c + 1)))))
    (hiD : HEq iD (inferInstance : Category (M ((E.tensor.obj (O c (c + 1))).obj (O 0 c)))))
    (haM₁ : HEq aM₁ (inferInstance : Abelian (M (O c (c + 1)))))
    (haM₀ : HEq aM₀ (inferInstance : Abelian (M (O 0 c))))
    (haW : HEq aW (inferInstance : Abelian (M (O 0 (c + 1)))))
    (haD : HEq aD (inferInstance : Abelian (M ((E.tensor.obj (O c (c + 1))).obj (O 0 c)))))
    (hLY : HEq LY ((L c (c + 1)).obj Y)) (hL₀ : HEq L₀ (L 0 c)) (hL₁ : HEq L₁ (L 0 (c + 1)))
    (hG : HEq G (Φ.pull (μ 0 c (c + 1)))) (hB : HEq B (E.ext (O c (c + 1)) (O 0 c)))
    (hκ : HEq κ (@K _ _ (μ 0 c (c + 1)) (d c))) (hp₁ : HEq p₁ p₁') (hp₀ : HEq p₀ p₀')
    (hl : HEq l l') (hOP : HEq OP OP') (hD₁ : HEq D₁ D₁') :
    HasStepAt ((L c (c + 1)).obj Y) (L 0 c) (L 0 (c + 1)) (Φ.pull (μ 0 c (c + 1))) (E.ext _ _)
      (fun Z A => AssociatorSystem.kindsAlong E O L μ K d Z Y A) H p₁' p₀' inc l' γ OP' D₁' δ
      ω := by
  subst eM₁ eM₀ eW eD hiM₁ hiM₀ hiW hiD haM₁ haM₀ haW haD hLY hL₀ hL₁ hG hB hκ hp₁ hp₀ hl hOP hD₁
  exact h

end SystemPart

section Kinds

attribute [local instance] SheafOfModules.hasExt

variable {k : Type u} [Field k] [CharZero k]

/-- The families graded by codimension along a map, as a set. -/
def classesAlong {Z W : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [Smooth W.hom] (f : W ⟶ Z)
    (δ : ℕ) (A : SheafOfModules.{u} (differentialOperatorSheaf Z))
    (B : SheafOfModules.{u} (differentialOperatorSheaf W)) :
    Set (∀ n, Ext ((modulePullback f).obj A) B n) :=
  SetLike.coe (codimensionClasses f δ A B)

/-- The families graded by codimension are classes of the system, for any spelling of the
spaces. -/
theorem classesAlong_heq {Q P : SmoothSpace k} {Z W : Over (Spec (CommRingCat.of k))}
    [Smooth Z.hom] [Smooth W.hom] (hZ : Z = Q.toOver) (hW : W = P.toOver) {f : W ⟶ Z} {g : P ⟶ Q}
    (hf : HEq f g.map) (δ : ℕ) : HEq (classesAlong f δ) (smoothCodimensionClasses g δ) := by
  subst hZ hW
  cases hf
  exact HEq.rfl

end Kinds

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod smooth_graphLattice
  smooth_graphComp preservesFiniteLimits_transferPullback preservesFiniteColimits_transferPullback

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (ρ : MatrixRealisation k H) (P : HopfAlgebra.BorelTorus k H X)

/-- The inverse image of the functions of the base is the functions of a smooth space. -/
def spaceKappa {Q T : SmoothSpace k} (t : Q ⟶ T) :
    ((smoothPullbackSystem k).pull t).obj (structureModule T.toOver) ≅ structureModule Q.toOver :=
  transferPullbackEvalIso t.map

variable {ρ P}

variable {one : ρ.SatakeCategory P} (hone : satakeLevel ρ P one = 0)

/-- The member of the delta object at the window `(c, c + 1)`. -/
abbrev unitMember (c : ℕ) : (windowModules ρ P c (c + 1)).FullSubcategory :=
  (satakeMember ρ P c (c + 1)).obj ⟨one, hone.symm ▸ Nat.zero_le _⟩

/-- The lift of the delta object at the window `(c, c + 1)`. -/
theorem nonempty_lift_unitMember_iso (hdelta : IsDeltaAtBasePoint ρ P one) (c : ℕ) :
    Nonempty ((moduleWindowLift ρ P c (c + 1)).obj (unitMember hone c) ≅ stepDeltaModule ρ c) := by
  rw [unitMember, satakeMember_eq ρ P c.le_succ]
  exact ⟨Iso.trans (Y := (graphLift ρ c (c + 1)).obj (StableSystem.obj one.obj (c + 1)))
    (Iso.refl _)
    ((graphLift ρ c (c + 1)).mapIso (nonempty_member_delta_iso ρ P hone hdelta (c + 1)).some)⟩

variable (ρ P) in
/-- The members have transitions at every level. -/
theorem hasTransitionAt_graph (c : ℕ) :
    HasTransitionAt (moduleWindowLift ρ P 0 (c + 1)) (pushforwardDModule (ρ.ambientInclusion c k))
      (modulePullback (graphLattice ρ 0 (c + 1))) (windowModules ρ P 0 c).ι
      (windowModules ρ P 0 (c + 1)).ι (bottomLift P ρ (c + 1)) (memberFunctor ρ P c.zero_le)
      (memberFunctor ρ P (c + 1).zero_le) (levelInclusion ρ P c)
      (fun A => (StableSystem.iso A.obj.obj c (start_le_of_satakeLevel_le A.property)).hom) :=
  fun T ε => exists_member_transition ρ P T (bottomLift P ρ (c + 1)) ε

variable [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))]

omit [IsAlgClosed k] in
/-- The degree of a fundamental class of the inclusion of windows. -/
theorem degree_eq_stepCodimension {c d : ℕ}
    {γ : Ext (structureModule (ρ.latticeAmbient (c + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj
        (structureModule (ρ.latticeAmbient c k))) d}
    (hγ : IsFundamentalClass γ) : d = stepCodimension ρ c := by
  have := ρ.isClosedImmersion_ambientInclusion c k
  obtain ⟨n, hn⟩ := TopologicalSpace.Opens.mem_iSup.1 ((iSup_dimensionLocus
    (ρ.latticeAmbient c k)).ge (TopologicalSpace.Opens.mem_top
      ((ρ.loopPoint (K := k) c 1).left.base (IsLocalRing.closedPoint k))))
  exact degree_eq_of_isFundamentalClass (ρ.ambientInclusion c k)
    (fun q => (stepCodimension_eq ρ c).symm ▸ ρ.dimensionLocus_le_preimage_ambientInclusion c q) hγ
    (n := n) fun h0 => (h0 ▸ hn : _ ∈ (⊥ : (ρ.latticeAmbient c k).left.Opens))

section Step

variable {hpent : (smoothAssociatorSystem k).IsPentagon}
  (U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal) {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))

/-- The products with the delta object at the windows `(c, c + 1)` are the members one level up by a
normalised step. -/
def HasGraphStep : Prop :=
  HasNormalisedIso (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
    (moduleWindowLift ρ P) (graphMult ρ) (@codimensionKinds _ _ _ _ _ (graphSpace ρ)
      (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
    (fun c => pushforwardDModule (ρ.ambientInclusion c k))
    (fun c => modulePullback (graphLattice ρ 0 c)) (fun c => (windowModules ρ P 0 c).ι)
    (bottomLift P ρ) γ (windowKappa ρ fun b => toPoint (windowSpace ρ 0 b))
    (fun c => stepPointModule ρ c) (L' := fun {_ _} h => memberFunctor ρ P h)
    (fun c A => (StableSystem.iso A.obj.obj c (start_le_of_satakeLevel_le A.property)).hom)
    U (unitMember hone)

end Step

variable [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)

include hG in
/-- The graphs have a normalised step at every level. -/
theorem hasStepAt_graph (hdelta : IsDeltaAtBasePoint ρ P one) (c : ℕ)
    {γ : Ext (structureModule (ρ.latticeAmbient (c + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion c k)).obj
        (structureModule (ρ.latticeAmbient c k))) (stepCodimension ρ c)}
    (hγ : IsFundamentalClass γ) :
    HasStepAt ((moduleWindowLift ρ P c (c + 1)).obj (unitMember hone c)) (moduleWindowLift ρ P 0 c)
      (moduleWindowLift ρ P 0 (c + 1)) (modulePullback (graphComp ρ 0 c (c + 1)))
      (externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
      (fun Z A => classesAlong (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c))
        ((moduleWindowLift ρ P 0 (c + 1)).obj Z)
        (((externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c)).obj
          ((moduleWindowLift ρ P c (c + 1)).obj (unitMember hone c))).obj
            ((moduleWindowLift ρ P 0 c).obj A)))
      (pushforwardDModule (ρ.ambientInclusion c k)) (modulePullback (graphLattice ρ 0 (c + 1)))
      (modulePullback (graphLattice ρ 0 c)) (windowModules ρ P 0 c).ι (bottomLift P ρ c) γ
      (structureModule (graphAmbient ρ c (c + 1))) (stepPointModule ρ c) (jetsDimension k H (2 * c))
      (stepDimension ρ c) :=
  ⟨fun _ _ _ hx => isEven_of_mem_windowKinds hx, fun T ψ hu hn u =>
    exists_windowStep_at ρ c hG P (unitMember hone c)
      (nonempty_lift_unitMember_iso hone hdelta c).some T _ rfl _ rfl ψ _
      (fun Z A => heq_of_eq (coe_windowKinds_step ρ c P Z (unitMember hone c) A).symm) hu hn
      (bottomLift P ρ c) (bottomLift P ρ (c + 1)) γ hγ u⟩

include hG in
set_option maxHeartbeats 1600000 in
-- the level-wise steps are read in the spelling of the system
/-- **The normalised step of the windows on the graphs.** -/
theorem hasGraphStep {hpent : (smoothAssociatorSystem k).IsPentagon}
    (U : (graphClassCategory ρ P (smoothAssociatorSystem k) hpent).pairing.Universal)
    (hdelta : IsDeltaAtBasePoint ρ P one) {d : ℕ → ℕ}
    {γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)}
    (hγ : ∀ n, IsFundamentalClass (γ n)) : HasGraphStep hone U γ := by
  obtain rfl : d = stepCodimension ρ := funext fun c => degree_eq_stepCodimension (hγ c)
  have hi : ∀ Q R, IsIso ((systemPoints k).iota Q R) := isIso_systemPoints_iota
  have hC : ∀ {Q R S : SmoothSpace k} (g : Q ⟶ R) (f : R ⟶ S) (h : Q ⟶ S) (e : g ≫ f = h)
      (K : S.Modules), IsIso (((smoothPullbackSystem k).compMap g f h e).app K) :=
    fun g f h e K =>
      ((transferPullbackCompareIso g.map f.map (congrArg SmoothSpace.Hom.map e)).app K).isIso_hom
  refine hasNormalisedIso (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
    (moduleWindowLift ρ P) (graphMult ρ) (@codimensionKinds _ _ _ _ _ (graphSpace ρ)
      (moduleWindowLift ρ P) (graphMult ρ) fun b => jetsDimension k H (2 * b))
    (fun c => pushforwardDModule (ρ.ambientInclusion c k))
    (fun c => modulePullback (graphLattice ρ 0 c)) (fun c => (windowModules ρ P 0 c).ι)
    (bottomLift P ρ) γ (windowKappa ρ fun b => toPoint (windowSpace ρ 0 b))
    (fun c => stepPointModule ρ c) (L' := fun {_ _} h => memberFunctor ρ P h)
    (fun c A => (StableSystem.iso A.obj.obj c (start_le_of_satakeLevel_le A.property)).hom)
    (OP := fun c => structureModule (graphAmbient ρ c (c + 1)))
    (fun c => spaceKappa (toPoint (graphSpace ρ c (c + 1)))) (unitMember hone)
    (δ := fun c => jetsDimension k H (2 * c)) (ω := stepDimension ρ)
    (fun c => even_jetsDimension_two_mul (k := k) (H := H) c) ?_ ?_ hpent
    (@gradedPre_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
      fun b => jetsDimension k H (2 * b))
    (@gradedPost_mem_codimensionKinds _ _ _ _ _ (graphSpace ρ) (moduleWindowLift ρ P) (graphMult ρ)
      fun b => jetsDimension k H (2 * b))
    (W := graphClassCategory ρ P (smoothAssociatorSystem k) hpent) rfl U
  · intro c
    refine HasStepAt.of_kindsAlong (smoothExternalSystem k) (O := graphSpace ρ)
      (L := moduleWindowLift ρ P) (μ := graphMult ρ) (K := smoothCodimensionClasses)
      (d := fun b => jetsDimension k H (2 * b)) (unitMember hone c)
      (LY := (moduleWindowLift ρ P c (c + 1)).obj (unitMember hone c))
      (L₀ := moduleWindowLift ρ P 0 c) (L₁ := moduleWindowLift ρ P 0 (c + 1))
      (G := modulePullback (graphComp ρ 0 c (c + 1)))
      (B := externalProduct (graphAmbient ρ c (c + 1)) (graphAmbient ρ 0 c))
      (κ := classesAlong (graphComp ρ 0 c (c + 1)) (jetsDimension k H (2 * c)))
      (hasStepAt_graph hone hG hdelta c (hγ c)) rfl rfl rfl rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl HEq.rfl ?_ HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl
    exact classesAlong_heq (Z := graphAmbient ρ 0 (c + 1))
      (W := graphAmbient ρ c (c + 1) ⨯ graphAmbient ρ 0 c) (Q := graphSpace ρ 0 (c + 1))
      (P := ((smoothExternalSystem k).tensor.obj (graphSpace ρ c (c + 1))).obj (graphSpace ρ 0 c))
      (f := graphComp ρ 0 c (c + 1)) (g := graphMult ρ 0 c (c + 1)) rfl rfl HEq.rfl
      (jetsDimension k H (2 * c))
  · exact fun c => hasTransitionAt_graph ρ P c

end SatakePackage.SatakeTheory

end
