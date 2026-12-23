import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Semisimple.UnitExtensions
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ActionDetection
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Vanishing
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.ThetaApexClasses
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.SchubertCells.ClosedUnionClasses

/-!
# A class that kills a lowest class is zero on the Schubert variety

Let an object of the Satake category be `IC_μ` on a level where its lowest classes reach the
classes with supports in the Schubert variety of `μ`. A class on the affine Grassmannian whose
action kills a non-zero class of degree `-⟨2ρ, μ⟩` of that level restricts to zero on the Schubert
variety: below that degree semipurity leaves no classes with supports there, and from it on the
class reaches all of them.

## Main results

* `SatakeTheory.Paired.IsActionOf.restriction_schubertVariety_eq_zero`
-/

noncomputable section

universe t w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry TopologicalSpace
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  SatakePackage.LanglandsSatake Semipurity

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- Restrictions of classes in groups of extensions that are zero go to zero. -/
theorem apply_precomp_eq_zero_of_subsingleton {k : Type t} [Field k] {C : Type v} [Category.{u} C]
    [Abelian C] [Linear k C] [HasExt.{w} C] {A B O : C} (f : A ⟶ B) {r : ℤ} {V : Type*}
    [AddCommGroup V] [Module k V] (φ : IntExt A O r →ₗ[k] V)
    (h : ∀ s, Subsingleton (Ext.{w} B O s)) (c : IntExt B O r) :
    φ (IntExt.precomp (k := k) f O r c) = 0 := by
  rw [show c = 0 from funext fun s => (h s.1).elim _ _, map_zero, map_zero]

/-- Semipurity for the part `O_n` of the structure module. -/
theorem subsingleton_ext_structureModuleOfDim_of_topologicalKrullDim_le {k : Type u} [Field k]
    [CharZero k] {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom] [NoetherianSpace Z.left]
    {T : Set Z.left} (hT : IsLocallyClosed T) {n e : ℕ} (hTn : T ⊆ dimensionLocus Z n)
    (hdim : topologicalKrullDim T ≤ (e : ℕ)) {q : ℕ} (hq : q + 2 * e < 2 * n) :
    Subsingleton (Ext.{u} ((extendByZero hT).obj (structureModuleOfDim Z n))
      (structureModuleOfDim Z n) q) := by
  have := subsingleton_ext_of_topologicalKrullDim_le hT hTn hdim hq
  obtain ⟨E⟩ := nonempty_linearEquiv_ext_structureModuleOfDim (k := k)
    (M := structureModuleOfDim Z n) hT hTn q
  have := isIso_map_sectionsSupportedInι hT hTn
  let i := (extendByZero hT).map (sectionsSupportedInι (structureModule Z) (dimensionLocus Z n))
  refine E.toEquiv.subsingleton_congr.2 ⟨fun v w => ?_⟩
  rw [← Ext.mk₀_id_comp v, ← Ext.mk₀_id_comp w, ← IsIso.hom_inv_id i,
    ← Ext.mk₀_comp_mk₀_assoc, ← Ext.mk₀_comp_mk₀_assoc,
    Subsingleton.elim ((Ext.mk₀ (inv i)).comp v (zero_add q))
      ((Ext.mk₀ (inv i)).comp w (zero_add q))]

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : HopfAlgebra.IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X} {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  {a : ℕ} {x : Paired.LevelClasses ρ a} {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ}
  (hγ : ∀ n, IsFundamentalClass (γ n)) (hact : Paired.IsActionOf ρ γ P x η) {μ : X →+ ℤ}
  (hμ : P.IsDominant μ)

set_option maxHeartbeats 1000000 in
-- compositions of extensions in integer degrees are compared by unfolding
include hG hγ hact hμ in
/-- **A class whose action kills a non-zero class of lowest degree of `IC_μ` is zero on the
Schubert variety of `μ`**, at a level where these classes reach. -/
theorem Paired.IsActionOf.restriction_schubertVariety_eq_zero (A : ρ.SatakeCategory P) {N : ℕ}
    (hn : StableSystem.start A.obj ≤ N) (hsat : ρ.IsSatakeModule P N (StableSystem.obj A.obj N))
    (hIC : ρ.IsIntersectionCohomology P N μ (StableSystem.obj A.obj N))
    (hN : ∀ (n : ℕ) (s : ℕ)
      (v : Ext (structureModuleOfDim (ρ.latticeAmbient N k) n) (StableSystem.obj A.obj N) s),
      ρ.schubertVariety P N μ ⊆ dimensionLocus (ρ.latticeAmbient N k) n →
      (s : ℤ) + μ P.twoRho = n → v ≠ 0 →
      Reaches (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed v
        (structureModuleOfDim (ρ.latticeAmbient N k) n))
    (h : (pointPushforward (ρ.latticeAmbient N k) (-μ P.twoRho)).obj (StableSystem.obj A.obj N))
    (hne : h ≠ 0) (h0 : (η.app A).hom (levelClass ρ γ P A hn (-μ P.twoRho) h) = 0)
    (i : extendByZero (R := differentialOperatorSheaf (ρ.latticeAmbient N k))
        (isClosed_grassmannianPart ρ N).isLocallyClosed ⟶
      extendByZero (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed)
    (m : ℕ) (c : IntExt ((extendByZero
        (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed).obj
      (structureModuleOfDim (ρ.latticeAmbient N k) m))
      (structureModuleOfDim (ρ.latticeAmbient N k) m) ((m : ℤ) - ((a : ℤ) - m))) :
    (x N m).1 (IntExt.precomp (k := k) (i.app (structureModuleOfDim (ρ.latticeAmbient N k) m))
      (structureModuleOfDim (ρ.latticeAmbient N k) m) _ c) = 0 := by
  obtain ⟨n₀, hn₀⟩ := exists_schubertVariety_subset_dimensionLocus hG P ρ N hμ
    (ρ.isIrreducible_schubertCell hG P hμ hIC.1)
  by_cases hm : m = n₀
  swap
  · exact apply_precomp_eq_zero_of_subsingleton _ _
      (subsingleton_ext_structureModuleOfDim_of_disjoint
        (M := structureModuleOfDim (ρ.latticeAmbient N k) m)
        (isClosed_closure (s := ρ.schubertPoints P N μ)).isLocallyClosed
        (Set.disjoint_left.2 fun y hy hym => hm (dimensionLocus_unique hym (hn₀ hy)))) c
  subst hm
  have hstalk := fun y => isZero_stalkAb_of_notMem_dimensionLocus hG P hμ ρ hIC hn₀ (x := y)
  have hdeg : (0 : ℤ) ≤ (m : ℤ) + -μ P.twoRho := by
    by_contra hlt
    have := subsingleton_pointPushforward_of_lt hstalk (lt_of_not_ge hlt)
    exact hne (Subsingleton.elim _ _)
  obtain ⟨p, hp⟩ : ∃ p : ℕ, (p : ℤ) = (m : ℤ) + -μ P.twoRho := ⟨_, Int.toNat_of_nonneg hdeg⟩
  have hv : h m ⟨p, hp⟩ ≠ 0 := fun hz => hne (funext fun n' => funext fun r => by
    rcases eq_or_ne n' m with rfl | hn'
    · obtain ⟨r, hr⟩ := r
      obtain rfl : r = p := by omega
      exact hz
    · exact (subsingleton_ext_structureModuleOfDim_left_of_ne hstalk hn' r.1).elim _ _)
  obtain ⟨e, he⟩ : ∃ e : ℕ, (e : ℤ) = μ P.twoRho :=
    ⟨_, Int.toNat_of_nonneg (twoRho_nonneg_of_isDominant P hμ)⟩
  have : IsLocallyNoetherian (ρ.latticeAmbient N k).left :=
    LocallyOfFiniteType.isLocallyNoetherian (ρ.latticeAmbient N k).hom
  have : CompactSpace (ρ.latticeAmbient N k).left :=
    QuasiCompact.compactSpace_of_compactSpace (ρ.latticeAmbient N k).hom
  have : IsNoetherian (ρ.latticeAmbient N k).left := { }
  have hdim := ρ.topologicalKrullDim_schubertVariety_le hG P hμ
    ((ρ.schubertPoints_nonempty_iff P).2 hIC.1) he
  exact restriction_eq_zero_of_closedCup_eq_zero isClosed_closure i (x N) h
    ((hact.isCupProduct_zero_of_app_eq_zero hγ A hn hsat _ h h0).symm.trans (map_zero _)) m
    ⟨p, hp⟩ (hN m p (h m ⟨p, hp⟩) hn₀ (by omega) hv)
    (fun r hr => subsingleton_ext_structureModuleOfDim_of_topologicalKrullDim_le _ hn₀ hdim
      (by simp only at hr; omega)) c

end SatakePackage.SatakeTheory

end
