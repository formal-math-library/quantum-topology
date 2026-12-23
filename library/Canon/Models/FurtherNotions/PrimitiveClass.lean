/-
A primitive class on the affine Grassmannian of a connected reductive group.
-/
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Pinning
import Canon.Lemmas.RootSystem.ReductiveExamples
import Canon.Lemmas.SatakeTheory.ClosedCohomology.Primitive
import Canon.Lemmas.SatakeTheory.CohomologyNotions.WeightBridge
import Canon.Lemmas.SatakeTheory.Fibre.ConvolutionCohomology
import Canon.Lemmas.SatakeTheory.PinningPart2.ClassesOfInputs
import Canon.Lemmas.SatakeTheory.PinningPart2.CohomologyEquivalence
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.TwistedReaches

/-!
# A primitive class on the affine Grassmannian

For a connected reductive group the first Chern class of the determinant line of the adjoint
representation acts on cohomology as a primitive class, whose image in the Lie algebra of the dual
group is the principal nilpotent.

## Main results

* `SatakeTheory.exists_isLieAlgebraImage_principalNilpotent`: the class.
* `SatakeTheory.exists_isPrimitiveClass_slTwo`: the class for `SL₂`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement HopfAlgebra LanglandsSatake

namespace SatakeTheory

attribute [local instance] MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt

/-- **The principal nilpotent is the image of a primitive class**, by which the first Chern class of
the determinant line of the adjoint representation acts. -/
theorem exists_isLieAlgebraImage_principalNilpotent {k : Type u} [Field k] [CharZero k]
    [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {P : Pinning k H X} {O : Type u} [CommRing O] [HopfAlgebra k O]
    [ConnectedSpace (PrimeSpectrum O)] (hGd : IsReductive k O)
    {Pd : Pinning k O (Module.Dual ℤ X)} (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
    {j : Fin ρ.count} (hj : ρ.IsAdjointRepresentation j)
    [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
    [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
    {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
      ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
      (d n)} (hγ : ∀ n, IsFundamentalClass (γ n)) :
    ∃ (_ : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : SymmetricCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : (ρ.cohomology P.toBorelTorus γ).Braided)
      (S : FDComod k O ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Braided)
      (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule) (x : LevelClasses ρ 2),
      let c := ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ)
      IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
        (fun A (l : Module.Dual ℤ X) =>
          ρ.cohomologyWeightPart P.toBorelTorus γ A l.toAddMonoidHom)
        c Pd.torus Pd.principalNilpotent S β ∧
      IsPrimitiveClass ρ γ P.toBorelTorus x ∧ IsActionOf ρ γ P.toBorelTorus x c ∧
      IsLieAlgebraImage ρ γ P.toBorelTorus S β x Pd.principalNilpotent := by
  obtain ⟨M, -, hconv, μ, -, hwtmon, hder, hswap, hpair⟩ :=
    exists_convolution_monoidal_cohomology hG P.toBorelTorus ρ γ hγ
  obtain ⟨sym, hbr, ⟨S, _, β, hS, hIC⟩, -⟩ := exists_pinnedEquivalence_cohomology hG hGd hdual ρ j
    γ hγ (exists_adjoint_cohomologyCupMap_ne_zero hG P.toBorelTorus ρ hγ hj)
    (hwtmon _ fun _ _ => rfl) hder hswap
  let _ : (ρ.cohomology P.toBorelTorus γ).Braided := { μ with braided := hbr }
  obtain ⟨y, hy, η, hη, hi⟩ := (classes_of_step (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG
    hGd hdual hγ (fun _ _ => rfl) hS (fun a x η hη A B => (hpair j a x η hη A B).1) hIC
    fun θ m h0 hθ hcone hmin hm hr => reachesSchubert_add_of_reachesSchubert
      (wt := weightGrading ρ P.toBorelTorus γ hG hγ) hG hGd hdual hγ
      (ρ.commutesWithCup_determinantClass j γ) (fun _ _ => rfl) hS hconv.hasConvolutionMembers hIC
      hθ h0 hcone hmin hm hr).2 2 Pd.principalNilpotent (LinearMap.mem_ker.2 (lie_self _))
    (by rw [Nat.cast_ofNat]; exact principalNilpotent_mem_rhoEigenspace hG hGd hdual)
  have := hS.isEquivalence
  obtain rfl : η = ρ.cohomologyCupMap P.toBorelTorus (ρ.commutesWithCup_determinantClass j γ) :=
    NatTrans.ext (funext fun A => by
      have key (V : FDComod k O) := (cancel_mono (β.hom.app V)).1
        ((hi V).trans (hS.map_endomorphism V).symm)
      let i := S.objObjPreimageIso A
      rw [← cancel_epi ((ρ.cohomology P.toBorelTorus γ).map i.hom), η.naturality,
        NatTrans.naturality, key])
  obtain ⟨x, rfl⟩ := (pairedLevels ρ 2).surjective y
  have hx : IsPrimitiveClass ρ γ P.toBorelTorus x :=
    (isPrimitiveClass_iff hG hγ).2 ⟨hconv, hy, _, hη, hder j⟩
  have hwt : (fun A (l : Module.Dual ℤ X) =>
      ρ.cohomologyWeightPart P.toBorelTorus γ A l.toAddMonoidHom) = fun A l =>
      ρ.closureWeightPart P.toBorelTorus γ A l.toAddMonoidHom := funext₂ fun A _ =>
    ρ.cohomologyWeightPart_eq_closureWeightPart P.toBorelTorus hG γ A _
  exact ⟨M, sym, inferInstance, S, inferInstance, β, x, hwt ▸ hS, hx, (isActionOf_iff _).2 hη,
    (isLieAlgebraImage_iff hG hγ).2 ⟨hS.isEquivalence, hS.isMonoidal, hx, _, hη, hi⟩⟩

/-- Every pinned connected reductive group has a dual one. -/
theorem exists_isDual {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
    [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hG : IsReductive k H) {X : Type u}
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : Pinning k H X) :
    ∃ (O : Type u) (_ : CommRing O) (_ : HopfAlgebra k O) (Pd : Pinning k O (Module.Dual ℤ X)),
      IsReductive k O ∧ ConnectedSpace (PrimeSpectrum O) ∧ P.IsDual Pd := by
  have := hG.1
  obtain ⟨ι, hι, R, hev, _, ⟨F⟩⟩ := hG.exists_rootDecomposition P.torus_surjective fun ξ hξ =>
    hG.mem_range_torusLieHom_of_forall_lie_eq_zero P.torus_surjective P.isMaximalTorus hξ
  obtain ⟨b, -, hb⟩ := F.exists_hasBasedRootDatum (P := P.toBorelTorus)
  obtain ⟨O, _, _, hO, hc, Pd, hPd⟩ := RootPairing.Base.exists_pinning (P := R.flip) k b.flip
  exact ⟨O, _, _, Pd, hO, hc, ι, hι, R, b, hev, hb, hPd⟩

/-- **A primitive class for `SL₂`**, the connected reductive group with the characters `ℤ` and the
simple root `2`: its image in the Lie algebra of the dual group is the principal nilpotent, which is
not zero. -/
theorem exists_isPrimitiveClass_slTwo (k : Type) [Field k] [CharZero k] [IsAlgClosed k] :
    ∃ (H O : Type) (_ : CommRing H) (_ : HopfAlgebra k H) (_ : CommRing O) (_ : HopfAlgebra k O)
      (P : Pinning k H ℤ) (Pd : Pinning k O (Module.Dual ℤ ℤ)) (ρ : MatrixRealisation k H)
      (_ : ∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (_ : ∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k)))
      (d : ℕ → ℕ) (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
        ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
        (d n))
      (_ : MonoidalCategory (ρ.SatakeCategory P.toBorelTorus))
      (_ : (ρ.cohomology P.toBorelTorus γ).Monoidal)
      (S : FDComod k O ⥤ ρ.SatakeCategory P.toBorelTorus) (_ : S.Monoidal)
      (β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule) (x : LevelClasses ρ 2),
      IsReductive k H ∧ ConnectedSpace (PrimeSpectrum H) ∧ P.simpleRoots = {2} ∧ P.IsDual Pd ∧
        (∀ n, IsFundamentalClass (γ n)) ∧ IsPrimitiveClass ρ γ P.toBorelTorus x ∧
        IsLieAlgebraImage ρ γ P.toBorelTorus S β x Pd.principalNilpotent ∧
        Pd.principalNilpotent ≠ 0 := by
  obtain ⟨H, _, _, hG, hc, P, hP⟩ := RootPairing.Base.exists_pinning k IntegralRootDatum.sl2Base
  have hP2 : P.simpleRoots = {2} := by
    rw [← hP.image_support, IntegralRootDatum.sl2Base, IntegralRootDatum.rankOneBase,
      Finset.coe_singleton, Set.image_singleton, IntegralRootDatum.rankOne_root, cond_true]
  obtain ⟨O, _, _, Pd, hO, hcO, hdual⟩ := exists_isDual hG P
  obtain ⟨ρ, j, hj⟩ := exists_isAdjointRepresentation_of_isReductive hG
  have h₁ n := ρ.preservesFiniteLimits_pushforward_ambientInclusion (k := k) n
  have h₂ n := ρ.preservesFiniteColimits_pushforward_ambientInclusion (k := k) n
  choose d γ hγ using fun n => ρ.exists_isFundamentalClass_ambientInclusion (k := k) n
  obtain ⟨M, _, _, S, _, β, x, -, hx, -, hxe⟩ :=
    exists_isLieAlgebraImage_principalNilpotent hG hO hdual hj hγ
  refine ⟨H, O, _, _, _, _, P, Pd, ρ, h₁, h₂, d, γ, M, inferInstance, S, inferInstance, β, x, hG,
    hc, hP2, hdual, hγ, hx, hxe, ?_⟩
  obtain ⟨ι, _, R, b, -, hR, hRd⟩ := hdual
  have h := hR.image_support.trans hP2
  obtain ⟨i, hi, h2⟩ := h.ge (Set.mem_singleton 2)
  have hb : b.support = {i} := Finset.eq_singleton_iff_unique_mem.2
    ⟨hi, fun l hl => R.root.injective ((h.le ⟨l, hl, rfl⟩).trans h2.symm)⟩
  have hs : Pd.simpleRoots = {R.coroot i} := by
    rw [← hRd.image_support]
    show R.coroot '' b.support = _
    rw [hb, Finset.coe_singleton, Set.image_singleton]
  have hv : Pd.principalNilpotent = Pd.rootVector (R.coroot i) := finsum_eq_single _ _ fun α hα =>
    not_not.1 fun h => hα (hs.le ((Pd.rootVector_ne_zero_iff α).1 h))
  rw [hv]
  exact (Pd.rootVector_ne_zero_iff _).2 (hs.ge rfl)

end SatakeTheory

end
