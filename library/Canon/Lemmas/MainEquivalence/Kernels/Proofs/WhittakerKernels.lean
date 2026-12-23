import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.LocalTheorem
import Canon.Lemmas.MainEquivalence.Hecke.Proofs.SystemKernels

/-!
# The Whittaker crystal and the kernels of irreducible representations

For a dominant coweight `κ`, let `V n` be the irreducible representation of the dual group with
highest weight `n κ`.  The kernel of the dual of `V n` is that of an object of the Satake category,
up to a line on the curve, and the convolution of the Whittaker crystal of `1` with this object
lives on the orbit of `t ^ (n κ)`.

See more: Frenkel–Gaitsgory–Vilonen, *Whittaker patterns*.

## Main results

* `SatakeTheory.MainEquivalence.exists_whittakerKernels`: the kernels and the Whittaker crystal.
-/

noncomputable section

universe w u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry HopfAlgebra LanglandsTheory
  LanglandsSatake LanglandsSpectral LanglandsStatement SSet Simplicial SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine)
open DerivedGeometry.Prestack (QCoh)

namespace SatakeTheory.MainEquivalence

attribute [local instance] CrystalPoint.smooth_of_fullSubcategory
  CrystalPoint.isSeparated_of_fullSubcategory

/-- **The kernels of the duals of irreducible representations** whose highest weights are the
multiples of a dominant weight `κ`.  They come from objects `I n` of the Satake category, whose
convolutions with the Whittaker crystal live on one orbit. -/
theorem exists_whittakerKernels {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H]
    [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    [∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, HasDerivedCategory.{w} (DModule Y.obj)]
    (hG : IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    {P : Pinning k H Λ} {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd)
    {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (hdual : P.IsDual Pd)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {BG : Prestack k}
    {η : classifyingPoints k Hd ⟶ BG.obj} (hη : IsClassifyingStack k Hd η)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    (hS : IsSatakeMap P.toBorelTorus Pd.toBorelTorus η S) (𝒜 : HalfFormAtlas X)
    (F : AdjointForm k H)
    (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
    {ι : Type u} [Finite ι] {Δ : CellDatum k H ι Λ (Λ →+ ℤ)} [Δ.P.IsReduced] {b : Δ.P.Base}
    (R : RootDecomposition P.torus Δ.P) (hΔ : Δ.torus = P.torus) (hb : P.HasBasedRootDatum Δ.P b)
    (hroot : Δ.root = R.rootCurve) (hev : ∀ x l, Δ.P.toLinearMap x l = l x)
    (hpos : P.positiveRoots = Δ.P.root '' {i | b.IsPos i}) (hlpos : ∀ i, i ∈ Δ.lpos ↔ b.IsPos i)
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {κ : Λ →+ ℤ} (hκ : P.IsDominant κ) {V U : ℕ → FDComod.{u, u} k Hd} [∀ n, Simple (V n)]
    [∀ n, ExactPairing (V n) (U n)] (hV : ∀ n, Pd.IsHighestWeight (V n) (n • κ.toIntLinearMap)) :
    ∃ (ρ : MatrixRealisation k H) (_ : IsSelfDual ρ)
      (C : LatticeCrystals ρ (P := ρ.IsSatakeModule P.toBorelTorus)
        (F := fun N => pushforwardDModule (ρ.ambientInclusion N k))
          fun _ _ => isSatakeModule_pushforward ρ hG)
      (E : ∀ Y : (smoothSeparatedFiniteType k).FullSubcategory, DerivedCategory (DModule Y.obj) ⥤
        SSet.hoFunctor.obj (QCoh (CrystalPoint.schemePrestack Y.obj).deRham : SSet.{u + 1}))
      (I : ℕ → ρ.SatakeCategory P.toBorelTorus)
      (w : sheafColours (framedChains k H 1).deRham)
      (Φ : ℕ → sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham),
      (∀ Y, IsCrystalComparison Y (E Y)) ∧ C.crystal = levelCrystal ρ P.toBorelTorus E ∧
      (∀ n, ∃ m, ρ.IsIntersectionCohomologySystem P.toBorelTorus m (I n) ∧
        P.toBorelTorus.grassmannianPoint (-(n • κ)) ∈ P.toBorelTorus.arcOrbit m) ∧
      (∀ n, IsKernelUpToLine hL η S (U n)
        ((rootedCrystals hG 𝒜 F hasOneLabel_identity hL startEnd).obj
          ((C.toCrystals (.id (loopPrestack k H (Fin 2)).toBasedCategory) 0 1 k).obj (I n)))) ∧
      IsWhittakerCrystal Δ b b.height ((toSheafColours _).obj (hoObj e)) 0 w ∧
      (∀ n, IsConvolution C (I n) 1 (Φ n)) ∧
      ∀ n, zeroColours (Kashiwara.avoiding (framedChains k H 1)
        {Q | ∃ z, Nonempty ((orbitPoint Δ b b.height (n • κ)).obj z ⟶ Q)}) ((Φ n).obj w) := by
  have := hG.1
  have := hGd.1
  obtain ⟨ρ, hρ, hss, _, C, _, _, _, _, ⟨_, _⟩, hM, ⟨ψ, psi, hψ, hev', hn, has, hpsi⟩, hI⟩ :=
    exists_satakeEquivalence hG hGd hdual
  have hdec := isSumOfIntersectionCohomologyAtLevels hG P.toBorelTorus ρ hss
  obtain ⟨E, hE, hloc, hpull, hEc, hE₀, hext, -⟩ := exists_monoidal_isCrystalComparison.{w} k
  obtain ⟨K, hK⟩ := exists_latticeCrystals hG hdec hE hloc hpull
  have hKM := hasUniversalProduct hG hE hloc hpull hext.takesExternalProducts hρ hK hM
    (MatrixRealisation.isSumOfIntersectionCohomology_of_level hG P.toBorelTorus ρ hdec)
  have hU (n : ℕ) : Simple (U n) :=
    let _ : HasRightDual (V n) := ⟨U n⟩
    simple_rightDual hGd.isSemisimple_comod (V := V n)
  choose Φ hΦ using fun n => exists_isConvolution hG K (C.obj (U n)) 1
  obtain ⟨w, hw⟩ := exists_isWhittakerCrystal hG R hroot hev hΔ hlpos
    ((toSheafColours _).obj (hoObj e)) 0
  have hκ' (n : ℕ) : (n • κ.toIntLinearMap).toAddMonoidHom = n • κ := rfl
  choose l hl using fun n => ((representationsOfReductiveGroups_proved k Hd (Module.Dual ℤ Λ) hGd
    Pd.toBorelTorus).2.1 _ (hU n)).2.1.exists
  refine ⟨ρ, hρ, K, E, fun n => C.obj (U n), w, Φ, hE, hK, fun n => ⟨_, hI _ _ (hU n) (hl n), ?_⟩,
    fun n => isKernelUpToLine_system hG 𝒜 F hL hGd hE hloc hpull hEc hE₀ hext hdual hη hρ hss C hM
      hψ hev' hn has hpsi hI hK hS (hU n), hw, hΦ, fun n => ?_⟩
  · obtain ⟨a, ha⟩ := hdual.exists_loopPoint_neg_eq hG hGd (hV n) (hl n)
    rw [hκ' n] at ha
    exact ⟨a, loopQuotientPoint_ground_eq_iff.2 ⟨a⁻¹, by rw [ha, map_inv, inv_mul_cancel_left]⟩⟩
  have hl' := exists_tpow_neg_eq hG hev hΔ hGd hdual (hV n) (hl n)
  rw [hκ' n] at hl'
  obtain ⟨W, hW⟩ := exists_isWhittakerCrystal hG R hroot hev hΔ hlpos
    ((toSheafColours _).obj (hoObj e)) (n • κ)
  obtain ⟨N, -, ⟨i⟩⟩ := nonempty_convolution_iso hG hE hloc hpull hE₀ hρ hK R hroot hev hΔ hpos
    hlpos hb hKM hGd hdual C (fun l _ V hV hl => hI l V hV hl) he hw
    (fun α hα => nsmul_nonneg (hκ α hα) n) hW (isDominant_of_isHighestWeight hG hGd hdual (hl n))
    (hI _ _ (hU n) (hl n)) hl' (hΦ n)
  exact (zeroColours _).prop_of_iso i.symm
    (zeroColours_tensor_left mem_avoiding_of_hom hW.zeroColours _)

end SatakeTheory.MainEquivalence

end
