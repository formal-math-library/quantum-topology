import Mathlib.Algebra.EuclideanDomain.Defs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.FibreInstance.StrataChart
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.GraftLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.OrbitLine
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Product
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.Step
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.TwistedLayer
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.SurjInduction.TwistedStrata

/-!
# The step of the induction on reaching cocharacters

Let `θ` be quasi-minuscule and let `μ` reach. Over a stratum of the Schubert variety of `θ` the
twisted pairs are a product in a chart, where a class of lowest degree of the twisted product is
the product of the generators of the lines of the factors. Both reach and parity holds for them,
so the class reaches. So the classes of the products reach and with them `θ + μ`.

## Main results

* `SatakeTheory.twistedProductReaches`
* `SatakeTheory.reachesSchubert_add_of_reachesSchubert`: the step.
-/

set_option maxSynthPendingDepth 3

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  ClassicalLanglands DerivedGeometry LanglandsStatement SatakePackage.LanglandsStatement
  LanglandsSatake SatakePackage.LanglandsSatake HopfAlgebra

open AlgebraicGeometry (LoopGroup ArcGroup JetAlgebra)

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints MatrixRealisation.smooth_latticeAmbient
  MatrixRealisation.isProper_latticeAmbient SheafOfModules.hasExt smooth_prod smooth_ambientPair

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H X}
  {Pd : Pinning k Hd (Module.Dual ℤ X)} (hG : IsReductive k H) (hGd : IsReductive k Hd)
  (hdual : P.IsDual Pd) {ρ : MatrixRealisation k H}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  {γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n)}
  (hγ : ∀ n, IsFundamentalClass (γ n))
  {c : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient n k))
    (structureModule (ρ.latticeAmbient n k)) 2}
  (hc : ρ.CommutesWithCup γ c) [MonoidalCategory (ρ.SatakeCategory P.toBorelTorus)]
  [SymmetricCategory (ρ.SatakeCategory P.toBorelTorus)]
  [(ρ.cohomology P.toBorelTorus γ).Braided]
  {wt : (ρ.cohomology P.toBorelTorus γ).Grading (X →+ ℤ)}
  (hwt : ∀ A l, wt.part A l = ρ.closureWeightPart P.toBorelTorus γ A l)
  {S : FDComod k Hd ⥤ ρ.SatakeCategory P.toBorelTorus} [S.Braided]
  {β : S ⋙ ρ.cohomology P.toBorelTorus γ ≅ FDComod.forgetModule}
  (hS : IsPinnedEquivalence (ρ.cohomology P.toBorelTorus γ)
    (fun A (l : Module.Dual ℤ X) => wt.part A l.toAddMonoidHom)
    (ρ.classCupMap P.toBorelTorus hc) Pd.torus Pd.principalNilpotent S β)

include hG hGd hdual hγ hwt hS in
/-- **The classes of twisted products reach** when the first cocharacter is quasi-minuscule and
the second reaches. -/
theorem twistedProductReaches {θ μ : X →+ ℤ} (hθ : P.IsDominant θ) (h0 : θ ≠ 0)
    (hcone : P.DominanceLE 0 θ) (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ)
    (hμ : P.IsDominant μ) (hμr : ReachesSchubert ρ P.toBorelTorus μ) :
    TwistedProductReaches ρ P.toBorelTorus θ μ := by
  have := hG.1
  obtain ⟨N₁, hN₁⟩ := MatrixRealisation.exists_isBounded ρ (P.loopPoint θ)
  obtain ⟨N₀, hN₀⟩ := hμr
  refine ⟨N₀ + N₁, fun a N ha hN A B hA hB n₁ n he hn s hs v hv => ?_⟩
  have hbθ : ρ.IsBounded N (P.loopPoint θ) := hN₁.mono (by omega)
  have hbμ : ρ.IsBounded a (P.loopPoint μ) := hB.1
  have hbsum : ρ.IsBounded (a + N) (P.loopPoint (θ + μ)) := by
    rw [P.toBorelTorus.loopPoint_add, add_comm a N]
    exact isBounded_mul ρ hbθ hbμ
  obtain ⟨m, hm⟩ := exists_schubertVariety_subset_dimensionLocus hG P.toBorelTorus ρ hμ hbμ
  have hK := closure_pairPoints_subset_dimensionLocus hG hθ hμ hbsum he hn
  have hT := isHolonomicDModule_twistedProduct hG P.toBorelTorus ρ hθ hμ hA hB
  have hA₀ := isZeroOn_compl_closure_bounded hG P.toBorelTorus ρ hθ hbθ hA
  obtain ⟨i, hi, hfin, ord, St, T, hTeq, hmem, ⟨ι, hι, D, b, F, hred, hev, htor, hroot, hcl⟩,
    hfirst⟩ := exists_lowest_class_open hG hGd hdual hγ hc hwt hS hθ h0 hcone hmin hA he
  refine reaches_pairPoints_of_strata P.toBorelTorus ρ St T hTeq v (s + n₁) fun l hl hne => ?_
  have hlθ : St.stratum l ⊆ ρ.schubertVariety P.toBorelTorus (a + N) θ := fun x hx =>
    hTeq.subset (St.mem_closedUnion.2 ⟨l, hl, hx⟩)
  obtain ⟨R, _, _, _, _, _, u, _, e, _, j, _, hsub, -, hrange, hpre, hiso⟩ :=
    exists_cellEmbedding_stratum hG P.toBorelTorus ρ (M := a) hbθ ((hmem l).1 hl)
      (St.isLocallyClosed l) ⟨ι, hι, D, b, F, hred, hev, htor, hroot, hcl l⟩
  -- the open has one dimension
  have hU : dimensionLocus (parameterSpace (k := k) R) n₁ = ⊤ := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, rfl⟩ := hsub hx
    have hclopen : IsClopen (u.left ⁻¹'
        (dimensionLocus (ρ.latticeAmbient (a + N) k) n₁ : Set (ρ.latticeAmbient (a + N) k).left)) :=
      ⟨(Semipurity.isClosed_dimensionLocus n₁).preimage u.left.continuous,
        (dimensionLocus _ n₁).isOpen.preimage u.left.continuous⟩
    refine eq_top_iff.2 fun z _ => preimage_dimensionLocus_le u n₁ ?_
    exact (hclopen.eq_univ ⟨y, he (hlθ hx)⟩).ge (Set.mem_univ z)
  have := (smoothSeparated_baseOver (k := k) R).2.1
  have := (smoothSeparated_baseOver (k := k) R).2.2
  obtain ⟨α, hα, hα₀, hαr, hαp, hαs⟩ := hfirst l hl u hU hsub
  obtain ⟨θT⟩ := hiso A B
    (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P.toBorelTorus ρ hθ hA) hA₀
    (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hG P.toBorelTorus ρ hμ hB)
  have hjZ := hpre _ _ (closure (pairPoints ρ P.toBorelTorus (a + N) (a + N) θ μ))
    (St.isLocallyClosed l)
    (hlθ.trans (schubertVariety_subset_closure_bounded hG P.toBorelTorus ρ hbθ))
    (isClosed_closure (s := ρ.schubertPoints P.toBorelTorus a μ))
    (closure_mono fun _ ⟨g, hg, e⟩ => ⟨g, hg.1, e⟩) isClosed_closure
    fun y hy hyl x hfst => mem_closure_pairPoints_iff hG P.toBorelTorus ρ hμ hbθ hbμ hθ hy
      (hlθ hyl) x hfst
  obtain ⟨i', hi', β', hβ, hβ₀, hβr, hβp, hβs⟩ := exists_lowest_class_image hG P.toBorelTorus ρ
    hμ hB e hm (fun r w hr hw => hN₀ a (by omega) m B hB hm r w hr hw)
    (image_schubertVariety_subset_dimensionLocus hG P.toBorelTorus ρ hμ hbμ j hsub hjZ hU hK hne)
  exact ⟨fun q hq => subsingleton_ext_twistedLayer P.toBorelTorus ρ j (St.isLocallyClosed l) hsub
      hjZ hU hA hB hrange θT hi hi' hαp hβp hs hq,
    reaches_twistedLayer hG P.toBorelTorus ρ hθ hμ hbθ hbμ j (St.isLocallyClosed l) hsub hjZ hU hK
      hA hB hrange θT hi hi' hne hlθ hα hα₀ hαr hαs hβ hβ₀ hβr hβs hT
      (isZero_stalkAb_twistedProduct hG P.toBorelTorus ρ hθ hμ hbθ hbμ hA hB) hs v hv⟩

include hG hGd hdual hγ hwt hS in
/-- **Reaching survives the addition of a quasi-minuscule cocharacter.** -/
theorem reachesSchubert_add_of_reachesSchubert
    (hM : ρ.HasConvolutionMembers P.toBorelTorus)
    (hIC : ∀ l : Module.Dual ℤ X, P.IsDominant l.toAddMonoidHom → ∀ V : FDComod k Hd,
      Simple V → Pd.IsHighestWeight V l →
        ρ.IsIntersectionCohomologySystem P.toBorelTorus l.toAddMonoidHom (S.obj V))
    {θ μ : X →+ ℤ} (hθ : P.IsDominant θ) (h0 : θ ≠ 0) (hcone : P.DominanceLE 0 θ)
    (hmin : ∀ l, P.IsDominant l → P.DominanceLE l θ → l = 0 ∨ l = θ)
    (hμ : P.IsDominant μ) (hμr : ReachesSchubert ρ P.toBorelTorus μ) :
    ReachesSchubert ρ P.toBorelTorus (θ + μ) :=
  reachesSchubert_add hG hGd hdual hγ wt hwt hS hIC hθ hμ fun _ _ hA hB =>
    exists_reaches_member_tensor hG hM hθ hμ
      (twistedProductReaches hG hGd hdual hγ hc hwt hS hθ h0 hcone hmin hμ hμr) hA hB

end SatakePackage.SatakeTheory

end
