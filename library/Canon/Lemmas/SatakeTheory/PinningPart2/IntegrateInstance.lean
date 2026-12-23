import Canon.Lemmas.ClassicalLanglands.Convolution.Assembly.SchubertInput
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.SchubertClauses
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateSectionClosure
import Canon.Lemmas.SatakeTheory.PinningPart2.IntegrateStrata
import Canon.Lemmas.SatakeTheory.SchubertCells.IwahoriDimensions

/-!
# Reaching passes from twisted pairs to the Schubert variety of a sum

Let `θ` and `μ` be dominant and bounded in the levels `N` and `M`. The second projection of pairs
of windows of level `M + N` carries the closure of the pairs `(g, g h)` over the two orbits into
the Schubert variety of `θ + μ`, with sections over each Iwahori cell of it. So when a module on
those pairs has a module `C` as direct image, classes of `C` are classes of it, and one reaches as
soon as the class upstairs does.

## Main results

* `SatakeTheory.mul_mem_closure_arcOrbit_add`
* `SatakeTheory.exists_addEquiv_reaches_pairSnd`
-/

noncomputable section

universe w u

open CategoryTheory Limits Abelian AlgebraicGeometry TopologicalSpace DerivedCategory HopfAlgebra
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsSatake
  ClassicalLanglands.ProperComparison

open AlgebraicGeometry (LoopGroup ArcGroup)

namespace SatakeTheory

open MatrixRealisation

attribute [local instance] zariskiTopologyPoints smooth_latticeAmbient isProper_latticeAmbient
  sectionsAlgebra SheafOfModules.hasExt smooth_ambientPair

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) (P : BorelTorus k H X)

include hG in
/-- A product of loops over two orbits lies over the closure of the orbit of the sum. -/
theorem mul_mem_closure_arcOrbit_add {l m : X →+ ℤ} (hl : P.IsDominant l) (hm : P.IsDominant m)
    {g h : LoopGroup k H k}
    (hg : loopQuotientPoint k H (CommAlgCat.of k k) g ∈ P.arcOrbit l)
    (hh : loopQuotientPoint k H (CommAlgCat.of k k) h ∈ P.arcOrbit m) :
    loopQuotientPoint k H (CommAlgCat.of k k) (g * h) ∈ closure (P.arcOrbit (l + m)) := by
  have := hG.1
  have := hG.2
  have : NeZero (2 : k) := ⟨two_ne_zero⟩
  obtain ⟨ι, _, D, b, F, n, _, V, ν, htor, -, hsurj, _, hev, -, -, -, -, hpos, hgen, hν⟩ :=
    P.exists_latticeModel hG
  have hdim := fun l m hm => P.semiInfiniteOrbit_inter_closure_arcOrbit hG l (m := m) hm
  obtain ⟨w, O, -⟩ := P.exists_orbitOrder hG (fun _ h => P.closure_arcOrbit_eq hG h)
    (fun l m hm h => (hdim l m hm).1.1 h) fun l σ hl hσ hlow => by
      obtain ⟨Y, e, U, -, hYp, -⟩ :=
        HopfAlgebra.BorelTorus.exists_schubertVariety_arcOrbit hev htor hsurj hpos V hgen hν hl
      have : IsProper Y.hom := hYp.isProper
      have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
      exact P.subsingleton_lowest hG hl hσ hlow e fun ν => hdim ν l hl
  have h' := O.image_subset_closure hl hm
    ⟨_, ⟨g, h, subset_closure hg, subset_closure hh, rfl⟩, rfl⟩
  rwa [convolutionMul_point] at h'

variable (ρ : MatrixRealisation k H)
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {θ μ : X →+ ℤ} (hθ : P.IsDominant θ) (hμ : P.IsDominant μ)
  {M N : ℕ} (hbθ : ρ.IsBounded N (P.loopPoint θ)) (hbμ : ρ.IsBounded M (P.loopPoint μ))

set_option maxHeartbeats 2000000 in
-- each mention of the operations synthesises the instances of the family of holonomic complexes
include hG hθ hμ hbθ hbμ in
/-- **Reaching passes to the Schubert variety of the sum.** -/
theorem exists_addEquiv_reaches_pairSnd
    {A : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k))}
    (hA : IsHolonomicDModule A)
    {C : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (M + N) k))}
    (h : IsDirectImage
      (prod.snd : ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k ⟶ _) A C)
    (hA₀ : ∀ x, x ∉ closure (pairPoints ρ P (M + N) (M + N) θ μ) →
      IsZero ((SheafOfModules.stalkAb _ x).obj A))
    {d n : ℕ} (hd : closure (pairPoints ρ P (M + N) (M + N) θ μ) ⊆
      dimensionLocus (ρ.latticeAmbient (M + N) k ⨯ ρ.latticeAmbient (M + N) k) (d + n))
    (hn : ρ.schubertVariety P (M + N) (θ + μ) ⊆ dimensionLocus (ρ.latticeAmbient (M + N) k) n)
    (p : ℕ) :
    ReachesThrough A C
      (isClosed_closure (s := pairPoints ρ P (M + N) (M + N) θ μ)).isLocallyClosed
      (isClosed_closure (s := ρ.schubertPoints P (M + N) (θ + μ))).isLocallyClosed
      (d + n) n (p + d) p := by
  have := hG.1
  obtain ⟨ι, _, D, b, F, htor, hroot, hsurj, _, hev, -, -, -, -, -⟩ := P.exists_cellDatum hG
  let Fw := fun j => (FDComod.exists_weightFrame P.torus (ρ.isComatrix j)).some
  obtain ⟨hfin, o, S, m, hcell, -, -, hclosed, hunion⟩ :=
    exists_iwahoriStrata (N := M + N) (b := b) hG P ρ hev htor F hroot hsurj Fw
  have hdom : P.IsDominant (θ + μ) := fun α hα => add_nonneg (hθ α hα) (hμ α hα)
  have hbsum : ρ.IsBounded (M + N) (P.loopPoint (θ + μ)) := by
    have h := isBounded_mul ρ hbθ hbμ
    rwa [← P.loopPoint_add, add_comm N M] at h
  have hne : (ρ.schubertPoints P (M + N) (θ + μ)).Nonempty :=
    ⟨_, P.loopPoint (θ + μ), ⟨hbsum, 1, by simp⟩, rfl⟩
  obtain ⟨T, hT, hTmem⟩ := hunion (closure (P.arcOrbit (θ + μ))) isClosed_closure
    fun l x hx hxs => mem_closure_arcOrbit_of_mem_cell (b := b) hG P hev htor hdom hx hxs
  have hTV : S.closedUnion T = ρ.schubertVariety P (M + N) (θ + μ) :=
    hT.trans (schubertVariety_eq_closure_levelPoints hG P ρ hne).symm
  have hle : closure (pairPoints ρ P (M + N) (M + N) θ μ) ⊆
      toSchemeHom (pairSnd ρ (M + N) (M + N)) ⁻¹' S.closedUnion T := by
    refine closure_minimal ?_
      ((S.isClosed_closedUnion T).preimage (toSchemeHom (pairSnd ρ _ _)).continuous)
    rintro _ ⟨⟨g, h⟩, ⟨-, hgh, hg, hh⟩, rfl⟩
    rw [Set.mem_preimage, hT]
    refine subset_closure ⟨g * h, ⟨hgh, mul_mem_closure_arcOrbit_add hG P hθ hμ hg hh⟩, ?_⟩
    exact (congrArg (fun f => f.left.base (IsLocalRing.closedPoint k))
      (prod.lift_snd (ρ.loopPoint (M + N) g) (ρ.loopPoint (M + N) (g * h)))).symm
  have Q : HolonomicPreservation.{w} k := holonomicPreservation
  obtain ⟨φ⟩ := IsDirectImage.nonempty_holPush_iso Q (f := pairSnd ρ (M + N) (M + N)) h hA
  have key : ∀ {K : Set (ρ.latticeAmbient (M + N) k).left} (hK : IsLocallyClosed K),
      S.closedUnion T = K → ReachesThrough A C
        (isClosed_closure (s := pairPoints ρ P (M + N) (M + N) θ μ)).isLocallyClosed hK
        (d + n) n (p + d) p := by
    rintro K hK rfl
    refine exists_addEquiv_reaches_of_strata Q (pairSnd ρ (M + N) (M + N)) hA φ
      ⟨_, isClosed_closure (s := pairPoints ρ P (M + N) (M + N) θ μ)⟩ hd hA₀ S hcell T
      (hTV.le.trans hn) hle (fun a ha Ω V i hi hr => ?_) p
    obtain ⟨a', hba, hsub⟩ :=
      exists_pairPoints_subset_closure hG P ρ hθ hμ hbθ hbμ ((hTmem a).1 ha)
    obtain ⟨σ, -, hσi, hσ⟩ := exists_section_iwahoriStratum P ρ hev htor a.2 hba
      (S.isLocallyClosed a) (hclosed a) Ω V i hi hr
    exact ⟨σ, hσi, hσ.trans hsub⟩
  exact key _ hTV

end SatakeTheory

end
