import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.ApartCover
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.CanonicalSlice
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ChainHoms

/-!
# Chains with the canonical root cover lattices

The chains with an isomorphism from the canonical root have the maps of their modifications, and
every modification by a loop of the level comes from one smooth locally.  So they cover the closed
part of the lattices of the level.

## Main results

* `SatakeTheory.HeckeSlices.coversLocus_canonicalLoops`: the modifications.
* `SatakeTheory.HeckeSlices.isLocusCover_canonicalWindow`: the lattices.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
  HopfAlgebra SSet InfinityCat
open ClassicalLanglands LanglandsStatement LanglandsSpectral LanglandsTheory DerivedGeometry
open DerivedGeometry.ClassicalPrestack
open LanglandsStatement.HeckeActionOperad LanglandsTheory.Hecke
open SatakeTheory.CoarseFunctor SatakeTheory.OpenWindow SatakeTheory.Tori SatakeTheory.Transforms
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre

namespace SatakeTheory.HeckeSlices

/-- Points have square roots of a line smooth locally. -/
theorem coversLocus_squareRootGerbeProj {k : Type u} [CommRing k] {W : ClassicalPrestack k}
    (L : StackLine W) : CoversLocus (squareRootGerbeProj L) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ _ p := by
    obtain ⟨_, m, ⟨Q, rfl⟩, hm⟩ := holdsSmoothLocally_squareRoot L a p
    exact ⟨Q, m, hm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- Modifications come from chains smooth locally. -/
theorem coversLocus_chainsToSlice (e : (squareRootGerbe L).obj)
    (x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X) :
    CoversLocus (chainsToSlice e x) Set.univ :=
  (coversLocus_squareRootGerbeProj _).comp
    (coversLocus_of_reachesPoints (isPointEquivalence_chainGerbe e isStep_id fun _ => x).2)

variable [Algebra.FiniteType k H] {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))

omit [IsAlgClosed k] in
/-- The change of the sign of the first root is that of the root on the disc. -/
theorem isNegation_discHom_startCentre (a : (actionFibre L (id : Fin (0 + 1) → Fin (0 + 1))).obj) :
    RootedChainPoint.IsNegation (discHom hG ((startCentre L _).1.app a)) := by
  have hm (D : RootSet (colourDisc hG a).point.chain.operation) : HasMark D 0 :=
    forall_rootSet_of_eq (colourDisc_operation hG a) id (fun D' =>
      have ⟨i, hi⟩ := D'.nonempty
      ⟨i, hi, congrArg Fin.val (Subsingleton.elim (α := Fin 1) i 0)⟩) D
  have : Subsingleton (Fin a.1.chain.operation.src.points.index.card) := by
    have h : a.1.chain.operation = _ := operation_eq ((forgetCurveRoots L _).obj a)
    rw [h]
    exact inferInstanceAs (Subsingleton (Fin 1))
  have : Subsingleton (RootSet (colourDisc hG a).point.chain.operation) :=
    LocalHecke.subsingleton_rootSet (heckeInputs_colourDisc hG a)
  have h := eq_of_postcomp_crossDisc hG
    (g := (discPoint hG _).map ((chainColour hG _).map ((startCentre L _).1.app a)))
    (g' := colourNeg (colourDisc hG a) 0) (discPoint_map_operation hG _ _)
    ((crossDisc_naturality hG _).symm.trans (precomp_startNeg hχ (crossDisc hG a) hm))
  have h' : discHom hG ((startCentre L _).1.app a) = markNeg (colourDisc hG a).point 0 :=
    congrArg RootedColourChain.Hom.point h
  rw [h']
  exact isNegation_markNeg (nonempty_rootSet_colourDisc hG a) hm

section Family

variable [CharZero k] [ConnectedSpace (PrimeSpectrum H)] {hH : IsReductive k H}
  {𝒜 : HalfFormAtlas X} {F : AdjointForm k H}
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ : FactorisationOperation.{u + 1}} {Z : ClassicalPrestack k}
  {K : Z.toBasedCategory ⥤ᵇ (LocalHecke.localFibre hL ρ).toBasedCategory}
  {hK : ∀ z, hasSpinorChart 𝒜 F (K.obj z).1.chain}

/-- **The isomorphisms from the canonical roots** to those of a family are a double cover. -/
theorem isDoubleCover_spinorFamilyRoots {β : Z.baseCenter}
    (hβ : ∀ z, RootedChainPoint.IsNegation (K.map (β.1.app z)).1) :
    IsDoubleCover β (spinorFamilyRoots hH 𝒜 F hL K hK) :=
  isDoubleCover_canonicalRoots hH (eqToIso rfl) (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) hK
    (eqToIso K.w.symm) hβ

/-- Maps on this double cover are what determines maps of chains. -/
theorem bijective_map_spinorFamilyRoots
    {a b : (elementsPrestack Z (spinorFamilyRoots hH 𝒜 F hL K hK)).obj} {Y : Sort*}
    (f : (a.1 ⟶ b.1) → Y) (hf : ∀ y, ∃ c : (K.obj a.1).1.chain ⟶ (K.obj b.1).1.chain,
      (∀ ψ : (K.obj a.1).1 ⟶ (K.obj b.1).1, (RootedChainPoint.toChain k H X).map ψ = c →
        ∃! φ : a.1 ⟶ b.1, (K.map φ).1 = ψ) ∧
      ∀ φ, f φ = y ↔ (RootedChainPoint.toChain k H X).map (K.map φ).1 = c) :
    Function.Bijective fun φ : a ⟶ b => f φ.1 :=
  bijective_map_canonicalRoots hH (eqToIso rfl) (K.toFunctor ⋙ Functor.Fiber.fiberInclusion) hK f hf

end Family

variable [CharZero k] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : IsReductive k H) (𝒜 : HalfFormAtlas X) (F : AdjointForm k H)
  {V : X.left.Opens} {s : Γ(X.left, V)} {hV : IsAffineOpen V} {hs : IsCoordinate X.hom s}
  {e : (squareRootGerbe L).obj}
  {x : specOver (BunPoint.algebra ((squareRootGerbeProj L).obj e)) ⟶ X} {hx : ⊤ ≤ x.left ⁻¹ᵁ V}
  (σ : DiscFrame hV hs hx (bundleAt e).torsor) (ρ : MatrixRealisation k H) (N : ℕ)

/-- The modifications of the chains with charts. -/
abbrev chartedLoops : (chartedChains hG hL hH 𝒜 F σ ρ N).toBasedCategory ⥤ᵇ
    ((loopSliceClass σ).levelPart ρ N).toBasedCategory :=
  restrictPointsLift (X := loopSlice σ) (P := (loopSliceClass σ).level ρ N)
    (hP := (loopSliceClass σ).level_of_hom)
      (restrictPointsLift ((chartedChainsι hG hL hH 𝒜 F σ ρ N).comp (chainsToSlice e x))
        fun z => z.property.2.imp fun _ h => h.2)
    fun z => z.property.2

/-- Modifications by loops of the level come from chains with charts smooth locally. -/
theorem coversLocus_chartedLoops :
    CoversLocus (chartedLoops hG hL hH 𝒜 F σ ρ N) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ ha p := by
    have h : CoversLocus (restrictPointsι (chainsTo e x)
        (fun z => hasSpinorChart 𝒜 F ((chainsDisc hG hL e x).obj z).1.chain) fun {_ z'} φ =>
          hasSpinorChart_of_hom hH hasOneLabel_identity
            (RootedChainPoint.Hom.chain ((chainsDisc hG hL e x).map φ).1)
              (.inl ((chainsDisc hG hL e x).obj z').2)) Set.univ :=
      ⟨fun _ _ => trivial, fun a _ _ p =>
        have ⟨b, m, hb, hm⟩ := holdsSmoothLocally_hasSpinorChart hH hasOneLabel_identity hL
          (chainsDisc hG hL e x) a p
        ⟨⟨b, hb⟩, m, hm⟩⟩
    obtain ⟨z, m, hm⟩ := ((coversLocus_chainsToSlice e x).comp h).exists_smooth a.obj.obj trivial
      ha p
    exact ⟨⟨z.obj, z.property, (sliceClass σ).level_of_hom m a.property⟩,
      ObjectProperty.homMk (ObjectProperty.homMk m), hm⟩

/-- **The isomorphisms from the canonical root** are a double cover. -/
theorem isDoubleCover_chartedChains :
    IsDoubleCover (restrictCentre (L := IsCharted hG hL 𝒜 F σ ρ N) (IsCharted.map hH)
        (actionCentre id e fun _ => x))
      (spinorFamilyRoots hH 𝒜 F hL ((chartedChainsι hG hL hH 𝒜 F σ ρ N).comp (chainsDisc hG hL e x))
        fun z => z.property.1) :=
  isDoubleCover_spinorFamilyRoots fun a => isNegation_discHom_startCentre hG a.obj.1

/-- The modifications of the chains with the canonical root. -/
abbrev canonicalLoops : (canonicalSlice hG hL hH 𝒜 F σ ρ N).toBasedCategory ⥤ᵇ
    ((loopSliceClass σ).levelPart ρ N).toBasedCategory :=
  (elementsProj _ _).comp (chartedLoops hG hL hH 𝒜 F σ ρ N)

/-- **Modifications by loops of the level come from chains with the canonical root** smooth
locally. -/
theorem coversLocus_canonicalLoops :
    CoversLocus (canonicalLoops hG hL hH 𝒜 F σ ρ N) Set.univ :=
  (coversLocus_chartedLoops hG hL hH 𝒜 F σ ρ N).elementsProj_comp
    (isDoubleCover_chartedChains hG hL hH 𝒜 F σ ρ N)

/-- Maps of the lattices of chains with charts are maps of their discs without roots. -/
theorem exists_discChainHom_window {a b : (chartedChains hG hL hH 𝒜 F σ ρ N).obj}
    (y : ((chartedLoops hG hL hH 𝒜 F σ ρ N).comp (sliceWindow σ ρ N)).obj a ⟶
      ((chartedLoops hG hL hH 𝒜 F σ ρ N).comp (sliceWindow σ ρ N)).obj b) :
    ∃ c : (colourDisc hG a.obj.1).point.chain ⟶ (colourDisc hG b.obj.1).point.chain,
      (∀ ψ : (colourDisc hG a.obj.1).point ⟶ (colourDisc hG b.obj.1).point,
        (RootedChainPoint.toChain k H X).map ψ = c →
          ∃! φ : a ⟶ b, discHom hG φ.hom.1 = ψ) ∧
      ∀ φ : a ⟶ b, ((chartedLoops hG hL hH 𝒜 F σ ρ N).comp (sliceWindow σ ρ N)).map φ = y ↔
        (RootedChainPoint.toChain k H X).map (discHom hG φ.hom.1) = c := by
  obtain ⟨μ, hμ, hu⟩ := existsUnique_hom_of_testHom σ
    (z := (chartedLoops hG hL hH 𝒜 F σ ρ N).obj a) (z' := (chartedLoops hG hL hH 𝒜 F σ ρ N).obj b)
      y.1 y.2
  obtain ⟨c, hc, h⟩ := exists_discChainHom hG μ
  refine ⟨c, fun ψ hψ => ?_, fun φ => Iff.trans ⟨fun h => hu _ (congrArg Subtype.val h),
    fun h => CategoryOfElements.ext _ _ _ ((congrArg _ h).trans hμ)⟩ (h φ.hom)⟩
  obtain ⟨φ, hφ, hu⟩ := hc ψ hψ
  exact ⟨ObjectProperty.homMk φ, hφ, fun φ' h => ObjectProperty.hom_ext _ (hu _ h)⟩

/-- A map of the lattices of chains with the canonical root comes from exactly one of chains. -/
theorem bijective_map_canonicalWindow (a b : (canonicalSlice hG hL hH 𝒜 F σ ρ N).obj) :
    Function.Bijective ((canonicalWindow hG hL hH 𝒜 F σ ρ N).map : (a ⟶ b) → _) :=
  bijective_map_spinorFamilyRoots
    (fun φ => ((chartedLoops hG hL hH 𝒜 F σ ρ N).comp (sliceWindow σ ρ N)).map φ)
      (exists_discChainHom_window hG hL hH 𝒜 F σ ρ N)

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (T : BorelTorus k H Λ)

include T

/-- The lattices of the closed part come from chains with the canonical root smooth locally. -/
theorem coversLocus_canonicalWindow : CoversLocus (canonicalWindow hG hL hH 𝒜 F σ ρ N)
    {a | Set.range a.2.left ⊆
      (sliceCompl (bundleAt e) ρ N : Set (sliceAmbient (bundleAt e) ρ N).left)ᶜ} :=
  (coversLocus_sliceWindow σ hH T).comp (coversLocus_canonicalLoops hG hL hH 𝒜 F σ ρ N)

/-- **The chains with the canonical root cover** the closed part of the lattices of the level. -/
theorem isLocusCover_canonicalWindow (hb : Algebra.Smooth k (bundleAt e).algebra) :
    IsLocusCover (canonicalWindow hG hL hH 𝒜 F σ ρ N) {a | Set.range a.2.left ⊆
      (sliceCompl (bundleAt e) ρ N : Set (sliceAmbient (bundleAt e) ρ N).left)} := by
  obtain ⟨⟨Z, hZ, h⟩, -⟩ := isLocusCover_sliceWindow (ρ := ρ) (N := N) σ hH T hb
  exact ⟨⟨Z, hZ, h.comp (coversLocus_canonicalLoops hG hL hH 𝒜 F σ ρ N)⟩,
    bijective_map_canonicalWindow hG hL hH 𝒜 F σ ρ N⟩

end SatakeTheory.HeckeSlices

end
