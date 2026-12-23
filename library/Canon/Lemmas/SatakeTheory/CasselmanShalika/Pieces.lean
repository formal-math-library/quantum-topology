import Canon.Lemmas.LanglandsSatake.Exact.IntersectionCostalk
import Canon.Lemmas.SatakeTheory.CasselmanShalika.AffinePieces
import Canon.Lemmas.SatakeTheory.CasselmanShalika.FamilyArcs
import Canon.Lemmas.SatakeTheory.CasselmanShalika.OrbitCostalk

/-!
# Cohomology of twisted products on pieces of strata

Let the first factor of a twisted product be the intersection cohomology module of the orbit of
`t^ν`.  On an affine piece of the intersection of a semi-infinite orbit, other than that of `t^ν`,
with an orbit the twisted cohomology in the second factor is in degrees above a given bound for the
coefficients of the second factor.

## Main result

* `SatakeTheory.isGE_push_arcCohomology_of_stratum`: the bound.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison PositiveGradedBialgebra
  DerivedCategory
open SatakeTheory.OneLabel

namespace SatakeTheory

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} (hH : IsReductive k H) {ρ : MatrixRealisation k H} {N : ℕ} {ν : X →+ ℤ}
  {R : CommAlgCat.{u} k}

include hH in
/-- **The level of a family** in the closure of an orbit is that of the orbit. -/
private theorem hasLevel_of_range_subset [_root_.IsReduced R] [Algebra.FiniteType k R] {M : ℕ}
    (hN : ρ.IsBounded N (P.loopPoint ν)) (hNM : N ≤ M) {g : LoopGroup k H R} (h : HasLevel ρ M g)
    (hg : Set.range (loopPointOver h).left ⊆ ρ.schubertVariety P M ν) : HasLevel ρ N g := by
  refine hasLevel_of_forall fun ψ => hasLevel_iff_isBounded.2 ?_
  have hne {L : ℕ} (hL : ρ.IsBounded L (P.loopPoint ν)) : (ρ.schubertPoints P L ν).Nonempty :=
    ⟨_, P.loopPoint ν, ⟨hL, 1, by simp⟩, rfl⟩
  obtain ⟨g', ⟨hg', hc⟩, he⟩ := (ρ.schubertVariety_inter_closedPoints hH P
    (hne (isBounded_mono ρ hNM hN))).subset
      ⟨hg ⟨_, loopPointOver_closedPoint h ψ⟩, ρ.isClosed_loopClosedPoint _⟩
  rw [ρ.loopClosedPoint_eq_iff_class hH P hg' (hasLevel_iff_isBounded.1 (h.map ψ))] at he
  obtain ⟨g'', hg'', he'⟩ := ρ.exists_isBounded_of_mem_closure hH P (hne hN) hc
  exact ρ.isBounded_of_class_eq hH P (he'.trans he) hg''

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_algebraVariety

variable [P.radical.IsHopfIdeal k] [Algebra.Smooth k H] [IsDomain H]
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (I : HolonomicInputs Q) (E : ExponentialTwists Q)
  {l μ η : X →+ ℤ} {a m₀ : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m₀))}
  (hu : IsUniversalArc P.radicalGrading l u)
  {f : P.simpleRoots → H ⧸ P.radical} (hf : ∀ α, f α ∈ P.radicalGrading α.1)
  (hf₀ : ∀ α, f α ≠ 0) (hl : P.IsDominant l) (hl₀ : ∀ α ∈ P.simpleRoots, 0 < l α)
  (h₀ : HasLevel ρ (a + N) (P.movedArc l 0 u))
  (hμ : ∀ (S : CommAlgCat.{u} k) (n : Points k (H ⧸ P.radical) (PowerSeries S)),
    HasLevel ρ a (P.movedArc l μ n))
  {V : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hV : IsHolonomicDModule V) (hVν : ρ.IsIntersectionCohomology P (a + N) ν V)
  (hV₀ : IsZeroOn V ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
    isClosed_closure.isOpen_compl⟩)
  {W : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hW : IsHolonomicDModule W)
  (hinv : IsInvariantAlong (ρ.ambientAction a) (ρ.ambientProjection a (JetAlgebra k H (2 * a))) W)
  (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj V).obj W))

include hH hu hf hf₀ hl hl₀ hV hVν hV₀ hinv I in
/-- **Cohomology on a piece in one stratum.** -/
theorem isGE_push_arcCohomology_of_stratum (hν : P.IsDominant ν) (hη : P.IsDominant η)
    (hN : ρ.IsBounded N (P.loopPoint ν)) (hne : μ ≠ ν) (hlμ : P.IsDominant (l + μ))
    (hfar : P.IsFar (l + μ) (-μ) ν) {β : ℤ}
    (hb : P.IsDominant μ → ((coefficient E (BorelTorus.arcResidue f l u) (hμ _ u)).obj
      (moduleComplex (ambientVariety ρ a) hW)).obj.IsGE (β + μ P.twoRho))
    {c : PairChart ρ a N} (hc : c.IsProductChart) {Y : SmoothVariety k}
    (y : Y ⟶ ambientVariety ρ (a + N)) [IsImmersion (toSchemeHom y)] [IsAffine Y.obj.left]
    [IrreducibleSpace Y.obj.left]
    (hy : Set.range (toSchemeHom y) ⊆
      ρ.semiInfiniteCell P (a + N) μ ∩ ρ.schubertCell P (a + N) η)
    (hyν : Set.range (toSchemeHom y) ⊆ ρ.schubertVariety P (a + N) ν)
    (hyc : Set.range (toSchemeHom y) ⊆ Set.range c.lattice.left) :
    ((Q.holPush (toPoint Y)).obj ((Q.holPull y).obj
      ((arcCohomology E f h₀).obj (pairComplex hE)))).obj.IsGE (β + 1) := by
  classical
  obtain ⟨R, hR, ⟨e⟩⟩ := exists_algebraVariety_iso Y
  let x : algebraVariety R ⟶ ambientVariety ρ (a + N) := e.hom ≫ y
  have hx : Set.range (toSchemeHom x) ⊆ Set.range (toSchemeHom y) := by
    rintro _ ⟨z, rfl⟩
    exact ⟨toSchemeHom e.hom z, rfl⟩
  suffices h : ((Q.holPush (toPoint (algebraVariety R))).obj ((Q.holPull x).obj
      ((arcCohomology E f h₀).obj (pairComplex hE)))).obj.IsGE (β + 1) by
    obtain ⟨i⟩ := nonempty_push_pull_iso_of_iso I e
      ((Q.holPull y).obj ((arcCohomology E f h₀).obj (pairComplex hE)))
    obtain ⟨j⟩ := Q.nonempty_holPullComp e.hom y
    exact isGE_of_hol_iso ((Q.holPush _).mapIso (j.symm.app _) ≪≫ i) h
  have : _root_.IsReduced R := Algebra.Smooth.isReduced_of_field k
  have he : IsIso (toSchemeHom e.hom) :=
    inferInstanceAs (IsIso ((ObjectProperty.ι _ ⋙ Over.forget _).map e.hom))
  have hirr : IrreducibleSpace (algebraVariety R).obj.left :=
    (toSchemeHom e.hom).homeomorph.irreducibleSpace_iff.2 ‹_›
  have : AlgebraicGeometry.IsReduced (Spec (.of R)) := inferInstance
  have : IsDomain R :=
    have : IrreducibleSpace (Spec (.of R)) := hirr
    (affine_isIntegral_iff (.of R)).1 (isIntegral_of_irreducibleSpace_of_isReduced _)
  have : IsImmersion (toSchemeHom x) :=
    inferInstanceAs (IsImmersion (toSchemeHom e.hom ≫ toSchemeHom y))
  obtain ⟨n, h, hnx⟩ := exists_loopPointOver_movedArc_eq hH hlμ hfar x.hom
    fun z hz => ⟨(hy (hx hz)).1, hyν (hx hz)⟩
  have hg : HasLevel ρ N (P.movedArc (l + μ) (-μ) n) :=
    hasLevel_of_range_subset hH hN (Nat.le_add_left N a) h (by
      rw [hnx]
      exact hx.trans hyν)
  obtain ⟨t, ht⟩ : ∃ t : algebraVariety R ⟶ c.baseVariety, t.hom ≫ c.lattice = x.hom := by
    let t := IsOpenImmersion.lift c.lattice.left (toSchemeHom x) (hx.trans hyc)
    have ht : t ≫ c.lattice.left = toSchemeHom x := IsOpenImmersion.lift_fac _ _ _
    refine ⟨ObjectProperty.homMk (Over.homMk t ?_), Over.OverMorphism.ext ht⟩
    rw [← Over.w x.hom, ← Over.w c.lattice, ← Category.assoc, ht]
  -- the costalks of the first factor
  let ε : ℤ := if η = ν then 0 else 1
  have hm (s : point ⟶ algebraVariety R) : ((Q.holPull (s ≫ x)).obj
      (moduleComplex (ambientVariety ρ (a + N)) hV)).obj.IsGE (η P.twoRho + ε) := by
    have hs : pointImage (s ≫ x) ∈ ρ.schubertCell P (a + N) η := (hy (hx ⟨_, rfl⟩)).2
    by_cases h : η = ν
    · subst h
      obtain ⟨i⟩ := nonempty_holPull_iso_of_mem_schubertCell Q hV hVν hH hν (s ≫ x) hs
      have h₁ : (holUnit.{w} : Hol.{w} (point (k := k))).obj.IsGE 0 :=
        (ObjectProperty.tStructure_isGE_iff _ _ _ _).1 isGE_holUnit
      have h₂ := isGE_of_hol_iso i.symm (isGE_hol_shift h₁ _)
      rwa [zero_sub, neg_neg, ← add_zero (η P.twoRho), ← show ε = 0 from if_pos rfl] at h₂
    · rw [show ε = 1 from if_neg h]
      exact isGE_costalk_of_isIntersectionCohomology hH hν hη h hVν (s ≫ x).hom hs
  -- the dimension
  obtain ⟨d, hd⟩ := exists_smoothOfRelativeDimension_hom (algebraVariety R).obj
  have hd₁ := topologicalKrullDim_eq_of_smoothOfRelativeDimension (algebraVariety R).obj.hom d
  obtain ⟨d', hd', -⟩ := (P.semiInfiniteOrbit_inter_closure_arcOrbit hH μ hη).2
    (ρ.grassmannianPoint_mem_of_stratum_nonempty hH P (N := a + N) hη
      ⟨_, hy (hx ⟨Classical.arbitrary _, rfl⟩)⟩)
  have hdd : d ≤ d' := by
    have h₁ := ((toSchemeHom x).isEmbedding.isInducing.codRestrict
      fun z => hy (hx ⟨z, rfl⟩)).topologicalKrullDim_le
    rw [hd₁] at h₁
    exact_mod_cast h₁.trans
      (ρ.topologicalKrullDim_semiInfiniteCell_inter_schubertCell_le hH P hη hd'.ge)
  have hcost {b : ℤ} (h : ((coefficient E (BorelTorus.arcResidue f l u) (hμ _ u)).obj
      (moduleComplex (ambientVariety ρ a) hW)).obj.IsGE b) :=
    isGE_push_arcCohomology_of_costalk hH I E hu hf hl h₀ hμ hV hV₀ hW hinv hE hc hg t
      (ht.trans hnx.symm) hnx.symm h hd₁.le hm
  rw [AddMonoidHom.add_apply] at hd'
  by_cases hμd : P.IsDominant μ
  · by_cases h' : η = ν ∧ d = d'
    · obtain ⟨rfl, rfl⟩ := h'
      have : IsImmersion (loopPointOver h).left := hnx ▸ this
      have h₁ := arcResidue_notMem_range hH hf hf₀ hμd hη hne h
        (by rw [hnx]; exact hx.trans hy) hd₁ (by rw [AddMonoidHom.add_apply, hd'])
      have : IrreducibleSpace (algebraVariety (affineAlgebra k m₀)).obj.left :=
        inferInstanceAs (IrreducibleSpace (PrimeSpectrum (MvPolynomial (Fin m₀) k)))
      refine isGE_hol_of_le (isGE_push_arcCohomology_of_constant hH I E hu hf hl h₀ hμ hV hV₀ hW
        hinv hE hc hg t (ht.trans hnx.symm) hnx.symm (hb hμd) (d := d) h₁ (r := η P.twoRho)
        fun e T _ s => nonempty_holPull_iso_of_range_subset_schubertCell Q e hV hVν hH hν
          (s ≫ x) ?_) (by omega)
      rintro _ ⟨z, rfl⟩
      exact (hy (hx ⟨toSchemeHom s z, rfl⟩)).2
    · have h₁ : 1 ≤ ε + (2 * d' - 2 * d) := by
        simp only [ε]
        split_ifs with h₂
        · have := mt (And.intro h₂) h'
          omega
        · omega
      exact isGE_hol_of_le (hcost (hb hμd)) (by omega)
  · exact isGE_hol_of_le (hcost (b := β + 1 + 2 * d - (η P.twoRho + ε)) (isGE_obj_of_isZero
      (isZero_coefficient_of_not_isDominant hH E hu hf _ hW hf₀ hl₀ hμd hinv) _)) (by omega)

end SatakeTheory

end
