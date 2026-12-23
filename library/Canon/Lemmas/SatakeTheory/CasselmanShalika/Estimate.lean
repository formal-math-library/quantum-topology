import Canon.Lemmas.LanglandsSatake.Exact.OpenDifference
import Canon.Lemmas.LanglandsSatake.Fibre.ProductSupport
import Canon.Lemmas.SatakeTheory.CasselmanShalika.OpenCoefficient
import Canon.Lemmas.SatakeTheory.CasselmanShalika.OpenStratum
import Canon.Lemmas.SatakeTheory.CasselmanShalika.Pieces
import Canon.Lemmas.SatakeTheory.PinningPart2.SurjInduction.ProductSupport

/-!
# Twisted cohomology of convolutions

Let `A` and `B` be the intersection cohomology modules of the orbits of `t^ν` and `t^θ`.  Stratify
the lattices in the first factor of the twisted product of `A` and `B` by the semi-infinite orbits.
The open stratum gives the coefficient of `B` at the weight `ν`, and the others are in high degrees.
So the coefficient of the convolution of `A` and `B` at `0` is that of `B` at `ν`, up to higher
degrees.

## Main result

* `SatakeTheory.exists_triangle_coefficient`
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake HopfAlgebra Opposite
  DerivedGeometry ClassicalLanglands ClassicalLanglands.ProperComparison PositiveGradedBialgebra
  DerivedCategory Pretriangulated
open SatakeTheory.OneLabel

namespace SatakeTheory

section Support

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) (X : SmoothVariety k)
  {Y U : SmoothVariety k} (y : U ⟶ Y) (F : Γ(U.obj.left, ⊤))

/-- The twisted cohomology in the second factor vanishes where the module does. -/
theorem isZero_holPull_partialCohomology
    {M : SheafOfModules.{u} (differentialOperatorSheaf (prodVariety X Y).obj)}
    (hM : IsHolonomicDModule M) {O : X.obj.left.Opens}
    (hO : IsZeroOn M (toSchemeHom (prodVarietyFst X Y) ⁻¹ᵁ O)) (x : point ⟶ X)
    (hx : pointImage x ∈ O) :
    IsZero ((Q.holPull x).obj
      ((partialCohomology E X y F).obj (moduleComplex (prodVariety X Y) hM))) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let z : U ⟶ prodVariety X Y := ObjectProperty.homMk (prod.lift (toPoint U ≫ x).hom y.hom)
  have hz₁ : z ≫ prodVarietyFst X Y = toPoint U ≫ x := ObjectProperty.hom_ext _ (prod.lift_fst _ _)
  have hsq : IsPullback (toSchemeHom (toPoint U)) (toSchemeHom (𝟙 U)) (toSchemeHom (toPoint point))
      (toSchemeHom (toPoint U)) := by
    have h₁ : IsIso (toSchemeHom (𝟙 U)) := inferInstanceAs (IsIso (𝟙 _))
    have h₂ : IsIso (toSchemeHom (toPoint (point (k := k)))) := by
      rw [hom_ext_point (toPoint (point (k := k))) (𝟙 _)]
      exact inferInstanceAs (IsIso (𝟙 _))
    exact IsPullback.of_vert_isIso ⟨congrArg toSchemeHom (hom_ext_point (toPoint U ≫ toPoint point)
      (𝟙 U ≫ toPoint U))⟩
  obtain ⟨i⟩ := nonempty_partialCohomology_pull_iso E X y F I x (toPoint U) (𝟙 U) hsq z hz₁
    (ObjectProperty.hom_ext _ ((prod.lift_snd _ _).trans (Category.id_comp _).symm))
    (moduleComplex (prodVariety X Y) hM)
  have hz : IsZero ((Q.holPull z).obj (moduleComplex (prodVariety X Y) hM)) :=
    isZero_of_isZero_pull Q fun s => by
      obtain ⟨j⟩ := Q.nonempty_holPullComp s z
      refine IsZero.of_iso ?_ (j.app _)
      refine isZero_holPull_of_isZeroOn Q _ (Iso.refl _) hO (s ≫ z) ?_
      have h : (s ≫ z) ≫ prodVarietyFst X Y = x := by
        rw [Category.assoc, hz₁, ← Category.assoc, hom_ext_point (s ≫ toPoint U) (𝟙 _),
          Category.id_comp]
      change pointImage ((s ≫ z) ≫ prodVarietyFst X Y) ∈ O
      rwa [h]
  have h₁ := (E.twist U (pullFunction (𝟙 U) F)).map_isZero hz
  have h₂ := (Q.holPush (toPoint U)).map_isZero h₁
  exact h₂.of_iso i

variable {X}

/-- A complex without costalks along a map has no cohomology there. -/
theorem isGE_push_pull_of_isZero (x : Y ⟶ X) {K : Hol.{w} X}
    (h : ∀ s : point ⟶ Y, IsZero ((Q.holPull (s ≫ x)).obj K)) (m : ℤ) :
    ((Q.holPush (toPoint Y)).obj ((Q.holPull x).obj K)).obj.IsGE m := by
  have h₁ : IsZero ((Q.holPull x).obj K) := isZero_of_isZero_pull Q fun s => by
    obtain ⟨j⟩ := Q.nonempty_holPullComp s x
    exact (h s).of_iso (j.app K)
  exact isGE_obj_of_isZero ((Q.holPush (toPoint Y)).map_isZero h₁) m

end Support

attribute [local instance] MatrixRealisation.smooth_latticeAmbient smooth_algebraVariety
  zariskiTopologyPoints

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : BorelTorus k H X} [P.radical.IsHopfIdeal k] (hH : IsReductive k H)
  [∀ Y : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {ρ : MatrixRealisation k H}
  {l θ ν : X →+ ℤ} {a m₀ N : ℕ}
  {u : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m₀))}
  (hu : IsUniversalArc P.radicalGrading l u)
  {f : P.simpleRoots → H ⧸ P.radical} (hf : ∀ α, f α ∈ P.radicalGrading α.1)
  (hf₀ : ∀ α, f α ≠ 0) (hl : P.IsDominant l) (hl₀ : ∀ α ∈ P.simpleRoots, 0 < l α)
  (h₀ : HasLevel ρ (a + N) (P.movedArc l 0 u)) (hν : P.IsDominant ν) (hθ : P.IsDominant θ)
  (hN : ρ.IsBounded N (P.loopPoint ν)) (ha : ρ.IsBounded a (P.loopPoint θ))
  {V : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient (a + N) k))}
  (hV : IsHolonomicDModule V) (hVν : ρ.IsIntersectionCohomology P (a + N) ν V)
  {W : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient a k))}
  (hW : IsHolonomicDModule W) (hWθ : ρ.IsIntersectionCohomology P a θ W)
  (hE : IsHolonomicDModule (((twistedProduct ρ a (a + N)).obj V).obj W))

omit [P.radical.IsHopfIdeal k] [∀ Y : Over (Spec (CommRingCat.of k)),
  HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf Y))] in
include hH hN hVν in
/-- Intersection cohomology lives over the lattices of the level of its orbit. -/
theorem isZeroOn_compl_closure_loopClosedPoint :
    IsZeroOn V ⟨(closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}))ᶜ,
      isClosed_closure.isOpen_compl⟩ := by
  have h₁ : ρ.schubertVariety P (a + N) ν ⊆
      closure (ρ.loopClosedPoint (a + N) '' {g | ρ.IsBounded N g}) := by
    refine closure_mono ?_
    rintro _ ⟨g, ⟨-, hgν⟩, rfl⟩
    obtain ⟨g₁, hg₁, hg₁e⟩ := ρ.exists_isBounded_of_mem_closure hH P (N := N)
      ⟨_, P.loopPoint ν, ⟨hN, 1, by simp⟩, rfl⟩ (subset_closure hgν)
    exact ⟨g, ρ.isBounded_of_class_eq hH P hg₁e hg₁, rfl⟩
  have h₂ : closure (ρ.schubertCell P (a + N) ν) ⊆ ρ.schubertVariety P (a + N) ν :=
    closure_minimal Set.sdiff_subset isClosed_closure
  exact fun O hO => hVν.2.2.1 O fun z hz hc => hO hz (h₁ (h₂ hc))

include hH hν hθ hN ha hVν hWθ in
/-- The twisted cohomology in the second factor lives over the first Schubert variety. -/
theorem isZero_holPull_arcCohomology (x : point ⟶ ambientVariety ρ (a + N))
    (hx : pointImage x ∉ ρ.schubertVariety P (a + N) ν) :
    IsZero ((Q.holPull x).obj ((arcCohomology E f h₀).obj (pairComplex hE))) := by
  have hO : IsZeroOn (((twistedProduct ρ a (a + N)).obj V).obj W)
      (toSchemeHom (prodVarietyFst (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N))) ⁻¹ᵁ
        ⟨(ρ.schubertVariety P (a + N) ν)ᶜ, isClosed_closure.isOpen_compl⟩) :=
    isZeroOn_of_isZero_stalkAb fun p hp => isZero_stalkAb_twistedProduct hH P ρ hν hθ hN ha hVν
      hWθ p fun hc => hp (fst_mem_schubertVariety_of_mem_closure_pairPoints P ρ hc)
  exact isZero_holPull_partialCohomology E (ambientVariety ρ (a + N))
    (Y := ambientVariety ρ (a + N)) (U := algebraVariety (affineAlgebra k m₀))
    (ObjectProperty.homMk (loopPointOver h₀)) (algebraFunction (BorelTorus.arcResidue f l u))
    hE hO x hx

variable
  (hlev : ∀ μ, P.grassmannianPoint μ ∈ closure (P.arcOrbit ν) → ∀ (S : CommAlgCat.{u} k)
    (n : Points k (H ⧸ P.radical) (PowerSeries S)), HasLevel ρ a (P.movedArc l μ n))
  (hfar : ∀ μ, P.grassmannianPoint μ ∈ closure (P.arcOrbit ν) →
    P.IsDominant (l + μ) ∧ P.IsFar (l + μ) (-μ) ν) {β : ℤ}
  (hβ : ∀ μ (hμ : P.grassmannianPoint μ ∈ closure (P.arcOrbit ν)), P.IsDominant μ → μ ≠ ν →
    ((coefficient E (BorelTorus.arcResidue f l u) (hlev μ hμ _ u)).obj
      (moduleComplex (ambientVariety ρ a) hW)).obj.IsGE (β + μ P.twoRho))

include hH hu hf hf₀ hl hl₀ hν hθ hN ha hV hVν hWθ hfar hβ in
/-- **Cohomology on small pieces** away from the open stratum. -/
theorem exists_opens_isGE_push_arcCohomology {Y : SmoothVariety k}
    (y : Y ⟶ ambientVariety ρ (a + N)) [IsImmersion (toSchemeHom y)] [IsAffine Y.obj.left]
    [IrreducibleSpace Y.obj.left] (hy : Disjoint (Set.range (toSchemeHom y))
      (ρ.semiInfiniteCell P (a + N) ν ∩ ρ.schubertVariety P (a + N) ν)) :
    ∃ V : Y.obj.left.Opens, (V : Set Y.obj.left).Nonempty ∧
      ∀ V' ≤ V, (V' : Set Y.obj.left).Nonempty → IsAffineOpen V' →
        ((Q.holPush (toPoint (restrictOpen Y V'))).obj ((Q.holPull (openInclusion Y V' ≫ y)).obj
          ((arcCohomology E f h₀).obj (pairComplex hE)))).obj.IsGE (β + 1) := by
  have := hH.1
  have := HopfAlgebra.isDomain_of_connectedSpace k H
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let O : (ρ.latticeAmbient (a + N) k).left.Opens :=
    ⟨(ρ.schubertVariety P (a + N) ν)ᶜ, isClosed_closure.isOpen_compl⟩
  by_cases hO : ((toSchemeHom y ⁻¹ᵁ O : Y.obj.left.Opens) : Set Y.obj.left).Nonempty
  · refine ⟨_, hO, fun V' hV' _ _ => ?_⟩
    refine isGE_push_pull_of_isZero (openInclusion Y V' ≫ y) (fun s => ?_) _
    exact isZero_holPull_arcCohomology hH E h₀ hν hθ hN ha hVν hWθ hE (s ≫ openInclusion Y V' ≫ y)
      (hV' (pointImage s).2)
  have hyν (z : Y.obj.left) : toSchemeHom y z ∈ ρ.schubertVariety P (a + N) ν :=
    not_not.1 fun hz => hO ⟨z, hz⟩
  obtain ⟨V₁, hV₁, μ, η, hη, hην, hV₁'⟩ := exists_opens_subset_strata hH hν
    (isBounded_mono ρ (Nat.le_add_left N a) hN) (toSchemeHom y).continuous hyν
  have hμν : μ ≠ ν := by
    rintro rfl
    obtain ⟨z, hz⟩ := hV₁
    exact Set.disjoint_left.1 hy ⟨z, rfl⟩ ⟨(hV₁' z hz).1, hyν z⟩
  have hμ : P.grassmannianPoint μ ∈ closure (P.arcOrbit ν) := by
    obtain ⟨z, hz⟩ := hV₁
    refine closure_minimal ?_ isClosed_closure
      (ρ.grassmannianPoint_mem_of_stratum_nonempty hH P hη ⟨_, hV₁' z hz⟩)
    rw [P.closure_arcOrbit_eq hH hν]
    exact Set.subset_iUnion₂_of_subset η ⟨hη, hην⟩ subset_rfl
  obtain ⟨c, hc, V₂, hV₂, hne₂, hV₂'⟩ : ∃ c : PairChart ρ a N, c.IsProductChart ∧
      ∃ V₂ ≤ V₁, (V₂ : Set Y.obj.left).Nonempty ∧
        ∀ z ∈ V₂, toSchemeHom y z ∈ Set.range c.lattice.left := by
    obtain ⟨s, hs⟩ := exists_point_mem V₁ hV₁
    have hne {L : ℕ} (hL : ρ.IsBounded L (P.loopPoint ν)) : (ρ.schubertPoints P L ν).Nonempty :=
      ⟨_, P.loopPoint ν, ⟨hL, 1, by simp⟩, rfl⟩
    obtain ⟨g, ⟨hg, hgν⟩, hgs⟩ := (ρ.schubertVariety_inter_closedPoints hH P
      (hne (isBounded_mono ρ (Nat.le_add_left N a) hN))).subset ⟨hyν (pointImage s),
        (pointEquivClosedPoint (ρ.latticeAmbient (a + N) k).hom
          ⟨(s ≫ y).hom.left, Over.w (s ≫ y).hom⟩).2⟩
    obtain ⟨g', hg', hgg'⟩ := ρ.exists_isBounded_of_mem_closure hH P (hne hN) hgν
    obtain ⟨c, hc₁, hc₂⟩ := exists_pairChart ρ a hH P hg'
    rw [(ρ.loopClosedPoint_eq_iff_class hH P (isBounded_mono ρ (Nat.le_add_left N a) hg')
      hg).2 hgg', hgs] at hc₁
    exact ⟨c, hc₂, V₁ ⊓ toSchemeHom y ⁻¹ᵁ c.lattice.left.opensRange, inf_le_left,
      ⟨pointImage s, hs, hc₁⟩, fun z hz => hz.2⟩
  refine ⟨V₂, hne₂, fun V' hV' hne hV'a => ?_⟩
  have h₁ : IsAffine (restrictOpen Y V').obj.left := hV'a
  have h₂ : IrreducibleSpace (restrictOpen Y V').obj.left :=
    isIrreducible_iff_irreducibleSpace.1 ⟨hne, PreirreducibleSpace.isPreirreducible_univ.open_subset
      V'.isOpen (Set.subset_univ _)⟩
  have h₃ : IsImmersion (toSchemeHom (openInclusion Y V' ≫ y)) :=
    inferInstanceAs (IsImmersion (V'.ι ≫ toSchemeHom y))
  have h₄ : Set.range (toSchemeHom (openInclusion Y V' ≫ y)) ⊆ toSchemeHom y '' V' := by
    rintro _ ⟨z, rfl⟩
    exact ⟨_, z.2, rfl⟩
  refine isGE_push_arcCohomology_of_stratum hH I E hu hf hf₀ hl hl₀ h₀ (hlev μ hμ) hV hVν
    (isZeroOn_compl_closure_loopClosedPoint hH hN hVν) hW
    (MatrixRealisation.IsIntersectionCohomology.isInvariantAlong hH P ρ hθ hWθ) hE
    hν hη hN hμν (hfar μ hμ).1 (hfar μ hμ).2 (fun h => hβ μ hμ h hμν) hc _ (h₄.trans ?_)
    (h₄.trans ?_) (h₄.trans ?_)
  · rintro _ ⟨z, hz, rfl⟩
    exact hV₁' z (hV₂ (hV' hz))
  · rintro _ ⟨z, hz, rfl⟩
    exact hyν z
  · rintro _ ⟨z, hz, rfl⟩
    exact hV₂' z (hV' hz)

include hH hu hf hl hν hθ hN hVν hWθ in
/-- The part of the cohomology over the open stratum. -/
theorem nonempty_push_pull_arcCohomology_iso {m : ℕ}
    {v : Points k (H ⧸ P.radical) (PowerSeries (affineAlgebra k m))}
    (hv : IsUniversalArc P.radicalGrading ν v) (h₁ : HasLevel ρ (a + N) (P.arcLoop ν v))
    (h₂ : HasLevel ρ a (P.movedArc l ν u)) :
    Nonempty ((Q.holPush (toPoint (algebraVariety (affineAlgebra k m)))).obj ((Q.holPull
        (ObjectProperty.homMk (loopPointOver h₁) : _ ⟶ ambientVariety ρ (a + N))).obj
          ((arcCohomology E f h₀).obj (pairComplex hE))) ≅
      ((coefficient E (BorelTorus.arcResidue f l u) h₂).obj
        (moduleComplex (ambientVariety ρ a) hW))⟦ν P.twoRho⟧) := by
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  let S := algebraVariety (affineAlgebra k m)
  let U := algebraVariety (affineAlgebra k m₀)
  let i : S ⟶ ambientVariety ρ (a + N) := ObjectProperty.homMk (loopPointOver h₁)
  let y : U ⟶ ambientVariety ρ (a + N) := ObjectProperty.homMk (loopPointOver h₀)
  let z : prodVariety S U ⟶ prodVariety (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N)) :=
    ObjectProperty.homMk (prod.lift (prodVarietyFst S U ≫ i).hom (prodVarietySnd S U ≫ y).hom)
  obtain ⟨e₁⟩ := nonempty_partialCohomology_pull_iso E (ambientVariety ρ (a + N)) y
    (algebraFunction (BorelTorus.arcResidue f l u)) I i (prodVarietyFst S U) (prodVarietySnd S U)
    (isPullback_prodVariety S U) z (ObjectProperty.hom_ext _ (prod.lift_fst _ _))
    (ObjectProperty.hom_ext _ (prod.lift_snd _ _)) (pairComplex hE)
  obtain ⟨e₂⟩ := I.operations.nonempty_pushComp_eq (prodVarietyFst S U) (toPoint S)
    (ProperComparison.eq_toPoint (prodVarietyFst S U ≫ toPoint S))
  obtain ⟨e₃⟩ := nonempty_push_twistedProduct_iso_coefficient hH E hu hf hl hv hν hN hVν
    (MatrixRealisation.IsIntersectionCohomology.isSatakeModule hH P ρ hθ hWθ) hE h₁ h₀ h₂ z
    (prod.lift_fst _ _) (prod.lift_snd _ _)
  exact ⟨(Q.holPush (toPoint S)).mapIso e₁ ≪≫ e₂.app _ ≪≫ e₃⟩

include hH hu hf hf₀ hl hl₀ hν hθ hN ha hV hVν hWθ hfar hβ in
/-- **The coefficient of a convolution** at `0` is that of the second factor at `ν`, up to higher
degrees. -/
theorem exists_triangle_coefficient (h₂ : HasLevel ρ a (P.movedArc l ν u)) :
    ∃ T ∈ distTriang (Hol.{w} (point (k := k))),
      Nonempty (T.obj₁ ≅ (coefficient E (BorelTorus.arcResidue f l u) h₀).obj
        ((Q.holPush (prodVarietySnd (ambientVariety ρ (a + N)) (ambientVariety ρ (a + N)))).obj
          (pairComplex hE))) ∧
      Nonempty (T.obj₂ ≅ ((coefficient E (BorelTorus.arcResidue f l u) h₂).obj
        (moduleComplex (ambientVariety ρ a) hW))⟦ν P.twoRho⟧) ∧
      T.obj₃.obj.IsGE β := by
  have := hH.1
  obtain ⟨I⟩ := nonempty_holonomicInputs Q
  obtain ⟨m, v, hv⟩ := BorelTorus.exists_isUniversalArc (P := P) hH ν
  have h₁ : HasLevel ρ (a + N) (P.arcLoop ν v) := by
    have h := (hasLevel_one (ρ := ρ) (R := affineAlgebra k m) 0).mul_toLoopGroup
      (subgroupPoints P.radical v)
    rw [one_mul] at h
    exact (h.mul ((hasLevel_iff_isBounded.2 hN).map (Algebra.ofId k (affineAlgebra k m)))).mono
      (Nat.le_add_left N a)
  let i : algebraVariety (affineAlgebra k m) ⟶ ambientVariety ρ (a + N) :=
    ObjectProperty.homMk (loopPointOver h₁)
  have hi : IsImmersion (toSchemeHom i) := BorelTorus.isImmersion_windowPoint_arcLoop hH hν hv h₁
  have hr : Set.range (toSchemeHom i) =
      ρ.semiInfiniteCell P (a + N) ν ∩ ρ.schubertVariety P (a + N) ν :=
    range_loopPointOver_arcLoop hH hν hv h₁
  obtain ⟨W₀, hW₀⟩ := exists_opens_inter_schubertVariety (N := a + N) (ρ := ρ) hH hν
  rw [← hW₀] at hr
  obtain ⟨T, hT, ⟨e₁⟩, ⟨e₂⟩, h₃⟩ := exists_triangle_of_isImmersion Q i W₀ (hr.le.trans
    Set.inter_subset_left) ((arcCohomology E f h₀).obj (pairComplex hE)) (fun x hx hxi =>
      isZero_holPull_arcCohomology hH E h₀ hν hθ hN ha hVν hWθ hE x fun h => hxi (hr.ge ⟨hx, h⟩)) β
    fun Y y _ _ _ hy => exists_opens_isGE_push_arcCohomology hH E hu hf hf₀ hl hl₀ h₀ hν hθ hN ha hV
      hVν hW hWθ hE hlev hfar hβ y (hy.mono_right (hW₀.ge.trans Set.inter_subset_left))
  obtain ⟨e₃⟩ := nonempty_partialCohomology_push_iso E (ambientVariety ρ (a + N))
    (ObjectProperty.homMk (loopPointOver h₀)) (algebraFunction (BorelTorus.arcResidue f l u)) I
    (pairComplex hE)
  obtain ⟨e₄⟩ := nonempty_push_pull_arcCohomology_iso hH E hu hf hl h₀ hν hθ hN hVν hW hWθ hE hv
    h₁ h₂
  exact ⟨T, hT, ⟨e₁ ≪≫ e₃⟩, ⟨e₂ ≪≫ e₄⟩, h₃⟩

end SatakeTheory

end
