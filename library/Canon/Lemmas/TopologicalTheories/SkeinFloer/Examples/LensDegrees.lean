/-
The framed cohomology of lens spaces of odd order in degree minus two.
-/
import Canon.Lemmas.CharacterVariety.FiniteCyclic
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CountRigid
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDeformation
import Canon.Lemmas.TopologicalTheories.SkeinFloer.FiniteOrderDiagonal
import Canon.Lemmas.TopologicalTheories.SkeinFloer.SemisimpleRigidity
import Canon.Lemmas.Manifold3.LensSpace.ProjectionSplitting

/-!
# Degree minus two of the framed cohomology of lens spaces

For a rigid space all of whose representations are reducible and with no central representation
but the trivial one, the intersection of the framed Lagrangians is a point together with orbits of
complex dimension two, one for each further character.  Each of these orbits is connected, so it
contributes a rank one summand to `HP_#^{-2}` and the point contributes none: a lens space
`L(p, q)` of odd order has rank `(p - 1) / 2` there.

## Main results

* `FarTopology.SkeinFloer.hasFramedFloerRank_neg_two_of_rigid`
* `FarTopology.SkeinFloer.hasFramedFloerRank_lensSpace_neg_two`
-/

open CategoryTheory Limits TopologicalSpace Topology Opposite Set Manifold3 CharacterVariety
  Matrix TrivSqZeroExt AlgebraicTopology MicrolocalSheaf
  TopCat.Sheaf.Microlocal
open scoped MatrixGroups Manifold ContDiff

noncomputable section

namespace FarTopology.SkeinFloer

/-- The constant sheaf in degree `-d`, on a locally contractible paracompact space, has no
hypercohomology in degrees below `-d`. -/
theorem subsingleton_hypercohomology_unitSingle_of_lt (k : Type) [CommRing k] {X : TopCat.{0}}
    [T2Space X] (hX : ∀ V : Opens X, ParacompactSpace V)
    (hc : ∀ (x : X) (U : Opens X), x ∈ U → ∃ W : Opens X, W ≤ U ∧ x ∈ W ∧ ContractibleSpace W)
    (d : ℤ) {m : ℤ} (hm : d + m < 0) :
    Subsingleton ((ClassicalLanglands.hypercohomology k X m).obj
      (CochainSheaf.unitSinglePlus k X (-d))) := by
  let s := ((CochainComplex.singleFunctors (TopCat.Sheaf (ModuleCat.{0} k) X)).shiftIso
    d (-d) 0 (add_neg_cancel d)).app (CochainSheaf.unitSheaf k X)
  let f : CochainSheaf.unitSinglePlus k X (-d) ⟶ CochainSheaf.cochainShiftPlus k X d :=
    ObjectProperty.homMk (s.inv ≫ (CochainSheaf.augmentation k X)⟦d⟧' )
  have := CochainSheaf.quasiIso_augmentation (k := k) hX hc
  have hf : QuasiIso f.hom :=
    inferInstanceAs (QuasiIso (s.inv ≫ (CochainSheaf.augmentation k X)⟦d⟧' ))
  have := ClassicalLanglands.isIso_hypercohomology_map_of_quasiIso (k := k) m f hf
  obtain ⟨e⟩ := ClassicalLanglands.nonempty_hypercohomologyIso_of_isFlasque
    (CochainSheaf.cochainShiftPlus k X d)
    (fun i => CochainSheaf.isFlasque_cochainComplex_X hX (i + d)) m
  refine ModuleCat.subsingleton_of_isZero (IsZero.of_iso ?_
    (asIso ((ClassicalLanglands.hypercohomology k X m).map f) ≪≫ e))
  refine HomologicalComplex.ExactAt.isZero_homology (ShortComplex.exact_of_isZero_X₂ _ ?_)
  exact (ClassicalLanglands.globalSections k X).map_isZero
    (CochainSheaf.isZero_cochainComplex_X k X (show m + d < 0 by omega))

/-- The orbit of a representation is path connected. -/
theorem pathConnectedSpace_conjOrbit {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) :
    letI := repTopology G
    PathConnectedSpace (conjOrbit ρ) := by
  let _ := repTopology G
  have := pathConnectedSpace_sl
  refine Function.Surjective.pathConnectedSpace (f := orbitMap ρ)
    (by rintro ⟨_, A, rfl⟩; exact ⟨A, rfl⟩) ?_
  refine (continuous_induced_rng.2 (continuous_pi fun γ => ?_)).subtype_mk _
  exact continuous_subtype_val.comp
    (((continuous_id (X := SL(2, ℂ))).mul (continuous_const (y := ρ γ))).mul continuous_inv)

variable (k : Type) [CommRing k] {G : Type} [Group G] [Countable G]
  (hd : ∀ τ : G →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
    ∀ a, ∃ c : ℂ, (τ a).1 *ᵥ v = c • v) →
    ∃ P : SL(2, ℂ), ∀ a, (P * τ a * P⁻¹).1 0 1 = 0 ∧ (P * τ a * P⁻¹).1 1 0 = 0)

include hd in
/-- The shifted constant sheaf of an orbit in degree minus two: nothing for a point, rank one for
an orbit of dimension two. -/
theorem hypercohomology_orbit_neg_two (ρ : G →* SL(2, ℂ)) (Z : TopCat.{0})
    (e : @Homeomorph Z (conjOrbit ρ) _ (TopologicalSpace.induced Subtype.val (repTopology G))) :
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = 0 →
      Subsingleton ((ClassicalLanglands.hypercohomology k Z (-2)).obj
        (singlePlus (-(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))
          (CochainSheaf.unitSheaf k Z)))) ∧
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) = 2 →
      Nonempty ((ClassicalLanglands.hypercohomology k Z (-2)).obj
        (singlePlus (-(Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ))
          (CochainSheaf.unitSheaf k Z)) ≃ₗ[k] k)) := by
  let _ := repTopology G
  have := metrizableSpace_repTopology (G := G)
  have : MetrizableSpace Z := e.isEmbedding.metrizableSpace
  have hX := CochainSheaf.paracompactSpace_opens (X := Z)
  have hloc := exists_contractible_opens_le_conjOrbit hd ρ e
  refine ⟨fun h0 => subsingleton_hypercohomology_unitSingle_of_lt k hX hloc _
    (by rw [h0]; norm_num), fun h2 => ?_⟩
  obtain ⟨f⟩ := CochainSheaf.nonempty_hypercohomology_single_equiv (k := k) hX hloc
    (Module.finrank ℂ (LinearMap.range (commutatorMap ρ)) : ℤ) 0 (m := -2)
    (by rw [h2]; norm_num)
  have := pathConnectedSpace_conjOrbit ρ
  exact ⟨f.trans ((singularCohomologyB.equivOfHomotopyEquiv k k _ e.toHomotopyEquiv).symm.trans
    (singularCohomologyZeroEquivOfPathConnected k (conjOrbit ρ) k))⟩

/-- On finitely many open pieces covering a space, a piecewise constant complex with rank one on
every piece but one, where it has none, has rank one less than the number of pieces. -/
theorem rank_hypercohomology_eq_card_sub_one_of_pieceGenerators {k : Type} [Field k]
    {X : TopCat.{0}} {ι : Type*} [Finite ι] {Z : ι → TopCat.{0}} {e : ∀ i, Z i ⟶ X}
    (he : ∀ i, IsOpenEmbedding (e i))
    (hd : Pairwise fun a b => Disjoint (Set.range (e a)) (Set.range (e b)))
    (hc : ∀ x, ∃ i, x ∈ Set.range (e i))
    (K : CochainComplex.Plus (TopCat.Sheaf (ModuleCat.{0} k) X)) (d : ι → ℤ)
    (s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤))
    (hs : ∀ j, IsPieceGenerator (degreePiece (fun i => pieceOpens (he i)) d j)
      (K.obj.homology j) (s j)) (n : ℤ) (i₀ : ι)
    (h₀ : Subsingleton ((ClassicalLanglands.hypercohomology k (Z i₀) n).obj
      (singlePlus (d i₀) (rankOneSheaf k (Z i₀)))))
    (hF : ∀ i, i ≠ i₀ → Nonempty ((ClassicalLanglands.hypercohomology k (Z i) n).obj
      (singlePlus (d i) (rankOneSheaf k (Z i))) ≃ₗ[k] k)) :
    Module.rank k ((ClassicalLanglands.hypercohomology k X n).obj K) =
      ((Nat.card ι - 1 : ℕ) : Cardinal) := by
  classical
  have := Fintype.ofFinite ι
  have hS : Pairwise fun a b => Disjoint (pieceOpens (he a)) (pieceOpens (he b)) := fun a b hab =>
    disjoint_iff.2 (pieceOpens_inf_eq_bot he hd hab)
  have hφ := fun i => nonempty_hypercohomologyIso_openRestrict_of_iso_single (he i) K
    (let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} k) X)
      let := HasDerivedCategory.standard (TopCat.Sheaf (ModuleCat.{0} k) (Z i))
      nonempty_derivedInverseImage_iso_single_of_pieceGenerators hS (e i)
        (fun z => ⟨z, trivial, rfl⟩) hs) n
  obtain ⟨F⟩ := nonempty_hypercohomology_linearEquiv_pi he hd hc K n
  let S : ι → Type := fun i => if i = i₀ then Fin 0 else Fin 1
  have hψ : ∀ i, Nonempty ((ClassicalLanglands.hypercohomology k (Z i) n).obj
      ((openRestrict (R := k) (he i)).mapCochainComplexPlus.obj K) ≃ₗ[k] (S i → k)) := fun i => by
    obtain ⟨φ⟩ := hφ i
    by_cases hi : i = i₀
    · subst hi
      have := h₀
      have : IsEmpty (S i) := by simp only [S, if_pos rfl]; infer_instance
      exact ⟨φ.toLinearEquiv.trans (LinearEquiv.ofSubsingleton _ _)⟩
    · have : Unique (S i) := by simp only [S, if_neg hi]; infer_instance
      exact ⟨φ.toLinearEquiv.trans ((hF i hi).some.trans (LinearEquiv.funUnique (S i) k k).symm)⟩
  have : ∀ i, Fintype (S i) := fun i => by
    by_cases hi : i = i₀
    · simp only [S, if_pos hi]; infer_instance
    · simp only [S, if_neg hi]; infer_instance
  let E := F.trans (LinearEquiv.piCongrRight fun i => (hψ i).some)
  have := Module.Finite.equiv E.symm
  have hS' : ∀ i, Fintype.card (S i) = if i = i₀ then 0 else 1 := fun i => by
    rw [← Nat.card_eq_fintype_card]
    by_cases hi : i = i₀ <;> simp [S, hi]
  rw [← Module.finrank_eq_rank, E.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_pi, hS', Finset.sum_ite, Finset.sum_const_zero, zero_add,
    Finset.sum_const, smul_eq_mul, mul_one, Finset.filter_ne', Nat.card_eq_fintype_card,
    Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ]

/-- When all representations are reducible and only the trivial one is central, one piece of the
intersection is the trivial point and the others have dimension two. -/
theorem exists_piece_dimensions {g : ℕ} {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {U₀ U₁ : Set Y} (h : IsHeegaardSplitting g U₀ U₁) (μ : SplittingMarking g U₀ U₁)
    (hd : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
      ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
      ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0)
    (hred : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v)
    (hone : ∀ τ : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ γ, τ γ = 1 ∨ τ γ = -1) → τ = 1)
    {ι : Type} (Z : ι → Set μ.framedPair.intersection) (m : ι → ℕ)
    (hdis : Pairwise fun i j => Disjoint (Z i) (Z j)) (hcov : ∀ x, ∃ i, x ∈ Z i)
    (hne : ∀ i, (Z i).Nonempty)
    (hdeg : ∀ i, ∀ x ∈ Z i, ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (Splitting.surfaceToSpace U₀ U₁ μ.base
        (μ.surfaceGroup (PresentedGroup.of s)))).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m i) :
    ∃ i₀, m i₀ = 0 ∧ ∀ i, i ≠ i₀ → m i = 2 := by
  obtain ⟨-, E, hE⟩ := exists_homeomorph_intersection μ h
  obtain ⟨i₀, hi₀⟩ := hcov (E 1)
  have h0 : Module.finrank ℂ (LinearMap.range (commutatorMap
      (1 : FundamentalGroup Y μ.base.1 →* SL(2, ℂ)))) = 0 :=
    finrank_range_commutator_central fun γ => by simp
  refine ⟨i₀, (hdeg i₀ _ hi₀ 1 (hE 1)).symm.trans h0, fun i hi => ?_⟩
  obtain ⟨z, hz⟩ := hne i
  obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h z
  rw [← hdeg i z hz η hη]
  rcases irreducible_or_regular_value_or_central hd η with hη' | ⟨g₀, h₀, hc⟩ | ⟨hc, -⟩
  · exact absurd (hred η) hη'
  · -- read the representation on the free group of the marking, a group in the lowest universe
    let f : FreeGroup (Fin g ⊕ Fin g) →* FundamentalGroup Y μ.base.1 :=
      FreeGroup.lift fun s =>
        Splitting.surfaceToSpace U₀ U₁ μ.base (μ.surfaceGroup (PresentedGroup.of s))
    have hf : Function.Surjective f := by
      rw [← MonoidHom.range_eq_top, FreeGroup.range_lift_eq_closure,
        Splitting.closure_range_surfaceToSpace h μ.closure_range_generators]
    obtain ⟨a₀, rfl⟩ := hf g₀
    rw [← finrank_range_commutatorMap_comp f hf 1 η,
      show conjRep 1 η = η from MonoidHom.ext fun γ => by simp [conjRep]]
    exact finrank_range_commutator_abelian (ρ := η.comp f) h₀ fun a => hc (f a)
  · exfalso
    obtain rfl := hone η hc
    have hz' : z = E 1 := Subtype.ext (funext fun s => (hη s).trans (hE 1 s).symm)
    exact Set.disjoint_left.1 (hdis hi) hz (hz'.symm ▸ hi₀)

/-- **Degree minus two for rigid spaces with reducible representations.** The rank of
`HP_#^{-2}` is the number of nontrivial characters. -/
theorem hasFramedFloerRank_neg_two_of_rigid (k : Type) [Field k] [CharZero k] {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (N : ℕ)
    (hsplit : ∃ (g : ℕ) (U₀ U₁ : Set Y),
      IsHeegaardSplitting g U₀ U₁ ∧ Nonempty (SplittingMarking g U₀ U₁))
    (hN : ∀ y : Y,
      (∀ τ : FundamentalGroup Y y →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
        ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0) ∧
      (∀ (ρ : FundamentalGroup Y y →* SL(2, ℂ)) (σ : FundamentalGroup Y y →* SL(2, DualNumber ℂ)),
        (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) ∧
      Finite (CharRing ℂ (FundamentalGroup Y y) →ₐ[ℂ] ℂ) ∧
      (characterSet (FundamentalGroup Y y)).ncard = N + 1 ∧
      (∀ τ : FundamentalGroup Y y →* SL(2, ℂ),
        ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) ∧
      ∀ τ : FundamentalGroup Y y →* SL(2, ℂ), (∀ γ, τ γ = 1 ∨ τ γ = -1) → τ = 1) :
    HasFramedFloerRank k Y (-2) N := by
  refine ⟨?_, fun g U₀ U₁ h μ K hK => ?_⟩
  · exact (hasFramedFloerRank_zero_of_rigid k (N + 1) hsplit fun y =>
      ⟨(hN y).1, (hN y).2.1, (hN y).2.2.1, (hN y).2.2.2.1⟩).1
  obtain ⟨hd, hrig, hfin, hcard, hred, hone⟩ := hN μ.base.1
  let _ := repTopology (FundamentalGroup Y μ.base.1)
  obtain ⟨Γ, _, _, ι, _, ρ, Z, hdΓ, hι, hcl, hdis, hcov, hdeg, he⟩ :=
    exists_intersection_orbits h μ hd hrig
  let m : ι → ℕ := fun i => Module.finrank ℂ (LinearMap.range (commutatorMap (ρ i)))
  let e : ∀ i, TopCat.of (Z i) ⟶ μ.framedPair.intersection := fun i =>
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  have hrange : ∀ i, range (e i) = Z i := fun i => Subtype.range_coe
  have hopn : ∀ i, IsOpenEmbedding (e i) := fun i => (hcl i).isOpen.isOpenEmbedding_subtypeVal
  have hdisr : Pairwise fun a b => Disjoint (range (e a)) (range (e b)) := fun a b hab => by
    show Disjoint (range (e a)) (range (e b))
    rw [hrange a, hrange b]
    exact hdis hab
  have hcovr : ∀ x, ∃ i, x ∈ range (e i) := fun x =>
    (hcov x).imp fun i hi => (hrange i).symm ▸ hi
  obtain ⟨i₀, hm₀, hm⟩ := exists_piece_dimensions h μ hd hred hone Z m hdis hcov
    (fun i => by
      let _ := repTopology Γ
      exact ⟨_, ((he i).some.symm ⟨conjRep 1 (ρ i), 1, rfl⟩).2⟩) hdeg
  -- generators on the pieces
  obtain ⟨hcharts, c, S, hsurj, hopen, hconn⟩ := μ.exists_charts_of_rigid h hrig
  have hdim : ∀ i, ∀ x ∈ pieceOpens (hopn i), ∀ η : FundamentalGroup Y μ.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (μ.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m i := fun i x hx =>
    hdeg i x (by obtain ⟨z, -, rfl⟩ := hx; exact z.2)
  obtain ⟨G⟩ := μ.nonempty_stalkGenerators h k hrig (fun i => pieceOpens (hopn i)) m
    (fun a b hab => disjoint_iff.2 (pieceOpens_inf_eq_bot hopn hdisr hab)) hdim
    (fun i ⟨x, hx⟩ => by
      obtain ⟨η, hη⟩ := μ.exists_rep_of_mem_intersection h x
      have hle : m i ≤ g * 3 := (hdim i x hx η hη).symm ▸
        finrank_range_commutatorMap_le h μ η fun σ hσ => (hrig η σ hσ).imp fun _ hA => hA.2
      let e : Fin μ.framedPair.halfDim ≃ Fin (g * 3 - m i) ⊕ Fin (m i) :=
        (finCongr (Nat.sub_add_cancel hle).symm).trans finSumFinEquiv.symm
      exact ⟨_, e, exists_isOrientingForm_framedPair h μ hd hrig e
        (Subtype.coe_image_subset _ _) (fun _ ⟨y, hy, hyx⟩ => hyx ▸ hdim i y hy)⟩)
    fun n l e ν c' c f z D => D.stalkHomologyMap_element k f
  obtain ⟨s, hs⟩ := G.exists_pieceGenerators (top_le_iff.1 (le_iSup_pieceOpens hopn hcovr))
    c S hsurj hopen hconn hK
  -- each piece in degree minus two
  have hN' : N = Nat.card ι - 1 := by omega
  rw [hN']
  refine rank_hypercohomology_eq_card_sub_one_of_pieceGenerators hopn hdisr hcovr K _ s hs (-2)
    i₀ ?_ fun i hi => ?_
  · exact (hypercohomology_orbit_neg_two k hdΓ (ρ i₀) (TopCat.of (Z i₀)) (he i₀).some).1 hm₀
  · exact (hypercohomology_orbit_neg_two k hdΓ (ρ i) (TopCat.of (Z i)) (he i).some).2 (hm i hi)

universe u

/-- The group of a lens space of odd order is rigid: its representations are diagonalisable,
reducible and rigid, it has `(p + 1) / 2` characters and only the trivial central representation. -/
theorem lensSpace_rigid {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {p : ℕ} {q : ℤ}
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : Odd p) (y : M) :
    (∀ τ : FundamentalGroup M y →* SL(2, ℂ), (∃ v : Fin 2 → ℂ, v ≠ 0 ∧
        ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) →
        ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0) ∧
      (∀ (ρ : FundamentalGroup M y →* SL(2, ℂ)) (σ : FundamentalGroup M y →* SL(2, DualNumber ℂ)),
        (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
          A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) ∧
      Finite (CharRing ℂ (FundamentalGroup M y) →ₐ[ℂ] ℂ) ∧
      (characterSet (FundamentalGroup M y)).ncard = p / 2 + 1 ∧
      (∀ τ : FundamentalGroup M y →* SL(2, ℂ),
        ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ ∀ γ, ∃ c : ℂ, (τ γ).1 *ᵥ v = c • v) ∧
      ∀ τ : FundamentalGroup M y →* SL(2, ℂ), (∀ γ, τ γ = 1 ∨ τ γ = -1) → τ = 1 := by
  have hp0 : 0 < p := hp.pos
  have : NeZero p := ⟨hp0.ne'⟩
  have hc : (characterSet (Multiplicative (ZMod p))).ncard = p / 2 + 1 := by
    rw [ncard_characterSet_of_isCyclic, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  have := characterPointsEquiv.finite_iff.2
    (Set.finite_of_ncard_pos (s := characterSet (Multiplicative (ZMod p))) (by omega)).to_subtype
  obtain ⟨e⟩ := hπ.nonempty_fundamentalGroup_mulEquiv hp0 y
  let a := e.symm (Multiplicative.ofAdd (1 : ZMod p))
  have hgen : ∀ γ, γ ∈ Subgroup.zpowers a := fun γ => by
    refine ⟨(Multiplicative.toAdd (e γ)).val, e.injective ?_⟩
    simp only [zpow_natCast, map_pow]
    exact Multiplicative.toAdd.injective (by simp [a])
  have hap : a ^ p = 1 := by
    rw [← map_pow, show Multiplicative.ofAdd (1 : ZMod p) ^ p = 1 from
      Multiplicative.toAdd.injective (by simp), map_one]
  have hz : ∀ {H : Type} [Group H] (τ : FundamentalGroup M y →* H) (γ),
      τ γ ∈ Subgroup.zpowers (τ a) := fun τ γ => by
    obtain ⟨n, hn⟩ := hgen γ
    exact ⟨n, by rw [← hn, map_zpow]⟩
  have hdiag : ∀ τ : FundamentalGroup M y →* SL(2, ℂ),
      ∃ P : SL(2, ℂ), ∀ γ, (P * τ γ * P⁻¹).1 0 1 = 0 ∧ (P * τ γ * P⁻¹).1 1 0 = 0 := fun τ =>
    exists_conj_diag_of_forall_mem_zpowers τ hp0.ne' (by rw [← map_pow, hap, map_one]) (hz τ)
  obtain ⟨hfin, hcard⟩ : Finite (CharRing ℂ (FundamentalGroup M y) →ₐ[ℂ] ℂ) ∧
      (characterSet (FundamentalGroup M y)).ncard = p / 2 + 1 := by
    have hset : characterSet (FundamentalGroup M y) =
        (fun χ => χ ∘ e) '' characterSet (Multiplicative (ZMod p)) := by
      refine Set.Subset.antisymm ?_ (Set.image_subset_iff.2 ?_)
      · rintro _ ⟨σ, rfl⟩
        exact ⟨_, ⟨σ.comp e.symm.toMonoidHom, rfl⟩, funext fun γ => by simp [character]⟩
      · rintro _ ⟨σ, rfl⟩
        exact ⟨σ.comp e.toMonoidHom, rfl⟩
    refine ⟨characterPointsEquiv.finite_iff.2 (hset ▸ ((Set.finite_of_ncard_pos (by omega :
      0 < (characterSet (Multiplicative (ZMod p))).ncard)).image _).to_subtype), ?_⟩
    rw [hset, Set.ncard_image_of_injective _ e.surjective.injective_comp_right, hc]
  refine ⟨fun τ _ => hdiag τ, fun ρ σ hσ => ?_, hfin, hcard, fun τ => ?_, fun τ hτ => ?_⟩
  · have hker : ∀ s t : DualNumber ℂ,
        fstHom ℂ ℂ ℂ s = 0 → fstHom ℂ ℂ ℂ t = 0 → s * t = 0 := fun s t hs ht => by
      simp only [fstHom_apply] at hs ht
      ext <;> simp [hs, ht]
    obtain ⟨Q, hQ, hc⟩ := exists_conj_const_of_forall_mem_zpowers _ hker
      σ hp0.ne' (by rw [← map_pow, hap, map_one]) (hz σ)
    exact exists_commutator_eq_of_conj_const hσ hQ hc
  · obtain ⟨P, hP⟩ := hdiag τ
    refine ⟨(P⁻¹).1 *ᵥ ![1, 0], fun h0 => ?_, fun γ => ⟨(P * τ γ * P⁻¹).1 0 0, ?_⟩⟩
    · have h := congrArg (P.1 *ᵥ ·) h0
      simp only [mulVec_mulVec, mulVec_zero] at h
      rw [show P.1 * (P⁻¹).1 = 1 from congrArg Subtype.val (mul_inv_cancel P), one_mulVec] at h
      simpa using congrFun h 0
    · have h : τ γ * P⁻¹ = P⁻¹ * (P * τ γ * P⁻¹) := by group
      have hdiagonal : ∀ D : SL(2, ℂ), D.1 1 0 = 0 →
          D.1 *ᵥ ![1, 0] = D.1 0 0 • ![(1 : ℂ), 0] := fun D hD => by
        ext i
        fin_cases i <;> simp [mulVec, dotProduct, hD]
      have hv := hdiagonal _ (hP γ).2
      rw [mulVec_mulVec, show (τ γ).1 * (P⁻¹).1 = (P⁻¹).1 * (P * τ γ * P⁻¹).1 from
        congrArg Subtype.val h, ← mulVec_mulVec, hv, mulVec_smul]
  · refine MonoidHom.ext fun γ => ?_
    obtain ⟨n, rfl⟩ := hgen γ
    rcases hτ a with ha | ha
    · simp [ha]
    · exfalso
      have h : (-1 : SL(2, ℂ)) ^ p = 1 := by rw [← ha, ← map_pow, hap, map_one]
      rw [hp.neg_one_pow] at h
      have := congrFun (congrFun (congrArg Subtype.val h) 0) 0
      norm_num at this

/-- A lens space of odd order has `HP_#^{-2}` of rank `(p - 1) / 2`, one for each conjugacy class
of nontrivial representations. -/
theorem hasFramedFloerRank_lensSpace_neg_two (k : Type) [Field k] [CharZero k] {M : Type u}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M] {p : ℕ} {q : ℤ}
    {π : Metric.sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M}
    (hπ : IsLensSpaceProjection (𝓡 3) p q π) (hp : Odd p) :
    HasFramedFloerRank k M (-2) (p / 2) :=
  hasFramedFloerRank_neg_two_of_rigid k _ ⟨1, _, _, hπ.isHeegaardSplitting hp.pos,
    nonempty_splittingMarking (hπ.isHeegaardSplitting hp.pos)⟩ (lensSpace_rigid hπ hp)

end FarTopology.SkeinFloer
