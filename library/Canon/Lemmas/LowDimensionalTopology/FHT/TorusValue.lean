/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LowDimensionalTopology.FHT.AlcoveCoordinates
import Canon.Lemmas.LowDimensionalTopology.FHT.CoordinateShifts
import Canon.Lemmas.LowDimensionalTopology.FHT.OriginEigen
import Canon.Lemmas.KTheory.FHT.AlcoveNormalForm
import Canon.Lemmas.KTheory.FHT.ThetaRestrict
import Canon.Lemmas.KTheory.FHT.ValueCombination
import Canon.Lemmas.KTheory.FHT.ValueOrigin

/-!
# The value of a push-forward from the identity on the maximal torus

The open alcove, seen in the values of the simple roots, and the chart of the torus at the identity
are compared through the origin: both classes are shifts of degree of classes of the origin, which
are determined by their weights.  So, restricted to the torus, the push-forward of a
representation with character `f` is the class of the open alcove of the antisymmetrisation of
`e^ρ f`, up to one sign for all representations.

## Main results

* `LowDimensionalTopology.FHT.exists_restrictClass_pushforwardFromOne`: the value.
-/

open Function Set Topology Module LieAlgebra QuantumGroup LieStrata Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle KTheory.ConjugationTwisting
open scoped Matrix.Norms.L2Operator

set_option synthInstance.maxHeartbeats 200000
-- the linter of section variables takes minutes on the terms of these groups
set_option linter.unusedSectionVars false

noncomputable section

namespace LowDimensionalTopology.FHT

/-- A class that is a sign times `X` gives `X` with the sign in the argument. -/
private theorem eq_apply_mul_smul {D A B : Type*} [AddCommGroup D] [AddCommGroup A]
    [AddCommGroup B] (P : A →+ B) (e : D →+ A) {ε₁ ε₀ : ℤ} {g : D} {X : B} (h : ε₁ * ε₁ = 1)
    (he : P (e (ε₀ • g)) = ε₁ • X) : X = P (e ((ε₁ * ε₀) • g)) := by
  rw [mul_smul, map_zsmul e, map_zsmul P, he, smul_smul, h, one_zsmul]

/-- A sign times a value is the value with the sign in the argument. -/
private theorem smul_apply_apply_smul {D A B : Type*} [AddCommGroup D] [AddCommGroup A]
    [AddCommGroup B] (P : A →+ B) (e : D →+ A) (ε δ ε₁ ε₀ : ℤ) (g : D) :
    (ε * δ) • P (e ((ε₁ * ε₀) • g)) = P (e ((ε * δ * ε₁ * ε₀) • g)) := by
  rw [← map_zsmul P, ← map_zsmul e, smul_smul, ← mul_assoc]

section PartWeights

variable {Γ X₀ X₂ G' X' P₀ P₂ P' H' κ : Type*} [Group Γ] [TopologicalSpace Γ]
  [IsTopologicalGroup Γ] [CompactSpace Γ] [T2Space Γ] [TopologicalSpace X₀] [MulAction Γ X₀]
  [ContinuousSMul Γ X₀] [T2Space X₀] [TopologicalSpace X₂] [MulAction Γ X₂] [ContinuousSMul Γ X₂]
  [T2Space X₂] [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace P₀] [MulAction Γ P₀] [TopologicalSpace P₂] [MulAction Γ P₂] [Fintype κ]
  [Group G'] [TopologicalSpace G'] [TopologicalSpace X'] [MulAction G' X'] [ContinuousSMul G' X']
  [TopologicalSpace P'] [MulAction G' P'] {σ₀ : CompactOperatorBundle Γ X₀ H' P₀}
  {σ₂ : CompactOperatorBundle Γ X₂ H' P₂} {ρ : CompactOperatorBundle G' X' H' P'}
  {a : (κ → ℝ) → G'} {Λ₀ : ρ.SplittingClass a} {inc : Γ →* G'}

/-- Classes of one point with given weights, extended by zero to a part with one point, have the
same weights. -/
theorem hasPartWeights_pushK {f : X₂ → X₀} {F' : P₂ → P₀} (hb : IsBundleMap σ₂ σ₀ f F')
    {S : SubMulAction Γ X₀} {S' : SubMulAction Γ X₂} [Subsingleton S] [hS' : Subsingleton S']
    (hne : (S' : Set X₂).Nonempty) (h : MapsTo f S' S)
    (ho : IsOpenEmbedding (h.restrict f (S' : Set X₂) (S : Set X₀))) {j m : ℕ} {hj : j = 2 * m}
    {Φ : Type*} {t : Φ → σ₂.PartK S' j} {w : Φ → (κ → ℤ) →₀ ℤ} {F : P₀ → P'}
    (hw : HasPartWeights ρ Λ₀ inc (fun p => F (F' p)) S' hj t w) :
    HasPartWeights ρ Λ₀ inc F S hj (fun x => hb.pushK h ho j (t x)) w := fun _ p₀ x => by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨q, hq⟩ := σ₂.surjective_proj y
  refine (σ₀.exists_act_eq (F' q) p₀.1 ?_).elim fun u hu => ?_
  · rw [hb.proj_map, hq]
    exact congrArg Subtype.val (Subsingleton.elim (⟨f y, h hy⟩ : S) ⟨_, p₀.2⟩)
  have hmem : σ₂.proj (σ₂.act q u) ∈ S' := by rwa [σ₂.proj_act, hq]
  exact hb.hasPointWeights_pushK (q := ⟨σ₂.act q u, hmem⟩) h ho
    ((hb.map_act q u).trans hu).symm hj _ (hw hS' ⟨σ₂.act q u, hmem⟩ x)

end PartWeights

attribute [local instance high] KTheory.CompactOperatorBundle.pullbackFramesAction

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame (matrixSubmonoid G) φ C B θ) [CompactSpace G]
  {K P P' : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [Nontrivial K] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
  [MulAction h.toIsCompactFrame.torusGroup P']
  {τ : CompactOperatorBundle G (Conjugation G) K P}
  {τ' : CompactOperatorBundle h.toIsCompactFrame.torusGroup
    (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove) K P'}
  {Fm : P' → P}
  (hb : IsBundleMapAlong h.toIsCompactFrame.torusGroup.subtype τ' τ h.toIsCompactFrame.alcoveSlice
    Fm)

include h

omit [CompactSpace G] in
/-- The origin is a point of the alcove. -/
theorem nonempty_torusCell_origin :
    (h.torusCell (Finset.univ.map simpleWall) : Set (WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove)).Nonempty := by
  obtain ⟨z₀, hz₀, hzw⟩ := h.exists_wallSet_eq
    (isCell_map_simpleWall (Finset.univ : Finset (Σ j, I j)))
  exact ⟨WithTrivialAction.mk (⟨z₀, hz₀⟩ : h.toIsCompactFrame.alcoveSystem.alcove),
    show z₀ ∈ h.cellSet _ from ⟨hz₀, hzw⟩⟩

include hb in
set_option maxHeartbeats 1600000 in
/-- Classes of a vertex with given weights have them in changed coordinates. -/
theorem hasPartWeights_alcoveFrame (A : ((Σ j, I j) → ℝ) ≃L[ℝ] ((Σ j, I j) → ℝ))
    {Λ₀ : τ.SplittingClass h.toIsCompactFrame.torusElement}
    {S : SubMulAction h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ))}
    {S' : SubMulAction h.toIsCompactFrame.torusGroup
      (WithTrivialAction h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove)}
    [Subsingleton S] [Subsingleton S']
    (hne : (S' : Set (WithTrivialAction h.toIsCompactFrame.torusGroup
      h.toIsCompactFrame.alcoveSystem.alcove)).Nonempty)
    (hm : MapsTo (alcoveCoord h A) S' S)
    (ho : IsOpenEmbedding (hm.restrict (alcoveCoord h A) (S' : Set (WithTrivialAction
      h.toIsCompactFrame.torusGroup h.toIsCompactFrame.alcoveSystem.alcove))
      (S : Set (WithTrivialAction h.toIsCompactFrame.torusGroup ((Σ j, I j) → ℝ)))))
    {j m : ℕ} {hj : j = 2 * m} {Φ : Type*} {t : Φ → τ'.PartK S' j}
    {w : Φ → ((Σ j, I j) → ℤ) →₀ ℤ}
    (hw : HasPartWeights τ Λ₀ h.toIsCompactFrame.torusGroup.subtype Fm S' hj t w) :
    HasPartWeights τ Λ₀ h.toIsCompactFrame.torusGroup.subtype (fun q => q.1.2.1) S hj
      (fun x => (isBundleMap_alcoveFrame h hb A).pushK hm ho j (t x)) w :=
  hasPartWeights_pushK (isBundleMap_alcoveFrame h hb A) hne hm ho
    (F := fun q => q.1.2.1) hw

variable {Λ : ((Σ j, I j) → ℝ) → τ.SplittingClass h.toIsCompactFrame.torusElement}
  (hΛ : IsSplittingField (fun y => Conjugation.mk (h.toIsCompactFrame.torusElement y))
    Set.univ Λ)
  (hΛ₀ : ∀ (g : G) (A : ((Σ j, I j) → ℝ) ≃ₗ[ℝ] ((Σ j, I j) → ℝ))
    (hg : ∀ y, h.toIsCompactFrame.torusElement (A y) =
      g * h.toIsCompactFrame.torusElement y * g⁻¹)
    (hA : ∀ m : (Σ j, I j) → ℤ, ∃ m' : (Σ j, I j) → ℤ,
      A.symm (fun i => (m i : ℝ)) = fun i => (m' i : ℝ)),
    (∀ y, toMatrix G g * torusDir B φ y * (toMatrix G g).adjugate = torusDir B φ (A y)) →
      (Λ 0).map g A hg hA = Λ 0)
  {ℓ : (Σ j, I j) → (Σ j, I j) → ℤ}
  (hℓ : ∀ y, τ.HasLoopMonodromy h.toIsCompactFrame.torusElement
    (fun s => Conjugation.mk (h.toIsCompactFrame.torusElement (Pi.single y s)))
    fun y' => (ℓ y y' : ℝ))
  {k : J → ℤ} (hk : ∀ j, ∑ y, wallCoroot C ⟨j, none⟩ y • ℓ y =
    Function.extend (Sigma.mk j) (k j • (C j).toWeight (C j).highestRoot) 0)
  (hind : LinearIndependent ℤ ℓ)

include h hb hΛ hΛ₀ hℓ hk hind

-- the parts of the torus and of the coordinates are compared by unfolding
set_option maxHeartbeats 3200000 in
/-- **The value on the torus of the push-forwards from the identity**: one sign serves all
representations, and a representation with character `f` gives the class of the open alcove of
the antisymmetrisation of `e^ρ f`. -/
theorem exists_restrictClass_pushforwardFromOne (hC : ∀ j, (C j).IsSimple)
    {sg : Finset (Σ j, Option (I j)) → (Σ j, Option (I j)) → ℤ}
    {ec : ∀ Q a, ((∀ j, I j → ℤ) →₀ ℤ) →+ τ'.PartK (h.torusCell Q) a}
    (hnf : h.IsAlcoveNormalForm Fm (Λ 0) sg ec) {d : ℕ}
    (hd : ∑ j, Fintype.card (I j) ≤ d) (hde : Even (d + ∑ j, Fintype.card (I j)))
    {r : ℝ} {p : P} {π : G →* unitary (K →L[ℂ] K)} {s : lieSubmodule G → P}
    (hs : IsFrameSection τ r p π s) (hr : 0 < r)
    (hπc : ∀ v : K, Continuous fun g => (π g : K →L[ℂ] K) v)
    (hinj : InjOn (expGroup : lieSubmodule G → G) (Metric.ball 0 r))
    (hchar : ∀ χ : G →* Circle, Continuous χ → χ = 1) (S : SpinOrientation G d) :
    ∃ δ : ℤ, δ * δ = 1 ∧ ∀ (m : ℕ) (V : G →* Matrix (Fin m) (Fin m) ℂ)
      (f : AddMonoidAlgebra ℤ (∀ j, I j → ℤ)), Continuous V →
      Verlinde.AlcoveComplex.IsInvariant C f →
      (∀ y, (V (h.toIsCompactFrame.torusElement y)).trace =
        AddMonoidAlgebra.lift ℤ ℂ _ (torusWeight y) f) →
      ∀ w, IsPushforwardOfSplitClass τ S V w → h.restrictClass τ d w =
        (h.toIsCompactFrame.torusTwisting τ).pushTop
          (h.toIsCompactFrame.isOpen_torusImage h.isOpen_cellSet_empty) d
          (h.alcoveClass hb d (ec ∅ d (δ • antisymmetrization C (rhoShift C f)))) := by
  classical
  have hF := h.toIsCompactFrame
  -- the coordinates of the torus as a lattice quotient with its translations
  have hσc : IsBundleMapAlong hF.torusGroup.subtype
      ((hF.torusTwisting τ).pullback
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))) τ
      (fun y => Conjugation.mk (hF.torusElement y.out)) fun q => q.1.2.1 :=
    hF.isBundleMapAlong_coordinate τ
  have hp : IsLatticeQuotient
      (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))).1 hF.latticeWall :=
    hF.isLatticeQuotient_torusMap
  have hσ : ((hF.torusTwisting τ).pullback
      (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))).HalfBoxesVanish :=
    halfBoxesVanish _
  have hT : ∀ c : Σ j, I j, IsBundleMap
      ((hF.torusTwisting τ).pullback
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))))
      ((hF.torusTwisting τ).pullback
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))))
      (hF.latticeMap (Pi.single c 1)) (hF.latticeFrames τ (Pi.single c 1)) := fun c =>
    hF.isBundleMap_latticeFrames τ _
  have hTc := fun c => hF.latticeMap_single_out c
  have hinjT := unitShift_relations_injective_of_coordinates h hΛ hΛ₀ hℓ hk hind hσc
    continuous_subtype_val Subtype.val_injective Subtype.range_coe_subtype hσ hT hTc fun _ => rfl
  have hinc : Continuous hF.torusGroup.subtype := continuous_subtype_val
  -- the open alcove and the origin in the values of the simple roots
  let l : List (Σ j, I j) := Finset.univ.toList
  have hl : l.Nodup := Finset.nodup_toList _
  have hmem : ∀ i, i ∈ l := fun i => Finset.mem_toList.2 (Finset.mem_univ i)
  have hlen : l.length = ∑ j, Fintype.card (I j) := by
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_sigma]
  obtain ⟨m', hm'⟩ := hde.two_dvd
  have hj : d + l.length = 2 * m' := by rw [hlen, hm']
  have hlu : l.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.2 fun i => List.mem_toFinset.2 (hmem i)
  have hinv : ∀ (g : hF.torusGroup)
      (y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove),
      ((g • y).out : (Σ j, I j) → ℝ) = y.out := fun _ _ => rfl
  have hf : IsEmbedding (fun y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove =>
      (y.out : (Σ j, I j) → ℝ)) := IsEmbedding.subtypeVal
  have hsub : hF.alcoveSystem.alcove ⊆ range
      (fun y : WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove =>
        (y.out : (Σ j, I j) → ℝ)) := fun x hx => ⟨WithTrivialAction.mk ⟨x, hx⟩, rfl⟩
  have h₀ : MapsTo (alcoveCoord h h.wallCoord.symm) (h.torusCell ∅)
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ))) :=
    fun y _ => mem_coordBox.2 fun i => by simp [axisBox]
  have ho₀ : IsOpenEmbedding (h₀.restrict (alcoveCoord h h.wallCoord.symm)
      (h.torusCell ∅ : Set (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove))
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ)))) := by
    have := h.isOpenEmbedding_alcoveCell hinv hf hsub (Φ := alcoveCoord h h.wallCoord.symm)
      (fun _ => rfl) ∅
    exact this
  have hm : MapsTo (alcoveCoord h h.wallCoord.symm) (h.torusCell (Finset.univ.map simpleWall))
      (coordBox (G := hF.torusGroup) (axisBox l.toFinset univ) :
        Set (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ))) := by
    rw [hlu]
    exact h.mapsTo_alcoveCell hinv (fun _ => rfl) Finset.univ
  have ho : IsOpenEmbedding (hm.restrict (alcoveCoord h h.wallCoord.symm)
      (h.torusCell (Finset.univ.map simpleWall) :
        Set (WithTrivialAction hF.torusGroup hF.alcoveSystem.alcove))
      (coordBox (G := hF.torusGroup) (axisBox l.toFinset univ) :
        Set (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ)))) := by
    revert hm
    rw [hlu]
    intro hm
    exact h.isOpenEmbedding_alcoveCell hinv hf hsub (Φ := alcoveCoord h h.wallCoord.symm)
      (fun _ => rfl) Finset.univ
  refine (h.exists_pushK_eq_shiftsDown hinv hf hsub (fun _ => rfl)
    (isBundleMap_alcoveFrame h hb h.wallCoord.symm) hnf.sign hnf.cellBoundary_eq (e := ec)
    (ε := fun _ => 1) (fun _ => one_mul 1) (t := ec) (fun _ _ _ _ _ _ _ => (one_zsmul _).symm)
    hde h₀ ho₀ l hl hmem rfl hm ho).elim fun ε₁ hε₁ => ?_
  refine hnf.origin.elim fun ε₀ hε₀ => ?_
  -- the splitting at the identity and an eigenvector
  have hproj := hs.proj_base hr
  let R : τ.TorusSplitting hF.torusElement := TorusSplitting.ofRep hF.continuous_torusElement
    hF.torusElement_add hF.torusElement_intCast p π hπc hs.smul_base
  have hR : R.toClass = Λ 0 := hF.ofRep_toClass_eq hΛ hΛ₀ hπc hs.smul_base hproj
  obtain ⟨μ, x₀, hx₀, heig⟩ := R.exists_eigenvector
  obtain ⟨ν, hνc, heigν, hν⟩ := exists_torusCharacter hF hπc hx₀ heig
  -- the combination of the multiples of the generator
  refine (hF.exists_eq_sum_twistPart_coordClass hC h.cartan_eq h.cartan_eq_zero S h.wallCoord.symm
    hl hmem hj).elim fun δ hδ' => hδ'.elim fun ε hε' => hε'.elim fun z hz => ?_
  refine ⟨ε * δ * ε₁ * ε₀, ?_, fun m V f hV hf' htr w hw => ?_⟩
  · have he : ε * ε = 1 := by rcases hz.2.1 with rfl | rfl <;> rfl
    have hde' : δ * δ = 1 := by rcases hz.1 with rfl | rfl <;> rfl
    linear_combination (δ * δ * ε₁ * ε₁ * ε₀ * ε₀) * he + (ε₁ * ε₁ * ε₀ * ε₀) * hde' +
      (ε₀ * ε₀) * hε₁.1 + hε₀.1
  have hh : MapsTo (Subtype.val : hF.torusPart → Conjugation G)
      ((⊤ : SubMulAction hF.torusGroup hF.torusPart) : Set hF.torusPart)
      ((⊤ : SubMulAction G (Conjugation G)) : Set (Conjugation G)) := fun _ _ => trivial
  have hpr : IsProperMap (hh.restrict (Subtype.val : hF.torusPart → Conjugation G) _ _) :=
    ((isClosed_univ.isClosedEmbedding_subtypeVal.of_comp_iff (f := hh.restrict _ _ _)).1
      (hF.isClosed_torusPart.isClosedEmbedding_subtypeVal.comp
        isClosed_univ.isClosedEmbedding_subtypeVal)).isProperMap
  have hlm : MapsTo (hF.coordChange h.wallCoord.symm).1
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ)))
      (coordBox (G := hF.torusGroup) (axisBox (∅ : Finset (Σ j, I j)) univ) :
        Set (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ))) :=
    fun y _ => mem_coordBox.2 fun i => by simp [axisBox]
  have hlmo := isOpenEmbedding_restrict_of_forall_mem (hF.isOpenEmbedding_coordChange
    h.wallCoord.symm) (fun y => mem_coordBox_axisBox_empty y) hlm
  have hdc : Fintype.card (Σ j, I j) ≤ d := by rwa [Fintype.card_sigma]
  have hex : ∀ m : (Σ j, I j) → ℤ, ∃ f F, IsBundleMap
      ((hF.torusTwisting τ).pullback
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ))))
      ((hF.torusTwisting τ).pullback
        (hF.torusCoord (ContinuousLinearEquiv.refl ℝ ((Σ j, I j) → ℝ)))) f F ∧
      (∀ y i, (f y).out i = y.out i + (m i : ℝ)) ∧ ∀ q, (F q).1.2 = q.1.2 := fun m =>
    ⟨hF.latticeMap m, hF.latticeFrames τ m, hF.isBundleMap_latticeFrames τ m,
      hF.latticeMap_out m, fun _ => rfl⟩
  have hval := hF.exists_pullK_torus_eq_toTorus hs hr hπc hinj hr le_rfl hchar hx₀ hνc heigν S hV
    h.wallCoord.symm hw hp hT hTc (fun _ _ => rfl) hσ hinjT hex hdc
    (SG := ⊤) rfl hh hpr hlm hlmo
  refine hval.elim fun E hE' => hE'.elim fun hE hw' => hw'.elim fun wc hwc => ?_
  refine (hz.2.2.2 hV hf' htr hνc
    hν
    (hF.isProperSymbol_torusVector h.wallCoord.symm S.lie) _ hwc.2.1).elim
      fun N hN => hN.elim fun b hb' => hb'.elim fun χ hχ' => hχ'.elim fun hχ hsum => ?_
  let g := antisymmetrization C (rhoShift C f)
  have key := IsBundleMap.signPush_lineK_eq_zsmul_shiftsDown (τG := τ) (FG := fun q => q.1.2.1)
    (c₀ := Conjugation.mk (hF.torusElement 0)) (S := R) (v := x₀) (μ := μ) (g := g.mapDomain
      fun (ν : ∀ j, I j → ℤ) (p : Σ j, I j) => ν p.1 p.2)
    ((hF.torusTwisting τ).isBundleMap_frameMap (hF.coordChart h.wallCoord.symm hr)
      (hF.torusCoord h.wallCoord.symm) (hF.coordSqueezeMap h.wallCoord.symm hr) fun _ => rfl)
    (hF.isOpenEmbedding_coordSqueeze h.wallCoord.symm hr)
    (hF.sign_coordSqueeze h.wallCoord.symm hr)
    (trivialTwisting hF.torusGroup (WithTrivialAction hF.torusGroup ((Σ j, I j) → ℝ)) ℂ) hE
    (a₀ := fun y => ⟨hF.torusElement y, hF.torusElement_mem y⟩)
    (fun g => g.2.imp fun y hy => Subtype.ext hy) (inc := hF.torusGroup.subtype) (fun _ => rfl)
    hl hmem hj ?_ ?_ hx₀ heig ?_ hz.2.2.1 b χ hχ hsum.2
    ((isBundleMap_alcoveFrame h hb h.wallCoord.symm).pushK hm ho (d + l.length)
      (ec (Finset.univ.map simpleWall) (d + l.length) (ε₀ • g))) ?_
  · have e₁ := hε₁.2 (ε₀ • g)
    have e₂ : ((hF.torusTwisting τ).pullback (hF.torusCoord h.wallCoord.symm)).shiftsDown l hl d
        ((isBundleMap_alcoveFrame h hb h.wallCoord.symm).pushK hm ho (d + l.length)
          (ec (Finset.univ.map simpleWall) (d + l.length) (ε₀ • g))) =
        (isBundleMap_alcoveFrame h hb h.wallCoord.symm).pushK h₀ ho₀ d
          (ec ∅ d ((ε₁ * ε₀) • g)) := by
      exact eq_apply_mul_smul ((isBundleMap_alcoveFrame h hb h.wallCoord.symm).pushK h₀ ho₀ d)
        (ec ∅ d) hε₁.1 e₁
    refine hwc.2.2.trans ((congrArg _ (congrArg _ ((congrArg _ (congrArg _ hsum.1)).trans
      (key.trans ((congrArg (fun z => (ε * δ) • z) e₂).trans (smul_apply_apply_smul
        ((isBundleMap_alcoveFrame h hb h.wallCoord.symm).pushK h₀ ho₀ d) (ec ∅ d)
          ε δ ε₁ ε₀ g)))))).trans ?_)
    exact toTorus_pushK_alcove h hb h.wallCoord.symm hp hT hTc (fun _ _ => rfl) hσ hinjT hex hdc
      hlm hlmo h₀ ho₀ _
  · refine IsBundleMapAlong.isPointMap_restrict (g := fun y =>
      Conjugation.mk (hF.torusElement (h.wallCoord.symm y.out)))
      ⟨continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val),
        fun q => congrArg Subtype.val q.2.symm, fun _ _ => rfl, fun _ _ => rfl⟩
      hinc Subtype.val_injective fun u hu => ?_
    have hu0 : u.out = 0 := funext fun i => by
      simpa [axisBox, List.mem_toFinset.2 (hmem i)] using hu i
    rw [hu0, map_zero]
  · change τ.proj p = _
    rw [hproj, hF.torusElement_zero]
  · intro q hq
    refine hwc.1 q.1 (funext fun i => ?_) hq
    have h1 : q.1.1.1.out i ∈ axisBox l.toFinset univ i := q.2 i
    simpa [axisBox, List.mem_toFinset.2 (hmem i)] using h1
  · intro p₀
    have := h.subsingleton_torusCell_origin
    have := subsingleton_coordBox_axisBox (G := hF.torusGroup) (Z := l.toFinset) fun i =>
      List.mem_toFinset.2 (hmem i)
    have hw' := hasPartWeights_alcoveFrame h hb h.wallCoord.symm (nonempty_torusCell_origin h)
      hm ho (hε₀.2 hj (by omega))
    intro T hT' hTp e y he hr
    have hy := hw' inferInstance p₀ g T (hT'.trans hR) hTp e y he hr
    -- the two classes differ by proofs alone, and unfolding them to see this takes minutes
    with_reducible refine Eq.trans hy ?_
    rfl

end LowDimensionalTopology.FHT

end
