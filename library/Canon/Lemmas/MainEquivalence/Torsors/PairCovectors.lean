import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.SimplePoleSpan
import Canon.Lemmas.ClassicalLanglands.FormalDiscAtPoint.Laurent
import Canon.Lemmas.MainEquivalence.Uniformisation.LoopIsom
import Canon.Lemmas.MainEquivalence.Uniformisation.MovedCovectors
import Canon.MainEquivalence.SplitCovector

/-!
# A split pair determines its covector

Two covectors of the stack of bundles with one split pair are images of each other under an
isomorphism of the bundles: the loops between the adapted frames are those of the divisor, and in
these frames the covectors are the same sums of residues.

## Main results

* `SatakeTheory.MainEquivalence.IsSplitCovector.exists_isMap`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry HopfAlgebra
  Opposite
open AlgebraicSet ClassicalLanglands CurveField
open DerivedGeometry.ClassicalPrestack (Covector)
open LanglandsStatement (hopfGroup)
open Multiplicative (ofAdd)
open scoped KaehlerDifferential LaurentSeries

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t}
  {T T' : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}

/-- A frame on a disc is determined by its loop. -/
theorem IsLoop.eq_of_isLoop {s : RationalFrame X ⟨.of k k, T⟩} {r r' : DiscFrame ht ⟨.of k k, T⟩}
    {g : LoopGroup k H k} (h : IsLoop s r g) (h' : IsLoop s r' g) : r.hom = r'.hom := by
  obtain ⟨c, rfl⟩ := r.exists_act_eq r'
  have h₁ := mul_eq_right.1 ((existsUnique_isLoop s r).unique (isLoop_act_iff.1 h') h)
  obtain rfl : c = 1 := pointsMap_injective HahnSeries.ofPowerSeries_injective
    (h₁.trans (map_one (ArcGroup.toLoopGroup k H k)).symm)
  exact ((congrArg (fun z => lift r.hom z ≫ T.act) algHomEquivSpec_one).trans
    (T.action.act_one_point _)).symm

/-- A map of bundles that respects rational frames respects frames on a disc with the same loop. -/
theorem IsLoop.comp_eq {s : RationalFrame X ⟨.of k k, T⟩} {s' : RationalFrame X ⟨.of k k, T'⟩}
    {r : DiscFrame ht ⟨.of k k, T⟩} {r' : DiscFrame ht ⟨.of k k, T'⟩} {g : LoopGroup k H k}
    (h : IsLoop s r g) (h' : IsLoop s' r' g)
    {u : (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨.of k k, T⟩} (hu : u.map = 𝟙 _)
    (hs : s.hom ≫ u.torsor.hom = s'.hom) : r.hom ≫ u.torsor.hom = r'.hom := by
  obtain ⟨f, m⟩ := u
  obtain rfl : f = 𝟙 _ := hu
  have hw : X ◁ (algSpec (.of k)).map (𝟙 (CommAlgCat.of k k)).op = 𝟙 _ := by simp
  let r₁ : DiscFrame ht ⟨.of k k, T'⟩ := ⟨r.hom ≫ m.hom, by
    rw [Category.assoc, m.isPullback.w, reassoc_of% r.hom_proj, hw]
    exact Category.comp_id _⟩
  obtain ⟨q, hq, e⟩ := h
  have h₁ : IsLoop s' r₁ g := ⟨q, hq, by
    refine (congrArg (q ≫ ·) hs.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ m.hom) e).trans ?_))
    rw [Category.assoc, m.act_hom, comp_lift_assoc, lift_fst_assoc, lift_snd, Category.assoc]⟩
  exact h₁.eq_of_isLoop h'

variable [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
  {ξ' : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H))}

/-- A map of bundles carries covectors to those with the same form. -/
theorem isMap_of_forall_loopForm_eq (hG : IsReductive k H) {r : DiscFrame ht ⟨.of k k, T⟩}
    {r' : DiscFrame ht ⟨.of k k, T'⟩}
    {u : (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨.of k k, T⟩} (hu : u.map = 𝟙 _)
    (hr : r.hom ≫ u.torsor.hom = r'.hom)
    (h : ∀ v : tangentSpace k H k⸨X⸩, loopForm r ξ v = loopForm r' ξ' v) : ξ'.IsMap u ξ := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨f, m⟩ := u
  obtain rfl : f = 𝟙 _ := hu
  let F := Glueing.ofFrame (C := pointCover ht) ⟨.of k k, T⟩ r.hom r.hom_proj
  let F' := Glueing.ofFrame (C := pointCover ht) ⟨.of k k, T'⟩ r'.hom r'.hom_proj
  have h₁ : F.frame ≫ m.hom = (pointCover ht).disc.map (𝟙 (CommAlgCat.of k k)).op ≫ F'.frame :=
    hr.trans ((congrArg (· ≫ F'.frame) ((pointCover ht).disc.map_id _)).trans
      (Category.id_comp _)).symm
  have : IsIso (F'.restrictHom F ⟨𝟙 _, m⟩ h₁).map := inferInstanceAs (IsIso (𝟙 (CommAlgCat.of k k)))
  have h₂ := isMap_of_loopForm_eq (F := F') (F' := F) hG (φ := ξ') (φ' := ξ)
    (F'.restrictHom F ⟨𝟙 _, m⟩ h₁) fun v =>
      (congrArg _ (tangentBaseChange_mapCoeff_id v)).trans (h v)
  rwa [F'.hom_restrictHom F ⟨𝟙 _, m⟩ h₁] at h₂

variable {ι Λ Y : Type*} [AddCommGroup Λ] [AddCommGroup Y] [Fintype ι] {D : CellDatum k H ι Λ Y}
  {b : D.P.Base}

omit [IsAlgClosed k] [Algebra.FiniteType k H] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Forms on tangent vectors are determined by the conjugates of those with coordinates. -/
theorem eq_of_forall_bigCellTangent_eq {θ θ' : tangentSpace k H k⸨X⸩ → k} (g : LoopGroup k H k)
    (h : ∀ (c : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩),
      θ (tangentAdjoint g (bigCellTangent D.isRootHom (c, a))) =
        θ' (tangentAdjoint g (bigCellTangent D.isRootHom (c, a))))
    (v : tangentSpace k H k⸨X⸩) : θ v = θ' v := by
  obtain ⟨c, a, hv⟩ := D.exists_bigCellTangent_eq (tangentAdjoint g⁻¹ v)
  have hv' := tangentAdjoint_inv_tangentAdjoint g⁻¹ v
  rw [inv_inv, ← hv] at hv'
  rw [← hv']
  exact h c a

omit [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Covectors in adapted frames** for one divisor and the same differentials are the same. -/
theorem IsAdapted.exists_isLoop {d : Place k (FunctionField X) →₀ (Λ →+ ℤ)}
    {η : ι → Ω[FunctionField X⁄k]} {s : RationalFrame X ⟨.of k k, T⟩}
    {s' : RationalFrame X ⟨.of k k, T'⟩} {r : DiscFrame ht ⟨.of k k, T⟩}
    {r' : DiscFrame ht ⟨.of k k, T'⟩} (h : IsAdapted D ⊥ d η ξ s r)
    (h' : IsAdapted D ⊥ d η ξ' s' r') : ∃ g : LoopGroup k H k, (IsLoop s r g ∧ IsLoop s' r' g) ∧
      ∀ v : tangentSpace k H k⸨X⸩, loopForm r ξ v = loopForm r' ξ' v := by
  obtain ⟨u, y, f, hu, hy, hf, hl, h⟩ := h
  obtain ⟨u', y', f', hu', hy', hf', hl', h'⟩ := h'
  obtain rfl : u = 1 := hu
  obtain rfl : u' = 1 := hu'
  obtain rfl : y = y' := (LinearMap.IsPerfPair.bijective_right D.P.toLinearMap).1
    (LinearMap.ext fun m => (hy m).symm.trans (hy' m))
  obtain rfl : f = f' := funext fun i => smul_left_injective _
    (D_ne_zero_of_ord_eq_one _ (FunctionField.ord_ofGerm ht)) ((hf i).trans (hf' i).symm)
  exact ⟨_, ⟨hl, hl'⟩,
    eq_of_forall_bigCellTangent_eq _ fun c a => (h c a).trans (h' c a).symm⟩

/-- **A split pair determines its covector.** -/
theorem IsSplitCovector.exists_isMap (hG : IsReductive k H) {p : RootPair X D b}
    (h : IsSplitCovector p ξ) (h' : IsSplitCovector p ξ') :
    ∃ u : (⟨.of k k, T'⟩ : BunPoint X (hopfGroup k H)) ⟶ ⟨.of k k, T⟩, ξ'.IsMap u ξ := by
  have : Algebra.FinitePresentation k H := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨s, η, hη, hη₀, hs⟩ := h
  obtain ⟨s', η', hη', hη₀', hs'⟩ := h'
  obtain rfl : η = η' := funext fun i => by
    by_cases hi : i ∈ b.support
    · exact (hη ⟨i, hi⟩).trans (hη' ⟨i, hi⟩).symm
    · exact (hη₀ i hi).trans (hη₀' i hi).symm
  have key (x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) :
      ∃ (t : X.left.presheaf.stalk (ratPointImage x)) (ht : IsUniformizerAt x t)
        (r : DiscFrame ht ⟨.of k k, T⟩) (r' : DiscFrame ht ⟨.of k k, T'⟩) (g : LoopGroup k H k),
        (IsLoop s r g ∧ IsLoop s' r' g) ∧
          ∀ v : tangentSpace k H k⸨X⸩, loopForm r ξ v = loopForm r' ξ' v := by
    have := CurveBridge.isIntegral X.hom
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    obtain ⟨t, ht⟩ := exists_isUniformizerAt x
    obtain ⟨r, hr⟩ := hs x t ht
    obtain ⟨r', hr'⟩ := hs' x t ht
    exact ⟨t, ht, r, r', hr.exists_isLoop hr'⟩
  obtain ⟨u, hu, hsu⟩ := exists_hom_of_isLoop s s' fun x =>
    have ⟨t, ht, r, r', g, h, _⟩ := key x
    ⟨t, ht, r, r', g, h⟩
  have := infinite_place (k := k) (K := FunctionField X)
  obtain ⟨x, -⟩ := FunctionField.exists_place_eq (Classical.arbitrary (Place k (FunctionField X)))
  obtain ⟨t, ht, r, r', g, ⟨h, h'⟩, hv⟩ := key x
  exact ⟨u, isMap_of_forall_loopForm_eq hG hu (h.comp_eq h' hu hsu) hv⟩

end SatakeTheory.MainEquivalence

end
