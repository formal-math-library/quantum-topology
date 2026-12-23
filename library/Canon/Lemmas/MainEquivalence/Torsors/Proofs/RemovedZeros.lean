import Canon.Lemmas.AffineGrassmannian.MultiplicativeGroup
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.ModifyingLoops
import Canon.Lemmas.MainEquivalence.Covectors.Proofs.SplitLimits
import Canon.Lemmas.MainEquivalence.Torsors.MovedCovectors
import Canon.Lemmas.MainEquivalence.Torsors.OppositeCoweights
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.CrystalPairs
import Canon.Lemmas.MainEquivalence.Torsors.Proofs.PairCovectors
import Canon.Lemmas.MainEquivalence.Torsors.RemovingZeros
import Canon.Lemmas.MainEquivalence.Torsors.SplitFrames

/-!
# Removing the zeros of a split pair

A split pair whose covector belongs to an eigenobject has zeros. At one point of the curve the
bundle can be changed by loops so that the covector stays regular. If the pair without these zeros
does not belong to the eigenobject, nor one with fewer zeros, then the given one is the only change
that is bounded by its zeros, and this contradicts what is known on the covectors of eigenobjects.

## Main results

* `SatakeTheory.MainEquivalence.tpow_mem_modifyingLoops_iff`: translations change split pairs.
* `SatakeTheory.MainEquivalence.mem_splitPairs_or_exists`: removing zeros.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry AlgebraicSet DerivedGeometry DerivedGeometry.ClassicalPrestack
  ClassicalLanglands LanglandsStatement LanglandsTheory HopfAlgebra CurveField KaehlerDifferential
  Opposite
open CategoryTheory.MonoidalCategory CartesianMonoidalCategory
open Multiplicative (ofAdd)
open scoped PowerSeries LaurentSeries

attribute [local instance 1200] HahnSeries.powerSeriesAlgebra

namespace SatakeTheory.MainEquivalence

namespace IsSplitFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
  {ι Λ : Type u} [AddCommGroup Λ] [Module.Finite ℤ Λ] [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)}
  [D.P.IsReduced] {b : D.P.Base} (hG : IsReductive k H) (hsurj : Function.Surjective D.torus)
  {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
  {ht : IsUniformizerAt x t} {r : DiscFrame ht ⟨.of k k, T⟩} {p q : RootPair X D b}
  (h : IsSplitFrame p ξ r) (hev : ∀ x l, D.P.toLinearMap x l = l x) (hf : q.form = p.form)
  {l : Λ →+ ℤ} (hd : p.divisor = q.divisor + .single (FunctionField.place x) l)

include hG hsurj h hev hf hd

/-- **Loops change the covector of a split pair** into one of the pair with fewer zeros. -/
theorem isCovectorAt {b' : D.P.Base} {U : Subgroup (LoopGroup k H k)}
    (hU : U = ⊥ ∨ U = D.loopUnipotent b') {u c g : LoopGroup k H k} (hu : u ∈ U)
    (hc : c ∈ (ArcGroup.toLoopGroup k H k).range) (hg : g = u * D.tpow (ofAdd l) * c)
    {F : Glueing (r.offPoint.move (loopSection k H (.of k k) g))}
    {ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun} (hξ' : IsMoved r ξ g ξ') :
    IsCovectorAt (T := F.torsor) U b.support q ξ' := by
  obtain ⟨s, η, hη, hη', hs, hr⟩ := h
  subst hg
  refine IsMoved.isCovectorAt hG hsurj hU hη hη' hs hr hu hc hξ' hf (fun m => ?_) fun z hz => ?_
  · rw [hd, hev, Finsupp.add_apply, Finsupp.single_eq_same, AddMonoidHom.add_apply]
  · rw [hd, Finsupp.add_apply, Finsupp.single_eq_of_ne hz, add_zero]

/-- **Translations change the covector of a split pair** into one of the pair with fewer zeros. -/
theorem exists_isMoved : ∃ (F : Glueing (r.offPoint.move (loopSection k H (.of k k)
      (D.tpow (ofAdd l))))) (ξ' : Covector (X := bunStack X (hopfGroup k H)) F.toBun),
    IsMoved r ξ (D.tpow (ofAdd l)) ξ' ∧ IsSplitCovector (T := F.torsor) q ξ' := by
  have : Algebra.Smooth k H := hG.1
  obtain ⟨F⟩ := Glueing.nonempty (r.offPoint.move (loopSection k H (.of k k) (D.tpow (ofAdd l))))
  obtain ⟨ξ', hξ'⟩ := SatakeTheory.MainEquivalence.exists_isMoved r ξ (D.tpow (ofAdd l)) F (by
    obtain ⟨s, η, hη, hη', -, hr⟩ := h
    refine hr.loopForm_tpow_integral hη hη' fun i => ?_
    have h₁ := q.nonneg i (FunctionField.place x)
    rw [hf, map_neg] at h₁
    rw [SplitPair.zeros, map_neg, hd, hev, Finsupp.add_apply, Finsupp.single_eq_same,
      AddMonoidHom.add_apply]
    omega)
  exact ⟨F, ξ', hξ', h.isCovectorAt hG hsurj hev hf hd (b' := b) (.inl rfl) (one_mem _)
    (one_mem _) (by simp) hξ'⟩

end IsSplitFrame

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ] [Module.Finite ℤ Λ]
  {L : StackLine (bunStack X (hopfGroup k H))} (hG : IsReductive k H)
  {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced] {b b' : D.P.Base}
  (hsurj : Function.Surjective D.torus) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  {N : StableHomotopy (isStableCategory_halfTwisted L)} {K : Type u} [Field K] [Algebra k K]
  {α : K →ₐ[k] End ((ofHalfTwisted L).obj N)}

include hG hsurj hev in
/-- **Translations and split pairs**: a translation gives a covector of the crystal if the pair with
fewer zeros belongs to the crystal. -/
theorem tpow_mem_modifyingLoops_iff {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
    {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
    {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
    {r : DiscFrame ht ⟨.of k k, T⟩}
    {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
    {p q : RootPair X D b} (h : IsSplitFrame p ξ r) (hf : q.form = p.form) {l : Λ →+ ℤ}
    (hd : p.divisor = q.divisor + .single (FunctionField.place x) l) :
    D.tpow (ofAdd l) ∈ modifyingLoops α r ξ ↔ q ∈ splitPairs D b α := by
  constructor
  · rintro ⟨F, ξ', hξ', hN⟩
    exact ⟨F.torsor, ξ', h.isCovectorAt hG hsurj hev hf hd (b' := b) (.inl rfl) (one_mem _)
      (one_mem _) (by simp) hξ', hN⟩
  · rintro ⟨T', ξ', hq, hN⟩
    obtain ⟨F, ξ'', hξ'', hq'⟩ := h.exists_isMoved hG hsurj hev hf hd
    exact ⟨F, ξ'', hξ'', hN.of_isSplitCovector hG hq hq'⟩

include hG hsurj hev in
/-- **Removing zeros**: a split pair without zeros at a point belongs to a crystal if one with zeros
there does, or one with fewer zeros belongs to it. The hypothesis `h` holds for eigenobjects. -/
theorem mem_splitPairs_or_exists (hb' : ∀ i, b'.IsPos i ↔ ¬ b.IsPos i)
    (h : ∀ {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
      {t : X.left.presheaf.stalk (ratPointImage x)} {ht : IsUniformizerAt x t}
      {T : SchemeTorsor (hopfGroup k H) (X ⊗ (algSpec (.of k)).obj (op (.of k k)))}
      (r : DiscFrame ht ⟨.of k k, T⟩)
      {ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))}
      {l : Λ →+ ℤ}, b.IsDominantCoweight l → D.tpow (ofAdd l) ∈ modifyingLoops α r ξ →
      (∀ g ∈ modifyingLoops α r ξ, g ∈ D.schubertUnion b l →
        (D.tpow (ofAdd l))⁻¹ * g ∈ (ArcGroup.toLoopGroup k H k).range) → IsCovectorOf α ξ)
    {p q : RootPair X D b} (hp : p ∈ splitPairs D b α) {y : Place k (FunctionField X)}
    {l : Λ →+ ℤ} (hl : ∀ i : b.support, 0 ≤ l (-D.P.root i)) (hf : p.form = q.form)
    (hd : p.divisor = q.divisor + .single y l) (hq : ∀ i, q.zeros i y = 0) :
    q ∈ splitPairs D b α ∨ ∃ q' ∈ splitPairs D b α, ∃ l' : Λ →+ ℤ,
      (∀ i : b.support, 0 ≤ l' (-D.P.root i)) ∧ l' (-b.twoRho) < l (-b.twoRho) ∧
        q'.form = q.form ∧ q'.divisor = q.divisor + .single y l' := by
  obtain ⟨x, rfl⟩ := FunctionField.exists_place_eq y
  obtain ⟨t, ht⟩ : ∃ t, IsUniformizerAt x t := by
    have := CurveBridge.isIntegral X.hom
    have := CurveBridge.isDiscreteValuationRing_stalk X.hom (isClosed_singleton_ratPointImage x)
    exact exists_isUniformizerAt x
  have hb₁ (i) : b.IsPos i ↔ ¬ b'.IsPos i := by rw [hb', not_not]
  have hneg {l : Λ →+ ℤ} : b.IsDominantCoweight (-l) ↔ ∀ i : b.support, 0 ≤ l (-D.P.root i) := by
    rw [Subtype.forall]
    refine forall₂_congr fun i _ => ?_
    rw [RootPairing.root', hev, AddMonoidHom.neg_apply, map_neg]
  have hdom {l : Λ →+ ℤ} : (∀ i : b.support, 0 ≤ l (-D.P.root i)) ↔ b'.IsDominantCoweight l :=
    hneg.symm.trans ⟨fun h => neg_neg l ▸ h.neg hb', fun h => h.neg hb₁⟩
  -- the covector of `q`
  obtain ⟨T, ξ, hT⟩ : ∃ (T : SchemeTorsor (hopfGroup k H)
      (X ⊗ (algSpec (.of k)).obj (op (.of k k))))
      (ξ : Covector (X := bunStack X (hopfGroup k H)) (⟨.of k k, T⟩ : BunPoint X (hopfGroup k H))),
      IsSplitCovector q ξ := by
    obtain ⟨T, ξ, h, -⟩ := hp
    obtain ⟨r, hr⟩ := h.exists_isSplitFrame ht
    obtain ⟨F, ξ', -, h'⟩ := hr.exists_isMoved hG hsurj hev hf.symm hd
    exact ⟨F.torsor, ξ', h'⟩
  obtain ⟨r, hr⟩ := hT.exists_isSplitFrame ht
  have hiff {q' : RootPair X D b} (hf' : q'.form = q.form) {m : Λ →+ ℤ}
      (hd' : q.divisor = q'.divisor + .single (FunctionField.place x) m) :=
    tpow_mem_modifyingLoops_iff (α := α) hG hsurj hev hr hf' hd'
  have hone : 1 ∈ modifyingLoops α r ξ ↔ q ∈ splitPairs D b α := by
    have := hiff (q' := q) rfl (m := 0) (by simp)
    rwa [ofAdd_zero, map_one] at this
  -- its values near the point
  obtain ⟨s, ω, hω, hω', -, hs⟩ := id hr
  obtain ⟨g, hg, hg₀, hg₁⟩ := hs.exists_coeff hω hω'
  have hval (c : Λ →+ k⸨X⸩) (a : ι → k⸨X⸩) : loopForm r ξ (bigCellTangent D.isRootHom (c, a)) =
      ∑ i, (a i * g 0 i).coeff (-1) := by
    have := hg 0 c a
    rwa [ofAdd_zero, map_one, tangentAdjoint_one, LinearMap.id_apply] at this
  have hB : ∀ v ∈ D.borelTangent b' k⸨X⸩, loopForm r ξ v = 0 := by
    rintro _ ⟨⟨c, a⟩, ha, rfl⟩
    refine (hval c a).trans (Finset.sum_eq_zero fun i _ => ?_)
    by_cases hi : i ∈ b.support
    · rw [show a i = 0 from ha i ((hb₁ i).1 (b.isPos_of_mem_support hi)), zero_mul,
        HahnSeries.coeff_zero]
    · rw [hg₀ 0 i hi, mul_zero, HahnSeries.coeff_zero]
  have hu (i : b.support) : ∃ u : k⟦X⟧ˣ, HahnSeries.ofPowerSeries ℤ k u = g 0 i := by
    obtain ⟨u, hu⟩ := (LaurentSeries.order_eq_zero_iff_mem_range (Units.mk0 _ (hg₁ 0 i).1)).1 (by
      rw [Units.val_mk0, (hg₁ 0 i).2, hq, map_zero, add_zero])
    exact ⟨u, congrArg Units.val hu⟩
  choose u hu using hu
  classical
  let q₁ (i : ι) : k⟦X⟧ˣ := if h : i ∈ b.support then u ⟨i, h⟩ else 1
  have hθ (j) (hj : b'.height j = -1) (a : k⸨X⸩) :
      loopForm r ξ (a • (D.isRootHom j).rootTangent k⸨X⸩) =
        (a * HahnSeries.ofPowerSeries ℤ k (q₁ j)).coeff (-1) := by
    have hj' : j ∈ b.support := b.mem_support_of_height_eq_one (by
      rw [RootPairing.Base.height_eq_neg hb'] at hj
      omega)
    have h₁ : a • (D.isRootHom j).rootTangent k⸨X⸩ =
        bigCellTangent D.isRootHom (0, Pi.single j a) := by
      rw [bigCellTangent_apply, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp),
        Pi.single_eq_same, map_zero, zero_add]
    rw [h₁, hval, Finset.sum_eq_single j (fun i _ hi => by simp [hi]) (by simp), Pi.single_eq_same]
    simp only [q₁, dif_pos hj', hu]
  -- the changes of the bundle on which the covector belongs to the eigenobject
  have hreg : ∀ g ∈ modifyingLoops α r ξ, ∀ v : tangentSpace k H k⟦X⟧,
      loopForm r ξ (tangentAdjoint g (integral v)) = 0 := by
    rintro g ⟨F, ξ', hξ', -⟩ v
    exact hξ'.loopForm_eq_zero v
  have hsplit : ∀ g ∈ modifyingLoops α r ξ, ∀ m, g ∈ D.semiOrbit b' m →
      D.tpow (ofAdd m) ∈ modifyingLoops α r ξ := by
    rintro g hg' m ⟨v, hv, _, ⟨c, rfl⟩, rfl⟩
    have hm := hdom.2 (CellDatum.isDominantCoweight_of_forall hB hθ hv (y := -m) (c := c) (by
      rw [neg_neg]
      exact hreg _ hg'))
    let q' : RootPair X D b := q.addSingle (FunctionField.place x) (-m) fun i => by
      rw [hq, zero_add]
      exact hm i
    have hq' : q.divisor = q'.divisor + .single (FunctionField.place x) m := by
      simp [q', SplitPair.addSingle]
    obtain ⟨F, ξ', hξ', hN'⟩ := hg'
    obtain ⟨s, ω, h₁, h₂, h₃⟩ :=
      hr.isCovectorAt hG hsurj (q := q') hev rfl hq' (.inr rfl) hv ⟨c, rfl⟩ rfl hξ'
    exact (hiff (q' := q') rfl hq').2 (hN'.exists_isSplitCovector hG hsurj hb'
      ⟨s, ω, h₁, fun i hi => h₂ i fun h => hi (b.isPos_of_mem_support h), h₃⟩)
  obtain ⟨n, hn, V, -⟩ := HopfAlgebra.exists_weightRep D.torus
  have : NeZero n := ⟨hn.ne'⟩
  obtain h | ⟨ν, hν, hle, hne, h⟩ := V.one_mem_or_exists_tpow_mem hB hθ hsurj hreg hsplit
    (hdom.1 hl) fun h' => hone.2 ⟨T, ξ, hT, h r (hneg.2 hl)
      ((hiff hf (by rw [hd, Finsupp.single_neg, add_neg_cancel_right])).2 hp) fun g hg hgl => by
        rw [ofAdd_neg, map_inv, inv_inv]
        exact h' g hg (neg_neg l ▸ CellDatum.inv_mem_schubertUnion hb' hgl)⟩
  · exact .inl (hone.1 h)
  · let q' : RootPair X D b := q.addSingle (FunctionField.place x) ν fun i => by
      rw [hq, zero_add]
      exact hdom.2 hν i
    refine .inr ⟨q', (hiff (q' := q') rfl ?_).1 h, ν, hdom.2 hν, ?_, rfl, rfl⟩
    · simp [q', SplitPair.addSingle]
    · have h₁ := RootPairing.Base.toLinearMap_twoRho_pos
        (RootPairing.Base.neg_mem_corootCone hb₁ hle) (neg_ne_zero.2 (sub_ne_zero.2 hne.symm))
      rw [hev] at h₁
      simp only [map_neg, AddMonoidHom.neg_apply, AddMonoidHom.sub_apply] at h₁ ⊢
      omega

end SatakeTheory.MainEquivalence

end
