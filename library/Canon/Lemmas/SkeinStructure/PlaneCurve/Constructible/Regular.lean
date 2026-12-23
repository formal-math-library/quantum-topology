/-
Locally closed sets, and invariance under regular bijections.
-/
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Collapse
import Canon.Lemmas.SkeinStructure.PlaneCurve.Constructible.Integral
import Mathlib.Topology.LocallyClosed

/-!
# The Euler characteristic of locally closed sets, and invariance

On a difference of algebraic sets the Euler characteristic is that of the one-point
compactification, less one, so homeomorphic differences have one value.  A constructible set is a
finite disjoint union of such differences, so a bijection that is regular both ways preserves the
Euler characteristic.

## Main results

* `SkeinStructure.Constructible.IsConstructible.exists_locallyClosed_cover`: the disjoint pieces.
* `SkeinStructure.Constructible.chi_diff_eq_onePoint`: the value on a difference.
* `SkeinStructure.Constructible.chi_eq_of_bijOn`: invariance.
-/

open Set Topology AlgebraicTopology

noncomputable section

namespace SkeinStructure.Constructible

variable {σ τ : Type}

/-- A constructible set is a disjoint union of finitely many differences of algebraic sets. -/
theorem IsConstructible.exists_locallyClosed_cover {S : Set (σ → ℝ)} (hS : IsConstructible S) :
    ∃ J : Finset (Set (σ → ℝ)),
      (∀ D ∈ J, ∃ A B, IsAlgebraic A ∧ IsAlgebraic B ∧ D = A \ B) ∧
        (J : Set (Set (σ → ℝ))).PairwiseDisjoint id ∧ (⋃ D ∈ J, D) = S := by
  classical
  obtain ⟨l, hl⟩ := LinearMap.mem_range.1 hS
  have hval : ∀ x, S.indicator (1 : (σ → ℝ) → ℤ) x =
      ∑ A ∈ l.support, l A * A.1.indicator 1 x := fun x => by
    rw [← hl]
    simp [combination, Finsupp.linearCombination_apply, Finsupp.sum]
  let atom : Finset {A : Set (σ → ℝ) // IsAlgebraic A} → Set (σ → ℝ) := fun T =>
    (⋂ A ∈ T, A.1) \ ⋃ A ∈ l.support \ T, A.1
  have hatom : ∀ T, T ⊆ l.support → ∀ x,
      x ∈ atom T ↔ T = l.support.filter fun A => x ∈ A.1 := by
    intro T hT x
    simp only [atom, mem_sdiff, mem_iInter, mem_iUnion, Finset.mem_sdiff, not_exists]
    refine ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => ?_⟩
    · ext A
      simp only [Finset.mem_filter]
      exact ⟨fun hA => ⟨hT hA, h₁ A hA⟩,
        fun ⟨hA, hx⟩ => by_contra fun hn => h₂ A ⟨hA, hn⟩ hx⟩
    · subst h
      simp only [Finset.mem_filter]
      exact ⟨fun A hA => hA.2, fun A hA hx => hA.2 ⟨hA.1, hx⟩⟩
  have hclosed : ∀ T : Finset {A : Set (σ → ℝ) // IsAlgebraic A},
      IsAlgebraic (⋂ A ∈ T, A.1) ∧ IsAlgebraic (⋃ A ∈ T, A.1) := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using And.intro isAlgebraic_univ isAlgebraic_empty
    | insert a t _ ih =>
      rw [Finset.set_biInter_insert, Finset.set_biUnion_insert]
      exact ⟨a.2.inter ih.1, a.2.union ih.2⟩
  refine ⟨(l.support.powerset.filter fun T => (atom T ∩ S).Nonempty).image atom,
    fun D hD => ?_, ?_, subset_antisymm ?_ fun x hx => ?_⟩
  · obtain ⟨T, -, rfl⟩ := Finset.mem_image.1 hD
    exact ⟨_, _, (hclosed T).1, (hclosed _).2, rfl⟩
  · rintro D hD D' hD' hne
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨T', hT', rfl⟩ := Finset.mem_image.1 hD'
    refine disjoint_left.2 fun x hx hx' => hne ?_
    rw [(hatom T (Finset.mem_powerset.1 (Finset.mem_filter.1 hT).1) x).1 hx,
      (hatom T' (Finset.mem_powerset.1 (Finset.mem_filter.1 hT').1) x).1 hx']
  · refine iUnion₂_subset fun D hD x hx => ?_
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.1 hD
    obtain ⟨hT, y, hy, hyS⟩ := Finset.mem_filter.1 hT
    have hTs := Finset.mem_powerset.1 hT
    have hfil : ∀ A ∈ l.support, (x ∈ A.1 ↔ y ∈ A.1) := fun A hA => by
      have e := ((hatom T hTs x).1 hx).symm.trans ((hatom T hTs y).1 hy)
      simpa [hA] using congrArg (A ∈ ·) e
    have h : S.indicator (1 : (σ → ℝ) → ℤ) x = S.indicator 1 y := by
      rw [hval, hval]
      refine Finset.sum_congr rfl fun A hA => ?_
      by_cases h₁ : x ∈ A.1
      · simp [h₁, (hfil A hA).1 h₁]
      · rw [indicator_of_notMem h₁, indicator_of_notMem fun h₂ => h₁ ((hfil A hA).2 h₂)]
    by_contra hxS
    simp [hxS, hyS] at h
  · have hx' : x ∈ atom (l.support.filter fun A => x ∈ A.1) :=
      (hatom _ (Finset.filter_subset _ _) x).2 rfl
    exact mem_iUnion₂.2 ⟨_, Finset.mem_image_of_mem _ (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (Finset.filter_subset _ _), x, hx', hx⟩), hx'⟩

/-- An open piece of a compact Hausdorff space receives the space as its one-point
compactification. -/
theorem exists_collapse {U K : Type} [TopologicalSpace U] [TopologicalSpace K] [T2Space K]
    [CompactSpace K] {ι : U → K} (hι : IsOpenEmbedding ι) :
    ∃ q : C(K, OnePoint U), (∀ u, q (ι u) = u) ∧ ∀ k, k ∉ range ι → q k = OnePoint.infty := by
  classical
  let q : K → OnePoint U := fun k => if h : ∃ u, ι u = k then (h.choose : OnePoint U)
    else OnePoint.infty
  have hq : ∀ u, q (ι u) = u := fun u => by
    have h : ∃ v, ι v = ι u := ⟨u, rfl⟩
    simp only [q, dif_pos h, hι.injective h.choose_spec]
  have hq' : ∀ k, k ∉ range ι → q k = OnePoint.infty := fun k hk => dif_neg hk
  refine ⟨⟨q, continuous_def.2 fun s hs => ?_⟩, hq, hq'⟩
  have himage : q ⁻¹' s ∩ range ι = ι '' ((↑) ⁻¹' s) := by
    ext k
    constructor
    · rintro ⟨hk, u, rfl⟩
      exact ⟨u, by simpa [hq] using hk, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨by simpa [hq] using hu, u, rfl⟩
  by_cases hinf : OnePoint.infty ∈ s
  · obtain ⟨hC, -⟩ := (OnePoint.isOpen_iff_of_mem' hinf).1 hs
    have e : q ⁻¹' s = (ι '' ((↑) ⁻¹' s)ᶜ)ᶜ := by
      ext k
      by_cases hk : k ∈ range ι
      · obtain ⟨u, rfl⟩ := hk
        simp [hq, hι.injective.mem_set_image]
      · simp only [mem_preimage, hq' k hk, hinf, mem_compl_iff, true_iff]
        exact fun ⟨u, _, hu⟩ => hk ⟨u, hu⟩
    rw [e]
    exact (hC.image hι.continuous).isClosed.isOpen_compl
  · have e : q ⁻¹' s = ι '' ((↑) ⁻¹' s) := by
      rw [← himage]
      exact (inter_eq_left.2 fun k hk => by_contra fun hkr => hinf (hq' k hkr ▸ hk)).symm
    rw [e]
    exact hι.isOpenMap _ (hs.preimage OnePoint.continuous_coe)

variable [Fintype σ] [Fintype τ]

/-- On a difference of algebraic sets the Euler characteristic is that of the one-point
compactification, less one. -/
theorem chi_diff_eq_onePoint {A B : Set (σ → ℝ)} (hA : IsAlgebraic A) (hB : IsAlgebraic B) :
    chi (A \ B) = eulerCharacteristic (OnePoint ↥(A \ B)) - 1 := by
  obtain ⟨e, N, he, heN, hmodel⟩ := exists_sphereModel σ
  obtain ⟨hKa, hK, ⟨eK⟩⟩ := hmodel A hA
  obtain ⟨hLa, hL, ⟨eL⟩⟩ := hmodel (A ∩ B) (hA.inter hB)
  set K := insert N (e '' A)
  set L := insert N (e '' (A ∩ B))
  have hLK : L ⊆ K := insert_subset_insert (image_mono inter_subset_left)
  have hKc : CompactSpace K := isCompact_iff_compactSpace.1 hK
  let ι : ↥(A \ B) → K := fun x => ⟨e x, Or.inr ⟨x, x.2.1, rfl⟩⟩
  have hrange : range ι = {k : K | (k : Option σ → ℝ) ∉ L} := by
    ext k
    constructor
    · rintro ⟨x, rfl⟩ (h | ⟨y, hy, hyx⟩)
      · exact heN _ h
      · exact x.2.2 (he.injective hyx ▸ hy.2)
    · intro hk
      rcases k.2 with h | ⟨x, hx, hxk⟩
      · exact absurd (Or.inl h) hk
      · exact ⟨⟨x, hx, fun hxB => hk (Or.inr ⟨x, ⟨hx, hxB⟩, hxk⟩)⟩, Subtype.ext hxk⟩
  have hι : IsOpenEmbedding ι := ⟨(he.comp IsEmbedding.subtypeVal).codRestrict K _, by
    rw [hrange]
    exact hL.isClosed.isOpen_compl.preimage continuous_subtype_val⟩
  have hloc : LocallyCompactSpace ↥(A \ B) :=
    (hA.isClosed.isLocallyClosed.inter hB.isClosed.isOpen_compl.isLocallyClosed).locallyCompactSpace
  obtain ⟨q, hq, hq'⟩ := exists_collapse hι
  have hout : ∀ k : K, (k : Option σ → ℝ) ∈ L → q k = OnePoint.infty := fun k hk =>
    hq' k (by rw [hrange]; exact not_not_intro hk)
  have key := eulerCharacteristic_collapse hK hL.isClosed hLK hKa.isNbhdRetract
    hLa.isNbhdRetract q (fun y => by
      induction y using OnePoint.rec with
      | infty => exact ⟨⟨N, Or.inl rfl⟩, hout _ (Or.inl rfl)⟩
      | coe x => exact ⟨ι x, hq x⟩)
    (z := OnePoint.infty) (fun k => ⟨fun h => by_contra fun hk => by
        obtain ⟨x, rfl⟩ : k ∈ range ι := by rw [hrange]; exact hk
        exact OnePoint.coe_ne_infty x ((hq x).symm.trans h), hout k⟩)
    (fun k hk k' hk' hkk' => by
      obtain ⟨x, rfl⟩ : k ∈ range ι := by rw [hrange]; exact hk
      obtain ⟨x', rfl⟩ : k' ∈ range ι := by rw [hrange]; exact hk'
      rw [hq, hq] at hkk'
      rw [OnePoint.coe_injective hkk'])
  have hAB : chi (A \ B) = chi (A \ (A ∩ B)) := congrArg chi (sdiff_self_inter).symm
  rw [hAB,
    chi_diff hA.isConstructible (hA.inter hB).isConstructible inter_subset_left,
    chi_eq_closedValue hA, chi_eq_closedValue (hA.inter hB), closedValue, closedValue,
    eulerCharacteristic_eq_of_homeomorph eK, eulerCharacteristic_eq_of_homeomorph eL]
  linarith

/-- A regular bijection with regular inverse preserves the Euler characteristic. -/
theorem chi_eq_of_bijOn {X : Set (σ → ℝ)} {Y : Set (τ → ℝ)} (hX : IsConstructible X)
    (hY : IsConstructible Y) (f : (σ → ℝ) → τ → ℝ) (g : (τ → ℝ) → σ → ℝ) (hf : IsRegularOn f X)
    (hg : IsRegularOn g Y) (hfg : InvOn g f X Y) (hfm : MapsTo f X Y) (hgm : MapsTo g Y X) :
    chi X = chi Y := by
  classical
  obtain ⟨J, hJ, hJd, hJu⟩ := hY.exists_locallyClosed_cover
  have hJY : ∀ C ∈ J, C ⊆ Y := fun C hC => hJu ▸ subset_biUnion_of_mem (u := fun D => D) hC
  have hJc : ∀ C ∈ J, IsConstructible C := fun C hC => by
    obtain ⟨A, B, hA, hB, rfl⟩ := hJ C hC
    exact hA.isConstructible.diff hB.isConstructible
  have hpre : ∀ C ∈ J, IsConstructible (X ∩ f ⁻¹' C) := fun C hC =>
    hf.isConstructible_preimage hX (hJc C hC)
  have hpieces : ∀ C ∈ J, chi (X ∩ f ⁻¹' C) = chi C := by
    intro C hC
    obtain ⟨A, B, hA, hB, rfl⟩ := hJ C hC
    obtain ⟨K, hK, hKd, hKu⟩ := (hpre _ hC).exists_locallyClosed_cover
    have hKX : ∀ D ∈ K, D ⊆ X ∩ f ⁻¹' (A \ B) := fun D hD =>
      hKu ▸ subset_biUnion_of_mem (u := fun D => D) hD
    have hmem : ∀ D ∈ K, ∀ y, y ∈ f '' D ↔ y ∈ A \ B ∧ g y ∈ D := by
      intro D hD y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(hKX D hD hx).2, by rwa [hfg.1 (hKX D hD hx).1]⟩
      · exact fun ⟨hy, hgy⟩ => ⟨g y, hgy, hfg.2 (hJY _ hC hy)⟩
    have himage : ∀ D ∈ K, chi (f '' D) = chi D ∧ IsConstructible (f '' D) := by
      intro D hD
      obtain ⟨A', B', hA', hB', rfl⟩ := hK D hD
      obtain ⟨A₁, hA₁, hAA₁⟩ := hg.2 A' hA'
      obtain ⟨B₁, hB₁, hBB₁⟩ := hg.2 B' hB'
      have e : f '' (A' \ B') = (A ∩ A₁) \ (B ∪ B₁) := by
        ext y
        rw [hmem _ hD y]
        have key : ∀ {S S₁ : Set _}, Y ∩ g ⁻¹' S = Y ∩ S₁ → y ∈ A \ B → (g y ∈ S ↔ y ∈ S₁) :=
          fun h hy => by
            simpa [hJY _ hC hy] using iff_of_eq (congrArg (y ∈ ·) h)
        constructor
        · rintro ⟨hy, hyA, hyB⟩
          exact ⟨⟨hy.1, (key hAA₁ hy).1 hyA⟩,
            fun h => h.elim hy.2 fun h' => hyB ((key hBB₁ hy).2 h')⟩
        · rintro ⟨⟨hyA, hyA₁⟩, hyB⟩
          have hy : y ∈ A \ B := ⟨hyA, fun h => hyB (Or.inl h)⟩
          exact ⟨hy, (key hAA₁ hy).2 hyA₁, fun h => hyB (Or.inr ((key hBB₁ hy).1 h))⟩
      let φ : ↥(A' \ B') ≃ₜ ↥(f '' (A' \ B')) :=
        { toFun := fun x => ⟨f x, mem_image_of_mem f x.2⟩
          invFun := fun y => ⟨g y, ((hmem _ hD y).1 y.2).2⟩
          left_inv := fun x => Subtype.ext (hfg.1 (hKX _ hD x.2).1)
          right_inv := fun y => Subtype.ext (hfg.2 (hJY _ hC ((hmem _ hD y).1 y.2).1))
          continuous_toFun := (hf.1.comp_continuous continuous_subtype_val
            fun x => (hKX _ hD x.2).1).subtype_mk _
          continuous_invFun := (hg.1.comp_continuous continuous_subtype_val
            fun y => hJY _ hC ((hmem _ hD y).1 y.2).1).subtype_mk _ }
      refine ⟨?_, e ▸ (hA.inter hA₁).isConstructible.diff (hB.union hB₁).isConstructible⟩
      let ψ : ↥(A' \ B') ≃ₜ ↥((A ∩ A₁) \ (B ∪ B₁)) := φ.trans (Homeomorph.setCongr e)
      rw [e, chi_diff_eq_onePoint (hA.inter hA₁) (hB.union hB₁), chi_diff_eq_onePoint hA' hB',
        eulerCharacteristic_eq_of_homeomorph ψ.onePointCongr]
    have hKc : ∀ D ∈ K, IsConstructible D := fun D hD => by
      obtain ⟨A', B', hA', hB', rfl⟩ := hK D hD
      exact hA'.isConstructible.diff hB'.isConstructible
    have hunion : A \ B = ⋃ D ∈ K, f '' D := by
      ext y
      simp only [mem_iUnion₂, exists_prop]
      constructor
      · intro hy
        have : g y ∈ ⋃ D ∈ K, D := hKu.symm ▸
          ⟨hgm (hJY _ hC hy), by rwa [mem_preimage, hfg.2 (hJY _ hC hy)]⟩
        obtain ⟨D, hD, hgy⟩ := mem_iUnion₂.1 this
        exact ⟨D, hD, (hmem D hD y).2 ⟨hy, hgy⟩⟩
      · rintro ⟨D, hD, hy⟩
        exact ((hmem D hD y).1 hy).1
    rw [← hKu, chi_iUnion_finset K hKc hKd, hunion,
      chi_iUnion_finset K (fun D hD => (himage D hD).2) fun D hD D' hD' hne => ?_]
    · exact Finset.sum_congr rfl fun D hD => (himage D hD).1.symm
    · refine disjoint_left.2 fun y hy hy' => disjoint_left.1 (hKd hD hD' hne)
        ((hmem D hD y).1 hy).2 ((hmem D' hD' y).1 hy').2
  have hXu : X = ⋃ C ∈ J, X ∩ f ⁻¹' C := by
    ext x
    simp only [mem_iUnion₂, exists_prop]
    refine ⟨fun hx => ?_, fun ⟨C, _, hx⟩ => hx.1⟩
    obtain ⟨C, hC, hfx⟩ := mem_iUnion₂.1 (hJu.symm ▸ hfm hx)
    exact ⟨C, hC, hx, hfx⟩
  conv_lhs => rw [hXu]
  conv_rhs => rw [← hJu]
  rw [chi_iUnion_finset J hpre fun C hC C' hC' hne => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hJd hC hC' hne) hx.2 hx'.2, chi_iUnion_finset J hJc hJd]
  exact Finset.sum_congr rfl hpieces

end SkeinStructure.Constructible

end
