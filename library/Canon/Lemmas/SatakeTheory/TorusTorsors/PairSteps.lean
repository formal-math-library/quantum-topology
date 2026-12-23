import Canon.Lemmas.ClassicalLanglands.BunUnipotent.ChartDegree
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Height
import Canon.Lemmas.SatakeTheory.TorusTorsors.FrameDegree
import Canon.Lemmas.SatakeTheory.TorusTorsors.PairTwists
import Canon.Lemmas.SatakeTheory.TorusTorsors.TwistExistence

/-!
# Twists with one torus bundle

## Main definitions and results

* `LanglandsStatement.CharacterPair.IsStep`: twists in two points.
* `LanglandsStatement.CharacterPair.exists_steps`: two pairs have twists with one torus bundle.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra TopologicalSpace
open AlgebraicGeometry.SplitTorus AlgebraicGeometry.Scheme.Modules CurveBridge

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : Pinning k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- Some cocharacter is positive on the positive roots. -/
theorem exists_forall_positiveRoots_pos [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) : ∃ ρ : Λ →+ ℤ, ∀ β ∈ P.positiveRoots, 0 < ρ β := by
  classical
  have := hG.1
  have : P.radical.IsHopfIdeal k := P.isUnipotentRadical.1.2.1.1
  obtain ⟨ρ, -, h, -⟩ := P.exists_isPositiveGrading_height hG
  exact ⟨ρ, fun β hβ ↦ (h β hβ).1⟩

/-- A torsor of a split torus on a curve has a section on an open subset through given points. -/
theorem exists_section_of_finset (F : SchemeTorsor P.toBorelTorus.torusGroup X)
    (S : Finset (testScheme (.of k k) ⟶ X)) :
    ∃ (U : X.left.Opens) (_ : Nonempty U) (σ : openOver U ⟶ F.tot), σ ≫ F.proj = openι U ∧
      ∀ p ∈ S, p.left (IsLocalRing.closedPoint k) ∈ U := by
  classical
  have := CurveBridge.isIntegral X.hom
  let _ : RightActObj (scheme k Λ) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨U, hU, s, hs, hne, hS⟩ := exists_isAffineOpen_section (C := X) (M := Λ) (π := F.proj)
    F.isPullback (S.map (curvePointEquiv X).toEmbedding)
  exact ⟨U, hne, openToChart hU ≫ s, by rw [Category.assoc, hs, openToChart_chartι],
    fun p hp ↦ hS _ (Finset.mem_map_of_mem _ hp)⟩

namespace CharacterPair

/-- The pair `w'` is the twist of `w` by the inverse of a cocharacter `l` at a point and of `l'` at
another point, where `w` has no zeros. -/
def IsStep (w w' : CharacterPair P X) (l l' : Λ →+ ℤ) : Prop :=
  ∃ p q : testScheme (.of k k) ⟶ X, p ≠ q ∧ w.IsRegularAt (p.left (IsLocalRing.closedPoint k)) ∧
    w.IsRegularAt (q.left (IsLocalRing.closedPoint k)) ∧
    w.IsTwist w' (-(Finsupp.single p l + Finsupp.single q l'))

variable {w w' : CharacterPair P X} {D : (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)}

/-- A twist is a twist of the torus bundle. -/
theorem IsTwist.zero (h : w.IsTwist w' D) :
    (⟨w.torsor, 0⟩ : CharacterPair P X).IsTwist ⟨w'.torsor, 0⟩ D := by
  obtain ⟨U, i, σ, hσ, σ', hσ', -, h⟩ := h
  exact ⟨U, i, σ, hσ, σ', hσ', fun _ ↦ rfl, h⟩

/-- Two torus bundles are twists of each other, away from given points. -/
theorem exists_isTwist_zero (F F' : SchemeTorsor P.toBorelTorus.torusGroup X)
    (S : Finset (testScheme (.of k k) ⟶ X)) : ∃ D,
      (⟨F, 0⟩ : CharacterPair P X).IsTwist ⟨F', 0⟩ D ∧ ∀ p ∈ S, D p = 0 := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨U, _, σ, hσ, hS⟩ := exists_section_of_finset F S
  obtain ⟨U', _, σ', hσ', hS'⟩ := exists_section_of_finset F' S
  have : Nonempty ↑(U ⊓ U') := ⟨⟨_, genericPoint_mem U, genericPoint_mem U'⟩⟩
  have hτ : (openRes (inf_le_left : U ⊓ U' ≤ U) ≫ σ) ≫ F.proj = openι (U ⊓ U') := by
    rw [Category.assoc, hσ, openRes_openι]
  have hτ' : (openRes (inf_le_right : U ⊓ U' ≤ U') ≫ σ') ≫ F'.proj = openι (U ⊓ U') := by
    rw [Category.assoc, hσ', openRes_openι]
  obtain ⟨E, hE, hE0⟩ := exists_divisor_sectionFrame F hτ
  obtain ⟨E', hE', hE0'⟩ := exists_divisor_sectionFrame F' hτ'
  refine ⟨E' - E, ⟨U ⊓ U', this, _, hτ, _, hτ', fun _ ↦ rfl, fun χ p ↦ ?_⟩, fun p hp ↦ ?_⟩
  · exact (hE' p χ).trans ((add_sub_cancel _ _).symm.trans
      (congrArg (· + (E' p χ - E p χ)) (hE p χ).symm))
  · rw [Finsupp.sub_apply, hE0 p ⟨hS p hp, hS' p hp⟩, hE0' p ⟨hS p hp, hS' p hp⟩, sub_zero]

/-- The maps of a pair move to a torus bundle with the same divisor. -/
theorem IsTwist.exists_map (h : w.IsTwist w' D) {F : SchemeTorsor P.toBorelTorus.torusGroup X}
    (hF : (⟨w'.torsor, 0⟩ : CharacterPair P X).IsTwist ⟨F, 0⟩ 0) : ∃ g, w.IsTwist ⟨F, g⟩ D := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨U, _, σ, hσ, σ', hσ', -, hO⟩ := hF
  choose φ hφ using fun α : P.simpleRoots ↦ exists_hom_app_eq X.hom
    (hasLineFrames_associatedBundle F α.1) (hasLineFrames_associatedBundle w'.torsor α.1)
    (isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame F hσ' α.1))
    (s' := sectionFrame w'.torsor hσ α.1) fun _ x hx ↦ by
      obtain ⟨p, hp⟩ := (curvePointEquiv X).surjective ⟨x, hx⟩
      obtain rfl : p.left (IsLocalRing.closedPoint k) = x := congrArg Subtype.val hp
      exact ((hO α.1 p).trans (add_zero _)).le
  refine ⟨fun α ↦ φ α ≫ w'.map α, add_zero D ▸ h.trans ⟨U, ‹_›, σ, hσ, σ', hσ', fun α ↦ ?_, hO⟩⟩
  exact congrArg ((w'.map α).app U) (hφ α).symm

/-- The maps of a pair have finitely many zeros. -/
theorem IsGeneric.finite_setOf_not_isRegularAt [CharZero k] [Algebra.FiniteType k H]
    (hw : w.IsGeneric) :
    {p : testScheme (.of k k) ⟶ X |
      ¬ w.IsRegularAt (p.left (IsLocalRing.closedPoint k))}.Finite := by
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  have : Finite P.simpleRoots := P.finite_positiveRoots.subset P.simpleRoots_subset
  choose V _ t u a _ hu ha ht using fun α : P.simpleRoots ↦ exists_coefficient
    (hasLineFrames_associatedBundle w.torsor α.1) (hasLineFrames_canonicalBundle X.hom) (hw α)
    (genericPoint X.left)
  have hne (α) : Nonempty (X.left.basicOpen (a α)) := Set.nonempty_coe_sort.2
    ((Opens.ne_bot_iff_nonempty _).1 fun h ↦ ha α ((basicOpen_eq_bot_iff _).1 h))
  refine (Set.finite_iUnion fun α ↦
    finite_setOf_curvePoint_notMem (X.left.basicOpen (a α))).subset fun p hp ↦ ?_
  by_contra h
  simp only [Set.mem_iUnion, not_exists, Set.mem_ofPred_eq, not_not] at h
  exact hp fun α ↦ ⟨_, h α, _, isTrivializingSection_app (hu α) (ht α)⟩

/-- A pair is a twist of itself. -/
theorem IsTwist.refl (w : CharacterPair P X) : w.IsTwist w 0 := by
  obtain ⟨w', h⟩ := w.exists_isTwist (D := 0) fun _ _ _ ↦ le_rfl
  simpa using h.trans h.symm

/-- Steps at given points. -/
theorem exists_steps_of_finset [CharZero k] [Algebra.FiniteType k H] {l l' : Λ →+ ℤ}
    (hl : P.IsDominant l) (hl' : P.IsDominant l') (hw : w.IsGeneric)
    {S : Finset (testScheme (.of k k) ⟶ X)}
    (hS : ∀ p ∈ S, w.IsRegularAt (p.left (IsLocalRing.closedPoint k)))
    (T : Finset (testScheme (.of k k) ⟶ X)) :
    ∃ w' E, Relation.ReflTransGen (fun w w' ↦ IsStep w w' l l') w w' ∧ w.IsTwist w' (-E) ∧
      (∀ p ∈ S, E p = l) ∧ (∀ p ∈ T, p ∉ S → E p = 0) ∧ ∀ p, P.IsDominant (E p) := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty =>
    exact ⟨w, 0, .refl, neg_zero (G := (testScheme (.of k k) ⟶ X) →₀ (Λ →+ ℤ)) ▸ IsTwist.refl w,
      by simp, fun _ _ _ ↦ rfl, fun _ _ _ ↦ le_rfl⟩
  | insert z S hz ih =>
    obtain ⟨w', E, h1, h2, h3, h4, h5⟩ :=
      ih (fun p hp ↦ hS p (Finset.mem_insert_of_mem hp)) (insert z T)
    have h6 : E z = 0 := h4 z (Finset.mem_insert_self _ _) hz
    have h7 := h2.isRegularAt (p := z) (by rw [Finsupp.neg_apply, h6, neg_zero])
      (hS z (Finset.mem_insert_self _ _))
    have := infinite_curvePoint X
    obtain ⟨q, hq⟩ := ((insert z (S ∪ T)).finite_toSet.union
      (h2.isGeneric hw).finite_setOf_not_isRegularAt).exists_notMem
    simp only [Set.mem_union, Finset.mem_coe, Finset.mem_insert, Finset.mem_union, not_or,
      Set.mem_ofPred_eq, not_not] at hq
    obtain ⟨⟨hqz, hqS, hqT⟩, hqr⟩ := hq
    have h0 (p) (hz : z ≠ p) (hq : q ≠ p) : (Finsupp.single z l + Finsupp.single q l') p = 0 := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne' hz, Finsupp.single_eq_of_ne' hq, add_zero]
    have hδ (p) : P.IsDominant ((Finsupp.single z l + Finsupp.single q l') p) := by
      rw [Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
      refine fun β hβ ↦ add_nonneg ?_ ?_
      · split_ifs <;> first | exact hl β hβ | exact le_rfl
      · split_ifs <;> first | exact hl' β hβ | exact le_rfl
    obtain ⟨w'', h8⟩ := w'.exists_isTwist hδ
    refine ⟨w'', E + (Finsupp.single z l + Finsupp.single q l'),
      h1.tail ⟨z, q, Ne.symm hqz, h7, hqr, h8⟩, by rw [neg_add]; exact h2.trans h8,
      fun p hp ↦ ?_, fun p hp hpS ↦ ?_, fun p β hβ ↦ add_nonneg (h5 p β hβ) (hδ p β hβ)⟩
    · rcases Finset.mem_insert.1 hp with rfl | hp
      · rw [Finsupp.add_apply, h6, zero_add, Finsupp.add_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne' hqz, add_zero]
      · rw [Finsupp.add_apply, h3 p hp, h0 p (ne_of_mem_of_not_mem hp hz).symm
          (ne_of_mem_of_not_mem hp hqS).symm, add_zero]
    · rw [Finset.mem_insert, not_or] at hpS
      rw [Finsupp.add_apply, h4 p (Finset.mem_insert_of_mem hp) hpS.2, h0 p (Ne.symm hpS.1)
        (ne_of_mem_of_not_mem hp hqT).symm, add_zero]

/-- **Twists by negative divisors are deep**: if the values of a divisor `E` at the positive roots
have larger sums than the degrees of the lines, the twist by `-E` has no sections of them. -/
theorem IsTwist.isDeep [IsIntegral X.left] [IsLocallyNoetherian X.left] (h : w.IsTwist w' (-D))
    {U₀ : X.left.Opens} [Nonempty U₀] {σ₀ : openOver U₀ ⟶ w.torsor.tot}
    (hσ₀ : σ₀ ≫ w.torsor.proj = openι U₀)
    (hD : ∀ β ∈ P.positiveRoots, (w.torsor.associatedBundle
      (FDComod.character k β)).sectionDegree X.hom (sectionFrame w.torsor hσ₀ β) <
        D.sum fun _ l ↦ l β) : w'.IsDeep := by
  intro β hβ s
  obtain ⟨U, _, σ, hσ, σ', hσ', -, hO⟩ := h
  obtain ⟨E, hE, -⟩ := exists_divisor_sectionFrame w.torsor hσ
  refine eq_zero_of_sum_neg (hσ := hσ') (D := E - D) (fun p ↦ ?_) ?_ s
  · rw [hO, hE]
    exact (sub_eq_add_neg _ _).symm
  rw [Finsupp.sum_sub_index fun _ _ _ ↦ rfl, sub_neg, ← sectionDegree_sectionFrame fun p ↦ hE p β,
    sectionDegree_eq_sectionDegree X.hom (hasLineFrames_associatedBundle w.torsor β)
      (isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame w.torsor hσ β))
      (isTrivializingSection_ne_zero (isTrivializingSection_sectionFrame w.torsor hσ₀ β))]
  exact hD β hβ

/-- **Two pairs have twists with one torus bundle**, and without sections of the positive roots. -/
theorem exists_steps [CharZero k] [ConnectedSpace (PrimeSpectrum H)]
    (hG : IsReductive k H) {f : (Λ →+ ℤ) → (Λ →+ ℤ)}
    (hf : ∀ l, P.IsDominant l → P.IsDominant (f l)) {w : CharacterPair P X} (hw : w.IsGeneric)
    (w₀ : CharacterPair P X) : ∃ w' g D, Relation.ReflTransGen
      (fun w w' ↦ ∃ l, P.IsDominant l ∧ IsStep w w' l (f l)) w w' ∧ w'.IsDeep ∧
        w₀.IsTwist ⟨w'.torsor, g⟩ D := by
  classical
  have := hG.1
  have := StatementNotions.isIntegral_of_curve X.hom
  have := StatementNotions.isLocallyNoetherian_of_curve X.hom
  obtain ⟨ρ, hρ⟩ := exists_forall_positiveRoots_pos (P := P) hG
  have hfin : P.positiveRoots.Finite := P.finite_positiveRoots
  have hZ := hw.finite_setOf_not_isRegularAt
  obtain ⟨ν, hν, hνZ⟩ := exists_isTwist_zero w.torsor w₀.torsor hZ.toFinset
  have := infinite_curvePoint X
  obtain ⟨z, hz⟩ := hZ.exists_notMem
  have hS (p) (hp : p ∈ insert z ν.support) :
      w.IsRegularAt (p.left (IsLocalRing.closedPoint k)) := by
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact not_not.1 hz
    · by_contra h
      exact Finsupp.mem_support_iff.1 hp (hνZ p (hZ.mem_toFinset.2 h))
  -- the multiple of the positive cocharacter
  obtain ⟨U₀, _, σ₀, hσ₀, -⟩ := exists_section_of_finset w.torsor ∅
  let d (β : Λ) : ℤ := (w.torsor.associatedBundle (FDComod.character k β)).sectionDegree X.hom
    (sectionFrame w.torsor hσ₀ β)
  obtain ⟨M, hM⟩ := ((hfin.image d).union ((ν.support.finite_toSet.prod hfin).image
    fun q ↦ -ν q.1 q.2)).bddAbove
  let m : ℤ := |M| + 1
  have hMm : M < m := (le_abs_self M).trans_lt (lt_add_one _)
  have hm0 : 0 < m := by positivity
  have hmρ {β} (hβ : β ∈ P.positiveRoots) : m ≤ (m • ρ) β := by
    rw [AddMonoidHom.smul_apply, smul_eq_mul]
    exact le_mul_of_one_le_right hm0.le (hρ β hβ)
  have hl : P.IsDominant (m • ρ) := fun β hβ ↦ hm0.le.trans (hmρ hβ)
  obtain ⟨w', E, h1, h2, h3, -, h5⟩ := exists_steps_of_finset hl (hf _ hl) hw hS ∅
  have hD (p) : P.IsDominant ((E + ν) p) := fun β hβ ↦ by
    rw [Finsupp.add_apply, AddMonoidHom.add_apply]
    by_cases hp : p ∈ ν.support
    · have h6 : -ν p β ≤ M := hM (.inr ⟨(p, β), ⟨hp, hβ⟩, rfl⟩)
      rw [h3 p (Finset.mem_insert_of_mem hp)]
      have := hmρ hβ
      omega
    · rw [Finsupp.notMem_support_iff.1 hp, AddMonoidHom.zero_apply, add_zero]
      exact h5 p β hβ
  obtain ⟨w₀', h6⟩ := w₀.exists_isTwist hD
  obtain ⟨g, hg⟩ := h6.exists_map (F := w'.torsor) (by
    have h7 := (h6.zero.symm.trans hν.symm).trans h2.zero
    rwa [show - -(E + ν) + -ν + -E = 0 by abel] at h7)
  refine ⟨w', g, _, Relation.ReflTransGen.mono (fun _ _ h ↦ ⟨_, hl, h⟩) _ _ h1,
    h2.isDeep hσ₀ fun β hβ ↦ ?_, hg⟩
  have h9 : m ≤ E z β := (hmρ hβ).trans_eq (by rw [h3 z (Finset.mem_insert_self _ _)])
  refine (hM (.inl ⟨β, hβ, rfl⟩) : d β ≤ M).trans_lt (hMm.trans_le (h9.trans
    (Finset.single_le_sum (f := fun p ↦ E p β) (fun p _ ↦ h5 p β hβ) ?_)))
  rw [Finsupp.mem_support_iff]
  intro h0
  rw [h0, AddMonoidHom.zero_apply] at h9
  omega

end CharacterPair

end LanglandsStatement

end
