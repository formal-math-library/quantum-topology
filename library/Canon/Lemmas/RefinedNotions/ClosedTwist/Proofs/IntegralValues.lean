/-
The contact class over the integers as the image of the fibred class.
-/
import Canon.HeegaardFloer.ContactClass.Proofs
import Canon.Lemmas.RefinedNotions.ClosedTwist.InfiniteGenus
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.ContactTriples
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.IntegralContacts
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.BookValue
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.ContactClasses
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.OfficialStart
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.SignedGenerator
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.BindingImages
import Canon.Lemmas.FurtherProofs.ContactClass.Proofs.PositiveGenus

/-!
# Values of surgeries on bindings over the integers

If the surgery on the binding of an open book has the contact class as its value, over the integers
and up to sign, then the class of the open book is the class of the contact diagrams.  On manifolds
with finite first homology this is so for all open books with pages of large genus.

## Main results

* `RefinedNotions.exists_genus_forall_hasValue_integralContacts`: manifolds with finite first homology.
* `RefinedNotions.isOpenBookClass_iff_of_hasValue`: the class of an open book.
* `RefinedNotions.OpenBookClass.exists_genus_forall_isOpenBookClass_iff`: on manifolds with finite
  first homology it is the class of the contact diagrams, for pages of large genus.
-/

open scoped Manifold Polynomial ENNReal
open Set HeegaardFloer Manifold3 FloerAnalysis StatementNotions RefinedNotions.SignedNaturality
open FarFloer.ContactIndependence FurtherTheory.FloerNaturality
open FurtherProofs.ContactClass hiding integralGroup
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open SingularHomology (integralH1)

noncomputable section

namespace RefinedNotions

open OpenBookClass

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {X : BasedThreeManifold}

/-- **The image of a homogeneous class** under the surgery on a binding that carries the fundamental
class to the contact class. -/
theorem ContactClasses.HasValue.exists_isInSummand {K : Knot.Link (𝓡 3) X.carrier 1}
    {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (H : integralContacts.HasValue S α) {s : (reversed X).SpinClass}
    {n₀ : FloerVertex (reversed S.result) .hat S.canonicalClass}
    {n : FloerVertex (reversed X) .hat s}
    (σ : TurnedTwoHandleTriple S.isTwoHandle n₀.diagram n₀.path n.diagram n.path)
    {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
    (h₀ : n₀.diagram.IsCanonicalOrientation o₀ S.canonicalClass)
    (h : n.diagram.IsCanonicalOrientation o s)
    {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path .hat univ} (hm : IsIntegralTwoHandleMap σ o₀ o m)
    {c₀ : integralGroup n₀ o₀} (hc₀ : n₀.diagram.IsHomogeneousGenerator o₀ n₀.path
      (n₀.diagram.spinGenerators S.canonicalClass) c₀)
    {a} (ha : IsOpenBookClass.IsInSummand n₀ o₀ c₀ a)
    {c : SignedFloerLimit (reversed X) s} (hc : integralContacts.IsContact α c) :
    ∃ x : integralGroup n o, IsOpenBookClass.IsInSummand n o x (m a) ∧
      SignedFloerLimit.of n o x = c := by
  obtain ⟨E, hE⟩ := exists_dualTube_of_isTwoHandle S.isTwoHandle
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction S.tube.1
  let U : BasedSide X := ⟨n.side.carrier, n.side.exists_isSplittingSet, n.side.mem_frontier⟩
  have hU : n.side = turnedSide U := rfl
  have h₀ := isAbsoluteFor_of_isCanonicalOrientation (X := reversed S.result)
    (pos_of_turnedTwoHandle σ) h₀
  have h := isAbsoluteFor_of_isCanonicalOrientation (pos_of_turnedTwoHandle' σ) h
  exact exists_isInSummand_of_bindingSurgery hE h₀ hm hU h ha (H E hE rfl
    ⟨n₀, o₀, c₀, h₀, hc₀, rfl⟩ hc U ⟨_, fun x hx => (hq0 x hx).mono fun y hy =>
      (congrArg (-·) hy).trans (neg_sub _ _), isBelow_turned σ hU hq hq0 hqT⟩)

/-- **Open books of large genus** on a rational homology sphere: the surgery on the binding carries
the fundamental class to the contact class. -/
theorem exists_genus_forall_hasValue_integralContacts (hX : Finite (integralH1 X.carrier)) :
    ∃ g₀ : ℕ, ∀ {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
      {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      IsSupportingOpenBook X.orientation α K ρ → ∀ {g : ℕ}, g₀ ≤ g →
        Surface.IsOfType ↥({q | ρ q = 1} \ range (K 0)) g 0 1 →
          ∀ S : BindingSurgery X K ρ, integralContacts.HasValue S α := by
  obtain ⟨g₀, hg₀⟩ := exists_genus_forall_hasTripleImage hX
  refine ⟨g₀, fun {K ρ α} hK g hg hP S E hE k hk s a c ha hc W hW => ?_⟩
  subst hk
  obtain ⟨hcyc, hval⟩ := hg₀ hK S hg (isOfType_fibration hK.2.1 hP S)
  obtain ⟨n₀, n, σ, v₀, hσ, -, -, hkeep⟩ := hval s
  obtain ⟨n₁, o₁, x₁, h₁, hx₁, rfl⟩ := ha
  obtain ⟨D, o₂, -, -, y₂, hy₂, rfl⟩ := hc
  -- the triple with absolute signs
  have hXs : IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX⟩
  have hn := pos_of_turnedTwoHandle' σ
  have habs (o : n.diagram.Orientations) : IsAbsoluteFor s o :=
    isAbsoluteFor_of_isCanonicalOrientation hn (isCanonicalOrientation hXs hn o s)
  obtain ⟨o₀, o, m, hr, hm, hv₀⟩ := hσ.integral (absoluteSystem n₀.diagram)
  have h₀ := isAbsoluteFor_of_hasSignRatio (isAbsoluteFor_absoluteSystem (D := n₀.diagram) _) hr
  obtain ⟨a, ha⟩ := exists_isHomogeneousGenerator_vertex hcyc n₀ o₀
  obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion (X := reversed S.result) o₀ n₀.path
    S.canonicalClass
  obtain ⟨b, hb, hab⟩ := hv₀ a ha ι hι
  -- its image is the contact class
  obtain ⟨hv, hkeep⟩ := hkeep D.vertex D.generator.1 D.isContactDiagram D.generator.2
  obtain ⟨x, hx, hxb⟩ := exists_isInSummand_of_isGeneratorClass hv hb
  obtain ⟨o₃, x₃, hx₃, e⟩ : SignedFloerLimit.of D.vertex o₂ y₂ ∈
    FurtherProofs.ContactClass.signedClasses n ⟨v₀.1, hv⟩ := hkeep ▸ ⟨o₂, y₂, hy₂, rfl⟩
  obtain ⟨ε, hε⟩ := exists_differBySigns_of_isAbsoluteFor (habs o) (habs o₃)
  obtain ⟨y, hy, hyx⟩ : ∃ y : integralGroup n o, IsOpenBookClass.IsInSummand n o y (m (ι a)) ∧
      SignedFloerLimit.of n o y = SignedFloerLimit.of n o x := by
    obtain hab | hab := hab
    · exact ⟨x, hab ▸ hxb, rfl⟩
    · obtain ⟨κ, hκ, rfl⟩ := hxb
      exact ⟨-x, ⟨κ, hκ, (map_neg κ x).trans hab.symm⟩, signedFloerLimit_of_neg o x⟩
  obtain ⟨q, hq, hq0, hqT⟩ := exists_tubeFunction S.tube.1
  let U : BasedSide X := ⟨n.side.carrier, n.side.exists_isSplittingSet, n.side.mem_frontier⟩
  have hU : n.side = turnedSide U := rfl
  rw [e, ← of_eq_of_differBySigns hε hx hx₃, ← hyx, of_eq_of_isHomogeneousGenerator
    (SignedFloerLimit.hasAbsoluteClass fun n => genus_pos_of_bindingSurgery S n.diagram) hcyc h₁ h₀
      hx₁ ha]
  exact goesTo_binding hE ⟨_, fun x hx => (hq0 x hx).mono fun y hy =>
    (congrArg (-·) hy).trans (neg_sub _ _), isBelow_turned σ hU hq hq0 hqT⟩ hW
      (goesTo_integralClasses hE hU hm h₀ (fun _ ht => ht.isAbsoluteFor_of_bindingSurgery h₀ hm)
        ⟨ι, hι, rfl⟩ hy)

/-- **The class of a contact diagram** on a manifold with finite first homology is the contact class
over the integers, for every system of orientations. -/
theorem isContact_of_finite (hX : Finite (integralH1 X.carrier))
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : X.SpinClass}
    {D : ContactDiagram X α s} {o : D.vertex.diagram.Orientations}
    {c : SignedFloerLimit (reversed X) s} (hc : IsSignedContactElement D o c) :
    integralContacts.IsContact α c := by
  have hα := (isContactSpinClass_of_contactDiagram D).1
  have hXs : IsRationalHomologySphere (𝓡 3) X.carrier :=
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance, hX⟩
  obtain ⟨D', x, hD', hw, hx⟩ := exists_isContactDiagram_genus_pos hα X.basepoint
  obtain ⟨n, rfl⟩ := exists_vertex_eq hx hw s
  obtain ⟨a, ha, rfl⟩ := hc
  obtain ⟨hs, h⟩ := keepsClasses_of_isContactDiagram hα D.isContactDiagram hx D.generator.2
  obtain ⟨o', a', ha', he⟩ := h.le ⟨o, a, ha, rfl⟩
  exact ⟨⟨n, ⟨x, hs⟩, hx⟩, o', hD', isAbsoluteFor_of_isCanonicalOrientation hD'
    (isCanonicalOrientation hXs hD' o' s), a', ha', he⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A contact diagram with a system of orientations has one contact class. -/
theorem exists_isSignedContactElement_iff
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : X.SpinClass}
    (D : ContactDiagram X α s) (o : D.vertex.diagram.Orientations) :
    ∃ c₀, ∀ c, IsSignedContactElement D o c ↔ c₀ = c := by
  obtain ⟨h, hh, hu⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass_integral D.vertex
    D.generator.1 D.isContactDiagram (isAdmissible_of_isContactDiagram D.isContactDiagram)
    D.generator.2 o
  exact ⟨_, fun c => ⟨fun ⟨h', hh', e⟩ => e ▸ hu h' hh' ▸ rfl, fun e => ⟨h, hh, e.symm⟩⟩⟩

/-- **The class of a contact diagram** for a system of orientations in the canonical class is the
contact class over the integers. -/
theorem isContact_of_isInCanonicalClass
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {s : X.SpinClass}
    {D : ContactDiagram X α s} {o : D.vertex.diagram.Orientations}
    (ho : SignedFloerLimit.IsInCanonicalClass D.vertex o)
    {c : SignedFloerLimit (reversed X) s} (hc : IsSignedContactElement D o c) :
    integralContacts.IsContact α c := by
  by_cases hX : Finite (integralH1 X.carrier)
  · exact isContact_of_finite hX hc
  have hpos (n : FloerVertex (reversed X) .hat s) : 0 < n.diagram.genus := Nat.pos_of_ne_zero
    fun h => hX (have := subsingleton_integralH1_of_genus_eq_zero n.diagram h; inferInstance)
  have H := SignedFloerLimit.hasAbsoluteClass hpos
  by_cases h0 : Nontrivial (integralGroup (X := reversed X) (f := .hat) D.vertex o)
  · exact ⟨D, o, hpos _, H.isAbsoluteFor ho h0, hc⟩
  have := not_nontrivial_iff_subsingleton.1 h0
  have := (SignedFloerLimit.surjective_of_hasAbsoluteClass (fun _ => H) ho).subsingleton
  obtain ⟨c₀, h₀⟩ := exists_isSignedContactElement_iff D (absoluteSystem D.vertex.diagram)
  exact ⟨D, _, hpos _, isAbsoluteFor_absoluteSystem _, (h₀ c).2 (Subsingleton.elim _ _)⟩

/-- **The class of an open book** whose surgery carries the fundamental class to the contact class
is that of the contact diagrams. -/
theorem isOpenBookClass_iff_of_hasValue {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
    {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hK : IsSupportingOpenBook X.orientation α K ρ) {S : BindingSurgery X K ρ}
    (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1})
    (H : integralContacts.HasValue S α) {s : X.SpinClass} (D : ContactDiagram X α s)
    {o : D.vertex.diagram.Orientations}
    (ho : ∀ {c}, IsSignedContactElement D o c → integralContacts.IsContact α c)
    (c : SignedFloerLimit (reversed X) s) :
    IsOpenBookClass α S c ↔ IsSignedContactElement D o c := by
  have hs := isContactSpinClass_of_contactDiagram D
  obtain ⟨c₀, hD⟩ := exists_isSignedContactElement_iff D o
  have hc := ho ((hD c₀).2 rfl)
  rw [hD]
  constructor
  · rintro ⟨-, -, -, ⟨i, j, a, b, hi, hj⟩, hall⟩
    obtain ⟨y, hb, rfl⟩ := hall i j a b hi hj
    obtain ⟨hi, x, hx, ha⟩ := hi
    obtain ⟨hj, σ, m, hm, rfl⟩ := hj
    obtain ⟨z, hz, rfl⟩ := H.exists_isInSummand σ hi hj hm hx ha hc
    exact eq_of_isInSummand hz hb ▸ rfl
  · rintro rfl
    obtain ⟨n₀, o₀, n, o, σ, m, x, a, h₀, h, hx, ha, hm⟩ := exists_image hK S hg hs
    refine ⟨hK, hs, hg, ⟨⟨n₀, o₀⟩, ⟨n, o⟩, a, m a, ⟨h₀, x, hx, ha⟩, h, σ, m, hm, rfl⟩, ?_⟩
    rintro i j a b ⟨hi, x, hx, ha⟩ ⟨hj, σ, m, hm, rfl⟩
    exact H.exists_isInSummand σ hi hj hm hx ha hc

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- **The two descriptions of the contact class** over the integers agree on a manifold with finite
first homology, for all open books with pages of large genus: that of Ozsváth and Szabó, by the
surgery on the binding, and that of Honda, Kazez and Matić, by a diagram of a page. -/
theorem OpenBookClass.exists_genus_forall_isOpenBookClass_iff (hX : Finite (integralH1 X.carrier)) :
    ∃ g₀ : ℕ, ∀ {K : Knot.Link (𝓡 3) X.carrier 1} {ρ : X.carrier → ℂ}
      {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ},
      IsSupportingOpenBook X.orientation α K ρ → ∀ {g : ℕ}, g₀ ≤ g →
      Surface.IsOfType ↥({q | ρ q = 1} \ range (K 0)) g 0 1 →
      ∀ (S : BindingSurgery X K ρ) {s : X.SpinClass} (D : ContactDiagram X α s)
        (o : D.vertex.diagram.Orientations) (c : SignedFloerLimit (reversed X) s),
        IsOpenBookClass α S c ↔ IsSignedContactElement D o c := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨g₀, hg₀⟩ := exists_genus_forall_hasValue_integralContacts hX
  exact ⟨max g₀ 2, fun hK g hg hP S s D o => isOpenBookClass_iff_of_hasValue hK
    ⟨g, le_of_max_le_right hg, isOfType_fibration hK.2.1 hP S⟩
    (hg₀ hK (le_of_max_le_left hg) hP S) D (isContact_of_finite hX)⟩

end RefinedNotions

end
