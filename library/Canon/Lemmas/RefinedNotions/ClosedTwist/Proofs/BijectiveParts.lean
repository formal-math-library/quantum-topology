/-
The map of a two-handle turned around is bijective between canonical structures over the integers.
-/
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.BlockClasses
import Canon.Lemmas.RefinedNotions.ClosedTwist.Proofs.SignedChoice
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.AbsoluteMaps
import Canon.Lemmas.RefinedNotions.SignedTwoHandle.Proofs.TurnedStructures

/-!
# Bijective parts of the map of a two-handle

A signed choice for the two-handle from `Y` to `Z` turned around has a map over the integers between
the total hat groups, with the absolute signs.  It is bijective between the classes of the
structures whose first Chern class has one value on a map to the circle.  So if only one structure
of `-Z` and one of `-Y` with this value have groups that are not trivial, the map of the two-handle
between these two structures is bijective.

## Main definition

* `RefinedNotions.ClosedTwist.valueClasses`: the classes of the structures with one value.

## Main results

* `RefinedNotions.ClosedTwist.TurnedChoice.exists_absoluteMap`: the map with the absolute signs.
* `RefinedNotions.ClosedTwist.TurnedChoice.IsSigned.exists_bijective`: it is bijective between the two
  structures.
-/

open Set Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.TwoHandle
open FarFloer.ContactIndependence StatementNotions RefinedNotions.SignedNaturality
open Supplements.ContactIndependence RefinedNotions.OpenBookClass
open FurtherProofs.ContactClass hiding integralGroup
open FloerTheory.TriangleEdges (triple tripleData)
open FloerAnalysis.TurnedTwoHandleTriple (reversed)
open MonopoleFloer (HasChernValue)
open scoped Manifold ContDiff ENNReal Polynomial

noncomputable section

namespace RefinedNotions.ClosedTwist

section Summands

variable {X : BasedThreeManifold} {f : X.carrier → ℂ} {κ : ℤ}

/-- The classes of the total group in the structures whose first Chern class has the value `κ` on
the fibres of `f`. -/
def valueClasses (D : AnalyticDiagram X.orientation) (o : D.Orientations) (J : D.StructurePath)
    (f : X.carrier → ℂ) (κ : ℤ) : Set (D.integralHomology o J .hat univ) :=
  blockClasses (signedCoefficients o J univ) (Set.inclusion (subset_univ (valueGenerators D f κ)))

/-- **Classes of the structures with one value** have no part in a structure whose group is trivial
if it has this value. -/
theorem summandPart_eq_zero_of_mem_valueClasses {D : AnalyticDiagram X.orientation}
    {o : D.Orientations} {J : D.StructurePath} {t : X.SpinClass}
    (ht : HasChernValue X.orientation t f κ →
      Subsingleton (D.integralHomology o J .hat (D.spinGenerators t)))
    {b : D.integralHomology o J .hat univ} (hb : b ∈ valueClasses D o J f κ) :
    summandPart D o J t b = 0 := by
  by_cases h : HasChernValue X.orientation t f κ
  · exact (ht h).elim _ _
  · obtain ⟨d, hb⟩ := hb
    have h1 := hasClass_summandPart (s := t) hb
    have h2 : ((hatChains _).symm (d.mapDomain (Set.inclusion (subset_univ _)))).comapDomain _
        (injective_inclusion_spinGenerators (s := t)).injOn = 0 := Finsupp.ext fun y => by
      refine Finsupp.mapDomain_of_notMem_range d _ fun ⟨x, hx⟩ => h ?_
      obtain ⟨t', ht', hv⟩ := x.2
      obtain rfl := (SpinClass.existsUnique_mem_spinGenerators D x.1).unique ht'
        (congrArg Subtype.val hx ▸ y.1.2)
      exact hv
    exact (h2 ▸ h1).unique hasClass_zero

/-- **Elements of a summand** are classes of the structures with the value of its structure. -/
theorem mem_valueClasses_of_isInSummand {s : X.SpinClass} (hs : HasChernValue X.orientation s f κ)
    {n : FloerVertex X .hat s} {o : n.diagram.Orientations} {h : integralGroup n o}
    {b : n.diagram.integralHomology o n.path .hat univ} (hb : IsOpenBookClass.IsInSummand n o h b) :
    b ∈ valueClasses n.diagram o n.path f κ := by
  obtain ⟨v, hv⟩ := exists_hasClass_of h
  have hsub : n.diagram.spinGenerators s ⊆ valueGenerators n.diagram f κ := fun _ hx => ⟨s, hx, hs⟩
  refine ⟨(hatChains _ v).mapDomain (Set.inclusion hsub), ?_⟩
  have e := (hatChains _).eq_symm_apply.2 ((hatChains_mapDomain (Set.inclusion (subset_univ _))
    v).trans (Finsupp.mapDomain_comp (f := Set.inclusion hsub)
      (g := Set.inclusion (subset_univ (valueGenerators n.diagram f κ)))))
  exact e ▸ hasClass_mapDomain_of_isInSummand hb hv

/-- **Maps that are bijective on the classes of a value** are bijective between the only structures
with this value whose groups are not trivial. -/
theorem bijective_of_valueClasses {X₀ : BasedThreeManifold} {f₀ : X₀.carrier → ℂ}
    {k : X₀.SpinClass} {s : X.SpinClass} (hk : HasChernValue X₀.orientation k f₀ κ)
    (hs : HasChernValue X.orientation s f κ) {n₀ : FloerVertex X₀ .hat k}
    {n : FloerVertex X .hat s} {o₀ : n₀.diagram.Orientations} {o : n.diagram.Orientations}
    (h₀ : ∀ t ≠ k, HasChernValue X₀.orientation t f₀ κ → Subsingleton
      (n₀.diagram.integralHomology o₀ n₀.path .hat (n₀.diagram.spinGenerators t)))
    (h : ∀ t ≠ s, HasChernValue X.orientation t f κ → Subsingleton
      (n.diagram.integralHomology o n.path .hat (n.diagram.spinGenerators t)))
    {m : n₀.diagram.integralHomology o₀ n₀.path .hat univ →ₗ[ℤ[X]]
      n.diagram.integralHomology o n.path .hat univ}
    (hm : MapsTo m (valueClasses n₀.diagram o₀ n₀.path f₀ κ) (valueClasses n.diagram o n.path f κ))
    (hi : ∀ a ∈ valueClasses n₀.diagram o₀ n₀.path f₀ κ, m a = 0 → a = 0)
    (hj : SurjOn m (valueClasses n₀.diagram o₀ n₀.path f₀ κ)
      (valueClasses n.diagram o n.path f κ))
    {e : integralGroup n₀ o₀ →ₗ[ℤ[X]] integralGroup n o}
    (he : ∀ {x₀ a}, IsOpenBookClass.IsInSummand n₀ o₀ x₀ a →
      e x₀ = summandPart n.diagram o n.path s (m a)) :
    Bijective e ∧ ∀ {x₀ a}, IsOpenBookClass.IsInSummand n₀ o₀ x₀ a →
      IsOpenBookClass.IsInSummand n o (e x₀) (m a) := by
  have hsum {x₀ a} (ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ a) :
      IsOpenBookClass.IsInSummand n o (e x₀) (m a) := by
    rw [he ha]
    exact isInSummand_summandPart fun t ht => summandPart_eq_zero_of_mem_valueClasses (h t ht)
      (hm (mem_valueClasses_of_isInSummand hk ha))
  refine ⟨⟨(injective_iff_map_eq_zero e).2 fun x₀ hx => ?_, fun z => ?_⟩, hsum⟩
  · obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion o₀ n₀.path k
    have ha : IsOpenBookClass.IsInSummand n₀ o₀ x₀ (ι x₀) := ⟨ι, hι, rfl⟩
    have h1 : m (ι x₀) = 0 := eq_of_summandPart_eq fun t => by
      rw [map_zero]
      obtain rfl | ht := eq_or_ne t s
      · exact (he ha).symm.trans hx
      · exact summandPart_eq_zero ht.symm (hsum ha)
    rw [← summandPart_eq ha, hi _ (mem_valueClasses_of_isInSummand hk ha) h1, map_zero]
  · obtain ⟨ι, hι⟩ := exists_hasCoefficients_inclusion o n.path s
    have hz : IsOpenBookClass.IsInSummand n o z (ι z) := ⟨ι, hι, rfl⟩
    obtain ⟨a, ha, hma⟩ := hj (mem_valueClasses_of_isInSummand hs hz)
    refine ⟨summandPart n₀.diagram o₀ n₀.path k a, ?_⟩
    rw [he (isInSummand_summandPart fun t ht => summandPart_eq_zero_of_mem_valueClasses (h₀ t ht)
      ha), hma, summandPart_eq hz]

end Summands

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The numbers of discs** of the absolute system of two families of circles. -/
theorem discCount_pairOrientation {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
    {m : Fin D.k} {i j : Fin N} {hij : i ≠ j} (hk : D.k = 1) (hadm : (D.pair i j hij).IsAdmissible)
    {J : D.PathOn} (hJ : Δ.IsRegularPath 3 i j hij J) (x y : D.Generator i j) :
    discCount (range ∘ D.curve i) (range ∘ D.curve j) (D.w m)
      (onData Δ hij (pairOrientation D hij)) J x y 0 = (absoluteRule _ _).discs m J x y := by
  obtain ⟨l, w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
  have h : HasAbsoluteSigns (isSmoothFamily_curve D i) (isSmoothFamily_curve D j)
      (D.transverse i j hij) (onData Δ hij (pairOrientation D hij)) 1 univ 1 :=
    fun _ _ _ _ _ _ _ _ _ _ _ => (one_mul _).symm
  refine (h.discCount_eq (Δ := Δ) (m := m) hJ (mem_univ x) (mem_univ y)
    ((Δ.pairData i j hij).finite_levelDisc (by norm_num)
      ENNReal.ofNat_ne_top hJ.path hJ.isMinusRegular hk m hw
      (FlavourLevels.hasDomainAntichain_of_isAdmissible hadm univ) (mem_univ _) (mem_univ _)
        0)).trans ?_
  rw [SignRule.twist_one]
  exact one_mul _

variable {Y Z : BasedThreeManifold} {C : Knot.Link (𝓡 3) Y.carrier 1}
  {S : Knot.Tube C} {E : DualTube Y Z S} {W : BasedCobordism Y Z}
  {c : Y.carrier × unitInterval → W.bordism.carrier} {hW : W.IsTwoHandle S c}
  {hE : ∀ y, E.toBase y ∉ S.closedTube → W.bordism.outEnd y = c (E.toBase y, 1)}

namespace TurnedChoice

variable (T : TurnedChoice E hW hE)

/-- **The map with the absolute signs** of a choice whose top generator is one over the integers. -/
theorem exists_absoluteMap {o₂}
    (htop : IsSignedTop T.data (by decide) T.point (T.path 2 3) T.top₂ o₂) :
    ∃ (o : T.third.diagram.Orientations)
      (m : T.second.diagram.integralHomology (absoluteSystem (X := reversed Z) T.second.diagram)
        (T.path 0 2) .hat univ →ₗ[ℤ[X]] T.third.diagram.integralHomology o (T.path 0 3) .hat univ)
      (F : T.second.diagram.Generator → T.third.diagram.Generator → ℤ) (u : ℤˣ),
      (∀ t, IsAbsoluteFor (X := reversed Y) t o) ∧ IsIntegralTwoHandleMap T.triple _ o m ∧
      InducesOnHomology (levelMap (fun (x : (univ : Set T.second.diagram.Generator))
        (y : (univ : Set T.third.diagram.Generator)) (_ : ℤ) => F x.1 y.1) Flavour.hat.levels) m ∧
      (∀ x y, signedCoefficients (D := T.second.diagram) (absoluteSystem (X := reversed Z) _)
        (T.path 0 2) univ x y 0 = (absoluteRule _ _).discs T.point (T.path 0 2) x.1 y.1) ∧
      (∀ x y, signedCoefficients (D := T.third.diagram) o (T.path 0 3) univ x y 0 =
        (absoluteRule _ _).discs T.point (T.path 0 3) x.1 y.1) ∧
      ∀ x y, F x y = u * (absoluteRule _ _).triangles T.point (T.family 0 2 3) x T.top₂ y ∧
        (F x y ≠ 0 → Nonempty (T.quadruple.TriClass x T.top₂ y)) := by
  have := T.subsingleton
  have hk : T.quadruple.k = 1 := by
    have := Fin.subsingleton_iff_le_one.1 T.subsingleton
    have := T.point.2
    omega
  have hd : 0 < T.second.diagram.genus + 1 - 1 := Nat.lt_of_lt_of_eq T.quadruple.d_pos rfl
  have hd' : 0 < T.third.diagram.genus + 1 - 1 := Nat.lt_of_lt_of_eq T.quadruple.d_pos rfl
  have hJ₀ := FloerTheory.GenericPaths.isRegular_of_mem hd T.generic₂
  have hJ := FloerTheory.GenericPaths.isRegular_of_mem hd' T.generic₃
  have hmap := exists_isIntegralTwoHandleMap_absoluteSystem T.triple hJ₀ hJ
    T.isTurnedTriangle.path (top := T.top₂) (o₂ := o₂) htop T.isTurnedTriangle.family
  obtain ⟨o, m, F, u, ho, hmatch, hm, hF, hval⟩ := hmap
  obtain ⟨h₁, h₃⟩ := isRegularPath_turned T.triple hd hd' hJ₀ hJ
  have hadm := isAdmissible_triple T.triple hd
  have hid (x : SymmetricProductSpace T.quadruple.Surface T.quadruple.d) :
      Carries T.triple.surfaceEquiv.1 x x := (carries_id_iff x x).2 rfl
  refine ⟨o, m, F, u, ho, hm, hF, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · exact discCount_pairOrientation (tripleData T.triple.toTripleData hd) (i := 0) (j := 1)
      (hij := by decide) (m := 0) rfl (hadm.pair _) h₁ x.1 y.1
  · have h := hmatch x.1 (mem_univ _) y.1 (mem_univ _) x.1 y.1 (hid _) (hid _)
    have key := discCount_pairOrientation (tripleData T.triple.toTripleData hd) (i := 0) (j := 2)
      (hij := by decide) (m := 0) rfl (hadm.pair _) h₃ x.1 y.1
    exact (if_neg (lt_irrefl 0)).trans (h.trans ((if_neg (lt_irrefl 0)).symm.trans key))
  · obtain ⟨h, h', -⟩ := hval x y y (hid _)
    exact ⟨h, fun hne => (h' hne).elim fun ψ _ => ⟨ψ⟩⟩

variable {T} {f : Y.carrier → ℂ} {f' : Z.carrier → ℂ} {κ : ℤ}

/-- The triangles of the two-handle keep the value on a map to the circle that the two manifolds
have in common on the surface. -/
theorem mem_valueGenerators_iff (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f') (h1' : ∀ x, ‖f' x‖ = 1)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1) {w : T.quadruple.Surface → ℝ}
    (hw : Continuous w)
    (hff : ∀ p, f (T.third.inclusion p) = f' (T.second.inclusion p) * Complex.exp (w p * Complex.I))
    {x : T.quadruple.Generator 0 2} {y : T.quadruple.Generator 0 3}
    (ψ : T.quadruple.TriClass x T.top₂ y) :
    x ∈ valueGenerators T.second.diagram f' κ ↔ y ∈ valueGenerators T.third.diagram f κ := by
  have := T.subsingleton
  exact mem_valueGenerators_iff_of_triangle (by decide) T.second T.third hf' hf h1' h1 hw hff
    (T.isTurnedTriangle.top.2.choose_spec.choose_spec.2.1 (T.top₂, ⟨0, mem_Iic.2 le_rfl⟩)
      (by simp)).1 ψ

variable
  (h : T.IsSigned (valueGenerators T.second.diagram f' κ) (valueGenerators T.third.diagram f κ))
  (hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f') (h1' : ∀ x, ‖f' x‖ = 1)
  (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) (h1 : ∀ x, ‖f x‖ = 1) {w : T.quadruple.Surface → ℝ}
  (hw : Continuous w)
  (hff : ∀ p, f (T.third.inclusion p) = f' (T.second.inclusion p) * Complex.exp (w p * Complex.I))
include h hf' h1' hf h1 hw hff

/-- **The map of a signed choice** with the absolute signs is bijective between the classes of the
structures with the value. -/
theorem IsSigned.exists_map :
    ∃ (o : T.third.diagram.Orientations)
      (m : T.second.diagram.integralHomology (absoluteSystem (X := reversed Z) T.second.diagram)
        (T.path 0 2) .hat univ →ₗ[ℤ[X]] T.third.diagram.integralHomology o (T.path 0 3) .hat univ),
      (∀ t, IsAbsoluteFor (X := reversed Y) t o) ∧ IsIntegralTwoHandleMap T.triple _ o m ∧
      MapsTo m (valueClasses (X := reversed Z) _ _ _ f' κ)
        (valueClasses (X := reversed Y) _ _ _ f κ) ∧
      (∀ a ∈ valueClasses (X := reversed Z) _ _ _ f' κ, m a = 0 → a = 0) ∧
      SurjOn m (valueClasses (X := reversed Z) _ _ _ f' κ)
        (valueClasses (X := reversed Y) _ _ _ f κ) := by
  obtain ⟨o₂, htop⟩ := h.top
  have hmap := T.exists_absoluteMap htop
  obtain ⟨o, m, F, u, ho, hm, hF, hd₀, hd, hval⟩ := hmap
  have : Finite T.second.diagram.Generator := AnalyticBridge.finite_generator _
  have : Finite T.third.diagram.Generator := AnalyticBridge.finite_generator _
  have hg : 0 < T.second.diagram.genus + 1 - 1 := Nat.lt_of_lt_of_eq T.quadruple.d_pos rfl
  have hg' : 0 < T.third.diagram.genus + 1 - 1 := Nat.lt_of_lt_of_eq T.quadruple.d_pos rfl
  let S := valueGenerators T.second.diagram f' κ
  let S' := valueGenerators T.third.diagram f κ
  let i : S → ↥(univ : Set T.second.diagram.Generator) := Set.inclusion (subset_univ _)
  let j : S' → ↥(univ : Set T.third.diagram.Generator) := Set.inclusion (subset_univ _)
  have hi : Injective i := inclusion_injective _
  have hj : Injective j := inclusion_injective _
  -- discs and triangles keep the value
  have hc : ∀ (x : S), ∀ y ∉ range i, signedCoefficients (D := T.second.diagram)
      (absoluteSystem (X := reversed Z) _) (T.path 0 2) univ (i x) y 0 = 0 := fun x y hy => by
    by_contra hne
    obtain ⟨φ, -⟩ := exists_class_of_signedCoefficients_ne_zero hne
    exact hy ⟨⟨y.1, (isClassClosed_valueGenerators (X := reversed Z) hg f' κ _ _ ⟨φ⟩).1 x.2⟩, rfl⟩
  have hc' : ∀ x ∉ range j, ∀ (y : S'), signedCoefficients (D := T.third.diagram) o (T.path 0 3)
      univ x (j y) 0 = 0 := fun x hx y => by
    by_contra hne
    obtain ⟨φ, -⟩ := exists_class_of_signedCoefficients_ne_zero hne
    exact hx ⟨⟨x.1, (isClassClosed_valueGenerators (X := reversed Y) hg' f κ _ _ ⟨φ⟩).2 y.2⟩, rfl⟩
  have hF0 : ∀ (x : S), ∀ y ∉ range j, F (i x).1 y.1 = 0 := fun x y hy => by
    by_contra hne
    obtain ⟨ψ⟩ := (hval x.1 y.1).2 hne
    exact hy ⟨⟨y.1, (mem_valueGenerators_iff hf' h1' hf h1 hw hff ψ).1 x.2⟩, rfl⟩
  refine ⟨o, m, ho, hm, mapsTo_blockClasses hj hF hF0, fun _ => ?_, ?_⟩
  · exact eq_zero_of_mem_blockClasses hi hj hF hc (fun x y => hd₀ (i x) (i y))
      (fun x y => hd (j x) (j y)) (fun x y => (hval x.1 y.1).1) hc' h.injective
  · exact surjOn_blockClasses hi hj hF hc (fun x y => hd₀ (i x) (i y)) (fun x y => hd (j x) (j y))
      (fun x y => (hval x.1 y.1).1) hF0 h.surjective

/-- **The map of a two-handle turned around over the integers** is bijective between the only
structures with a value whose groups are not trivial. -/
theorem IsSigned.exists_bijective {k : (reversed Z).SpinClass} {s : (reversed Y).SpinClass}
    (hk : HasChernValue (reversed Z).orientation k f' κ)
    (hs : HasChernValue (reversed Y).orientation s f κ)
    (hZ : ∀ t ≠ k, HasChernValue (reversed Z).orientation t f' κ → ∀ o, Subsingleton
      (T.second.diagram.integralHomology o (T.path 0 2) .hat (T.second.diagram.spinGenerators t)))
    (hY : ∀ t ≠ s, HasChernValue (reversed Y).orientation t f κ → ∀ o, Subsingleton
      (T.third.diagram.integralHomology o (T.path 0 3) .hat (T.third.diagram.spinGenerators t))) :
    ∃ (o₀ : T.second.diagram.Orientations) (o : T.third.diagram.Orientations)
      (m : _) (e : integralGroup (T.source k) o₀ →ₗ[ℤ[X]] integralGroup (T.target s) o),
      (∀ t, IsAbsoluteFor (X := reversed Z) t o₀) ∧ (∀ t, IsAbsoluteFor (X := reversed Y) t o) ∧
      IsIntegralTwoHandleMap T.triple o₀ o m ∧
      IsSignedUpperMap.ofTriple (X := reversed Z) (X' := reversed Y) T.triple.toTripleData
        T.triple.output T.triple.surfaceEquiv.1 o₀ o e ∧ Bijective e ∧
      ∀ {x₀ a}, IsOpenBookClass.IsInSummand (T.source k) o₀ x₀ a →
        IsOpenBookClass.IsInSummand (T.target s) o (e x₀) (m a) := by
  have hmap := h.exists_map hf' h1' hf h1 hw hff
  obtain ⟨o, m, ho, hm, hmaps, hinj, hsurj⟩ := hmap
  obtain ⟨e, he, hpart⟩ := exists_summandPart_eq (n₀ := T.source k) (n := T.target s) hm
    (T.target s).isAdmissible
  have key := bijective_of_valueClasses (n₀ := T.source k) (n := T.target s) hk hs
    (fun t ht h => hZ t ht h _) (fun t ht h => hY t ht h _) hmaps hinj hsurj hpart
  exact ⟨_, o, m, e, isAbsoluteFor_absoluteSystem, ho, hm, he, key⟩

end TurnedChoice

end RefinedNotions.ClosedTwist
