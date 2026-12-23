/-
Open sets with interval fibres over the line: comparison with the base.
-/
import Canon.Lemmas.MicrolocalSheaf.Segment
import Canon.Lemmas.MicrolocalSheaf.Tower
import Canon.Lemmas.MicrolocalSheaf.Estimates.Fibrewise
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Open sets with interval fibres

Let `u : F ⟶ p_* G` be a map of complexes of flasque sheaves along the projection `p : E × ℝ → E`
that is bijective on germs at the points of `O × J`. For `V ⊆ O` and an open `D` over `V` in `E × J`
with nonempty interval fibres the cohomology over `V` maps bijectively to that over `D`: `D` is
exhausted by compact sets with compact interval fibres.

## Main results

* `TopCat.SheafComplex.isFibrewiseBijective_sectionsComparison`.
-/

universe u

open CategoryTheory Limits TopologicalSpace Opposite Set Function

noncomputable section

namespace MicrolocalSheaf

variable {E : Type u} [TopologicalSpace E] {C D : Set (E × ℝ)} {x : E}

/-- The union of the segments in the lines `{x} × ℝ` with endpoints in a set. -/
def fibreHull (C : Set (E × ℝ)) : Set (E × ℝ) :=
  {p | ∃ s r, (p.1, s) ∈ C ∧ (p.1, r) ∈ C ∧ p.2 ∈ Icc s r}

omit [TopologicalSpace E] in
/-- A set is contained in its hull. -/
theorem subset_fibreHull (C : Set (E × ℝ)) : C ⊆ fibreHull C :=
  fun p hp => ⟨p.2, p.2, hp, hp, le_rfl, le_rfl⟩

/-- The hull of a compact set is compact. -/
theorem isCompact_fibreHull [T2Space E] (hC : IsCompact C) : IsCompact (fibreHull C) := by
  have h : fibreHull C = (fun a : ((E × ℝ) × (E × ℝ)) × ℝ =>
      (a.1.1.1, a.1.1.2 + a.2 * (a.1.2.2 - a.1.1.2))) ''
      (((C ×ˢ C) ∩ {a | a.1.1 = a.2.1 ∧ a.1.2 ≤ a.2.2}) ×ˢ Icc (0 : ℝ) 1) := by
    ext ⟨x, t⟩
    constructor
    · rintro ⟨s, r, hs, hr, hst, htr⟩
      have ht : t ∈ segment ℝ s r := by rw [segment_eq_Icc (hst.trans htr)]; exact ⟨hst, htr⟩
      rw [segment_eq_image'] at ht
      obtain ⟨θ, hθ, rfl⟩ := ht
      exact ⟨(((x, s), (x, r)), θ), ⟨⟨⟨hs, hr⟩, rfl, hst.trans htr⟩, hθ⟩, rfl⟩
    · rintro ⟨⟨⟨⟨y, s⟩, ⟨y', r⟩⟩, θ⟩, ⟨⟨⟨hs, hr⟩, he, hsr⟩, hθ⟩, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
      obtain rfl : y = y' := he
      refine ⟨s, r, hs, hr, ?_, ?_⟩
      · exact le_add_of_nonneg_right (mul_nonneg hθ.1 (sub_nonneg.2 hsr))
      · linarith [mul_le_mul_of_nonneg_right hθ.2 (sub_nonneg.2 hsr)]
  rw [h]
  have hcl : IsClosed {a : (E × ℝ) × (E × ℝ) | a.1.1 = a.2.1 ∧ a.1.2 ≤ a.2.2} :=
    (isClosed_eq (f := fun a : (E × ℝ) × (E × ℝ) => a.1.1) (g := fun a => a.2.1)
      (by fun_prop) (by fun_prop)).inter
    (isClosed_le (f := fun a : (E × ℝ) × (E × ℝ) => a.1.2) (g := fun a => a.2.2)
      (by fun_prop) (by fun_prop))
  exact (((hC.prod hC).inter_right hcl).prod isCompact_Icc).image (by fun_prop)

omit [TopologicalSpace E] in
/-- The hull of a subset of a set with interval fibres stays inside it. -/
theorem fibreHull_subset (hCD : C ⊆ D) (hD : ∀ x, {t | (x, t) ∈ D}.OrdConnected) :
    fibreHull C ⊆ D := by
  rintro ⟨x, t⟩ ⟨s, r, hs, hr, ht⟩
  exact (hD x).out (hCD hs) (hCD hr) ht

/-- The nonempty fibres of the hull of a compact set are compact intervals. -/
theorem exists_fibreHull_eq_Icc [T2Space E] (hC : IsCompact C) (hx : x ∈ Prod.fst '' fibreHull C) :
    ∃ p r : ℝ, p ≤ r ∧ fibreHull C ∩ Prod.fst ⁻¹' {x} = (fun t => (x, t)) '' Icc p r := by
  set S : Set ℝ := (fun t => (x, t)) ⁻¹' fibreHull C with hS
  have hne : S.Nonempty := by
    obtain ⟨⟨y, t⟩, ht, rfl⟩ := hx
    exact ⟨t, ht⟩
  have hcpt : IsCompact S := by
    refine ((isCompact_fibreHull hC).image continuous_snd).of_isClosed_subset
      ((isCompact_fibreHull hC).isClosed.preimage (by fun_prop)) ?_
    exact fun t ht => ⟨(x, t), ht, rfl⟩
  have hord : S.OrdConnected := ⟨by
    rintro a ⟨s, r, hs, hr, hsa, har⟩ b ⟨s', r', hs', hr', hsb, hbr⟩ c ⟨hac, hcb⟩
    exact ⟨s, r', hs, hr', hsa.trans hac, hcb.trans hbr⟩⟩
  have hconn : _root_.IsConnected S := ⟨hne, hord.isPreconnected⟩
  have e := eq_Icc_of_connected_compact hconn hcpt
  refine ⟨sInf S, sSup S, ?_, ?_⟩
  · exact nonempty_Icc.1 (e ▸ hne)
  · rw [← e]
    ext ⟨y, t⟩
    constructor
    · rintro ⟨h, rfl : y = x⟩
      exact ⟨t, h, rfl⟩
    · rintro ⟨t', ht', he⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 he
      exact ⟨ht', rfl⟩

/-- An open set with interval fibres is exhausted by compact sets with interval fibres, each in
the interior of the next. -/
theorem exists_exhaustion_intervalFibres [T2Space E] [LocallyCompactSpace E]
    [SecondCountableTopology E] (hD : IsOpen D) (hfib : ∀ x, {t | (x, t) ∈ D}.OrdConnected) :
    ∃ K : ℕ → Set (E × ℝ), (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ interior (K (n + 1))) ∧
      (∀ n, K n ⊆ D) ∧ D ⊆ ⋃ n, interior (K n) ∧
      ∀ n, ∀ x ∈ Prod.fst '' K n, ∃ p r : ℝ, p ≤ r ∧
        K n ∩ Prod.fst ⁻¹' {x} = (fun t => (x, t)) '' Icc p r := by
  have := hD.locallyCompactSpace
  let e := CompactExhaustion.choice D
  let C : ℕ → Set (E × ℝ) := fun m => Subtype.val '' e m
  have hC : ∀ m, IsCompact (C m) := fun m => (e.isCompact m).image continuous_subtype_val
  have hCD : ∀ m, C m ⊆ D := fun m => Subtype.coe_image_subset _ _
  have hint : ∀ m, Subtype.val '' interior (e m) ⊆ interior (C m) := fun m =>
    interior_maximal (image_mono interior_subset) (hD.isOpenMap_subtype_val _ isOpen_interior)
  have hnext : ∀ m, ∃ m', m < m' ∧ fibreHull (C m) ⊆ interior (C m') := by
    intro m
    have hsub := fibreHull_subset (hCD m) hfib
    obtain ⟨j, hj⟩ := e.exists_superset_of_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage' (isCompact_fibreHull (hC m))
        (by rw [Subtype.range_coe]; exact hsub))
    refine ⟨max j m + 1, by omega, fun p hp => hint _ ⟨⟨p, hsub hp⟩,
      e.subset_interior (by omega : j < max j m + 1) (hj hp), rfl⟩⟩
  choose next hlt hnext using hnext
  let m : ℕ → ℕ := fun n => Nat.rec 0 (fun _ k => next k) n
  have hm : ∀ n, n ≤ m n := fun n => by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact (Nat.succ_le_succ ih).trans (hlt (m n))
  refine ⟨fun n => fibreHull (C (m n)), fun n => isCompact_fibreHull (hC _),
    fun n => (hnext (m n)).trans (interior_mono (subset_fibreHull _)),
    fun n => fibreHull_subset (hCD _) hfib, fun p hp => ?_,
    fun n x hx => exists_fibreHull_eq_Icc (hC _) hx⟩
  obtain ⟨j, hj⟩ := e.exists_mem ⟨p, hp⟩
  refine mem_iUnion.2 ⟨j + 1, interior_mono (subset_fibreHull _) (hint _ ?_)⟩
  exact ⟨⟨p, hp⟩, e.subset_interior (Nat.lt_of_lt_of_le j.lt_succ_self (hm (j + 1))) hj, rfl⟩

end MicrolocalSheaf

namespace TopCat.SheafComplex

open CohomologicalSystem

variable {R : Type u} [Ring R] {E : Type u} [TopologicalSpace E] [T2Space E]
  [LocallyCompactSpace E] [SecondCountableTopology E]
variable {F : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of E)) ℤ}
  {G : CochainComplex (TopCat.Sheaf (ModuleCat.{u} R) (TopCat.of (E × ℝ))) ℤ}
  (u : F ⟶ ((Sheaf.pushforward (ModuleCat.{u} R)
    (TopCat.ofHom ContinuousMap.fst : TopCat.of (E × ℝ) ⟶ TopCat.of E)).mapHomologicalComplex
      _).obj G)
  (hflF : ∀ i, (F.X i).IsFlasque) {n₀ : ℤ} (hbF : ∀ i < n₀, IsZero (F.X i))
  (hflG : ∀ i, (G.X i).IsFlasque) {m₀ : ℤ} (hbG : ∀ i < m₀, IsZero (G.X i))

/-- A comparison bijective on germs at the points of `O × J` is fibrewise bijective over
`O × J`. -/
theorem isFibrewiseBijective_sectionsComparison (O : Opens E) (J : Opens ℝ)
    (hpt : ∀ j, ∀ y : E × ℝ, y.1 ∈ O → y.2 ∈ J →
      (sectionsComparison u hflF hbF hflG hbG).GermInjective {y} j {y.1} ∧
        (sectionsComparison u hflF hbF hflG hbG).GermSurjective {y} j {y.1}) :
    Comparison.IsFibrewiseBijective (sectionsComparison u hflF hbF hflG hbG) O J := by
  intro i V hVO D hDV hDJ hne hord
  obtain ⟨K, hK, hKK, hKD, hcov, hfib⟩ :=
    MicrolocalSheaf.exists_exhaustion_intervalFibres D.isOpen hord
  let Ds : ℕ → Opens (E × ℝ) := fun n => ⟨interior (K n), isOpen_interior⟩
  let U : ℕ → Opens E := fun n =>
    ⟨Prod.fst '' interior (K n), isOpenMap_fst _ isOpen_interior⟩
  have hDK : ∀ n, (Ds n : Set (E × ℝ)) ⊆ K n := fun n => interior_subset
  have hKD1 : ∀ n, K n ⊆ Ds (n + 1) := hKK
  have hDs : Monotone Ds := monotone_nat_of_le_succ fun n => (hDK n).trans (hKD1 n)
  have hU : Monotone U := fun m n h => image_mono (hDs h)
  have hn : ∀ n, Ds n ≤ Opens.comap ContinuousMap.fst (U n) :=
    fun n p hp => ⟨p, hp, rfl⟩
  have hDD : ∀ n, Ds n ≤ D := fun n => (hDK n).trans (hKD n)
  have hUV : ∀ n, U n ≤ V := by
    rintro n _ ⟨p, hp, rfl⟩
    exact hDV (hDD n hp)
  have hcov' : D ≤ ⨆ n, Ds n := fun p hp => by
    obtain ⟨n, hn⟩ := mem_iUnion.1 (hcov hp)
    exact Opens.mem_iSup.2 ⟨n, hn⟩
  have hVU : V ≤ ⨆ n, U n := fun x hx => by
    obtain ⟨t, ht⟩ := hne x hx
    obtain ⟨n, hn⟩ := Opens.mem_iSup.1 (hcov' ht)
    exact Opens.mem_iSup.2 ⟨n, (x, t), hn, rfl⟩
  have hgerm : ∀ n k, (sectionsComparison u hflF hbF hflG hbG).GermInjective (K n) k
        (Prod.fst '' K n) ∧
      (sectionsComparison u hflF hbF hflG hbG).GermSurjective (K n) k (Prod.fst '' K n) := by
    intro n k
    refine Comparison.germBijective_of_segment_fibres (hK n) (fun x hx => ?_)
      (fun j y hy => hpt j y (hVO (hDV (hKD n hy))) (hDJ (hKD n hy))) k
    obtain ⟨p, r, hpr, e⟩ := hfib n x hx
    exact ⟨⟨fun t => (x, t), by fun_prop⟩, p, r, hpr, fun t => rfl,
      fun s _ t _ h => (Prod.ext_iff.1 h).2, e⟩
  have hUK : ∀ n, (U n : Set E) ⊆ Prod.fst '' K n := fun n => image_mono (hDK n)
  refine bijective_of_tower u hflF hbF hflG hbG hDV hU hUV hVU hDs hDD hcov' hn
    (fun n k a ha => ?_) (fun n k b => ?_) i
  · obtain ⟨W, hW, hKW, hWa⟩ := (hgerm n k).1 (U (n + 1)) (image_mono (hKD1 n)) a (Ds (n + 1))
      (hn (n + 1)) (fun p hp => hKD1 n hp.1) ha
    have hUW : U n ≤ W := (hUK n).trans hKW
    rw [← (sectionsSystem F hflF hbF).res_res k hUW hW, hWa, map_zero]
  · obtain ⟨W, hKW, a, W', hW', hW'V, hKW', ha⟩ :=
      (hgerm n k).2 (Ds (n + 1)) (fun p hp => hKD1 n hp.1) b
    have hUW : U n ≤ W := (hUK n).trans hKW
    have hDW : Ds n ≤ W' := fun p hp => hKW' ⟨hDK n hp, ⟨p, hDK n hp, rfl⟩⟩
    refine ⟨(sectionsSystem F hflF hbF).res k hUW a, ?_⟩
    have h := congrArg ((sectionsSystem G hflG hbG).res k hDW) ha
    simp only [CohomologicalSystem.res_res] at h
    rw [(sectionsComparison u hflF hbF hflG hbG).app_res, CohomologicalSystem.res_res]
    exact h

end TopCat.SheafComplex
