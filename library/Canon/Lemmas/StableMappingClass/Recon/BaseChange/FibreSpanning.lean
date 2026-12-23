/-
The classes near a fibre product are spanned by products with classes of the fibres.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ChartGerms

/-!
# The spanning theorem

Let `P` be a compact orbifold of dimension `d + 1`, `S` closed in `P × X`, and `Z` closed in `P`
and locally covered by hyperplanes of charts.  When the cocycles of degree at least three are null
near every fibre of `S` and outside `Z` those of degree two are spanned there by global cocycles
`e i`, every class of `P × X` of degree `2 + 2 (d + 1)` is, up to one null near `S`, a sum of
products of the `e i` with classes of `P`.  Over `Z` the class is null; the rest is removed ball
after ball, each step leaving classes of spheres, which are spanned.

## Main definitions

* `StableMappingClass.Recon.IsHyperplaneCovered chart Z`.

## Main results

* `isNullNear_over_hyperplaneCovered`: over `Z`;
* `exists_crossSum_isNullNear`: the spanning theorem.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u w

noncomputable section

namespace StableMappingClass.Recon

variable {d : ℕ} {P X : Type u} [TopologicalSpace P] [TopologicalSpace X]
  {weight : P → ℕ} {chart : P → OrbifoldChart d P}

/-- Near each of its points the set lies in finitely many hyperplanes of the chart there. -/
def IsHyperplaneCovered (chart : P → OrbifoldChart d P) (Z : Set P) : Prop :=
  ∀ p ∈ Z, ∃ (r : ℝ) (m : ℕ) (ℓ : Fin m → Module.Dual ℂ (Fin d → ℂ)),
    0 < r ∧ (∀ k, ℓ k ≠ 0) ∧
      ∀ v ∈ (chart p).source, chartSize (chart p) v ≤ r → (chart p).toFun v ∈ Z → ∃ k, ℓ k v = 0

/-- The points of an orbifold have contractible neighbourhoods. -/
theorem isLocallyContractibleAt_of_isOrbifoldAtlas (h : IsOrbifoldAtlas weight chart) (p : P) :
    IsLocallyContractibleAt p :=
  h.apply_zero p ▸ isLocallyContractibleAt_center (chart p)

/-- A small ball in a ball is small. -/
theorem IsSmallRadius.mono {c : OrbifoldChart d P} {r r' : ℝ} (h : IsSmallRadius c r)
    (hr : r' ≤ r) : IsSmallRadius c r' :=
  fun _ hv => h (le_trans (b := r') hv hr)

variable [T2Space P] [CompactSpace P] [T2Space X] [CompactSpace X] {S : Set (P × X)}
  {Z : Set P} {ι : Type w} [Fintype ι] {e : ι → singularCocyclesB ℂ X ℂ 2}

/-- **Over the covered set.**  There the classes of degree `2 + 2 (d + 1)` are null. -/
theorem isNullNear_over_hyperplaneCovered {d : ℕ} {chart : P → OrbifoldChart (d + 1) P}
    (h : IsOrbifoldAtlas weight chart) (hX : ∀ x : X, IsLocallyContractibleAt x)
    (hS : IsClosed S) (hfib : FibreBound S univ 3) (hZ : IsClosed Z)
    (hcov : IsHyperplaneCovered chart Z) {j : ℕ} (hj : 2 * d + 4 ≤ j)
    {u : singularCochain (P × X) ℂ j} (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' Z) u) :
    IsNullNear (S ∩ Prod.fst ⁻¹' Z) u := by
  classical
  have hP := isLocallyContractibleAt_of_isOrbifoldAtlas h
  have hloc : ∀ p : Z, ∃ (r : ℝ) (m : ℕ) (ℓ : Fin m → Module.Dual ℂ (Fin (d + 1) → ℂ)),
      0 < r ∧ IsSmallRadius (chart p) r ∧ (∀ k, ℓ k ≠ 0) ∧
        ∀ v ∈ (chart p).source, chartSize (chart p) v ≤ r → (chart p).toFun v ∈ Z →
          ∃ k, ℓ k v = 0 := fun p => by
    obtain ⟨r, m, ℓ, hr, hℓ, hl⟩ := hcov p p.2
    obtain ⟨r', hr', hsmall, -⟩ :=
      exists_chartBall_subset (c := chart p) isOpen_univ (mem_univ _)
    exact ⟨min r r', m, ℓ, lt_min hr hr', hsmall.mono (min_le_right _ _), hℓ,
      fun v hv hle => hl v hv (hle.trans (min_le_left _ _))⟩
  choose r m ℓ hr hsmall hℓ hl using hloc
  set B : Z → Set P := fun p => chartBall (chart p) (r p) ∩ Z
  have hB : ∀ p, IsCompact (B p) := fun p => (isCompact_chartBall (hsmall p)).inter_right hZ
  obtain ⟨t, ht⟩ := hZ.isCompact.elim_finite_subcover
    (fun p : Z => openChartBall (chart p) (r p)) (fun p => isOpen_openChartBall (hsmall p))
    fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, by
      have h0 := center_mem_openChartBall (c := chart p) (hr ⟨p, hp⟩)
      rwa [h.apply_zero] at h0⟩
  have key : ∀ K, IsCompact K → ∀ p, K ⊆ B p → ∀ {i : ℕ}, 2 * d + 3 ≤ i →
      ∀ w : singularCochain (P × X) ℂ i, IsClosedNear (S ∩ Prod.fst ⁻¹' K) w →
        IsNullNear (S ∩ Prod.fst ⁻¹' K) w := fun K hK p hKp i hi w hw =>
    isNullNear_over_hyperplanes hP hX hfib hS (hsmall p) hK (hKp.trans inter_subset_left)
      (subset_univ K) (hℓ p) (fun v hv hvK => hl p v hv
        (chartSize_le_of_mem_chartBall (hsmall p) hv (hKp hvK).1) (hKp hvK).2) hi hw
  -- the pieces one after the other
  have hsteps : ∀ s : Finset Z, IsNullNear (S ∩ Prod.fst ⁻¹' ⋃ p ∈ s, B p) u := fun s => by
    induction s using Finset.induction_on with
    | empty => exact (isNullNear_empty u).mono fun y hy => by simp at hy
    | @insert p s hps ih =>
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      rw [Finset.set_biUnion_insert, preimage_union, inter_union_distrib_left]
      have hAs : IsCompact (⋃ q ∈ s, B q) := s.isCompact_biUnion fun q _ => hB q
      refine IsNullNear.union (isCompact_inter_preimage_fst hS (hB p))
        (isCompact_inter_preimage_fst hS hAs) (hu.mono ?_)
        (key _ (hB p) p Subset.rfl (by omega) u
          (hu.mono (inter_subset_inter_right S (preimage_mono inter_subset_right)))) ih
        (isExtendableFrom_of_isNullNear fun w hw => ?_)
      · rintro y (hy | hy)
        · exact ⟨hy.1, hy.2.2⟩
        · obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 hy.2
          exact ⟨hy.1, hyq.2⟩
      · have heq : S ∩ Prod.fst ⁻¹' B p ∩ (S ∩ Prod.fst ⁻¹' ⋃ q ∈ s, B q) =
            S ∩ Prod.fst ⁻¹' (B p ∩ ⋃ q ∈ s, B q) :=
          (inter_inter_distrib_left S _ _).symm
        rw [heq] at hw ⊢
        exact key _ ((hB p).inter hAs) p inter_subset_left (by omega) w hw
  refine (hsteps t).mono fun y hy => ⟨hy.1, ?_⟩
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (ht hy.2)
  exact mem_iUnion₂.2 ⟨p, hp, openChartBall_subset _ hyp, hy.2⟩

/-- **The spanning theorem.** -/
theorem exists_crossSum_isNullNear {d : ℕ} {chart : P → OrbifoldChart (d + 1) P}
    (h : IsOrbifoldAtlas weight chart) (hX : ∀ x : X, IsLocallyContractibleAt x)
    (hS : IsClosed S) (hZ : IsClosed Z) (hcov : IsHyperplaneCovered chart Z)
    (hfib : FibreBound S univ 3) (hspan : FibreSpan S Zᶜ fun i => (e i).1)
    {u : singularCochain (P × X) ℂ (2 + (2 * d + 1 + 1))} (hu : IsClosedNear S u) :
    ∃ v : ι → singularCochain P ℂ (2 * d + 1 + 1),
      (∀ i, singularCoboundary ℂ P ℂ (2 * d + 1 + 1) (v i) = 0) ∧
        IsNullNear S (u - crossSum e v) := by
  classical
  have hP := isLocallyContractibleAt_of_isOrbifoldAtlas h
  -- an open set around `Z` over which the class is null
  obtain ⟨N, hN, hZN, hk⟩ := isNullNear_over_hyperplaneCovered h hX hS hfib hZ hcov
    (j := 2 + (2 * d + 1 + 1)) (by omega) (hu.mono inter_subset_left)
  set O : Set P := (Prod.fst '' (S \ N))ᶜ with hOdef
  have hO : IsOpen O :=
    ((hS.isCompact.diff hN).image continuous_fst).isClosed.isOpen_compl
  have hZO : Z ⊆ O := fun p hp ⟨y, hy, hyp⟩ => hy.2 (hZN ⟨hy.1, show y.1 ∈ Z from hyp ▸ hp⟩)
  have hON : S ∩ Prod.fst ⁻¹' O ⊆ N := fun y hy => by_contra fun hyN => hy.2 ⟨y, ⟨hy.1, hyN⟩, rfl⟩
  -- balls outside `Z`
  have hloc : ∀ p : (Oᶜ : Set P), ∃ r : ℝ, 0 < r ∧ IsSmallRadius (chart p) r ∧
      chartBall (chart p) r ⊆ Zᶜ := fun p => by
    obtain ⟨r, hr, hsmall, hsub⟩ := exists_chartBall_subset (c := chart (p : P)) hZ.isOpen_compl
      (by rw [h.apply_zero]; exact fun hpZ => p.2 (hZO hpZ))
    exact ⟨r, hr, hsmall, hsub⟩
  choose r hr hsmall hrZ using hloc
  set G : (Oᶜ : Set P) → Set P := fun p => openChartBall (chart p) (r p)
  have hG : ∀ p, IsOpen (G p) := fun p => isOpen_openChartBall (hsmall p)
  obtain ⟨t, ht⟩ := hO.isClosed_compl.isCompact.elim_finite_subcover G hG fun p hp =>
    mem_iUnion.2 ⟨⟨p, hp⟩, by
      have h0 := center_mem_openChartBall (c := chart p) (hr ⟨p, hp⟩)
      rwa [h.apply_zero] at h0⟩
  let K : Finset (Oᶜ : Set P) → Set P := fun s => (⋃ p ∈ s, G p)ᶜ
  have hK : ∀ s, IsCompact (K s) := fun s =>
    (isOpen_biUnion fun p _ => hG p).isClosed_compl.isCompact
  let Good : Set P → Prop := fun A => ∃ v : ι → singularCochain P ℂ (2 * d + 1 + 1),
    (∀ i, IsClosedNear A (v i)) ∧ IsNullNear (S ∩ Prod.fst ⁻¹' A) (u - crossSum e v)
  have hstart : Good (K t) := by
    refine ⟨0, fun i => isClosedNear_zero _, ?_⟩
    rw [crossSum_zero, sub_zero]
    refine ⟨N, hN, fun y hy => hON ⟨hy.1, by_contra fun hyO => hy.2 (ht hyO)⟩, hk⟩
  -- one ball back
  have hstep : ∀ p s, p ∉ s → Good (K (insert p s)) → Good (K s) := by
    rintro p s - ⟨v, hv, hn⟩
    set A := K (insert p s)
    set B := chartBall (chart p) (r p) ∩ K s
    have hA : IsCompact A := hK _
    have hB : IsCompact B := (isCompact_chartBall (hsmall p)).inter (hK s)
    have hAB : A ∪ B = K s := by
      refine Subset.antisymm (union_subset ?_ inter_subset_right) fun q hq => ?_
      · intro q hq hqs
        obtain ⟨p', hp', hqp'⟩ := mem_iUnion₂.1 hqs
        exact hq (mem_iUnion₂.2 ⟨p', Finset.mem_insert_of_mem hp', hqp'⟩)
      · by_cases hqp : q ∈ G p
        · exact Or.inr ⟨openChartBall_subset _ hqp, hq⟩
        · refine Or.inl fun hqs => ?_
          obtain ⟨p', hp', hqp'⟩ := mem_iUnion₂.1 hqs
          rcases Finset.mem_insert.1 hp' with rfl | hp'
          exacts [hqp hqp', hq (mem_iUnion₂.2 ⟨p', hp', hqp'⟩)]
    have hsphere : A ∩ B ⊆ chartSphere (chart p) (r p) := fun q hq => by
      rw [chartSphere_eq (hsmall p)]
      exact ⟨hq.2.1, fun hqp => hq.1 (mem_iUnion₂.2 ⟨p, Finset.mem_insert_self p s, hqp⟩)⟩
    -- the classes of the orbifold extend
    have hext : ∀ i, ∃ v' : singularCochain P ℂ (2 * d + 1 + 1), IsClosedNear (A ∪ B) v' ∧
        IsNullNear A (v' - v i) ∧ IsNullNear B v' := fun i =>
      exists_isClosedNear_union hA hB (hv i) (isNullNear_chartBall hP (hsmall p) (hA.inter hB)
        (inter_subset_right.trans inter_subset_left) rfl ((hv i).mono inter_subset_left))
    choose v' hv' hvA hvB using hext
    have hu' : IsClosedNear (S ∩ Prod.fst ⁻¹' (A ∪ B)) (u - crossSum e v') :=
      (hu.mono inter_subset_left).sub (isClosedNear_crossSum e hv' fun y hy => hy.2)
    have h₁ : IsNullNear (S ∩ Prod.fst ⁻¹' A) (u - crossSum e v') := by
      have := hn.sub (isNullNear_crossSum e hvA (A := S ∩ Prod.fst ⁻¹' A) fun y hy => hy.2)
      rwa [show (fun i => v' i - v i) = v' - v from rfl, crossSum_sub,
        sub_sub, add_sub_cancel] at this
    have h₂ : IsNullNear (S ∩ Prod.fst ⁻¹' B) (u - crossSum e v') :=
      isNullNear_over_chartBall hP hX hspan (fun q _ => hfib q (mem_univ q)) hS (hsmall p) hB
        inter_subset_left (inter_subset_left.trans (hrZ p)) rfl
        (hu'.mono (inter_subset_inter_right S (preimage_mono subset_union_right)))
    obtain ⟨d', hd', hn'⟩ := exists_spanned_union e hS hA hB (m := 2 * d + 1) hu' h₁ h₂
      (isSpannedOver_chartSphere hP hX hspan (fun q _ => hfib q (mem_univ q)) hS (hr p)
        (hsmall p) (hA.inter hB) hsphere
        (inter_subset_right.trans (inter_subset_left.trans (hrZ p))))
    refine ⟨v' + d', fun i => hAB ▸ (hv' i).add (hd' i), ?_⟩
    rw [← hAB, crossSum_add, ← sub_sub]
    exact hn'
  have hall : ∀ s : Finset (Oᶜ : Set P), Good (K s) → Good (K ∅) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact id
    | @insert p s hps ih => exact fun hg => ih (hstep p s hps hg)
  obtain ⟨v, hv, hn⟩ := hall t hstart
  have huniv : K ∅ = univ := by simp [K]
  refine ⟨v, fun i => ?_, hn.mono fun y hy => ⟨hy, by rw [mem_preimage, huniv]; trivial⟩⟩
  obtain ⟨M, -, hM, hMc⟩ := hv i
  rw [huniv, univ_subset_iff] at hM
  subst hM
  exact isVanishingOn_univ_iff.1 hMc.2

end StableMappingClass.Recon
