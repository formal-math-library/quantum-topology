/-
The index of a class upstairs of a local biholomorphism, read on a nice pair downstairs.
-/
import Canon.Lemmas.FloerAnalysis.IND.Pullback
import Canon.Lemmas.Sutured.Decomposition.FrameTransport
import Canon.Lemmas.Sutured.Decomposition.Refinement

/-!
# The index along a local biholomorphism

The surface of a decomposed diagram maps to that of the diagram by a local biholomorphism, and so
does the surface of the diagram to a closed one.  A quartic section that fits a nice pair
downstairs pulls back to one that fits every curve upstairs over a curve of the pair.  So for a
class upstairs the index is the Euler measure of the sum of its domain over the fibres plus the
point measures of that sum at the images of its two ends, all taken downstairs.

## Main results

* `FloerAnalysis.IND.four_mul_index_eq_along`: the index from a section downstairs.
* `FloerAnalysis.IND.exists_sheet_carriesCurves`: a small sheet at a crossing upstairs.
* `FloerAnalysis.IND.indexSum_eq_along`: four times the index is the index sum downstairs.
-/

noncomputable section

namespace FloerAnalysis.IND

open Set Filter HeegaardFloer HeegaardFloer.CurveFamily SymmetricProductSpace Cells
open scoped Manifold ContDiff Topology

variable {S T : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] {d n : ℕ} {P : CurvePair S n}
  {π : T → S} (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π)
  {a b : Fin d → Circle → T} (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hab : Crosses a b)
  {α β : Fin d → Fin n} (hA : ∀ i, π ∘ a i = P.curve false (α i))
  (hB : ∀ i, π ∘ b i = P.curve true (β i))

include hπ ha hb hA hB in
/-- A small sheet at a crossing upstairs carries the curves. -/
theorem exists_sheet_carriesCurves {p : T} {i j : Fin d} {s t : Circle} (hs : a i s = p)
    (ht : b j t = p) :
    ∃ e : OpenPartialHomeomorph T S, p ∈ e.source ∧ EqOn π e e.source ∧ Sheet.IsHolomorphic e ∧
      Sheet.CarriesCurves e (P.circles false) (P.circles true) (range ∘ a) (range ∘ b) ∧
      ∃ ι : Bool → Fin n → Fin d, ∀ (Q : CurvePair T d), Q.curve false = a → Q.curve true = b →
        ∀ c k θ, P.path c k θ ∈ e.target → e.symm (P.path c k θ) = Q.path c (ι c k) θ := by
  classical
  have : Nonempty (Fin d) := ⟨i⟩
  obtain ⟨e₀, hpe, heq, -, -⟩ := exists_sheet hπ p
  -- what has to be avoided: the other circles upstairs, the other circles downstairs, and the
  -- parts of the two circles downstairs away from the parameters of the point
  obtain ⟨V, hV, hVo, hsV⟩ : ∃ V : Set Circle, MapsTo (a i) V e₀.source ∧ IsOpen V ∧ s ∈ V :=
    ⟨a i ⁻¹' e₀.source, mapsTo_preimage _ _, e₀.open_source.preimage (ha.continuous i),
      by rwa [mem_preimage, hs]⟩
  obtain ⟨V', hV', hV'o, htV⟩ : ∃ V : Set Circle, MapsTo (b j) V e₀.source ∧ IsOpen V ∧ t ∈ V :=
    ⟨b j ⁻¹' e₀.source, mapsTo_preimage _ _, e₀.open_source.preimage (hb.continuous j),
      by rwa [mem_preimage, ht]⟩
  set U : Set T := (⋃ k ∈ ({i}ᶜ : Set (Fin d)), range (a k)) ∪ (a i '' Vᶜ) ∪
    ((⋃ k ∈ ({j}ᶜ : Set (Fin d)), range (b k)) ∪ (b j '' V'ᶜ)) with hU
  set D : Set S := (⋃ k ∈ ({α i}ᶜ : Set (Fin n)), range (P.curve false k)) ∪ (P.curve false (α i) '' Vᶜ) ∪
    ((⋃ k ∈ ({β j}ᶜ : Set (Fin n)), range (P.curve true k)) ∪ (P.curve true (β j) '' V'ᶜ)) with hD
  have himg : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {c : Circle → X}, Continuous c →
      ∀ {K : Set Circle}, IsClosed K → IsClosed (c '' K) :=
    fun hc _ hK => (hK.isCompact.image hc).isClosed
  have hrange : ∀ {X : Type} [TopologicalSpace X] [T2Space X] {m : ℕ} {c : Fin m → Circle → X},
      (∀ k, Continuous (c k)) → ∀ {I : Set (Fin m)}, IsClosed (⋃ k ∈ I, range (c k)) :=
    fun hc I => (toFinite I).isClosed_biUnion fun k _ => (isCompact_range (hc k)).isClosed
  have hclosed : IsClosed U ∧ IsClosed D :=
    ⟨((hrange ha.continuous).union (himg (ha.continuous i) hVo.isClosed_compl)).union
        ((hrange hb.continuous).union (himg (hb.continuous j) hV'o.isClosed_compl)),
      ((hrange (P.isCurveFamily false).continuous).union
        (himg ((P.isCurveFamily false).continuous _) hVo.isClosed_compl)).union
        ((hrange (P.isCurveFamily true).continuous).union
          (himg ((P.isCurveFamily true).continuous _) hV'o.isClosed_compl))⟩
  have hps : π p = P.curve false (α i) s := by rw [← hA, Function.comp_apply, hs]
  have hpt : π p = P.curve true (β j) t := by rw [← hB, Function.comp_apply, ht]
  have hpU : p ∉ U := by
    rintro ((h | ⟨u, hu, h⟩) | (h | ⟨u, hu, h⟩))
    · obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (ha.disjoint hk) ⟨u, hu⟩ ⟨s, hs⟩
    · exact hu (ha.injective i (h.trans hs.symm) ▸ hsV)
    · obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hb.disjoint hk) ⟨u, hu⟩ ⟨t, ht⟩
    · exact hu (hb.injective j (h.trans ht.symm) ▸ htV)
  have hpD : π p ∉ D := by
    rintro ((h | ⟨u, hu, h⟩) | (h | ⟨u, hu, h⟩))
    · obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 ((P.isCurveFamily false).disjoint hk) ⟨u, hu⟩ ⟨s, hps.symm⟩
    · exact hu ((P.isCurveFamily false).injective _ (h.trans hps) ▸ hsV)
    · obtain ⟨k, hk, u, hu⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 ((P.isCurveFamily true).disjoint hk) ⟨u, hu⟩ ⟨t, hpt.symm⟩
    · exact hu ((P.isCurveFamily true).injective _ (h.trans hpt) ▸ htV)
  set W : Set T := e₀.source ∩ (Uᶜ ∩ π ⁻¹' Dᶜ)
  have hWo : IsOpen W := e₀.open_source.inter (hclosed.1.isOpen_compl.inter
    (hclosed.2.isOpen_compl.preimage hπ.contMDiff.continuous))
  set e := e₀.restrOpen W hWo with he
  have hsrc : e.source = e₀.source ∩ W := e₀.restrOpen_source W hWo
  have hmem : ∀ {q}, q ∈ e.source → q ∈ e₀.source ∧ q ∉ U ∧ π q ∉ D := fun hq => by
    rw [hsrc] at hq; exact ⟨hq.1, hq.2.2.1, hq.2.2.2⟩
  have hpi : ∀ {q}, q ∈ e.source → e q = π q := fun hq => (heq (hmem hq).1).symm
  -- near the point each circle downstairs comes from the circle through the point
  have hlow : ∀ q ∈ e.source, ∀ k u, P.curve false k u = π q → k = α i ∧ a i u = q := by
    intro q hq k u hu
    obtain ⟨hq₀, -, hqD⟩ := hmem hq
    have hk : k = α i := by
      by_contra hk
      exact hqD (Or.inl (Or.inl (mem_biUnion hk ⟨u, hu⟩)))
    subst hk
    have huV : u ∈ V := by_contra fun h => hqD (Or.inl (Or.inr ⟨u, h, hu⟩))
    refine ⟨rfl, e₀.injOn (hV huV) hq₀ ?_⟩
    rw [← heq (hV huV), ← heq hq₀, ← hu, ← hA]
    rfl
  have hup : ∀ q ∈ e.source, ∀ k u, P.curve true k u = π q → k = β j ∧ b j u = q := by
    intro q hq k u hu
    obtain ⟨hq₀, -, hqD⟩ := hmem hq
    have hk : k = β j := by
      by_contra hk
      exact hqD (Or.inr (Or.inl (mem_biUnion hk ⟨u, hu⟩)))
    subst hk
    have huV : u ∈ V' := by_contra fun h => hqD (Or.inr (Or.inr ⟨u, h, hu⟩))
    refine ⟨rfl, e₀.injOn (hV' huV) hq₀ ?_⟩
    rw [← heq (hV' huV), ← heq hq₀, ← hu, ← hB]
    rfl
  refine ⟨e, ?_, fun q hq => (hpi hq).symm, fun q hq => ?_, ⟨fun q hq => ?_, fun q hq => ?_⟩,
    fun c _ => if c then j else i, fun Q hQa hQb c k θ hθ => ?_⟩
  · rw [hsrc]; exact ⟨hpe, hpe, hpU, hpD⟩
  · obtain ⟨hd, hd0⟩ := hasDerivAt_chartDeriv hπ q
    refine ⟨_, hd0, ?_⟩
    rw [hpi hq]
    refine hd.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ w in 𝓝 (chartAt ℂ q q), (chartAt ℂ q).symm w ∈ e.source :=
      ((chartAt ℂ q).continuousAt_symm ((chartAt ℂ q).map_source (mem_chart_source ℂ q))
        ).preimage_mem_nhds (e.open_source.mem_nhds
          (by rwa [(chartAt ℂ q).left_inv (mem_chart_source ℂ q)]))
    filter_upwards [hev] with w hw
    simp [hpi hw]
  · rw [hpi hq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨α k, u, by rw [← hu, ← hA]; rfl⟩
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨i, u, (hlow q hq k u hu).2⟩
  · rw [hpi hq]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨β k, u, by rw [← hu, ← hB]; rfl⟩
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      exact mem_iUnion.2 ⟨j, u, (hup q hq k u hu).2⟩
  · have hq := e.map_target hθ
    have hπq : π (e.symm (P.path c k θ)) = P.path c k θ := by rw [← hpi hq, e.right_inv hθ]
    cases c
    · exact ((hlow _ hq k _ hπq.symm).2).symm.trans (by simp [CurvePair.path, hQa])
    · exact ((hup _ hq k _ hπq.symm).2).symm.trans (by simp [CurvePair.path, hQb])

include hπ ha hb hab hA hB in
/-- **The index from a section downstairs.**  With the fibres finite, a section for the pair
downstairs gives the index of a class upstairs through the sums of its domain over the fibres. -/
theorem four_mul_index_eq_along [Nonempty T] (hfib : ∀ q, (π ⁻¹' {q}).Finite)
    {σ : S → ℂ}
    (hσ : ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S, ContinuousOn (quarticComponent σ φ) φ.source)
    {Z : Finset S} {sgn : S → ℤ} (hzero : ∀ p, σ p = 0 ↔ p ∈ Z)
    (hsgn : ∀ q ∈ Z, (sgn q = 1 ∨ sgn q = -1) ∧ ∃ L : ℂ →L[ℝ] ℂ,
      HasFDerivAt (fun z => quarticComponent σ (chartAt ℂ q) ((chartAt ℂ q).symm z)) L
        (chartAt ℂ q q) ∧ 0 < sgn q * L.det)
    (hσa : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (P.curve false k t) = r * velocity (P.curve false k) t ^ 4)
    {ψ : S → ℝ} (hψ : Continuous ψ)
    (hσb : ∀ k t, ∃ r : ℝ, 0 < r ∧ σ (P.curve true k t) =
      r * velocity (P.curve true k) t ^ 4 * Complex.exp (ψ (P.curve true k t) * Complex.I))
    (hψX : ∀ i j s t, P.curve false i s = P.curve true j t → ψ (P.curve true j t) =
      2 * Real.pi - 4 * lineAngle (velocity (P.curve false i) s) (velocity (P.curve true j) t))
    {x y : SymmetricProductSpace T d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ : ℤ} {f : T → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {g : S → ℤ}
    (hg : ∀ q ∈ Z, g q = ∑ z ∈ (hfib q).toFinset, f z) :
    (μ : ℚ) = ((∑ q ∈ Z, sgn q * g q : ℤ) : ℚ) / 4 + pointMeasure (range ∘ a) (range ∘ b) f x +
      pointMeasure (range ∘ a) (range ∘ b) f y := by
  classical
  set Z' := Z.biUnion fun q => (hfib q).toFinset
  have hZ' : ∀ z, z ∈ Z' ↔ π z ∈ Z := fun z => by simp [Z']
  have hca : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => a i (Circle.exp θ) := ha.contMDiff
  have hcb : ∀ i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => b i (Circle.exp θ) := hb.contMDiff
  have hsum : ∑ z ∈ Z', sgn (π z) * f z = ∑ q ∈ Z, sgn q * g q := by
    rw [Finset.sum_biUnion fun q _ q' _ hne => Finset.disjoint_left.2 fun z hz hz' => hne (by
      rw [Set.Finite.mem_toFinset] at hz hz'
      exact hz.symm.trans hz')]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [hg q hq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [show π z = q from (hfib q).mem_toFinset.1 hz]
  rw [← hsum]
  refine index_eq_sum_of_section ha hb hab
    (fun χ hχ => continuousOn_quarticComponent_pullSection hπ hσ hχ)
    (fun z => by rw [pullSection_eq_zero_iff hπ, hzero, hZ'])
    (fun z hz => ?_) (fun k t => ?_) (ψ := ψ ∘ π)
    (fun k => (hψ.comp hπ.contMDiff.continuous).comp (hb.continuous k)) (fun k t => ?_)
    (fun i j s t h => ?_) hx hy hμ hf
  · obtain ⟨hs, L, hL, hdet⟩ := hsgn _ ((hZ' z).1 hz)
    exact ⟨hs, exists_hasFDerivAt_pullSection hπ ((hzero _).2 ((hZ' z).1 hz)) hL hdet⟩
  · obtain ⟨r, hr, h⟩ := hσa (α k) t
    refine ⟨r, hr, ?_⟩
    have := pullSection_apply_curve hπ (σ := σ) (hca k) (t := t) (r := r) (w := 1)
      (by rw [mul_one, hA, show π (a k t) = P.curve false (α k) t by rw [← hA]; rfl]; exact h)
    simpa using this
  · obtain ⟨r, hr, h⟩ := hσb (β k) t
    refine ⟨r, hr, ?_⟩
    refine pullSection_apply_curve hπ (hcb k) ?_
    rw [Function.comp_apply, show π (b k t) = P.curve true (β k) t by rw [← hB]; rfl, hB]
    exact h
  · rw [Function.comp_apply, ← lineAngle_velocity_comp hπ (hca i) (hcb j) h, hA, hB,
      show π (b j t) = P.curve true (β j) t by rw [← hB]; rfl]
    exact hψX _ _ _ _ (by rw [← hA, ← hB, Function.comp_apply, Function.comp_apply, h])

include hπ ha hb hab hA hB in
open Classical in
/-- **The index sum downstairs.**  Let `g` be constant on the regions of a nice pair downstairs,
zero at the marked points, the sum of the domain over each fibre, and equal to it near the ends.
Completed by marked points, the images of the ends give an index sum of four times the index. -/
theorem indexSum_eq_along [Nonempty T] [Nonempty S] [CompactSpace S] [Fintype P.Dart]
    (hsm : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => P.curve c i (Circle.exp θ))
    (hfib : ∀ q, (π ⁻¹' {q}).Finite) {W : Set S} (hn : P.IsNice W)
    {x y : SymmetricProductSpace T d} (hx : x ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    (hy : y ∈ torus (range ∘ a) ∩ torus (range ∘ b))
    {φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x y} {μ : ℤ} {f : T → ℤ}
    (hμ : IsMaslovIndex (range ∘ a) (range ∘ b) φ μ)
    (hf : IsDomain (range ∘ a) (range ∘ b) φ f) {g : S → ℤ} (hgc : P.IsRegionConstant g)
    (hgW : ∀ q ∈ W, g q = 0) (hg : ∀ q ∈ P.off, g q = ∑ z ∈ (hfib q).toFinset, f z)
    (hloc : ∀ p, p ∈ points x ∨ p ∈ points y → ∀ᶠ q in 𝓝 p, π q ∈ P.off → g (π q) = f q)
    {pad : Multiset S} (hpad : ∀ e : P.Dart, (e.1 : S) ∈ pad → P.IsMarked W e)
    {x' y' : SymmetricProductSpace S n}
    (hx'm : x' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hy'm : y' ∈ torus (P.circles false) ∩ torus (P.circles true))
    (hx' : points x' = (points x).map π + pad) (hy' : points y' = (points y).map π + pad) :
    DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue g) = 4 * μ := by
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection (P.isCurveFamily false) (P.isCurveFamily true) P.crosses
      (hsm false) (hsm true)
  have hZ : ↑Z ⊆ P.off :=
    zeros_subset_offCurves (P.isCurveFamily false) (P.isCurveFamily true) hzero hσa hσb
  have h := four_mul_index_eq_along hπ ha hb hab hA hB hfib hσ hzero hsgn hσa hψ hσb hψX hx hy hμ
    hf fun q hq => hg q (hZ hq)
  have hreg : ∀ Q ∈ regions (P.circles false) (P.circles true), ∀ s ∈ Q,
      g s = regionValue g Q := by
    rintro _ ⟨q, hq, rfl⟩ s hs
    rw [regionValue, dif_pos ⟨s, hs⟩]
    exact (hgc q hq s hs).trans
      (hgc q hq _ (Exists.choose_spec (⟨s, hs⟩ : Set.Nonempty _))).symm
  -- each end has the point measure downstairs of its image
  let Q : CurvePair T d :=
    ⟨fun c => if c then b else a, Bool.forall_bool.2 ⟨ha, hb⟩, hab⟩
  have hQf : Q.IsRegionConstant f := CurvePair.isRegionConstant_of_isDomain (P := Q) hf
  have hpm : ∀ z ∈ torus (range ∘ a) ∩ torus (range ∘ b),
      (∀ p ∈ points z, ∀ᶠ q in 𝓝 p, π q ∈ P.off → g (π q) = f q) →
      ∀ (z' : SymmetricProductSpace S n), points z' = (points z).map π + pad →
      z' ∈ torus (P.circles false) ∩ torus (P.circles true) →
      pointMeasure (P.circles false) (P.circles true) g z' =
        pointMeasure (range ∘ a) (range ∘ b) f z := by
    intro z hz hloc z' hz' hz'm
    have h0 : (pad.map (pointMeasureAt (P.circles false) (P.circles true) g)).sum = 0 := by
      refine Multiset.sum_eq_zero fun r hr => ?_
      obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hr
      have hc : p ∈ P.crossings :=
        CurvePair.mem_crossings_of_mem_points hz'm (by rw [hz', Multiset.mem_add]; exact Or.inr hp)
      rw [show p = ((⟨p, hc⟩ : P.Crossing) : S) from rfl, CurvePair.pointMeasureAt_eq hgc,
        Finset.sum_eq_zero fun j _ => ?_]
      · simp
      obtain ⟨q, hq, hqW⟩ := not_disjoint_iff.1 (hpad (⟨p, hc⟩, j) hp)
      rw [CurvePair.dartValue, ← hgc _ (P.cornerPoint_mem_off _) q hq, hgW q hqW]
    rw [pointMeasure, hz', Multiset.map_add, Multiset.sum_add, h0, add_zero, Multiset.map_map,
      pointMeasure]
    refine congrArg Multiset.sum (Multiset.map_congr rfl fun p hp => ?_)
    have hpc : p ∈ Q.crossings := CurvePair.mem_crossings_of_mem_points (P := Q) hz hp
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hpc.1
    obtain ⟨j, t, ht⟩ := mem_iUnion.1 hpc.2
    obtain ⟨e, hpe, heq, hhol, hcar, ι, hι⟩ :=
      exists_sheet_carriesCurves hπ ha hb hA hB (p := p) hs ht
    obtain ⟨U, hU, hUo, hpU⟩ := mem_nhds_iff.1 (hloc p hp)
    set e' := e.restrOpen U hUo
    have hsrc : e'.source = e.source ∩ U := e.restrOpen_source U hUo
    have hsub : e'.source ⊆ e.source := hsrc ▸ inter_subset_left
    have hpc' : π p ∈ P.crossings := by
      rw [heq hpe]
      exact ⟨(hcar.fst p hpe).1 (mem_iUnion.2 ⟨i, s, hs⟩),
        (hcar.snd p hpe).1 (mem_iUnion.2 ⟨j, t, ht⟩)⟩
    show pointMeasureAt (P.circles false) (P.circles true) g (π p) = _
    refine (Sheet.pointMeasureAt_eq (h := e') (P' := Q) (fun q hq => hhol q (hsub hq))
      ⟨fun q hq => hcar.fst q (hsub hq), fun q hq => hcar.snd q (hsub hq)⟩
      (fun c k θ hθ => hι Q rfl rfl c k θ hθ.1) hgc hQf (p' := ⟨p, hpc⟩) (p := ⟨π p, hpc'⟩)
      (by rw [hsrc]; exact ⟨hpe, hpU⟩) (heq hpe).symm fun q hq => ?_).symm
    have hqs : q ∈ e.source ∩ U := hsrc ▸ hq.1
    show f q = g (e q)
    rw [← heq hqs.1]
    refine (hU hqs.2 ?_).symm
    rw [heq hqs.1]
    exact (Sheet.mem_offCurves_iff hcar hqs.1).1 hq.2
  have hxy := hpm x hx (fun p hp => hloc p (Or.inl hp)) x' hx' hx'm
  have hyy := hpm y hy (fun p hp => hloc p (Or.inr hp)) y' hy' hy'm
  rw [sum_mul_eq_four_mul_eulerMeasure hreg hZ hsum, ← hxy, ← hyy] at h
  have key : ((DartMap.indexSum P.dartMap (P.vertexSet x') (P.vertexSet y') (P.dartValue g) : ℤ) :
      ℚ) = ((4 * μ : ℤ) : ℚ) := by
    rw [Int.cast_mul, h, DartMap.indexSum, Int.cast_add, Int.cast_add, Int.cast_ofNat,
      mul_div_cancel_left₀ _ (four_ne_zero : (4 : ℚ) ≠ 0), mul_add, mul_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · convert (P.eulerMeasure_eq hn hgc hgW).symm; rfl
    · convert CurvePair.sum_vertexSet_eq hgc hx'm
    · convert CurvePair.sum_vertexSet_eq hgc hy'm
  exact_mod_cast key

end FloerAnalysis.IND
