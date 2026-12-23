/-
Sums of functions over the finite fibres of a local homeomorphism.
-/
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Topology.IsLocalHomeomorph
import Mathlib.Topology.Separation.Hausdorff

/-!
# Sums over fibres

The domain of a class upstairs of a local homeomorphism has compact support.  So the sum of its
values over the fibres is locally constant at every point over which it is locally constant, also
at points near which the number of sheets changes: the sheets that end there leave the support.

## Main definition and results

* `FloerAnalysis.Sheet.fibreSum`: the sum over the fibre.
* `FloerAnalysis.Sheet.eventually_fibreSum_eq_sum`: near a point, one summand on each sheet.
* `FloerAnalysis.Sheet.eventually_fibreSum_eq`: it is locally constant.
-/

noncomputable section

open Set Filter Topology

namespace FloerAnalysis.Sheet

variable {S T : Type*} {π : T → S} {f : T → ℤ}

/-- The sum of the values of `f` over the points of the fibre. -/
def fibreSum (π : T → S) (f : T → ℤ) (q : S) : ℤ :=
  ∑ᶠ z ∈ π ⁻¹' {q}, f z

/-- Over a finite fibre it is a finite sum. -/
theorem fibreSum_eq_sum {q : S} (h : (π ⁻¹' {q}).Finite) :
    fibreSum π f q = ∑ z ∈ h.toFinset, f z :=
  finsum_mem_eq_finite_toFinset_sum _ h

/-- Over a fibre with one point it is the value there. -/
theorem fibreSum_of_unique {q : S} {z : T} (h : π ⁻¹' {q} = {z}) : fibreSum π f q = f z := by
  rw [fibreSum, h, finsum_mem_singleton]

/-- A sum of non-negative values is non-negative. -/
theorem fibreSum_nonneg {q : S} (h : ∀ z, π z = q → 0 ≤ f z) : 0 ≤ fibreSum π f q :=
  finsum_nonneg fun z => finsum_nonneg fun hz => h z hz

/-- Where all values vanish it vanishes. -/
theorem fibreSum_eq_zero {q : S} (h : ∀ z, π z = q → f z = 0) : fibreSum π f q = 0 :=
  finsum_mem_eq_zero_of_forall_eq_zero h

variable [TopologicalSpace S] [T2Space S] [TopologicalSpace T] [T2Space T]

/-- **Near a point with finite fibre the sum has one summand on each sheet** through the fibre, if
the function has compact support over an open set around the point. -/
theorem eventually_fibreSum_eq_sum (hπ : IsLocalHomeomorph π) {K : Set T} (hK : IsCompact K)
    {O : Set S} (hO : IsOpen O) (hsupp : ∀ z, z ∉ K → π z ∈ O → f z = 0) {q : S} (hq : q ∈ O)
    (hfib : (π ⁻¹' {q}).Finite) {e : T → OpenPartialHomeomorph T S}
    (he : ∀ z, π z = q → z ∈ (e z).source ∧ EqOn π (e z) (e z).source) :
    ∀ᶠ q' in 𝓝 q, fibreSum π f q' = ∑ z ∈ hfib.toFinset, f ((e z).symm q') := by
  classical
  obtain ⟨W, hW, hdisj⟩ := hfib.t2_separation
  set Z := hfib.toFinset with hZ
  have hZmem : ∀ z, z ∈ Z ↔ π z = q := fun z => hfib.mem_toFinset
  set U := fun z => (e z).source ∩ W z
  have hUo : ∀ z, IsOpen (U z) := fun z => (e z).open_source.inter (hW z).2
  have hzU : ∀ z ∈ Z, z ∈ U z := fun z hz => ⟨(he z ((hZmem z).1 hz)).1, (hW z).1⟩
  set Big := ⋃ z ∈ Z, U z
  have hBigo : IsOpen Big := isOpen_biUnion fun z _ => hUo z
  have hnot : q ∉ π '' (K \ Big) := by
    rintro ⟨w, ⟨-, hw⟩, hwq⟩
    exact hw (mem_biUnion ((hZmem w).2 hwq) (hzU w ((hZmem w).2 hwq)))
  have hnear : (⋂ z ∈ Z, π '' U z) ∩ ((π '' (K \ Big))ᶜ ∩ O) ∈ 𝓝 q := by
    refine inter_mem ?_ (inter_mem (((hK.diff hBigo).image hπ.continuous).isClosed.isOpen_compl
      |>.mem_nhds hnot) (hO.mem_nhds hq))
    refine (Filter.biInter_finset_mem Z).2 fun z hz => ?_
    exact (hπ.isOpenMap _ (hUo z)).mem_nhds ⟨z, hzU z hz, (hZmem z).1 hz⟩
  filter_upwards [hnear] with q' hq'
  have hsymm : ∀ z ∈ Z, ∀ v ∈ U z, π v = q' → (e z).symm q' = v := fun z hz v hv hvq => by
    rw [← hvq, (he z ((hZmem z).1 hz)).2 hv.1, (e z).left_inv hv.1]
  have hw : ∀ z ∈ Z, (e z).symm q' ∈ U z ∧ π ((e z).symm q') = q' := fun z hz => by
    obtain ⟨v, hv, hvq⟩ := mem_iInter₂.1 hq'.1 z hz
    rw [hsymm z hz v hv hvq]
    exact ⟨hv, hvq⟩
  have hcover : (π ⁻¹' {q'}) ∩ Function.support f ⊆ ↑(Z.image fun z => (e z).symm q') := by
    rintro v ⟨hv, hne⟩
    rw [mem_preimage, mem_singleton_iff] at hv
    have hvK : v ∈ K := by_contra fun h => hne (hsupp v h (hv ▸ hq'.2.2))
    have hvB : v ∈ Big := by_contra fun h => hq'.2.1 ⟨v, ⟨hvK, h⟩, hv⟩
    obtain ⟨z, hz, hvU⟩ := mem_iUnion₂.1 hvB
    rw [Finset.coe_image]
    exact ⟨z, hz, hsymm z hz v hvU hv⟩
  rw [fibreSum, finsum_mem_eq_sum_of_subset _ (t := Z.image fun z => (e z).symm q') hcover
      fun v hv => by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hv
        exact (hw z hz).2,
    Finset.sum_image fun z hz z' hz' h => ?_]
  by_contra hne
  exact Set.disjoint_left.1 (hdisj ((hZmem z).1 hz) ((hZmem z').1 hz') hne)
    (hw z hz).1.2 (show (e z).symm q' ∈ W z' from h ▸ (hw z' hz').1.2)

/-- **The sum over fibres is locally constant** where the function is, if it has compact support
over an open set around the point and the fibre is finite. -/
theorem eventually_fibreSum_eq (hπ : IsLocalHomeomorph π) {K : Set T} (hK : IsCompact K)
    {O : Set S} (hO : IsOpen O) (hsupp : ∀ z, z ∉ K → π z ∈ O → f z = 0) {q : S} (hq : q ∈ O)
    (hfib : (π ⁻¹' {q}).Finite) (hloc : ∀ z, π z = q → ∀ᶠ w in 𝓝 z, f w = f z) :
    ∀ᶠ q' in 𝓝 q, fibreSum π f q' = fibreSum π f q := by
  choose e hze he using id hπ
  have hsheet : ∀ z, π z = q → z ∈ (e z).source ∧ EqOn π (e z) (e z).source :=
    fun z _ => ⟨hze z, fun w _ => congrFun (he z) w⟩
  have hval : ∀ z ∈ hfib.toFinset, ∀ᶠ q' in 𝓝 q, f ((e z).symm q') = f z := fun z hz => by
    have hz' : π z = q := hfib.mem_toFinset.1 hz
    have heq : e z z = q := (congrFun (he z) z).symm.trans hz'
    have hlim : Tendsto (e z).symm (𝓝 q) (𝓝 z) := by
      have h := (e z).continuousAt_symm ((e z).map_source (hze z))
      rw [ContinuousAt, (e z).left_inv (hze z), heq] at h
      exact h
    exact hlim.eventually (hloc z hz')
  filter_upwards [eventually_fibreSum_eq_sum hπ hK hO hsupp hq hfib hsheet,
    (Filter.eventually_all_finset _).2 hval] with q' h h'
  rw [h, fibreSum_eq_sum hfib, Finset.sum_congr rfl h']

end FloerAnalysis.Sheet
