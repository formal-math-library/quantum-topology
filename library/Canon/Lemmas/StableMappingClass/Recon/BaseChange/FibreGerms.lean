/-
Cocycles near a fibre of a closed subset of a product, read on the second factor.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.Slicing
import Canon.Lemmas.StableMappingClass.Recon.Detection.Contractible
import Canon.Lemmas.StableMappingClass.Recon.Detection.Stratum

/-!
# Cocycles near a fibre

Let `q` be a point of `Q` with contractible neighbourhoods and `F` a compact subset of `X`.  A
cocycle of `Q × X` near `{q} × F` is null there as soon as its restriction to the slice at `q` is
null near `F`: a tube around the slice contracts to it.  So the degrees of the cocycles near the
part over a set `K` of a closed subset of `Q × X` are bounded by those near its fibres and the
number of the coordinates separating the points of `K`.

## Main definitions

* `StableMappingClass.Recon.FibreBound S T b`: over `T` the cocycles of `X` of degree at least `b`
  are null near the fibres of `S`.
* `StableMappingClass.Recon.FibreSpan S T e`: over `T` those of degree two are, up to null ones,
  combinations of the cocycles `e i`.

## Main results

* `isNullNear_prod_singleton`: the tube;
* `FibreBound.isNullNear`: the bound over a set with coordinates;
* `FibreSpan.isNullNear`: the top degree, when the fibres are spanned.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite Set Topology
open StableMappingClass.Moduli

universe u v w

noncomputable section

namespace StableMappingClass.Recon

variable {Q : Type v} [TopologicalSpace Q] {X : Type u} [TopologicalSpace X]

/-- Local contractibility passes to products of two spaces. -/
theorem IsLocallyContractibleAt.prod {q : Q} {x : X} (hq : IsLocallyContractibleAt q)
    (hx : IsLocallyContractibleAt x) : IsLocallyContractibleAt (q, x) := by
  intro N hN hqxN
  obtain ⟨a, b, ha, hb, hqa, hxb, hab⟩ := isOpen_prod_iff.1 hN q x hqxN
  obtain ⟨A, hA, hqA, hAa, H, p, hH, h0, h1⟩ := hq a ha hqa
  obtain ⟨B, hB, hxB, hBb, G, r, hG, g0, g1⟩ := hx b hb hxb
  let l : C(unitInterval × (A ×ˢ B : Set (Q × X)), unitInterval × A) :=
    ⟨fun a => (a.1, ⟨a.2.1.1, a.2.2.1⟩), continuous_fst.prodMk
      ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  let m : C(unitInterval × (A ×ˢ B : Set (Q × X)), unitInterval × B) :=
    ⟨fun a => (a.1, ⟨a.2.1.2, a.2.2.2⟩), continuous_fst.prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_snd)).subtype_mk _)⟩
  exact ⟨A ×ˢ B, hA.prod hB, ⟨hqA, hxB⟩, fun y hy => hab ⟨hAa hy.1, hBb hy.2⟩,
    (H.comp l).prodMk (G.comp m), (p, r), fun a => hab ⟨hH _, hG _⟩,
    fun y => Prod.ext (h0 _) (g0 _), fun y => Prod.ext (h1 _) (g1 _)⟩

/-- The inclusion of the slice at `q`. -/
def sliceAt (q : Q) : C(X, Q × X) :=
  (ContinuousMap.const X q).prodMk (ContinuousMap.id X)

/-- The pull-back of a cochain of the second factor to the product. -/
abbrev pullSndCochain (j : ℕ) : singularCochain X ℂ j →ₗ[ℂ] singularCochain (Q × X) ℂ j :=
  singularCochainTransport ℂ (ContinuousMap.snd : C(Q × X, X)) j

/-- The pull-back of a cocycle of the second factor is a cocycle. -/
theorem isClosedNear_pullSndCochain {j : ℕ} {w : singularCochain X ℂ j}
    (hw : singularCoboundary ℂ X ℂ j w = 0) (A : Set (Q × X)) :
    IsClosedNear A (pullSndCochain (Q := Q) j w) :=
  ⟨univ, isOpen_univ, subset_univ A, isRelCocycleOn_univ_iff.2 (by
    rw [← singularCochainTransport_singularCoboundary, hw, map_zero]
    exact isVanishingOn_zero _ _)⟩

/-- The pull-back from the second factor restricts to the slice as the cochain. -/
theorem transport_sliceAt_pullSndCochain (q : Q) {j : ℕ} (w : singularCochain X ℂ j) :
    singularCochainTransport ℂ (sliceAt q) j (pullSndCochain j w) = w := by
  rw [singularCochainTransport_comp]
  exact singularCochainTransport_id j w

/-- The restriction to a slice of a cocycle near `{q} × F` is one near `F`. -/
theorem IsClosedNear.slice {q : Q} {F : Set X} {j : ℕ} {u : singularCochain (Q × X) ℂ j}
    (hu : IsClosedNear ({q} ×ˢ F) u) :
    IsClosedNear F (singularCochainTransport ℂ (sliceAt q) j u) := by
  obtain ⟨N, hN, hqN, hu⟩ := hu
  refine ⟨sliceAt q ⁻¹' N, hN.preimage (sliceAt q).continuous, fun x hx => hqN ⟨rfl, hx⟩,
    isRelCocycleOn_univ_iff.2 ?_⟩
  rw [← singularCochainTransport_singularCoboundary]
  exact isVanishingOn_transport _ hu.2

/-- **The tube.**  A cocycle near `{q} × F` is null there when its restriction to the slice is. -/
theorem isNullNear_prod_singleton {q : Q} (hq : IsLocallyContractibleAt q) {F : Set X}
    (hF : IsCompact F) {j : ℕ} {u : singularCochain (Q × X) ℂ j}
    (hu : IsClosedNear ({q} ×ˢ F) u)
    (h : IsNullNear F (singularCochainTransport ℂ (sliceAt q) j u)) :
    IsNullNear ({q} ×ˢ F) u := by
  obtain ⟨N, hN, hqN, hu⟩ := hu
  obtain ⟨O', hO', hFO', hk⟩ := h
  obtain ⟨B, O, hB, hO, hqB, hFO, hBO⟩ := generalized_tube_lemma isCompact_singleton hF hN hqN
  obtain ⟨B', hB', hqB', hB'B, H, p, hH, h0, h1⟩ := hq B hB (hqB rfl)
  set M : Set (Q × X) := B' ×ˢ (O ∩ O') with hM
  refine ⟨M, hB'.prod (hO.inter hO'), prod_mono (singleton_subset_iff.2 hqB')
    (subset_inter hFO hFO'), fun z hz hdz => ?_⟩
  obtain ⟨d, rfl⟩ := exists_eq_push_subset hz
  have hdd : singularChainBoundary M j d = 0 := by
    have h := boundary_mem_of_push (A := (∅ : Set (Q × X))) (C := M) (d := d)
      (singularChainsIn_mono (fun y hy => hy.2 (mem_univ y)) _ hdz)
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (S := Subtype.val ⁻¹' (∅ : Set (Q × X)))
      (disjoint_left.2 fun y hy _ => hy) h h
  let sec : C(M, X) := ⟨fun y => y.1.2, continuous_snd.comp continuous_subtype_val⟩
  let fst : C(M, B') := ⟨fun y => ⟨y.1.1, y.2.1⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  -- both the inclusion and the slice are homotopic to the slice at the end of the contraction
  let H₁ : C(unitInterval × M, Q × X) :=
    ⟨fun a => (H (a.1, fst a.2), sec a.2), by fun_prop⟩
  let H₂ : C(unitInterval × M, Q × X) :=
    ⟨fun a => (H (a.1, ⟨q, hqB'⟩), sec a.2), by fun_prop⟩
  have e₁ := hu.value_eq_of_homotopy H₁ (fun a => hBO ⟨hH _, a.2.2.2.1⟩) (A := ∅)
    (fun a ha => ha.elim) (c := d) (boundary_mem_of_eq_zero hdd _)
  have e₂ := hu.value_eq_of_homotopy H₂ (fun a => hBO ⟨hH _, a.2.2.2.1⟩) (A := ∅)
    (fun a ha => ha.elim) (c := d) (boundary_mem_of_eq_zero hdd _)
  have hslice : ∀ f : C(M, Q × X), f = (sliceAt q).comp sec →
      Finsupp.linearCombination ℤ u (singularChainPush j f d) = 0 := by
    rintro f rfl
    rw [← linearCombination_singularCochainMap_eq (R := ℂ)]
    refine Eq.trans ?_ (value_transport_eq_zero sec hk
      ((mem_singularChainsIn_iff d).2 fun σ _ t => (SingularSimplex.toMap σ t).2.2.2) hdd)
    rw [singularCochainTransport_comp]
    exact congrArg (fun w => Finsupp.linearCombination ℤ w d) (funext fun σ =>
      congrArg u (SingularSimplex.ext_toMap fun t => by
        rw [toMap_singularSimplexMap, SingularSimplex.toMap_ofMap]))
  rw [show homotopySlice H₁ 1 = homotopySlice H₂ 1 from ContinuousMap.ext fun y =>
    Prod.ext ((h1 _).trans (h1 _).symm) rfl, e₂,
    hslice (homotopySlice H₂ 0) (ContinuousMap.ext fun y => Prod.ext (h0 _) rfl),
    show homotopySlice H₁ 0 = subsetInclusion M from ContinuousMap.ext fun y =>
      Prod.ext (h0 _) rfl] at e₁
  exact e₁.symm

/-- Over `T` the cocycles of `X` of degree at least `b` are null near the fibres of `S`. -/
def FibreBound (S : Set (Q × X)) (T : Set Q) (b : ℕ) : Prop :=
  ∀ q ∈ T, ∀ j, b ≤ j → ∀ w : singularCochain X ℂ j,
    IsClosedNear {x | (q, x) ∈ S} w → IsNullNear {x | (q, x) ∈ S} w

/-- Over `T` the cocycles of `X` of degree two are, near the fibres of `S` and up to null ones,
combinations of the cocycles `e i`. -/
def FibreSpan {ι : Type w} [Fintype ι] (S : Set (Q × X)) (T : Set Q)
    (e : ι → singularCochain X ℂ 2) : Prop :=
  ∀ q ∈ T, ∀ w : singularCochain X ℂ 2, IsClosedNear {x | (q, x) ∈ S} w →
    ∃ c : ι → ℂ, IsNullNear {x | (q, x) ∈ S} (w - ∑ i, c i • e i)

section Coordinates

variable [T2Space Q] [T2Space X] [CompactSpace X] {S : Set (Q × X)} {T K : Set Q} {m : ℕ}
  {f : Q → Fin m → ℝ}

omit [TopologicalSpace Q] [TopologicalSpace X] [T2Space Q] [T2Space X] [CompactSpace X] in
/-- A level set over a set with coordinates is a fibre. -/
theorem eq_singleton_prod_of_injOn (hinj : InjOn f K) {q : Q} (hq : q ∈ K) :
    S ∩ Prod.fst ⁻¹' K ∩ (fun y => f y.1) ⁻¹' {f q} = {q} ×ˢ {x | (q, x) ∈ S} := by
  ext ⟨q', x⟩
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_prod, mem_ofPred_eq]
  constructor
  · rintro ⟨⟨hS, hK⟩, hfq⟩
    obtain rfl : q' = q := hinj hK hq hfq
    exact ⟨rfl, hS⟩
  · rintro ⟨rfl, hS⟩
    exact ⟨⟨hS, hq⟩, rfl⟩

omit [T2Space Q] [T2Space X] in
/-- A fibre of a closed set is compact. -/
theorem isCompact_fibre (hS : IsClosed S) (q : Q) :
    IsCompact {x | (q, x) ∈ S} :=
  (hS.preimage (continuous_const.prodMk continuous_id)).isCompact

omit [T2Space Q] [T2Space X] in
/-- The part of a closed set over a compact set is compact. -/
theorem isCompact_inter_preimage_fst (hS : IsClosed S) (hK : IsCompact K) :
    IsCompact (S ∩ Prod.fst ⁻¹' K) := by
  rw [← prod_univ]
  exact (hK.prod (isCompact_univ (X := X))).inter_left hS

omit [TopologicalSpace Q] [T2Space Q] in
/-- Injective coordinates have finite fibres. -/
theorem finite_inter_preimage_of_injOn {m : ℕ} {g : Q → Fin m → ℝ} (hinj : InjOn g K)
    (c : Fin m → ℝ) : (K ∩ g ⁻¹' {c}).Finite :=
  Set.Subsingleton.finite fun _ hp _ hq => hinj hp.1 hq.1 (hp.2.trans hq.2.symm)

omit [TopologicalSpace Q] [TopologicalSpace X] [T2Space Q] [T2Space X] [CompactSpace X] in
/-- A level set of coordinates with finite fibres is a union of finitely many fibres. -/
theorem eq_biUnion_of_finite {c : Fin m → ℝ} (hc : (K ∩ f ⁻¹' {c}).Finite) :
    S ∩ Prod.fst ⁻¹' K ∩ (fun y => f y.1) ⁻¹' {c} =
      ⋃ q ∈ hc.toFinset, ({q} ×ˢ {x | (q, x) ∈ S} : Set (Q × X)) := by
  ext ⟨q, x⟩
  simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, mem_iUnion, mem_prod,
    mem_ofPred_eq, Set.Finite.mem_toFinset, exists_prop]
  exact ⟨fun ⟨⟨hS, hK⟩, hf⟩ => ⟨q, ⟨hK, hf⟩, rfl, hS⟩,
    fun ⟨q', ⟨hK, hf⟩, hq, hS⟩ => hq ▸ ⟨⟨hq ▸ hS, hK⟩, hf⟩⟩

/-- Near a level set a cocycle of degree at least the bound is null. -/
theorem FibreBound.isNullNear_level {b : ℕ} (hfib : FibreBound S T b) (hb : b ≠ 0)
    (hS : IsClosed S) (hKT : K ⊆ T) {c : Fin m → ℝ} (hfin : (K ∩ f ⁻¹' {c}).Finite)
    (hQ : ∀ q ∈ K, IsLocallyContractibleAt q) {j : ℕ} (hj : b ≤ j)
    {w : singularCochain (Q × X) ℂ j}
    (hw : IsClosedNear (S ∩ Prod.fst ⁻¹' K ∩ (fun y => f y.1) ⁻¹' {c}) w) :
    IsNullNear (S ∩ Prod.fst ⁻¹' K ∩ (fun y => f y.1) ⁻¹' {c}) w := by
  rw [eq_biUnion_of_finite hfin] at hw ⊢
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  refine isNullNear_biUnion_of_pairwiseDisjoint
    (fun q _ => isCompact_singleton.prod (isCompact_fibre hS q)) ?_ hw fun q hq => ?_
  · intro q _ q' _ hne
    exact disjoint_left.2 fun y hy hy' => hne (hy.1.symm.trans hy'.1)
  · have hqK : q ∈ K := (hfin.mem_toFinset.1 hq).1
    have hw' : IsClosedNear ({q} ×ˢ {x | (q, x) ∈ S}) w :=
      hw.mono (subset_biUnion_of_mem (u := fun q => ({q} ×ˢ {x | (q, x) ∈ S} : Set (Q × X))) hq)
    exact isNullNear_prod_singleton (hQ q hqK) (isCompact_fibre hS q) hw'
      (hfib q (hKT hqK) _ hj _ hw'.slice)

/-- **The bound over a set with coordinates.** -/
theorem FibreBound.isNullNear {b k : ℕ} (hfib : FibreBound S T b) (hb : b ≠ 0) (hS : IsClosed S)
    (hK : IsCompact K) (hKT : K ⊆ T) (hf : ContinuousOn f K)
    (hfin : ∀ c, (K ∩ f ⁻¹' {c}).Finite)
    (hQ : ∀ q ∈ K, IsLocallyContractibleAt q) (hk : m + b ≤ k)
    {u : singularCochain (Q × X) ℂ k} (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' K) u) :
    IsNullNear (S ∩ Prod.fst ⁻¹' K) u :=
  isNullNear_of_coordinates (b := b) (f := fun y : Q × X => f y.1)
    (isCompact_inter_preimage_fst hS hK)
    (hf.comp continuous_fst.continuousOn fun _ hy => hy.2)
    (fun c _ hj _ hw => hfib.isNullNear_level hb hS hKT (hfin c) hQ hj hw) hk hu

/-- **The top degree over a set with coordinates.** -/
theorem FibreSpan.isNullNear {ι : Type w} [Fintype ι] {e : ι → singularCochain X ℂ 2} {n k : ℕ}
    {g : Q → Fin (n + 1) → ℝ} (hspan : FibreSpan S T e) (hfib : FibreBound S T 3)
    (he : ∀ i, singularCoboundary ℂ X ℂ 2 (e i) = 0) (hS : IsClosed S)
    (hK : IsCompact K) (hKT : K ⊆ T) (hg : ContinuousOn g K) (hinj : InjOn g K)
    (hQ : ∀ q ∈ K, IsLocallyContractibleAt q) (hk : k = n + 1 + 2)
    {u : singularCochain (Q × X) ℂ k} (hu : IsClosedNear (S ∩ Prod.fst ⁻¹' K) u) :
    IsNullNear (S ∩ Prod.fst ⁻¹' K) u := by
  refine isNullNear_of_coordinates_of_isExtendable (b := 2) (f := fun y : Q × X => g y.1)
    (isCompact_inter_preimage_fst hS hK)
    (hg.comp continuous_fst.continuousOn fun _ hy => hy.2)
    (fun c _ hj _ hw => hfib.isNullNear_level (by decide) hS hKT
      (finite_inter_preimage_of_injOn hinj c) hQ hj hw) (fun c w hw => ?_) hk hu
  by_cases hne : ∃ q ∈ K, g q = c
  · obtain ⟨q, hq, rfl⟩ := hne
    rw [eq_singleton_prod_of_injOn hinj hq] at hw ⊢
    obtain ⟨a, ha⟩ := hspan q (hKT hq) _ hw.slice
    have hsum : singularCoboundary ℂ X ℂ 2 (∑ i, a i • e i) = 0 := by
      simp [map_sum, map_smul, he]
    refine ⟨pullSndCochain 2 (∑ i, a i • e i), isClosedNear_pullSndCochain hsum _,
      isNullNear_prod_singleton (hQ q hq) (isCompact_fibre hS q)
        (hw.sub (isClosedNear_pullSndCochain hsum _)) ?_⟩
    rwa [map_sub, transport_sliceAt_pullSndCochain]
  · exact ⟨0, isClosedNear_zero _,
      (isNullNear_empty _).mono fun y hy => hne ⟨y.1, hy.1.2, hy.2⟩⟩

end Coordinates

end StableMappingClass.Recon
