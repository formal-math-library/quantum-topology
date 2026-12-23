import Canon.Lemmas.AlgebraicGeometry.InvariantSetFields
import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.ClassicalLanglands.LocalFrame.CoordinateCount
import Canon.Lemmas.SatakeTheory.Package.LanglandsStatement.Semipurity.DeltaCount
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.IntermediateClauses
import Mathlib.Tactic.Clean

/-!
# The codimension of the charts of an intermediate extension

The coordinates that cut out a smooth subvariety in a chart are at least as many as its
codimension, because no other coordinate vanishes on their common zero locus. With the converse
bound the delta charts of an intermediate extension have exactly the codimension.

## Main results

* `LanglandsSatake.exists_hasDeltaChart_codimension`: the delta charts.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace Topology DerivedGeometry
  ClassicalLanglands LanglandsStatement Semipurity SatakePackage.Semipurity

noncomputable section

namespace SatakePackage.LanglandsSatake

/-- A coordinate with a power in the ideal of other coordinates is one of them, unless that ideal
is everything. -/
theorem coord_mem_of_pow_mem_span {k A : Type*} [Field k] [CharZero k] [CommRing A] [Algebra k A]
    {ι : Type*} (c : CoordinateSystem k A ι) {S : Set ι} {j : ι} {N : ℕ}
    (hne : Ideal.span (c.coord '' S) ≠ ⊤) (h : c.coord j ^ N ∈ Ideal.span (c.coord '' S)) :
    j ∈ S := by
  classical
  by_contra hj
  have hI : ∀ a ∈ Ideal.span (c.coord '' S), c.deriv j a ∈ Ideal.span (c.coord '' S) := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [c.deriv_coord, if_neg (fun h : j = i => hj (h ▸ hi))]
      exact zero_mem _
    | zero => rw [map_zero]; exact zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
    | smul r x hx' hx =>
      rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact add_mem (Ideal.mul_mem_left _ _ hx) (Ideal.mul_mem_right _ _ hx')
  have key : ∀ N, c.coord j ^ N ∈ Ideal.span (c.coord '' S) → False := by
    intro N
    induction N with
    | zero => exact fun h => hne ((Ideal.eq_top_iff_one _).2 (by simpa using h))
    | succ N ih =>
      intro h
      refine ih ?_
      have h' := hI _ h
      rw [Derivation.leibniz_pow, c.deriv_coord, if_pos rfl, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, nsmul_eq_mul] at h'
      have hu : IsUnit ((N + 1 : ℕ) : A) := by
        rw [← map_natCast (algebraMap k A)]
        exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 N.succ_ne_zero)).map _
      exact (Ideal.unit_mul_mem_iff_mem _ hu).1 h'
  exact key N h

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]

attribute [local instance] sectionsAlgebra operatorsRing

omit [Smooth X.hom] in
/-- On the common zero locus of some coordinates of an affine open the only coordinates that
vanish everywhere are these. -/
theorem mem_of_forall_notMem_basicOpen {U : X.left.Opens} (hU : IsAffineOpen U) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, U) (Fin n))
    {S : Set (Fin n)} {j : Fin n} {η : X.left} (hη : η ∈ U)
    (hηS : ∀ i ∈ S, η ∉ X.left.basicOpen (c.coord i))
    (h : ∀ y ∈ U, (∀ i ∈ S, y ∉ X.left.basicOpen (c.coord i)) → y ∉ X.left.basicOpen (c.coord j)) :
    j ∈ S := by
  have hrad : c.coord j ∈ (Ideal.span (c.coord '' S)).radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro J ⟨hJ, hprime⟩
    let y := hU.fromSpec ⟨J, hprime⟩
    have hy : y ∈ U := hU.range_fromSpec.subset ⟨_, rfl⟩
    have hq : hU.primeIdealOf ⟨y, hy⟩ = ⟨J, hprime⟩ := IsAffineOpen.primeIdealOf_fromSpec hU _ hy
    have hmem : ∀ f : Γ(X.left, U), y ∉ X.left.basicOpen f ↔ f ∈ J := fun f => by
      rw [Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨y, hy⟩, hq, not_not]
    exact (hmem _).1 (h y hy fun i hi => (hmem _).2 (hJ (Ideal.subset_span ⟨i, hi, rfl⟩)))
  obtain ⟨N, hN⟩ := hrad
  refine coord_mem_of_pow_mem_span c (fun htop => (hU.primeIdealOf ⟨η, hη⟩).2.ne_top
    (eq_top_iff.2 (htop.symm.trans_le (Ideal.span_le.2 ?_)))) hN
  rintro _ ⟨i, hi, rfl⟩
  exact not_not.1 fun hni =>
    hηS i hi ((Scheme.mem_basicOpen_iff_notMem_primeIdealOf hU ⟨η, hη⟩ _).2 hni)

variable {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}

omit [Smooth X.hom] in
/-- A chart on which the module is the delta module of a coordinate subspace. -/
theorem hasDeltaChart_of_isDeltaOn {V : X.left.Opens} (hV : IsAffineOpen V) {n : ℕ}
    (c : CoordinateSystem k Γ(X.left, V) (Fin n)) {S : Set (Fin n)}
    (h : SatakeTheory.IsDeltaOn M hV c S)
    {s : ℕ} (hs : S.ncard = s)
    (hd : ∀ i ∈ S, Disjoint Y (X.left.basicOpen (c.coord i) : Set X.left)) :
    HasDeltaChart M Y n s V :=
  ⟨hV, c, S, hs, hd, h⟩

/-- An intermediate extension of the structure sheaf of an irreducible subvariety of dimension
`d` has delta charts of codimension exactly `n - d` along it. -/
theorem exists_hasDeltaChart_codimension [QuasiCompact X.hom]
    (hM : IsIntermediateExtensionOfStructure X Y M) (hY : IsLocallyClosed Y)
    (hYi : IsIrreducible Y) {n d : ℕ} (hn : Y ⊆ dimensionLocus X n)
    (hdle : topologicalKrullDim Y ≤ (d : WithBot ℕ∞))
    (hdge : (d : WithBot ℕ∞) ≤ topologicalKrullDim Y) {x : X.left} (hx : x ∈ Y) :
    d ≤ n ∧ ∃ U : X.left.Opens, x ∈ U ∧ HasDeltaChart M Y n (n - d) U := zeta% clean% by
  classical
  obtain ⟨V, hV, n', c, S, hxV, hiff, hE⟩ :=
    (SatakeTheory.isIntermediateExtensionOfStructure_iff.1 hM).2.2.2 x hx
  obtain rfl : n = n' := (coordinateSystem_card_eq hV c hxV (hn hx)).symm
  have hcl : IsIrreducible (closure Y) := hYi.closure
  let η := hcl.genericPoint
  have hgen : closure ({η} : Set X.left) = closure Y :=
    (hcl.isGenericPoint_genericPoint isClosed_closure).def
  have hηO : ∀ O : Set X.left, IsOpen O → (O ∩ Y).Nonempty → η ∈ O := fun O hO ⟨y, hyO, hy⟩ =>
    (specializes_iff_mem_closure.2 (hgen.ge (subset_closure hy))).mem_open hO hyO
  have hηY : η ∈ Y := coborder_inter_closure.subset
    ⟨hηO _ hY.isOpen_coborder ⟨x, subset_coborder hx, hx⟩, hgen ▸ subset_closure rfl⟩
  have hVY : (V : Set X.left) ∩ Y = (V : Set X.left) ∩ closure {η} := by
    rw [hgen]
    refine subset_antisymm (Set.inter_subset_inter_right _ subset_closure) fun y ⟨hyV, hy⟩ =>
      ⟨hyV, (hiff y hyV).2 fun i hi hyi => ?_⟩
    obtain ⟨z, hzi, hz⟩ := mem_closure_iff.1 hy _ (X.left.basicOpen (c.coord i)).isOpen hyi
    exact (hiff z (X.left.basicOpen_le _ hzi)).1 hz i hi hzi
  have hηV : η ∈ V := hηO _ V.isOpen ⟨x, hxV, hx⟩
  have hSd : S.ncard + d ≤ n := by
    refine ncard_add_le_of_topologicalKrullDim hV c hηV hVY S
      (fun i hi => (hiff η hηV).1 hηY i hi) fun O hO hηO' => hdge.trans ?_
    refine (topologicalKrullDim_le_inter_of_isOpen X.hom isClosed_closure hcl
      (hO.inter hY.isOpen_coborder)
      ⟨η, subset_closure hηY, hηO', subset_coborder hηY⟩).trans' ?_ |>.trans ?_
    · exact (IsEmbedding.inclusion subset_closure).isInducing.topologicalKrullDim_le
    · exact (IsEmbedding.inclusion (show closure Y ∩ (O ∩ coborder Y) ⊆ O ∩ Y from
        fun y hy => ⟨hy.2.1, coborder_inter_closure.subset ⟨hy.2.2, hy.1⟩⟩)).isInducing
          |>.topologicalKrullDim_le
  obtain ⟨g, hηg, c', m, e, hcoord, hSe, heq, -, hm⟩ :=
    exists_adapted_piece hV c hηV hVY S (fun i hi => (hiff η hηV).1 hηY i hi)
  -- the adapted piece is cut out by the coordinates in `S`
  have hSm : Set.range e ⊆ S := by
    rintro _ ⟨j, rfl⟩
    refine mem_of_forall_notMem_basicOpen (hV.basicOpen g) c' hηg
      (fun i hi => ?_) fun y hy hyS => ?_
    · rw [hcoord i hi]
      exact fun h => (hiff η hηV).1 hηY i hi ((Scheme.basicOpen_res _ _ _).le h).2
    · have hyY : y ∈ Y := (hiff y (X.left.basicOpen_le g hy)).2 fun i hi hyi => hyS i hi
        ((hcoord i hi).symm ▸ (Scheme.basicOpen_res _ _ _).ge ⟨hy, hyi⟩)
      exact fun h => (heq.subset ⟨hy, hyY⟩).2 (Set.mem_iUnion.2 ⟨j, h⟩)
  have hnm : n - m ≤ d := by
    exact_mod_cast hm.trans
      ((IsEmbedding.inclusion Set.inter_subset_right).isInducing.topologicalKrullDim_le.trans hdle)
  have hmS : m ≤ S.ncard := by
    have h := Set.ncard_le_ncard hSm (Set.toFinite S)
    rwa [Set.ncard_range_of_injective e.injective, Nat.card_fin] at h
  exact ⟨by omega, V, hxV, hasDeltaChart_of_isDeltaOn hV c hE (by omega) fun i hi =>
    Set.disjoint_left.2 fun y hy hyi => (hiff y (X.left.basicOpen_le _ hyi)).1 hy i hi hyi⟩

end SatakePackage.LanglandsSatake
