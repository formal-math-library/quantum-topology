/-
The radical of the skein module: the common kernel of the pairings with links in space.
-/
import Canon.QuantumRep.OperatorSpace
import Canon.Lemmas.Skein.Functoriality
import Canon.Lemmas.Skein.Cable
import Canon.Lemmas.QuantumRep.SurgeryPairing
import Canon.Lemmas.Skein.EmptyClass
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.ThickTorusEmbedding
import Canon.Lemmas.QuantumRep.Plane

/-!
# The radical of a skein module as a common kernel

`QuantumRep.radical o A` is defined as the span of the combinations of classes of framed links
whose surgery brackets vanish in every embedding into `ℝ³`, whatever surgery link and whatever
framed link are put in the complement.  This file shows that neither the span nor the surgery
links add anything: a skein lies in the radical exactly when it is sent to zero by every map
`[L] ↦ [j(L) ∪ L']`, for `j` a smooth injective orientation-preserving map into `ℝ³` and `L'` a
framed link outside the range of `j`.  A surgery link coloured by the Kirby colour is a
combination of framed links outside the range of `j`
(`QuantumRep.sum_smul_sum_smul_mk_cable_eq_zero`).

## Main results

* `QuantumRep.mem_radical_iff`: the radical is the common kernel of the maps
  `Skein.SkeinModule.unionRight`.
* `QuantumRep.radical_eq_top`: when the manifold has no embedding into `ℝ³`, the radical is
  everything.
* `QuantumRep.notMem_radical_of_functional`: a linear functional on the skein module of `ℝ³`
  detects skeins outside the radical.
* `QuantumRep.mk_empty_notMem_radical`: when `A ^ 4 = -1` or `A ^ 3 = -1`, and the manifold
  embeds into `ℝ³`, the class of the empty link is outside the radical.
* `QuantumRep.relations_eq_radical`: for a surface without boundary and without marked points,
  the relations of the operator space are the radical alone.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero`: for such a surface whose thickening embeds into
  `ℝ³`, and `A ^ 4 = -1` or `A ^ 3 = -1`, the class of the empty link in the operator space is
  not zero.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_peripheralValue_eq_zero`: the same with marked
  points and boundary, when `A ^ 4 = -1` and all colours have peripheral value `0`, as even
  colours do (`QuantumRep.peripheralValue_eq_zero_of_pow_four`).
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_plane`: in particular on a real plane with marked
  points of even colours, by the embedding of `QuantumRep.exists_embedding_thickened_plane`.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_torus`, `QuantumRep.OperatorSpace.nontrivial_torus`:
  the torus `Circle × Circle` is such a surface, by the embedding
  `Skein.TorusChart.thickTorusEmbedding` of its thickening as a solid torus of revolution minus
  the core; so its operator space is not the zero space for these `A`.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {A : ℂˣ}

/-- **The radical is a common kernel.**  A skein `x` of the oriented manifold `M` lies in the
radical exactly when, for every smooth injective orientation-preserving map `j` of `M` into
`ℝ³` and every framed link `L'` of `ℝ³` outside the range of `j`, the map
`[L] ↦ [j(L) ∪ L']` sends `x` to zero. -/
theorem mem_radical_iff {x : Skein.SkeinModule o ℂ A} :
    x ∈ radical o A ↔
      ∀ (j : M → EuclideanSpace ℝ (Fin 3))
        (L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))),
        ContMDiff I (𝓡 3) ∞ j → Injective j →
        o.Preserves (Manifold.Orientation.euclidean 3) j →
        Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))) →
        Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j L' x = 0 := by
  constructor
  · intro hx j L' hj hinj ho hdisj
    have hle : radical o A ≤ LinearMap.ker
        (Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j L') := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨n, a, L, rfl, hL⟩
      change Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j L' _ = 0
      rw [map_sum, ← sum_smul_mk_eq_zero_of_forall_cable
        (WRT.kirbyColor A (OperatorSpace.level A)) hL hj hinj ho
        hdisj (N := fun i => ((L i).map j).union L')
        fun i => Skein.FramedLink.coe_map_union hj hinj ho (L i) hdisj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj]
    exact hle hx
  · intro hx
    have hspan : x ∈ Submodule.span ℂ (range (Skein.SkeinModule.mk o ℂ A)) := by
      rw [Skein.SkeinModule.span_range_mk]
      exact Submodule.mem_top
    obtain ⟨n, a, g, rfl⟩ := Submodule.mem_span_set'.mp hspan
    choose L hL using fun i => (g i).2
    have hsum : ∑ i, a i • (g i : Skein.SkeinModule o ℂ A) =
        ∑ i, a i • Skein.SkeinModule.mk o ℂ A (L i) :=
      Finset.sum_congr rfl fun i _ => by rw [hL i]
    refine Submodule.subset_span ⟨n, a, L, hsum, ?_⟩
    intro j m K L' N hj hinj ho _ hjK hjL' hKL' hN
    exact sum_smul_sum_smul_mk_cable_eq_zero hj hinj ho
      (fun L'' hdisj => by rw [← hsum]; exact hx j L'' hj hinj ho hdisj) hjK hjL' hKL' hN _ _

/-- When no smooth injective map of `M` into `ℝ³` preserves orientation, the radical is the whole
skein module. -/
theorem radical_eq_top
    (h : ∀ j : M → EuclideanSpace ℝ (Fin 3), ContMDiff I (𝓡 3) ∞ j → Injective j →
      ¬o.Preserves (Manifold.Orientation.euclidean 3) j) :
    radical o A = ⊤ := by
  refine eq_top_iff.mpr fun x _ => ?_
  rw [mem_radical_iff]
  intro j L' hj hinj ho
  exact absurd ho (h j hj hinj)

/-- A skein is outside the radical as soon as some linear functional on the skein module of
`ℝ³` does not vanish on its image under a map `[L] ↦ [j(L) ∪ L']`. -/
theorem notMem_radical_of_functional {x : Skein.SkeinModule o ℂ A}
    {j : M → EuclideanSpace ℝ (Fin 3)} {L' : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j)
    (hdisj : Disjoint (range j) (L' : Set (EuclideanSpace ℝ (Fin 3))))
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : Λ (Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j L' x) ≠ 0) :
    x ∉ radical o A := by
  intro hx
  apply hΛ
  rw [mem_radical_iff.mp hx j L' hj hinj ho hdisj, map_zero]

/-- When `M` has a smooth injective orientation-preserving map into `ℝ³`, and some linear
functional on the skein module of `ℝ³` does not vanish on the class of the empty link, the
class of the empty link of `M` is outside the radical. -/
theorem mk_empty_notMem_radical_of_functional [T2Space M]
    (Λ : Skein.SkeinModule (Manifold.Orientation.euclidean 3) ℂ A →ₗ[ℂ] ℂ)
    (hΛ : Λ (Skein.SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ A ∅) ≠ 0)
    {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j) :
    Skein.SkeinModule.mk o ℂ A ∅ ∉ radical o A := by
  have hdisj : Disjoint (range j)
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  refine notMem_radical_of_functional hj hinj ho hdisj Λ ?_
  rw [Skein.SkeinModule.unionRight_mk hj hinj ho hdisj, Skein.FramedLink.union_empty,
    Skein.FramedLink.map_empty]
  exact hΛ

/-- When `A ^ 4 = -1` or `A ^ 3 = -1`, and `M` has a smooth injective orientation-preserving
map into `ℝ³`, the class of the empty link is outside the radical. -/
theorem mk_empty_notMem_radical [T2Space M] (hA : (A : ℂ) ^ 4 = -1 ∨ (A : ℂ) ^ 3 = -1)
    {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j) :
    Skein.SkeinModule.mk o ℂ A ∅ ∉ radical o A := by
  rcases hA with hA | hA
  · refine mk_empty_notMem_radical_of_functional
      (Skein.SkeinModule.emptyIndicator (Manifold.Orientation.euclidean 3) ℂ A hA) ?_ hj hinj ho
    rw [Skein.SkeinModule.emptyIndicator_mk_empty]
    exact one_ne_zero
  · refine mk_empty_notMem_radical_of_functional
      (Skein.SkeinModule.augmentation (Manifold.Orientation.euclidean 3) ℂ A hA) ?_ hj hinj ho
    rw [Skein.SkeinModule.augmentation_mk_empty]
    exact one_ne_zero

/-- When `A ^ 4 = -1` and `M` has a smooth injective orientation-preserving map into `ℝ³`, the
coefficient of the empty link vanishes on the radical. -/
theorem emptyIndicator_eq_zero_of_mem_radical [T2Space M] (hA : (A : ℂ) ^ 4 = -1)
    {j : M → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff I (𝓡 3) ∞ j) (hinj : Injective j)
    (ho : o.Preserves (Manifold.Orientation.euclidean 3) j) {x : Skein.SkeinModule o ℂ A}
    (hx : x ∈ radical o A) : Skein.SkeinModule.emptyIndicator o ℂ A hA x = 0 := by
  have hdisj : Disjoint (range j)
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  have h0 := mem_radical_iff.mp hx j ∅ hj hinj ho hdisj
  have hcomp : (Skein.SkeinModule.emptyIndicator (Manifold.Orientation.euclidean 3) ℂ A hA).comp
      (Skein.SkeinModule.unionRight o (Manifold.Orientation.euclidean 3) ℂ A j ∅) =
      Skein.SkeinModule.emptyIndicator o ℂ A hA := by
    refine Skein.SkeinModule.hom_ext o ℂ A fun L => ?_
    rw [LinearMap.comp_apply, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
      Skein.FramedLink.union_empty, Skein.SkeinModule.emptyIndicator_mk,
      Skein.SkeinModule.emptyIndicator_mk, Skein.FramedLink.coe_map hj hinj ho L]
    simp only [image_eq_empty]
  rw [← hcomp, LinearMap.comp_apply, h0, map_zero]

/-! ### Surfaces without boundary and without marked points -/

section Closed

variable [FiniteDimensional ℝ E] {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] [T2Space S]

/-- Without marked points there are no relations around marked points. -/
theorem markedPointRelators_empty (o : Manifold.Orientation I S) (A : ℂˣ) (d : S → ℕ) :
    markedPointRelators (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))))
      A d = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨L, L', e, hp, -⟩
  exact hp

/-- On a surface without boundary there are no relations along boundary components. -/
theorem boundaryRelators_of_isEmpty [IsEmpty (I.boundary S)] (o : Manifold.Orientation I S)
    (P : Set S) (A : ℂˣ) (c : ConnectedComponents (I.boundary S) → ℕ) :
    boundaryRelators (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr ?_
  rintro x ⟨L, L', e, b, -⟩
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  exact isEmptyElim y

/-- For a surface without boundary and without marked points, the relations of the operator
space are the radical alone. -/
theorem relations_eq_radical [IsEmpty (I.boundary S)] (o : Manifold.Orientation I S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ) :
    relations (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A c d =
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A := by
  unfold relations
  rw [markedPointRelators_empty, boundaryRelators_of_isEmpty, union_empty, Submodule.span_empty,
    sup_bot_eq]

/-- The class of a framed link in the operator space is zero exactly when its class in the skein
module lies in the submodule of relations. -/
theorem OperatorSpace.mk_eq_zero_iff (o : Manifold.Orientation I S) (P : Set S) (A : ℂˣ)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    OperatorSpace.mk o P A c d L = 0 ↔
      Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A L ∈
        relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d :=
  Submodule.Quotient.mk_eq_zero
    (relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d)

/-- A smooth injective orientation-preserving map of the thickened surface `S × ℝ` into `ℝ³`
restricts to one of the thickened punctured surface. -/
theorem exists_embedding_punctured {o : Manifold.Orientation I S} (P : Set S)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j) :
    ∃ j' : punctured P × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j' ∧ Injective j' ∧
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
          (Manifold.Orientation.euclidean 3) j' := by
  have hι : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) :=
    contMDiff_subtype_val.prodMap contMDiff_id
  have hιo : (Skein.thickenedOrientation (o.restrictOpens (punctured P))).Preserves
      (o.prod Manifold3.realLine)
      (Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ)) :=
    Manifold.Orientation.Preserves.prodMap (o.restrictOpens_preserves (punctured P))
      (Manifold.Orientation.Preserves.id Manifold3.realLine)
      ((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero) mdifferentiable_id
  refine ⟨j ∘ Prod.map (Subtype.val : punctured P → S) (id : ℝ → ℝ), hj.comp hι,
    hinj.comp (Subtype.val_injective.prodMap injective_id), fun q => ?_⟩
  exact (ho _).comp (hιo q) ((hj _).mdifferentiableAt (by simp))
    ((hι q).mdifferentiableAt (by simp))

/-- **The operator space is not zero.**  Let `S` be a surface without boundary whose thickening
`S × ℝ` has a smooth injective orientation-preserving map into `ℝ³`, and let `A ^ 4 = -1` or
`A ^ 3 = -1`.  Then the class of the empty link in the operator space of `S` without marked
points is not zero. -/
theorem OperatorSpace.mk_empty_ne_zero [IsEmpty (I.boundary S)] {o : Manifold.Orientation I S}
    {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1 ∨ (A : ℂ) ^ 3 = -1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j) :
    OperatorSpace.mk o (∅ : Set S) A c d ∅ ≠ 0 := by
  obtain ⟨j', hj', hinj', ho'⟩ := exists_embedding_punctured (∅ : Set S) hj hinj ho
  rw [Ne, OperatorSpace.mk_eq_zero_iff, relations_eq_radical]
  exact mk_empty_notMem_radical hA hj' hinj' ho'

/-- At a parameter with `A ^ 4 = -1` the peripheral value of every even colour is `0`. -/
theorem peripheralValue_eq_zero_of_pow_four {K : Type*} [Field K] {A : K} (hA : A ^ 4 = -1)
    {c : ℕ} (hc : Even c) : peripheralValue A c = 0 := by
  obtain ⟨m, rfl⟩ := hc
  have hA0 : A ≠ 0 := by
    rintro rfl
    norm_num at hA
  have hinv : A⁻¹ ^ 2 = -A ^ 2 := by
    have h1 : A ^ 2 * A⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hA0, one_pow]
    have h2 : A ^ 2 * -A ^ 2 = 1 := by linear_combination -hA
    exact mul_left_cancel₀ (pow_ne_zero 2 hA0) (h1.trans h2.symm)
  have e1 : A ^ (2 * (m + m) + 2) = (A ^ 4) ^ m * A ^ 2 := by ring
  have e2 : A⁻¹ ^ (2 * (m + m) + 2) = ((A⁻¹ ^ 2) ^ 2) ^ m * A⁻¹ ^ 2 := by ring
  have e3 : (A⁻¹ ^ 2) ^ 2 = -1 := by rw [hinv]; linear_combination hA
  unfold peripheralValue
  rw [e1, e2, e3, hA, hinv]
  ring

/-- **The operator space of a marked surface is not zero.**  Let `A ^ 4 = -1`, and let the
colours of all marked points and of all boundary components have peripheral value `0`, as the
even colours do.  If the thickening `S × ℝ` has a smooth injective orientation-preserving map
into `ℝ³`, the class of the empty link in the operator space is not zero: the coefficient of the
empty link vanishes on the radical and on the relations around marked points and along the
boundary. -/
theorem OperatorSpace.mk_empty_ne_zero_of_peripheralValue_eq_zero
    {o : Manifold.Orientation I S} {P : Set S} {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1)
    (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
    (hc : ∀ b, peripheralValue (A : ℂ) (c b) = 0)
    (hd : ∀ p ∈ P, peripheralValue (A : ℂ) (d p) = 0)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j) :
    OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  obtain ⟨j', hj', hinj', ho'⟩ := exists_embedding_punctured P hj hinj ho
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  intro hmem
  have hle : relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d ≤
      LinearMap.ker (Skein.SkeinModule.emptyIndicator
        (Skein.thickenedOrientation (o.restrictOpens (punctured P))) ℂ A hA) := by
    unfold relations
    refine sup_le (fun x hx => emptyIndicator_eq_zero_of_mem_radical hA hj' hinj' ho' hx)
      (Submodule.span_le.mpr ?_)
    rintro x (⟨L, L', e, he0, -, -, -, -, hL', rfl⟩ | ⟨L, L', e, b, -, -, -, -, -, hL', rfl⟩)
    · have hne : (L' : Set (punctured P × ℝ)).Nonempty := by
        refine Set.image_nonempty.mp (?_ : (shadow L').Nonempty)
        rw [hL']
        exact ⟨(e 1, 0), Or.inr ⟨⟨1, by simp, rfl⟩, by simp⟩⟩
      change Skein.SkeinModule.emptyIndicator _ ℂ A hA _ = 0
      rw [map_sub, map_smul, hd _ he0, zero_smul, sub_zero,
        Skein.SkeinModule.emptyIndicator_mk_of_nonempty _ _ _ hA hne]
    · have hne : (L' : Set (punctured P × ℝ)).Nonempty := by
        refine Set.image_nonempty.mp (?_ : (shadow L').Nonempty)
        rw [hL']
        exact ⟨(e (1, 1), 0), Or.inr ⟨⟨(1, 1), by simp, rfl⟩, by simp⟩⟩
      change Skein.SkeinModule.emptyIndicator _ ℂ A hA _ = 0
      rw [map_sub, map_smul, hc b, zero_smul, sub_zero,
        Skein.SkeinModule.emptyIndicator_mk_of_nonempty _ _ _ hA hne]
  have h1 := hle hmem
  rw [LinearMap.mem_ker, Skein.SkeinModule.emptyIndicator_mk_empty] at h1
  exact one_ne_zero h1

end Closed

/-! ### The torus -/

/-- On the torus without marked points, the class of the empty link in the operator space is not
zero when `A⁴ = -1` or `A³ = -1`. -/
theorem OperatorSpace.mk_empty_ne_zero_torus {A : ℂˣ}
    (hA : (A : ℂ) ^ 4 = -1 ∨ (A : ℂ) ^ 3 = -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    OperatorSpace.mk Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d ∅ ≠ 0 :=
  OperatorSpace.mk_empty_ne_zero hA c d Skein.TorusChart.contMDiff_thickTorusEmbedding
    Skein.TorusChart.injective_thickTorusEmbedding Skein.TorusChart.preserves_thickTorusEmbedding

/-- The operator space of the torus without marked points is a non-trivial vector space when
`A⁴ = -1` or `A³ = -1`. -/
theorem OperatorSpace.nontrivial_torus {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1 ∨ (A : ℂ) ^ 3 = -1)
    (c : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d : Circle × Circle → ℕ) :
    Nontrivial (OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c d) :=
  ⟨⟨_, _, OperatorSpace.mk_empty_ne_zero_torus hA c d⟩⟩

/-! ### The plane with marked points -/

/-- On a real plane with any set of marked points of even colours, the class of the empty link
in the operator space is not zero when `A⁴ = -1`. -/
theorem OperatorSpace.mk_empty_ne_zero_plane {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) (P : Set V) {A : ℂˣ} (hA : (A : ℂ) ^ 4 = -1)
    (c : ConnectedComponents (𝓘(ℝ, V).boundary V) → ℕ) (d : V → ℕ)
    (hd : ∀ p ∈ P, Even (d p)) : OperatorSpace.mk o P A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_plane hV o
  refine OperatorSpace.mk_empty_ne_zero_of_peripheralValue_eq_zero hA c d (fun b => ?_)
    (fun p hp => peripheralValue_eq_zero_of_pow_four hA (hd p hp)) hj hinj ho
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  have he : 𝓘(ℝ, V).boundary V = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  exact absurd ((congrArg (fun s : Set V => (y : V) ∈ s) he).mp y.2) (notMem_empty _)

end QuantumRep
