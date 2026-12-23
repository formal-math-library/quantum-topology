/-
The operator space at the parameters with `A ^ 2 = A - 1`: every link is the identity operator.
-/
import Canon.Lemmas.QuantumRep.Radical
import Canon.Lemmas.QuantumRep.Induced
import Canon.Lemmas.QuantumRep.SixthRoot

/-!
# The operator space when `A ^ 2 = A - 1`

At a primitive sixth root of unity the Kauffman bracket of every framed link of `ℝ³` is `1`
(`Skein.SkeinModule.mk_eq_mk_empty_of_sq_eq_sub_one`).  Hence the difference of the class of a
framed link of an oriented manifold and the class of the empty link lies in `QuantumRep.radical`:
in the operator space of a coloured surface every framed link is the identity operator, and the
operator space is spanned by the class of the empty link.  A band parallel to a boundary
component or around a marked point is therefore the identity operator, and the relations give it
the scalar of the colour there: the identity operator is not zero when all these scalars are
`1`, and it is zero as soon as one of them is not.

## Main results

* `QuantumRep.mk_sub_mk_empty_mem_radical_of_sq_eq_sub_one`: the class of a framed link minus
  the class of the empty link lies in the radical.
* `QuantumRep.OperatorSpace.mk_eq_mk_empty_of_sq_eq_sub_one`: every framed link is the identity
  operator.
* `QuantumRep.OperatorSpace.span_mk_empty_of_sq_eq_sub_one`: the operator space is spanned by
  the class of the empty link.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_of_peripheralValue_eq_one`: when all colours have
  the scalar `1` and the thickened surface has a smooth injective orientation-preserving map
  into `ℝ³`, the class of the empty link is not zero.
* `QuantumRep.OperatorSpace.mk_empty_ne_zero_plane_of_sq_eq_sub_one`: in particular on a real
  plane with marked points whose colours are not `2` modulo `3`.
-/

open Set Function
open scoped Manifold ContDiff

namespace QuantumRep

section Radical

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {A : ℂˣ}
  [T2Space M]

/-- **Every link is the empty link modulo the radical when `A ^ 2 = A - 1`.**  In every
embedding into `ℝ³`, with any framed link added outside, both become framed links of `ℝ³`, which
all have the class of the empty link. -/
theorem mk_sub_mk_empty_mem_radical_of_sq_eq_sub_one (hA : (A : ℂ) ^ 2 = A - 1)
    (L : Skein.FramedLink I M) :
    Skein.SkeinModule.mk o ℂ A L - Skein.SkeinModule.mk o ℂ A ∅ ∈ radical o A := by
  rw [mem_radical_iff]
  intro j L' hj hinj ho hdisj
  rw [map_sub, Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
    Skein.SkeinModule.unionRight_mk hj hinj ho hdisj,
    Skein.SkeinModule.mk_eq_mk_empty_of_sq_eq_sub_one A hA ((L.map j).union L'),
    Skein.SkeinModule.mk_eq_mk_empty_of_sq_eq_sub_one A hA
      ((Skein.FramedLink.map j ∅).union L'), sub_self]

end Radical

namespace OperatorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S) {A : ℂˣ}
  (c : ConnectedComponents (I.boundary S) → ℕ) (d : S → ℕ)
  [T2Space S]

/-- **At `A ^ 2 = A - 1` every framed link is the identity operator**: its class in the operator
space of any coloured marked surface is the class of the empty link. -/
theorem mk_eq_mk_empty_of_sq_eq_sub_one (hA : (A : ℂ) ^ 2 = A - 1)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    mk o P A c d L = mk o P A c d ∅ :=
  (Submodule.Quotient.eq _).2
    (Submodule.mem_sup_left (mk_sub_mk_empty_mem_radical_of_sq_eq_sub_one hA L))

/-- At `A ^ 2 = A - 1` the operator space is spanned by the class of the empty link, the
identity operator. -/
theorem span_mk_empty_of_sq_eq_sub_one (hA : (A : ℂ) ^ 2 = A - 1) :
    Submodule.span ℂ {mk o P A c d ∅} = ⊤ := by
  rw [eq_top_iff, ← span_range_operatorSpace_mk o P A c d]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L, rfl⟩
  rw [mk_eq_mk_empty_of_sq_eq_sub_one o P c d hA L]
  exact Submodule.subset_span rfl

/-- At `A ^ 2 = A - 1` every element of the operator space is a multiple of the class of the
empty link. -/
theorem exists_eq_smul_mk_empty_of_sq_eq_sub_one (hA : (A : ℂ) ^ 2 = A - 1)
    (x : OperatorSpace o P A c d) : ∃ a : ℂ, x = a • mk o P A c d ∅ := by
  have hx : x ∈ Submodule.span ℂ {mk o P A c d ∅} := by
    rw [span_mk_empty_of_sq_eq_sub_one o P c d hA]
    exact Submodule.mem_top
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hx
  exact ⟨a, ha.symm⟩

variable {o P}

/-- **The operator space of a marked surface is not zero at `A ^ 2 = A - 1`** when the colours
of all marked points and of all boundary components have the scalar `1`, and the thickening
`S × ℝ` has a smooth injective orientation-preserving map `j` into `ℝ³`.  The functional sending
a framed link `L` to the Kauffman bracket `1` of `j(L)` vanishes on the radical and on the
relations around marked points and along the boundary, and not on the empty link. -/
theorem mk_empty_ne_zero_of_peripheralValue_eq_one (hA : (A : ℂ) ^ 2 = A - 1)
    (hc : ∀ b, peripheralValue (A : ℂ) (c b) = 1)
    (hd : ∀ p ∈ P, peripheralValue (A : ℂ) (d p) = 1)
    {j : S × ℝ → EuclideanSpace ℝ (Fin 3)} (hj : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j)
    (hinj : Injective j)
    (ho : (o.prod Manifold3.realLine).Preserves (Manifold.Orientation.euclidean 3) j) :
    mk o P A c d ∅ ≠ 0 := by
  obtain ⟨j', hj', hinj', ho'⟩ := exists_embedding_punctured P hj hinj ho
  have hdisj : Disjoint (range j')
      ((∅ : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
        Set (EuclideanSpace ℝ (Fin 3))) := by
    rw [Skein.FramedLink.coe_empty]
    exact disjoint_empty _
  have hA3 : (A : ℂ) ^ 3 = -1 := Skein.SkeinModule.pow_three_eq_neg_one_of_sq_eq_sub_one hA
  have hmk : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ),
      Skein.SkeinModule.augmentation (Manifold.Orientation.euclidean 3) ℂ A hA3
        (Skein.SkeinModule.unionRight (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
          (Manifold.Orientation.euclidean 3) ℂ A j' ∅
          (Skein.SkeinModule.mk (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
            ℂ A L)) = 1 := by
    intro L
    rw [Skein.SkeinModule.unionRight_mk hj' hinj' ho' hdisj,
      Skein.SkeinModule.mk_eq_mk_empty_of_sq_eq_sub_one A hA,
      Skein.SkeinModule.augmentation_mk_empty]
  rw [Ne, OperatorSpace.mk_eq_zero_iff]
  intro hmem
  have hle : relations (Skein.thickenedOrientation (o.restrictOpens (punctured P))) A c d ≤
      LinearMap.ker ((Skein.SkeinModule.augmentation (Manifold.Orientation.euclidean 3) ℂ A
        hA3).comp (Skein.SkeinModule.unionRight
          (Skein.thickenedOrientation (o.restrictOpens (punctured P)))
          (Manifold.Orientation.euclidean 3) ℂ A j' ∅)) := by
    unfold relations
    refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
    · rw [LinearMap.mem_ker, LinearMap.comp_apply,
        mem_radical_iff.mp hx j' ∅ hj' hinj' ho' hdisj, map_zero]
    rintro x (⟨L, L', e, he0, -, -, -, -, -, rfl⟩ | ⟨L, L', e, b, -, -, -, -, -, -, rfl⟩)
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_smul, map_sub,
        map_smul, hmk, hmk, hd _ he0, smul_eq_mul, mul_one, sub_self]
    · rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply, map_sub, map_smul, map_sub,
        map_smul, hmk, hmk, hc b, smul_eq_mul, mul_one, sub_self]
  have h1 := hle hmem
  rw [LinearMap.mem_ker, LinearMap.comp_apply, hmk] at h1
  exact one_ne_zero h1

/-- On a real plane with any set of marked points whose colours are not `2` modulo `3`, the
class of the empty link in the operator space is not zero when `A ^ 2 = A - 1`. -/
theorem mk_empty_ne_zero_plane_of_sq_eq_sub_one {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V = 2)
    (o : Manifold.Orientation 𝓘(ℝ, V) V) (P : Set V) {A : ℂˣ} (hA : (A : ℂ) ^ 2 = A - 1)
    (c : ConnectedComponents (𝓘(ℝ, V).boundary V) → ℕ) (d : V → ℕ)
    (hd : ∀ p ∈ P, d p % 3 ≠ 2) : mk o P A c d ∅ ≠ 0 := by
  obtain ⟨j, hj, hinj, ho⟩ := exists_embedding_thickened_plane hV o
  refine mk_empty_ne_zero_of_peripheralValue_eq_one c d hA (fun b => ?_)
    (fun p hp => peripheralValue_eq_one_of_sq_eq_sub_one hA (hd p hp)) hj hinj ho
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe b
  have he : 𝓘(ℝ, V).boundary V = ∅ := ModelWithCorners.Boundaryless.boundary_eq_empty
  exact absurd ((congrArg (fun s : Set V => (y : V) ∈ s) he).mp y.2) (notMem_empty _)

end OperatorSpace

end QuantumRep
