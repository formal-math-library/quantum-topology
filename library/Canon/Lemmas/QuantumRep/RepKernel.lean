/-
When a mapping class of an unmarked surface without boundary acts trivially on the operator
space.
-/
import Canon.Lemmas.QuantumRep.Homomorphism
import Canon.Lemmas.QuantumRep.Radical

/-!
# The kernel of the quantum representation of an unmarked closed surface

For a surface without boundary and without marked points the relations of the operator space are
the radical alone.  So the class of a diffeomorphism `f` acts as the identity exactly when `f × id`
moves every skein by a skein of the radical.

## Main results

* `QuantumRep.rep_mk_eq_one_iff`: the criterion.
* `QuantumRep.rep_mk_eq_one_of_map_eq`, `QuantumRep.rep_mk_ne_one_of_notMem_radical`: its two
  halves in the form in which they are applied.
-/

open scoped Manifold ContDiff

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  [T2Space S]
  {o : Manifold.Orientation I S} {A : ℂˣ}
  {c : ConnectedComponents (I.boundary S) → ℕ} {d : S → ℕ}

/-- The class of a diffeomorphism of an unmarked surface without boundary acts as the identity on
the operator space exactly when the difference of every skein and its image under `f × id` lies
in the radical. -/
theorem rep_mk_eq_one_iff [IsEmpty (I.boundary S)]
    (f : Surface.diffeoGroup o (∅ : Set S)) :
    rep o ∅ A c d (QuotientGroup.mk f) = 1 ↔
      ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured ∅)))
          (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A
          (thickenedHomeo (f : S ≃ₜ S) f.2.2) x - x ∈
        radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A := by
  have hval : ∀ L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ),
      ∃ L', rep o ∅ A c d (QuotientGroup.mk f) (preservesColours_empty d _)
          (OperatorSpace.mk o ∅ A c d L) =
          OperatorSpace.mk o ∅ A c d L' ∧
        Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured ∅)))
            (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A
            (thickenedHomeo (f : S ≃ₜ S) f.2.2) (Skein.SkeinModule.mk _ ℂ A L) =
          Skein.SkeinModule.mk _ ℂ A L' := fun L => by
    obtain ⟨L', hL'⟩ := exists_shadow_eq_image f.2 L
    exact ⟨L', rep_mk_of_shadow (preservesColours_empty d _) f rfl hL', skeinMap_mk f.2 A hL'⟩
  constructor
  · intro hone x
    have hle : Submodule.span ℂ (Set.range (Skein.SkeinModule.mk
          (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A)) ≤
        (radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A).comap
          (Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured ∅)))
            (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A
            (thickenedHomeo (f : S ≃ₜ S) f.2.2) - LinearMap.id) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨L, rfl⟩
      obtain ⟨L', h, hmap⟩ := hval L
      rw [hone] at h
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.sub_apply, LinearMap.id_apply, hmap,
        ← relations_eq_radical o A c d]
      exact (Submodule.Quotient.eq _).1 h.symm
    exact hle (Skein.SkeinModule.span_range_mk
      (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) ℂ A ▸
        Submodule.mem_top)
  · intro hrad
    refine LinearEquiv.toLinearMap_injective
      (LinearMap.ext_on (span_range_operatorSpace_mk o ∅ A c d) ?_)
    rintro _ ⟨L, rfl⟩
    obtain ⟨L', h, hmap⟩ := hval L
    refine h.trans ?_
    have hL := hrad (Skein.SkeinModule.mk _ ℂ A L)
    rw [hmap, ← relations_eq_radical o A c d] at hL
    exact (Submodule.Quotient.eq _).2 hL

/-- A diffeomorphism fixing the skein module acts as the identity on the operator space. -/
theorem rep_mk_eq_one_of_map_eq [IsEmpty (I.boundary S)]
    (f : Surface.diffeoGroup o (∅ : Set S))
    (h : ∀ x, Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured ∅)))
      (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A
      (thickenedHomeo (f : S ≃ₜ S) f.2.2) x = x) :
    rep o ∅ A c d (QuotientGroup.mk f) = 1 :=
  (rep_mk_eq_one_iff f).2 fun x => by rw [h x, sub_self]; exact zero_mem _

/-- A diffeomorphism moving some skein out of the radical does not act as the identity on the
operator space. -/
theorem rep_mk_ne_one_of_notMem_radical [IsEmpty (I.boundary S)]
    (f : Surface.diffeoGroup o (∅ : Set S))
    {x : Skein.SkeinModule (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S))))
      ℂ A}
    (h : Skein.SkeinModule.map (Skein.thickenedOrientation (o.restrictOpens (punctured ∅)))
        (Skein.thickenedOrientation (o.restrictOpens (punctured ∅))) ℂ A
        (thickenedHomeo (f : S ≃ₜ S) f.2.2) x - x ∉
      radical (Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))) A) :
    rep o ∅ A c d (QuotientGroup.mk f) ≠ 1 :=
  fun hone => h ((rep_mk_eq_one_iff f).1 hone x)

end QuantumRep
