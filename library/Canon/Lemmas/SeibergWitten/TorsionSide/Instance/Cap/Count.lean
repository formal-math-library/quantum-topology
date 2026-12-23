/-
The series of a closed piece from weighted fields which give the counts of the structures.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.ClosedPush
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedRegular

/-!
# The series from weighted fields

Let finitely many weighted fields of one class be such that the count of every structure of the
class is the weight of those among them which lie in it.  Then the coefficient of the series of
the datum at the class is, up to the fixed sign, the total weight.  On a long neck the fields are
those of the tuples of monopoles of the pieces and the weights the products of their signs.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.Data.mapSeries_relClass_eq_mul_sum`: the coefficient.
* `SeibergWitten.TorsionSide.TorusManifold.Data.isMonopoleCount_of_representatives`: the count of
  a structure from a list of monopoles for another frame and form, as on a long neck.
* `SeibergWitten.TorsionSide.TorusManifold.Data.mapSeries_relClass_eq_of_eventually`: the
  coefficient from lists on a family of frames and forms.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module GroupRing

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold.Data

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H}
  [CompactSpace P.carrier] [ConnectedSpace P.carrier] (d : P.Data b)

open Classical in
/-- **The coefficient from weighted fields.**  The fields `v i` are of class `h`; at every field
`u` of class `h` with suitable form the count is the total weight of the `v i` homologous to `u`.
Then the coefficient at `h` is `ε` times the total weight. -/
theorem mapSeries_relClass_eq_mul_sum (hP : P.numEnds = 0) (m h : P.H) {sgn : d.Zero → ℤ}
    {ε : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (hfin : {z | d.relClass m z = h}.Finite) {Z : Type*} [Fintype Z] (v : Z → P.Field)
    (hv : ∀ i, IsEndField d.isFrame d.endField (v i)) (hvh : ∀ i, d.fieldClass m (v i) = h)
    (w : Z → ℤ)
    (hcount : ∀ u, IsEndField d.isFrame d.endField u → d.fieldClass m u = h →
      IsSuitable d.isFrame u 0 (d.form u) →
        IsMonopoleCount d.isFrame u (d.form u)
          (∑ i with SmoothEulerStructure.Homologous (𝓡 3) (v i) u, w i)) :
    mapSeries (d.relClass m) sgn h = ε * ∑ i, w i := by
  set S : Finset P.Field := hfin.toFinset.image d.zeroField ∪ Finset.univ.image v with hS
  have hSF : ∀ u ∈ S, IsEndField d.isFrame d.endField u ∧ d.fieldClass m u = h := by
    intro u hu
    rcases Finset.mem_union.1 hu with hu | hu <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hu
    · exact ⟨d.isEndField_zeroField z, hfin.mem_toFinset.1 hz⟩
    · exact ⟨hv z, hvh z⟩
  have hrefl : ∀ u ∈ S, SmoothEulerStructure.Homologous (𝓡 3) u u := fun u hu =>
    .of_isRelativeVectorField
      (isRelativeVectorField_of_contMDiff (hSF u hu).1.contMDiff (hSF u hu).1.ne_zero)
  obtain ⟨T, hTS, hT, hcov⟩ := exists_finset_representatives _ S hrefl fun h => h.symm
  have hdis : Pairwise fun i j : T => ¬ SmoothEulerStructure.Homologous (𝓡 3) i.1 j.1 :=
    fun i j hij => hT i.1 i.2 j.1 j.2 fun e => hij (Subtype.ext e)
  have hN : ∀ i : T, IsMonopoleCount d.isFrame i.1 (d.form i.1)
      (∑ j with SmoothEulerStructure.Homologous (𝓡 3) (v j) i.1, w j) := fun i => by
    obtain ⟨hi, hih⟩ := hSF _ (hTS i.2)
    exact hcount _ hi hih (d.isSuitable_form hP hi 0)
  have hmain := (finite_and_finsum_eq_sum_monopoleCount (A := {z : d.Zero | d.relClass m z = h})
    d.form_conjugate d.contMDiff_form_frame d.contMDiff_reference (fun i : T => i.1)
    (fun i => (hSF _ (hTS i.2)).1) hdis (fun p => ⟨fun hp => ?_, ?_⟩) hsgn hN).2
  · refine hmain.trans (congrArg (ε * ·) ?_)
    have hof : ∀ i, ∃ t : T, SmoothEulerStructure.Homologous (𝓡 3) (v i) t.1 := fun i => by
      obtain ⟨t, ht, hit⟩ := hcov (v i) (Finset.mem_union_right _
        (Finset.mem_image_of_mem v (Finset.mem_univ i)))
      exact ⟨⟨t, ht⟩, hit⟩
    choose f hf using hof
    have hfib : ∀ (t : T) (i : Z), SmoothEulerStructure.Homologous (𝓡 3) (v i) t.1 ↔ f i = t :=
      fun t i => ⟨fun hit => by_contra fun hne => hdis hne ((hf i).symm.trans hit),
        fun e => e ▸ hf i⟩
    simp only [hfib]
    exact Finset.sum_fiberwise _ f w
  · obtain ⟨g, hg, hg1, hgc, -⟩ :=
      (endZero_mk_eq_iff (Quot.out (Quot.mk _ p : d.Zero)) p).1 (Quot.out_eq _)
    obtain ⟨t, ht, hzt⟩ := hcov _ (Finset.mem_union_left _
      (Finset.mem_image_of_mem d.zeroField (hfin.mem_toFinset.2 hp)))
    exact ⟨⟨t, ht⟩, (homologous_of_conjugation d.isFrame
      (d.isEndField_zeroField _).contMDiff (d.isEndField_zeroField _).ne_zero
      p.2.1.contMDiff p.2.1.ne_zero hg.continuous hg1 hgc).trans hzt⟩
  · rintro ⟨i, hi⟩
    show d.relClass m _ = h
    rw [relClass_mk, ← (hSF _ (hTS i.2)).2]
    exact fieldClass_eq_of_homologous d d m p.2.1 (hSF _ (hTS i.2)).1 hi

/-- **The count of a structure from a list.**  For a positive frame, a homologous field and a
form off the wall, in the chamber of the periods for first Betti number one, let a finite list of
monopoles with injective linearisations meet every gauge class once.  Then the count of the datum
is the sum of their signs. -/
theorem isMonopoleCount_of_representatives (hP : P.numEnds = 0) {u u' : P.Field}
    (hu : IsEndField d.isFrame d.endField u)
    (hu' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      (fun x => (⟨x, u' x⟩ : TangentBundle (𝓡 3) P.carrier)) ∧ ∀ x, u' x ≠ 0)
    (huu' : SmoothEulerStructure.Homologous (𝓡 3) u u')
    (hs : IsSuitable d.isFrame u 0 (d.form u)) {e' : Fin 3 → P.Field}
    {he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ}
    (ho' : ∀ x, ((he'.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {η' : P.TwoForm} (hη' : ∀ k, η' ∈ restrictedPerturbations he' u' k)
    (hch : n = 1 → ∀ t : SingularHomology.integralH1 P.carrier,
      0 < ∑ j, (b.coord j (P.classMap t) : ℝ) * d.periods j →
        η' ∈ IsChamberInvariant.positiveChamber P.orientation he' u' 0 t)
    {Z : Type*} [Fintype Z] (r : Z → Configuration he') (hr : ∀ z, IsMonopole he' u' η' (r z))
    (hinj : ∀ z, Function.Injective
      (linearization he' u' (fun x => ((r z).1 x).1.1) (fun x => ((r z).1 x).1.2)))
    (hcov : ∀ c, IsMonopole he' u' η' c → ∃! z, GaugeEquivalent he' u' c (r z)) :
    IsMonopoleCount d.isFrame u (d.form u) (∑ z, monopoleSign he' u' (r z)) := by
  obtain ⟨hs', hn'⟩ := isSuitable_and_isMonopoleCount_of_representatives finrank_euclideanSpace_fin
    hu' hη' r hr hinj hcov
  rw [finsum_eq_sum_of_fintype] at hn'
  obtain ⟨N, hN, hN'⟩ := d.exists_count_eq_of_suitable hP hu ho' huu' hs (hs' 0) hch
  exact (hN _).2 ((hN' _).1 hn')

open Classical in
/-- **The coefficient from lists on long necks.**  Every structure of class `h` has a field in `A`.
For each of these and all large `a` the form `η a` is off the wall, in the chamber of the periods
for first Betti number one, and its monopoles up to gauge are listed by the `v i` homologous to
the field, with injective linearisations and signs `σ` times the weights.  Then the coefficient at
`h` is `ε σ` times the total weight. -/
theorem mapSeries_relClass_eq_of_eventually (hP : P.numEnds = 0) (m h : P.H) {sgn : d.Zero → ℤ}
    {ε σ : ℤ}
    (hsgn : ∀ (p : EndSolution d.isFrame d.endField d.form d.reference)
      (c : Configuration d.isFrame),
      (∀ᵐ x ∂frameVolume d.frame,
        c.1 x = (p.1.2 x, fun i => frameDeriv d.frame i p.1.2 x)) →
        sgn (Quot.mk _ p) = ε * monopoleSign d.isFrame p.1.1 c)
    (hfin : {z | d.relClass m z = h}.Finite) {Z : Type*} [Fintype Z] (v : Z → P.Field)
    (hv : ∀ i, IsEndField d.isFrame d.endField (v i)) (hvh : ∀ i, d.fieldClass m (v i) = h)
    (w : Z → ℤ) {α : Type*} {l : Filter α} [l.NeBot] {e : α → Fin 3 → P.Field}
    {he : ∀ a, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e a) univ}
    (ho : ∀ a x, (((he a).toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {η : α → P.TwoForm} (A : Set P.Field)
    (hrep : ∀ u, IsEndField d.isFrame d.endField u → d.fieldClass m u = h →
      ∃ u' ∈ A, IsEndField d.isFrame d.endField u' ∧
        SmoothEulerStructure.Homologous (𝓡 3) u u')
    (hform : ∀ u ∈ A, IsEndField d.isFrame d.endField u → ∀ᶠ a in l,
      (∀ k, η a ∈ restrictedPerturbations (he a) u k) ∧
        (n = 1 → ∀ t : SingularHomology.integralH1 P.carrier,
          0 < ∑ j, (b.coord j (P.classMap t) : ℝ) * d.periods j →
            η a ∈ IsChamberInvariant.positiveChamber P.orientation (he a) u 0 t))
    (hlist : ∀ u ∈ A, IsEndField d.isFrame d.endField u → d.fieldClass m u = h → ∀ᶠ a in l,
      ∃ r : {i // SmoothEulerStructure.Homologous (𝓡 3) (v i) u} → Configuration (he a),
        (∀ i, IsMonopole (he a) u (η a) (r i) ∧
          Function.Injective (linearization (he a) u (fun x => ((r i).1 x).1.1)
            (fun x => ((r i).1 x).1.2)) ∧
          monopoleSign (he a) u (r i) = σ * w i.1) ∧
        ∀ c, IsMonopole (he a) u (η a) c → ∃! i, GaugeEquivalent (he a) u c (r i)) :
    mapSeries (d.relClass m) sgn h = ε * σ * ∑ i, w i := by
  rw [mul_assoc, Finset.mul_sum]
  refine d.mapSeries_relClass_eq_mul_sum hP m h hsgn hfin v hv hvh (fun i => σ * w i)
    fun u hu huh hs => ?_
  obtain ⟨u', hu'A, hu', huu'⟩ := hrep u hu huh
  have hu'h : d.fieldClass m u' = h := (fieldClass_eq_of_homologous d d m hu' hu huu'.symm).trans huh
  obtain ⟨a, ⟨hη, hch⟩, r, hr, hcov⟩ :=
    ((hform u' hu'A hu').and (hlist u' hu'A hu' hu'h)).exists
  have hmain := d.isMonopoleCount_of_representatives hP hu ⟨hu'.contMDiff, hu'.ne_zero⟩ huu' hs
    (ho a) hη hch r (fun i => (hr i).1) (fun i => (hr i).2.1) hcov
  rw [Finset.sum_congr rfl fun i _ => (hr i).2.2] at hmain
  rwa [Finset.sum_subtype (p := fun i => SmoothEulerStructure.Homologous (𝓡 3) (v i) u') _
    (fun i => ?_) fun i => σ * w i]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => h.trans huu', fun h => h.trans huu'.symm⟩

end SeibergWitten.TorsionSide.TorusManifold.Data

end
