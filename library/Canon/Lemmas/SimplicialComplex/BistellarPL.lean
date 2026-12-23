/-
Bistellar moves keep the piecewise linear homeomorphism type.
-/
import Canon.Topology.PiecewiseLinear.Bistellar
import Canon.Lemmas.SimplicialComplex.PLEquivComposition
import Canon.Lemmas.SimplicialComplex.StellarPoint
import Canon.Lemmas.SimplicialComplex.OnFinsupp

/-!
# Bistellar moves and piecewise linear homeomorphisms

The bistellar move along `(A, B)` replaces the star of `A` by that of `B`. Starring `A` in the
old complex and `B` in the new one at their barycentres gives one abstract complex, so the two
polyhedra are piecewise linearly homeomorphic.

## Main results

* `PreAbstractSimplicialComplex.nonempty_plEquiv_of_injOn`: relabellings.
* `PreAbstractSimplicialComplex.bijOn_stellarSubdivision`: starring as a linear map.
* `PreAbstractSimplicialComplex.IsBistellarPair.nonempty_plEquiv`: bistellar moves.
* `PreAbstractSimplicialComplex.BistellarEquivalent.nonempty_plEquiv`: chains of both.
-/

open Finset Geometry Geometry.SimplicialComplex

noncomputable section

namespace PreAbstractSimplicialComplex

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]

/-- The standard realisation of a finite complex has finitely many faces. -/
theorem finite_faces_realisation {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite) :
    (onFinsupp (𝕜 := ℝ) P).faces.Finite :=
  hP.image _

/-- A complex whose faces are the images of those of a finite abstract complex under a map that is
one-to-one on the vertices is piecewise linearly homeomorphic to the standard realisation. -/
theorem nonempty_plEquiv_of_image {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite) (φ : ι → E)
    (K : SimplicialComplex ℝ E) (hinj : Set.InjOn φ {i | {i} ∈ P.faces})
    (hK : K.faces = (fun s => s.image φ) '' P.faces) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) K) :=
  ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation hP) (hK ▸ hP.image _) _
    (bijOn_linearCombination_space P φ K hinj hK)⟩

/-- Relabelling the vertices of a finite complex by a map that is one-to-one on them gives a
piecewise linearly homeomorphic realisation. -/
theorem nonempty_plEquiv_of_injOn {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite)
    {Q : PreAbstractSimplicialComplex κ} {f : ι → κ} (hf : Set.InjOn f {i | {i} ∈ P.faces})
    (hQ : Q.faces = (fun s => s.image f) '' P.faces) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) := by
  refine nonempty_plEquiv_of_image hP (fun i => Finsupp.single (f i) 1) _ ?_ ?_
  · exact fun i hi j hj h => hf hi hj (Finsupp.single_left_injective one_ne_zero h)
  · show (fun s : Finset κ => s.image _) '' Q.faces = _
    rw [hQ, Set.image_image]
    simp only [Finset.image_image, Function.comp_def]

/-- The flip of a finite complex is finite. -/
theorem finite_faces_bistellarFlip {P : PreAbstractSimplicialComplex ι} (hP : P.faces.Finite)
    (A B : Finset ι) : (P.bistellarFlip A B).faces.Finite :=
  (hP.sep _).union (Set.Finite.subset (A ∪ B).powerset.finite_toSet
    fun _ ht => Finset.mem_powerset.2 ht.2.1)

/-- Starring a face at its barycentre: the stellar subdivision, in the names with one new
vertex, is carried onto the polyhedron of the complex by the linear map that keeps the old
vertices and sends the new one to the barycentre. -/
theorem bijOn_stellarSubdivision {P : PreAbstractSimplicialComplex ι}
    {A : Finset ι} (hA : A ∈ P.faces) :
    Set.BijOn (Finsupp.linearCombination ℝ fun o : Option ι =>
        o.elim (∑ i ∈ A, (A.card : ℝ)⁻¹ • Finsupp.single i (1 : ℝ)) (Finsupp.single · 1))
      (onFinsupp (𝕜 := ℝ) ((P.map some).stellarSubdivision (A.image some) none)).space
      (onFinsupp (𝕜 := ℝ) P).space := by
  classical
  let K := onFinsupp (𝕜 := ℝ) P
  let e : ι → ι →₀ ℝ := fun i => Finsupp.single i 1
  have he : Function.Injective e := Finsupp.single_left_injective one_ne_zero
  have hne : A.Nonempty := (P.isRelLowerSet_faces hA).1
  let l : (ι →₀ ℝ) →₀ ℝ := Finsupp.indicator (A.image e) fun _ _ => (A.card : ℝ)⁻¹
  have hcard : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hne.card_pos.ne'
  have hls : l.support = A.image e := by
    ext v
    by_cases hv : v ∈ A.image e
    · simp only [l, Finsupp.mem_support_iff, Finsupp.indicator_of_mem hv]
      simp [hv, hcard]
    · simp only [l, Finsupp.mem_support_iff, Finsupp.indicator_of_notMem hv]
      simp [hv]
  have hl : l ∈ weights K.faces := by
    refine ⟨hls ▸ Set.mem_image_of_mem _ hA, fun v => ?_, ?_⟩
    · by_cases hv : v ∈ A.image e
      · rw [Finsupp.indicator_of_mem hv]; positivity
      · rw [Finsupp.indicator_of_notMem hv]
    · rw [Finsupp.linearCombination_apply,
        Finsupp.sum_of_support_subset _ hls.le _ (by simp),
        Finset.sum_congr rfl fun v hv => by rw [Finsupp.indicator_of_mem hv]]
      simp [Finset.card_image_of_injective _ he, hcard]
  let φ : Option ι → ι →₀ ℝ := fun o => o.elim (Finsupp.linearCombination ℝ id l) e
  set M := (P.map some).stellarSubdivision (A.image some) none with hM
  have himg : ∀ t : Finset ι, (t.image some).image φ = t.image e := fun t => by
    rw [Finset.image_image]; rfl
  have hface : ∀ t : Finset ι, t.image e ∈ K.faces ↔ t ∈ P.faces := fun t =>
    (Finset.image_injective he).mem_set_image
  have hPs : ∀ t : Finset ι, t.image some ∈ (P.map some).faces ↔ t ∈ P.faces := fun t =>
    (Finset.image_injective (Option.some_injective ι)).mem_set_image
  have hsub : ∀ t : Finset ι, A.image some ⊆ t.image some ↔ A ⊆ t := fun t =>
    Finset.image_subset_image_iff (Option.some_injective ι)
  have hfaces : (K.starring hl).faces = (fun s => s.image φ) '' M.faces := by
    refine Set.ext fun s => ⟨?_, ?_⟩
    · rintro (⟨hs, hls'⟩ | ⟨u, ⟨hlu, hu⟩, rfl⟩)
      · obtain ⟨t, ht, rfl⟩ : ∃ t ∈ P.faces, t.image e = s := hs
        rw [hls, Finset.image_subset_image_iff he] at hls'
        exact ⟨t.image some, Or.inl ⟨(hPs t).2 ht, mt (hsub t).1 hls'⟩, himg t⟩
      · obtain ⟨w, hw, hwu⟩ : ∃ w ∈ P.faces, w.image e = u ∪ l.support := hu
        obtain ⟨v, hvw, rfl⟩ : ∃ v ⊆ w, v.image e = u :=
          Finset.subset_image_iff.1 (hwu ▸ subset_union_left)
        rw [hls, Finset.image_subset_image_iff he] at hlu
        refine ⟨insert none (v.image some), Or.inr ⟨v.image some, ⟨?_, mt (hsub v).1 hlu⟩, rfl⟩, ?_⟩
        · rw [← Finset.image_union, hPs, ← hface, Finset.image_union, union_comm, ← hls, ← hwu,
            hface]
          exact hw
        · show (insert none (v.image some)).image φ = insert _ (v.image e)
          rw [Finset.image_insert, himg]
          rfl
    · rintro ⟨_, ⟨hs, hAs⟩ | ⟨u, ⟨hu, hAu⟩, rfl⟩, rfl⟩
      · obtain ⟨t, ht, rfl⟩ := hs
        change A.image some ⊆ t.image some → False at hAs
        refine Or.inl ⟨?_, ?_⟩
        · show (t.image some).image φ ∈ K.faces
          rw [himg]
          exact (hface t).2 ht
        · show ¬ _ ⊆ (t.image some).image φ
          rw [hls, himg, Finset.image_subset_image_iff he]
          exact mt (hsub t).2 hAs
      · obtain ⟨w, hw, hwu⟩ := hu
        obtain ⟨v, hvw, rfl⟩ : ∃ v ⊆ w, v.image some = u :=
          Finset.subset_image_iff.1 (subset_union_right.trans hwu.symm.subset)
        refine Or.inr ⟨v.image e, ⟨?_, ?_⟩, ?_⟩
        · rw [hls, Finset.image_subset_image_iff he]
          exact mt (hsub v).2 hAu
        · rw [hls, union_comm, ← Finset.image_union, hface, ← hPs, Finset.image_union, ← hwu]
          exact (hPs w).2 hw
        · show insert _ (v.image e) = (insert none (v.image some)).image φ
          rw [Finset.image_insert, himg]
          rfl
  have hvert : ∀ i : ι, {some i} ∈ M.faces → {e i} ∈ K.faces ∧ ¬ l.support ⊆ {e i} := by
    rintro i (⟨⟨t, ht, hti⟩, hA'⟩ | ⟨u, -, hu⟩)
    · obtain rfl : t = {i} := by
        apply Finset.image_injective (Option.some_injective ι)
        simpa using hti
      refine ⟨by simpa using (hface {i}).2 ht, ?_⟩
      rw [hls, ← Finset.image_singleton e i, Finset.image_subset_image_iff he, ← hsub]
      simpa using hA'
    · exact absurd (hu ▸ mem_insert_self none u) (by simp)
  have hinj : Set.InjOn φ {o | {o} ∈ M.faces} := by
    rintro (_ | i) hi (_ | j) hj h
    · rfl
    · obtain ⟨h1, h2⟩ := hvert j hj
      exact (h2 (K.support_subset_of_value_mem hl h1 (mem_singleton.2 h))).elim
    · obtain ⟨h1, h2⟩ := hvert i hi
      exact (h2 (K.support_subset_of_value_mem hl h1 (mem_singleton.2 h.symm))).elim
    · exact congrArg some (he h)
  have hφ : φ = fun o : Option ι =>
      o.elim (∑ i ∈ A, (A.card : ℝ)⁻¹ • Finsupp.single i (1 : ℝ)) (Finsupp.single · 1) := by
    funext o
    cases o with
    | none =>
      show Finsupp.linearCombination ℝ id l = _
      rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _ hls.le _ (by simp),
        Finset.sum_image he.injOn]
      exact Finset.sum_congr rfl fun i hi => by
        rw [Finsupp.indicator_of_mem (Finset.mem_image_of_mem _ hi)]; rfl
    | some i => rfl
  have h := bijOn_linearCombination_space M φ (K.starring hl) hinj hfaces
  rwa [K.space_starring hl, hφ] at h

/-- The stellar subdivision of a finite complex is finite. -/
theorem finite_faces_stellarSubdivision {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) (A : Finset ι) :
    ((P.map some).stellarSubdivision (A.image some) none).faces.Finite := by
  classical
  refine ((hP.image (fun t => t.image some)).subset fun s hs => hs.1).union
    ((Set.Finite.subset ((hP.image (fun t => t.image some)).biUnion
      fun s _ => s.powerset.finite_toSet) ?_).image _)
  rintro u ⟨hu, -⟩
  exact Set.mem_biUnion hu (mem_powerset.2 subset_union_right)

/-- Starring a face at its barycentre gives, in the names with one new vertex, the stellar
subdivision, which is thus piecewise linearly homeomorphic to the complex. -/
theorem nonempty_plEquiv_stellarSubdivision {P : PreAbstractSimplicialComplex ι}
    (hP : P.faces.Finite) {A : Finset ι} (hA : A ∈ P.faces) :
    Nonempty (PLEquiv
      (onFinsupp (𝕜 := ℝ) ((P.map some).stellarSubdivision (A.image some) none))
      (onFinsupp (𝕜 := ℝ) P)) :=
  ⟨PLEquiv.ofLinearBijOn (finite_faces_realisation (finite_faces_stellarSubdivision hP A))
    (finite_faces_realisation hP) _ (bijOn_stellarSubdivision hA)⟩

/-- The two starrings of the sides of a bistellar move are the same complex. -/
theorem IsBistellarPair.stellarSubdivision_eq {P : PreAbstractSimplicialComplex ι}
    {A B : Finset ι} (h : P.IsBistellarPair A B) :
    (P.map some).stellarSubdivision (A.image some) none =
      ((P.bistellarFlip A B).map some).stellarSubdivision (B.image some) none := by
  classical
  obtain ⟨hA, hB, hAB, hBP, hlk⟩ := h
  have hAne : A.Nonempty := (P.isRelLowerSet_faces hA).1
  have hPs : ∀ (R : PreAbstractSimplicialComplex ι) (t : Finset ι),
      t.image some ∈ (R.map some).faces ↔ t ∈ R.faces := fun R t =>
    (Finset.image_injective (Option.some_injective ι)).mem_set_image
  have hsub : ∀ s t : Finset ι, s.image some ⊆ t.image some ↔ s ⊆ t := fun s t =>
    Finset.image_subset_image_iff (Option.some_injective ι)
  have hBsub : ∀ t ∈ P.faces, ¬ B ⊆ t := fun t ht hBt =>
    hBP ((P.isRelLowerSet_faces ht).2 hBt hB)
  -- a set containing neither side spans a face with `A` exactly when it lies in `A ∪ B`
  have hstar : ∀ u : Finset ι, (A ∪ u ∈ P.faces ↔ u ⊆ A ∪ B ∧ ¬ B ⊆ u) := by
    intro u
    rcases (u \ A).eq_empty_or_nonempty with hu | hu
    · have hu' : u ⊆ A := sdiff_eq_empty_iff_subset.1 hu
      rw [union_eq_left.2 hu']
      exact iff_of_true hA ⟨hu'.trans subset_union_left, fun hBu => hB.ne_empty
        ((disjoint_self_iff_empty B).1 (hAB.mono_left (hBu.trans hu')))⟩
    · have h1 := hlk (u \ A) hu disjoint_sdiff
      rw [union_sdiff_self_eq_union] at h1
      rw [h1]
      refine ⟨fun hss => ⟨?_, fun hBu => hss.2 fun x hx => mem_sdiff.2
        ⟨hBu hx, disjoint_right.1 hAB hx⟩⟩, fun ⟨h2, h3⟩ => ⟨sdiff_le_iff.2 h2, fun hsub' =>
        h3 (hsub'.trans sdiff_subset)⟩⟩
      exact sdiff_le_iff.1 hss.1
  have hflip : ∀ u : Finset ι, B ∪ u ∈ (P.bistellarFlip A B).faces ↔ u ⊆ A ∪ B ∧ ¬ A ⊆ u := by
    intro u
    constructor
    · rintro (⟨hu, -⟩ | ⟨-, hu, hAu⟩)
      · exact absurd subset_union_left (hBsub _ hu)
      · exact ⟨subset_union_right.trans hu, fun h => hAu (h.trans subset_union_right)⟩
    · rintro ⟨hu, hAu⟩
      refine Or.inr ⟨hB.mono subset_union_left, union_subset subset_union_right hu,
        fun hAu' => hAu fun x hx => ?_⟩
      exact (mem_union.1 (hAu' hx)).resolve_left (disjoint_left.1 hAB hx)
  have hold : ∀ t : Finset ι, (t ∈ P.faces ∧ ¬ A ⊆ t) ↔
      (t ∈ (P.bistellarFlip A B).faces ∧ ¬ B ⊆ t) := by
    intro t
    constructor
    · rintro ⟨ht, hAt⟩
      exact ⟨Or.inl ⟨ht, hAt⟩, hBsub t ht⟩
    · rintro ⟨⟨ht, hAt⟩ | ⟨hne, ht, hAt⟩, hBt⟩
      · exact ⟨ht, hAt⟩
      · exact ⟨(P.isRelLowerSet_faces ((hstar t).2 ⟨ht, hBt⟩)).2 subset_union_right hne, hAt⟩
  refine PreAbstractSimplicialComplex.ext (Set.ext fun s => ?_)
  constructor
  · rintro (⟨⟨t, ht, rfl⟩, hAs⟩ | ⟨u, ⟨hu, hAu⟩, rfl⟩)
    · obtain ⟨h1, h2⟩ := (hold t).1 ⟨ht, mt (hsub A t).2 hAs⟩
      exact Or.inl ⟨(hPs _ t).2 h1, mt (hsub B t).1 h2⟩
    · obtain ⟨w, hw, hwu⟩ := hu
      obtain ⟨v, -, rfl⟩ : ∃ v ⊆ w, v.image some = u :=
        Finset.subset_image_iff.1 (subset_union_right.trans hwu.symm.subset)
      rw [← Finset.image_union] at hwu
      obtain rfl := Finset.image_injective (Option.some_injective ι) hwu
      obtain ⟨h1, h2⟩ := (hstar v).1 hw
      refine Or.inr ⟨v.image some, ⟨?_, mt (hsub B v).1 h2⟩, rfl⟩
      rw [← Finset.image_union, hPs, hflip]
      exact ⟨h1, mt (hsub A v).2 hAu⟩
  · rintro (⟨⟨t, ht, rfl⟩, hBs⟩ | ⟨u, ⟨hu, hBu⟩, rfl⟩)
    · obtain ⟨h1, h2⟩ := (hold t).2 ⟨ht, mt (hsub B t).2 hBs⟩
      exact Or.inl ⟨(hPs _ t).2 h1, mt (hsub A t).1 h2⟩
    · obtain ⟨w, hw, hwu⟩ := hu
      obtain ⟨v, -, rfl⟩ : ∃ v ⊆ w, v.image some = u :=
        Finset.subset_image_iff.1 (subset_union_right.trans hwu.symm.subset)
      rw [← Finset.image_union] at hwu
      obtain rfl := Finset.image_injective (Option.some_injective ι) hwu
      obtain ⟨h1, h2⟩ := (hflip v).1 hw
      refine Or.inr ⟨v.image some, ⟨?_, mt (hsub A v).1 h2⟩, rfl⟩
      rw [← Finset.image_union, hPs, hstar]
      exact ⟨h1, mt (hsub B v).2 hBu⟩

/-- The other side of a bistellar pair is a face of the new complex. -/
theorem IsBistellarPair.mem_bistellarFlip {P : PreAbstractSimplicialComplex ι} {A B : Finset ι}
    (h : P.IsBistellarPair A B) : B ∈ (P.bistellarFlip A B).faces :=
  Or.inr ⟨h.2.1, subset_union_right, fun hAB => (P.isRelLowerSet_faces h.1).1.ne_empty
    ((disjoint_self_iff_empty A).1 (h.2.2.1.mono_right hAB))⟩

/-- **A bistellar move keeps the piecewise linear homeomorphism type.** -/
theorem IsBistellarPair.nonempty_plEquiv {P : PreAbstractSimplicialComplex ι} {A B : Finset ι}
    (hP : P.faces.Finite) (h : P.IsBistellarPair A B) :
    Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) (P.bistellarFlip A B))) := by
  obtain ⟨e₁⟩ := nonempty_plEquiv_stellarSubdivision hP h.1
  obtain ⟨e₂⟩ :=
    nonempty_plEquiv_stellarSubdivision (finite_faces_bistellarFlip hP A B) h.mem_bistellarFlip
  rw [← h.stellarSubdivision_eq] at e₂
  exact ⟨e₁.symm.trans e₂⟩

/-- **Bistellarly equivalent complexes have piecewise linearly homeomorphic realisations.** -/
theorem BistellarEquivalent.nonempty_plEquiv [Infinite ι] {P Q : PreAbstractSimplicialComplex ι}
    (h : BistellarEquivalent P Q) :
    Q.faces.Finite ∧ Nonempty (PLEquiv (onFinsupp (𝕜 := ℝ) P) (onFinsupp (𝕜 := ℝ) Q)) := by
  obtain ⟨hP, h⟩ := h
  induction h with
  | refl =>
    exact ⟨hP, nonempty_plEquiv_of_injOn hP (f := id) (Set.injOn_id _) (by simp)⟩
  | @tail R _ _ hstep ih =>
    obtain ⟨hfin, ⟨e⟩⟩ := ih
    rcases hstep with ⟨A, B, hAB, rfl⟩ | ⟨f, rfl⟩
    · obtain ⟨e'⟩ := hAB.nonempty_plEquiv hfin
      exact ⟨finite_faces_bistellarFlip hfin A B, ⟨e.trans e'⟩⟩
    · obtain ⟨e'⟩ := nonempty_plEquiv_of_injOn hfin (Q := R.map f) (f := f)
        f.injective.injOn rfl
      exact ⟨hfin.image _, ⟨e.trans e'⟩⟩

end PreAbstractSimplicialComplex
