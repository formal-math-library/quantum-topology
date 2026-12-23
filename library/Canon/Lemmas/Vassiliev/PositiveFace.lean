import Canon.Vassiliev.Symbol
import Canon.Lemmas.Knot.SingularLink
import Canon.Lemmas.Vassiliev.Bridge
import Canon.Lemmas.ChordDiagram.SubEndpoints

/-!
# Faces of a positive resolution and the symbol

The faces of a positive complete resolution of a singular link are positive complete resolutions
of the partially resolved singular links, whose chord diagrams are the diagrams of the chords of
the double points that are left. So the values of the symbol of an invariant are the alternating
sums of the invariant over the faces of a positive resolution.

## Main results

* `Knot.MarkedSingularLink.IsPositiveResolution.exists_face`: faces of positive resolutions.
* `Knot.MarkedSingularLink.chordEnds`,
  `Knot.MarkedSingularLink.chordDiagram_eq_ofEndpoints_chordEnds`: the configuration of chords of a
  singular link.
* `Vassiliev.faceSum_eq_of_isSymbolAt`: the alternating sum of an invariant over the face of a
  positive resolution spanned by a set `s` of double points is the value of its symbol at the
  chord diagram of the chords named by `s`.
* `Vassiliev.apply_eq_of_isSymbolAt_of_isEmpty`: the value of the symbol at the empty chord
  diagram is the value of the invariant on every link.
-/

open scoped Manifold

namespace Knot

namespace MarkedSingularLink

variable {n k m : ℕ}

/-- **Faces of a positive resolution.** Let `T` be a positive complete resolution of a singular
link `K` in `ℝ³` with `k` double points, `e` an injective map from `Fin m` to `Fin k` and `η` a
sequence of `k` truth values. The members of `T` whose names agree with `η` outside the range of
`e` form a positive complete resolution of a singular link with `m` double points, whose `l`-th
double point has the preimages of the `e l`-th double point of `K`. -/
theorem IsPositiveResolution.exists_face
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T) {e : Fin m → Fin k} (he : Function.Injective e)
    (η : Fin k → Bool) :
    ∃ K' : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n m,
      (∀ l, K'.branch l = K.branch (e l)) ∧
        K'.IsPositiveResolution fun ε => T (Function.extend e ε η) := by
  obtain ⟨F, hF, hpos, hTF⟩ := hT
  have hu := faceCentre_eq_zero_iff e η
  refine ⟨hF.face he hu, fun l => rfl, _, hF.isUnfolding_face he hu, fun w l hl => ?_,
    fun ε i t => ?_⟩
  · have h := hpos (Function.extend e w
        fun j => if j ∈ Set.range e then 0 else if η j then 1 else -1) (e l)
      (by rw [he.extend_apply]; exact hl)
    simp only [← he.extend_update] at h
    exact h
  · rw [hTF, extend_corner he]

/-- The configuration of the chords of a singular link: the `j`-th chord joins the two points of
the circles that are mapped to the `j`-th double point, a point of a circle being placed by its
parameter in `[0, 2π)`. -/
noncomputable def chordEnds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : MarkedSingularLink I M n k) : Fin k → Bool → Fin n × ℝ :=
  fun j b => ((K.branch j b).1, toIcoMod Real.two_pi_pos 0 (K.branch j b).2)

/-- The chord diagram of a singular link is the chord diagram of its configuration of chords. -/
theorem chordDiagram_eq_ofEndpoints_chordEnds {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] (K : MarkedSingularLink I M n k) :
    K.chordDiagram = ChordDiagram.ofEndpoints K.chordEnds :=
  rfl

/-- The feet of the chords of a singular knot have different coordinates. -/
theorem chordEnds_injective {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (K : MarkedSingularLink I M 1 k) :
    Function.Injective fun x : Fin k × Bool => (K.chordEnds x.1 x.2).2 := by
  rintro ⟨j, b⟩ ⟨j', b'⟩ h
  change toIcoMod Real.two_pi_pos 0 (K.branch j b).2 =
    toIcoMod Real.two_pi_pos 0 (K.branch j' b').2 at h
  obtain ⟨z, hz⟩ := toIcoMod_eq_toIcoMod Real.two_pi_pos |>.mp h
  have hs : SameParam (K.branch j' b') (K.branch j b) :=
    ⟨Subsingleton.elim _ _, z, by rw [hz]; simp⟩
  obtain ⟨rfl, rfl⟩ := K.branch_injective _ _ _ _ hs
  rfl

end MarkedSingularLink

end Knot

namespace Vassiliev

open Knot

variable {n k : ℕ} {A : Type*} [AddCommGroup A]

/-- **The symbol on the faces of a positive resolution.** Let `T` be a positive complete
resolution of a singular link `K` in `ℝ³` with `k` double points, `s` a set of double points,
and `r` the value of the symbol of the invariant `v` at the chord diagram of the chords of `K`
named by `s`. Then the alternating sum of `v` over every face of `T` spanned by `s` is `r`. -/
theorem faceSum_eq_of_isSymbolAt
    {K : MarkedSingularLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n k}
    {T : (Fin k → Bool) → Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n}
    (hT : K.IsPositiveResolution T)
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A)
    (s : Finset (Fin k)) (r : A)
    (hr : IsSymbolAt v (ChordDiagram.ofEndpoints (ChordDiagram.subEndpoints K.chordEnds s)) r)
    (ε : Fin k → Bool) : Cube.faceSum (fun η => v (T η)) s ε = r := by
  have he : Function.Injective (s.orderEmbOfFin rfl) := (s.orderEmbOfFin rfl).injective
  obtain ⟨K', hbr, hK'⟩ := hT.exists_face he ε
  have hD : K'.chordDiagram =
      ChordDiagram.ofEndpoints (ChordDiagram.subEndpoints K.chordEnds s) := by
    rw [MarkedSingularLink.chordDiagram_eq_ofEndpoints_chordEnds]
    congr 1
    funext l b
    change ((K'.branch l b).1, toIcoMod Real.two_pi_pos 0 (K'.branch l b).2) = _
    rw [hbr l]
    rfl
  have h := hr.2 s.card K' _ hD hK'
  have h2 := Cube.faceSum_comp_extend he (fun η => v (T η)) ε Finset.univ
    (fun l => ε (s.orderEmbOfFin rfl l))
  rw [Cube.faceSum_univ] at h2
  have h3 : Function.extend (s.orderEmbOfFin rfl) (fun l => ε (s.orderEmbOfFin rfl l)) ε = ε := by
    funext j
    by_cases hj : ∃ l, s.orderEmbOfFin rfl l = j
    · obtain ⟨l, rfl⟩ := hj
      rw [he.extend_apply]
    · rw [Function.extend_apply' _ _ _ hj]
  rw [h3, Finset.image_orderEmbOfFin_univ] at h2
  rw [← h2]
  exact h

/-- The value of the symbol of an invariant at the chord diagram without chords is the value of
the invariant on every link. -/
theorem apply_eq_of_isSymbolAt_of_isEmpty
    (v : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n → A)
    (e : Fin 0 → Bool → Fin n × ℝ) (r : A) (hr : IsSymbolAt v (ChordDiagram.ofEndpoints e) r)
    (L : Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) : v L = r := by
  have hD : (MarkedSingularLink.ofLink L).chordDiagram = ChordDiagram.ofEndpoints e := by
    rw [MarkedSingularLink.chordDiagram_eq_ofEndpoints_chordEnds]
    congr 1
    funext j
    exact j.elim0
  have hres : (MarkedSingularLink.ofLink L).IsUnsignedResolution fun _ : Fin 0 → Bool => L :=
    (MarkedSingularLink.isUnsignedResolution_iff_of_zero _ _).mpr fun _ => rfl
  obtain ⟨F, hF, hTF⟩ := hres
  have hpos : (MarkedSingularLink.ofLink L).IsPositiveResolution fun _ : Fin 0 → Bool => L :=
    ⟨F, hF, fun _ j => j.elim0, hTF⟩
  have h := hr.2 0 _ _ hD hpos
  rw [Fintype.sum_unique] at h
  simpa using h

end Vassiliev
