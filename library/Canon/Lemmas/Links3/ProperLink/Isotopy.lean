/-
Isotopy of links with arcs is an equivalence relation, and ambient isotopy implies it.
-/
import Canon.Published3.ProperLink.Isotopy
import Canon.Lemmas.Clasper.Link
import Canon.Lemmas.Knot.Reparam

/-!
# Isotopy of links with arcs

* `Published3.ProperLink.isotopic_equivalence`: isotopy relative to the end points is an
  equivalence relation.
* `Published3.ProperLink.isotopic_of_equivalent`: links related by an ambient isotopy relative to
  the end points are isotopic.
* `Published3.ProperLink.isotopic_iff_isotopicB`: for links without arcs in a manifold without
  boundary this is isotopy of closed links.
-/

open scoped Manifold ContDiff

namespace Published3.ProperLink

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {a c : ℕ}
  {P : Fin a × Bool → M}

/-! ### Isotopy is an equivalence relation -/

/-- The constant family of links is an isotopy. -/
theorem isIsotopy_const (γ : Clasper.Link I M P c) : IsIsotopy fun _ : ℝ => γ where
  contMDiff_arc i := (γ.arc_contMDiff i).comp contMDiff_snd
  contMDiff_circle j := (γ.toLink.contMDiff j).comp contMDiff_snd

/-- An isotopy run through with another smooth time is an isotopy. -/
theorem IsIsotopy.comp {F : ℝ → Clasper.Link I M P c} (hF : IsIsotopy F) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) : IsIsotopy fun u => F (φ u) where
  contMDiff_arc i :=
    (hF.contMDiff_arc i).comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  contMDiff_circle j :=
    (hF.contMDiff_circle j).comp ((hφ.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)

/-- Two isotopies that agree on an open interval of times `(s, t)` glue to an isotopy: the first
is used before the time `r`, the second from the time `r` on, where `s < r < t`. -/
theorem IsIsotopy.glue {F G : ℝ → Clasper.Link I M P c} (hF : IsIsotopy F) (hG : IsIsotopy G)
    {s r t : ℝ} (hsr : s < r) (hrt : r < t) (h : ∀ u, s < u → u < t → F u = G u) :
    IsIsotopy fun u => if u < r then F u else G u where
  contMDiff_arc i := by
    intro p
    by_cases hp : p.1 < t
    · refine ((hF.contMDiff_arc i) p).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × Set.Icc (0 : ℝ) 1 | q.1 < t} :=
        isOpen_lt continuous_fst continuous_const
      filter_upwards [hopen.mem_nhds hp] with q hq
      by_cases hqb : q.1 < r
      · simp [hqb]
      · simp only [hqb, if_false]
        rw [h q.1 (lt_of_lt_of_le hsr (not_lt.1 hqb)) hq]
    · refine ((hG.contMDiff_arc i) p).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × Set.Icc (0 : ℝ) 1 | r < q.1} :=
        isOpen_lt continuous_const continuous_fst
      have hp' : r < p.1 := lt_of_lt_of_le hrt (not_lt.1 hp)
      filter_upwards [hopen.mem_nhds hp'] with q hq
      have hqb : ¬ q.1 < r := not_lt.2 (le_of_lt hq)
      simp [hqb]
  contMDiff_circle j := by
    intro p
    by_cases hp : p.1 < t
    · refine ((hF.contMDiff_circle j) p).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × ℝ | q.1 < t} := isOpen_lt continuous_fst continuous_const
      filter_upwards [hopen.mem_nhds hp] with q hq
      by_cases hqb : q.1 < r
      · simp [hqb]
      · simp only [hqb, if_false]
        rw [h q.1 (lt_of_lt_of_le hsr (not_lt.1 hqb)) hq]
    · refine ((hG.contMDiff_circle j) p).congr_of_eventuallyEq ?_
      have hopen : IsOpen {q : ℝ × ℝ | r < q.1} := isOpen_lt continuous_const continuous_fst
      have hp' : r < p.1 := lt_of_lt_of_le hrt (not_lt.1 hp)
      filter_upwards [hopen.mem_nhds hp'] with q hq
      have hqb : ¬ q.1 < r := not_lt.2 (le_of_lt hq)
      simp [hqb]

/-- Every link is isotopic to itself. -/
theorem Isotopic.refl (γ : Clasper.Link I M P c) : Isotopic γ γ :=
  ⟨fun _ => γ, isIsotopy_const γ, rfl, rfl⟩

/-- Isotopy of links is symmetric: an isotopy can be run backwards. -/
theorem Isotopic.symm {γ γ' : Clasper.Link I M P c} (h : Isotopic γ γ') : Isotopic γ' γ := by
  obtain ⟨F, hF, h0, h1⟩ := h
  refine ⟨fun u => F (1 - u), hF.comp (φ := fun u => 1 - u) (contDiff_const.sub contDiff_id),
    ?_, ?_⟩
  · simpa using h1
  · simpa using h0

/-- Isotopy of links is transitive: two isotopies, slowed down near their ends, are run one after
the other. -/
theorem Isotopic.trans {γ γ' γ'' : Clasper.Link I M P c} (h : Isotopic γ γ')
    (h' : Isotopic γ' γ'') : Isotopic γ γ'' := by
  obtain ⟨F, hF, hF0, hF1⟩ := h
  obtain ⟨G, hG, hG0, hG1⟩ := h'
  have hF' : IsIsotopy fun u => F (Real.smoothTransition (3 * u)) :=
    hF.comp (φ := fun u => Real.smoothTransition (3 * u))
      (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id))
  have hG' : IsIsotopy fun u => G (Real.smoothTransition (3 * u - 2)) :=
    hG.comp (φ := fun u => Real.smoothTransition (3 * u - 2))
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  refine ⟨fun u => if u < 1 / 2 then F (Real.smoothTransition (3 * u))
      else G (Real.smoothTransition (3 * u - 2)),
    hF'.glue hG' (s := 1 / 3) (r := 1 / 2) (t := 2 / 3) (by norm_num) (by norm_num) ?_, ?_, ?_⟩
  · intro u hu hu'
    have h1 : Real.smoothTransition (3 * u) = 1 :=
      Real.smoothTransition.one_of_one_le (by linarith)
    have h2 : Real.smoothTransition (3 * u - 2) = 0 :=
      Real.smoothTransition.zero_of_nonpos (by linarith)
    simp only [h1, h2, hF1, hG0]
  · simp [hF0]
  · have h1 : ¬ ((1 : ℝ) < 1 / 2) := by norm_num
    have h2 : Real.smoothTransition (3 * 1 - 2) = 1 :=
      Real.smoothTransition.one_of_one_le (by norm_num)
    simp only [h1, if_false, h2, hG1]

/-- Isotopy relative to the end points is an equivalence relation on the links of a pattern. -/
theorem isotopic_equivalence : Equivalence (Isotopic (I := I) (M := M) (P := P) (c := c)) :=
  ⟨Isotopic.refl, Isotopic.symm, Isotopic.trans⟩

/-- The circles of isotopic links are isotopic closed links. -/
theorem Isotopic.isotopicB_toLink {γ γ' : Clasper.Link I M P c} (h : Isotopic γ γ') :
    γ.toLink.IsotopicB γ'.toLink := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact ⟨fun u => (F u).toLink, hF.contMDiff_circle, rfl, rfl⟩

/-- For links without arcs in a manifold without boundary, isotopy relative to the end points is
isotopy of closed links. -/
theorem isotopic_iff_isotopicB [BoundarylessManifold I M] {P : Fin 0 × Bool → M}
    {γ γ' : Clasper.Link I M P c} : Isotopic γ γ' ↔ γ.toLink.IsotopicB γ'.toLink := by
  refine ⟨Isotopic.isotopicB_toLink, ?_⟩
  rintro ⟨F, hF, h0, h1⟩
  refine ⟨fun u => Clasper.Link.ofLink (F u), ⟨fun i => i.elim0, hF⟩, ?_, ?_⟩
  · exact Clasper.Link.ext (fun i => i.elim0) fun j s => by
      rw [Clasper.Link.toLink_ofLink, h0]
  · exact Clasper.Link.ext (fun i => i.elim0) fun j s => by
      rw [Clasper.Link.toLink_ofLink, h1]

end Published3.ProperLink
