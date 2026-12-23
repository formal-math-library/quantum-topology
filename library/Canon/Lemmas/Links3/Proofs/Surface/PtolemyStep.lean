/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Checks.FareySet.IsotopyClass
import Canon.Lemmas.Checks.Proofs.SurfaceArcs
import Canon.Lemmas.FurtherTheory.MarkedSurface.EdgePath
import Canon.Lemmas.Links3.Proofs.Surface.IdealTriangulationIsotopy
import Canon.Other.Proofs.Lemmas.Skein.ChekhovFock.CoordinateUniqueness
import Canon.QuantumTeichmuller.PtolemyGroupoid

/-!
# Steps between ideal triangulations as generators of the Ptolemy groupoid

`Canon.IdealTriangulation.Step` relates two smooth ideal triangulations of a marked surface that
differ, up to isotopy, by one re-indexing or by one diagonal exchange.  `FareySet.PtolemyStep` is
the type of the generators of the Ptolemy groupoid between two labelled triangulations, which are
given by their lifts to the universal cover.  The two triangulations of the surface are related by a
step exactly when there is a generator between their lifts.

## Main results

* `Published3.Links.PtolemyStep.label_eq_some_iff`: isotopic edges have the same lifts.
* `Published3.Links.PtolemyStep.isFlip_iff`: diagonal exchanges are flips of the lifts.
* `Published3.Links.PtolemyStep.step_iff_nonempty_ptolemyStep`: steps between triangulations of the
  surface are generators of the Ptolemy groupoid between their lifts.
-/

open Filter Set Topology
open scoped Manifold unitInterval

namespace Published3.Links.PtolemyStep

variable {M : Canon.MarkedSurface} {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C]
  [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E] {p : E → M.punctured}
  {cusp : C → Filter E} {ι ι' K K' : Type*}

/-- **Isotopic edges have the same lifts.**  Let `F` and `F'` be the lifts of two ideal
triangulations to one universal cover, and let the edge `i` of the first be isotopic to the edge
`j` of the second.  Then their lifts join the same pairs of cusps. -/
theorem label_eq_some_iff {F : FareySet.IdealTriangulation G p cusp ι}
    {F' : FareySet.IdealTriangulation G p cusp ι'}
    {mu : Surface.IdealTriangulation M.punctured K ι}
    {mu' : Surface.IdealTriangulation M.punctured K' ι'} (hF : F.IsGeometricLift mu)
    (hF' : F'.IsGeometricLift mu') {a b : Canon.IdealArc M} {i : ι} {j : ι'}
    (ha : Subtype.val '' mu.edgeSet i = a.inner) (hb : Subtype.val '' mu'.edgeSet j = b.inner)
    (hab : a.IsIsotopic b) (s : Sym2 C) : F.label s = some i ↔ F'.label s = some j := by
  obtain ⟨n, mu₀, π, hπ, hL, he⟩ := hF
  obtain ⟨n', mu₀', π', hπ', hL', he'⟩ := hF'
  obtain ⟨H, hHc, hH, h0, h1⟩ := hab
  have hFc : Continuous fun q : I × I => H (q.1, q.2) :=
    hHc.comp_continuous (by fun_prop) fun q => ⟨mem_univ _, q.2.2⟩
  have hIoo : ∀ t : I, t ≠ 0 → t ≠ 1 → (t : ℝ) ∈ Ioo (0 : ℝ) 1 := fun t n0 n1 =>
    ⟨lt_of_le_of_ne t.2.1 fun h => n0 (Subtype.ext h.symm),
      lt_of_le_of_ne t.2.2 fun h => n1 (Subtype.ext h)⟩
  obtain ⟨v, w, key⟩ := Checks.SurfaceArcs.exists_isLiftedArc_of_homotopy
    (K := M.carrier) (P := (M.marked : Set M.carrier)) F M.marked.finite_toSet hFc
    (fun t => (hH t).1) (fun t => (hH t).2.1)
    fun t u n0 n1 => (hH t).2.2.2 (hIoo u n0 n1)
  have hbij : ∀ (t : I) (A : Set M.carrier), (fun u => H (t, u)) '' Ioo 0 1 = A →
      BijOn (fun u : I => H (t, u)) (Ioo 0 1) A := by
    intro t A hA
    refine ⟨fun u hu => hA ▸ ⟨u, hu, rfl⟩, fun u hu u' hu' h => Subtype.ext ((hH t).2.2.1 hu hu' h),
      fun x hx => ?_⟩
    obtain ⟨u, hu, rfl⟩ := hA ▸ hx
    exact ⟨⟨u, Ioo_subset_Icc_self hu⟩, hu, rfl⟩
  have hlab : F.label s(v, w) = some i := by
    obtain ⟨u, hu⟩ := key 0
    exact FurtherTheory.label_eq_of_bijOn (S := M.carrier) (M := M.marked) hπ hL (hH 0).1 (hH 0).2.1
      (η := ⟨⟨fun t => H (0, t), hFc.comp (Continuous.prodMk_right 0)⟩, rfl, rfl⟩)
      (hbij 0 _ (h0.trans ((congrArg (Subtype.val '' ·) (he i)).trans ha).symm)) hu
  have hlab' : F'.label s(v, w) = some j := by
    obtain ⟨u, hu⟩ := key 1
    exact FurtherTheory.label_eq_of_bijOn (S := M.carrier) (M := M.marked) hπ' hL' (hH 1).1
      (hH 1).2.1 (η := ⟨⟨fun t => H (1, t), hFc.comp (Continuous.prodMk_right 1)⟩, rfl, rfl⟩)
      (hbij 1 _ (h1.trans ((congrArg (Subtype.val '' ·) (he' j)).trans hb).symm)) hu
  constructor
  · intro hs
    obtain ⟨g, rfl⟩ := F.exists_smul_eq _ _ _ hlab hs
    rw [F'.label_smul, hlab']
  · intro hs
    obtain ⟨g, rfl⟩ := F'.exists_smul_eq _ _ _ hlab' hs
    rw [F.label_smul, hlab]

/-- An isotopy of the punctured surface that carries an edge to another, as one of the closed
surface relative to the marked points. -/
theorem exists_isIsotopicToId {mu : Surface.IdealTriangulation M.punctured K ι}
    {mu' : Surface.IdealTriangulation M.punctured K' ι'} {h : M.punctured ≃ₜ M.punctured}
    (hh : (Homeomorph.refl M.punctured).IsotopicB h) :
    ∃ φ : M.carrier ≃ₜ M.carrier, Canon.MarkedSurface.IsIsotopicToId φ ∧
      ∀ (a b : Canon.IdealArc M) (i : ι) (j : ι'), Subtype.val '' mu.edgeSet i = a.inner →
        Subtype.val '' mu'.edgeSet j = b.inner → h '' mu.edgeSet i = mu'.edgeSet j →
          φ '' a.inner = b.inner := by
  obtain ⟨φ, hφ, hφh⟩ := isotopicB_refl_iff_isIsotopicToId.1 hh
  refine ⟨φ, hφ, fun a b i j ha hb hij => ?_⟩
  rw [← ha, ← hb, ← hij, image_image, image_image]
  exact image_congr fun x _ => hφh x

/-- **Diagonal exchanges are flips of the lifts.**  Let `F` and `F'` be the lifts of two ideal
triangulations, the edges of which are the ideal arcs `a i` and `a' i`.  Then `F'` is the flip of
`F` at `k` exactly when one isotopy carries every other edge of the first triangulation to the edge
of the second with the same index, and the two edges of index `k` are not isotopic. -/
theorem isFlip_iff {F F' : FareySet.IdealTriangulation G p cusp ι}
    {mu : Surface.IdealTriangulation M.punctured K ι}
    {mu' : Surface.IdealTriangulation M.punctured K' ι} (hF : F.IsGeometricLift mu)
    (hF' : F'.IsGeometricLift mu') {a a' : ι → Canon.IdealArc M}
    (ha : ∀ i, Subtype.val '' mu.edgeSet i = (a i).inner)
    (ha' : ∀ i, Subtype.val '' mu'.edgeSet i = (a' i).inner) (k : ι) :
    F.IsFlip F' k ↔ ¬ (a k).IsIsotopic (a' k) ∧
      ∃ φ : M.carrier ≃ₜ M.carrier, Canon.MarkedSurface.IsIsotopicToId φ ∧
        ∀ j, j ≠ k → φ '' (a j).inner = (a' j).inner := by
  have hrefl : ∀ U : FareySet.IdealTriangulation G p cusp ι, U.reindex (Equiv.refl ι) = U :=
    fun U => FareySet.IdealTriangulation.ext_label (funext fun s => Option.map_id')
  constructor
  · intro hfl
    refine ⟨fun hiso => hfl.1 (FareySet.IdealTriangulation.ext_label_iff fun s l => ?_), ?_⟩
    · by_cases hl : l = k
      · subst hl
        exact label_eq_some_iff hF hF' (ha l) (ha' l) hiso s
      · exact hfl.2 s l hl
    · obtain ⟨n, mu₀, π, hπ, hL, he⟩ := hF
      obtain ⟨mu₀', π', g₁, g₂, l₁, l₂, -, hgi, hex, c1, c2, c3, c4, c5⟩ :=
        hfl.exists_corner_map_lift mu₀ π hπ.label_eq hπ.rotate hπ.surj hπ.eq_iff hL
      have h₀ : F'.IsGeometricLift mu₀' := ⟨n, mu₀', π', ⟨c1, c2, c3, c4⟩, c5, fun _ => rfl⟩
      obtain ⟨h, hh, hedge⟩ := (Checks.FareySet.isIsotopic_iff_eq_reindex h₀ hF'
        (Equiv.refl ι)).2 (hrefl F').symm
      obtain ⟨φ, hφ, hφe⟩ := exists_isIsotopicToId (mu := mu) (mu' := mu') hh
      refine ⟨φ, hφ, fun j hj => hφe _ _ j j (ha j) (ha' j) ?_⟩
      rw [← he, ← hex.2.2.2.1 j (by rw [hgi]; exact hj)]
      exact hedge j
  · rintro ⟨hiso, φ, hφ, hedge⟩
    refine ⟨fun e => hiso ?_, fun s j hj => label_eq_some_iff hF hF' (ha j) (ha' j)
      (Canon.IdealArc.IsIsotopic.of_isotopicToId hφ (hedge j hj)) s⟩
    subst e
    obtain ⟨h, hh, he⟩ := (Checks.FareySet.isIsotopic_iff_eq_reindex hF hF' (Equiv.refl ι)).2
      (hrefl F).symm
    obtain ⟨ψ, hψ, hψe⟩ := exists_isIsotopicToId (mu := mu) (mu' := mu') hh
    exact Canon.IdealArc.IsIsotopic.of_isotopicToId hψ (hψe _ _ k k (ha k) (ha' k) (he k))

variable {n : ℕ} {T T' : Canon.IdealTriangulation M}

/-- The triangulation `F` on the Farey set of the universal cover, with its edges indexed by the
numbers below `n`, is the lift of the ideal triangulation `T` of the marked surface. -/
def IsLift (F : FareySet.IdealTriangulation G p cusp (Fin n)) (T : Canon.IdealTriangulation M) :
    Prop :=
  ∃ h : T.numEdges = n, F.IsGeometricLift ((idealTriangulation T).relabel (finCongr h))

/-- The edges of a triangulation with its edges numbered by `Fin n`. -/
theorem coe_image_relabel_edgeSet (T : Canon.IdealTriangulation M) (h : T.numEdges = n)
    (i : Fin n) : Subtype.val '' ((idealTriangulation T).relabel (finCongr h)).edgeSet i =
      (T.edge (Fin.cast h.symm i)).inner := by
  rw [← coe_image_edgeSet, ← Surface.IdealTriangulation.relabel_edgeSet _ (finCongr h)]
  rfl

/-- **Steps are generators of the Ptolemy groupoid.**  Let `F` and `F'` be the lifts of two ideal
triangulations of a marked surface to one universal cover.  The triangulations differ by one
re-indexing or one diagonal exchange exactly when the Ptolemy groupoid has a generator from `F` to
`F'`. -/
theorem step_iff_nonempty_ptolemyStep {F F' : FareySet.IdealTriangulation G p cusp (Fin n)}
    (hF : IsLift F T) (hF' : IsLift F' T') :
    T.Step T' ↔ Nonempty (FareySet.PtolemyStep F F') := by
  obtain ⟨h, hF⟩ := hF
  obtain ⟨h', hF'⟩ := hF'
  have hr : ∀ α : Equiv.Perm (Fin n), F' = F.reindex α.symm ↔
      T.IsReindexing T' ((finCongr h').trans (α.symm.trans (finCongr h).symm)) := by
    intro α
    rw [← Checks.FareySet.isIsotopic_iff_eq_reindex hF' hF, isReindexing_iff]
    refine exists_congr fun φ => and_congr_right' ((finCongr h').forall_congr fun {i} => ?_).symm
    rw [Surface.IdealTriangulation.relabel_edgeSet,
      ← Surface.IdealTriangulation.relabel_edgeSet _ (finCongr h)]
    simp
  have hf : ∀ k : Fin n, F.IsFlip F' k ↔ T.IsFlip T' (Fin.cast h.symm k) := by
    intro k
    rw [isFlip_iff hF hF' (coe_image_relabel_edgeSet T h) (coe_image_relabel_edgeSet T' h')]
    refine ⟨fun ⟨h1, φ, hφ, h2⟩ => ⟨h.trans h'.symm, h1, φ, hφ, fun j hj => ?_⟩,
      fun ⟨_, h1, φ, hφ, h2⟩ => ⟨h1, φ, hφ, fun j hj => h2 _ fun e => hj ?_⟩⟩
    · exact h2 (Fin.cast h j) fun e => hj (e ▸ rfl)
    · exact Fin.cast_injective _ e
  constructor
  · rintro (⟨α, hα⟩ | ⟨i, hi⟩)
    · refine ⟨Sum.inr ⟨((finCongr h').symm.trans (α.trans (finCongr h))).symm, (hr _).2 ?_⟩⟩
      convert hα
      ext i
      simp
    · exact ⟨Sum.inl ⟨Fin.cast h i, (hf _).2 hi⟩⟩
  · rintro ⟨⟨k, hk⟩ | ⟨α, hα⟩⟩
    · exact Or.inr ⟨_, (hf k).1 hk⟩
    · exact Or.inl ⟨_, (hr α).1 hα⟩

end Published3.Links.PtolemyStep
