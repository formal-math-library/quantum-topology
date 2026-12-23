import Canon.Other.Proofs.Lemmas.Manifold.Torsion.PushField
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.BarycentricCells

/-!
# The simplices of a subdivision along flags

A combination with positive weights of the barycentres of a chain of simplices determines the
chain: its members are the sets of coordinates that are positive and exceed all the others. So a
subdivision along flags has one vertex at the barycentre of each face, and its faces are the
chains of faces.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.exists_vertex`;
* `Canon.SmoothTriangulation.IsFlagSubdivision.mem_faces_iff`.
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon

variable {ι κ : Type*} [DecidableEq κ]

/-- The members of a chain are the sets of positive coordinates of a combination of their
barycentres that exceed all others. -/
theorem mem_image_iff_of_chain {t : Finset ι} {G : ι → Finset κ} {a : ι → ℝ}
    (ha : ∀ v ∈ t, 0 < a v) (hchain : ∀ v ∈ t, ∀ w ∈ t, G v ⊆ G w ∨ G w ⊆ G v)
    (S : Finset κ) (hne : S.Nonempty) :
    let z : κ → ℝ := fun i => ∑ v ∈ t, a v * simplexBarycentre (G v) i
    (∀ i ∈ S, 0 < z i ∧ ∀ j ∉ S, z j < z i) ↔ S ∈ t.image G := by
  intro z
  have hb0 : ∀ v i, 0 ≤ simplexBarycentre (G v) i := fun v i => by
    simp only [simplexBarycentre]
    split_ifs <;> positivity
  have hbp : ∀ v, ∀ i ∈ G v, 0 < simplexBarycentre (G v) i := fun v i hi => by
    have : 0 < (G v).card := Finset.card_pos.2 ⟨i, hi⟩
    simp only [simplexBarycentre, if_pos hi]
    positivity
  constructor
  · intro h
    obtain ⟨i₀, hi₀, hmin⟩ := Finset.exists_min_image S z hne
    obtain ⟨v, hv, hvi⟩ : ∃ v ∈ t, i₀ ∈ G v := by
      by_contra h0
      exact (h i₀ hi₀).1.ne' (Finset.sum_eq_zero fun v hv => by
        simp [simplexBarycentre, show i₀ ∉ G v from fun hi => h0 ⟨v, hv, hi⟩])
    obtain ⟨d, hd, hdmin⟩ := Finset.exists_min_image (t.filter fun v => i₀ ∈ G v)
      (fun v => (G v).card) ⟨v, Finset.mem_filter.2 ⟨hv, hvi⟩⟩
    obtain ⟨hdt, hdi⟩ := Finset.mem_filter.1 hd
    have hleast : ∀ w ∈ t, i₀ ∈ G w → G d ⊆ G w := fun w hw hwi =>
      (hchain d hdt w hw).elim id fun hwd =>
        (Finset.eq_of_subset_of_card_le hwd (hdmin w (Finset.mem_filter.2 ⟨hw, hwi⟩))).ge
    refine Finset.mem_image.2 ⟨d, hdt, Finset.ext fun j => ⟨fun hj => ?_, fun hj => ?_⟩⟩
    · by_contra hjS
      refine ((h i₀ hi₀).2 j hjS).not_ge (Finset.sum_le_sum fun w hw => ?_)
      refine mul_le_mul_of_nonneg_left ?_ (ha w hw).le
      by_cases hwi : i₀ ∈ G w
      · simp [simplexBarycentre, hwi, hleast w hw hwi hj]
      · simpa [simplexBarycentre, hwi] using hb0 w j
    · by_contra hjd
      refine (hmin j hj).not_gt (Finset.sum_lt_sum (fun w hw => ?_) ⟨d, hdt, ?_⟩)
      · refine mul_le_mul_of_nonneg_left ?_ (ha w hw).le
        by_cases hwj : j ∈ G w
        · have hdw : G d ⊆ G w := (hchain d hdt w hw).elim id fun hwd => (hjd (hwd hwj)).elim
          simp [simplexBarycentre, hwj, hdw hdi]
        · simpa [simplexBarycentre, hwj] using hb0 w i₀
      · exact mul_lt_mul_of_pos_left
          ((show simplexBarycentre (G d) j = 0 from if_neg hjd).trans_lt (hbp d i₀ hdi)) (ha d hdt)
  · intro h i hi
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.1 h
    refine ⟨Finset.sum_pos' (fun w hw => mul_nonneg (ha w hw).le (hb0 w i))
      ⟨d, hd, mul_pos (ha d hd) (hbp d i hi)⟩, fun j hj =>
      Finset.sum_lt_sum (fun w hw => mul_le_mul_of_nonneg_left ?_ (ha w hw).le) ⟨d, hd, ?_⟩⟩
    · by_cases hwj : j ∈ G w
      · have hdw : G d ⊆ G w := (hchain d hd w hw).elim id fun hwd => (hj (hwd hwj)).elim
        simp [simplexBarycentre, hwj, hdw hi]
      · simpa [simplexBarycentre, hwj] using hb0 w i
    · exact mul_lt_mul_of_pos_left
        ((show simplexBarycentre (G d) j = 0 from if_neg hj).trans_lt (hbp d i hi)) (ha d hd)

namespace SmoothTriangulation.IsFlagSubdivision

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] {T T' : SmoothTriangulation n M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)}

/-- The vertices are at faces. -/
theorem face_mem (h : T.IsFlagSubdivision T' F) (v : Fin T'.numVertices) :
    F v ∈ T.complex.faces := by
  classical
  have hv : Pi.single v (1 : ℝ) ∈ geometricRealization T'.complex :=
    mem_iUnion₂.2 ⟨{v}, T'.complex.singleton_mem v, single_mem_stdSimplex ℝ v, fun w hw =>
      Pi.single_eq_of_ne (by simpa using hw) _⟩
  obtain ⟨y, hy, -⟩ := h.exists_linear ⟨_, hv⟩
  obtain ⟨r, hr, hyr⟩ := mem_iUnion₂.1 y.2
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hy
  refine (T.complex.isRelLowerSet_faces hr).2 (fun i hi => ?_) (h.nonempty v)
  by_contra hir
  have h0 := hyr.2 i hir
  rw [hy, simplexBarycentre, if_pos hi] at h0
  exact (inv_ne_zero (by exact_mod_cast (Finset.card_pos.2 ⟨i, hi⟩).ne')) h0

/-- Every chain of faces is carried by one face of the subdivision. -/
theorem exists_image_eq (h : T.IsFlagSubdivision T' F) {c : Finset (Finset (Fin T.numVertices))}
    (hne : c.Nonempty) (hc : ∀ s ∈ c, s ∈ T.complex.faces)
    (hchain : ∀ s ∈ c, ∀ r ∈ c, s ⊆ r ∨ r ⊆ s) : ∃ t ∈ T'.complex.faces, t.image F = c := by
  classical
  obtain ⟨m, hm, hmax⟩ := Finset.exists_max_image c Finset.card hne
  have hsub : ∀ s ∈ c, s ⊆ m := fun s hs => (hchain s hs m hm).elim id fun hms =>
    (Finset.eq_of_subset_of_card_le hms (hmax s hs)).ge
  let a : Finset (Fin T.numVertices) → ℝ := fun _ => (c.card : ℝ)⁻¹
  have ha : ∀ s ∈ c, 0 < a s := fun s hs => by
    have : 0 < c.card := Finset.card_pos.2 ⟨s, hs⟩
    simp only [a]
    positivity
  let z : Fin T.numVertices → ℝ := fun i => ∑ s ∈ c, a s * simplexBarycentre s i
  have hz : z ∈ geometricRealization T.complex := by
    refine mem_iUnion₂.2 ⟨m, hc m hm, ⟨fun i => Finset.sum_nonneg fun s hs =>
      mul_nonneg (ha s hs).le (by simp only [simplexBarycentre]; split_ifs <;> positivity), ?_⟩,
      fun i hi => Finset.sum_eq_zero fun s hs => ?_⟩
    · show ∑ i, z i = 1
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum]
      rw [Finset.sum_congr rfl fun s hs => by
        rw [((simplexBarycentre_mem_openSimplex (T.complex.isRelLowerSet_faces (hc s hs)).1).1).1.2,
          mul_one]]
      have : (c.card : ℝ) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 hne).ne'
      simp [a, this]
    · simp [simplexBarycentre, show i ∉ s from fun his => hi (hsub s hs his)]
  set x := T'.homeo.symm (T.homeo ⟨z, hz⟩) with hx
  obtain ⟨y, hy, hyx⟩ := h.exists_linear x
  rw [hx, T'.homeo.apply_symm_apply] at hyx
  obtain ⟨r, hr, hxr⟩ := mem_iUnion₂.1 x.2
  set t := Finset.univ.filter fun v => 0 < (x : Fin T'.numVertices → ℝ) v with ht
  have hout : ∀ v ∉ t, (x : Fin T'.numVertices → ℝ) v = 0 := fun v hv => by
    simp only [ht, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hv
    exact hv.antisymm (hxr.1.1 v)
  have htr : t ⊆ r := fun v hv => by
    by_contra hvr
    exact (Finset.mem_filter.1 hv).2.ne' (hxr.2 v hvr)
  have htne : t.Nonempty := by
    obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hxr.1.2.trans_ne one_ne_zero)
    exact ⟨v, by_contra fun hvt => hv (hout v hvt)⟩
  have htF : t ∈ T'.complex.faces := (T'.complex.isRelLowerSet_faces hr).2 htr htne
  have hzy : z = fun i => ∑ v ∈ t, (x : Fin T'.numVertices → ℝ) v * simplexBarycentre (F v) i := by
    rw [show z = ((⟨z, hz⟩ : geometricRealization T.complex) : Fin T.numVertices → ℝ) from rfl,
      T.homeo.injective hyx, hy]
    funext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact (Finset.sum_subset (Finset.subset_univ t) fun v _ hv => by simp [hout v hv]).symm
  refine ⟨t, htF, Finset.ext fun S => ?_⟩
  have key := mem_image_iff_of_chain (G := F) (t := t) (a := fun v => (x : _ → ℝ) v)
    (fun v hv => (Finset.mem_filter.1 hv).2) (h.chain t htF) S
  have key' := mem_image_iff_of_chain (G := fun s => s) (t := c) (a := a) ha hchain S
  rw [Finset.image_id'] at key'
  constructor
  · intro hS
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hS
    refine (key' (h.nonempty v)).1 ?_
    show ∀ i ∈ F v, 0 < z i ∧ ∀ j ∉ F v, z j < z i
    rw [hzy]
    exact (key (h.nonempty v)).2 hS
  · intro hS
    have hne' := (T.complex.isRelLowerSet_faces (hc S hS)).1
    refine (key hne').1 ?_
    have := (key' hne').2 hS
    change ∀ i ∈ S, 0 < z i ∧ ∀ j ∉ S, z j < z i at this
    rwa [hzy] at this

/-- Every face has a vertex at its barycentre. -/
theorem exists_vertex (h : T.IsFlagSubdivision T' F) {s : Finset (Fin T.numVertices)}
    (hs : s ∈ T.complex.faces) : ∃ v, F v = s := by
  classical
  obtain ⟨t, -, e⟩ := h.exists_image_eq (c := {s}) (Finset.singleton_nonempty s)
    (fun r hr => Finset.mem_singleton.1 hr ▸ hs) fun r hr r' hr' =>
      .inl (Finset.mem_singleton.1 hr ▸ (Finset.mem_singleton.1 hr').ge)
  obtain ⟨v, -, hv⟩ := Finset.mem_image.1 (e.ge (Finset.mem_singleton_self s))
  exact ⟨v, hv⟩

/-- The faces of the subdivision are the sets of vertices whose faces form a chain. -/
theorem mem_faces_iff (h : T.IsFlagSubdivision T' F) {t : Finset (Fin T'.numVertices)} :
    t ∈ T'.complex.faces ↔
      t.Nonempty ∧ ∀ v ∈ t, ∀ w ∈ t, F v ⊆ F w ∨ F w ⊆ F v := by
  classical
  refine ⟨fun ht => ⟨(T'.complex.isRelLowerSet_faces ht).1, h.chain t ht⟩, fun ⟨hne, hch⟩ => ?_⟩
  obtain ⟨t', ht', e⟩ := h.exists_image_eq (c := t.image F) (hne.image F)
    (fun s hs => by obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hs; exact h.face_mem v)
    fun s hs r hr => by
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hs
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 hr
      exact hch v hv w hw
  rwa [← Finset.image_injective h.injective e]

end SmoothTriangulation.IsFlagSubdivision

end Canon

end
