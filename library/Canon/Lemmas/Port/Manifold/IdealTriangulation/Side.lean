import Canon.Lemmas.Port.Notions.Manifold.Surface.IdealTriangulation
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# The sides of the faces of an ideal triangulation

On a side of a face the characteristic map runs once along an edge: it is the edge composed with a
continuous change of parameter of `[0, 1]` which sends end points to end points.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter

namespace Port

/-- The path along the `k`-th side of the standard triangle. -/
def sidePath (k : Fin 3) (s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (1 - s) • stdTriangleVertex k + s • stdTriangleVertex (k + 1)

lemma continuous_sidePath (k : Fin 3) : Continuous (sidePath k) := by
  unfold sidePath
  fun_prop

lemma sidePath_mem_stdTriangle (k : Fin 3) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    sidePath k s ∈ stdTriangle := by
  have h₁ := hs.1
  have h₂ : 0 ≤ 1 - s := by linarith [hs.2]
  fin_cases k <;> refine ⟨?_, ?_, ?_⟩ <;>
    simp [sidePath, stdTriangleVertex, Fin.add_def, h₁, h₂, hs.2]

lemma sidePath_image (k : Fin 3) : sidePath k '' Ioo 0 1 = stdTriangleSide k := by
  rw [stdTriangleSide, openSegment_eq_image]
  rfl

lemma sidePath_injective (k : Fin 3) : Function.Injective (sidePath k) := fun s u e => by
  have e' : (1 - s) • stdTriangleVertex k + s • stdTriangleVertex (k + 1) =
      (1 - u) • stdTriangleVertex k + u • stdTriangleVertex (k + 1) := e
  have e₀ := congrArg (fun v => v 0) e'
  have e₁ := congrArg (fun v => v 1) e'
  fin_cases k <;> simp [stdTriangleVertex, Fin.add_def] at e₀ e₁ <;> linarith

namespace IdealArc

variable {S : MarkedSurface}

/-- Near a point of an open arc the parameter is continuous. -/
lemma eventually_parameter_mem (a : IdealArc S) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {V : Set ℝ}
    (hV : IsOpen V) (htV : t ∈ V) :
    ∀ᶠ y in 𝓝 (a t), ∀ u ∈ Icc (0 : ℝ) 1, a u = y → u ∈ V := by
  have hK : IsClosed (a.toFun '' (Icc 0 1 \ V)) :=
    ((isCompact_Icc.diff hV).image_of_continuousOn (a.continuousOn.mono sdiff_subset)).isClosed
  refine eventually_of_mem (hK.isOpen_compl.mem_nhds ?_) fun y hy u hu huy =>
    by_contra fun huV => hy ⟨u, ⟨hu, huV⟩, huy⟩
  rintro ⟨u, ⟨hu, huV⟩, hut⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hu with rfl | rfl | hu'
  · exact a.notMem_marked t ht (hut ▸ a.zero_mem)
  · exact a.notMem_marked t ht (hut ▸ a.one_mem)
  · exact huV (a.injOn hu' ht hut ▸ htV)

end IdealArc

/-- A strictly monotone map of the open unit interval onto itself extends to a monotone map of the
real line which is continuous and fixes the two end points. -/
lemma exists_continuous_extension_Ioo {g : ℝ → ℝ} (hm : StrictMonoOn g (Ioo 0 1))
    (himg : g '' Ioo 0 1 = Ioo 0 1) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ EqOn φ g (Ioo 0 1) ∧ φ 0 = 0 ∧ φ 1 = 1 := by
  classical
  let φ : ℝ → ℝ := fun s => if s ≤ 0 then 0 else if 1 ≤ s then 1 else g s
  have hIoo : ∀ s, 0 < s → s < 1 → φ s = g s := fun s h₀ h₁ => by
    simp only [φ, if_neg (not_le.2 h₀), if_neg (not_le.2 h₁)]
  have hmem : ∀ s, φ s ∈ Icc (0 : ℝ) 1 := fun s => by
    simp only [φ]
    split_ifs with h₀ h₁
    exacts [left_mem_Icc.2 zero_le_one, right_mem_Icc.2 zero_le_one,
      Ioo_subset_Icc_self (himg.subset ⟨s, ⟨not_le.1 h₀, not_le.1 h₁⟩, rfl⟩)]
  have hmono : Monotone φ := fun s u hsu => by
    rcases le_or_gt s 0 with hs | hs
    · simpa [φ, hs] using (hmem u).1
    rcases le_or_gt 1 u with hu | hu
    · simpa [φ, hu, show ¬u ≤ 0 by linarith] using (hmem s).2
    rw [hIoo s hs (hsu.trans_lt hu), hIoo u (hs.trans_le hsu) hu]
    exact hm.monotoneOn ⟨hs, hsu.trans_lt hu⟩ ⟨hs.trans_le hsu, hu⟩ hsu
  let ψ : ℝ → Icc (0 : ℝ) 1 := fun s => ⟨φ s, hmem s⟩
  have hψm : Monotone ψ := fun s u h => hmono h
  have hψs : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hy with rfl | rfl | hy'
    · exact ⟨0, Subtype.ext (by simp [ψ, φ])⟩
    · exact ⟨1, Subtype.ext (by simp [ψ, φ])⟩
    · obtain ⟨s, hs, rfl⟩ := himg.symm.subset hy'
      exact ⟨s, Subtype.ext (hIoo s hs.1 hs.2)⟩
  exact ⟨φ, (continuous_subtype_val.comp (hψm.continuous_of_surjective hψs)).continuousOn,
    fun s hs => hIoo s hs.1 hs.2, by simp [φ], by simp [φ]⟩

namespace IdealTriangulation

variable {S : MarkedSurface}

/-- On a side of a face the face map is the edge in a continuous parameter, end points going to end
points. -/
theorem exists_side_parameter (T : IdealTriangulation S) (f : Fin T.numFaces) (k : Fin 3) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      (φ 0 = 0 ∨ φ 0 = 1) ∧ (φ 1 = 0 ∨ φ 1 = 1) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, T.edge (T.side f k) (φ s) = T.face f (sidePath k s) := by
  let a := T.edge (T.side f k)
  let h : ℝ → S.carrier := fun s => T.face f (sidePath k s)
  have hc : ContinuousOn h (Icc 0 1) := (T.face_continuousOn f).comp
    (continuous_sidePath k).continuousOn fun s hs => sidePath_mem_stdTriangle k hs
  have himg : h '' Ioo 0 1 = a.inner := by
    rw [← (T.face_side f k).image_eq, ← sidePath_image, image_image]
  have hinj : InjOn h (Ioo 0 1) := (T.face_side f k).injOn.comp
    ((sidePath_injective k).injOn) fun s hs => sidePath_image k ▸ mem_image_of_mem _ hs
  let g : ℝ → ℝ := fun s => Function.invFunOn a.toFun (Ioo 0 1) (h s)
  have hg : ∀ s ∈ Ioo (0 : ℝ) 1, g s ∈ Ioo (0 : ℝ) 1 ∧ a (g s) = h s := fun s hs =>
    have he : ∃ u ∈ Ioo (0 : ℝ) 1, a.toFun u = h s := himg.subset ⟨s, hs, rfl⟩
    ⟨Function.invFunOn_mem he, Function.invFunOn_eq he⟩
  have hgc : ContinuousOn g (Ioo 0 1) := fun y hy => by
    refine tendsto_nhds.2 fun V hV huV => ?_
    have := ((hc y (Ioo_subset_Icc_self hy)).mono Ioo_subset_Icc_self).eventually
      ((hg y hy).2 ▸ a.eventually_parameter_mem (hg y hy).1 hV huV)
    filter_upwards [this, self_mem_nhdsWithin] with s hs hs'
    exact hs (g s) (Ioo_subset_Icc_self (hg s hs').1) (hg s hs').2
  have hgi : InjOn g (Ioo 0 1) := fun s hs u hu e =>
    hinj hs hu (by rw [← (hg s hs).2, ← (hg u hu).2, e])
  have hgimg : g '' Ioo 0 1 = Ioo 0 1 := by
    refine Subset.antisymm (MapsTo.image_subset fun s hs => (hg s hs).1) fun t ht => ?_
    obtain ⟨s, hs, hst⟩ : a t ∈ h '' Ioo 0 1 := himg.symm.subset ⟨t, ht, rfl⟩
    exact ⟨s, hs, a.injOn (hg s hs).1 ht ((hg s hs).2.trans hst)⟩
  obtain ⟨φ, hφc, hφe, hφm, hφ₀, hφ₁⟩ : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧
      EqOn φ g (Ioo 0 1) ∧ MapsTo φ (Icc 0 1) (Icc 0 1) ∧
      (φ 0 = 0 ∨ φ 0 = 1) ∧ (φ 1 = 0 ∨ φ 1 = 1) := by
    suffices key : ∃ φ : ℝ → ℝ, ContinuousOn φ (Icc 0 1) ∧ EqOn φ g (Ioo 0 1) ∧
        (φ 0 = 0 ∨ φ 0 = 1) ∧ (φ 1 = 0 ∨ φ 1 = 1) by
      obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := key
      refine ⟨φ, h₁, h₂, fun s hs => ?_, h₃, h₄⟩
      rcases eq_endpoints_or_mem_Ioo_of_mem_Icc hs with rfl | rfl | hs'
      · rcases h₃ with e | e <;> simp [e]
      · rcases h₄ with e | e <;> simp [e]
      · exact h₂ hs' ▸ Ioo_subset_Icc_self (hg s hs').1
    rcases hgc.strictMonoOn_of_injOn_Ioo zero_lt_one hgi with hm | hm
    · obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := exists_continuous_extension_Ioo hm hgimg
      exact ⟨φ, h₁, h₂, .inl h₃, .inr h₄⟩
    · obtain ⟨φ, h₁, h₂, h₃, h₄⟩ := exists_continuous_extension_Ioo (g := fun s => 1 - g s)
        (fun s hs u hu hsu => by simpa using hm hs hu hsu) (by
          rw [← image_image (fun y => 1 - y) g, hgimg, image_const_sub_Ioo]
          simp)
      exact ⟨fun s => 1 - φ s, continuousOn_const.sub h₁, fun s hs => by simp [h₂ hs],
        .inr (by simp [h₃]), .inl (by simp [h₄])⟩
  refine ⟨φ, hφc, hφm, hφ₀, hφ₁, ?_⟩
  have he : EqOn (fun s => a (φ s)) h (Ioo 0 1) := fun s hs => by
    simpa [hφe hs] using (hg s hs).2
  exact he.of_subset_closure (a.continuousOn.comp hφc hφm) hc Ioo_subset_Icc_self
    (closure_Ioo (zero_ne_one' ℝ)).ge

/-- The vertices of the faces are marked points. -/
theorem face_vertex_mem_marked (T : IdealTriangulation S) (f : Fin T.numFaces) (k : Fin 3) :
    T.face f (stdTriangleVertex k) ∈ S.marked := by
  obtain ⟨φ, -, -, h₀, -, he⟩ := T.exists_side_parameter f k
  rw [show stdTriangleVertex k = sidePath k 0 by simp [sidePath],
    ← he 0 (left_mem_Icc.2 zero_le_one)]
  rcases h₀ with e | e <;> rw [e]
  exacts [(T.edge _).zero_mem, (T.edge _).one_mem]

end IdealTriangulation

end Port

end
