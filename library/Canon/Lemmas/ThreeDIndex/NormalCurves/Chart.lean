/-
The truncation triangles of an ideal triangulation in the coordinates of the faces.
-/
import Canon.Lemmas.NormalSurface.PermPoint
import Canon.Lemmas.NormalSurface.Skeleton.Face
import Canon.Lemmas.SpineCalculus.Peripheral.Triangle
import Canon.Lemmas.ThreeDIndex.Gluing

/-!
# Truncation triangles in the coordinates of faces

The truncation triangle at the vertex `a` of a tetrahedron is parallel to the face opposite to `a`,
so it has the barycentric coordinates of that face.  Points inside a truncation triangle lie in no
other triangle and a point inside a side lies in just one other place, on the neighbouring side.

## Main definitions

* `TuraevViro.GluedTetrahedra.triangleChart`: a truncation triangle in the coordinates of a face.

## Main results

* `TuraevViro.GluedTetrahedra.triangleChart_glue`: glued points.
* `TuraevViro.GluedTetrahedra.triangleChart_eq_of_interior`,
  `TuraevViro.GluedTetrahedra.triangleChart_eq_of_side`: no other points are glued.
-/

noncomputable section

open Set SpineCalculus NormalSurface

namespace TuraevViro.GluedTetrahedra

/-- The point of the truncation triangle at `a` with given barycentric coordinates in the opposite
face. -/
def cutPoint (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) : trianglePoints a :=
  ⟨fun i => if i = a then 2 / 3 else ((x : Fin 4 → ℝ) i + (x : Fin 4 → ℝ) a / 3) / 3, by
    refine ⟨⟨fun i => ?_, ?_⟩, if_pos rfl⟩
    · dsimp only
      have h₁ := coord_nonneg x i
      have h₂ := coord_nonneg x a
      split_ifs <;> positivity
    · have h := coord_sum x
      rw [Fin.sum_univ_succAbove _ a] at h ⊢
      simp only [if_pos, Fin.succAbove_ne, if_false, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin]
      rw [show ∑ i : Fin 3, (x : Fin 4 → ℝ) (a.succAbove i) = 1 - (x : Fin 4 → ℝ) a by linarith]
      norm_num⟩

theorem cutPoint_apply {a : Fin 4} {x : stdSimplex ℝ (Fin 4)} (hx : x ∈ faceSet a) {i : Fin 4}
    (hi : i ≠ a) : (cutPoint a x).1 i = (x : Fin 4 → ℝ) i / 3 := by
  show (if i = a then _ else _) = _
  rw [if_neg hi, show (x : Fin 4 → ℝ) a = 0 from hx, zero_div, add_zero]

theorem continuous_cutPoint (a : Fin 4) : Continuous (cutPoint a) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  by_cases h : i = a
  · simp only [h, if_true]
    exact continuous_const
  · simp only [h, if_false]
    have hc (j : Fin 4) : Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) j :=
      (continuous_apply j).comp continuous_subtype_val
    exact ((hc i).add ((hc a).div_const 3)).div_const 3

/-- Every point of the truncation triangle has coordinates in the face. -/
theorem exists_cutPoint_eq {a : Fin 4} (y : trianglePoints a) :
    ∃ x ∈ faceSet a, cutPoint a x = y := by
  have hs : ∑ i, (fun i => if i = a then 0 else 3 * y.1 i) i = 1 := by
    have h := y.2.1.2
    rw [Fin.sum_univ_succAbove _ a, y.2.2] at h
    rw [Fin.sum_univ_succAbove _ a]
    simp only [if_pos, Fin.succAbove_ne, if_false, ← Finset.mul_sum]
    linarith
  let x : stdSimplex ℝ (Fin 4) := ⟨fun i => if i = a then 0 else 3 * y.1 i, fun i => by
    dsimp only
    have := y.2.1.1 i
    split_ifs <;> positivity, hs⟩
  have hx : x ∈ faceSet a := show (if a = a then _ else _) = (0 : ℝ) from if_pos rfl
  refine ⟨x, hx, Subtype.ext (funext fun i => ?_)⟩
  by_cases h : i = a
  · rw [h]
    exact (cutPoint a x).2.2.trans y.2.2.symm
  · rw [cutPoint_apply hx h]
    show (if i = a then _ else _) / 3 = _
    rw [if_neg h]
    ring

theorem injOn_cutPoint (a : Fin 4) : InjOn (cutPoint a) (faceSet a) := fun x hx y hy h => by
  refine DFunLike.ext _ _ fun i => ?_
  by_cases hi : i = a
  · rw [hi]
    exact (show (x : Fin 4 → ℝ) a = 0 from hx).trans (show (y : Fin 4 → ℝ) a = 0 from hy).symm
  · have := congrFun (congrArg Subtype.val h) i
    rw [cutPoint_apply hx hi, cutPoint_apply hy hi] at this
    linarith

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- The truncation triangle at the vertex `a` of `t` in the barycentric coordinates of the face
opposite to `a`. -/
def triangleChart (t : T.Tet) (a : Fin 4) : C(stdSimplex ℝ (Fin 4), M) where
  toFun x := surfaceMap T ⟨(t, a), cutPoint a x⟩
  continuous_toFun := (surfaceMap T).continuous.comp
    ((continuous_sigmaMk (σ := fun z : T.Tet × Fin 4 => trianglePoints z.2) (i := (t, a))).comp
      (continuous_cutPoint a))

variable {T}

/-- Relabelled coordinates in the truncation triangle. -/
theorem cutPoint_permPoint (σ : Equiv.Perm (Fin 4)) (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    (cutPoint (σ a) (permPoint σ x)).1 = (cutPoint a x).1 ∘ σ.symm := by
  funext i
  obtain ⟨i, rfl⟩ := σ.surjective i
  show (if σ i = σ a then _ else _) = if σ.symm (σ i) = a then _ else _
  simp only [σ.injective.eq_iff, σ.symm_apply_apply, permPoint_apply]

/-- **Glued points.**  The points of a side correspond to those of the neighbouring side. -/
theorem triangleChart_glue {t : T.Tet} {a b : Fin 4} {x : stdSimplex ℝ (Fin 4)}
    (hab : a ≠ b) (hxa : x ∈ faceSet a) (hxb : (x : Fin 4 → ℝ) b = 0) :
    T.triangleChart (T.neighbourSide t b).1 (T.gluingPerm t b a) (permPoint (T.gluingPerm t b) x) =
      T.triangleChart t a x := by
  obtain ⟨f, s, h⟩ := T.exists_side_eq (t, b)
  obtain ⟨rfl, rfl⟩ : (T.side (f, s)).1 = t ∧ (T.side (f, s)).2 = b := by simp [h]
  have h0 : (cutPoint a x).1 (T.side (f, s)).2 = 0 := by
    rw [cutPoint_apply hxa hab.symm, hxb, zero_div]
  cases s
  · rw [gluingPerm_side_false, neighbourSide_side_false]
    exact (surfaceMap_glue f a _ _ h0 (cutPoint_permPoint _ a x)).symm
  · rw [gluingPerm_side_true, neighbourSide_side_true]
    obtain ⟨a, rfl⟩ := (T.perm f).surjective a
    obtain ⟨x, rfl⟩ := (permPoint (T.perm f)).surjective x
    rw [Equiv.symm_apply_apply, show permPoint (T.perm f).symm (permPoint (T.perm f) x) = x from
      (permPoint (T.perm f)).symm_apply_apply x]
    refine surfaceMap_glue f a _ _ ?_ (cutPoint_permPoint _ a x)
    rw [← h0, cutPoint_permPoint, ← T.perm_apex]
    exact congrArg _ ((T.perm f).symm_apply_apply _).symm

/-- Points inside a truncation triangle lie in no other triangle. -/
theorem triangleChart_eq_of_interior {t t' : T.Tet} {a a' : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ faceSet a) (hy : y ∈ faceSet a') (hi : ∀ i, i ≠ a → (x : Fin 4 → ℝ) i ≠ 0)
    (h : T.triangleChart t a x = T.triangleChart t' a' y) : t = t' ∧ a = a' ∧ x = y := by
  classical
  have h1 := eq_of_surfaceMap_eq
    (fun p : SurfacePoint T => if ∀ i, p.2.1 i ≠ 0 then some p else none)
    (fun f a x y _ h0 hy => by
      have h1 : y.1 (T.perm f (T.side (f, false)).2) = 0 := by
        rw [hy, Function.comp_apply, Equiv.symm_apply_apply, h0]
      exact (if_neg fun h => h _ h0).trans (if_neg fun h => h _ h1).symm) h
  have h2 : ∀ i, (cutPoint a x).1 i ≠ 0 := fun i => by
    by_cases hia : i = a
    · rw [hia, (cutPoint a x).2.2]
      norm_num
    · rw [cutPoint_apply hx hia]
      exact div_ne_zero (hi i hia) three_ne_zero
  simp only [if_pos h2] at h1
  split_ifs at h1 with h3
  have h4 := Option.some.inj h1
  obtain ⟨rfl, rfl⟩ : t = t' ∧ a = a' := Prod.ext_iff.1 (congrArg Sigma.fst h4)
  exact ⟨rfl, rfl, injOn_cutPoint a hx hy (eq_of_heq (Sigma.mk.inj h4).2)⟩

/-- A point inside a side lies in one other place only, on the neighbouring side. -/
theorem triangleChart_eq_of_side {t t' : T.Tet} {a a' b : Fin 4} {x y : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ faceSet a) (hy : y ∈ faceSet a') (hba : b ≠ a) (hb : (x : Fin 4 → ℝ) b = 0)
    (hi : ∀ i, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i ≠ 0)
    (h : T.triangleChart t a x = T.triangleChart t' a' y) :
    (t = t' ∧ a = a' ∧ x = y) ∨ (T.neighbourSide t b).1 = t' ∧ T.gluingPerm t b a = a' ∧
      permPoint (T.gluingPerm t b) x = y := by
  let tri : SurfacePoint T → T.Tet × Fin 4 × (Fin 4 → ℝ) := fun p => (p.1.1, p.1.2, p.2.1)
  let across : Fin 4 → T.Tet × Fin 4 × (Fin 4 → ℝ) → T.Tet × Fin 4 × (Fin 4 → ℝ) := fun c p =>
    ((T.neighbourSide p.1 c).1, T.gluingPerm p.1 c p.2.1, p.2.2 ∘ (T.gluingPerm p.1 c).symm)
  have h1 := eq_of_surfaceMap_eq (fun p : SurfacePoint T => {z | (∃! c, p.2.1 c = 0) ∧
    (z = tri p ∨ ∃ c, p.2.1 c = 0 ∧ z = across c (tri p))}) (fun f a x y _ h0 hy => by
      have h1 : y.1 (T.side (f, true)).2 = 0 := by
        rw [hy, Function.comp_apply, ← T.perm_apex, Equiv.symm_apply_apply, h0]
      have h2 : across (T.side (f, false)).2 (tri ⟨((T.side (f, false)).1, a), x⟩) =
          tri ⟨((T.side (f, true)).1, T.perm f a), y⟩ := by
        simp only [across, tri, neighbourSide_side_false, gluingPerm_side_false, hy]
      have h3 : across (T.side (f, true)).2 (tri ⟨((T.side (f, true)).1, T.perm f a), y⟩) =
          tri ⟨((T.side (f, false)).1, a), x⟩ := by
        simp only [across, tri, neighbourSide_side_true, gluingPerm_side_true, hy,
          Equiv.symm_apply_apply, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
          Function.comp_id]
      have h4 : (∃! c, x.1 c = 0) ↔ ∃! c, y.1 c = 0 := by
        rw [hy]
        exact ((T.perm f).symm.bijective.existsUnique_iff (p := fun c => x.1 c = 0))
      ext z
      rw [mem_ofPred_eq, mem_ofPred_eq, ← h4]
      refine and_congr_right fun hu => ?_
      have h5 : (∃ c, x.1 c = 0 ∧ z = across c (tri ⟨((T.side (f, false)).1, a), x⟩)) ↔
          z = tri ⟨((T.side (f, true)).1, T.perm f a), y⟩ := by
        refine ⟨fun ⟨c, hc, hz⟩ => ?_, fun hz => ⟨_, h0, hz.trans h2.symm⟩⟩
        rw [hz, hu.unique hc h0, h2]
      have h6 : (∃ c, y.1 c = 0 ∧ z = across c (tri ⟨((T.side (f, true)).1, T.perm f a), y⟩)) ↔
          z = tri ⟨((T.side (f, false)).1, a), x⟩ := by
        refine ⟨fun ⟨c, hc, hz⟩ => ?_, fun hz => ⟨_, h1, hz.trans h3.symm⟩⟩
        rw [hz, (h4.1 hu).unique hc h1, h3]
      rw [h5, h6]
      exact or_comm) h
  have h0 : (cutPoint a x).1 b = 0 := by rw [cutPoint_apply hx hba, hb, zero_div]
  have h2 : ∃! c, (cutPoint a x).1 c = 0 := by
    refine ⟨b, h0, fun c (hc : _ = 0) => ?_⟩
    by_contra hcb
    by_cases hca : c = a
    · rw [hca, (cutPoint a x).2.2] at hc
      norm_num at hc
    · rw [cutPoint_apply hx hca] at hc
      exact hi c hca hcb (by linarith)
  have h3 := (Set.ext_iff.1 h1 _).1 ⟨h2, Or.inl rfl⟩
  obtain ⟨-, h4 | ⟨c, hc, h4⟩⟩ := (Set.ext_iff.1 h1 _).2 ⟨h3.1, Or.inl rfl⟩
  · obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 h4
    obtain ⟨rfl, h6⟩ := Prod.ext_iff.1 h5
    exact Or.inl ⟨rfl, rfl, injOn_cutPoint _ hx hy (Subtype.ext h6.symm)⟩
  · obtain rfl := h2.unique hc h0
    obtain ⟨rfl, h5⟩ := Prod.ext_iff.1 h4
    obtain ⟨rfl, h6⟩ := Prod.ext_iff.1 h5
    refine Or.inr ⟨rfl, rfl, injOn_cutPoint _ ?_ hy (Subtype.ext ?_)⟩
    · exact (permPoint_apply _ x a).trans hx
    · exact (cutPoint_permPoint _ a x).trans h6.symm

end TuraevViro.GluedTetrahedra

end
