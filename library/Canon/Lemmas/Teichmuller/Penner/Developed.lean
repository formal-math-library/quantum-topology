/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Teichmuller.Penner.Horoball
import Canon.Lemmas.Teichmuller.Penner.ModelCover
import Canon.Lemmas.Teichmuller.Penner.Rigidity

/-!
# The universal cover developed by horocycle vectors

Let the cusps of a triangulation on a Farey set carry vectors of the plane in the cyclic order of
the cusps, the lambda lengths along the edges lying between two positive bounds.  Then the
universal cover is homeomorphic to the upper half-plane, every cusp going to the small horoballs
of its vector and every deck transformation to the matrix that moves the vectors as it moves
their cusps.

## Main statements

* `Teichmuller.sbtw_of_vecDet3_pos`: three vectors in order come from three cusps in order.
* `Teichmuller.exists_corner_horoSide_nonpos`: every point lies in a lifted triangle.
* `Teichmuller.exists_homeomorph_developed`: the developing homeomorphism.
-/

open UpperHalfPlane Topology Filter Surface Surface.IdealRealization FareySet
  FareySet.IdealTriangulation
open scoped MatrixGroups

namespace Teichmuller

/-- Multiplying the vectors of an ideal triangle by signs does not move its points. -/
theorem kleinTri_congr_of_eq_or_neg {U V W U' V' W' : ℝ × ℝ} (hU : U' = U ∨ U' = -U)
    (hV : V' = V ∨ V' = -V) (hW : W' = W ∨ W' = -W) (a b c : ℝ) :
    kleinTri U' V' W' a b c = kleinTri U V W a b c := by
  unfold kleinTri
  rcases hU with rfl | rfl <;> rcases hV with rfl | rfl <;> rcases hW with rfl | rfl <;>
    simp only [Prod.fst_neg, Prod.snd_neg, neg_sq, neg_mul, mul_neg, neg_neg]

variable {S E : Type*} [TopologicalSpace S] [TopologicalSpace E] {G : Type*} {C : Type*} [Group G]
  [CircularOrder C] [MulAction G C] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} {T : IdealTriangulation G p cusp ι}
  {u : C → ℝ × ℝ}

/-- Three cusps spanning edges whose vectors are in counterclockwise order form a corner. -/
theorem sbtw_of_vecDet3_pos
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) {a b c : C}
    (hab : T.IsEdge s(a, b)) (h : 0 < vecDet3 (u a) (u b) (u c)) : sbtw a b c := by
  obtain ⟨h1, h2, h3⟩ := vecDet3_ne_zero h
  have ne : ∀ x y, vecDet (u x) (u y) ≠ 0 → x ≠ y := fun x y h e =>
    h (by rw [e]; simp [vecDet, mul_comm])
  refine (sbtw_or_sbtw (ne a b h1) (ne c a h3).symm (ne b c h2)).resolve_right fun h' => ?_
  have := hu a b c hab h'
  simp only [vecDet3, vecDet] at h this
  linarith

/-- Beyond every edge there is a triangle, in counterclockwise order. -/
theorem exists_face_beyond (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) (p q : C)
    (h : T.IsEdge s(p, q)) :
    ∃ c, T.IsEdge s(p, c) ∧ T.IsEdge s(c, q) ∧ 0 < vecDet3 (u q) (u p) (u c) := by
  obtain ⟨c, hc⟩ := hin p q h
  obtain ⟨z, hz, h1, h2⟩ := T.exists_face h hc
  refine ⟨z, h1, h2, ?_⟩
  rw [← vecDet3_rotate]
  exact hu p q z h hz

/-- The three edges of a triangle in counterclockwise order give a corner. -/
theorem isCorner_of_vecDet3_pos
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) {a b c : C}
    (hba : T.IsEdge s(b, a)) (hbc : T.IsEdge s(b, c)) (hca : T.IsEdge s(c, a))
    (h : 0 < vecDet3 (u a) (u b) (u c)) : IsCorner T.label a b c :=
  ⟨sbtw_of_vecDet3_pos hu (T.isEdge_comm.mp hba) h, T.isEdge_comm.mp hba, hbc, hca⟩

variable {m M : ℝ}

/-- **Every point lies in a lifted triangle.** -/
theorem exists_corner_horoSide_nonpos (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) (hm : 0 < m)
    (hlo : ∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|)
    (hhi : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M) (z : ℍ) :
    ∃ a b c, IsCorner T.label a b c ∧ horoSide z (u a) (u b) ≤ 0 ∧
      horoSide z (u b) (u c) ≤ 0 ∧ horoSide z (u c) (u a) ≤ 0 := by
  obtain ⟨a₀, -⟩ := T.exists_three
  obtain ⟨v, x, y, hc, -⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
    T.exists_crosses T.exists_three a₀
  by_cases hall : horoSide z (u v) (u x) ≤ 0 ∧ horoSide z (u x) (u y) ≤ 0 ∧
      horoSide z (u y) (u v) ≤ 0
  · exact ⟨v, x, y, hc, hall⟩
  obtain ⟨p, q, hpq, hside⟩ : ∃ p q, T.IsEdge s(p, q) ∧ 0 < horoSide z (u p) (u q) := by
    by_contra hno
    push Not at hno
    exact hall ⟨hno _ _ hc.2.1, hno _ _ hc.2.2.1, hno _ _ hc.2.2.2⟩
  obtain ⟨a, b, c, h1, h2, h3, h4, h5⟩ := exists_triangle_horoSide_nonpos
    (E := fun a b => T.IsEdge s(a, b)) (exists_face_beyond hin hu) hm hlo hhi z hpq hside
  exact ⟨a, b, c, isCorner_of_vecDet3_pos hu h1 h2 h3 h4, h5⟩

/-- The lifted faces of a section are counterclockwise triangles of vectors. -/
theorem _root_.FareySet.IsFaceSection.vecDet3_cornerVertex_pos [IsFareyAction G C]
    {T : IdealTriangulation G p cusp ι} {n : ℕ} {c0 : Fin n → C × C × C}
    (hsec : IsFaceSection G T.label c0)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b))
    (q : G × Fin n) : 0 < vecDet3 (u (cornerVertex (q.1 • c0 q.2) 0))
      (u (cornerVertex (q.1 • c0 q.2) 1)) (u (cornerVertex (q.1 • c0 q.2) 2)) := by
  obtain ⟨h1, -, -, h4⟩ := hsec.isCorner_cornerAt q 0
  exact hu _ _ _ (T.isEdge_comm.mp h4) h1

/-- The developing homeomorphism over a given identification of the universal cover with the
lifted faces, which it takes to the triangles of vectors. -/
theorem exists_homeomorph_developed_of [IsFareyAction G C] (T : IdealTriangulation G p cusp ι)
    (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) (hm : 0 < m)
    (hlo : ∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|)
    (hhi : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M) {n : ℕ} {c0 : Fin n → C × C × C}
    (hsec : IsFaceSection G T.label c0) (Θ : IdealRealization (liftedSide G c0) ≃ₜ E)
    (hsurj : ∀ v x y, IsCorner T.label v x y →
      ∃ (q : G × Fin n) (k : Fin 3), cornerAt (q.1 • c0 q.2) k = (v, x, y))
    (hΘG : ∀ (g : G) x, Θ (g • x) = g • Θ x)
    (hΘc : ∀ c, map Θ (hsec.isVertexLabelling.cusp c) = cusp c)
    (hpos : ∀ q : G × Fin n, 0 < vecDet3 (u (cornerVertex (q.1 • c0 q.2) 0))
      (u (cornerVertex (q.1 • c0 q.2) 1)) (u (cornerVertex (q.1 • c0 q.2) 2))) :
    ∃ Φ : E ≃ₜ ℍ, (∀ q y, Φ (Θ (IdealRealization.mk _ q y)) =
      kleinFace (fun q k => u (cornerVertex (q.1 • c0 q.2) k)) hpos q y) ∧ (∀ c, map Φ (cusp c) = comap (fun z => horoHeight z (u c)) (𝓝 0)) ∧
      ∀ (g : G) (N : SL(2, ℝ)), (∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) →
        ∀ e, Φ (g • e) = N • Φ e := by
  set vert : G × Fin n → Fin 3 → C := fun q k => cornerVertex (q.1 • c0 q.2) k
  have hV : IsVertexLabelling (liftedSide G c0) vert := hsec.isVertexLabelling
  have hcor : ∀ q k, IsCorner T.label (vert q k) (vert q (k + 1)) (vert q (k + 2)) := by
    intro q k
    have h := hsec.isCorner_cornerAt q k
    fin_cases k <;> exact h
  have hedge : ∀ q k, T.IsEdge s(vert q k, vert q (k + 1)) := fun q k => (hcor q k).2.1
  have hsep : ∀ f g, f ≠ g → ∃ k, ∀ j, vert g j = vert f k ∨ vert g j = vert f (k + 1) ∨
      0 < vecDet3 (u (vert f k)) (u (vert g j)) (u (vert f (k + 1))) := by
    intro f g hfg
    obtain ⟨k, hk⟩ := hsec.exists_side_separating T.label_eq_none_of_isDiag hfg
    exact ⟨k, fun j => (hk j).imp_right (Or.imp_right fun h => hu _ _ _ (hedge f k) h)⟩
  have hside : ∀ f g k l, vert f k = vert g (l + 1) → vert f (k + 1) = vert g l →
      liftedSide G c0 f k = liftedSide G c0 g l := by
    intro f g k l e1 e2
    change s(vert f k, vert f (k + 1)) = s(vert g l, vert g (l + 1))
    rw [e1, e2]
    exact Sym2.eq_swap
  -- a lifted face at a given corner
  have hlist : ∀ a b c, IsCorner T.label a b c →
      ∃ q k, vert q k = a ∧ vert q (k + 1) = b ∧ vert q (k + 2) = c := by
    intro a b c h
    obtain ⟨q, k, hq⟩ := hsurj a b c h
    refine ⟨q, k, ?_⟩
    fin_cases k <;> exact ⟨congrArg Prod.fst hq, congrArg (fun x : C × C × C => x.2.1) hq,
      congrArg (fun x : C × C × C => x.2.2) hq⟩
  have hfull : ∀ f k, ∃ g l, (f, k) ≠ (g, l) ∧ liftedSide G c0 f k = liftedSide G c0 g l := by
    intro f k
    obtain ⟨d, hd⟩ := hin _ _ (hedge f k)
    obtain ⟨z, hz, h1, h2⟩ := T.exists_face (hedge f k) hd
    obtain ⟨g, l, e1, e2, -⟩ := hlist (vert f (k + 1)) (vert f k) z
      ⟨sbtw_cyclic_right hz, T.isEdge_comm.mp (hedge f k), h1, h2⟩
    refine ⟨g, l, fun e => ?_, hside f g k l e2.symm e1.symm⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ e
    exact hV.ne_add_one f k e1
  have hall : ∀ q k (z : ℍ), horoSide z (u (vert q k)) (u (vert q (k + 1))) ≤ 0 →
      horoSide z (u (vert q (k + 1))) (u (vert q (k + 2))) ≤ 0 →
      horoSide z (u (vert q (k + 2))) (u (vert q k)) ≤ 0 →
      ∀ i, horoSide z (u (vert q i)) (u (vert q (i + 1))) ≤ 0 := by
    intro q k z h1 h2 h3 i
    fin_cases k <;> fin_cases i <;> simp at h1 h2 h3 ⊢ <;> assumption
  have hcover : ∀ z : ℍ, ∃ q, ∀ k, horoSide z (u (vert q k)) (u (vert q (k + 1))) ≤ 0 := by
    intro z
    obtain ⟨a, b, c, hc, h1, h2, h3⟩ := exists_corner_horoSide_nonpos hin hu hm hlo hhi z
    obtain ⟨q, k, rfl, rfl, rfl⟩ := hlist a b c hc
    exact ⟨q, hall q k z h1 h2 h3⟩
  obtain ⟨Ψ, hΨ⟩ := exists_homeomorph_kleinFace hV u hpos hsep hside hfull hcover
  refine ⟨Θ.symm.trans Ψ, fun q y => ?_, fun c => ?_, fun g N hN e => ?_⟩
  · change Ψ (Θ.symm (Θ _)) = _
    rw [Homeomorph.symm_apply_apply, hΨ]
  · have hm' : map Θ.symm (cusp c) = hV.cusp c := by
      rw [← hΘc c, map_map, Homeomorph.symm_comp_self, map_id]
    change map (Ψ ∘ Θ.symm) (cusp c) = _
    rw [← map_map, hm']
    obtain ⟨v, x, y, hvxy, hc⟩ := exists_isCorner_of_cusp T.not_crosses T.finite_crosses
      T.exists_crosses T.exists_three c
    obtain ⟨d, hd⟩ : ∃ d, T.IsEdge s(c, d) := by
      rcases hc with rfl | rfl | rfl
      exacts [⟨x, hvxy.2.1⟩, ⟨y, hvxy.2.2.1⟩, ⟨v, hvxy.2.2.2⟩]
    have hM : 0 < M := hm.trans_le ((hlo c d hd).trans (hhi c d hd))
    refine map_cusp_eq_comap_horoHeight hV hpos Ψ hΨ hm (fun f k => hlo _ _ (hedge f k))
      (fun f k => hhi _ _ (hedge f k)) (δ := 2 * m ^ 2 / M) (by positivity) fun z hz => ?_
    obtain ⟨a, b, b', h1, h2, h3, hv, h4, h5, h6, h7⟩ := exists_triangle_at_of_horoHeight_lt
      (E := fun a b => T.IsEdge s(a, b)) (exists_face_beyond hin hu) hm hlo hhi z hd
      (T.isEdge_comm.mp hd) ((lt_div_iff₀ hM).1 hz)
    obtain ⟨q, k, e1, e2, e3⟩ := hlist a b b' (isCorner_of_vecDet3_pos hu h1 h2 h3 h4)
    subst e1 e2 e3
    rcases hv with hv | hv
    · exact ⟨q, k, hv, hall q k z h5 h6 h7⟩
    · exact ⟨q, k + 1, hv, hall q k z h5 h6 h7⟩
  · obtain ⟨⟨q, y⟩, hqy⟩ := Quot.exists_rep (Θ.symm e)
    have hg : Θ.symm (g • e) = g • Θ.symm e := Θ.injective (by
      rw [Homeomorph.apply_symm_apply, hΘG, Homeomorph.apply_symm_apply])
    change Ψ (Θ.symm (g • e)) = N • Ψ (Θ.symm e)
    rw [hg, ← hqy]
    change Ψ (IdealRealization.mk _ (g * q.1, q.2) y) = N • Ψ (IdealRealization.mk _ q y)
    rw [hΨ, hΨ]
    apply UpperHalfPlane.ext
    have hv : ∀ k, vert (g * q.1, q.2) k = g • vert q k := fun k => by
      simp only [vert, mul_smul, cornerVertex_smul]
    obtain ⟨d1, d2, d3⟩ := vecDet3_ne_zero (hpos q)
    have hs := idealTriangle_sum_three y.2
    rw [smul_kleinTri N d1 d2 d3 (idealTriangle_nonneg y.2 0) (idealTriangle_nonneg y.2 1)
      (idealTriangle_nonneg y.2 2) (by have := idealTriangle_lt_one y.2 2; linarith)
      (by have := idealTriangle_lt_one y.2 0; linarith)
      (by have := idealTriangle_lt_one y.2 1; linarith) (z := kleinFace _ hpos q y) rfl]
    change kleinTri (u (vert (g * q.1, q.2) 0)) (u (vert (g * q.1, q.2) 1))
      (u (vert (g * q.1, q.2) 2)) _ _ _ = _
    simp only [hv]
    exact (kleinTri_congr_of_eq_or_neg (hN _) (hN _) (hN _) _ _ _).symm

/-- **The developing homeomorphism.** -/
theorem exists_homeomorph_developed [IsFareyAction G C] (T : IdealTriangulation G p cusp ι)
    (hin : ∀ a b, T.IsEdge s(a, b) → ∃ c, sbtw a c b)
    (hu : ∀ a b c, T.IsEdge s(a, b) → sbtw a c b → 0 < vecDet3 (u a) (u c) (u b)) (hm : 0 < m)
    (hlo : ∀ a b, T.IsEdge s(a, b) → m ≤ |vecDet (u a) (u b)|)
    (hhi : ∀ a b, T.IsEdge s(a, b) → |vecDet (u a) (u b)| ≤ M) :
    ∃ Φ : E ≃ₜ ℍ, (∀ c, map Φ (cusp c) = comap (fun z => horoHeight z (u c)) (𝓝 0)) ∧
      ∀ (g : G) (N : SL(2, ℝ)), (∀ c, mobVec N (u c) = u (g • c) ∨ mobVec N (u c) = -u (g • c)) →
        ∀ e, Φ (g • e) = N • Φ e := by
  obtain ⟨n, T₀, c0, hsec, Θ, hsurj, -, -, hΘG, hΘc⟩ := T.exists_homeomorph_modelCover
  obtain ⟨Φ, -, hΦ⟩ := exists_homeomorph_developed_of T hin hu hm hlo hhi hsec Θ hsurj hΘG hΘc
    (hsec.vecDet3_cornerVertex_pos hu)
  exact ⟨Φ, hΦ⟩

end Teichmuller
