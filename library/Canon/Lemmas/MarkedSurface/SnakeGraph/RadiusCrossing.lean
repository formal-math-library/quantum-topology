/-
The crossings of the inner side of a self-folded triangle by an arc.
-/
import Canon.Lemmas.FareySet.FanCrossing
import Canon.Lemmas.MarkedSurface.SnakeGraph.CrossingVariable

/-!
# Crossings of inner sides

The lifted triangles of a crossing sequence lie along the lifted arc, which crosses every crossed
side. As the arc is simple, a crossing from a triangle back into itself, through the inner side of
a self-folded triangle, is neither first nor last, and the triangle was entered and is left
through its third side.

## Main results

* `MarkedSurface.CrossingPath.IsCrossingSequence.exists_liftedChord`: the lift.
* `MarkedSurface.CrossingPath.IsCrossingSequence.exists_prev_next`: inner sides.
-/

open Set Surface Surface.TriangleDisc FareySet FareySet.IdealTriangulation
open scoped Manifold

namespace MarkedSurface.CrossingPath.IsCrossingSequence

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) 1 S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {ι : Type*} [Finite ι]
  {T : ι → Arc (𝓡∂ 2) M} {R : Realisation o T} {γ : Arc (𝓡∂ 2) M} {d : ℕ}
  {c : CrossingPath R.triangulation.side d}
  {G C E : Type*} [Group G] [CircularOrder C] [MulAction G C] [IsFareyAction G C]
  [TopologicalSpace E] [MulAction G E]
  [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}} {cusp : C → Filter E}
  {L : FareySet.IdealTriangulation G p cusp (ι ⊕ Fin R.segmentCount)}
  {π : C × C × C → Fin R.faceCount × Fin 3}

/-- **The lift of a crossing sequence.** Its triangles lift to a chain of triangles, and a simple
pair of cusps, between the corners opposite the first and the last crossed side, crosses every
crossed side. -/
theorem exists_liftedChord (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T) (hd : 0 < d)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : FareySet.HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π) :
    ∃ (cl : Fin (d + 1) → Fin 3 → C) (s : Sym2 C),
      (∀ j k, IsCorner L.label (cl j k) (cl j (k + 1)) (cl j (k + 2)) ∧
        π (cl j k, cl j (k + 1), cl j (k + 2)) = (c.face j, k)) ∧
      (∀ j : Fin d, cl j.succ (c.entry j) = cl j.castSucc (c.exit j + 1) ∧
        cl j.succ (c.entry j + 1) = cl j.castSucc (c.exit j)) ∧
      IsSimplePair G s ∧
      (∀ j : Fin d, Crosses s s(cl j.castSucc (c.exit j), cl j.castSucc (c.exit j + 1))) ∧
      (∀ j : Fin d, (j : ℕ) = 0 → cl j.castSucc (c.exit j + 2) ∈ s) ∧
      ∀ j : Fin d, (j : ℕ) + 1 = d → cl j.succ (c.entry j + 2) ∈ s := by
  obtain ⟨Q, hQn, hQ, hret, hface, hside⟩ := h.exists_itinerary hγ
  obtain ⟨c', hc', hlink⟩ := Q.exists_liftedFaces hπ
  obtain ⟨iₛ, hiₛ⟩ := Q.start_mem
  obtain ⟨iₑ, hiₑ⟩ := Q.finish_mem
  let cl : Fin (d + 1) → Fin 3 → C := fun j => c' j
  have hcl : ∀ j k, IsCorner L.label (cl j k) (cl j (k + 1)) (cl j (k + 2)) ∧
      π (cl j k, cl j (k + 1), cl j (k + 2)) = (c.face j, k) := fun j k => by
    obtain ⟨h1, h2⟩ := hc' j (by omega) k
    exact ⟨h1, h2.trans (by rw [hface j j.2])⟩
  have hstep : ∀ j : Fin d, cl j.succ (c.entry j) = cl j.castSucc (c.exit j + 1) ∧
      cl j.succ (c.entry j + 1) = cl j.castSucc (c.exit j) := fun j => by
    obtain ⟨u, hu0, hu1, hf, hs⟩ := hside j j.2
    exact hlink j (hQn ▸ j.2) _ _ u hu0 hu1 hf hs
  have hs2 : iₛ = c.exit ⟨0, hd⟩ + 2 := by
    obtain ⟨u, hu0, hu1, hf, -⟩ := hside 0 hd
    exact Itinerary.eq_add_two_of_not_returns (hret 0 (Nat.zero_le _)) ⟨hu0.le, hu1.le⟩
      (Or.inl ⟨hiₛ.symm, hf⟩)
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  have he2 : iₑ = c.entry ⟨e, by omega⟩ + 2 := by
    obtain ⟨u, hu0, hu1, -, hs⟩ := hside e (by omega)
    refine Itinerary.eq_add_two_of_not_returns (hret (e + 1) le_rfl)
      (t := 1 - u) ⟨by linarith, by linarith⟩ (Or.inr ⟨?_, hs⟩)
    rw [← hQn]
    exact hiₑ.symm
  -- the pair of the two ends is simple
  have hsimple : IsSimplePair G s(c' 0 iₛ, c' Q.n iₑ) := by
    obtain ⟨g, u, hg, hr, h0, h1, hinj, hu⟩ :=
      Q.exists_isLiftedArc M.finite_toSet hL hc' hlink hiₛ.symm hiₑ.symm
    obtain ⟨s, hsX, -, -⟩ := exists_hasCuspPair_of_isSimpleArcCurve L hQ.1
    obtain ⟨m, hm⟩ :=
      HasCuspPair.exists_smul_eq_of_ambientIsotopic L hsX (exists_isotopy_refl _ _) hg hr h0 h1
        hinj hu
    obtain ⟨_, hsim, -⟩ := arcOrbit_eq_mk L hQ hsX
    have := hsim.map m⁻¹
    rwa [← hm, map_smul_map_smul, inv_mul_cancel, funext (one_smul G), Sym2.map_id'] at this
  rw [hs2, he2, hQn] at hsimple
  -- the ends lie on the two sides of each crossed side
  have hturn : ∀ (i j : Fin (e + 1)), (i : ℕ) + 1 = j →
      c.exit j = c.entry i + 1 ∨ c.exit j = c.entry i + 2 := fun i j hij =>
    (show ∀ a b : Fin 3, b ≠ a → a = b + 1 ∨ a = b + 2 by decide) _ _ (c.entry_ne_exit i j hij)
  have e1 : ∀ a : Fin 3, a + 1 + 1 = a + 2 ∧ a + 1 + 2 = a ∧ a + 2 + 1 = a := by decide
  have hleft : ∀ j (hj : j < e + 1), sbtw (cl ⟨j, by omega⟩ (c.exit ⟨j, hj⟩ + 1))
      (c' 0 (c.exit ⟨0, hd⟩ + 2)) (cl ⟨j, by omega⟩ (c.exit ⟨j, hj⟩)) := by
    intro j
    induction j with
    | zero => exact fun hj => (hcl ⟨0, by omega⟩ _).1.1.cyclic_left
    | succ j ih =>
      intro hj
      have hv := ih (by omega)
      obtain ⟨h1, h2⟩ := hstep ⟨j, by omega⟩
      have hcor := (hcl ⟨j + 1, by omega⟩ (c.entry ⟨j, by omega⟩)).1.1
      rw [Fin.castSucc_mk] at h1 h2
      rw [← h1, ← h2] at hv
      rcases hturn ⟨j, by omega⟩ ⟨j + 1, hj⟩ rfl with h | h <;> rw [h]
      · rw [(e1 _).1]
        exact hcor.cyclic_right.trans_left hv
      · rw [(e1 _).2.2]
        exact hv.trans_right hcor
  have hright : ∀ j (hj : j < e + 1), sbtw (cl ⟨j, by omega⟩ (c.exit ⟨j, hj⟩))
      (c' (e + 1) (c.entry ⟨e, by omega⟩ + 2)) (cl ⟨j, by omega⟩ (c.exit ⟨j, hj⟩ + 1)) := by
    intro j hj
    induction hk : e - j generalizing j with
    | zero =>
      obtain rfl : j = e := by omega
      obtain ⟨h1, h2⟩ := hstep ⟨j, hj⟩
      have hcor := (hcl ⟨j + 1, by omega⟩ (c.entry ⟨j, hj⟩)).1.1
      rw [Fin.castSucc_mk] at h1 h2
      rw [← h1, ← h2]
      exact hcor.cyclic_left
    | succ k ih =>
      have hv := ih (j + 1) (by omega) (by omega)
      obtain ⟨h1, h2⟩ := hstep ⟨j, hj⟩
      have hcor := (hcl ⟨j + 1, by omega⟩ (c.entry ⟨j, hj⟩)).1.1
      rw [Fin.castSucc_mk] at h1 h2
      rw [← h1, ← h2]
      rcases hturn ⟨j, hj⟩ ⟨j + 1, by omega⟩ rfl with h | h <;> rw [h] at hv
      · rw [(e1 _).1] at hv
        exact hv.trans_right hcor.cyclic_left
      · rw [(e1 _).2.2] at hv
        exact hcor.cyclic_left.trans_left hv
  refine ⟨cl, _, hcl, hstep, hsimple, fun j => ?_, fun j hj => ?_, fun j hj => ?_⟩
  · rw [crosses_iff]
    have h1 := hleft j j.2
    have h2 := hright j j.2
    obtain ⟨_, -, hord⟩ := exists_linearOrder_sbtw (cl j.castSucc (c.exit j))
    change sbtw (cl j.castSucc (c.exit j + 1)) _ (cl j.castSucc (c.exit j)) at h1
    change sbtw (cl j.castSucc (c.exit j)) _ (cl j.castSucc (c.exit j + 1)) at h2
    simp only [hord] at h1 h2 ⊢
    grind
  · obtain rfl : j = ⟨0, hd⟩ := Fin.ext hj
    exact Sym2.mem_mk_left _ _
  · obtain rfl : j = ⟨e, Nat.lt_succ_self e⟩ := Fin.ext (by simp only; omega)
    exact Sym2.mem_mk_right _ _

/-- **A crossing from a triangle back into itself** is neither first nor last, and the triangle
was entered and is left through its third side. -/
theorem exists_prev_next (h : c.IsCrossingSequence γ) (hγ : γ ∉ range T)
    (hπ : IsCornerMap G L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _).side π)
    (hL : FareySet.HasFaceLifts p cusp L.label
      (R.triangulation : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} _ _) π)
    {j : Fin d} (hj : c.face j.castSucc = c.face j.succ) :
    (∃ i : Fin d, (i : ℕ) + 1 = j ∧ c.entry i ≠ c.entry j) ∧
      ∃ i : Fin d, (j : ℕ) + 1 = i ∧ c.exit i ≠ c.exit j := by
  obtain ⟨cl, s, hcl, hstep, hs, hcross, hfirst, hlast⟩ :=
    h.exists_liftedChord hγ (Nat.lt_of_le_of_lt (Nat.zero_le _) j.2) hπ hL
  obtain ⟨g, hg⟩ := (hπ.eq_iff _ _ _ _ _ _ (hcl j.castSucc 0).1 (hcl j.succ 0).1).1
    ((hcl j.castSucc 0).2.trans ((hj ▸ rfl : (c.face j.castSucc, (0 : Fin 3)) = (c.face j.succ, 0)
      ).trans (hcl j.succ 0).2.symm))
  simp only [Prod.smul_mk, Prod.mk.injEq, zero_add] at hg
  have hgk : ∀ k, g • cl j.castSucc k = cl j.succ k := fun k => by
    fin_cases k
    exacts [hg.1, hg.2.1, hg.2.2]
  obtain ⟨hs1, hs2⟩ := hstep j
  have hne : c.exit j ≠ c.entry j := fun e => c.exit_ne_entry j (Prod.ext hj e)
  -- the fixed cusp and the far end of the crossed side
  obtain ⟨o, u, hsu, hgo, hgu, hu1, hu2, hu3⟩ : ∃ o u, Crosses s s(o, u) ∧ g • o = o ∧ g • u ≠ u ∧
      g • u = cl j.succ (c.entry j + 2) ∧ g⁻¹ • u = cl j.castSucc (c.exit j + 2) ∧
      ((s(cl j.succ (c.exit j), cl j.succ (c.exit j + 1)) = s(o, g • u) ∧
        s(cl j.castSucc (c.entry j), cl j.castSucc (c.entry j + 1)) = s(o, g⁻¹ • u))) := by
    have hcr := hcross j
    have hd3 : ∀ k : Fin 3, cl j.succ k ≠ cl j.succ (k + 1) := fun k =>
      (show L.IsEdge s(cl j.succ k, cl j.succ (k + 1)) from (hcl j.succ k).1.2.1).ne
    have e3 : ∀ a : Fin 3, a + 1 + 1 = a + 2 ∧ a + 1 + 2 = a ∧ a + 2 + 1 = a ∧ a + 2 + 2 = a + 1 :=
      by decide
    rcases (show ∀ a b : Fin 3, a ≠ b → b = a + 1 ∨ b = a + 2 by decide) _ _ hne with he | he <;>
      simp only [he, (e3 (c.exit j)).1, (e3 (c.exit j)).2.1, (e3 (c.exit j)).2.2.1,
        (e3 (c.exit j)).2.2.2] at hs1 hs2 ⊢
    · refine ⟨cl j.castSucc (c.exit j + 1), cl j.castSucc (c.exit j),
        by rwa [Sym2.eq_swap], by rw [hgk, hs1], ?_, hgk _, ?_, ?_, ?_⟩
      · rw [hgk, ← hs2]
        exact fun e => hd3 (c.exit j + 2) (by rw [(e3 _).2.2.1]; exact e.symm)
      · rw [inv_smul_eq_iff, hgk, hs2]
      · rw [hgk, hs1, Sym2.eq_swap]
      · rw [show g⁻¹ • cl j.castSucc (c.exit j) = cl j.castSucc (c.exit j + 2) by
          rw [inv_smul_eq_iff, hgk, hs2]]
    · refine ⟨cl j.castSucc (c.exit j), cl j.castSucc (c.exit j + 1),
        hcr, by rw [hgk, hs2], ?_, hgk _, ?_, ?_, ?_⟩
      · rw [hgk, ← hs1]
        exact fun e => hd3 (c.exit j + 1) (by rw [(e3 _).1]; exact e)
      · rw [inv_smul_eq_iff, hgk, hs1]
      · rw [hgk, hs2]
      · rw [show g⁻¹ • cl j.castSucc (c.exit j + 1) = cl j.castSucc (c.exit j + 2) by
          rw [inv_smul_eq_iff, hgk, hs1], Sym2.eq_swap]
  have he : L.IsEdge s(o, g⁻¹ • u) := hu3.2 ▸ (hcl j.castSucc (c.entry j)).1.2.1
  have hgo' : g⁻¹ • o = o := inv_smul_eq_iff.2 hgo.symm
  have heu : L.IsEdge s(o, u) := by
    have := (L.isEdge_map_smul_iff g).2 he
    rwa [Sym2.map_mk, hgo, smul_inv_smul] at this
  obtain ⟨hnext, hprev⟩ := L.smul_notMem_of_crosses hgo hgu heu hs hsu
  constructor
  · rcases Nat.eq_zero_or_pos (j : ℕ) with h0 | h0
    · exact absurd (hu2 ▸ hfirst j h0) hprev
    refine ⟨⟨j - 1, by omega⟩, by simp only; omega, fun hen => ?_⟩
    refine L.not_crosses_translate (u := g⁻¹ • u) hgo ?_ he hs ?_ (by rwa [smul_inv_smul])
    · rw [smul_inv_smul]
      exact fun e => hgu (eq_inv_smul_iff.1 e)
    · have h1 := hcross ⟨j - 1, by omega⟩
      obtain ⟨t1, t2⟩ := hstep ⟨j - 1, by omega⟩
      have hidx : (⟨j - 1, by omega⟩ : Fin d).succ = j.castSucc :=
        Fin.ext (by simp; omega)
      rw [hen, hidx] at t1 t2
      rw [← hu3.2, t1, t2, Sym2.eq_swap]
      exact h1
  · rcases Nat.lt_or_ge ((j : ℕ) + 1) d with h0 | h0
    swap
    · exact absurd (hu1 ▸ hlast j (by omega)) hnext
    refine ⟨⟨j + 1, h0⟩, rfl, fun hex => L.not_crosses_translate hgo hgu heu hs hsu ?_⟩
    have h1 := hcross ⟨j + 1, h0⟩
    rw [hex, show (⟨j + 1, h0⟩ : Fin d).castSucc = j.succ from Fin.ext (by simp)] at h1
    rwa [← hu3.1]

end MarkedSurface.CrossingPath.IsCrossingSequence
