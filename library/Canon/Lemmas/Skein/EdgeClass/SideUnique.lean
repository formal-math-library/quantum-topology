/-
All arcs along one side of a face give one class of an edge, whatever the heights of their ends.
-/
import Canon.Lemmas.Skein.EdgeClass.LoopSide
import Canon.Lemmas.Skein.MullerSideArc

/-!
# One class for one side of a face

Let a face extend to a chart of the two corners of a side.  Arcs along the side whose ends are in
one order have one class, and the boundary skein relation at the marked point compares the two
orders: so the classes with simultaneous ends of all arcs along the side, at all heights, agree,
and an edge which is one side of one face has at most one class.

## Main results

* `Skein.MullerSkein.IsEdgeClass.exists_isSideArc_band`: an arc over a given loop side, in a
  given order of the ends;
* `Skein.MullerSkein.IsEdgeClass.smul_mk_eq_of_cornerPairChart`: one class for one side;
* `Skein.MullerSkein.IsEdgeClass.eq_of_cornerPairChart`: one class for an edge on one side.
-/

open scoped Manifold ContDiff Topology
open Set Filter Relation

noncomputable section

namespace Skein.MullerSkein.IsEdgeClass

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {R : Type*} [CommRing R]
  {U : TopologicalSpace.Opens S} {F E : Type*} {T : Surface.IdealTriangulation U F E} {f : F}
  {k : Fin 3}

/-- The exponent depends on the heights through their order. -/
theorem isSimultaneousExponent_congr_order {h₀ h₁ g₀ g₁ : ℝ} {n : ℤ}
    (hord : 0 < (h₀ - h₁) * (g₀ - g₁)) (h : IsSimultaneousExponent o T f k h₀ h₁ n) :
    IsSimultaneousExponent o T f k g₀ g₁ n := by
  have hne : h₀ ≠ h₁ := fun e => by simp [e] at hord
  have hne' : g₀ ≠ g₁ := fun e => by simp [e] at hord
  have hlt : g₀ < g₁ → h₀ < h₁ := fun hg => by
    by_contra hh
    nlinarith
  have hgt : g₁ < g₀ → h₁ < h₀ := fun hg => by
    by_contra hh
    nlinarith
  have hend : ∀ {j : ℤ}, IsEndExponent T.side f k h₀ h₁ j → IsEndExponent T.side f k g₀ g₁ j :=
    fun hj => ⟨fun hc => ⟨fun hg => (hj.1 hc).1 (hgt hg), fun hg => (hj.1 hc).2 (hlt hg)⟩,
      fun hc => ⟨fun hg => (hj.2.1 hc).1 (hlt hg), fun hg => (hj.2.1 hc).2 (hgt hg)⟩, hj.2.2⟩
  rcases h with ⟨hv | he, hn⟩ | ⟨-, o', hs, ⟨hp, hj⟩ | ⟨hm, hj⟩⟩
  · exact Or.inl ⟨Or.inl hv, hn⟩
  · exact absurd he hne
  · exact Or.inr ⟨hne', o', hs, Or.inl ⟨hp, hend hj⟩⟩
  · exact Or.inr ⟨hne', o', hs, Or.inr ⟨hm, hend hj⟩⟩

/-- Over the curve of an arc along a side with both ends at one marked point there are arcs along
the side with either order of the ends. -/
theorem exists_isSideArc_band {a : ℝ × ℝ → S × ℝ} (ha : IsSideArc T f k a)
    (hclosed : (a (1, 0)).1 = (a (0, 0)).1) {h₀ h₁ : ℝ} (hh : 2 < |h₀ - h₁|) :
    ∃ (b : ℝ × ℝ → S × ℝ) (B : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)), IsSideArc T f k b ∧
      B.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (b (t, 0)).1 = (a (t, 0)).1) ∧
      (b (0, 0)).2 = h₀ ∧ (b (1, 0)).2 = h₁ := by
  have hva := fun p hp => ha.fst_eq (p := p) hp
  obtain ⟨c, hparam, hface, hinj, h0, h1⟩ := ha
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hγ := loopCurve_of_band hparam hva (fun t ht t' ht' e => by
    simp only [(hface t ht).2 0 hz, (hface t' ht').2 0 hz] at e
    exact hinj ht ht' (T.eq_of_faceMap_eq_of_pos (hface t ht).1 (Subtype.ext e)).2) hclosed
  refine ⟨_, arcTangle (hγ.isTangleParam_band hh) () (),
    ⟨c, hγ.isTangleParam_band hh, fun t ht => ⟨(hface t ht).1, fun _ _ => (hface t ht).2 0 hz⟩,
      hinj, h0, h1⟩, by rw [arcTangle_bands, bandSystemSet_fin_zero_one], fun _ _ => rfl, ?_, ?_⟩
  · simp [LoopCurve.height]
  · simp [LoopCurve.height]

/-- **One class for one side of a face.**  When the face extends to a chart of the two corners of
the side, all arcs along it, at all heights of their ends, give one class with simultaneous
ends. -/
theorem smul_mk_eq_of_cornerPairChart [CompactSpace S] [T2Space S]
    (hfin : ((U : Set S)ᶜ).Finite) (hbd : (U : Set S)ᶜ ⊆ (𝓡∂ 2).boundary S)
    {Φ : EuclideanSpace ℝ (Fin 2) → S}
    (hΦ : IsCornerPairChart Φ openPlaneTriangle (planeVertex k) (planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ openPlaneTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩)
    {a b : ℝ × ℝ → S × ℝ} (ha : IsSideArc T f k a) (hb : IsSideArc T f k b)
    {A B : MarkedTangle (𝓡∂ 2) ((U : Set S)ᶜ)}
    (hA : A.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => a))
    (hB : B.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => b))
    {n m : ℤ} (hn : IsSimultaneousExponent o T f k (a (0, 0)).2 (a (1, 0)).2 n)
    (hm : IsSimultaneousExponent o T f k (b (0, 0)).2 (b (1, 0)).2 m) (v : Rˣ) :
    ((v ^ n : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) A =
      ((v ^ m : Rˣ) : R) • mk o ((U : Set S)ᶜ) R (v ^ 2) B := by
  obtain ⟨P, hPU, hPeq, hPlim⟩ := T.exists_vertexPoint hfin
  have hne : (f, k) ≠ (f, k + 1) := fun e => by simpa using congrArg Prod.snd e
  have hcw : ∀ x ∈ insert (planeVertex k) (insert (planeVertex (k + 1)) openPlaneTriangle),
      ContinuousWithinAt Φ openPlaneTriangle x := fun x hx =>
    (hΦ.contMDiffOn.continuousOn x hx).mono fun y hy =>
      mem_insert_of_mem _ (mem_insert_of_mem _ hy)
  obtain ⟨d, -, -, hd0, hd1, -, had⟩ := ha.exists_lift hext (hcw _ (mem_insert _ _))
    (hcw _ (mem_insert_of_mem _ (mem_insert _ _)))
  have hz : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have eΦ0 : (a (0, 0)).1 = Φ (planeVertex k) := (had (0, 0) ⟨by simp, hz⟩).trans (congrArg Φ hd0)
  have eΦ1 : (a (1, 0)).1 = Φ (planeVertex (k + 1)) :=
    (had (1, 0) ⟨by simp, hz⟩).trans (congrArg Φ hd1)
  obtain ⟨γ, -, rfl, -, -, -, -, e0, e1, hU0, hU1, -, -, -⟩ := ha.curve hPlim
  obtain ⟨γ', -, rfl, -, -, -, -, e0', e1', -, -, -, -, -⟩ := hb.curve hPlim
  simp only at e0 e1 e0' e1'
  have hdist : ∀ {a' : ℝ × ℝ → S × ℝ}, IsSideArc T f k a' →
      (a' (0, 0)).1 = (a' (1, 0)).1 → (a' (0, 0)).2 ≠ (a' (1, 0)).2 := fun ha' e => by
    have hv' := fun p hp => ha'.fst_eq (p := p) hp
    obtain ⟨-, hp', -⟩ := ha'
    exact (hp'.curve_height hv').2.2.2.2 (congrArg _ e) 0 hz 0 hz
  by_cases hv : T.vertex f k = T.vertex f (k + 1)
  · have eP : P (f, k) = P (f, k + 1) := (hPeq (f, k) (f, k + 1)).2 hv
    have hcl : (a (1, 0)).1 = (a (0, 0)).1 := by rw [e0, e1, eP]
    have hclb : (b (0, 0)).1 = (b (1, 0)).1 := by rw [e0', e1', eP]
    have hhb := hdist hb hclb
    obtain ⟨h₀, h₁, hh, hord⟩ : ∃ h₀ h₁ : ℝ, 2 < |h₀ - h₁| ∧
        0 < ((b (0, 0)).2 - (b (1, 0)).2) * (h₀ - h₁) := by
      rcases lt_or_gt_of_ne hhb with h | h
      · exact ⟨0, 4, by norm_num, by nlinarith⟩
      · exact ⟨4, 0, by norm_num, by nlinarith⟩
    obtain ⟨b', B', hb', hB', hcurve, rfl, rfl⟩ := exists_isSideArc_band ha hcl hh
    rw [smul_mk_eq_of_isSideArc hfin hbd ha hb' hcurve hA hB' hn
      (isSimultaneousExponent_congr_order hord hm) v]
    exact congrArg _ (hb'.mk_eq hb hΦ hext (fun _ => by rw [mul_comm]; exact hord) o _ hB' hB)
  · have hno : ∀ {h₀ h₁ : ℝ} {j : ℤ}, IsSimultaneousExponent o T f k h₀ h₁ j → j = 0 := by
      intro h₀ h₁ j hj
      have n1 := fun h => hv ((T.vertex_eq_iff_transGen hne).2 (Or.inl h))
      have n2 := fun h => hv ((T.vertex_eq_iff_transGen hne).2 (Or.inr h))
      rcases hj with ⟨-, h⟩ | ⟨-, o₁, -, ⟨-, h⟩ | ⟨-, h⟩⟩
      · exact h
      · exact h.2.2 n1 n2
      · exact neg_eq_zero.1 (h.2.2 n1 n2)
    rw [hno hn, hno hm]
    refine congrArg _ (ha.mk_eq hb hΦ hext (fun hc => ?_) o _ hA hB)
    rw [← eΦ0, ← eΦ1] at hc
    have e := eq_of_connectedComponentIn_eq_of_finite hfin hU0 hU1 hc
    exact absurd ((hPeq (f, k) (f, k + 1)).1 (e0.symm.trans (e.trans e1))) hv

/-- An edge which is one side of one face, extended to a chart of its two corners, has at most
one class. -/
theorem eq_of_cornerPairChart [CompactSpace S] [T2Space S] (hfin : ((U : Set S)ᶜ).Finite)
    {Φ : EuclideanSpace ℝ (Fin 2) → S}
    (hΦ : IsCornerPairChart Φ openPlaneTriangle (planeVertex k) (planeVertex (k + 1)))
    (hext : ∀ (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ openPlaneTriangle),
      Φ p = T.faceMap f ⟨planeToTriangle p, planeToTriangle_mem_of_pos hp⟩)
    {e : E} (he : ∀ g l, T.side g l = e → g = f ∧ l = k) {v : Rˣ}
    {x y : MullerSkein o ((U : Set S)ᶜ) R (v ^ 2)} (hx : IsEdgeClass o v T e x)
    (hy : IsEdgeClass o v T e y) : x = y := by
  obtain ⟨hbd, g, l, A, a, n, hgl, ha, hA, rfl, hn⟩ := hx
  obtain ⟨-, g', l', B, b, m, hgl', hb, hB, rfl, hm⟩ := hy
  obtain ⟨rfl, rfl⟩ := he g l hgl
  obtain ⟨rfl, rfl⟩ := he g' l' hgl'
  exact smul_mk_eq_of_cornerPairChart hfin hbd hΦ hext ha hb hA hB hn hm v

end Skein.MullerSkein.IsEdgeClass
