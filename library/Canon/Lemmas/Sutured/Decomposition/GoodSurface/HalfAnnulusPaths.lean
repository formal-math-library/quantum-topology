/-
Paths across the halves of an annulus without bad curves, off a decomposing surface.
-/
import Canon.Lemmas.Sutured.Decomposition.GoodSurface.Curves
import Canon.Lemmas.Sutured.VerticalArcs.HalfStrip
import Canon.Lemmas.Sutured.VerticalArcs.SurfaceArcs

/-!
# Across half an annulus

An annulus with no bad curve meets a decomposing surface in crossing arcs only, each of which
meets the suture once.  So off the surface every point of an edge is joined through the open half
annulus to a point of the suture, and every point of the suture to a point of either edge.

## Main results

* `Sutured.GoodSurface.exists_path_across_half`: the paths, in both directions.
-/

open scoped Manifold ContDiff Topology
open Set Function Complex

noncomputable section

namespace Sutured.GoodSurface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {S : DecomposingSurface γ} {i : Fin γ.numAnnuli}

/-- A circle in the trace on an annulus is a bad curve in the open annulus. -/
theorem mem_badCurves_of_circle {K : Set M} (e : K ≃ₜ Circle)
    (hK : K ⊆ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1}) :
    K ∈ badCurves S ∧ K ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
  have hopen : K ⊆ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := fun q hq => by
    obtain ⟨p, -, rfl⟩ := (hK hq).2
    obtain ⟨w, hwp, hw⟩ := γ.exists_collarCover_eq i p
    have h := DecomposingSurface.abs_im_lt_of_circle e hK (show γ.collarCover i w ∈ K by rwa [hw])
    exact mem_image_of_mem _ (show p.2 ∈ Ioo (-1 : ℝ) 1 by rw [← hwp]; exact abs_lt.1 h)
  have hb : K ⊆ S.carrier ∩ (𝓡∂ 3).boundary M := fun q hq => ⟨(hK hq).1, by
    obtain ⟨p, -, rfl⟩ := (hK hq).2
    exact γ.collar_subset i (mem_range_self p)⟩
  obtain ⟨q, hq⟩ : K.Nonempty := ⟨_, (e.symm 1).2⟩
  obtain ⟨x, hx⟩ : q ∈ range (curvePoint S) := range_curvePoint S ▸ hb hq
  have hpre : IsPreconnected K := isPreconnected_iff_preconnectedSpace.2
    (e.symm.surjective.denseRange.preconnectedSpace e.symm.continuous)
  have heq : K = curve S x :=
    eq_curve_of_homeomorph_circle S e (subset_curve S hpre hb (hx ▸ hq))
  refine ⟨⟨x, heq.symm, fun h => ?_⟩, hopen⟩
  obtain ⟨r, hr, hrR⟩ := h.1
  obtain ⟨p, hp, rfl⟩ := hopen hr
  rw [γ.mem_rPlus_iff] at hrR
  exact not_lt.2 hrR hp.2

/-- **Across half an annulus without bad curves:** each edge point off the surface is joined to
the suture, and each suture point off the surface to the edge, off the surface and through the
open half annulus. -/
theorem exists_path_across_half
    (hfree : ∀ C ∈ badCurves S, Disjoint C (γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1}))
    (σ : ℤˣ) (z : Circle) :
    (γ.collar i (z, ((σ : ℤ) : ℝ)) ∉ S.carrier → ∃ z' : Circle,
      γ.collar i (z', 0) ∉ S.carrier ∧
      JoinedIn ((γ.collar i '' {p | 0 < (σ : ℤ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 < 1} \ S.carrier) ∪
          {γ.collar i (z, ((σ : ℤ) : ℝ)), γ.collar i (z', 0)})
        (γ.collar i (z, ((σ : ℤ) : ℝ))) (γ.collar i (z', 0))) ∧
    (γ.collar i (z, 0) ∉ S.carrier → ∃ z' : Circle,
      γ.collar i (z', ((σ : ℤ) : ℝ)) ∉ S.carrier ∧
      JoinedIn ((γ.collar i '' {p | 0 < (σ : ℤ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 < 1} \ S.carrier) ∪
          {γ.collar i (z, 0), γ.collar i (z', ((σ : ℤ) : ℝ))})
        (γ.collar i (z, 0)) (γ.collar i (z', ((σ : ℤ) : ℝ)))) := by
  obtain ⟨G, hG, hGv⟩ := DecomposingSurface.exists_stripMotion_collarCover_of_forall_not_circle
    (S := S) i fun y hy hC => by
      obtain ⟨⟨e⟩, -, -⟩ := hC
      obtain ⟨hbad, hsub⟩ := mem_badCurves_of_circle e (connectedComponentIn_subset _ _)
      exact disjoint_left.1 (hfree _ hbad) (mem_connectedComponentIn hy)
        (hsub (mem_connectedComponentIn hy))
  set Γ := γ.collarCover i ⁻¹' S.carrier with hΓ
  have hvert : ∀ w w' : ℂ, |w.im| ≤ 1 → |w'.im| ≤ 1 → w.re = w'.re → w ∈ G 1 '' Γ →
      w' ∈ G 1 '' Γ := fun w w' h h' => hGv w w' (by linarith) (by linarith)
  have hclosed : IsClosed Γ := S.isClosed_carrier.preimage (γ.contMDiff_collarCover i).continuous
  have hone : ∀ w ∈ Γ, ∀ w' ∈ Γ, w.im = 0 → w'.im = 0 → (G 1 w).re = (G 1 w').re → w = w' := by
    intro w hw w' hw' h0 h0' hre
    obtain ⟨G', hG', hGG⟩ := hG.exists_symm
    set a := (G 1 w).im
    set b := (G 1 w').im
    have ha : |a| ≤ 1 := (hG.abs_im_le_one_iff 1 w).2 (by simp [h0])
    have hb : |b| ≤ 1 := (hG.abs_im_le_one_iff 1 w').2 (by simp [h0'])
    set P : Set ℂ := (fun v : ℝ => G' 1 ((G 1 w).re + v * I)) '' uIcc a b
    have hPc : IsPreconnected P := isPreconnected_uIcc.image _
      ((hG'.contDiff_stage 1).continuous.comp (by fun_prop)).continuousOn
    have habs : ∀ v ∈ uIcc a b, |v| ≤ 1 := fun v hv =>
      abs_le.2 ((uIcc_subset_Icc (abs_le.1 ha) (abs_le.1 hb)) hv)
    have hwP : w ∈ P := ⟨a, left_mem_uIcc, by simp only [a, re_add_im, (hGG 1 w).1]⟩
    have hw'P : w' ∈ P := ⟨b, right_mem_uIcc, by simp only [b, hre, re_add_im, (hGG 1 w').1]⟩
    have hyF : γ.collarCover i w ∈ S.carrier ∩ γ.collar i '' {p | p.2 ∈ Icc (-1 : ℝ) 1} :=
      ⟨hw, (γ.collarCover_mem_annulus i w).2 (by simp [h0])⟩
    have hc' := DecomposingSurface.collarCover_mem_component hPc (P := P) ?_ ?_ hwP hw'P
      (mem_connectedComponentIn hyF)
    · rcases S.isDecomposingTube.2.2.2.2.2.2 i _ hyF with ⟨-, z₀, -, huniq⟩ | hcirc
      · have e1 : γ.suture i (Circle.exp w.re) = γ.collarCover i w := by
          simp [SuturedManifold.suture, SuturedManifold.collarCover, h0]
        have e2 : γ.suture i (Circle.exp w'.re) = γ.collarCover i w' := by
          simp [SuturedManifold.suture, SuturedManifold.collarCover, h0']
        have he := (huniq _ (show γ.suture i (Circle.exp w.re) ∈ _ by
            rw [e1]; exact mem_connectedComponentIn hyF)).trans
          (huniq _ (show γ.suture i (Circle.exp w'.re) ∈ _ by rw [e2]; exact hc')).symm
        obtain ⟨k, hk⟩ := (γ.collarCover_eq_iff i w w').1 (by rw [← e1, ← e2, he])
        have hG2 := congrArg Complex.re (hG.periodic_int 1 w' k)
        rw [← hk, hre] at hG2
        have : k = 0 := by simpa [Real.pi_ne_zero] using hG2
        simpa [this] using hk
      · obtain ⟨e⟩ := hcirc.1
        obtain ⟨hbad, hsub⟩ := mem_badCurves_of_circle e (connectedComponentIn_subset _ _)
        exact (disjoint_left.1 (hfree _ hbad) (mem_connectedComponentIn hyF)
          (hsub (mem_connectedComponentIn hyF))).elim
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨y, hy, hye⟩ := hvert (G 1 w) ((G 1 w).re + v * I) ha (by simpa using habs v hv)
        (by simp) (mem_image_of_mem _ hw)
      show G' 1 _ ∈ Γ
      rw [← hye, (hGG 1 y).1]
      exact hy
    · rintro _ ⟨v, hv, rfl⟩
      rw [← hG.abs_im_le_one_iff 1, (hGG 1 _).2]
      simpa using habs v hv
  have hs : ((σ : ℤ) : ℝ) = 1 ∨ ((σ : ℤ) : ℝ) = -1 := by
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
  have hcover : Continuous (γ.collarCover i) := (γ.contMDiff_collarCover i).continuous
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
  -- a path in the plane gives one in the annulus
  have hpush : ∀ a b : ℂ, JoinedIn ({w | 0 < ((σ : ℤ) : ℝ) * w.im ∧
      ((σ : ℤ) : ℝ) * w.im < 1 ∧ w ∉ Γ} ∪ {a, b}) a b →
      JoinedIn ((γ.collar i '' {p | 0 < (σ : ℤ) * p.2 ∧ ((σ : ℤ) : ℝ) * p.2 < 1} \ S.carrier) ∪
        {γ.collarCover i a, γ.collarCover i b}) (γ.collarCover i a) (γ.collarCover i b) := by
    intro a b h
    refine (h.map hcover).mono ?_
    rintro _ ⟨w, ⟨h1, h2, h3⟩ | rfl | rfl, rfl⟩
    · exact Or.inl ⟨⟨(Circle.exp w.re, w.im), ⟨h1, h2⟩, rfl⟩, h3⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have hcol : ∀ (w : ℂ) (l : ℝ), w.im = l → γ.collarCover i w = γ.collar i (Circle.exp w.re, l) :=
    fun w l h => by rw [SuturedManifold.collarCover, h]
  constructor <;> intro hz
  · set a : ℂ := θ + ((σ : ℤ) : ℝ) * I with ha
    have e1 := hcol a _ (show a.im = ((σ : ℤ) : ℝ) by simp [ha])
    rw [show a.re = θ by simp [ha]] at e1
    obtain ⟨b, hb, hbΓ, hj⟩ := hG.exists_descent hvert hs (z := a) (by simp [ha])
      (show γ.collarCover i a ∉ S.carrier by rwa [e1]) le_rfl one_pos
    have hb0 : b.im = 0 := by rcases hs with h | h <;> rw [h] at hb <;> linarith
    have e2 := hcol b 0 hb0
    refine ⟨Circle.exp b.re, e2 ▸ hbΓ, ?_⟩
    rw [← e1, ← e2]
    exact hpush a b hj
  · have e1 := hcol θ 0 (ofReal_im θ)
    rw [ofReal_re] at e1
    obtain ⟨b, hb, hbΓ, hj⟩ := hG.exists_ascent hclosed hvert hone hs (ofReal_im θ)
      (show γ.collarCover i θ ∉ S.carrier by rwa [e1])
    have e2 := hcol b _ hb
    refine ⟨Circle.exp b.re, e2 ▸ hbΓ, ?_⟩
    rw [← e1, ← e2]
    exact hpush θ b hj

end Sutured.GoodSurface

end
