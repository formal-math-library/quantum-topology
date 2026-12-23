/-
Ribbon tangles with deformable pictures are isotopic.
-/
import Canon.Lemmas.Manifold.SupportedFamilyConj
import Canon.Lemmas.RibbonGraph.SpaceFrame
import Canon.Lemmas.RibbonTangleFunctor.EdgeIsotopy
import Canon.Lemmas.RibbonTangleFunctor.Picture
import Canon.Lemmas.RibbonTangleFunctor.Proofs.Motion

/-!
# Ribbon tangles are determined by their pictures

When a picture of a ribbon tangle can be deformed into a picture of another ribbon tangle with the
same ends, the two tangles are isotopic: the deformation is a motion of the cube, and a chart turns
it into a motion of the slab.

## Main results

* `ComparisonTheorems.RibbonTangleFunctor.isotopic_of_isDeformableTo`
-/

open Set Function Filter Topology CategoryTheory MonoidalCategory RibbonGraphB
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.RibbonTangleFunctor

open ComparisonTheorems.RibbonTangleFunctor ComparisonTheorems.RibbonTangleFunctor.RibbonTangle

universe v u

/-- Linear maps of space multiply the determinant of three vectors by their own determinant. -/
theorem det3_map_eq (L : (ℝ × ℝ × ℝ) →L[ℝ] ℝ × ℝ × ℝ) (a b c : ℝ × ℝ × ℝ) :
    det3 (L a) (L b) (L c) = L.det * det3 a b c := by
  have h := (Module.Basis.ofEquivFun spaceCoord).det_comp (L : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)
    ![a, b, c]
  rwa [det_spaceBasis, det_spaceBasis] at h

/-- A family of diffeomorphisms supported in the image of an open set under an injective local
diffeomorphism is pulled back to a family supported in the open set. -/
theorem exists_pullback {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {φ : E → E} {G : Set E} {Θ : ℝ → E → E} (hG : IsOpen G) (hφ : ContDiffOn ℝ ∞ φ G)
    (hinj : InjOn φ G) (hder : ∀ x ∈ G, Bijective (fderiv ℝ φ x))
    (h : Manifold.IsSupportedFamily (φ '' G) Θ) :
    ∃ R : ℝ → E → E, Manifold.IsSupportedFamily G R ∧ ∀ t, ∀ y ∈ G, φ (R t y) = Θ t (φ y) := by
  obtain ⟨hopen, hψ⟩ := Manifold.contDiffOn_invFunOn_of_bijective_fderiv hG hφ hinj hder
  have hl : ∀ y ∈ G, invFunOn φ G (φ y) = y := fun y hy => hinj.leftInvOn_invFunOn hy
  obtain ⟨R, hR, hR'⟩ := h.exists_conj hopen hψ
    (fun z hz z' hz' h => by rw [← invFunOn_eq hz, ← invFunOn_eq hz', h]) (by
      rintro _ ⟨y, hy, rfl⟩
      have h1 := fderiv_comp y
        ((hψ.contDiffAt (hopen.mem_nhds (mem_image_of_mem φ hy))).differentiableAt (by simp))
        ((hφ.contDiffAt (hG.mem_nhds hy)).differentiableAt (by simp))
      have h2 : invFunOn φ G ∘ φ =ᶠ[𝓝 y] id := by
        filter_upwards [hG.mem_nhds hy] with x hx
        exact hl x hx
      rw [h2.fderiv_eq, fderiv_id] at h1
      refine ((hder y hy).of_comp_iff _).1 ?_
      rw [← ContinuousLinearMap.coe_comp, ← h1]
      exact bijective_id)
  refine ⟨R, hR.mono ?_, fun t y hy => ?_⟩
  · rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    rwa [hl y hy]
  · have h1 := hR' t _ (mem_image_of_mem φ hy)
    rw [hl y hy] at h1
    rw [h1]
    exact invFunOn_eq (h.mapsTo t (mem_image_of_mem φ hy))

/-- A chart whose lines of constant height fill `(0, 1)` carries the open slab onto the open
cube. -/
theorem image_slabMap {u : ℝ × ℝ → ℝ} (hu : IsIncreasing u)
    (hr : ∀ z, (range fun x => u (x, z)) = Ioo 0 1) : slabMap u '' slab = openCube := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact hu.slabMap_mem hp
  · rintro ⟨d, e, z⟩ ⟨⟨hd, he⟩, hz⟩
    obtain ⟨x, hx⟩ := (hr z).symm ▸ he
    have hpi := Real.pi_pos
    refine ⟨(x, Real.tan (Real.pi * (1 / 2 - d)) / Real.pi, z), hz, Prod.ext ?_ (Prod.ext hx rfl)⟩
    simp only at hd
    simp only [slabMap, slabDepth]
    rw [mul_div_cancel₀ _ hpi.ne', Real.arctan_tan (by nlinarith [hd.2]) (by nlinarith [hd.1]),
      mul_div_cancel_left₀ _ hpi.ne']
    ring

/-- Motions of the open cube are carried to motions of the open slab by charts. -/
theorem exists_slabMotion {u : ℝ × ℝ → ℝ} (hu : IsIncreasing u)
    (hr : ∀ z, (range fun x => u (x, z)) = Ioo 0 1) {Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hΘ : Manifold.IsSupportedFamily openCube Θ) :
    ∃ R, Manifold.IsSupportedFamily slab R ∧ ∀ t p, slabMap u (R t p) = Θ t (slabMap u p) := by
  obtain ⟨R, hR, h⟩ := exists_pullback (φ := slabMap u) (G := slab) (Θ := Θ)
    (isOpen_Ioo.preimage (by fun_prop : Continuous fun p : ℝ × ℝ × ℝ => p.2.2))
    (contDiff_slabMap hu.contDiff).contDiffOn hu.slabMap_injective.injOn
    (fun p _ => ⟨hu.injective_fderiv_slabMap p,
      LinearMap.injective_iff_surjective.1 (hu.injective_fderiv_slabMap p)⟩)
    (by rwa [image_slabMap hu hr])
  refine ⟨R, hR, fun t p => ?_⟩
  by_cases hp : p ∈ slab
  · exact h t p hp
  · rw [hR.eq_of_notMem t hp, hΘ.eq_of_notMem t (x := slabMap u p) fun h => hp h.2]

section Edges

variable {V : Type u} {K K' : RibbonTangle V} {w : ℝ × ℝ → ℝ} {N N' F G : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- If a map of the cube carries the framed figure of the edges of `K` to that of `K'`, then the
corresponding map of the slab carries edges to edges. -/
theorem exists_followsEdge (hw : IsIncreasing w) (hN : K.IsNormalField N)
    (hN' : K'.IsNormalField N') (hF : ContDiff ℝ ∞ F) (hF' : ∀ p, 0 < (fderiv ℝ F p).det)
    (hG : ContDiff ℝ ∞ G) (hFG : ∀ p, slabMap w (F p) = G (slabMap w p))
    (h : slabFigure w N' K'.edgeFigure =
      (fun z => (G z.1, fderiv ℝ G z.1 z.2.1, fderiv ℝ G z.1 z.2.2.1, z.2.2.2)) ''
        slabFigure w N K.edgeFigure) (c : Fin K.bands ⊕ Fin K.annuli) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ∃ c', ∃ t' ∈ Icc (0 : ℝ) 1, FollowsEdge F K K' c t c' t' := by
  have hd : ∀ p v, fderiv ℝ G (slabMap w p) (fderiv ℝ (slabMap w) p v) =
      fderiv ℝ (slabMap w) (F p) (fderiv ℝ F p v) := fun p v => by
    have hS := (contDiff_slabMap hw.contDiff).differentiable (by simp)
    have h1 := fderiv_comp p (hS (F p)) (hF.differentiable (by simp) p)
    have h2 := fderiv_comp p (hG.differentiable (by simp) (slabMap w p)) (hS p)
    rw [show slabMap w ∘ F = G ∘ slabMap w from funext hFG, h2] at h1
    exact congrArg (· v) h1
  have h1 : (slabMap w (K.edge c t), -fderiv ℝ (slabMap w) (K.edge c t) (deriv (K.edge c) t),
      fderiv ℝ (slabMap w) (K.edge c t) (N (K.edge c t)), K.label c) ∈
        slabFigure w N K.edgeFigure :=
    ⟨_, ⟨c, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩, 1, one_pos, 0, by simp⟩
  have h2 := h.symm ▸ mem_image_of_mem _ h1
  obtain ⟨_, ⟨c', t', ht', x, hx, y, hy, r, rfl⟩, b, hb, r', h3⟩ := h2
  simp only [Prod.mk.injEq, map_neg, neg_inj, hd, ← hFG] at h3
  obtain ⟨h4, h5, h6, h7⟩ := h3
  have h8 := hw.slabMap_injective h4
  rw [h8] at h5 h6
  have h9 := hw.injective_fderiv_slabMap _ h5
  have h10 := hw.injective_fderiv_slabMap _ h6
  refine ⟨c', t', ht', ⟨h7.symm, h8, ⟨x, hx, h9⟩, fderiv ℝ F (K.edge c t) (N (K.edge c t)), ?_, ?_⟩⟩
  · have h11 := mul_neg_of_pos_of_neg (hF' (K.edge c t))
      (isNormalField_det_neg_iff.1 hN.det_neg c t ht)
    rw [← det3_map_eq, h9] at h11
    refine neg_of_mul_neg_right (a := x) ?_ hx.le
    refine lt_of_eq_of_lt ?_ h11
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring
  · rw [h10]
    refine lt_of_eq_of_lt ?_
      (mul_neg_of_pos_of_neg hb (isNormalField_det_neg_iff.1 hN'.det_neg c' t' ht'))
    simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
    ring

/-- If a map of the cube carries the framed figure of the edges of `K` to that of `K'`, then the
corresponding map of the slab carries the edges onto the edges. -/
theorem exists_edge_eq (hw : IsIncreasing w) (hFG : ∀ p, slabMap w (F p) = G (slabMap w p))
    (h : slabFigure w N' K'.edgeFigure =
      (fun z => (G z.1, fderiv ℝ G z.1 z.2.1, fderiv ℝ G z.1 z.2.2.1, z.2.2.2)) ''
        slabFigure w N K.edgeFigure) (c' : Fin K'.bands ⊕ Fin K'.annuli) {t' : ℝ}
    (ht' : t' ∈ Icc (0 : ℝ) 1) : ∃ c, ∃ t ∈ Icc (0 : ℝ) 1, F (K.edge c t) = K'.edge c' t' := by
  have h1 : _ ∈ slabFigure w N' K'.edgeFigure :=
    ⟨_, ⟨c', t', ht', 1, one_pos, 1, one_pos, 0, rfl⟩, 1, one_pos, 0, rfl⟩
  obtain ⟨_, ⟨_, ⟨c, t, ht, x, hx, y, hy, r, rfl⟩, b, hb, r', rfl⟩, h2⟩ := h ▸ h1
  exact ⟨c, t, ht, hw.slabMap_injective ((hFG _).trans (congrArg Prod.fst h2))⟩

end Edges

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {K K' : RibbonTangle V} {A B : Boundary V} {D D' : Diagram A B}

/-- **Ribbon tangles are determined by their pictures.**  If a picture of `K` can be deformed into a
picture of `K'`, where both tangles have the same ends, then `K` and `K'` are isotopic.  The ends
have a chart whose lines of constant height fill `(0, 1)`. -/
theorem isotopic_of_isDeformableTo {w : ℝ × ℝ → ℝ} (hw : IsChart K.source K.target A B w)
    (hr : ∀ z, (range fun x => w (x, z)) = Ioo 0 1) (hs : K.source = K'.source)
    (ht : K.target = K'.target) (h : K.IsPicture D) (h' : K'.IsPicture D')
    (hd : D.IsDeformableTo D') : K.Isotopic K' := by
  obtain ⟨N, hN⟩ := K.exists_isNormalField
  obtain ⟨N', hN'⟩ := K'.exists_isNormalField
  have hw' : IsChart K'.source K'.target A B w := hs ▸ ht ▸ hw
  have h1 := figure_diagram hw hN
  have h2 := figure_diagram hw' hN'
  have h3 := (IsPicture.isDeformableTo ⟨w, N, hw, hN, h1⟩ h).trans
    (hd.trans (h'.isDeformableTo ⟨w, N', hw', hN', h2⟩))
  obtain ⟨Θ, hΘ, h4⟩ := exists_supportedFamily_of_isDeformableTo h3 (by rw [h1])
  rw [h1, h2] at h4
  have h5 := congrArg Prod.fst h4
  obtain ⟨R, hR, h6⟩ := exists_slabMotion hw.toIsIncreasing hr hΘ
  exact isotopic_of_edges hs ht hR
    (fun c t ht => exists_followsEdge hw.toIsIncreasing hN hN' (hR.contDiff 1)
      (hR.det_fderiv_pos 1) (hΘ.contDiff 1) (h6 1) h5 c ht)
    fun c' t' ht' => exists_edge_eq hw.toIsIncreasing (h6 1) h5 c' ht'

end ComparisonTheorems.RibbonTangleFunctor

end
