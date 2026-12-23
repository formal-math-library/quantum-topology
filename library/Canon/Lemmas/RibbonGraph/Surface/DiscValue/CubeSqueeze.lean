/-
A picture over the square squeezed towards a point of its cube, for the soundness of the value on
the skein category of the square, after Cooke, Excision of skein categories and factorisation
homology.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.MotionDeformable
import Canon.Lemmas.RibbonGraph.Surface.CubeShrink

/-!
# Squeezing a picture over the square

When the coupons of the parts of diagrams over the square in a cube are upward at the end of a
squeeze of the cube towards one of its points, the diagrams deform to diagrams with the same
picture in the homothetic cube, whatever happens to the coupons on the way.

## Main statements

* `RibbonGraphB.SurfaceDiagram.IsCubePicture.exists_squeezed`
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {ε : ℝ × ℝ × ℝ → (ℝ × ℝ) × ℝ}

/-- A motion supported in a cube over the square, with upward end, deforms a diagram. -/
theorem Diagram.exists_isDeformableTo_of_cubeMotion {A B X Y : Boundary C} (D : Diagram A B)
    (hε : IsSurfaceCube openSquareOpens ε) {E : Diagram X Y}
    (hin : D.toSurface.figure.inside (ε '' Icc 0 1) = E.figure.push ε)
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {K : Set (ℝ × ℝ × ℝ)}
    (hG : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => G z.1 z.2) (hKc : IsCompact K) (hKo : K ⊆ openCube)
    (hfix : ∀ t, ∀ x ∉ K, G t x = x) (h0 : G 0 = id) (hinj : ∀ t, Function.Injective (G t))
    (hdet : ∀ t x, 0 < det3 (fderiv ℝ (G t) x (1, 0, 0)) (fderiv ℝ (G t) x (0, 1, 0))
      (fderiv ℝ (G t) x (0, 0, 1)))
    (hup : ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (ε (G 1 (E.plaque c p))).2) q (0, 1)) :
    ∃ D' : Diagram A B, D.IsDeformableTo D' ∧
      D'.toSurface.figure = D.toSurface.figure.mapSpace (cubeMap ε (G 1)) := by
  have hfix' : ∀ t, ∀ x ∈ openCube, x ∉ K → G t x = x := fun t x _ hx => hfix t x hx
  have hmaps : ∀ t, MapsTo (G t) openCube openCube := fun t x hx => by
    by_contra hout
    have e := hinj t (hfix t (G t x) fun hm => hout (hKo hm))
    rw [e] at hout
    exact hout hx
  set Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x => spacePt (cubeMap ε (G t) (surfacePt x)) with hΘ
  have hΘs : ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ × ℝ => Θ z.1 z.2 := by
    have hp := contDiff_surfacePt.comp (contDiff_snd (E := ℝ) (F := ℝ × ℝ × ℝ))
    have h := (hε.contMDiff_cubeMap hG hKc hKo hfix').comp
      ((contDiff_fst (E := ℝ) (F := ℝ × ℝ × ℝ)).contMDiff.prodMk
        (hp.fst.contMDiff.prodMk hp.snd.contMDiff))
    exact contDiff_spacePt.comp
      ((contMDiff_fst.comp h).contDiff.prodMk (contMDiff_snd.comp h).contDiff)
  have hΘd : ∀ t, Differentiable ℝ (Θ t) := fun t =>
    (hΘs.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
  have hread : ∀ t, (fun q => surfacePt (Θ t (spacePt q))) = cubeMap ε (G t) := fun t => rfl
  have hK' : IsCompact (spacePt '' (ε '' K)) :=
    (hKc.image hε.contMDiff.continuous).image contDiff_spacePt.continuous
  have hΘid : ∀ t, ∀ x ∉ spacePt '' (ε '' K), Θ t x = x := fun t x hx => by
    simp only [hΘ]
    rw [cubeMap_eq_self (hfix' t) fun hm => hx ⟨_, hm, rfl⟩]
    rfl
  have hK'o : spacePt '' (ε '' K) ⊆ openCube := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hε.image_subset (image_mono hKo hy)
    exact ⟨h1, h2⟩
  have hΘ0 : ∀ x, Θ 0 x = x := fun x => by
    simp only [hΘ]
    rw [cubeMap_eq_self (L := ∅) (fun p _ _ => by rw [h0]; rfl) (by simp)]
    rfl
  have hΘinj : ∀ t, Function.Injective (Θ t) := fun t =>
    spacePt_injective.comp ((hε.cubeMap_injective (hinj t).injOn (hmaps t)).comp
      surfacePt_injective)
  have hΘdet : ∀ t x, 0 < det3 (fderiv ℝ (Θ t) x (1, 0, 0)) (fderiv ℝ (Θ t) x (0, 1, 0))
      (fderiv ℝ (Θ t) x (0, 0, 1)) := fun t x => by
    rw [← spaceMapDeriv_plane (hΘd t x), ← spaceMapDeriv_plane (hΘd t x),
      ← spaceMapDeriv_plane (hΘd t x), hread]
    exact hε.det3_cubeMap_pos hG hKc hKo hfix' t (hmaps t) (hdet t) _
  suffices hupΘ : ∀ j, ∀ q ∈ unitSquare,
      0 < (fderiv ℝ (Θ 1) (D.plaque j q) (fderiv ℝ (D.plaque j) q (0, 1))).2.2 by
    obtain ⟨D', hD, hfig⟩ :=
      D.exists_isDeformableTo_of_motion (G := Θ) hΘs hK' hK'o hΘ0 hΘid hΘinj hΘdet hupΘ
    refine ⟨D', hD, ?_⟩
    rw [Diagram.figure_toSurface, hfig, Figure.toSurface_map fun z _ => hΘd 1 z.1,
      Diagram.figure_toSurface, hread]
  intro j q hq
  have hκ : Differentiable ℝ (D.plaque j) := (D.plaque_contDiff j).differentiable (by simp)
  have hcomp : DifferentiableAt ℝ (fun p => Θ 1 (D.plaque j p)) q := (hΘd 1 _).comp q (hκ q)
  rw [show (fderiv ℝ (Θ 1) (D.plaque j q) (fderiv ℝ (D.plaque j) q (0, 1))).2.2 =
      fderiv ℝ (fun p => (Θ 1 (D.plaque j p)).2.2) q (0, 1) by
    have h3 : HasFDerivAt (fun p => (Θ 1 (D.plaque j p)).2.2) _ q :=
      hcomp.hasFDerivAt.snd.snd
    rw [h3.fderiv, fderiv_fun_comp q (hΘd 1 _) (hκ q)]
    rfl]
  by_cases hmeet : (range (unitSquare.domRestrict (D.toSurface.plaque j)) ∩
      ε '' Icc 0 1).Nonempty
  · have hin2 : (unitSquare.domRestrict (D.toSurface.plaque j),
        Arrow.mk (D.toSurface.colouring.coupon j)) ∈
          (D.toSurface.figure.inside (ε '' Icc 0 1)).2 := ⟨⟨j, rfl⟩, hmeet⟩
    rw [hin] at hin2
    obtain ⟨w, ⟨c, rfl⟩, hwe⟩ := hin2
    refine lt_of_lt_of_eq (hup c q hq) (congrArg (fun L => L ((0 : ℝ), (1 : ℝ)))
      (RibbonGraphB.fderiv_eq_of_eqOn_unitSquare (f := fun p => (ε (G 1 (E.plaque c p))).2)
        (g := fun p => (Θ 1 (D.plaque j p)).2.2) ?_ ?_ (fun p hp => ?_) hq))
    · exact (hε.2.1.comp (hG.comp
        (contDiff_const.prodMk (E.plaque_contDiff c)))).differentiable (by simp)
    · exact fun p => (((hΘd 1 _).comp p (hκ p)).snd).snd
    · have e : surfacePt (D.plaque j p) = ε (E.plaque c p) :=
        (congrFun (congrArg Prod.fst hwe) ⟨p, hp⟩).symm
      show (ε (G 1 (E.plaque c p))).2 = (cubeMap ε (G 1) (surfacePt (D.plaque j p))).2
      rw [e, hε.cubeMap_apply _ (E.plaque_mem_openCube c p hp)]
  · have hid : ∀ p ∈ unitSquare, (Θ 1 (D.plaque j p)).2.2 = (D.plaque j p).2.2 := fun p hp => by
      simp only [hΘ]
      rw [cubeMap_eq_self (y := surfacePt (D.plaque j p)) (hfix' 1) fun hm => hmeet ⟨_, ⟨⟨p, hp⟩, rfl⟩,
        image_mono (hKo.trans openCube_subset_Icc) hm⟩]
      rfl
    rw [RibbonGraphB.fderiv_eq_of_eqOn_unitSquare (f := fun p => (Θ 1 (D.plaque j p)).2.2)
      (g := fun p => (D.plaque j p).2.2) (fun p => (((hΘd 1 _).comp p (hκ p)).snd).snd)
      (fun p => ((hκ p).snd).snd) hid hq]
    have h := D.plaque_upward j q hq
    have h3 : HasFDerivAt (fun p => (D.plaque j p).2.2) _ q := (hκ q).hasFDerivAt.snd.snd
    rw [h3.fderiv]
    exact h

namespace SurfaceDiagram

/-- **A squeezed picture over the square.** Diagrams over the square pictured in a cube deform,
when the coupons of the parts are upward at the end of the squeeze of the cube towards `x₀` by
the fraction `sf`, to diagrams with the same picture in the homothetic cube. -/
theorem IsCubePicture.exists_squeezed {A B X Y : Boundary C} {n : ℕ} (T : Fin n → Diagram A B)
    (E : Fin n → Diagram X Y)
    (h : IsCubePicture ε (fun i => (E i).figure) fun i => (T i).toSurface) {δ sf : ℝ}
    {x₀ : ℝ × ℝ × ℝ} (hδ : 0 < δ) (hδ8 : δ ≤ 1 / 8) (hsf : sf ∈ Ico (0 : ℝ) 1)
    (hx₀ : x₀ ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ))
    (hfig : ∀ i, ∀ z ∈ (E i).figure.1, z.1.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧
      z.1.2.1 ∈ Icc (2 * δ) (1 - 2 * δ) ∧ z.1.2.2 ∈ Icc (0 : ℝ) 1)
    (hnear : ∀ i top, ∀ z ∈ (E i).figure.1, |z.1.2.2 - level top| ≤ 2 * δ →
      z ∈ (if top then Y else X).cylinder.1)
    (hcyl : ∀ i top, ∀ z ∈ (if top then Y else X).cylinder.1,
      |z.1.2.2 - level top| ≤ 2 * δ → z ∈ (E i).figure.1)
    (hsq : ∀ i c, ∀ q ∈ unitSquare,
      (E i).plaque c q ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ))
    (hδsf : δ < sf * x₀.2.2 ∧ δ < sf * (1 - x₀.2.2))
    (hL : MapsTo (homothetyMap x₀ sf) (Icc 0 1) openCube)
    (hend : ∀ i c, ∀ q ∈ unitSquare, 0 < pairing
      (heightCovector ε (homothetyMap x₀ sf ((E i).plaque c q)))
      (fderiv ℝ ((E i).plaque c) q (0, 1))) :
    ∃ T' : Fin n → Diagram A B, (∀ i, (T i).IsDeformableTo (T' i)) ∧
      (∀ i, (T' i).toSurface.figure =
        (T i).toSurface.figure.mapSpace (cubeMap ε (mainSqueeze δ x₀ sf 1))) ∧
      IsCubePicture (ε ∘ homothetyMap x₀ sf) (fun i => (E i).figure)
        fun i => (T' i).toSurface := by
  have hε := h.cube
  set Lb : Set (ℝ × ℝ × ℝ) :=
    Icc ((δ / 2, δ / 2, δ / 2) : ℝ × ℝ × ℝ) (1 - δ / 2, 1 - δ / 2, 1 - δ / 2)
  have hmain : ∀ i c, ∀ q ∈ unitSquare,
      mainSqueeze δ x₀ sf 1 ((E i).plaque c q) = homothetyMap x₀ sf ((E i).plaque c q) :=
    fun i c q hq => mainSqueeze_one_eq hδ hsf hx₀ (hsq i c q hq)
  have hmove : ∀ i, ∃ D', (T i).IsDeformableTo D' ∧ D'.toSurface.figure =
      (T i).toSurface.figure.mapSpace (cubeMap ε (mainSqueeze δ x₀ sf 1)) := fun i => by
    refine (T i).exists_isDeformableTo_of_cubeMotion hε (h.inside_eq i)
      (contDiff_mainSqueeze δ x₀ sf) isCompact_Icc (wideMiddle_subset hδ)
      (fun t x hx => mainSqueeze_eq_self hδ t hx) ?_
      (fun t => (mainSqueeze_properties hδ hsf hx₀ t).1)
      (fun t => (mainSqueeze_properties hδ hsf hx₀ t).2) fun c q hq => ?_
    · funext x
      simp [mainSqueeze, moveTime, turnTime_zero, boxSqueeze_zero,
        Real.smoothTransition.zero_of_nonpos]
    · have hκ := (E i).plaque_contDiff c
      have hF : ContDiff ℝ ∞ fun p => homothetyMap x₀ sf ((E i).plaque c p) :=
        (contDiff_homothetyMap x₀ sf).comp hκ
      have hQ : Differentiable ℝ fun p => (ε (mainSqueeze δ x₀ sf 1 ((E i).plaque c p))).2 :=
        (hε.2.1.comp ((contDiff_mainSqueeze_right δ x₀ sf 1).comp hκ)).differentiable (by simp)
      rw [fderiv_eq_of_eqOn_unitSquare hQ
        ((hε.2.1.comp hF).differentiable (by simp))
        (fun p hp => congrArg (fun y => (ε y).2) (hmain i c p hp)) hq,
        fderiv_comp (g := fun x => (ε x).2) (f := fun p => homothetyMap x₀ sf ((E i).plaque c p))
          q (hε.2.1.differentiable (by simp)).differentiableAt
          (hF.differentiable (by simp)).differentiableAt,
        ContinuousLinearMap.comp_apply,
        fderiv_fun_comp q ((contDiff_homothetyMap x₀ sf).differentiable (by simp) _)
          (hκ.differentiable (by simp) q),
        ContinuousLinearMap.comp_apply, fderiv_homothetyMap, map_smul, smul_eq_mul,
        ← pairing_heightCovector]
      exact mul_pos (sub_pos.2 hsf.2) (hend i c q hq)
  choose T' hdef hfig' using hmove
  refine ⟨T', hdef, hfig', h.of_carried (wideMiddle_subset hδ)
    (fun x hx => mainSqueeze_eq_self hδ 1 hx) hL hmain hfig' isCompact_Icc
    (contDiff_mainSqueeze_right δ x₀ sf 1) (mainSqueeze_properties hδ hsf hx₀ 1).1
    (contDiff_homothetyMap x₀ sf) (fun i => ?_) ?_ fun i j d hd => ?_⟩
  · exact mem_map_mainSqueeze_iff hδ hsf hx₀
      (fun top z hz hI => ⟨fun hzT => ((Boundary.mem_cylinder_iff _ z).1 (hnear i top z hzT hz)).2,
        fun hzc => hcyl i top z ((Boundary.mem_cylinder_iff _ z).2 ⟨hI, hzc⟩) hz⟩)
      (fun z hz => by
        obtain ⟨a, b, e⟩ := hfig i z hz
        exact ⟨⟨by linarith [a.1], by linarith [a.2]⟩, ⟨by linarith [b.1], by linarith [b.2]⟩, e⟩)
      (by linarith) hδsf.1 hδsf.2
  · refine hε.comp_model (contDiff_homothetyMap x₀ sf) ?_
      (hL.mono_right openCube_subset_Icc) fun x _ => ?_
    · intro a _ b _ hab
      exact sub_left_injective
        (smul_right_injective _ (sub_pos.2 hsf.2).ne' (add_left_cancel hab))
    · simp only [fderiv_homothetyMap, det3]
      simp only [Prod.smul_mk, smul_eq_mul, mul_one, mul_zero, zero_mul, sub_zero, add_zero]
      exact mul_pos (sub_pos.2 hsf.2) (mul_pos (sub_pos.2 hsf.2) (sub_pos.2 hsf.2))
  · by_cases hface : ∃ top, |d.1.2.2 - level top| ≤ 2 * δ
    · obtain ⟨top, htop⟩ := hface
      exact Or.inl (hcyl j top d (hnear i top d hd htop) htop)
    · push Not at hface
      obtain ⟨a, b, e⟩ := hfig i d hd
      have h0 := hface false
      have h1 := hface true
      simp only [level, Bool.false_eq_true, if_false, sub_zero, abs_of_nonneg e.1] at h0
      simp only [level, if_true, abs_of_nonpos (sub_nonpos.2 e.2)] at h1
      have hdm : d.1 ∈ Icc ((δ, δ, δ) : ℝ × ℝ × ℝ) (1 - δ, 1 - δ, 1 - δ) := by
        refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;> (try simp only) <;>
          linarith [a.1, a.2, b.1, b.2]
      have hdo : d.1 ∈ openCube := by
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩ <;> (try simp only) <;>
          linarith [a.1, a.2, b.1, b.2]
      exact Or.inr ⟨hdo, mainSqueeze_one_eq hδ hsf hx₀ hdm ▸
        mem_image_of_mem _ (openCube_subset_Icc hdo)⟩

end SurfaceDiagram

end RibbonGraphB

end
