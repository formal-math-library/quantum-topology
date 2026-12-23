/-
Free stabilisations of numbered diagrams are free stabilisations of link diagrams.
-/
import Canon.Lemmas.FloerAnalysis.Stab.BandNormalForm
import Canon.Lemmas.Links5.Proofs.LinkDiagram.FreeStabilisation

/-!
# From free stabilisations of numbered diagrams to those of link diagrams

The disc of a free step between numberings of two link diagrams is a chart in which the new circles
are round, and its centre can be moved to the place of the old point of the second kind.

## Main results

* `Links5.isFreeStabilisation_of_isFreeStep`: a free step of numbered link diagrams is a free
  stabilisation.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Links5

open FloerAnalysis FloerAnalysis.BP Published5

variable {l : ℕ}

/-- The circles of radius one about `± 1 / 2` meet in two points. -/
theorem encard_sphere_inter_sphere :
    (sphere (-(1 / 2) : ℂ) 1 ∩ sphere (1 / 2 : ℂ) 1).encard = 2 := by
  have h3 := Real.sq_sqrt (zero_le_three (α := ℝ))
  have h3' := Real.sqrt_pos.2 (three_pos (α := ℝ))
  refine encard_eq_two.2 ⟨⟨0, √3 / 2⟩, ⟨0, -(√3 / 2)⟩, fun h => ?_, ?_⟩
  · have := congrArg Complex.im h
    simp only at this
    linarith
  · have key : ∀ z w : ℂ, ‖z - w‖ = 1 ↔ (z.re - w.re) ^ 2 + (z.im - w.im) ^ 2 = 1 := fun z w => by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, Complex.normSq_apply, one_pow,
        Complex.sub_re, Complex.sub_im, sq, sq]
    ext z
    simp only [mem_inter_iff, mem_sphere, dist_eq_norm, mem_insert_iff, mem_singleton_iff, key,
      Complex.ext_iff]
    norm_num
    constructor
    · rintro ⟨h1, h2⟩
      have hre : z.re = 0 := by linarith
      rw [hre] at h1
      have : (z.im - √3 / 2) * (z.im + √3 / 2) = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h | h
      · exact Or.inl ⟨hre, by linarith⟩
      · exact Or.inr ⟨hre, by linarith⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> constructor <;> nlinarith

/-- A numbering carries the basepoints of every component, the last one apart. -/
theorem image_eq_of_numbering {X Y : Type*} {k k' : ℕ} {e : X → Y} {p : Fin k → X} {q : Fin k' → Y}
    {C : Fin k → Fin l} {C' : Fin k' → Fin l} {σ : Fin (k + 1) ≃ Fin k'} {c₀ : Fin l}
    (hC : C' ∘ σ = Fin.snoc C c₀) (h : ∀ j, e (p j) = q (σ j.castSucc)) (c : Fin l) :
    e '' (p '' {i | C i = c}) = q '' {j | C' j = c ∧ j ∉ ({σ (Fin.last k)} : Set (Fin k'))} := by
  have hC' : ∀ j : Fin k, C' (σ j.castSucc) = C j := fun j => by
    have := congrFun hC j.castSucc
    rwa [Fin.snoc_castSucc] at this
  ext x
  constructor
  · rintro ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨σ j.castSucc, ⟨(hC' j).trans hj, fun h' => (Fin.castSucc_lt_last j).ne (σ.injective h')⟩,
      (h j).symm⟩
  · rintro ⟨m, ⟨hm, hm'⟩, rfl⟩
    obtain ⟨x, rfl⟩ := σ.surjective m
    obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 (fun h' => hm' (congrArg σ h') : x ≠ Fin.last k)
    exact ⟨p j, ⟨j, (hC' j).symm.trans hm, rfl⟩, h j⟩

/-- A free disc about a point of the second kind gives a free stabilisation. -/
theorem isFreeStabilisation_of_isFreeDisc {P Q : LinkDiagram l} {i : Fin P.k}
    {σ τ : Fin (P.k + 1) ≃ Fin Q.k}
    (hσ : Q.component ∘ σ = Fin.snoc P.component (P.component i))
    (hτ : Q.component ∘ τ = Fin.snoc P.component (P.component i))
    {ψ : ℂ → P.Surface} {O : Set ℂ}
    (hfree : IsFreeDisc P.toPointedDiagram (range P.z) (P.z i) ψ O)
    (e₀ : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface) (heo : IsOrientationPreservingOn e₀ univ)
    (hlow : range (fun i => range (e₀ ∘ hfree.stabilised.lower i)) = range (range ∘ Q.lower))
    (hup : range (fun i => range (e₀ ∘ hfree.stabilised.upper i)) = range (range ∘ Q.upper))
    (hwj : ∀ j, e₀ (P.w j) = Q.w (σ j.castSucc)) (hw0 : e₀ (ψ 0) = Q.w (σ (Fin.last _)))
    (hzj : ∀ j, j ≠ i → e₀ (P.z j) = Q.z (τ j.castSucc)) (hz1 : e₀ (ψ 1) = Q.z (τ i.castSucc))
    (hzm : e₀ (ψ (-1)) = Q.z (τ (Fin.last _))) : P.IsFreeStabilisation Q i := by
  have hei : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₀ x : ℂ →L[ℝ] ℂ).det := fun x =>
    heo x (mem_univ x)
  have hψ := hfree.isDisc
  have hO := hfree.subset
  have hU : ball (0 : ℂ) 2 ⊆ O := ball_subset_closedBall.trans hO
  obtain ⟨g, hg, hgfix, hg0⟩ := exists_diffeomorph_push (hψ.isOpen_image isOpen_ball hU)
    ((convex_ball (0 : ℂ) 2).isPreconnected.image ψ (hψ.contMDiffOn.continuousOn.mono hU))
    (mem_image_of_mem ψ (mem_ball_self two_pos))
    (mem_image_of_mem ψ (show (1 : ℂ) ∈ ball (0 : ℂ) 2 by simp))
  have hgo : ∀ x ∈ obstacles P.toPointedDiagram (range P.z) (P.z i), g x = x := fun x hx =>
    hgfix x fun h => disjoint_left.1 hfree.avoids (image_mono ball_subset_closedBall h) hx
  set φ : ℂ → Q.Surface := e₀ ∘ ψ
  have hφ : IsDisc φ O := ⟨hψ.isOpen, e₀.contMDiff.comp_contMDiffOn hψ.contMDiffOn,
    fun a ha b hb h => hψ.injOn ha hb (e₀.injective h), fun z hz =>
      det_mfderiv_comp_pos (hψ.mdifferentiableAt hz) (e₀.contMDiff.mdifferentiable (by simp) _)
        (hψ.det_pos z hz) (hei _)⟩
  obtain ⟨c, hcO, hcφ, hcs⟩ := Stab.exists_chart_of_injOn hφ.isOpen hφ.contMDiffOn hφ.injOn
    fun z hz => (bijective_of_det_ne_zero (hφ.det_pos z hz).ne').1
  have hc : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ Q.Surface :=
    c.mem_maximalAtlas_of_contMDiffOn hcs (by rw [hcφ, hcO]; exact hφ.contMDiffOn)
  let e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface := g.trans e₀
  have heo : ∀ x ∈ obstacles P.toPointedDiagram (range P.z) (P.z i), e x = e₀ x := fun x hx =>
    congrArg e₀ (hgo x hx)
  set n : Fin Q.k := σ (Fin.last _)
  have hsphere : ∀ t : ℂ, e₀ '' range (discCircle ψ t) = c.symm '' sphere t 1 := fun t => by
    rw [range_discCircle, hcφ, image_comp]
  have hlow' : range (range ∘ Q.lower) =
      insert (c.symm '' sphere (-(1 / 2)) 1) (range fun i => range (e ∘ P.lower i)) := by
    refine hlow.symm.trans ((range_comp_eq_insert e₀ hfree.range_lower).trans ?_)
    rw [hsphere]
    exact congrArg (insert _) (congrArg range (funext fun j => congrArg range (funext fun u =>
      (heo _ (Or.inl (Or.inl (Or.inl (mem_iUnion.2 ⟨j, u, rfl⟩))))).symm)))
  have hup' : range (range ∘ Q.upper) =
      insert (c.symm '' sphere (1 / 2) 1) (range fun i => range (e ∘ P.upper i)) := by
    refine hup.symm.trans ((range_comp_eq_insert e₀ hfree.range_upper).trans ?_)
    rw [hsphere]
    exact congrArg (insert _) (congrArg range (funext fun j => congrArg range (funext fun u =>
      (heo _ (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨j, u, rfl⟩))))).symm)))
  have hdis : Disjoint (c.symm '' (closedBall (-(1 / 2)) 1 ∪ closedBall (1 / 2) 1))
      (e '' ((⋃ i, range (P.lower i)) ∪ ⋃ j, range (P.upper j))) := by
    refine disjoint_left.2 ?_
    rintro _ ⟨ζ, hζ, rfl⟩ ⟨x, hx, hxe⟩
    rw [hcφ, heo x (Or.inl (Or.inl hx))] at hxe
    exact disjoint_left.1 hfree.avoids (mem_image_of_mem ψ (twoDiscs_subset hζ))
      (e₀.injective hxe ▸ Or.inl (Or.inl hx))
  have hn : τ (Fin.last _) = n := by
    refine LinkDiagram.eq_of_mem_lower Q (A := c.symm '' ball (-(1 / 2)) 1)
      ((convex_ball _ _).isPreconnected.image _ (c.continuousOn_symm.mono fun _ h => hcO.symm ▸
        hO (twoDiscs_subset (Or.inl (ball_subset_closedBall h)))))
      (disjoint_disc c (fun _ h => hcO.symm ▸ hO (twoDiscs_subset (Or.inl h))) hlow'
        (hdis.mono (image_mono subset_union_left) (image_mono subset_union_left)))
      ⟨0, by simp; norm_num, hcφ ▸ hw0⟩ (Or.inr ⟨-1, by simp [dist_eq_norm]; norm_num, hcφ ▸ hzm⟩)
  refine ⟨e, n, c, -(1 / 2), 1 / 2, 1, 1, fun x _ => ?_, fun q => ⟨?_, ?_⟩, ?_, hc, ?_,
    encard_sphere_inter_sphere, hdis, hlow', hup', ?_, ?_, ?_⟩
  · exact det_mfderiv_comp_pos (f := g) (g := e₀) (g.contMDiff.mdifferentiable (by simp) x)
      (e₀.contMDiff.mdifferentiable (by simp) _) (hg x) (hei _)
  · exact image_eq_of_numbering hσ (fun j => (heo _ (Or.inl (Or.inr ⟨j, rfl⟩))).trans (hwj j)) q
  · rw [← hn]
    refine image_eq_of_numbering hτ (fun j => ?_) q
    by_cases hj : j = i
    · rw [hj]
      refine Eq.trans ?_ hz1
      exact congrArg e₀ ((congrArg g hfree.centre.symm).trans hg0)
    · exact (heo _ (Or.inr ⟨⟨j, rfl⟩, fun h => hj (LinkDiagram.z_injective P h)⟩)).trans (hzj j hj)
  · have := congrFun hσ (Fin.last _)
    rwa [Fin.snoc_last] at this
  · rw [hcO]
    exact twoDiscs_subset.trans hO
  · exact ⟨0, ⟨by simp; norm_num, by simp; norm_num⟩, hcφ ▸ hw0⟩
  · exact ⟨-1, ⟨by simp [dist_eq_norm]; norm_num, by simp [dist_eq_norm]; norm_num⟩,
      hcφ ▸ hzm.trans (congrArg Q.z hn)⟩
  · refine ⟨1, ⟨by simp [dist_eq_norm]; norm_num, by simp [dist_eq_norm]; norm_num⟩, ?_⟩
    rw [hcφ]
    exact congrArg e₀ (hg0.symm.trans (congrArg g hfree.centre))

/-- **From numbered diagrams.**  A free step between numberings of two link diagrams is a free
stabilisation. -/
theorem isFreeStabilisation_of_isFreeStep {P Q : LinkDiagram l} {i : Fin P.k}
    {σ τ : Fin (P.k + 1) ≃ Fin Q.k}
    (hσ : Q.component ∘ σ = Fin.snoc P.component (P.component i))
    (hτ : Q.component ∘ τ = Fin.snoc P.component (P.component i))
    (h : (numbered P (Equiv.refl _) (Equiv.refl _)).IsFreeStep i (numbered Q σ τ)) :
    P.IsFreeStabilisation Q i := by
  obtain ⟨ψ, O, hfree, e₀, ⟨heo, hlow, hup, -⟩, hwj, hw0, hzj, hz1, hzm⟩ := h
  exact isFreeStabilisation_of_isFreeDisc hσ hτ hfree e₀ heo hlow hup hwj hw0 hzj hz1 hzm

end Links5
