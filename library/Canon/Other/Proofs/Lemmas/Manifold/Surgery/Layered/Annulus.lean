import Canon.Other.Proofs.Lemmas.Knot.LinkPoints.MovedComponent
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Basic

/-!
# Annuli below a layer collar

A curve at level zero is moved below to another one when, for every compact set of positive
levels, a smooth family of embedded circles leads from one to the other off that set. Two disjoint
curves cobound an annulus below when one is moved below to the other; the circles need not be
disjoint from one another.

## Main definitions

* `LayerCollar.IsMovedBelow`;
* `LayerCollar.CoboundAnnulusBelow`.

## Main results

* `LayerCollar.IsMovedBelow.symm`, `LayerCollar.IsMovedBelow.trans`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.LayerCollar

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  (c : LayerCollar F)

/-- Off every compact set of positive levels a smooth family of embedded circles leads from the
first curve at level zero to the second. -/
def IsMovedBelow (x y : SimpleClosedCurve (𝓡 2) F) : Prop :=
  ∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K → K ⊆ c.toFun '' (univ ×ˢ Ioi 0) →
    ∃ a : ℝ → ℝ → EuclideanSpace ℝ (Fin 3), ContDiff ℝ ∞ (uncurry a) ∧ (∀ u, Periodic (a u) 1) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, (∀ t, deriv (a u) t ≠ 0) ∧
        (∀ s t, a u s = a u t → ∃ k : ℤ, t = s + k) ∧ Disjoint (range (a u)) K) ∧
      range (a 0) = (fun p => c.toFun (p, 0)) '' x.range ∧
      range (a 1) = (fun p => c.toFun (p, 0)) '' y.range

/-- Two disjoint curves at level zero, one moved below to the other. -/
def CoboundAnnulusBelow (x y : SimpleClosedCurve (𝓡 2) F) : Prop :=
  Disjoint x.range y.range ∧ c.IsMovedBelow x y

variable {c}

/-- Moving below is symmetric. -/
theorem IsMovedBelow.symm {x y : SimpleClosedCurve (𝓡 2) F} (h : c.IsMovedBelow x y) :
    c.IsMovedBelow y x := fun K hK hKs => by
  obtain ⟨a, ha, hp, hfam, h0, h1⟩ := h K hK hKs
  refine ⟨fun u => a (1 - u), ?_, fun u => hp (1 - u), fun u hu => ?_, by simpa using h1,
    by simpa using h0⟩
  · exact ha.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd)
  · exact hfam (1 - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩

/-- Moving below is transitive. -/
theorem IsMovedBelow.trans {x y z : SimpleClosedCurve (𝓡 2) F} (h : c.IsMovedBelow x y)
    (h' : c.IsMovedBelow y z) : c.IsMovedBelow x z := fun K hK hKs => by
  obtain ⟨a, ha, hp, hfam, h0, h1⟩ := h K hK hKs
  obtain ⟨b, hb, hbp, hfamb, hb0, hb1⟩ := h' K hK hKs
  obtain ⟨C, hC, hCp, hCf, hC0, hC1⟩ :=
    exists_family_concat ha hp hfam hb hbp hfamb (h1.trans hb0.symm)
  exact ⟨C, hC, hCp, hCf, hC0.trans h0, hC1.trans hb1⟩

/-- A curve is moved below along a smooth family of diffeomorphisms of the surface. -/
theorem IsMovedBelow.of_family {x y p : SimpleClosedCurve (𝓡 2) F}
    (Φ : ℝ → (F ≃ₘ⟮𝓡 2, 𝓡 2⟯ F))
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ fun z : ℝ × F => Φ z.1 z.2)
    (hx : Φ 0 '' p.range = x.range) (hy : Φ 1 '' p.range = y.range) : c.IsMovedBelow x y :=
  fun K _ hKs => by
  have hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ c.toFun := c.isLocalDiffeomorph.contMDiff
  refine ⟨fun u t => c.toFun (Φ u (p t), 0), contMDiff_iff_contDiff.1 (hc.comp
      ((hΦ.comp (contDiff_fst.contMDiff.prodMk
        (p.contMDiff_toFun.comp contDiff_snd.contMDiff))).prodMk contMDiff_const)),
    fun u t => by simp only [p.periodic t], fun u _ =>
      ⟨fun t h0 => ?_, fun s t h => ?_, ?_⟩, ?_, ?_⟩
  · have hd : MDifferentiableAt 𝓘(ℝ) (𝓡 2) (Φ u ∘ p.toFun) t :=
      (((Φ u).contMDiff.comp p.contMDiff_toFun).mdifferentiableAt (by simp))
    have h1 : HasMFDerivAt 𝓘(ℝ) ((𝓡 2).prod 𝓘(ℝ)) (fun t => (Φ u (p t), (0 : ℝ))) t
        ((mfderiv 𝓘(ℝ) (𝓡 2) (Φ u ∘ p.toFun) t).prod 0) :=
      hd.hasMFDerivAt.prodMk (hasMFDerivAt_const _ _)
    have h2 : HasMFDerivAt 𝓘(ℝ) (𝓡 3) (fun t => c.toFun (Φ u (p t), 0)) t _ :=
      ((hc.mdifferentiableAt (by simp)).hasMFDerivAt).comp t h1
    have h3 : mfderiv 𝓘(ℝ) (𝓡 3) (fun t => c.toFun (Φ u (p t), 0)) t (1 : ℝ) = 0 := by
      rw [mfderiv_eq_fderiv]; exact h0
    rw [h2.mfderiv] at h3
    have h4 : mfderiv 𝓘(ℝ) (𝓡 2) (Φ u ∘ p.toFun) t (1 : ℝ) = 0 := congrArg Prod.fst
      ((bijective_differential (c.isLocalDiffeomorph (Φ u (p t), 0)) (by simp)).1
        (h3.trans (map_zero _).symm))
    rw [mfderiv_comp t ((Φ u).mdifferentiable (by simp) _)
      (p.contMDiff_toFun.mdifferentiableAt (by simp))] at h4
    exact p.immersion t ((bijective_differential ((Φ u).isLocalDiffeomorph (p t))
      (n := ∞) (by simp)).1 (h4.trans (map_zero _).symm))
  · exact p.injective_mod s t ((Φ u).injective (Prod.ext_iff.1 (c.injective h)).1)
  · rw [disjoint_left]
    rintro _ ⟨t, rfl⟩ h
    obtain ⟨w, ⟨-, hw⟩, hw'⟩ := hKs h
    exact (ne_of_gt (mem_Ioi.1 hw)) (Prod.ext_iff.1 (c.injective hw')).2
  · rw [← hx, image_image, SimpleClosedCurve.range, ← range_comp]; rfl
  · rw [← hy, image_image, SimpleClosedCurve.range, ← range_comp]; rfl

/-- A curve is moved below to its images under maps isotopic to the identity. -/
theorem IsMovedBelow.of_isotopy {x y : SimpleClosedCurve (𝓡 2) F} {h : F → F}
    (hh : IsCompactlyIsotopicToId (𝓡 2) h) (hy : h '' x.range = y.range) :
    c.IsMovedBelow x y := by
  obtain ⟨Φ, hΦ, -, hΦ0, rfl, -⟩ := hh
  exact .of_family Φ hΦ (by simp [hΦ0]) hy

/-- Cobounding an annulus below is symmetric. -/
theorem CoboundAnnulusBelow.symm {x y : SimpleClosedCurve (𝓡 2) F}
    (h : c.CoboundAnnulusBelow x y) : c.CoboundAnnulusBelow y x :=
  ⟨h.1.symm, h.2.symm⟩

end Canon.LayerCollar

end
