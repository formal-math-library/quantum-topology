/-
Convergence to a curve with a given presentation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Compact.Converge
import Canon.Lemmas.StableMappingClass.Moduli.Convergence.ChangeCoordinates
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Presentation

/-!
# Convergence to a presented curve

A stable curve presented by a surface with pairs of points and marked points is the limit of every
family of curves nearly within these data, in any coordinates at the points of the pairs and at
the marked points: the coordinates are carried to the curve by the presentation.

## Main results

* `StableMappingClass.Recon.tendsto_mk_of_isPresented`.
-/

open Set Function Filter Topology Metric StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {ι : Type*}
  {g n : ℕ}

/-- **Curves nearly within a presentation converge to the presented curve.** -/
theorem tendsto_mk_of_isPresented {C : StableNodalCurve g n} {node : ι → X × X}
    {m : Fin n → X} (hC : IsPresented C (range fun k => s((node k).1, (node k).2)) m)
    (hinj : Injective fun k => s((node k).1, (node k).2))
    {z : (ι × Bool) ⊕ Fin n → OpenPartialHomeomorph X ℂ}
    (hz : IsCoordinateSystem
      (Sum.elim (fun p => cond p.2 (node p.1).2 (node p.1).1) m) z)
    {l : Filter (StableNodalCurve g n)}
    (hl : ∀ r ∈ Ioc (0 : ℝ) 1, ∀ ε > 0, ∀ᶠ D in l, IsNearlyWithin z r ε D) :
    Tendsto StableNodalCurve.Moduli.mk l (𝓝 (StableNodalCurve.Moduli.mk C)) := by
  classical
  obtain ⟨e, hP, hm⟩ := hC
  have hpair : ∀ k : Fin C.nodes, ∃ j : ι,
      s(e.toEquiv (node j).1, e.toEquiv (node j).2) = s((C.node k).1, (C.node k).2) := fun k => by
    obtain ⟨_, ⟨j, rfl⟩, hj⟩ := hP.ge (mem_range_self k)
    exact ⟨j, hj⟩
  choose π hπ using hpair
  have hπb : Bijective π := by
    refine ⟨fun k l hkl => nodePair_injective C ?_, fun j => ?_⟩
    · exact (hπ k).symm.trans (hkl ▸ hπ l)
    · obtain ⟨k, hk⟩ := hP.le (mem_image_of_mem _ (mem_range_self j))
      refine ⟨k, hinj (Sym2.map.injective e.toEquiv.injective ?_)⟩
      exact (hπ k).trans hk
  let γ := biholSymm e
  let τ : Fin C.nodes → Bool ≃ Bool := fun k =>
    if e.toEquiv (node (π k)).1 = (C.node k).1 then Equiv.refl Bool else Equiv.boolNot
  set E := Equiv.sumCongr (Equiv.prodShear (Equiv.ofBijective π hπb) τ) (Equiv.refl (Fin n))
  set q := Sum.elim (fun p : ι × Bool => cond p.2 (node p.1).2 (node p.1).1) m
  set p := Sum.elim (toNodalCurve C).branch C.mark
  have hpq : ∀ s, e.toEquiv (q (E s)) = p s := by
    rintro (⟨k, b⟩ | j)
    · change e.toEquiv (cond (τ k b) (node (π k)).2 (node (π k)).1) =
        if b then (C.node k).2 else (C.node k).1
      rcases Sym2.eq_iff.1 (hπ k) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hτ : τ k = Equiv.refl Bool := if_pos h₁
        rw [hτ]
        cases b <;> simp [h₁, h₂]
      · have hτ : τ k = Equiv.boolNot := if_neg fun h =>
          (toNodalCurve C).node_fst_ne_snd k (h.symm.trans h₁)
        rw [hτ]
        cases b <;> simp [h₁, h₂]
    · exact (hm j).symm
  set H := (biholHomeomorph γ).toOpenPartialHomeomorph
  have hqp : ∀ s, γ.toEquiv (p s) = q (E s) := fun s => by
    rw [← hpq s]
    exact e.toEquiv.symm_apply_apply _
  have hw : IsCoordinateSystem p fun s => H.trans (z (E s)) := by
    refine ⟨fun s => ⟨?_, ⟨mem_univ _, ?_⟩, ?_, ?_⟩, fun s t hst => ?_⟩
    · have hd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (H.trans (z (E s))) (H.trans (z (E s))).source :=
        ((contMDiffOn_of_mem_maximalAtlas (hz.1 (E s)).1).mdifferentiableOn (by simp)).comp
          γ.mdifferentiable_toFun.mdifferentiableOn fun y hy => hy.2
      exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
        (contMDiffOn_omega_of_mdifferentiableOn (H.trans (z (E s))).open_source hd)
        (contMDiffOn_omega_of_mdifferentiableOn (H.trans (z (E s))).open_target
          (mdifferentiableOn_symm_of_holomorphic hd))
    · change γ.toEquiv (p s) ∈ (z (E s)).source
      exact hqp s ▸ (hz.1 (E s)).2.1
    · change z (E s) (γ.toEquiv (p s)) = 0
      rw [hqp]
      exact (hz.1 (E s)).2.2.1
    · exact fun v hv => ⟨(hz.1 (E s)).2.2.2 hv, mem_univ _⟩
    · rw [Function.onFun, Set.disjoint_left]
      rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, huv⟩
      exact Set.disjoint_left.1 (hz.2 (E.injective.ne hst)) (mem_image_of_mem _ hu)
        ⟨v, hv, γ.toEquiv.symm.injective huv⟩
  exact tendsto_mk_of_isNearlyWithin C _ hw l fun r hr ε hε =>
    (hl r hr ε hε).mono fun D ⟨h, hh⟩ =>
      ⟨_, IsNearlyWithinBy.comp_biholomorph γ (Equiv.ofBijective π hπb) τ hh⟩

end StableMappingClass.Recon
