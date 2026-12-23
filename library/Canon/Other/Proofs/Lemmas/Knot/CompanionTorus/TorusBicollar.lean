import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.SatelliteTorus
import Canon.Other.Proofs.Lemmas.Manifold.EssentialTorus

/-!
# Incompressible tori of an exterior, read in the sphere

An incompressible torus in the exterior of a tube of the three-sphere has a bicollar in the sphere
which misses the tube, and it injects on fundamental groups into the complement of the core.

## Main results

* `Canon.exists_bicollar_of_isIncompressibleTorus`
-/

noncomputable section

open Set Metric Topology Function
open scoped unitInterval

namespace Canon

open SolidTorus

variable {f : Circle × ℂ → SphereThree}

/-- An incompressible torus in the exterior of a tube has a bicollar in the sphere off the tube,
which injects on fundamental groups into the complement of the core. -/
theorem exists_bicollar_of_isIncompressibleTorus (hf : IsOpenEmbedding f)
    {T : Set ↥(knotExterior fun p : SolidTorus => f (p.1, p.2))} (hT : IsIncompressibleTorus T) :
    ∃ e : Torus × ℝ → SphereThree, IsOpenEmbedding e ∧
      (∀ w, e w ∉ f '' (univ ×ˢ closedBall 0 1)) ∧
      (range (fun u : Torus => e (u, 0)) = Subtype.val '' T) ∧
      ∀ (ι : C(Torus, ↥(range fun z => f (z, 0))ᶜ)), (∀ u, (ι u : SphereThree) = e (u, 0)) →
        ∀ u, Injective (FundamentalGroup.map ι u) := by
  have hτ : IsTube fun p : SolidTorus => f (p.1, p.2) := ⟨f, hf, fun _ => rfl⟩
  obtain ⟨⟨φ⟩, hint, ⟨c, hc, hc0⟩, hinj⟩ := hT
  set D := f '' (univ ×ˢ closedBall (0 : ℂ) 1)
  have hDc : IsClosed D :=
    ((isCompact_univ.prod (isCompact_closedBall _ _)).image hf.continuous).isClosed
  have hmid : ∀ u : Torus, (c (φ.symm u, ⟨0, by simp⟩) : SphereThree) ∉ D := by
    intro u hD
    rw [hc0] at hD
    obtain ⟨⟨z, w⟩, ⟨-, hw⟩, e⟩ := hD
    rcases (mem_closedBall_zero_iff.1 hw).lt_or_eq with h | h
    · exact (knotExterior_eq f).le (φ.symm u).1.2
        ⟨(z, w), ⟨mem_univ _, mem_ball_zero_iff.2 h⟩, e⟩
    · have hb : (φ.symm u).1 ∈
          manifoldBoundary 3 ↥(knotExterior fun p : SolidTorus => f (p.1, p.2)) := by
        rw [hτ.manifoldBoundary_knotExterior manifoldInterior_eq_univ_of_chartedSpace]
        exact ⟨(z, ⟨w, mem_sphere_zero_iff_norm.2 h⟩), Subtype.ext e⟩
      exact hb (hint (φ.symm u).2)
  have hcc : Continuous fun w : Torus × Ioo (-1 : ℝ) 1 => (c (φ.symm w.1, w.2) : SphereThree) :=
    continuous_subtype_val.comp (hc.continuous.comp (by fun_prop))
  obtain ⟨A, B, -, hB, hA', hB', hAB⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (⟨0, by simp⟩ : Ioo (-1 : ℝ) 1))) (hDc.isOpen_compl.preimage hcc)
    (by rintro ⟨u, t⟩ ⟨-, rfl⟩; exact hmid u)
  obtain ⟨η, hη, hηB⟩ := Metric.isOpen_iff.1 hB _ (hB' rfl)
  set η' := min η 1 with hη'
  have hη'0 : 0 < η' := lt_min hη one_pos
  let g : ℝ → Ioo (-1 : ℝ) 1 := fun t =>
    ⟨η' * (orderIsoIooNegOneOne ℝ t : Ioo (-1 : ℝ) 1), by
      have h1 := (orderIsoIooNegOneOne ℝ t).2
      constructor <;> nlinarith [h1.1, h1.2, min_le_right η 1]⟩
  have hg : IsOpenEmbedding g :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.of_comp g
      ((Homeomorph.mulLeft₀ η' hη'0.ne').isOpenEmbedding.comp
      (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
        (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))
  have hg0 : g 0 = ⟨0, by simp⟩ :=
    Subtype.ext (by simp [g, orderIsoIooNegOneOne, Set.codRestrict])
  have hgd : ∀ w : Torus × ℝ, (c (φ.symm w.1, g w.2) : SphereThree) ∉ D := fun w =>
    hAB (show (w.1, g w.2) ∈ A ×ˢ B from ⟨hA' (mem_univ _), hηB (by
      rw [Metric.mem_ball, Subtype.dist_eq, dist_zero_right, Real.norm_eq_abs]
      show |η' * _| < η
      rw [abs_mul, abs_of_pos hη'0]
      exact (mul_lt_of_lt_one_right hη'0 (abs_lt.2 (orderIsoIooNegOneOne ℝ w.2).2)).trans_le
        (min_le_left _ _))⟩)
  let e : Torus × ℝ → SphereThree := fun w => c (φ.symm w.1, g w.2)
  have hmidE : ∀ u, e (u, 0) = (φ.symm u).1 := fun u => by simp only [e, hg0, hc0]
  refine ⟨e, ?_, hgd, ?_, fun ι hι u => ?_⟩
  · -- the part of the exterior off the closed tube is open in the sphere
    let O : Set ↥(knotExterior fun p : SolidTorus => f (p.1, p.2)) := Subtype.val ⁻¹' Dᶜ
    have hmap : IsOpenEmbedding fun w : Torus × ℝ => c (φ.symm w.1, g w.2) :=
      hc.comp (φ.symm.isOpenEmbedding.prodMap hg)
    refine ⟨IsEmbedding.subtypeVal.comp hmap.isEmbedding, ?_⟩
    obtain ⟨W, hW, hWc⟩ := isOpen_induced_iff.1 hmap.isOpen_range
    have : range e = W ∩ Dᶜ := by
      ext x
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨show c (φ.symm w.1, g w.2) ∈ Subtype.val ⁻¹' W from hWc ▸ mem_range_self w, hgd w⟩
      · rintro ⟨hxW, hxD⟩
        have hxE : x ∈ (knotExterior fun p : SolidTorus => f (p.1, p.2)) := by
          rw [knotExterior_eq]
          exact fun h => hxD (image_mono (prod_mono_right ball_subset_closedBall) h)
        obtain ⟨w, hw⟩ : (⟨x, hxE⟩ : (knotExterior fun p : SolidTorus => f (p.1, p.2))) ∈
            range fun w : Torus × ℝ => c (φ.symm w.1, g w.2) := hWc ▸ (show _ ∈ Subtype.val ⁻¹' W from hxW)
        exact ⟨w, congrArg Subtype.val hw⟩
    rw [this]
    exact hW.inter hDc.isOpen_compl
  · ext x
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨_, (φ.symm u).2, (hmidE u).symm⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨φ ⟨y, hy⟩, (hmidE _).trans (by rw [φ.symm_apply_apply])⟩
  · obtain ⟨r, hr⟩ := hτ.exists_retraction
    have hK' : ∀ y : ↥(range fun z => f (z, 0))ᶜ,
        (y : SphereThree) ∈ (tubeCore fun p : SolidTorus => f (p.1, p.2))ᶜ := fun y => by
      simp [tubeCore, Function.comp_def, core]
    let r' : C(↥(range fun z => f (z, 0))ᶜ, (knotExterior fun p : SolidTorus => f (p.1, p.2))) :=
      r.comp ⟨fun y => ⟨y, hK' y⟩, by fun_prop⟩
    refine fundamentalGroup_map_injective_of_comp (g := r') ?_
    have hcomp : r'.comp ι =
        (⟨Subtype.val, continuous_subtype_val⟩ :
          C(T, (knotExterior fun p : SolidTorus => f (p.1, p.2)))).comp
          (φ.symm : C(Torus, T)) := ContinuousMap.ext fun v => by
      show r ⟨(ι v : SphereThree), _⟩ = (φ.symm v).1
      refine Eq.trans ?_ (hr (φ.symm v).1)
      exact congrArg r (Subtype.ext ((hι v).trans (hmidE v)))
    rw [hcomp]
    intro p q hpq
    refine (fundamentalGroup_map_bijective_of_homeomorph φ.symm u).1 (hinj (φ.symm u) ?_)
    induction p using Path.Homotopic.Quotient.ind with | mk γ =>
    induction q using Path.Homotopic.Quotient.ind with | mk δ =>
    exact hpq

end Canon

end
