import Canon.Other.Proofs.HigherCategory.Bordism.Framed
import Canon.Other.Proofs.HigherCategory.SegalSpace.Dualizable

/-!
# The point as a bordism

The point, thickened to the open unit cube, and the positively framed point.
-/

open CategoryTheory Opposite Set Filter
open scoped ContDiff

namespace Canon.Bordism

variable {n l : ℕ} {a : SimplexCategory}

/-- The constant grid of intervals `[0, 1]`. -/
def unitGrid (k : Fin n → ℕ) (l : ℕ) : IntervalGrid k l := fun _ ↦
  { lo := fun _ _ ↦ 0
    hi := fun _ _ ↦ 1
    continuous_lo := fun _ ↦ continuous_const
    continuous_hi := fun _ ↦ continuous_const
    lo_lt_hi := fun _ _ ↦ one_pos
    monotone_lo := fun _ _ _ _ ↦ le_rfl
    monotone_hi := fun _ _ _ _ ↦ le_rfl }

/-- The constant family `{0} × (0, 1)^n` in `ℝ^∞ × ℝ^n`. -/
def cubeFamily (n l : ℕ) : Set (Point n l) := {p | p.1.1 = 0 ∧ ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1}

theorem verticalTangent_cubeFamily {p : Point n l} (hp : p ∈ cubeFamily n l) :
    verticalTangent (cubeFamily n l) p =
      Submodule.span ℝ (range fun i ↦ ((0, Pi.single i 1) : Ambient n)) := by
  let L : Submodule ℝ (Ambient n) := (LinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ)).ker
  have hL : Submodule.span ℝ (range fun i ↦ ((0, Pi.single i 1) : Ambient n)) = L := by
    refine le_antisymm (Submodule.span_le.2 ?_) fun x hx ↦ ?_
    · rintro _ ⟨i, rfl⟩; rfl
    · have h₁ : x.1 = 0 := hx
      have : x = ∑ i, x.2 i • ((0, Pi.single i 1) : Ambient n) := by
        ext j
        · simp [h₁, Prod.fst_sum]
        · simp [Prod.snd_sum, Pi.single_apply]
      rw [this]
      exact Submodule.sum_mem _ fun i _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  rw [hL]
  have hU : IsOpen {e : Ambient n | ∀ i, e.2 i ∈ Ioo (0 : ℝ) 1} := by
    simp only [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Ioo.preimage ((continuous_apply i).comp continuous_snd)
  have hev : fibre (cubeFamily n l) p.2 =ᶠ[nhds p.1] (L : Set (Ambient n)) :=
    eventuallyEq_set.2 ((hU.eventually_mem hp.2).mono fun e he ↦ ⟨fun h ↦ h.1, fun h ↦ ⟨h, he⟩⟩)
  rw [verticalTangent, tangentConeAt_congr (nhdsWithin_eq_iff_eventuallyEq.2 hev)]
  refine le_antisymm (Submodule.span_le.2 ?_) fun v hv ↦ Submodule.subset_span ?_
  · intro v hv
    have hc : IsClosed (L : Set (Ambient n)) := isClosed_singleton.preimage continuous_fst
    obtain ⟨ι, F, hF, c, d, -, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have := hF
    refine hc.mem_of_tendsto hlim (hmem.mono fun i hi ↦ L.smul_mem _ ?_)
    simpa using L.sub_mem hi (show p.1 ∈ L from hp.1)
  · simpa using mem_tangentConeAt_of_segment_subset (y := p.1 + v)
      (L.convex.segment_subset (show p.1 ∈ L from hp.1) (L.add_mem hp.1 hv))

theorem isBordismFamily_cube : IsBordismFamily (unitGrid (fun _ : Fin n ↦ 0) l)
    (cubeFamily n l) where
  mem_box p hp := hp.2
  exists_chart := by
    refine ⟨0, fun p hp j _ ↦ congrFun hp.1 j, fun q hq ↦ ?_⟩
    let Φ : OpenPartialHomeomorph (((Fin 0 → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l)
        (((Fin 0 → ℝ) × (Fin n → ℝ)) × TopologicalSimplex l) :=
      (OpenPartialHomeomorph.refl _).restrOpen (inclPoint 0 ⁻¹' {p | ∀ i, p.1.2 i ∈ Ioo (0 : ℝ) 1})
        (IsOpen.preimage (continuous_inclPoint 0) (by
          simp only [Set.ofPred_forall]
          exact isOpen_iInter_of_finite fun i ↦ isOpen_Ioo.preimage
            (((continuous_apply i).comp continuous_snd).comp continuous_fst)))
    refine ⟨Φ, ⊤, ⟨trivial, hq.2⟩, ?_, fun _ _ ↦ rfl,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id,
      IsSmoothAlongFibres.of_contDiff (g := id) contDiff_id, fun q hq ↦ ?_⟩
    · rw [finrank_top, Module.finrank_prod]; simp
    · exact ⟨fun _ ↦ trivial, fun _ ↦
        ⟨funext fun j ↦ by simp [inclPoint], hq.2⟩⟩
  isClosed p hp hbox := by
    refine ⟨?_, hbox⟩
    have : cubeFamily n l ⊆ (fun p : Point n l ↦ p.1.1) ⁻¹' {0} := fun p hp ↦ hp.1
    exact closure_minimal this
      (isClosed_singleton.preimage (continuous_fst.comp continuous_fst)) hp
  proper K hK hKbox := by
    have : cubeFamily n l ∩ timeParam ⁻¹' K =
        (fun q ↦ (((0 : ℕ → ℝ), q.1), q.2)) '' K := by
      ext ⟨⟨x, t⟩, s⟩
      constructor
      · rintro ⟨⟨h, -⟩, hK⟩
        exact ⟨(t, s), hK, by simp [show x = 0 from h]⟩
      · rintro ⟨q, hq, h⟩
        simp only [Prod.mk.injEq] at h
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
        exact ⟨⟨rfl, hKbox hq⟩, hq⟩
    rw [this]
    exact hK.image (by fun_prop)
  bounded := by
    refine (Bornology.isBounded_singleton (x := (0 : ℕ → ℝ))).subset ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hp.1
  submersive p hp i j _ := by
    refine fun v ↦ ⟨(0, v), ?_, fun _ _ ↦ rfl⟩
    · rw [verticalTangent_cubeFamily hp]
      have : ∀ w : Fin n → ℝ, ((0, w) : Ambient n) =
          ∑ k, w k • ((0, Pi.single k 1) : Ambient n) := fun w ↦ by
        ext j
        · simp [Prod.fst_sum]
        · simp [Prod.snd_sum, Pi.single_apply]
      rw [this]
      exact Submodule.sum_mem _ fun k _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self k))

/-- The point, as the constant family of the open unit cubes with one label. -/
noncomputable def BordismFamily.point (n l : ℕ) : BordismFamily n 1 (fun _ ↦ 0) l where
  intervals := unitGrid _ l
  part _ := cubeFamily n l
  isBordismFamily _ := isBordismFamily_cube
  disjoint x y h := absurd (Subsingleton.elim x y) h

theorem BordismFamily.total_point : (BordismFamily.point n l).total = cubeFamily n l :=
  Set.iUnion_const _

/-- The standard framing of a family of unit cubes. -/
noncomputable def Framing.standard (n : ℕ) (a : SimplexCategory) :
    Framing (BordismFamily.point n a.len).total where
  vec _ i := (0, Pi.single i 1)
  continuous_vec := continuous_const
  linearIndependent _ := LinearIndependent.of_comp (LinearMap.snd ℝ (ℕ → ℝ) (Fin n → ℝ))
    (Pi.linearIndependent_single_one (Fin n) ℝ)
  span_eq p := by
    have hp : p.1 ∈ cubeFamily n a.len := BordismFamily.total_point ▸ p.2
    exact (verticalTangent_cubeFamily hp).symm.trans
      (congrArg (verticalTangent · p.1) BordismFamily.total_point.symm)

end Canon.Bordism

namespace Canon

open Bordism

/-- The positively framed point: `{0} × (0, 1)^n` with the standard framing, as an object of
framed bordisms.


-/
noncomputable def PBordFr.point (n : ℕ) : GammaSpace.Object (PBordFr n) :=
  ⟨BordismFamily.point n 0, Framing.standard n (SimplexCategory.mk 0)⟩

end Canon
