/-
Smooth multicurves of an oriented surface have no null-homotopic components.
-/
import Canon.Lemmas.Skein.ClosedDomain.HomotopicClass

/-!
# Smooth multicurves and null-homotopic curves

A smooth multicurve of a surface is a finite disjoint union of smooth simple closed curves none of
which bounds a smooth disc.  On an oriented surface these are the finite disjoint unions of smooth
simple closed curves none of which is null-homotopic.

## Main results

* `Surface.isSmoothMulticurve_iff_not_nullhomotopic`: the multicurves by null-homotopic curves.
-/

open scoped Manifold ContDiff
open Set Function

namespace Surface

/-- A closed curve of period `1` is freely homotopic to a constant curve exactly when the map of
the circle `ℝ/ℤ` that it gives is null-homotopic. -/
private theorem exists_loopHomotopic_iff {X : Type*} [TopologicalSpace X] {γ : ℝ → X}
    (f : C(UnitAddCircle, X)) (hf : ∀ t : ℝ, f t = γ t) :
    (∃ x, LoopHomotopic γ fun _ => x) ↔ f.Nullhomotopic := by
  refine exists_congr fun x => ⟨fun ⟨H, hH, h0, h1, hp⟩ => ?_, fun ⟨H⟩ => ?_⟩
  · have hq : IsOpenQuotientMap (Prod.map id (fun t : ℝ => (t : UnitAddCircle)) :
        unitInterval × ℝ → unitInterval × UnitAddCircle) :=
      IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
    let G : unitInterval × UnitAddCircle → X := fun p =>
      Periodic.lift (f := fun t => H (p.1, t)) (fun t => hp p.1 t) p.2
    have hG : Continuous G := hq.isQuotientMap.continuous_iff.2
      (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    refine ⟨{ toFun := G, continuous_toFun := hG, map_zero_left := fun c => ?_,
              map_one_left := fun c => ?_ }⟩
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact (h0 t).trans (hf t).symm
    · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective c
      exact h1 t
  · refine ⟨fun p => H (projIcc 0 1 zero_le_one p.1, (p.2 : UnitAddCircle)), ?_, fun t => ?_,
      fun t => ?_, fun u t => ?_⟩
    · exact H.continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk
        ((AddCircle.continuous_mk' 1).comp continuous_snd))
    · simp [projIcc_left, hf]
    · simp [projIcc_right]
    · simp

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- A smooth simple closed curve of an oriented surface is swept out by an injective map of the
circle `ℝ/ℤ`, and it bounds a smooth disc exactly when such a map is null-homotopic. -/
private theorem exists_injective_nullhomotopic_iff (o : Manifold.Orientation (𝓡∂ 2) F)
    {C : Set F} (hC : IsSmoothSimpleClosedCurve C) :
    ∃ f : C(UnitAddCircle, F), Injective f ∧ range f = C ∧
      (BoundsSmoothDisk C ↔ f.Nullhomotopic) := by
  obtain ⟨γ, hγ, hp, hd, hinj, hi, rfl⟩ := hC
  let f : C(UnitAddCircle, F) := ⟨Periodic.lift (show Periodic γ 1 from hp),
    QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hγ.continuous⟩
  have hf : ∀ t : ℝ, f t = γ t := fun t => rfl
  have hS : IsCurveSystem fun _ : Fin 1 => γ :=
    { contMDiff := fun _ => hγ
      periodic := fun _ => hp
      mfderiv_ne_zero := fun _ t h => one_ne_zero (α := ℝ) (hd t (by rw [h]; rfl))
      eq_imp := fun i j t t' h => ⟨Subsingleton.elim i j, hinj t t' h⟩
      isInteriorPoint := fun _ => hi }
  refine ⟨f, fun a b hab => ?_, ?_, (hS.boundsSmoothDisk_range_iff o 0).trans
    (exists_loopHomotopic_iff f hf)⟩
  · obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective a
    obtain ⟨t', rfl⟩ := QuotientAddGroup.mk_surjective b
    obtain ⟨k, rfl⟩ := hinj t t' hab
    have hk : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff 1).2 ⟨k, by simp⟩
    exact (add_zero _).symm.trans (congrArg (((t : ℝ) : UnitAddCircle) + ·) hk.symm)
  · exact QuotientAddGroup.mk_surjective.range_comp f |>.symm

/-- On an oriented surface the smooth multicurves are the finite disjoint unions of smooth simple
closed curves none of which is null-homotopic. -/
theorem isSmoothMulticurve_iff_not_nullhomotopic (o : Manifold.Orientation (𝓡∂ 2) F)
    {C : Set F} : IsSmoothMulticurve C ↔
      ∃ (n : ℕ) (γ : Fin n → C(UnitAddCircle, F)),
        (∀ i, Injective (γ i) ∧ IsSmoothSimpleClosedCurve (range (γ i)) ∧
          ¬ (γ i).Nullhomotopic) ∧
        Pairwise (Disjoint on fun i => range (γ i)) ∧ C = ⋃ i, range (γ i) := by
  constructor
  · rintro ⟨n, c, hc, hd, rfl⟩
    choose f hf hr hn using fun i => exists_injective_nullhomotopic_iff o (hc i).1
    refine ⟨n, f, fun i => ⟨hf i, ?_, fun h => (hc i).2 ((hn i).2 h)⟩, ?_, ?_⟩
    · rw [hr i]
      exact (hc i).1
    · simpa only [hr] using hd
    · simp only [hr]
  · rintro ⟨n, γ, hγ, hd, rfl⟩
    refine ⟨n, fun i => range (γ i), fun i => ⟨(hγ i).2.1, fun h => (hγ i).2.2 ?_⟩, hd, rfl⟩
    obtain ⟨f, hf, hr, hn⟩ := exists_injective_nullhomotopic_iff o (hγ i).2.1
    have he := (f.continuous.isClosedEmbedding hf).isEmbedding
    choose g hg using fun a => hr.symm ▸ mem_range_self (f := γ i) a
    have hfg : f ∘ g = γ i := funext hg
    have hgc : Continuous g := he.continuous_iff.2 (hfg ▸ (γ i).continuous)
    have : γ i = f.comp ⟨g, hgc⟩ := ContinuousMap.ext fun a => (hg a).symm
    rw [this]
    exact (hn.1 h).comp_left ⟨g, hgc⟩

end Surface
