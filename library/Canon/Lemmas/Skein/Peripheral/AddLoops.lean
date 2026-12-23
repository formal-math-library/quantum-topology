/-
Every diagram of curves on a punctured surface extends to a diagram that contains a small loop
around each puncture.
-/
import Canon.Lemmas.Skein.AnnulusClass
import Canon.Lemmas.Skein.ChebyshevFrobenius.Generators
import Canon.Lemmas.Skein.ChebyshevFrobenius.PunctureClass
import Canon.Lemmas.Skein.Peripheral.Essential
import Canon.Lemmas.Skein.Peripheral.Monomial

/-!
# Adding small loops around the punctures to a diagram

Let `ι` present the oriented surface `F` as a closed surface with finitely many points removed,
not the sphere with at most two points removed.  A small loop around a puncture bounds no disc,
and its class in the skein algebra determines the puncture.  So small loops around the punctures
whose class is not yet the class of a curve of a given primitive diagram can be added to the
diagram, close to the punctures.

## Main results

* `Surface.isSmoothSimpleClosedCurve_iff_exists_circle`: the smooth simple closed curves are the
  images of the injective regular smooth maps of the circle to the interior of the surface.
* `Skein.KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround`: the smooth
  small loops around one puncture have one class.
* `Skein.KCF.exists_disjoint_peripheral_loops`: pairwise disjoint smooth small loops around the
  punctures, away from a given compact set.
* `Skein.ThreadedDiagram.exists_embedding_of_peripheral`: every diagram is contained in a diagram
  with a curve of the class of the small loops around each puncture.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The smooth simple closed curves of a surface charted over the half-plane are the images of
the injective continuous maps of the circle to its interior which are smooth and regular as
functions of the angle. -/
theorem isSmoothSimpleClosedCurve_iff_exists_circle {C : Set F} :
    IsSmoothSimpleClosedCurve C ↔ ∃ γ : C(Circle, F), Function.Injective γ ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun t : ℝ => γ (Circle.exp t)) ∧
      (∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) ∧
      (∀ z, (𝓡∂ 2).IsInteriorPoint (γ z)) ∧ Set.range γ = C := by
  constructor
  · rintro ⟨c, hc, hper, himm, hinj, hint, rfl⟩
    have himm' : ∀ t, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) c t ≠ 0 := fun t h0 =>
      one_ne_zero (α := ℝ) (himm t (a₁ := (1 : ℝ)) (a₂ := (0 : ℝ)) (by rw [h0]; rfl))
    obtain ⟨γ, h1, h2, h3, h4⟩ := Skein.exists_circle_of_periodic hc hper himm' hinj
    refine ⟨γ, h1, h2, h3, fun z => ?_, h4⟩
    obtain ⟨t, ht⟩ : γ z ∈ range c := h4 ▸ mem_range_self z
    exact ht ▸ hint t
  · rintro ⟨γ, hinj, hsm, himm, hint, rfl⟩
    obtain ⟨c, hc, hper, hcimm, hcinj, hr⟩ := Skein.exists_periodic_of_circle γ hinj hsm himm
    refine ⟨c, hc, hper, fun t => Manifold.clm_real_injective_of_ne_zero
      (E := EuclideanSpace ℝ (Fin 2)) (hcimm t), hcinj, fun t => ?_, hr⟩
    obtain ⟨z, hz⟩ : c t ∈ range γ := hr ▸ mem_range_self t
    exact hz ▸ hint z

end Surface

namespace Skein

open Surface

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] [T2Space F]
  [IsManifold (𝓡∂ 2) ∞ F] {Sbar : Type*} [TopologicalSpace Sbar] {g s : ℕ} {ι : F → Sbar}

namespace KCF

/-- Inside every neighbourhood of a puncture there is a smooth small loop around it. -/
theorem exists_isSmoothSimpleClosedCurve_isPeripheralLoopAround
    (o : Manifold.Orientation (𝓡∂ 2) F) (hS : IsPuncturedSurface ι g s) {v : Sbar}
    (hv : v ∉ Set.range ι) {U : Set Sbar} (hU : U ∈ 𝓝 v) :
    ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
      IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' C) ∧ ι '' C ⊆ U := by
  obtain ⟨γ, hinj, hsm, himm, hint, f, hf, hfC, hfV, hsub⟩ :=
    exists_smooth_isPeripheralLoopAround o ι hS hv hU
  exact ⟨Set.range γ, isSmoothSimpleClosedCurve_iff_exists_circle.2 ⟨γ, hinj, hsm, himm, hint, rfl⟩,
    Surface.isPeripheralLoopAround_iff.2 ⟨fun h => hv (image_subset_range _ _ h), f, hf, hfC, hfV⟩,
    hfC ▸ (image_subset_range f _).trans hsub⟩

/-- Two smooth small loops around the same puncture have the same class in the skein algebra. -/
theorem curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround
    (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R] (A : Rˣ)
    (hS : IsPuncturedSurface ι g s) {v : Sbar} {C C' : Set F} (hC : IsSmoothSimpleClosedCurve C)
    (hC' : IsSmoothSimpleClosedCurve C')
    (hCv : IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' C))
    (hCv' : IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' C')) :
    curveClass o R A C = curveClass o R A C' := by
  have hv : v ∉ Set.range ι := by
    obtain ⟨-, f, -, -, hfV⟩ := Surface.isPeripheralLoopAround_iff.1 hCv
    exact ((Set.ext_iff.1 hfV v).2 rfl).2
  obtain ⟨γ, hinj, hsm, himm, hint, rfl⟩ := isSmoothSimpleClosedCurve_iff_exists_circle.1 hC
  obtain ⟨γ', hinj', hsm', himm', hint', rfl⟩ := isSmoothSimpleClosedCurve_iff_exists_circle.1 hC'
  exact curveClass_eq_of_isPeripheralLoopAround o A ι hS hv γ γ' hinj hsm himm hint hCv hinj' hsm'
    himm' hint' hCv'

/-- Around the punctures there are pairwise disjoint smooth small loops which do not meet a
given compact subset of the surface. -/
theorem exists_disjoint_peripheral_loops (o : Manifold.Orientation (𝓡∂ 2) F)
    (hS : IsPuncturedSurface ι g s) {K : Set F} (hK : IsCompact K) :
    ∃ c : Sbar → Set F,
      (∀ v, v ∉ Set.range ι → IsSmoothSimpleClosedCurve (c v) ∧
        IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' c v) ∧ Disjoint (c v) K) ∧
      ∀ u v, u ∉ Set.range ι → v ∉ Set.range ι → u ≠ v → Disjoint (c u) (c v) := by
  have := hS.1.t2Space
  obtain ⟨U, hU, hdis⟩ := hS.2.2.1.t2_separation
  have hK' : IsClosed (ι '' K) := (hK.image hS.2.1.continuous).isClosed
  have hex : ∀ v, v ∉ Set.range ι → ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
      IsPeripheralLoopAround (Set.range ι)ᶜ v (ι '' C) ∧ ι '' C ⊆ U v ∩ (ι '' K)ᶜ := fun v hv =>
    exists_isSmoothSimpleClosedCurve_isPeripheralLoopAround o hS hv
      (Filter.inter_mem ((hU v).2.mem_nhds (hU v).1)
        (hK'.isOpen_compl.mem_nhds fun h => hv (image_subset_range _ _ h)))
  choose! c hc using hex
  refine ⟨c, fun v hv => ⟨(hc v hv).1, (hc v hv).2.1, ?_⟩, fun u v hu hv huv => ?_⟩
  · rw [Set.disjoint_left]
    intro x hx hxK
    exact ((hc v hv).2.2 (mem_image_of_mem ι hx)).2 (mem_image_of_mem ι hxK)
  · rw [Set.disjoint_left]
    intro x hxu hxv
    exact Set.disjoint_left.1 (hdis hu hv huv) ((hc u hu).2.2 (mem_image_of_mem ι hxu)).1
      ((hc v hv).2.2 (mem_image_of_mem ι hxv)).1

end KCF

namespace ThreadedDiagram

/-- Let `ι` present the surface `F` as a closed surface with finitely many points removed, not
the sphere with at most two points removed, and let `P v` be the class of the smooth small loops
around the puncture `v`.  Every diagram is contained in a diagram which has, for each puncture
`v`, a curve of class `P v`: small loops around the punctures whose class is not the class of a
curve of the diagram are added. -/
theorem exists_embedding_of_peripheral (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*)
    [CommRing R] [Nontrivial R] (A : Rˣ) (hS : IsPuncturedSurface ι g s)
    (hgs : (Set.range ι)ᶜ.Nonempty → ¬ (g = 0 ∧ s ≤ 2))
    (P : ↥(Set.range ι)ᶜ → SkeinModule (thickenedOrientation o) R A)
    (hP : ∀ v : ↥(Set.range ι)ᶜ, ∃ C : Set F, IsSmoothSimpleClosedCurve C ∧
      IsPeripheralLoopAround (Set.range ι)ᶜ (v : Sbar) (ι '' C) ∧ P v = curveClass o R A C)
    (w : ThreadedDiagram F) :
    ∃ (w' : ThreadedDiagram F) (emb : Fin w.n ↪ Fin w'.n),
      (∀ i, Set.range (w'.curves (emb i)) = Set.range (w.curves i)) ∧
      ∀ v, ∃ l, w'.componentClass o R A l = P v := by
  classical
  have hfin : Finite ↥(Set.range ι)ᶜ := hS.2.2.1.to_subtype
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin
    {v : ↥(Set.range ι)ᶜ // ∀ i, w.componentClass o R A i ≠ P v}
  have hKc : IsCompact (⋃ i, Set.range (w.curves i)) :=
    isCompact_iUnion fun i => (w.isSmoothSimpleClosedCurve_range i).isCompact
  obtain ⟨c, hc, hcdis⟩ := KCF.exists_disjoint_peripheral_loops o hS hKc
  have hPc : ∀ v : ↥(Set.range ι)ᶜ, curveClass o R A (c v) = P v := fun v => by
    obtain ⟨C, hC, hCv, hPv⟩ := hP v
    rw [hPv]
    exact KCF.curveClass_eq_of_isSmoothSimpleClosedCurve_of_isPeripheralLoopAround o R A hS
      (hc v v.2).1 hC (hc v v.2).2.1 hCv
  have hPinj : ∀ u v : ↥(Set.range ι)ᶜ, u ≠ v → P u ≠ P v := fun u v huv => by
    rw [← hPc u, ← hPc v]
    exact curveClass_ne_of_isPeripheralLoopAround o R A hS (hgs ⟨u.1, u.2⟩)
      (fun h => huv (Subtype.ext h)) (hc u u.2).1 (hc v v.2).1 (hc u u.2).2.1 (hc v v.2).2.1
  obtain ⟨w', h, hw'⟩ := exists_of_family (n := w.n + m)
    (c := Fin.append (fun i => Set.range (w.curves i)) fun t => c ((e.symm t).1 : Sbar))
    (fun a => by
      induction a using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact ⟨w.isSmoothSimpleClosedCurve_range i, w.not_boundsSmoothDisk_range i⟩
      | right t =>
        rw [Fin.append_right]
        exact ⟨(hc _ (e.symm t).1.2).1, fun hd => hS.not_boundsDisk
          (hgs ⟨_, (e.symm t).1.2⟩) (hc _ (e.symm t).1.2).2.1 hd.boundsDisk⟩)
    (fun a b hab => by
      induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left i' =>
          simp only [Function.onFun, Fin.append_left]
          exact w.disjoint_range fun e => hab (congrArg _ e)
        | right t =>
          simp only [Function.onFun, Fin.append_left, Fin.append_right]
          exact ((hc _ (e.symm t).1.2).2.2.mono_right
            (subset_iUnion (fun i => Set.range (w.curves i)) i)).symm
      | right t =>
        induction b using Fin.addCases with
        | left i =>
          simp only [Function.onFun, Fin.append_left, Fin.append_right]
          exact (hc _ (e.symm t).1.2).2.2.mono_right
            (subset_iUnion (fun i => Set.range (w.curves i)) i)
        | right t' =>
          simp only [Function.onFun, Fin.append_right]
          refine hcdis _ _ (e.symm t).1.2 (e.symm t').1.2 fun h => hab ?_
          rw [e.symm.injective (Subtype.ext (Subtype.ext h))])
    (fun a b hA => by
      induction a using Fin.addCases with
      | left i =>
        induction b using Fin.addCases with
        | left i' =>
          simp only [Fin.append_left] at hA
          exact w.not_coboundSmoothAnnulus_range i i' hA
        | right t =>
          simp only [Fin.append_left, Fin.append_right] at hA
          exact (e.symm t).2 i ((curveClass_eq_of_coboundSmoothAnnulus o R A hA).trans (hPc _))
      | right t =>
        induction b using Fin.addCases with
        | left i =>
          simp only [Fin.append_left, Fin.append_right] at hA
          exact (e.symm t).2 i
            ((curveClass_eq_of_coboundSmoothAnnulus o R A hA).symm.trans (hPc _))
        | right t' =>
          simp only [Fin.append_right] at hA
          rcases eq_or_ne t t' with rfl | htt
          · exact not_coboundSmoothAnnulus_self _ hA
          · refine hPinj (e.symm t).1 (e.symm t').1
              (fun h => htt (e.symm.injective (Subtype.ext h))) ?_
            rw [← hPc, ← hPc]
            exact curveClass_eq_of_coboundSmoothAnnulus o R A hA)
    fun _ => 0
  have hemb : ∀ i, Set.range (w'.curves (Fin.cast h.symm (Fin.castAdd m i))) =
      Set.range (w.curves i) := fun i => by
    rw [(hw' (Fin.castAdd m i)).1, Fin.append_left]
  refine ⟨w', ⟨fun i => Fin.cast h.symm (Fin.castAdd m i), fun i i' e =>
    Fin.castAdd_injective _ _ (Fin.cast_injective _ e)⟩, hemb, fun v => ?_⟩
  by_cases hv : ∀ i, w.componentClass o R A i ≠ P v
  · refine ⟨Fin.cast h.symm (Fin.natAdd w.n (e ⟨v, hv⟩)), ?_⟩
    have hl := (hw' (Fin.natAdd w.n (e ⟨v, hv⟩))).1
    rw [Fin.append_right, Equiv.symm_apply_apply] at hl
    exact (congrArg (curveClass o R A) hl).trans (hPc v)
  · simp only [not_forall, ne_eq, not_not] at hv
    obtain ⟨i, hi⟩ := hv
    exact ⟨Fin.cast h.symm (Fin.castAdd m i), (congrArg (curveClass o R A) (hemb i)).trans hi⟩

end ThreadedDiagram

end Skein
