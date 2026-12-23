/-
The representation of the ribbon extended mapping class group.
-/
import Canon.Lemmas.StatementNotions.WRT.PreservedIsotopy
import Canon.Lemmas.WRT.PointStateSpace.Carried
import Canon.Lemmas.WRT.PointStateSpace.MappingClassAction

/-!
# The quantum representation with banded points

Every diffeomorphism preserving the banded points is isotopic through such ones to one keeping
the parametrisations, isotopic ones have the same operators, and those keeping the
parametrisations compose by gluing mapping cylinders.  So where the values of `θ_p` are unique
the mapping cylinders give a representation of the extended mapping class group of every surface
with banded points.

## Main results

* `StatementNotions.exists_isotopic_isCarried`: the reduction inside a ribbon class.
* `StatementNotions.exists_isRibbonQuantumRepresentation`: the representation exists.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ClosedOrientedManifold Set Real WRT WRT.PointStateSpace

noncomputable section

namespace StatementNotions

variable {S : ExtendedSurface} {P : BandedPoints S} {p : ℕ} {A : ℂˣ}

/-- In every ribbon class there is a diffeomorphism keeping the parametrisations. -/
theorem exists_isotopic_isCarried (f : PreservingDiffeo P) :
    ∃ g : PreservingDiffeo P, P.IsCarried P g.1.1 ∧ PreservingDiffeo.Isotopic f g := by
  obtain ⟨σ, ψ, hσ, hψ, hψr, hFψ⟩ := exists_param_family (fun _ => f.1.1)
    (f.1.1.contMDiff.comp contMDiff_snd) (fun _ => f.2)
  obtain ⟨D, -, hDsymm, hD₀, hDo, hDγ⟩ := exists_slide_family P.contMDiffOn_interval
    P.mfderivWithin_interval_ne_zero P.interval_injective hψ hψr
  have hslide : ∀ s, P.IsPreserved (D 0 s) := fun s => by
    refine ⟨Equiv.refl _, fun _ => rfl, fun i => ⟨?_, ?_⟩⟩
    · have hr := hψr i (smoothTransition 0)
      let L := Manifold.SlideAlongArc.slide (fun v => ψ i (smoothTransition 0, v))
        (smoothTransition s)
      have hL : ContinuousOn L (Icc (-1) 1) :=
        ((Manifold.SlideAlongArc.contDiff_slide hr.contDiff).continuous.comp
          (continuous_const.prodMk continuous_id)).continuousOn
      have him : L '' Icc (-1) 1 = Icc (-1) 1 := by
        refine Subset.antisymm (image_subset_iff.2 fun v hv => hr.slide_mem _ hv) fun u hu => ?_
        have h0 : L (-1) = -1 := by
          simp only [L, Manifold.SlideAlongArc.slide, hr.left, sub_self, mul_zero, add_zero]
        have h1 : L 1 = 1 := by
          simp only [L, Manifold.SlideAlongArc.slide, hr.right, sub_self, mul_zero, add_zero]
        exact intermediate_value_Icc (by norm_num) hL (by rw [h0, h1]; exact hu)
      rw [image_image, image_congr fun v hv => hDγ i 0 s v hv]
      show (fun v => P.interval i (L v)) '' _ = _
      rw [← image_image (P.interval i) L, him]
      rfl
    · rw [hDγ i 0 s _ ⟨le_rfl, by norm_num⟩]
      simp [Manifold.SlideAlongArc.slide, (hψr i _).left]
  let G : ℝ → PreservingDiffeo P := fun s =>
    f.trans (PreservingDiffeo.symm ⟨⟨D 0 s, hDo _ 0 s⟩, hslide s⟩)
  refine ⟨G 1, ⟨σ, hσ, fun i v hv => (D 0 1).injective ?_⟩, G, ?_,
    Subtype.ext (OrientedDiffeo.ext fun x => ?_), rfl⟩
  · show D 0 1 ((D 0 1).symm (f.1.1 (P.interval i v))) = D 0 1 (P.interval (σ i) v)
    rw [(D 0 1).apply_symm_apply, hDγ (σ i) 0 1 v hv, smoothTransition.one_of_one_le le_rfl,
      Manifold.SlideAlongArc.slide_one, ← hFψ (σ i) _ v hv, σ.symm_apply_apply]
  · exact hDsymm.comp (((contMDiff_const (c := (0 : ℝ))).prodMk_space contMDiff_fst).prodMk
      (f.1.1.contMDiff.comp contMDiff_snd))
  · show (D 0 0).symm (f.1.1 x) = f.1.1 x
    exact (congrArg (D 0 0).symm (hD₀ 0 _).symm).trans ((D 0 0).symm_apply_apply _)

/-- Diffeomorphisms of one ribbon class have the same operators. -/
theorem operator_iff_of_isotopic {f g : PreservingDiffeo P}
    (h : PreservingDiffeo.Isotopic f g) (n : ℤ)
    (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P) :
    IsMappingClassOperator p A P f.1.1 f.1.2 n T ↔
      IsMappingClassOperator p A P g.1.1 g.1.2 n T := by
  obtain ⟨F, hF, rfl, rfl⟩ := h
  exact operator_iff_of_preserved_isotopy (fun t => (F t).1.1) hF (fun t => (F t).1.2)
    (fun t => (F t).2) p A n T

/-- An operator of a diffeomorphism keeping the parametrisations on the vector of a manifold. -/
theorem apply_mk_of_isCarried {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} (hfP : P.IsCarried P f) {n : ℤ}
    {T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A P}
    (hT : IsMappingClassOperator p A P f hf n T) (F : PointFilling P) :
    T (mk p A F) = mk p A (F.mapped hf hfP n) := by
  obtain ⟨j₁, j₂, hg, hu⟩ := F.exists_isGluing_mapped hf hfP n
  exact hT.2 F (F.mapped hf hfP n).2.1 _ (F.mapped hf hfP n).2.2.2 j₁ j₂ hg
    (hfP.slidStrands_eq.symm ▸ hu)

/-- The identity has the identity as operator with the integer zero. -/
theorem isMappingClassOperator_refl (hu : HasUniqueValues p A)
    (h : S.surface.orientation.Preserves S.surface.orientation
      (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)) :
    IsMappingClassOperator p A P (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) h 0
      LinearMap.id := by
  have hP : P.IsCarried P (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞) :=
    ⟨Equiv.refl _, fun _ => rfl, fun _ _ _ => rfl⟩
  have key : ∀ F : PointFilling P, mk p A (F.mapped h hP 0) = mk p A F := fun F => by
    congr 1
    simp only [PointFilling.mapped, PointFilling.relabelOut]
    rw [PointStateSpace.mappedCorrection_refl F h, add_zero, sub_zero]
    rfl
  refine ⟨hP.isPreserved, fun F X LX hLX j₁ j₂ hX hset => ?_⟩
  obtain ⟨i₁, i₂, hX', hset'⟩ := F.exists_isGluing_mapped h hP 0
  exact (LinearMap.id_apply (R := ℂ) _).trans ((key F).symm.trans
    (hu.mk_eq_mk_of_isGluing hX' hX hset' (hP.slidStrands_eq ▸ hset)))

/-- **The quantum representation exists** on every surface with banded points, where the values
of `θ_p` are unique. -/
theorem exists_isRibbonQuantumRepresentation (hu : HasUniqueValues p A) (P : BandedPoints S) :
    ∃ ρ : RibbonExtendedClass P →* (PointStateSpace p A P ≃ₗ[ℂ] PointStateSpace p A P),
      IsRibbonQuantumRepresentation p A P ρ := by
  have hex : ∀ (f : PreservingDiffeo P) (n : ℤ),
      ∃ T : Module.End ℂ (PointStateSpace p A P),
        IsMappingClassOperator p A P f.1.1 f.1.2 n T ∧
          ∀ T', IsMappingClassOperator p A P f.1.1 f.1.2 n T' → T' = T := fun f n => by
    obtain ⟨g, hgP, hfg⟩ := exists_isotopic_isCarried f
    obtain ⟨T, hT⟩ := exists_map_mk (p := p) (A := A)
      (fun F : PointFilling P => F.mapped g.1.2 hgP n)
      (fun E' N K hK => by
        obtain ⟨w, hw⟩ := PointFilling.exists_isGluedValue_mapped_iff g.1.2 hgP n N
        exact ⟨E', ⟨N.toBordismB.relabelIn g.1.1 g.1.2, w⟩, K, hK.comp_prodMap hgP,
          fun F z => hw p A F K z⟩)
      (fun F h => h.mapped g.1.2 hgP n)
    refine ⟨T, (operator_iff_of_isotopic hfg n T).2 ⟨g.2, fun F X LX hLX j₁ j₂ hX hset => ?_⟩,
      fun T' hT' => hom_ext fun F => ?_⟩
    · obtain ⟨i₁, i₂, hX', hset'⟩ := F.exists_isGluing_mapped g.1.2 hgP n
      rw [hT]
      exact hu.mk_eq_mk_of_isGluing hX' hX hset' (hgP.slidStrands_eq ▸ hset)
    · rw [hT, apply_mk_of_isCarried hgP ((operator_iff_of_isotopic hfg n T').1 hT') F]
  choose T hT huniq using hex
  have hiso : ∀ n (f g : PreservingDiffeo P), PreservingDiffeo.Isotopic f g → T f n = T g n :=
    fun n f g h => huniq g n _ ((operator_iff_of_isotopic h n _).1 (hT f n))
  let U : RibbonExtendedClass P → Module.End ℂ (PointStateSpace p A P) :=
    fun φ => Quot.lift (fun f => T f φ.2) (hiso φ.2) φ.1
  have hUmk : ∀ f n, U (RibbonClass.mk f, n) = T f n := fun _ _ => rfl
  have hrep : ∀ φ : RibbonExtendedClass P, ∃ g : PreservingDiffeo P,
      P.IsCarried P g.1.1 ∧ φ = (RibbonClass.mk g, φ.2) := by
    rintro ⟨⟨f⟩, n⟩
    obtain ⟨g, hgP, hfg⟩ := exists_isotopic_isCarried f
    exact ⟨g, hgP, Prod.ext (Quot.sound hfg) rfl⟩
  let m : RibbonExtendedClass P →* Module.End ℂ (PointStateSpace p A P) :=
    { toFun := U
      map_one' := (huniq _ 0 _ (isMappingClassOperator_refl hu (PreservingDiffeo.refl P).1.2)).symm
      map_mul' := fun φ χ => by
        obtain ⟨g, hgP, hφ⟩ := hrep φ
        obtain ⟨f, hfP, hχ⟩ := hrep χ
        rw [hφ, hχ]
        generalize φ.2 = k
        generalize χ.2 = n
        refine hom_ext fun F => ?_
        show T (f.trans g) _ (mk p A F) = T g k (T f n (mk p A F))
        rw [apply_mk_of_isCarried hfP (hT f n), apply_mk_of_isCarried hgP (hT g k),
          PointFilling.mapped_mapped f.1 g.1 hfP hgP F n k]
        exact apply_mk_of_isCarried (hfP.trans hgP) (hT (f.trans g) _) F }
  exact ⟨(LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ _).toMonoidHom.comp m.toHomUnits,
    fun f n => hT f n⟩

end StatementNotions
