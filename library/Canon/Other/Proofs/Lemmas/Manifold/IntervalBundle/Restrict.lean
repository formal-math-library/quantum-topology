import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# Interval bundles over open parts of the surface

An interval bundle with zero section restricts to one over every open set of the surface.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {p : M → F} {s : F → M}

/-- An interval bundle restricts to an open part of the surface. -/
theorem IsIntervalBundleWithZeroSection.restrict (h : IsIntervalBundleWithZeroSection I J p s)
    (O : TopologicalSpace.Opens F) (hp : Continuous p) (hps : ∀ y, p (s y) = y) :
    IsIntervalBundleWithZeroSection I J
      (fun m : (⟨p ⁻¹' O, O.isOpen.preimage hp⟩ : TopologicalSpace.Opens M) =>
        (⟨p (m : M), m.2⟩ : O))
      (fun y : O => ⟨s (y : F), show p (s (y : F)) ∈ O by rw [hps]; exact y.2⟩) := by
  obtain ⟨hp', hs, -, htriv⟩ := h
  let P : TopologicalSpace.Opens M := ⟨p ⁻¹' O, O.isOpen.preimage hp⟩
  have hp'' : ContMDiff J I ∞ fun m : P => (⟨p (m : M), m.2⟩ : O) := fun m =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ m).1 ((hp'.comp contMDiff_subtype_val) m)
  refine ⟨hp'', fun y => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ y).1
    ((hs.comp contMDiff_subtype_val) y), fun y => Subtype.ext (hps y), fun b => ?_⟩
  obtain ⟨U, e, hb, hfst, hmid⟩ := htriv b
  let U' : TopologicalSpace.Opens O :=
    ⟨Subtype.val ⁻¹' (U : Set F), U.isOpen.preimage continuous_subtype_val⟩
  let Q : TopologicalSpace.Opens P :=
    ⟨(fun m : P => (⟨p (m : M), m.2⟩ : O)) ⁻¹' U', U'.isOpen.preimage hp''.continuous⟩
  have hinv : ∀ z : U' × openUnitInterval,
      p ((e.symm (⟨((z.1 : O) : F), z.1.2⟩, z.2)) : M) = ((z.1 : O) : F) := fun z => by
    rw [← hfst, e.apply_symm_apply]
  let toFun : Q → U' × openUnitInterval := fun x =>
    (⟨⟨p ((x : P) : M), (x : P).2⟩, x.2⟩, (e ⟨((x : P) : M), x.2⟩).2)
  let invFun : U' × openUnitInterval → Q := fun z =>
    ⟨⟨(e.symm (⟨((z.1 : O) : F), z.1.2⟩, z.2) : M),
      show p _ ∈ O by rw [hinv]; exact (z.1 : O).2⟩, show p _ ∈ U by rw [hinv]; exact z.1.2⟩
  have hin : ContMDiff J J ∞ fun x : Q =>
      (⟨((x : P) : M), x.2⟩ : (⟨p ⁻¹' U, U.isOpen.preimage hp'.continuous⟩ :
        TopologicalSpace.Opens M)) := fun x =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
      ((contMDiff_subtype_val.comp contMDiff_subtype_val) x)
  have hto : ContMDiff J (I.prod 𝓘(ℝ)) ∞ toFun :=
    ContMDiff.prodMk (fun x => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ x).1
      ((hp''.comp contMDiff_subtype_val) x))
      ((contMDiff_snd.comp e.contMDiff).comp hin)
  have hbase : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ fun z : U' × openUnitInterval =>
      ((⟨((z.1 : O) : F), z.1.2⟩ : U), z.2) :=
    ContMDiff.prodMk (fun z => (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ z).1
      ((contMDiff_subtype_val.comp (contMDiff_subtype_val.comp contMDiff_fst)) z)) contMDiff_snd
  have hback : ContMDiff (I.prod 𝓘(ℝ)) J ∞ invFun := fun z =>
    (ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ z).1
      ((ContMDiffWithinAt.subtypeVal_comp_iff _ _ univ z).1
        ((contMDiff_subtype_val.comp (e.symm.contMDiff.comp hbase)) z))
  refine ⟨U', ⟨⟨toFun, invFun, fun x => ?_, fun z => ?_⟩, hto, hback⟩, hb, fun x => rfl,
    fun y hy => ?_⟩
  · have hx : (⟨p ((x : P) : M), x.2⟩ : U) = (e ⟨((x : P) : M), x.2⟩).1 :=
      Subtype.ext (hfst ⟨((x : P) : M), x.2⟩).symm
    refine Subtype.ext (Subtype.ext ?_)
    show ((e.symm ((⟨p ((x : P) : M), x.2⟩ : U), (e ⟨((x : P) : M), x.2⟩).2)) : M) = _
    rw [hx, Prod.mk.eta, e.symm_apply_apply]
  · refine Prod.ext (Subtype.ext (Subtype.ext (hinv z))) ?_
    show (e (e.symm ((⟨((z.1 : O) : F), z.1.2⟩ : U), z.2))).2 = z.2
    rw [e.apply_symm_apply]
  · refine Prod.ext (Subtype.ext (Subtype.ext (hps _))) ?_
    show (e (⟨s ((y : O) : F), _⟩)).2 = middleHeight
    exact congrArg Prod.snd (hmid ⟨((y : O) : F), y.2⟩ (by rw [hps]; exact y.2))

end Canon

end
