/-
The surface group of a point of Teichmüller space acts properly and cocompactly.
-/
import Canon.Lemmas.GarsideBaxter.Fuchsian.Cocompact
import Canon.Lemmas.Surface.PunctureMarking
import Canon.Lemmas.Surface.SurfaceGroupCentre
import Canon.Lemmas.LowDimensionalTopology.TwistedHodge.Action
import Canon.QuantumRep.SUn.Teichmuller
import Canon.Lemmas.Hyperbolic.UniqueRoots

/-!
# The surface group of a point of Teichmüller space

A point of Teichmüller space descends to an injective homomorphism of the surface group into
`SL(2, ℝ)`, still injective in `PSL(2, ℝ)`; its action on the half-plane is proper and cocompact.

## Main results

* `LowDimensionalTopology.TwistedHodge.exists_surfaceHom`
-/

open Set Complex FlatConnection UpperHalfPlane QuantumRep.SUn
open scoped MatrixGroups Topology

noncomputable section

namespace LowDimensionalTopology.TwistedHodge

variable {g : ℕ}

/-- The group of the surface relator. -/
abbrev RelatorGroup (g : ℕ) : Type := PresentedGroup {FreeGroup.mk (surfaceWord g)}

/-- Matrices with the same image in `PSL(2, ℝ)` agree up to sign. -/
private theorem eq_or_eq_neg_of_mk_eq {M N : SL(2, ℝ)}
    (h : (M : SL(2, ℝ) ⧸ Subgroup.center SL(2, ℝ)) = (N : SL(2, ℝ) ⧸ Subgroup.center SL(2, ℝ))) :
    N = M ∨ N = -M := by
  obtain ⟨r, hr, hs⟩ := Matrix.SpecialLinearGroup.mem_center_iff.1 (QuotientGroup.eq.1 h)
  rw [Fintype.card_fin] at hr
  rcases mul_self_eq_one_iff.1 ((sq r).symm.trans hr) with rfl | rfl
  · have h1 : M⁻¹ * N = 1 := Subtype.ext (hs.symm.trans (by simp))
    exact Or.inl (inv_mul_eq_one.1 h1).symm
  · have h1 : M⁻¹ * N = -1 := Subtype.ext (hs.symm.trans (by
      ext i j; fin_cases i <;> fin_cases j <;> simp))
    exact Or.inr ((inv_mul_eq_iff_eq_mul.1 h1).trans (by rw [mul_neg, mul_one]))

/-- A discrete group of real matrices without `-1` has discrete image in `PSL(2, ℝ)`. -/
theorem discreteTopology_map_mk (G : Subgroup SL(2, ℝ)) [DiscreteTopology G]
    (hne : -1 ∉ G) :
    DiscreteTopology (G.map (QuotientGroup.mk' (Subgroup.center SL(2, ℝ)))) := by
  obtain ⟨U, hU, hU1⟩ := isOpen_induced_iff.1 (isOpen_discrete ({1} : Set G))
  have hcl : IsClosed (G : Set SL(2, ℝ)) := Subgroup.isClosed_of_discrete
  refine discreteTopology_of_isOpen_singleton_one (isOpen_induced_iff.2 ⟨QuotientGroup.mk ''
    (U ∩ (fun a : SL(2, ℝ) => -1 * a) ⁻¹' (G : Set SL(2, ℝ))ᶜ),
    QuotientGroup.isOpenMap_coe _ (hU.inter (hcl.isOpen_compl.preimage (continuous_const_mul _))),
    ?_⟩)
  ext ⟨_, a, ha, rfl⟩
  refine ⟨fun ⟨w, ⟨hwU, hw⟩, he⟩ => Subtype.ext ?_, fun h => ?_⟩
  · rcases eq_or_eq_neg_of_mk_eq he with rfl | rfl
    · have : (⟨_, ha⟩ : G) ∈ ({1} : Set G) := hU1 ▸ hwU
      show (QuotientGroup.mk' (Subgroup.center SL(2, ℝ))) _ = 1
      exact (congrArg _ (congrArg Subtype.val this)).trans (map_one _)
    · exact absurd (show -1 * w ∈ G by rwa [neg_one_mul]) hw
  · have h1 : (1 : SL(2, ℝ)) ∈ U :=
      (hU1.symm ▸ mem_singleton 1 : (1 : G) ∈ Subtype.val ⁻¹' U)
    exact ⟨1, ⟨h1, by simpa using hne⟩, (congrArg Subtype.val h).symm⟩

/-- **A point of Teichmüller space as an action of the surface group**: it descends to a
homomorphism of the surface group that acts properly and cocompactly. -/
theorem exists_surfaceHom (hg : 2 ≤ g) {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) :
    ∃ ι : PresentedGroup {FreeGroup.mk (surfaceWord g)} →* SL(2, ℝ),
      (∀ x, ι (PresentedGroup.of x) = markedGenerator h x) ∧ IsProperCocompact ι := by
  have hrel : ∀ r ∈ ({FreeGroup.mk (surfaceWord g)} : Set (FreeGroup (Fin g × Fin 2))),
      FreeGroup.lift (markedGenerator h) r = 1 := by
    rintro r rfl
    have e : FreeGroup.lift (markedGenerator h) =
        (h.comp (PresentedGroup.mk (surfaceExtensionRels g))).comp (FreeGroup.map some) :=
      FreeGroup.ext_hom _ _ fun x => by simp [markedGenerator, PresentedGroup.of]
    rw [e]
    have h1 := congrArg h (PresentedGroup.one_of_mem (rels := surfaceExtensionRels g)
      (mem_insert (FreeGroup.map some (FreeGroup.mk (surfaceWord g)) * (FreeGroup.of none)⁻¹) _))
    rw [map_mul, map_mul, map_one, map_inv, map_inv] at h1
    rw [show PresentedGroup.mk (surfaceExtensionRels g) (FreeGroup.of none) =
      SurfaceGroupExtension.centre g from rfl, hh.1, inv_one, mul_one] at h1
    exact h1
  set ι := PresentedGroup.toGroup hrel with hι
  have hιof : ∀ x, ι (PresentedGroup.of x) = markedGenerator h x := fun x =>
    PresentedGroup.toGroup.of hrel
  have hcomp : ι.comp (SurfaceGroupExtension.toSurfaceGroup g) = h := PresentedGroup.ext fun o => by
    rcases o with _ | x
    · simpa [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre] using hh.1.symm
    · simp [SurfaceGroupExtension.toSurfaceGroup, hιof, markedGenerator]
  have hker : ∀ γ, ι γ ∈ Subgroup.center SL(2, ℝ) → γ = 1 := by
    intro γ
    obtain ⟨y, rfl⟩ : ∃ y, SurfaceGroupExtension.toSurfaceGroup g y = γ := by
      induction γ using PresentedGroup.induction_on with
      | _ w =>
        refine ⟨PresentedGroup.mk _ (FreeGroup.map some w), ?_⟩
        exact congrArg (fun φ : FreeGroup _ →* _ => φ w) (FreeGroup.ext_hom
          (((SurfaceGroupExtension.toSurfaceGroup g).comp (PresentedGroup.mk _)).comp
            (FreeGroup.map some)) (PresentedGroup.mk _) fun x => by
              rw [MonoidHom.comp_apply, FreeGroup.map.of, MonoidHom.comp_apply]
              exact PresentedGroup.toGroup.of _)
    intro hy
    have hy' : y ∈ (Subgroup.center SL(2, ℝ)).comap h := by rwa [← hcomp]
    rw [hh.2.1] at hy'
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 hy'
    simp [SurfaceGroupExtension.toSurfaceGroup, SurfaceGroupExtension.centre]
  have hneg : ∀ γ, ι γ ≠ -1 := fun γ hγ => by
    have := hker γ (by
      rw [hγ, Matrix.SpecialLinearGroup.mem_center_iff]
      exact ⟨-1, by simp, by ext i j; fin_cases i <;> fin_cases j <;> simp⟩)
    rw [this, map_one] at hγ
    have e := congrArg (fun a : SL(2, ℝ) => a.1 0 0) hγ
    norm_num at e
  have hinj : Function.Injective ι := (injective_iff_map_eq_one _).2 fun γ hγ =>
    hker γ (hγ ▸ one_mem _)
  have hdisc : DiscreteTopology ι.range := by
    rw [show ι.range = h.range from le_antisymm (by
      rintro _ ⟨γ, rfl⟩
      induction γ using PresentedGroup.induction_on with
      | _ w =>
        refine ⟨PresentedGroup.mk _ (FreeGroup.map some w), ?_⟩
        exact congrArg (fun φ : FreeGroup _ →* _ => φ w) (FreeGroup.ext_hom
          ((h.comp (PresentedGroup.mk _)).comp (FreeGroup.map some))
          (ι.comp (PresentedGroup.mk _)) fun x => by
            have := hιof x
            simp only [PresentedGroup.of] at this
            simp [this, markedGenerator, PresentedGroup.of]))
      (fun _ ⟨y, hy⟩ => ⟨SurfaceGroupExtension.toSurfaceGroup g y, by rw [← hy, ← hcomp]; rfl⟩)]
    exact hh.2.2.1
  refine ⟨ι, hιof, fun K L hK hKU hL hLU => ?_, ?_⟩
  · have hK' := UpperHalfPlane.isEmbedding_coe.isCompact_preimage' hK
      (by rwa [UpperHalfPlane.range_coe])
    have hL' := UpperHalfPlane.isEmbedding_coe.isCompact_preimage' hL
      (by rwa [UpperHalfPlane.range_coe])
    refine ((ProperlyDiscontinuousSMul.finite_disjoint_inter_image (Γ := ι.range) hK' hL').preimage
      (f := fun γ => (⟨ι γ, γ, rfl⟩ : ι.range))
      (fun _ _ _ _ e => hinj (congrArg Subtype.val e))).subset ?_
    rintro γ ⟨z, hz, hzL⟩
    lift z to ℍ using hKU hz
    rw [moebius_coe] at hzL
    exact ⟨_, ⟨z, hz, rfl⟩, hzL⟩
  · obtain ⟨e⟩ : Nonempty (PresentedGroup {Surface.surfaceRelator g} ≃*
        PresentedGroup {FreeGroup.mk (surfaceWord g)}) := by
      rw [← Surface.PunctureMarking.congr_surfaceRelator, ← Set.image_singleton
        (f := FreeGroup.freeGroupCongr (Surface.PunctureMarking.pairIndex g))
        (a := Surface.surfaceRelator g)]
      exact ⟨PresentedGroup.equivPresentedGroup _ _⟩
    set ρ := ((QuotientGroup.mk' (Subgroup.center SL(2, ℝ))).comp ι).comp e.toMonoidHom with hρ
    have hρinj : Function.Injective ρ := (injective_iff_map_eq_one _).2 fun x hx =>
      (map_eq_one_iff e e.injective).1 (hker _ ((QuotientGroup.eq_one_iff _).1 hx))
    have : IsMulTorsionFree (PresentedGroup {Surface.surfaceRelator g}) :=
      Hyperbolic.FuchsianSurface.isMulTorsionFree_of_injective ρ hρinj fun _ _ hn hx =>
        Surface.eq_one_of_pow_eq_one_surfaceRelator hg hn hx
    have hρd : DiscreteTopology ρ.range := by
      have := discreteTopology_map_mk ι.range fun ⟨γ, hγ⟩ => hneg γ hγ
      rwa [hρ, MonoidHom.range_comp, MonoidHom.range_eq_top.2 e.surjective,
        ← MonoidHom.range_eq_map, MonoidHom.range_comp]
    obtain ⟨z, A, B, -, hz, -⟩ := Surface.exists_cycle_homPairing_eq_one (g := g)
        (Nat.le_of_succ_le hg)
    obtain ⟨C, hC, hcov⟩ := GarsideBaxter.Fuchsian.exists_isCompact_cover_of_cycle ρ hρinj hρd
      z A B (hz ▸ one_ne_zero)
    refine ⟨(fun a : SL(2, ℝ) => ((a • UpperHalfPlane.I : ℍ) : ℂ)) '' C,
      hC.image (UpperHalfPlane.continuous_coe.comp (by fun_prop)),
      image_subset_iff.2 fun a _ => (a • UpperHalfPlane.I).im_pos, fun w hw => ?_⟩
    lift w to ℍ using hw
    obtain ⟨a, ha⟩ := MulAction.exists_smul_eq SL(2, ℝ) UpperHalfPlane.I w
    obtain ⟨γ, M, c, hc, hM, hMc⟩ := hcov a
    refine ⟨(e γ)⁻¹, c, hc, ?_⟩
    simp only [moebius_coe, map_inv, ← ha, hMc, mul_smul]
    congr 1
    rcases eq_or_eq_neg_of_mk_eq (M := M) (N := ι (e γ)) hM with h' | h'
    · rw [h', inv_smul_smul]
    · rw [h', eq_comm, inv_smul_eq_iff]
      generalize c • UpperHalfPlane.I = u
      refine UpperHalfPlane.ext (Eq.trans (coe_specialLinearGroup_apply _ u) ?_)
      rw [coe_specialLinearGroup_apply]
      simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, Complex.ofReal_neg, map_neg]
      rw [neg_mul, neg_mul, ← neg_add, ← neg_add, neg_div_neg_eq]

end LowDimensionalTopology.TwistedHodge
