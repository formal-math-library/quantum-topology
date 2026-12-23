/-
Stable vector bundles on a curve and the graded bundles of semistable ones.
-/
import Canon.Lemmas.ClassicalLanglands.SquareRoot.TensorTrivialPullback
import Canon.Lemmas.FurtherNotions.Semistable.Subbundle
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.GradedObject
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Polystable

/-!
# Graded bundles of semistable vector bundles

A semistable vector bundle of degree zero on a curve has a Jordan-Hölder filtration, with stable
quotients of degree zero.  The graded bundle of the filtration is polystable.

## Main definitions

* `StatementNotions.stableBundles`, `StatementNotions.IsPolystable`

## Main results

* `StatementNotions.exists_isGradedObject`
* `StatementNotions.IsPolystable.of_isGradedObject`
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry AlgebraicSet CurveField Module FurtherNotions.Semistable
open ClassicalLanglands.CurveBridge

namespace StatementNotions

/-- The vector bundles of degree zero on a curve that are **stable**: their subsheaves of smaller
positive rank have negative degree. -/
def stableBundles {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) :
    ObjectProperty X.Modules := fun S ↦
  ∃ r, 0 < r ∧ Scheme.Modules.IsLocallyFreeOfRank r S ∧
    (Scheme.Modules.det S r).HasLineDegree f 0 ∧ ∀ (F : X.Modules) (i : F ⟶ S) (s : ℕ), Mono i →
      Scheme.Modules.IsLocallyFreeOfRank s F → 0 < s → s < r →
        ∀ d, (Scheme.Modules.det F s).HasLineDegree f d → d < 0

/-- A map to a vector bundle that is surjective on stalks is an epimorphism. -/
theorem epi_of_fibreMap {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] {M N : X.Modules}
    (hN : HasFrames N) {g : M ⟶ N}
    (h : ∀ x, ∀ v ∈ stalkSubgroup N x, ∃ w ∈ stalkSubgroup M x, fibreMap g w = v) : Epi g := by
  refine Scheme.Modules.epi_of_locally_surjective g fun U s x hx ↦ ?_
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨w, hw, hws⟩ := h x _ (toFibre_mem_stalkSubgroup s hx)
  obtain ⟨V, hxV, t, rfl⟩ := mem_stalkSubgroup.1 hw
  have : Nonempty V := ⟨⟨x, hxV⟩⟩
  let W : X.Opens := U ⊓ V
  have : Nonempty W := ⟨⟨x, hx, hxV⟩⟩
  refine ⟨W, inf_le_left, ⟨hx, hxV⟩, M.res inf_le_right t, toFibre_injective hN W ?_⟩
  rw [← fibreMap_toFibre]
  exact (congrArg _ (toFibre_res inf_le_right t)).trans (hws.trans (toFibre_res inf_le_left s).symm)

/-- Curves are noetherian. -/
theorem _root_.AlgebraicGeometry.IsSmoothProjectiveCurve.isNoetherian {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f] :
    AlgebraicGeometry.IsNoetherian X :=
  have := SmoothOfRelativeDimension.smooth (n := 1) f
  have := LocallyOfFiniteType.isLocallyNoetherian f
  have := QuasiCompact.compactSpace_of_compactSpace f
  {}

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X]
  (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]

include f in
/-- The kernel of a surjective map of vector bundles is a vector bundle. -/
theorem exists_isLocallyFreeOfRank_X₁ {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (h₂ : HasFrames S.X₂) (h₃ : HasFrames S.X₃) :
    ∃ r, Scheme.Modules.IsLocallyFreeOfRank r S.X₁ := by
  have := hS.mono_f
  obtain ⟨F, i, hi, hF, hr, hFi⟩ := exists_mono_of_subspace f h₂ (LinearMap.range (fibreMap S.f))
  have hF' := hasFrames_of_isLocallyFreeOfRank hF
  let e := LinearEquiv.ofInjective _ (fibreMap_injective_of_hasFrames h₂ i)
  let φ : GenericFibre S.X₁ →ₗ[X.functionField] GenericFibre F :=
    e.symm.toLinearMap ∘ₗ (fibreMap S.f).codRestrict _ fun v ↦ hr ▸ LinearMap.mem_range_self _ v
  have hφ (v) : fibreMap i (φ v) = fibreMap S.f v := congrArg Subtype.val (e.apply_symm_apply _)
  obtain ⟨m, hm⟩ := exists_hom_of_stalks hF' φ fun x v hv ↦
    (hFi x _).1 (hφ v ▸ fibreMap_mem_stalkSubgroup S.f hv)
  have hmi : m ≫ i = S.f :=
    hom_ext_fibreMap h₂ (by rw [fibreMap_comp, hm]; exact LinearMap.ext hφ)
  have hi0 : i ≫ S.g = 0 := hom_ext_fibreMap h₃ <| by
    rw [fibreMap_comp, fibreMap_zero]
    exact LinearMap.range_le_ker_iff.1 (hr.trans (range_fibreMap hS h₃)).le
  refine ⟨_, hF.of_iso ⟨hS.exact.lift i hi0, m, ?_, ?_⟩⟩
  · rw [← cancel_mono i, Category.assoc, hmi, hS.exact.lift_f, Category.id_comp]
  · rw [← cancel_mono S.f, Category.assoc, hS.exact.lift_f, hmi, Category.id_comp]

/-- The lattices of the vector bundle are **polystable**. -/
def IsPolystable (M : X.Modules) : Prop :=
  letI := functionFieldAlgebra f
  letI := fibreModule f M
  haveI := fibreModule_isScalarTower f M
  IsPolystableFamily (lattice f M)

/-- Bundles isomorphic to a polystable bundle are polystable. -/
theorem IsPolystable.of_iso {M N : X.Modules} (hM : HasFrames M) (h : IsPolystable f M)
    (e : M ≅ N) : IsPolystable f N := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := fibreModule f N
  have := fibreModule_isScalarTower f M
  have := fibreModule_isScalarTower f N
  have := isCurveField f
  have := finiteDimensional_genericFibre hM
  exact h.of_equiv (fibreEquiv e) fun P v ↦ mem_stalkSubgroup_fibreEquiv_iff e

/-- **Sums of polystable bundles** are polystable. -/
theorem IsPolystable.of_splitting {S : ShortComplex X.Modules} (s : S.Splitting)
    (h₁ : HasFrames S.X₁) (h₂ : HasFrames S.X₂) (h₃ : HasFrames S.X₃) (h : IsPolystable f S.X₁)
    (h' : IsPolystable f S.X₃) : IsPolystable f S.X₂ := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f S.X₁
  let _ := fibreModule f S.X₂
  let _ := fibreModule f S.X₃
  have := fibreModule_isScalarTower f S.X₁
  have := fibreModule_isScalarTower f S.X₂
  have := fibreModule_isScalarTower f S.X₃
  have := isCurveField f
  have := finiteDimensional_genericFibre h₁
  have := finiteDimensional_genericFibre h₂
  have := finiteDimensional_genericFibre h₃
  have hL := isLatticeFamily_lattice f h₂
  have hS := s.shortExact
  have hS' := (ShortComplex.Splitting.mk (S := .mk s.s s.r s.s_r) S.g S.f s.s_g s.f_r
    ((add_comm _ _).trans s.id)).shortExact
  have := hS.mono_f
  have := hS'.mono_f
  have h1 := range_fibreMap hS h₃
  have h2 (v : GenericFibre S.X₃) : fibreMap S.g (fibreMap s.s v) = v := by
    rw [← LinearMap.comp_apply, ← fibreMap_comp, s.s_g, fibreMap_id, LinearMap.id_apply]
  have hW := h.of_equiv _ (ofInjective_mem_restrict_iff f
    (fibreMap_injective_of_hasFrames h₂ S.f) fun x v ↦ fibreMap_mem_stalkSubgroup_iff hS h₂ h₃)
  have hW' := h'.of_equiv _ (ofInjective_mem_restrict_iff f
    (fibreMap_injective_of_hasFrames h₂ s.s) fun x v ↦ fibreMap_mem_stalkSubgroup_iff hS' h₂ h₁)
  have hc : IsCompl (LinearMap.range (fibreMap S.f)) (LinearMap.range (fibreMap s.s)) := by
    refine ⟨Submodule.disjoint_def.2 ?_, codisjoint_iff.2 (top_unique fun v _ ↦ ?_)⟩
    · rintro _ hv ⟨v, rfl⟩
      rw [h1, LinearMap.mem_ker, h2] at hv
      rw [hv, map_zero]
    · refine Submodule.mem_sup.2 ⟨v - fibreMap s.s (fibreMap S.g v), ?_, _, ⟨_, rfl⟩,
        sub_add_cancel _ _⟩
      rw [h1, LinearMap.mem_ker, map_sub, h2, sub_self]
  have hq : IsSemistableFamily (quotient (lattice f S.X₂) (LinearMap.ker (fibreMap S.g))) :=
    have := hS.epi_g
    h'.toIsSemistableFamily.of_equiv
      ((fibreMap S.g).quotKerEquivOfSurjective (fibreMap_surjective S.g)).symm fun P v ↦ by
        rw [← quotKerEquiv_mem_lattice_iff f S.g, LinearEquiv.apply_symm_apply]
  exact .of_isCompl (.of_restrict_of_quotient hL (h1 ▸ hW.toIsSemistableFamily) hq) hc hW hW'

/-- **Stable vector bundles** by their lattices. -/
theorem stableBundles_iff {S : X.Modules} {r : ℕ} (hS : Scheme.Modules.IsLocallyFreeOfRank r S)
    (hr : 0 < r) :
    letI := functionFieldAlgebra f
    letI := fibreModule f S
    haveI := fibreModule_isScalarTower f S
    stableBundles f S ↔ bundleDegree (lattice f S) = 0 ∧
      ∀ W : Submodule X.functionField (GenericFibre S), W ≠ ⊥ → W ≠ ⊤ →
        bundleDegree (restrict (lattice f S) W) < 0 := by
  have := IsSmoothProjectiveCurve.isNoetherian f
  let _ := functionFieldAlgebra f
  let _ := fibreModule f S
  have := fibreModule_isScalarTower f S
  have := isCurveField f
  have hS' := hasFrames_of_isLocallyFreeOfRank hS
  have := finiteDimensional_genericFibre hS'
  have hfin := finrank_genericFibre hS
  refine ⟨?_, fun ⟨h0, h⟩ ↦ ⟨r, hr, hS, ?_, fun F i s hi hF hs hsr d hd ↦ ?_⟩⟩
  · rintro ⟨r', -, hS₁, hd, h⟩
    obtain rfl : r = r' := hfin.symm.trans (finrank_genericFibre hS₁)
    refine ⟨?_, fun W hW hW' ↦ ?_⟩
    · rw [bundleDegree, hfin, ← eq_of_hasLineDegree_det f hS hd]
    · obtain ⟨F, i, hi, hF, rfl, hFi⟩ := exists_mono_of_subspace f hS' W
      rw [bundleDegree, chi_restrict_range f (hasFrames_of_isLocallyFreeOfRank hF)
        (fibreMap_injective_of_hasFrames hS' i) hFi]
      exact h F i _ hi hF (Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.1 hW))
        (hfin ▸ Submodule.finrank_lt hW') _ (hasLineDegree_det f hF)
  · have h1 := hasLineDegree_det f hS
    rwa [show chi (lattice f S) - r * _ = 0 from hfin ▸ h0] at h1
  · obtain ⟨rfl, h1⟩ := le_chi_restrict_range_sub f hS' i hF hd
    refine h1.trans_lt (h _ (fun h2 ↦ hs.ne' ?_) fun h2 ↦ hsr.ne ?_)
    · rw [h2, finrank_bot]
    · rw [h2, finrank_top, hfin]

/-- **The lattices of a stable bundle** are polystable. -/
theorem isPolystable_of_stableBundles {S : X.Modules} (hS : stableBundles f S) :
    IsPolystable f S := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f S
  have := fibreModule_isScalarTower f S
  have := isCurveField f
  obtain ⟨r, hr, hSr, -⟩ := id hS
  have hL := isLatticeFamily_lattice f (hasFrames_of_isLocallyFreeOfRank hSr)
  have := finiteDimensional_genericFibre (hasFrames_of_isLocallyFreeOfRank hSr)
  obtain ⟨h0, h⟩ := (stableBundles_iff f hSr hr).1 hS
  have hbot := bundleDegree_restrict_bot (L := lattice f S)
  have htop := (bundleDegree_restrict_top hL).trans h0
  refine ⟨⟨hL, sub_eq_zero.1 h0, fun W ↦ sub_nonpos.1 ?_⟩, fun W hW ↦ ?_⟩
  · by_cases hW : W = ⊥
    · exact hW ▸ hbot.le
    by_cases hW' : W = ⊤
    · exact hW' ▸ htop.le
    · exact (h W hW hW').le
  · by_cases hW' : W = ⊥
    · exact ⟨⊤, hW' ▸ isCompl_bot_top, htop⟩
    · obtain rfl := by_contra fun hW'' ↦ (h W hW' hW'').ne hW
      exact ⟨⊥, isCompl_top_bot, hbot⟩

/-- **Graded bundles are polystable.** -/
theorem IsPolystable.of_isGradedObject {M G : X.Modules}
    (h : IsGradedObject (stableBundles f) M G) (hG : HasFrames G) : IsPolystable f G := by
  revert hG
  refine h.of_splitting (Q := fun G ↦ HasFrames G → IsPolystable f G) (fun G h0 hG ↦ ?_)
    fun S s h₃ h₁ h₂ ↦ ?_
  · let _ := functionFieldAlgebra f
    let _ := fibreModule f G
    have := fibreModule_isScalarTower f G
    have := isCurveField f
    have := finiteDimensional_genericFibre hG
    have hL := isLatticeFamily_lattice f hG
    have : Subsingleton (GenericFibre G) := subsingleton_of_forall_eq 0 fun v ↦ by
      rw [← LinearMap.id_apply (R := X.functionField) v, ← fibreMap_id, h0.eq_of_src (𝟙 G) 0,
        fibreMap_zero, LinearMap.zero_apply]
    have h1 (W : Submodule X.functionField (GenericFibre G)) :
        bundleDegree (restrict (lattice f G) W) = 0 :=
      Subsingleton.elim ⊥ W ▸ bundleDegree_restrict_bot _
    exact ⟨⟨hL, sub_eq_zero.1 ((bundleDegree_restrict_top hL).symm.trans (h1 _)),
      fun W ↦ sub_nonpos.1 (h1 W).le⟩, fun W _ ↦ ⟨⊤, Subsingleton.elim ⊥ W ▸ isCompl_bot_top, h1 _⟩⟩
  · obtain ⟨r, -, hr, -⟩ := id h₃
    have hS₃ := hasFrames_of_isLocallyFreeOfRank hr
    obtain ⟨r', hr'⟩ := exists_isLocallyFreeOfRank_X₁ f s.shortExact h₂ hS₃
    have hS₁ := hasFrames_of_isLocallyFreeOfRank hr'
    exact .of_splitting f s hS₁ h₂ hS₃ (h₁ hS₁) (isPolystable_of_stableBundles f h₃)

/-- The kernel of a map from a semistable bundle of degree zero onto a stable one has degree
zero. -/
theorem bundleDegree_restrict_ker {M N : X.Modules} (hM : HasFrames M) (g : M ⟶ N) [Epi g]
    (hN : stableBundles f N) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    haveI := fibreModule_isScalarTower f M
    IsSemistableFamily (lattice f M) →
      bundleDegree (restrict (lattice f M) (LinearMap.ker (fibreMap g))) = 0 := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  let _ := fibreModule f N
  have := fibreModule_isScalarTower f M
  have := fibreModule_isScalarTower f N
  have := isCurveField f
  have := finiteDimensional_genericFibre hM
  obtain ⟨r, -, hr, -⟩ := id hN
  have := finiteDimensional_genericFibre (hasFrames_of_isLocallyFreeOfRank hr)
  intro h
  have hq : IsSemistableFamily (quotient (lattice f M) (LinearMap.ker (fibreMap g))) :=
    (isPolystable_of_stableBundles f hN).toIsSemistableFamily.of_equiv
      ((fibreMap g).quotKerEquivOfSurjective (fibreMap_surjective g)).symm fun P v ↦ by
        rw [← quotKerEquiv_mem_lattice_iff f g, LinearEquiv.apply_symm_apply]
  have h1 := bundleDegree_restrict_add_quotient h.toIsLatticeFamily (LinearMap.ker (fibreMap g))
  have h2 : bundleDegree (lattice f M) = 0 := sub_eq_zero.2 h.chi_eq
  have h3 : bundleDegree (quotient (lattice f M) (LinearMap.ker (fibreMap g))) = 0 :=
    sub_eq_zero.2 hq.chi_eq
  rwa [h2, h3, add_zero] at h1

/-- **Semistable bundles have stable quotients** of degree zero. -/
theorem exists_epi_stableBundles {M : X.Modules} (hM : HasFrames M)
    [Nontrivial (GenericFibre M)] :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    haveI := fibreModule_isScalarTower f M
    IsSemistableFamily (lattice f M) →
      ∃ (N : X.Modules) (g : M ⟶ N), Epi g ∧ stableBundles f N := by
  let _ := functionFieldAlgebra f
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  have := isCurveField f
  have := finiteDimensional_genericFibre hM
  intro h
  have hL := isLatticeFamily_lattice f hM
  obtain ⟨W, ⟨hW, hW0⟩, hmax⟩ := exists_maximal_of_wellFoundedGT
    (fun W : Submodule X.functionField (GenericFibre M) ↦
      W ≠ ⊤ ∧ bundleDegree (restrict (lattice f M) W) = 0)
    ⟨⊥, bot_ne_top, bundleDegree_restrict_bot _⟩
  obtain ⟨N, φ, hN, hφ⟩ := exists_module_of_isLatticeFamily f (hL.quotient W)
  let _ := fibreModule f N
  have := fibreModule_isScalarTower f N
  have hN' := hasFrames_of_isLocallyFreeOfRank hN
  have he (P : Place k X.functionField) (v : GenericFibre M ⧸ W) :
      φ.symm v ∈ lattice f N P ↔ v ∈ quotient (lattice f M) W P := by
    rw [← hφ, φ.apply_symm_apply]
  obtain ⟨g, hg⟩ := exists_hom_of_stalks hN' (φ.symm.toLinearMap ∘ₗ W.mkQ)
    ((forall_mem_stalkSubgroup f).2 fun P v hv ↦ (he P _).2 ⟨v, hv, rfl⟩)
  have hgv {v : GenericFibre N} {w : GenericFibre M} (hw : W.mkQ w = φ v) : fibreMap g w = v := by
    rw [hg, LinearMap.comp_apply, hw, LinearEquiv.coe_coe, φ.symm_apply_apply]
  refine ⟨N, g, epi_of_fibreMap hN' fun x v hv ↦ ?_, ?_⟩
  · rcases eq_genericPoint_or_isClosed f x with rfl | hx
    · obtain ⟨w, hw⟩ := W.mkQ_surjective (φ v)
      exact ⟨w, mem_stalkSubgroup_genericPoint w, hgv hw⟩
    · obtain ⟨w, hw, hwv⟩ := (hφ _ v).2 ((mem_lattice_toPlace f (x := ⟨x, hx⟩)).2 hv)
      exact ⟨w, (mem_lattice_toPlace f (x := ⟨x, hx⟩)).1 hw, hgv hwv⟩
  · have hq := h.quotient (sub_eq_zero.1 hW0)
    refine (stableBundles_iff f hN (Nat.pos_of_ne_zero fun h0 ↦ hW ?_)).2
      ⟨sub_eq_zero.2 (hq.of_equiv φ.symm he).chi_eq, fun U hU hU' ↦ ?_⟩
    · exact Submodule.Quotient.subsingleton_iff.1 ((finrank_zero_iff (R := X.functionField)).1 h0)
    · obtain ⟨U, rfl⟩ := (Submodule.orderIsoMapComap φ.symm).surjective U
      refine (hq.bundleDegree_restrict_map φ.symm he U).trans_lt ?_
      have h1 := bundleDegree_restrict_quotient hL W U
      rw [hW0, zero_add] at h1
      refine h1 ▸ (h.bundleDegree_restrict_le _).lt_of_ne fun h2 ↦ hU ?_
      have h3 := hmax ⟨fun h3 ↦ hU' ?_, h2⟩ (W.le_comap_mkQ U)
      · rw [← Submodule.map_comap_eq_of_surjective W.mkQ_surjective U,
          h3.antisymm (W.le_comap_mkQ U), W.mkQ_map_self, map_bot]
      · rw [← Submodule.map_comap_eq_of_surjective W.mkQ_surjective U, h3, Submodule.map_top,
          W.range_mkQ, map_top]

/-- **Semistable bundles have graded bundles.** -/
theorem exists_isGradedObject {M : X.Modules} (hM : HasFrames M) :
    letI := functionFieldAlgebra f
    letI := fibreModule f M
    haveI := fibreModule_isScalarTower f M
    IsSemistableFamily (lattice f M) → ∃ G, IsGradedObject (stableBundles f) M G := by
  let _ := functionFieldAlgebra f
  have := isCurveField f
  intro h
  induction hn : finrank X.functionField (GenericFibre M) using Nat.strong_induction_on
    generalizing M with
  | _ n ih =>
  subst hn
  let _ := fibreModule f M
  have := fibreModule_isScalarTower f M
  have := finiteDimensional_genericFibre hM
  rcases subsingleton_or_nontrivial (GenericFibre M) with h0 | h0
  · have hz : IsZero M := (IsZero.iff_id_eq_zero M).2 <|
      hom_ext_fibreMap hM (LinearMap.ext fun v ↦ Subsingleton.elim _ _)
    exact ⟨M, .zero hz hz⟩
  · obtain ⟨N, g, hg, hN⟩ := exists_epi_stableBundles f hM h
    have hW := bundleDegree_restrict_ker f hM g hN h
    obtain ⟨r, hr0, hr, -⟩ := id hN
    have h₃ := hasFrames_of_isLocallyFreeOfRank hr
    let S := ShortComplex.mk (kernel.ι g) g (kernel.condition g)
    have hS : S.ShortExact := { exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel g) }
    obtain ⟨r', hr'⟩ := exists_isLocallyFreeOfRank_X₁ f hS hM h₃
    have hi := fibreMap_injective_of_hasFrames hM S.f
    have he := ofInjective_mem_restrict_iff f hi fun x v ↦ fibreMap_mem_stalkSubgroup_iff hS hM h₃
    have h1 : LinearMap.range (fibreMap S.f) = LinearMap.ker (fibreMap g) := range_fibreMap hS h₃
    have h2 := LinearMap.finrank_range_add_finrank_ker (fibreMap g)
    rw [LinearMap.range_eq_top.2 (fibreMap_surjective g), finrank_top, finrank_genericFibre hr,
      ← h1, LinearMap.finrank_range_of_inj hi] at h2
    let _ := fibreModule f S.X₁
    have := fibreModule_isScalarTower f S.X₁
    obtain ⟨G, hG⟩ := ih _ (by omega) (hasFrames_of_isLocallyFreeOfRank hr')
      ((h.restrict (sub_eq_zero.1 (h1 ▸ hW))).of_equiv (LinearEquiv.ofInjective _ hi).symm
        fun P v ↦ by rw [← he, LinearEquiv.apply_symm_apply]) rfl
    exact ⟨_, .extension hS hN hG⟩

end StatementNotions
