/-
Forgetting a point is a bundle of curves over the smooth curves without automorphisms.
-/
import Canon.Lemmas.Topology.CompactTransport
import Canon.Lemmas.StableMappingClass.Recon.Comparison.ExtraMarkContinuity
import Canon.Lemmas.StableMappingClass.Recon.Framed.SliceOfData
import Canon.Lemmas.StableMappingClass.Recon.Framed.Trivialisation
import Mathlib.Analysis.Convex.Contractible

/-!
# Forgetting a point over the smooth curves without automorphisms

At a smooth curve without automorphisms but the identity the curves of a small closed ball of a
rigid slice are distinct and fill a neighbourhood.  Over them the class with a further mark of
the trivialised family is a homeomorphism onto the preimage, so forgetting the last point is
locally the projection of a product with the curve: a Serre fibration whose fibre over a curve
is that curve.

## Main definitions

* `StableMappingClass.Recon.freeSmoothLocus g n`: the smooth curves without automorphisms.

## Main results

* `exists_productMap`: the local product.
* `isSerreFibration_forgetClass`, `homeomorphFibre`: the fibration and its fibres.
* `isPathConnected_fibre_forgetClass`: the fibres are path connected.
-/

open Function Set Filter Metric Topology StableMappingClass.Moduli
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n m : ℕ}

/-- The classes of smooth curves without automorphisms but the identity. -/
def freeSmoothLocus (g n : ℕ) : Set (StableNodalCurve.Moduli g n) :=
  {z | ∃ C : StableNodalCurve g n, C.nodes = 0 ∧ automorphisms C = ⊥ ∧
    StableNodalCurve.Moduli.mk C = z}

/-- Isomorphic curves have trivial automorphisms together. -/
theorem automorphisms_eq_bot_of_isomorphic {C D : StableNodalCurve g n} (h : Isomorphic C D)
    (hD : automorphisms D = ⊥) : automorphisms C = ⊥ := by
  obtain ⟨f, hf⟩ := h
  refine (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_
  obtain ⟨e, he, rfl⟩ := mem_automorphisms.1 hσ
  have hmem : (biholTrans (biholTrans (biholSymm f) e) f).toEquiv ∈ automorphisms D :=
    mem_automorphisms.2 ⟨_, (hf.symm.trans he).trans hf, rfl⟩
  rw [hD, Subgroup.mem_bot] at hmem
  refine Equiv.ext fun x => f.toEquiv.injective ?_
  have := DFunLike.congr_fun hmem (f.toEquiv x)
  simpa [biholTrans, biholSymm] using this

/-- Near the centre of a rigid slice at a curve without automorphisms the curves have none, and
are pairwise not isomorphic. -/
theorem IsRigidSlice.eventually_eq {d : ℕ} {B : BallFamilyData g n d} {C : StableNodalCurve g n}
    (hB : IsRigidSlice B C) (hAut : automorphisms C = ⊥) :
    ∀ᶠ p in 𝓝 (ballCentre d, ballCentre d),
      ∀ e : RiemannSurface.Biholomorph (B.curve p.1).carrier (B.curve p.2).carrier,
        IsNodalIso (B.curve p.1) (B.curve p.2) e → p.1 = p.2 ∧ ∀ x, HEq (e.toEquiv x) x := by
  by_contra hne
  obtain ⟨p, hp, hpP⟩ := exists_seq_forall_of_frequently (not_eventually.1 hne)
  simp only [not_forall, exists_prop] at hpP
  choose e he hne' using hpP
  have hp1 : Tendsto (fun k => (p k).1) atTop (𝓝 (ballCentre d)) :=
    (continuous_fst.tendsto _).comp hp
  have hp2 : Tendsto (fun k => (p k).2) atTop (𝓝 (ballCentre d)) :=
    (continuous_snd.tendsto _).comp hp
  obtain ⟨φ, hφ, γ, hγ, hlim⟩ := B.exists_subseq_tendsToMap B hp1 hp2 e he
  have hid : ⇑γ.toEquiv = id := by
    have hmem : γ.toEquiv ∈ automorphisms (B.curve (ballCentre d)) :=
      mem_automorphisms.2 ⟨γ, hγ, rfl⟩
    rw [automorphisms_eq_bot_of_isomorphic hB.centre hAut, Subgroup.mem_bot] at hmem
    rw [hmem]
    rfl
  rw [hid] at hlim
  obtain ⟨k, hk⟩ := (hB.rigid _ _ (fun k => e (φ k)) (hp1.comp hφ.tendsto_atTop)
    (hp2.comp hφ.tendsto_atTop) (fun k => he (φ k)) hlim).exists
  exact hne' (φ k) hk

/-- **The classes of smooth curves without automorphisms form an open set.** -/
theorem isOpen_freeSmoothLocus (hg : 2 < 2 * g + n) : IsOpen (freeSmoothLocus g n) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨C, hC, hAut, rfl⟩
  obtain ⟨B, hB⟩ := hasRigidSlices hg C hC
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 (hB.eventually_eq hAut)
  refine mem_of_superset (hB.nhds _ (inter_mem hP hQ)) (image_subset_iff.2 fun b hb => ?_)
  refine ⟨B.curve b, B.nodes_eq b, (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => ?_, rfl⟩
  obtain ⟨e, he, rfl⟩ := mem_automorphisms.1 hσ
  exact Equiv.ext fun x => eq_of_heq ((hPQ (show (b, b) ∈ P ×ˢ Q from hb) e he).2 x)

variable (h : 2 < 2 * g + (m + 1))

/-- **Over a neighbourhood of a smooth curve without automorphisms forgetting the last point is
a product**: a closed ball of parameters embeds onto it and its product with the curve onto the
preimage. -/
theorem exists_productMap {z : StableNodalCurve.Moduli g (m + 1)}
    (hz : z ∈ freeSmoothLocus g (m + 1)) :
    ∃ (C : StableNodalCurve g (m + 1)) (d : ℕ) (δ : ℝ)
      (φ : closedBall (0 : Fin d → ℂ) δ → StableNodalCurve.Moduli g (m + 1))
      (G : closedBall (0 : Fin d → ℂ) δ × C.carrier → StableNodalCurve.Moduli g (m + 2)),
      C.nodes = 0 ∧ 0 < δ ∧ IsEmbedding φ ∧ IsEmbedding G ∧
      (∀ p, forgetClass h (G p) = φ p.1) ∧ range φ ∈ 𝓝 z ∧
      range φ ⊆ freeSmoothLocus g (m + 1) ∧ range G = forgetClass h ⁻¹' range φ := by
  obtain ⟨C, hC, hAut, rfl⟩ := hz
  obtain ⟨B, hB⟩ := hasRigidSlices h C hC
  obtain ⟨T⟩ := B.exists_fibreTrivialisation (ballCentre _)
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.1 (hB.eventually_eq hAut)
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ > (0 : ℝ), closedBall (0 : Fin (3 * g + (m + 1) - 3) → ℂ) δ ⊆
      T.base ∩ Subtype.val '' (P ∩ Q) := by
    refine nhds_basis_closedBall.mem_iff.1 (inter_mem (T.isOpen_base.mem_nhds T.mem_base) ?_)
    exact (isOpen_ball.isOpenEmbedding_subtypeVal.image_mem_nhds
      (x := ballCentre _)).2 (inter_mem hP hQ)
  have hball : ∀ b : closedBall (0 : Fin (3 * g + (m + 1) - 3) → ℂ) δ, (b : _ → ℂ) ∈ ball 0 1 :=
    fun b => T.base_subset (hδb b.2).1
  let β : closedBall (0 : Fin (3 * g + (m + 1) - 3) → ℂ) δ → BallBase (3 * g + (m + 1) - 3) :=
    fun b => ⟨b, hball b⟩
  have hβ : Continuous β := continuous_subtype_val.subtype_mk _
  have hβP : ∀ b, β b ∈ P ∩ Q := fun b => by
    obtain ⟨c, hc, hcb⟩ := (hδb b.2).2
    rwa [show β b = c from Subtype.ext hcb.symm]
  have hfree : ∀ b, automorphisms (B.curve (β b)) = ⊥ := fun b =>
    (Subgroup.eq_bot_iff_forall _).2 fun σ hσ => by
      obtain ⟨e, he, rfl⟩ := mem_automorphisms.1 hσ
      exact Equiv.ext fun x =>
        eq_of_heq ((hPQ (show (β b, β b) ∈ P ×ˢ Q from hβP b) e he).2 x)
  have := compactSpace_moduli
  have := t2Space g (m + 1)
  have := t2Space g (m + 2)
  have : CompactSpace (closedBall (0 : Fin (3 * g + (m + 1) - 3) → ℂ) δ) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have := (B.curve (ballCentre (3 * g + (m + 1) - 3))).compactSpace
  let φ := fun b => StableNodalCurve.Moduli.mk (B.curve (β b))
  have hφ : IsEmbedding φ :=
    ((B.continuous_mk_curve.comp hβ).isClosedEmbedding fun b b' hbb => by
      obtain ⟨e, he⟩ := mk_eq_mk_iff.1 hbb
      have hb := (hPQ (show (β b, β b') ∈ P ×ˢ Q from ⟨(hβP b).1, (hβP b').2⟩) e he).1
      exact Subtype.ext (congrArg (Subtype.val : BallBase _ → _) hb)).isEmbedding
  let G := fun p : closedBall (0 : Fin (3 * g + (m + 1) - 3) → ℂ) δ ×
      (B.curve (ballCentre _)).carrier => B.extraMarkMap (T.map (p.2, p.1))
  have hmem : ∀ p : closedBall (0 : Fin (3 * g + (m + 1) - 3) → ℂ) δ ×
      (B.curve (ballCentre _)).carrier,
      ∃ x, B.incl (β p.1) x = T.map (p.2, p.1) := fun p =>
    (B.isFibre_incl (β p.1)).2.2.2.1.superset (T.proj_map p.2 _ (hδb p.1.2).1)
  have hG : ∀ p x, B.incl (β p.1) x = T.map (p.2, p.1) →
      G p = extraMarkClass (B.curve (β p.1)) x := fun p x hx => by
    change B.extraMarkMap (T.map (p.2, p.1)) = _
    rw [← hx, B.extraMarkMap_incl]
  have hforget : ∀ p, forgetClass h (G p) = φ p.1 := fun p => by
    obtain ⟨x, hx⟩ := hmem p
    rw [hG p x hx, forgetClass_extraMarkClass (B.nodes_eq _) h]
  have hGc : Continuous G :=
    (B.continuous_extraMarkMap h).comp (T.contMDiffOn_map.continuousOn.comp_continuous
      (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst))
      fun p => ⟨trivial, (hδb p.1.2).1⟩)
  have hGi : Injective G := fun ⟨b, x⟩ ⟨b', x'⟩ hp => by
    obtain rfl : b = b' := hφ.injective ((hforget _).symm.trans
      ((congrArg (forgetClass h) hp).trans (hforget _)))
    obtain ⟨y, hy⟩ := hmem (b, x)
    obtain ⟨y', hy'⟩ := hmem (b, x')
    rw [hG _ y hy, hG _ y' hy'] at hp
    obtain rfl := injective_extraMarkClass (B.nodes_eq _) (hfree b) h hp
    refine Prod.ext rfl ?_
    have := congrArg T.retraction (hy.symm.trans hy')
    rwa [T.retraction_map _ _ (hδb b.2).1, T.retraction_map _ _ (hδb b.2).1] at this
  refine ⟨B.curve (ballCentre _), _, δ, φ, G, B.nodes_eq _, hδ, hφ,
    (hGc.isClosedEmbedding hGi).isEmbedding, hforget, ?_, ?_, ?_⟩
  · refine mem_of_superset (hB.nhds (Subtype.val ⁻¹' closedBall 0 δ)
      (continuous_subtype_val.continuousAt.preimage_mem_nhds (closedBall_mem_nhds _ hδ))) ?_
    exact image_subset_iff.2 fun b hb => ⟨⟨b, hb⟩, rfl⟩
  · exact range_subset_iff.2 fun b => ⟨_, B.nodes_eq _, hfree b, rfl⟩
  · refine Subset.antisymm (range_subset_iff.2 fun p => ⟨p.1, (hforget p).symm⟩) ?_
    rintro w ⟨b, hb⟩
    obtain ⟨x, hx⟩ := exists_extraMarkClass_eq (B.nodes_eq (β b)) h hb.symm
    have hxb : B.proj (B.incl (β b) x) = b := B.proj_incl (β b) x
    refine ⟨(b, T.retraction (B.incl (β b) x)), ?_⟩
    rw [hG _ x ?_, hx]
    exact ((congrArg (fun c => T.map (T.retraction (B.incl (β b) x), c)) hxb.symm).trans
      (T.map_retraction _ (hxb.symm ▸ (hδb b.2).1))).symm

/-- The map forgetting the last point. -/
abbrev forgetMap : C(StableNodalCurve.Moduli g (m + 2), StableNodalCurve.Moduli g (m + 1)) :=
  ⟨forgetClass h, continuous_forgetClass_moduli h⟩

/-- **Forgetting the last point is a Serre fibration** over the smooth curves without
automorphisms. -/
theorem isSerreFibration_forgetClass :
    ((forgetMap h).restrictPreimage (freeSmoothLocus g (m + 1))).IsSerreFibration := by
  classical
  refine Topology.isSerreFibration_of_hasCompactTransport _ fun L _ z _ => ?_
  obtain ⟨C, d, δ, φ, G, -, -, hφ, hG, hfor, hnhds, -, hrange⟩ := exists_productMap h z.2
  refine ⟨Subtype.val ⁻¹' interior (range φ), isOpen_interior.preimage continuous_subtype_val,
    mem_interior_iff_mem_nhds.2 hnhds, HasCompactTransport.mono ?_ inter_subset_left⟩
  have hUsub : ∀ u : freeSmoothLocus g (m + 1), (u : StableNodalCurve.Moduli g (m + 1)) ∈
      interior (range φ) → (u : StableNodalCurve.Moduli g (m + 1)) ∈ range φ :=
    fun u hu => interior_subset hu
  have hEsub : ∀ e : forgetMap h ⁻¹' freeSmoothLocus g (m + 1),
      forgetClass h e.1 ∈ interior (range φ) → e.1 ∈ range G :=
    fun e he => hrange.symm.subset (interior_subset he : forgetClass h e.1 ∈ range φ)
  let eφ := hφ.toHomeomorph
  let eG := hG.toHomeomorph
  have hGmem : ∀ (u : freeSmoothLocus g (m + 1)) (hu : u.1 ∈ range φ) (x : C.carrier),
      G (eφ.symm ⟨u, hu⟩, x) ∈ forgetMap h ⁻¹' freeSmoothLocus g (m + 1) := fun u hu x => by
    change forgetClass h _ ∈ freeSmoothLocus g (m + 1)
    rw [hfor]
    exact (show φ (eφ.symm ⟨u, hu⟩) = u from
      congrArg Subtype.val (eφ.apply_symm_apply ⟨u, hu⟩)).symm ▸ u.2
  refine ⟨fun u e => if hue : u.1 ∈ range φ ∧ e.1 ∈ range G then
      ⟨_, hGmem u hue.1 (eG.symm ⟨e, hue.2⟩).2⟩ else e, fun u hu e he => ?_, fun e he => ?_,
    fun Z _ _ _ u e hu he => ?_⟩
  · refine Subtype.ext ?_
    change forgetClass h (Subtype.val (dite _ _ _)) = u.1
    rw [dif_pos ⟨hUsub u hu, hEsub e he⟩]
    exact (hfor _).trans (congrArg Subtype.val (eφ.apply_symm_apply ⟨u.1, hUsub u hu⟩))
  · have h1 : forgetClass h e.1 ∈ range φ ∧ e.1 ∈ range G := ⟨interior_subset he, hEsub e he⟩
    refine Subtype.ext ((congrArg Subtype.val (dif_pos h1)).trans ?_)
    have h2 : G (eG.symm ⟨e, h1.2⟩) = e := congrArg Subtype.val (eG.apply_symm_apply ⟨e, h1.2⟩)
    have h3 : eφ.symm ⟨forgetClass h e.1, h1.1⟩ = (eG.symm ⟨e.1, h1.2⟩).1 :=
      eφ.symm_apply_eq.2 (Subtype.ext ((congrArg (forgetClass h) h2.symm).trans (hfor _)))
    change G (eφ.symm ⟨forgetClass h e.1, h1.1⟩, (eG.symm ⟨e.1, h1.2⟩).2) = e
    rw [h3]
    exact h2
  · have hm : ∀ z, (u z).1 ∈ range φ ∧ (e z).1 ∈ range G := fun z =>
      ⟨hUsub _ (hu z), hEsub _ (he z)⟩
    have : Continuous fun z => G (eφ.symm ⟨(u z).1, (hm z).1⟩,
        (eG.symm ⟨(e z).1, (hm z).2⟩).2) :=
      hG.continuous.comp ((eφ.symm.continuous.comp
        ((continuous_subtype_val.comp u.continuous).subtype_mk _)).prodMk
          (continuous_snd.comp (eG.symm.continuous.comp
            ((continuous_subtype_val.comp e.continuous).subtype_mk _))))
    refine (this.subtype_mk fun z => hGmem (u z) (hm z).1 _).congr fun z => ?_
    simp only [dif_pos (hm z)]

/-- **The fibre over a smooth curve without automorphisms is the curve.** -/
def homeomorphFibre {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0)
    (hAut : automorphisms C = ⊥) : C.carrier ≃ₜ forgetMap h ⁻¹' {StableNodalCurve.Moduli.mk C} :=
  haveI := C.compactSpace
  haveI := t2Space g (m + 2)
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective
      (fun x => (⟨extraMarkClass C x, forgetClass_extraMarkClass hC h x⟩ :
        forgetMap h ⁻¹' {StableNodalCurve.Moduli.mk C}))
      ⟨fun _ _ hxy => injective_extraMarkClass hC hAut h (congrArg Subtype.val hxy),
        fun w => (exists_extraMarkClass_eq hC h w.2).imp fun _ hx => Subtype.ext hx⟩)
    ((continuous_extraMarkClass hC h).subtype_mk _)

/-- The fibres over the smooth curves without automorphisms are path connected. -/
theorem isPathConnected_fibre_forgetClass {z : StableNodalCurve.Moduli g (m + 1)}
    (hz : z ∈ freeSmoothLocus g (m + 1)) : IsPathConnected (forgetMap h ⁻¹' {z}) := by
  obtain ⟨C, hC, hAut, rfl⟩ := hz
  have := connectedSpace_carrier_of_nodes_eq_zero C hC
  have := ChartedSpace.locallyPathConnectedSpace ℂ C.carrier
  have : PathConnectedSpace C.carrier := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  exact isPathConnected_iff_pathConnectedSpace.2
    ((homeomorphFibre h hC hAut).surjective.pathConnectedSpace
      (homeomorphFibre h hC hAut).continuous)

end StableMappingClass.Recon
