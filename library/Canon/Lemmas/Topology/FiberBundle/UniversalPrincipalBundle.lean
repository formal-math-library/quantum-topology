import Canon.Topology.FiberBundle.UniversalPrincipalBundle
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Compactness.Paracompact

/-!
# Numerable covers from local sections

A free action whose orbit map has local sections and whose translation function is continuous
has equivariant trivialisations over the domains of the sections; over a paracompact Hausdorff
orbit space they give a numerable cover, so a contractible space with such an action is a
universal principal bundle.

## Main results

* `UniversalPrincipalBundle.exists_trivialization_of_localSection`: sections and a continuous
  translation function give equivariant trivialisations.
* `UniversalPrincipalBundle.IsNumerable.of_paracompactSpace`: over a paracompact Hausdorff orbit
  space they give a numerable cover.
* `MulAction.t2Space_quotient_of_finite`, `MulAction.paracompactSpace_quotient_of_finite`: the
  orbit space of a finite group acting on a paracompact Hausdorff space is of the same kind.
-/

open Bundle Filter
open scoped Topology

universe u v

namespace UniversalPrincipalBundle

variable {G : Type u} {E : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace E] [MulAction G E] [ContinuousSMul G E]

/-- A local section of the orbit map of a free action with continuous translation function
gives an equivariant trivialisation over its domain. -/
theorem exists_trivialization_of_localSection (free : ∀ (g : G) (x : E), g • x = x → g = 1)
    (trans : ∃ τ : {p : E × E // Quotient.mk (MulAction.orbitRel G E) p.1 =
      Quotient.mk _ p.2} → G, Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2)
    (b : Quotient (MulAction.orbitRel G E)) (U : Set (Quotient (MulAction.orbitRel G E)))
    (hU : IsOpen U) (hb : b ∈ U) (s : U → E) (hs : Continuous s)
    (hsec : ∀ y, Quotient.mk _ (s y) = y.1) :
    ∃ e : Trivialization G (Quotient.mk (MulAction.orbitRel G E)), b ∈ e.baseSet ∧
      ∀ x ∈ e.source, ∀ g : G, (e (g⁻¹ • x)).2 = (e x).2 * g := by
  classical
  let mk : E → Quotient (MulAction.orbitRel G E) := Quotient.mk _
  have hmk : ∀ (g : G) (x : E), mk (g • x) = mk x := fun g x ↦
    Quotient.sound (MulAction.mem_orbit x g)
  have huniq : ∀ {g h : G} {x : E}, g • x = h • x → g = h := fun {g h x} H ↦
    (inv_mul_eq_one.1 (free (h⁻¹ * g) x (by rw [mul_smul, H, inv_smul_smul]))).symm
  obtain ⟨τ, hτc, hτ⟩ := trans
  have hs' : ∀ {x y : E} (hx : mk x ∈ U) (hy : mk y ∈ U), mk x = mk y →
      s ⟨mk x, hx⟩ = s ⟨mk y, hy⟩ := fun _ _ h ↦ congrArg s (Subtype.ext h)
  let t : ∀ x, mk x ∈ U → G := fun x h ↦ τ ⟨(x, s ⟨mk x, h⟩), (hsec ⟨mk x, h⟩).symm⟩
  have ht : ∀ x (h : mk x ∈ U), t x h • x = s ⟨mk x, h⟩ := fun x h ↦ hτ _
  let f : E → Quotient (MulAction.orbitRel G E) × G := fun x ↦
    (mk x, if h : mk x ∈ U then t x h else 1)
  let f' : Quotient (MulAction.orbitRel G E) × G → E := fun q ↦
    if h : q.1 ∈ U then q.2⁻¹ • s ⟨q.1, h⟩ else b.out
  have hf' : ∀ q (h : q.1 ∈ U), mk (f' q) = q.1 := fun q h ↦ by
    simp only [f', dif_pos h, hmk]; exact hsec _
  let e : Trivialization G (Quotient.mk (MulAction.orbitRel G E)) :=
    { toFun := f
      invFun := f'
      source := mk ⁻¹' U
      target := U ×ˢ Set.univ
      map_source' := fun x hx ↦ ⟨hx, trivial⟩
      map_target' := fun q hq ↦ by
        change mk (f' q) ∈ U; rw [hf' q hq.1]; exact hq.1
      left_inv' := fun x (hx : mk x ∈ U) ↦ by
        simp only [f, f', dif_pos hx]; exact inv_smul_eq_iff.2 (ht x hx).symm
      right_inv' := fun q hq ↦ by
        have h1 : mk (f' q) = q.1 := hf' q hq.1
        have h2 : mk (f' q) ∈ U := h1 ▸ hq.1
        refine Prod.ext h1 ?_
        change (if h : mk (f' q) ∈ U then t (f' q) h else 1) = q.2
        rw [dif_pos h2]
        apply huniq (x := f' q)
        rw [ht, show s ⟨mk (f' q), h2⟩ = s ⟨q.1, hq.1⟩ from congrArg s (Subtype.ext h1)]
        simp only [f', dif_pos hq.1, smul_inv_smul]
      open_source := hU.preimage continuous_quotient_mk'
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        refine continuous_quotient_mk'.continuousOn.prodMk ?_
        rw [continuousOn_iff_continuous_domRestrict]
        have : (mk ⁻¹' U).domRestrict (fun x ↦ if h : mk x ∈ U then t x h else 1) =
            fun x ↦ t x.1 x.2 := funext fun x ↦ dif_pos x.2
        rw [this]
        exact hτc.comp (Continuous.subtype_mk (continuous_subtype_val.prodMk (hs.comp
          (Continuous.subtype_mk (continuous_quotient_mk'.comp continuous_subtype_val) _))) _)
      continuousOn_invFun := by
        rw [continuousOn_iff_continuous_domRestrict]
        have : (U ×ˢ Set.univ).domRestrict f' =
            fun q ↦ q.1.2⁻¹ • s ⟨q.1.1, q.2.1⟩ := funext fun q ↦ dif_pos q.2.1
        rw [this]
        exact (continuous_snd.comp continuous_subtype_val).inv.smul (hs.comp
          (Continuous.subtype_mk (continuous_fst.comp continuous_subtype_val) _))
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ ↦ rfl }
  refine ⟨e, hb, ?_⟩
  intro x (hx : mk x ∈ U) g
  have hgx : mk (g⁻¹ • x) ∈ U := (hmk _ x).symm ▸ hx
  change (if h : mk (g⁻¹ • x) ∈ U then t _ h else 1) =
    (if h : mk x ∈ U then t x h else 1) * g
  rw [dif_pos hgx, dif_pos hx]
  apply huniq (x := g⁻¹ • x)
  rw [ht, hs' hgx hx (hmk _ x), mul_smul, smul_inv_smul, ht]

/-- Over a paracompact Hausdorff orbit space a free action with local sections and continuous
translation function has a numerable cover by equivariant trivialisations. -/
theorem IsNumerable.of_paracompactSpace [T2Space (Quotient (MulAction.orbitRel G E))]
    [ParacompactSpace (Quotient (MulAction.orbitRel G E))]
    (free : ∀ (g : G) (x : E), g • x = x → g = 1)
    (sections : ∀ b : Quotient (MulAction.orbitRel G E),
      ∃ U : Set (Quotient (MulAction.orbitRel G E)), IsOpen U ∧ b ∈ U ∧
        ∃ s : U → E, Continuous s ∧ ∀ y, Quotient.mk _ (s y) = y.1)
    (trans : ∃ τ : {p : E × E // Quotient.mk (MulAction.orbitRel G E) p.1 =
      Quotient.mk _ p.2} → G, Continuous τ ∧ ∀ p, τ p • p.1.1 = p.1.2) :
    IsNumerable G E :=
  PartitionOfUnity.exists_isSubordinate isClosed_univ _ (fun e ↦ e.1.open_baseSet) fun b _ ↦ by
    obtain ⟨U, hU, hb, s, hs, hsec⟩ := sections b
    obtain ⟨e, he, heq⟩ := exists_trivialization_of_localSection free trans b U hU hb s hs hsec
    exact Set.mem_iUnion.2 ⟨⟨e, heq⟩, he⟩

end UniversalPrincipalBundle

namespace MulAction

variable (G : Type u) (E : Type v) [Group G] [TopologicalSpace E] [MulAction G E]
  [ContinuousConstSMul G E] [Finite G]

/-- The orbit space of a finite group acting on a Hausdorff space is Hausdorff. -/
theorem t2Space_quotient_of_finite [T2Space E] : T2Space (Quotient (orbitRel G E)) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_quotientMk]
  have : {q : E × E | Quotient.mk (orbitRel G E) q.1 = Quotient.mk _ q.2} =
      ⋃ g : G, {q : E × E | g • q.2 = q.1} := by
    ext q
    simp [Quotient.eq, orbitRel_apply, mem_orbit_iff]
  rw [this]
  exact isClosed_iUnion_of_finite fun g ↦
    isClosed_eq ((continuous_const_smul g).comp continuous_snd) continuous_fst

/-- The orbit space of a finite group acting on a paracompact space is paracompact. -/
theorem paracompactSpace_quotient_of_finite [ParacompactSpace E] :
    ParacompactSpace (Quotient (orbitRel G E)) := by
  let mk : E → Quotient (orbitRel G E) := Quotient.mk _
  have hmk : IsOpenQuotientMap mk := isOpenQuotientMap_quotientMk
  refine ⟨fun α s hs hcov ↦ ?_⟩
  obtain ⟨v, hvo, hvc, hvf, hvs⟩ := precise_refinement (fun a ↦ mk ⁻¹' s a)
    (fun a ↦ (hs a).preimage hmk.continuous) (by rw [← Set.preimage_iUnion, hcov]; rfl)
  refine ⟨α, fun a ↦ mk '' v a, fun a ↦ hmk.isOpenMap _ (hvo a), ?_, fun b ↦ ?_,
    fun a ↦ ⟨a, Set.image_subset_iff.2 (hvs a)⟩⟩
  · rw [← Set.image_iUnion, hvc, Set.image_univ, hmk.surjective.range_eq]
  · obtain ⟨x, rfl⟩ := hmk.surjective b
    choose W hW hWf using fun g : G ↦ hvf (g • x)
    refine ⟨mk '' ⋂ g : G, (g • ·) ⁻¹' W g,
      hmk.isOpenMap.image_mem_nhds (iInter_mem.2 fun g ↦
        (continuous_const_smul g).continuousAt (hW g)), ?_⟩
    refine (Set.finite_iUnion fun g ↦ hWf g).subset ?_
    rintro a ⟨_, ⟨y, hy, rfl⟩, z, hz, hzy⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.1 (orbitRel_apply.1 (Quotient.exact hzy.symm))
    exact Set.mem_iUnion.2 ⟨g, y, hy, hg ▸ Set.mem_iInter.1 hz g⟩

end MulAction
