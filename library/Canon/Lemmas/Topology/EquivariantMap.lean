import Canon.Lemmas.TopManifold.Basic
import Canon.Lemmas.Topology.NumerableBundle
import Canon.Lemmas.Topology.PrincipalBundle
import Canon.Topology.UniversalPrincipalBundle
import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.UnitInterval

/-!
# Equivariant maps of principal bundles

A continuous equivariant map between the total spaces of two principal bundles, and a homotopy of
such maps, descend to the bases, which are the spaces of orbits; the source bundle is the
pull-back of the target bundle along the map of bases.

## Main results

* `TopManifold.IsTopologicalManifold.paracompactSpace`,
  `TopManifold.IsTopologicalManifold.normalSpace`: a manifold is paracompact and normal.
* `IsPrincipalBundle.of_isUniversalPrincipalBundle`, `IsPrincipalBundle.isUniversalPrincipalBundle`:
  a universal principal bundle is a principal bundle, and a principal bundle over a paracompact
  normal base with contractible total space is universal.
* `IsPrincipalBundle.not_exists_continuousMap_smul`: a connected total space has no continuous
  equivariant map to a nontrivial discrete group.
* `IsPrincipalBundle.exists_continuousMap_apply_proj`,
  `IsPrincipalBundle.exists_continuousMap_prod_apply_proj`: an equivariant map, or homotopy,
  between total spaces descends to the bases.
* `IsPrincipalBundle.isEmbedding_prodMk`, `IsPrincipalBundle.range_prodMk`: the source of an
  equivariant map is the pull-back of the target bundle along the map of bases.
* `IsPrincipalBundle.exists_homeomorph_of_apply_proj_eq`: two bundles with equivariant maps over
  one map of bases are isomorphic.
* `UnitAddCircle.isUniversalPrincipalBundle_coe`: the quotient map `ℝ → ℝ / ℤ` is a universal
  principal bundle for the group of the translations of the line by integers, and
  `UnitAddCircle.not_exists_continuousMap_real_smul`: this bundle is not trivial.
-/

open Set Topology Function

namespace TopManifold.IsTopologicalManifold

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- Every point of a manifold has a compact neighbourhood. -/
theorem weaklyLocallyCompactSpace (h : IsTopologicalManifold n M) :
    WeaklyLocallyCompactSpace M := by
  refine ⟨fun x => ?_⟩
  obtain ⟨Φ, hx⟩ := h.exists_halfSpace_chart x
  have hclosed : IsClosed {y : EuclideanSpace ℝ (Fin n) | 0 ≤ y 0} :=
    isClosed_le continuous_const (by fun_prop)
  have : LocallyCompactSpace (EuclideanHalfSpace n) := hclosed.locallyCompactSpace
  obtain ⟨K, hK, hsub, hcomp⟩ :=
    local_compact_nhds (Φ.open_target.mem_nhds (Φ.map_source hx))
  refine ⟨Φ.symm '' K, hcomp.image_of_continuousOn (Φ.continuousOn_symm.mono hsub), ?_⟩
  have h1 : Φ.source ∩ Φ ⁻¹' K ⊆ Φ.symm '' K := by
    rintro y ⟨hy, hyK⟩
    exact ⟨Φ y, hyK, Φ.left_inv hy⟩
  exact Filter.mem_of_superset
    (Filter.inter_mem (Φ.open_source.mem_nhds hx) ((Φ.continuousAt hx).preimage_mem_nhds hK)) h1

/-- A manifold is paracompact. -/
theorem paracompactSpace (h : IsTopologicalManifold n M) : ParacompactSpace M :=
  have := h.secondCountableTopology
  have := h.t2Space
  have := h.weaklyLocallyCompactSpace
  inferInstance

/-- A manifold is normal. -/
theorem normalSpace (h : IsTopologicalManifold n M) : NormalSpace M :=
  have := h.t2Space
  have := h.paracompactSpace
  inferInstance

end TopManifold.IsTopologicalManifold

namespace IsPrincipalBundle

variable {G : Type*} [Group G] [TopologicalSpace G] {E M : Type*} [TopologicalSpace E]
  [TopologicalSpace M] [MulAction G E]

/-- A universal principal bundle is a principal bundle. -/
theorem of_isUniversalPrincipalBundle [IsTopologicalGroup G] {p : E → M}
    (h : IsUniversalPrincipalBundle G p) :
    IsPrincipalBundle G p := by
  obtain ⟨⟨ι, ρ, c, hc⟩, -⟩ := h
  intro m
  obtain ⟨i, hi⟩ := ρ.exists_pos (mem_univ m)
  exact ⟨c i, (hc i).1 (subset_tsupport _ (mem_support.2 hi.ne')), (hc i).2⟩

/-- A principal bundle over a paracompact normal base with contractible total space is a
universal principal bundle. -/
theorem isUniversalPrincipalBundle [IsTopologicalGroup G] [NormalSpace M] [ParacompactSpace M]
    [ContractibleSpace E] {p : E → M} (h : IsPrincipalBundle G p) :
    IsUniversalPrincipalBundle G p := by
  obtain ⟨ρ, c, hc⟩ := h.exists_partitionOfUnity_trivialization
  exact ⟨⟨M, ρ, c, hc⟩, fun _ _ => h.eq_one_of_smul_eq, fun _ _ => h.apply_eq_iff,
    h.isOpenQuotientMap.isQuotientMap, inferInstance⟩

omit [MulAction G E] in
/-- A connected space with an action of a nontrivial discrete group has no continuous map to the
group that carries the action of `g` to left multiplication by `g`: no principal bundle for such
a group with a connected total space is trivial. -/
theorem not_exists_continuousMap_smul [DiscreteTopology G] [Nontrivial G] [PreconnectedSpace E]
    [Nonempty E] [SMul G E] : ¬ ∃ c : C(E, G), ∀ (g : G) (e : E), c (g • e) = g * c e := by
  rintro ⟨c, hc⟩
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  obtain ⟨e⟩ := ‹Nonempty E›
  have h1 : c (g • e) = c e := PreconnectedSpace.constant ‹_› c.continuous
  rw [hc] at h1
  exact hg (mul_eq_right.1 h1)

variable {EG BG : Type*} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG]

/-- A continuous equivariant map between the total spaces of two principal bundles descends to
a continuous map between their bases. -/
theorem exists_continuousMap_apply_proj {p : E → M} {π : EG → BG} (hp : IsPrincipalBundle G p)
    (hπ : IsPrincipalBundle G π) (f : C(E, EG)) (hf : ∀ (g : G) (e : E), f (g • e) = g • f e) :
    ∃ γ : C(M, BG), ∀ e : E, γ (p e) = π (f e) := by
  let pc : C(E, M) := ⟨p, hp.continuous⟩
  have hq : IsQuotientMap pc := hp.isOpenQuotientMap.isQuotientMap
  let k : C(E, BG) := ⟨fun e => π (f e), hπ.continuous.comp f.continuous⟩
  have hfac : FactorsThrough k pc := fun e e' hee' => by
    obtain ⟨g, rfl⟩ := hp.exists_smul_eq hee'
    change π (f e) = π (f (g • e))
    rw [hf, hπ.map_smul]
  exact ⟨hq.lift k hfac, fun e => congrArg (fun ψ : C(E, BG) => ψ e) (hq.lift_comp k hfac)⟩

/-- A homotopy between the total spaces of two principal bundles that is equivariant at every
time descends to a homotopy between their bases. -/
theorem exists_continuousMap_prod_apply_proj {p : E → M} {π : EG → BG}
    (hp : IsPrincipalBundle G p) (hπ : IsPrincipalBundle G π) (F : C(E × unitInterval, EG))
    (hF : ∀ (g : G) (e : E) (s : unitInterval), F (g • e, s) = g • F (e, s)) :
    ∃ H : C(M × unitInterval, BG), ∀ (e : E) (s : unitInterval), H (p e, s) = π (F (e, s)) := by
  let pc : C(E × unitInterval, M × unitInterval) :=
    ⟨Prod.map p id, hp.continuous.prodMap continuous_id⟩
  have hq : IsQuotientMap pc := (hp.isOpenQuotientMap.prodMap IsOpenQuotientMap.id).isQuotientMap
  let k : C(E × unitInterval, BG) := ⟨fun q => π (F q), hπ.continuous.comp F.continuous⟩
  have hfac : FactorsThrough k pc := by
    rintro ⟨e, s⟩ ⟨e', s'⟩ hee'
    obtain ⟨g, rfl⟩ := hp.exists_smul_eq (congrArg Prod.fst hee')
    obtain rfl : s = s' := congrArg Prod.snd hee'
    change π (F (e, s)) = π (F (g • e, s))
    rw [hF, hπ.map_smul]
  exact ⟨hq.lift k hfac, fun e s =>
    congrArg (fun ψ : C(E × unitInterval, BG) => ψ (e, s)) (hq.lift_comp k hfac)⟩

/-- In a local trivialisation of a principal bundle, the group element that carries a point `x`
to a point `y` of the same fibre is `c y⁻¹ * c x`, where `c` is the group coordinate. -/
theorem smul_eq_of_trivialization {π : EG → BG} (t : Bundle.Trivialization G π)
    (ht : ∀ x ∈ t.source, ∀ g : G, g • x ∈ t.source ∧ t (g • x) = ((t x).1, (t x).2 * g⁻¹))
    {x y : EG} (hx : x ∈ t.source) (hy : y ∈ t.source) (hxy : π x = π y) :
    ((t y).2⁻¹ * (t x).2) • x = y := by
  obtain ⟨hgx, heq⟩ := ht x hx ((t y).2⁻¹ * (t x).2)
  refine t.injOn hgx hy ?_
  change t _ = t y
  rw [heq, mul_inv_rev, inv_inv, mul_inv_cancel_left, t.coe_fst hx, hxy, t.mk_proj_snd hy]

/-- A continuous equivariant map `f` from the total space of a principal bundle `p` to the total
space of a principal bundle, taken together with `p`, embeds the total space of `p` in the
product of its base with the target: the source bundle is a pull-back of the target bundle. -/
theorem isEmbedding_prodMk [IsTopologicalGroup G] {p : E → M} {π : EG → BG}
    (hp : IsPrincipalBundle G p) (hπ : IsPrincipalBundle G π) (f : C(E, EG))
    (hf : ∀ (g : G) (e : E), f (g • e) = g • f e) :
    IsEmbedding (fun e : E => (p e, f e)) := by
  have hcs : ContinuousSMul G E := hp.continuousSMul
  have hcont : Continuous (fun e : E => (p e, f e)) := hp.continuous.prodMk f.continuous
  refine ⟨isInducing_iff_nhds.2 fun e₀ => le_antisymm hcont.continuousAt.tendsto.le_comap ?_, ?_⟩
  · obtain ⟨t', hb', ht'⟩ := hp (p e₀)
    obtain ⟨t, hb, ht⟩ := hπ (π (f e₀))
    let s : M → E := fun m => t'.toOpenPartialHomeomorph.symm (m, 1)
    have hps : ∀ m ∈ t'.baseSet, p (s m) = m := fun m hm => t'.proj_symm_apply' hm
    have hsrc : ∀ e : E, p e ∈ t'.baseSet → f e ∈ t.source → f (s (p e)) ∈ t.source := by
      intro e he hfe
      obtain ⟨h, hh⟩ := hp.exists_smul_eq ((hps (p e) he).symm)
      rw [← hh, hf]
      exact (ht (f e) hfe h).1
    have hinv : ∀ e : E, p e ∈ t'.baseSet → f e ∈ t.source →
        ((t (f e)).2⁻¹ * (t (f (s (p e)))).2) • s (p e) = e := by
      intro e he hfe
      obtain ⟨h, hh⟩ := hp.exists_smul_eq (hps (p e) he)
      have h2 : h • f (s (p e)) = f e := by rw [← hf, hh]
      have h5 : π (f (s (p e))) = π (f e) := by rw [← h2, hπ.map_smul]
      have h1 : ((t (f e)).2⁻¹ * (t (f (s (p e)))).2) • f (s (p e)) = f e :=
        smul_eq_of_trivialization t ht (hsrc e he hfe) hfe h5
      have h3 : (t (f e)).2⁻¹ * (t (f (s (p e)))).2 = h := by
        have h4 : (h⁻¹ * ((t (f e)).2⁻¹ * (t (f (s (p e)))).2)) • f (s (p e)) = f (s (p e)) := by
          rw [mul_smul, h1, ← h2, inv_smul_smul]
        exact (inv_mul_eq_one.1 (hπ.eq_one_of_smul_eq h4)).symm
      rw [h3, hh]
    have he₀ : p e₀ ∈ t'.baseSet := hb'
    have hfe₀ : f e₀ ∈ t.source := t.mem_source.2 hb
    have hsc : ContinuousAt (fun q : M × EG => s q.1) (p e₀, f e₀) := by
      have h1 : ContinuousAt s (p e₀) := by
        have h2 : ((p e₀, (1 : G)) : M × G) ∈ t'.target := by
          rw [t'.mem_target]
          exact he₀
        exact ContinuousAt.comp (g := t'.toOpenPartialHomeomorph.symm)
          (f := fun m : M => ((m, (1 : G)) : M × G))
          (t'.toOpenPartialHomeomorph.symm.continuousAt h2)
          (continuousAt_id.prodMk continuousAt_const)
      exact ContinuousAt.comp (g := s) (f := Prod.fst) (x := (p e₀, f e₀)) h1 continuousAt_fst
    have hrc : ContinuousAt
        (fun q : M × EG => ((t q.2).2⁻¹ * (t (f (s q.1))).2) • s q.1) (p e₀, f e₀) := by
      have h1 : ContinuousAt (fun q : M × EG => (t q.2).2) (p e₀, f e₀) :=
        continuousAt_snd.comp (ContinuousAt.comp (g := t) (f := Prod.snd) (x := (p e₀, f e₀))
          (t.continuousAt hfe₀) continuousAt_snd)
      have h3 : ContinuousAt (fun x : E => t (f x)) (s (p e₀)) :=
        ContinuousAt.comp (g := t) (f := f) (t.continuousAt (hsrc e₀ he₀ hfe₀))
          f.continuous.continuousAt
      have h2 : ContinuousAt (fun q : M × EG => (t (f (s q.1))).2) (p e₀, f e₀) :=
        continuousAt_snd.comp (ContinuousAt.comp (g := fun x : E => t (f x))
          (f := fun q : M × EG => s q.1) (x := (p e₀, f e₀)) h3 hsc)
      exact (h1.inv.mul h2).smul hsc
    intro U hU
    rw [Filter.mem_comap]
    have hW : {q : M × EG | q.1 ∈ t'.baseSet ∧ q.2 ∈ t.source} ∈ 𝓝 (p e₀, f e₀) :=
      ((t'.open_baseSet.preimage continuous_fst).inter
        (t.open_source.preimage continuous_snd)).mem_nhds ⟨he₀, hfe₀⟩
    have hU' : U ∈ 𝓝 (((t (f e₀)).2⁻¹ * (t (f (s (p e₀)))).2) • s (p e₀)) := by
      rw [hinv e₀ he₀ hfe₀]
      exact hU
    refine ⟨_, Filter.inter_mem (hrc.preimage_mem_nhds hU') hW, ?_⟩
    rintro e ⟨heU, he, hfe⟩
    have h1 : ((t (f e)).2⁻¹ * (t (f (s (p e)))).2) • s (p e) ∈ U := heU
    rwa [hinv e he hfe] at h1
  · intro e e' hee'
    obtain ⟨g, rfl⟩ := hp.exists_smul_eq (congrArg Prod.fst hee')
    have h1 : f e = g • f e := by
      rw [← hf]
      exact congrArg Prod.snd hee'
    rw [hπ.eq_one_of_smul_eq h1.symm, one_smul]

/-- The image of the total space of a principal bundle `p` under `e ↦ (p e, f e)`, for an
equivariant map `f` to the total space of a principal bundle `π` with map of bases `γ`, is the
fibre product of `γ` and `π`. -/
theorem range_prodMk {p : E → M} {π : EG → BG} (hp : IsPrincipalBundle G p)
    (hπ : IsPrincipalBundle G π) {f : E → EG} (hf : ∀ (g : G) (e : E), f (g • e) = g • f e)
    {γ : M → BG} (hγ : ∀ e : E, π (f e) = γ (p e)) :
    range (fun e : E => (p e, f e)) = {q : M × EG | γ q.1 = π q.2} := by
  ext ⟨m, x⟩
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact (hγ e).symm
  · intro hq
    obtain ⟨e, rfl⟩ := hp.surjective m
    obtain ⟨g, rfl⟩ := hπ.exists_smul_eq ((hγ e).trans hq)
    exact ⟨g • e, Prod.ext (hp.map_smul g e) (hf g e)⟩

/-- Two principal bundles over one base with equivariant maps to the total space of a principal
bundle that have the same map of bases are isomorphic, by an isomorphism that commutes with the
two maps. -/
theorem exists_homeomorph_of_apply_proj_eq [IsTopologicalGroup G] {E' : Type*}
    [TopologicalSpace E'] [MulAction G E'] {p : E → M} {p' : E' → M} {π : EG → BG}
    (hp : IsPrincipalBundle G p) (hp' : IsPrincipalBundle G p') (hπ : IsPrincipalBundle G π)
    (f : C(E, EG)) (f' : C(E', EG)) (hf : ∀ (g : G) (e : E), f (g • e) = g • f e)
    (hf' : ∀ (g : G) (e : E'), f' (g • e) = g • f' e) {γ : M → BG}
    (hγ : ∀ e : E, π (f e) = γ (p e)) (hγ' : ∀ e : E', π (f' e) = γ (p' e)) :
    ∃ Φ : E ≃ₜ E', (∀ e : E, p' (Φ e) = p e) ∧ (∀ e : E, f' (Φ e) = f e) ∧
      ∀ (g : G) (e : E), Φ (g • e) = g • Φ e := by
  have hφ := hp.isEmbedding_prodMk hπ f hf
  have hφ' := hp'.isEmbedding_prodMk hπ f' hf'
  have hR : range (fun e : E => (p e, f e)) = range (fun e : E' => (p' e, f' e)) := by
    rw [hp.range_prodMk hπ hf hγ, hp'.range_prodMk hπ hf' hγ']
  let Φ : E ≃ₜ E' :=
    (hφ.toHomeomorph.trans (Homeomorph.setCongr hR)).trans hφ'.toHomeomorph.symm
  have hΦ : ∀ e : E, (p' (Φ e), f' (Φ e)) = (p e, f e) := by
    intro e
    have h1 : hφ'.toHomeomorph (Φ e) = (Homeomorph.setCongr hR) (hφ.toHomeomorph e) :=
      hφ'.toHomeomorph.apply_symm_apply _
    exact congrArg Subtype.val h1
  refine ⟨Φ, fun e => congrArg Prod.fst (hΦ e), fun e => congrArg Prod.snd (hΦ e),
    fun g e => hφ'.injective ?_⟩
  change (p' (Φ (g • e)), f' (Φ (g • e))) = (p' (g • Φ e), f' (g • Φ e))
  rw [hΦ, hp'.map_smul, hf', hp.map_smul, hf]
  exact Prod.ext (congrArg Prod.fst (hΦ e)).symm (congrArg (g • ·) (congrArg Prod.snd (hΦ e)).symm)

/-- A group with continuous inversion, acting on itself by left multiplication, is a principal
bundle over a space with one point. -/
theorem const_of_subsingleton (G : Type*) [Group G] [TopologicalSpace G] [ContinuousInv G]
    (X : Type*) [TopologicalSpace X] [Subsingleton X] (x : X) :
    IsPrincipalBundle G (fun _ : G => x) :=
  letI : Unique X := ⟨⟨x⟩, fun y => Subsingleton.elim y x⟩
  IsPrincipalBundle.of_homeomorph (Homeomorph.uniqueProd X G).symm fun _ _ => rfl

end IsPrincipalBundle

namespace UnitAddCircle

/-- The quotient map `ℝ → ℝ / ℤ` of the line onto the circle is a principal bundle for the
group of the translations by integers. -/
theorem isPrincipalBundle_coe :
    IsPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
  ((AddCircle.isAddQuotientCoveringMap_coe (1 : ℝ)).toMultiplicative _).isPrincipalBundle

/-- The group of the translations of the line by integers is not trivial. -/
theorem nontrivial_zmultiples : Nontrivial (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) :=
  ⟨⟨Multiplicative.ofAdd ⟨1, AddSubgroup.mem_zmultiples 1⟩, 1, fun h =>
    one_ne_zero (α := ℝ) (congrArg (fun g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ)) =>
      ((Multiplicative.toAdd g : AddSubgroup.zmultiples (1 : ℝ)) : ℝ)) h)⟩⟩

/-- The line has no continuous map to the group of its translations by integers that carries
the translation by `g` to left multiplication by `g`: the bundle `ℝ → ℝ / ℤ` is not trivial. -/
theorem not_exists_continuousMap_real_smul :
    ¬ ∃ c : C(ℝ, Multiplicative (AddSubgroup.zmultiples (1 : ℝ))),
      ∀ (g : Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) (x : ℝ), c (g • x) = g * c x :=
  have := nontrivial_zmultiples
  IsPrincipalBundle.not_exists_continuousMap_smul

/-- The quotient map `ℝ → ℝ / ℤ` is a universal principal bundle for the group of the
translations of the line by integers: the circle is a classifying space of the group of the
integers. -/
theorem isUniversalPrincipalBundle_coe :
    IsUniversalPrincipalBundle (Multiplicative (AddSubgroup.zmultiples (1 : ℝ)))
      ((↑) : ℝ → UnitAddCircle) :=
  isPrincipalBundle_coe.isUniversalPrincipalBundle

end UnitAddCircle
