import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingGluing
import Canon.Other.Proofs.Manifold.DehnFilling
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Separation.Basic

/-!
# Existence of Dehn fillings

A compact space with an embedded torus has a filling along every slope `p μ + q λ`, got by gluing
a solid torus by a linear homeomorphism of the torus.

## Main results

* `Canon.exists_isDehnFilling`
-/

noncomputable section

open Set Topology

namespace Canon

open SolidTorus

/-- The image of a compact Hausdorff space under a closed map is Hausdorff. -/
private theorem t2Space_of_isClosedMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace X] [T2Space X] {f : X → Y} (hf : Continuous f) (hc : IsClosedMap f)
    (hs : Function.Surjective f) : T2Space Y := by
  have hcl : ∀ y, IsClosed ({y} : Set Y) := fun y => by
    obtain ⟨x, rfl⟩ := hs y
    simpa using hc _ (isClosed_singleton (x := x))
  refine ⟨fun a b hab => ?_⟩
  obtain ⟨U, V, hU, hV, haU, hbV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
    ((hcl a).preimage hf).isCompact ((hcl b).preimage hf).isCompact
    ((disjoint_singleton.2 hab).preimage f)
  refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hc _ hU.isClosed_compl).isOpen_compl,
    (hc _ hV.isClosed_compl).isOpen_compl, fun ⟨x, hx, e⟩ => hx (haU e),
    fun ⟨x, hx, e⟩ => hx (hbV e), disjoint_left.2 fun y hyU hyV => ?_⟩
  obtain ⟨x, rfl⟩ := hs y
  exact disjoint_left.1 hUV (by_contra fun h => hyU ⟨x, h, rfl⟩)
    (by_contra fun h => hyV ⟨x, h, rfl⟩)

/-- A compact Hausdorff space with finitely many disjointly embedded tori has a filling along
every family of slopes; the filling is a quotient of the space and the solid tori. -/
theorem exists_isDehnFilling_family {ι : Type} [Finite ι] {M : Type} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] {e : ι → Torus → M}
    (he : IsEmbedding fun x : (_ : ι) × Torus => e x.1 x.2) {p q : ι → ℤ}
    (hpq : ∀ i, IsCoprime (p i) (q i)) :
    ∃ (N : Type) (_ : TopologicalSpace N), T2Space N ∧
      (LocallyPathConnectedSpace M → LocallyPathConnectedSpace N) ∧
      IsDehnFilling e (fun i => Slope.ofCoprime (p i) (q i) (hpq i)) N := by
  choose α β hαβ using fun i => (hpq i : ∃ a b, a * p i + b * q i = 1)
  let φ : ι → Torus ≃ₜ Torus := fun i => linearGluing (p i) (q i) (α i) (β i) (hαβ i)
  let glue : (_ : ι) × Torus → M ⊕ (_ : ι) × SolidTorus := fun x => Sum.inr ⟨x.1, boundaryMap x.2⟩
  let base : (_ : ι) × Torus → M ⊕ (_ : ι) × SolidTorus := fun x => Sum.inl (e x.1 (φ x.1 x.2))
  have hinj : Function.Injective glue := by
    rintro ⟨i, t⟩ ⟨i', t'⟩ h
    have h1 := Sum.inr.inj h
    obtain rfl : i = i' := congrArg Sigma.fst h1
    exact congrArg (Sigma.mk i) (boundaryMap_injective (eq_of_heq (Sigma.mk.inj_iff.1 h1).2))
  have hbase' : Function.Injective base := by
    rintro ⟨i, t⟩ ⟨i', t'⟩ h
    have h1 := he.injective (a₁ := ⟨i, φ i t⟩) (a₂ := ⟨i', φ i' t'⟩) (Sum.inl.inj h)
    obtain rfl : i = i' := congrArg Sigma.fst h1
    exact congrArg (Sigma.mk i) ((φ i).injective (eq_of_heq (Sigma.mk.inj_iff.1 h1).2))
  let rep : M ⊕ (_ : ι) × SolidTorus → M ⊕ (_ : ι) × SolidTorus := Function.extend glue base id
  have repg : ∀ t, rep (glue t) = base t := fun t => hinj.extend_apply _ _ t
  have repi : ∀ x, x ∉ range glue → rep x = x := fun x hx =>
    Function.extend_apply' _ _ _ fun ⟨t, ht⟩ => hx ⟨t, ht⟩
  have repl : ∀ a, rep (Sum.inl a) = Sum.inl a := fun a => repi _ fun ⟨t, ht⟩ => Sum.inr_ne_inl ht
  have hbase : ∀ t, rep (base t) = base t := fun t => repl _
  have hrel : ∀ x y, rep x = rep y ↔
      x = y ∨ (∃ t, x = glue t ∧ y = base t) ∨ ∃ t, y = glue t ∧ x = base t := by
    intro x y
    constructor
    · intro h
      by_cases hx : x ∈ range glue <;> by_cases hy : y ∈ range glue
      · obtain ⟨t, rfl⟩ := hx
        obtain ⟨t', rfl⟩ := hy
        rw [repg, repg] at h
        exact .inl (congrArg glue (hbase' h))
      · obtain ⟨t, rfl⟩ := hx
        rw [repg, repi y hy] at h
        exact .inr (.inl ⟨t, rfl, h.symm⟩)
      · obtain ⟨t, rfl⟩ := hy
        rw [repg, repi x hx] at h
        exact .inr (.inr ⟨t, rfl, h⟩)
      · rw [repi x hx, repi y hy] at h
        exact .inl h
    · rintro (rfl | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩)
      exacts [rfl, (repg t).trans (hbase t).symm, (hbase t).trans (repg t).symm]
  let S : Setoid (M ⊕ (_ : ι) × SolidTorus) := Setoid.ker rep
  let π : M ⊕ (_ : ι) × SolidTorus → Quotient S := Quotient.mk S
  have hπc : Continuous π := continuous_quotient_mk'
  have hπeq : ∀ {x y}, π x = π y ↔ rep x = rep y := fun {x y} => Quotient.eq (r := S)
  have hπclosed : IsClosedMap π := by
    intro C hC
    rw [← (isQuotientMap_quotient_mk' (s := S)).isClosed_preimage]
    show IsClosed (π ⁻¹' (π '' C))
    have cg : Continuous glue := continuous_sigma fun i =>
      continuous_inr.comp (continuous_sigmaMk.comp continuous_boundaryMap)
    have cb : Continuous base := continuous_sigma fun i => continuous_inl.comp
      (he.continuous.comp (continuous_sigmaMk.comp (φ i).continuous))
    have heq : π ⁻¹' (π '' C) = C ∪ base '' (glue ⁻¹' C) ∪ glue '' (base ⁻¹' C) := by
      ext x
      simp only [mem_preimage, mem_image, mem_union, hπeq]
      constructor
      · rintro ⟨y, hy, h⟩
        rcases (hrel y x).1 h with rfl | ⟨t, rfl, rfl⟩ | ⟨t, rfl, rfl⟩
        exacts [.inl (.inl hy), .inl (.inr ⟨t, hy, rfl⟩), .inr ⟨t, hy, rfl⟩]
      · rintro ((hx | ⟨t, ht, rfl⟩) | ⟨t, ht, rfl⟩)
        exacts [⟨x, hx, rfl⟩, ⟨_, ht, (repg t).trans (hbase t).symm⟩,
          ⟨_, ht, (hbase t).trans (repg t).symm⟩]
    rw [heq]
    exact (hC.union ((hC.preimage cg).isCompact.image cb).isClosed).union
      ((hC.preimage cb).isCompact.image cg).isClosed
  have : T2Space (Quotient S) := t2Space_of_isClosedMap hπc hπclosed Quotient.mk_surjective
  have : LocallyPathConnectedSpace ClosedDisc :=
    (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  have : LocallyPathConnectedSpace Circle :=
    Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective |>.locallyPathConnectedSpace
  refine ⟨Quotient S, inferInstance, inferInstance,
    fun _ => (isQuotientMap_quotient_mk' (s := S)).locallyPathConnectedSpace, π ∘ Sum.inl,
    fun i x => π (Sum.inr ⟨i, x⟩), ?_⟩
  have hcj : Continuous (π ∘ Sum.inl) := hπc.comp continuous_inl
  have hch : ∀ i, Continuous fun x => π (Sum.inr ⟨i, x⟩) := fun i =>
    hπc.comp (continuous_inr.comp continuous_sigmaMk)
  have hij : Function.Injective (π ∘ Sum.inl : M → _) := fun a b h => by
    have := hπeq.1 h
    rw [repl, repl] at this
    exact Sum.inl.inj this
  have hih : ∀ i k x y, π (Sum.inr ⟨i, x⟩) = π (Sum.inr ⟨k, y⟩) → i = k ∧ x = y := by
    intro i k x y h
    rcases (hrel _ _).1 (hπeq.1 h) with h | ⟨t, -, h⟩ | ⟨t, -, h⟩
    · have h1 := Sum.inr.inj h
      obtain rfl : i = k := congrArg Sigma.fst h1
      exact ⟨rfl, eq_of_heq (Sigma.mk.inj_iff.1 h1).2⟩
    exacts [absurd h Sum.inr_ne_inl, absurd h Sum.inr_ne_inl]
  have hmeet : ∀ a i x, π (Sum.inl a) = π (Sum.inr ⟨i, x⟩) ↔
      ∃ t, x = boundaryMap t ∧ a = e i (φ i t) := by
    intro a i x
    rw [hπeq, hrel]
    constructor
    · rintro (h | ⟨t, h, -⟩ | ⟨⟨k, t⟩, h, h'⟩)
      · exact absurd h Sum.inl_ne_inr
      · exact absurd h Sum.inl_ne_inr
      · have h1 := Sum.inr.inj h
        obtain rfl : i = k := congrArg Sigma.fst h1
        exact ⟨t, eq_of_heq (Sigma.mk.inj_iff.1 h1).2, Sum.inl.inj h'⟩
    · rintro ⟨t, rfl, rfl⟩
      exact .inr (.inr ⟨⟨i, t⟩, rfl, rfl⟩)
  refine
    { isEmbedding := fun i => he.comp IsEmbedding.sigmaMk
      isClosedEmbedding := hcj.isClosedEmbedding hij
      isClosedEmbedding_solidTorus := fun i =>
        (hch i).isClosedEmbedding fun x y h => (hih i i x y h).2
      disjoint := fun i k hik => disjoint_left.2 ?_
      union_eq_univ := ?_
      inter_eq := fun i => ?_
      image_torus := fun i => ?_
      meridian_slope := fun i => ?_ }
  · rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    exact hik (hih i k x y hy.symm).1
  · refine eq_univ_of_forall fun z => ?_
    obtain ⟨a | ⟨i, x⟩, rfl⟩ := Quotient.mk_surjective z
    exacts [.inl ⟨a, rfl⟩, .inr (mem_iUnion.2 ⟨i, x, rfl⟩)]
  · ext z
    constructor
    · rintro ⟨⟨a, rfl⟩, x, hx⟩
      obtain ⟨t, rfl, -⟩ := (hmeet a i x).1 hx.symm
      exact ⟨_, mem_range_self t, hx⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨⟨_, (hmeet _ _ _).2 ⟨t, rfl, rfl⟩⟩, mem_range_self _⟩
  · ext z
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, mem_range_self ((φ i).symm t),
        ((hmeet _ _ _).2 ⟨(φ i).symm t, rfl, by rw [(φ i).apply_symm_apply]⟩).symm⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨_, mem_range_self (φ i t), (hmeet _ _ _).2 ⟨t, rfl, rfl⟩⟩
  · convert isRepresentedBy_linearGluing (hαβ i) (hpq i) using 1
    ext x
    constructor
    · rintro ⟨u, hu, hux⟩
      obtain ⟨t, ht, hx⟩ := (hmeet (e i x) i (boundaryMap u)).1 hux.symm
      exact ⟨t, boundaryMap_injective ht ▸ hu, ((he.comp IsEmbedding.sigmaMk).injective hx).symm⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, ((hmeet _ _ _).2 ⟨t, rfl, rfl⟩).symm⟩

/-- A compact Hausdorff space with an embedded torus has a filling along every slope. -/
theorem exists_isDehnFilling {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [LocallyPathConnectedSpace M] {e : Torus → M} (he : IsEmbedding e) {p q : ℤ}
    (hpq : IsCoprime p q) :
    ∃ (N : Type) (_ : TopologicalSpace N), T2Space N ∧ LocallyPathConnectedSpace N ∧
      IsDehnFilling (fun _ : Unit => e) (fun _ => Slope.ofCoprime p q hpq) N := by
  obtain ⟨N, i, hT, hL, hN⟩ := exists_isDehnFilling_family (ι := Unit) (e := fun _ => e)
    (Continuous.isClosedEmbedding (continuous_sigma fun _ => he.continuous)
      fun ⟨_, _⟩ ⟨_, _⟩ h => congrArg (Sigma.mk ()) (he.injective h)).isEmbedding fun _ => hpq
  exact ⟨N, i, hT, hL ‹_›, hN⟩

end Canon

end
