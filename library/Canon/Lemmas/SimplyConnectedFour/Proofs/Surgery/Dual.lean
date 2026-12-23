import Canon.Lemmas.DecompositionSpace.Collapse
import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Disc

/-!
# Dual families of spheres have homeomorphic surgeries

If two families of sphere tubes in a compact manifold are dual, each core crossing the one with
the same index once and missing the others, then each surgery, divided by the discs left of the
other family, is the manifold divided by the pairs of spheres.  The discs shrink, so the two
surgeries are homeomorphic, by the composite of the exchanges off any neighbourhood of the cores.

## Main results

* `TopManifold.SphereSurgery.exists_homeomorph_of_dual`: dual families.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (CircleModel SphereModel)

noncomputable section

namespace TopManifold.SphereSurgery

private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {ι M Q : Type*} [Finite ι] [TopologicalSpace M] [T2Space M] [TopologicalSpace Q]

/-- One side: the collapse map of a surgery, with its discs. -/
private theorem exists_side {X : Type*} [MetricSpace X] [CompactSpace X] [T1Space Q]
    {T : ι → CircleModel → X} {F G : ι → SphereModel → M} {h : X → M} (E : IsExchange T F h)
    (hG : ∀ i, IsOpenEmbedding (G i)) (hcross : ∀ i, CrossesOnce (F i) (G i))
    (hoff : Pairwise fun i j => Disjoint (F i '' {q | q.2 = 0}) (G j '' {q | q.2 = 0}))
    {π : M → Q} (hπ : Continuous π) (hπs : Surjective π) (c : ι → Q)
    (hc : ∀ i, π ⁻¹' {c i} = F i '' {q | q.2 = 0} ∪ G i '' {q | q.2 = 0})
    (hπinj : ∀ y y', π y = π y' → π y ∉ range c → y = y') :
    ∃ p : X → Q, Continuous p ∧ Surjective p ∧ (∀ x x', p x = p x' → p x ∉ range c → x = x') ∧
      (∀ y ∈ range c, IsShrinkable (p ⁻¹' {y})) ∧ (∀ x ∉ circles T, p x = π (h x)) ∧
      ∀ x ∈ circles T, p x ∈ range c := by
  have hcF : ∀ i, ∀ y ∈ F i '' {q | q.2 = 0}, π y = c i := fun i y hy =>
    (hc i).symm.subset (Or.inl hy)
  have hcG : ∀ i, ∀ y ∈ G i '' {q | q.2 = 0}, π y = c i := fun i y hy =>
    (hc i).symm.subset (Or.inr hy)
  obtain ⟨p, hp, hps, hoffc, honc⟩ := E.exists_collapseMap π hπ c hcF
  have hcirc : ∀ x ∈ circles T, p x ∈ range c := fun x hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact ⟨i, (honc i x hi).symm⟩
  have hcinj : Injective c := fun i j hij => by_contra fun hne => by
    let s : S2 := ⟨EuclideanSpace.single 0 1, by simp⟩
    rcases (hc i).subset (show F j (s, 0) ∈ π ⁻¹' {c i} from
      (hcF j _ ⟨(s, 0), rfl, rfl⟩).trans hij.symm) with hm | hm
    · exact disjoint_left.1 (E.disjoint_spheres hne) hm ⟨(s, 0), rfl, rfl⟩
    · exact disjoint_left.1 (hoff (Ne.symm hne)) ⟨(s, 0), rfl, rfl⟩ hm
  refine ⟨p, hp, hps hπs, fun x x' hxx hx => ?_, ?_, hoffc, hcirc⟩
  · have h1 : x ∉ circles T := fun hc' => hx (hcirc x hc')
    have h2 : x' ∉ circles T := fun hc' => hx (hxx ▸ hcirc x' hc')
    rw [hoffc x h1, hoffc x' h2] at hxx
    rw [hoffc x h1] at hx
    exact E.injOn h1 h2 (hπinj _ _ hxx hx)
  · rintro _ ⟨i, rfl⟩
    have hpre : p ⁻¹' {c i} = T i '' {p | p.1 = 0} ∪
        {x | x ∉ circles T ∧ h x ∈ G i '' {q | q.2 = 0}} := by
      ext x
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · by_cases hc' : x ∈ circles T
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hc'
          exact Or.inl (hcinj ((honc j x hj).symm.trans hx) ▸ hj)
        · have hm : h x ∈ π ⁻¹' {c i} := (hoffc x hc').symm.trans hx
          exact Or.inr ⟨hc', ((hc i).subset hm).resolve_left fun hF =>
            E.apply_notMem hc' (mem_iUnion.2 ⟨i, hF⟩)⟩
      · rcases hx with hx | ⟨hc', hx⟩
        · exact honc i x hx
        · exact (hoffc x hc').trans (hcG i _ hx)
    rw [hpre]
    exact E.isShrinkable_disc i (hG i) (hcross i) (fun j hj => hoff hj)
      (hpre ▸ isClosed_singleton.preimage hp)

/-- **Dual families have homeomorphic surgeries.**  Let `X` and `Y` be obtained from `M` by
exchanging the families `F` and `G` of sphere tubes.  If the core of `F i` crosses that of `G i`
once and the cores with different indices are disjoint, some homeomorphism of `X` onto `Y` is the
composite of the exchanges outside any given neighbourhood `U` of the cores. -/
theorem exists_homeomorph_of_dual {X Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.MetrizableSpace X] [TopologicalSpace Y] [CompactSpace Y] [TopologicalSpace.MetrizableSpace Y] [CompactSpace M]
    {T : ι → CircleModel → X} {T' : ι → CircleModel → Y} {F G : ι → SphereModel → M}
    {h : X → M} {h' : Y → M} (hX : IsExchange T F h) (hY : IsExchange T' G h')
    (hcross : ∀ i, CrossesOnce (F i) (G i)) (hcross' : ∀ i, CrossesOnce (G i) (F i))
    (hoff : Pairwise fun i j => Disjoint (F i '' {q | q.2 = 0}) (G j '' {q | q.2 = 0}))
    {U : Set M} (hU : IsOpen U) (hFU : spheres F ⊆ U) (hGU : spheres G ⊆ U) :
    ∃ f : X ≃ₜ Y, ∀ x, x ∉ circles T → h x ∉ U → f x ∉ circles T' ∧ h' (f x) = h x := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let : MetricSpace Y := TopologicalSpace.metrizableSpaceMetric Y
  have : Fintype ι := Fintype.ofFinite ι
  let K : ι → Set M := fun i => F i '' {q | q.2 = 0} ∪ G i '' {q | q.2 = 0}
  have hKd : ∀ i j, i ≠ j → Disjoint (K i) (K j) := fun i j hij => by
    simp only [K, disjoint_union_left, disjoint_union_right]
    exact ⟨⟨hX.disjoint_spheres hij, (hoff (Ne.symm hij)).symm⟩,
      ⟨hoff hij, hY.disjoint_spheres hij⟩⟩
  have heq : ∀ i j y, y ∈ K i → y ∈ K j → i = j := fun i j y hi hj =>
    by_contra fun hne => disjoint_left.1 (hKd i j hne) hi hj
  let s : Setoid M :=
    { r := fun y y' => y = y' ∨ ∃ i, y ∈ K i ∧ y' ∈ K i
      iseqv := ⟨fun _ => Or.inl rfl, fun h => h.imp Eq.symm fun ⟨i, a, b⟩ => ⟨i, b, a⟩,
        fun {a b c} h1 h2 => by
          rcases h1 with rfl | ⟨i, ha, hb⟩
          · exact h2
          rcases h2 with rfl | ⟨j, hb', hc⟩
          · exact Or.inr ⟨i, ha, hb⟩
          · obtain rfl := heq i j b hb hb'
            exact Or.inr ⟨i, ha, hc⟩⟩ }
  have hKc : ∀ i, IsClosed (K i) := fun i => by
    have : {q : SphereModel | q.2 = 0} = univ ×ˢ ({0} : Set (EuclideanSpace ℝ (Fin 2))) := by
      ext q; simp
    simp only [K, this]
    exact (((isCompact_univ.prod isCompact_singleton).image (hX.sphereTube i).continuous).union
      ((isCompact_univ.prod isCompact_singleton).image (hY.sphereTube i).continuous)).isClosed
  have hs : IsClosed {z : M × M | s z.1 z.2} := by
    have : {z : M × M | s z.1 z.2} = {z | z.1 = z.2} ∪ ⋃ i, K i ×ˢ K i := by
      ext z
      simp only [mem_union, mem_iUnion, mem_prod, mem_ofPred_eq]
      exact Iff.rfl
    rw [this]
    exact (isClosed_eq continuous_fst continuous_snd).union
      (isClosed_iUnion_of_finite fun i => (hKc i).prod (hKc i))
  have := DecompositionSpace.t2Space_quotient hs
  let π : M → Quotient s := Quotient.mk s
  have hne : ∀ i, (K i).Nonempty := fun i =>
    ⟨F i (⟨EuclideanSpace.single 0 1, by simp⟩, 0), Or.inl ⟨_, rfl, rfl⟩⟩
  let c : ι → Quotient s := fun i => π (hne i).some
  have hc : ∀ i, π ⁻¹' {c i} = K i := fun i => by
    ext y
    refine ⟨fun hy => ?_, fun hy => Quotient.sound (Or.inr ⟨i, hy, (hne i).some_mem⟩)⟩
    rcases (Quotient.exact hy : s y (hne i).some) with rfl | ⟨j, hyj, hj⟩
    · exact (hne i).some_mem
    · obtain rfl := heq i j _ (hne i).some_mem hj
      exact hyj
  have hπinj : ∀ y y', π y = π y' → π y ∉ range c → y = y' := fun y y' he hy =>
    (Quotient.exact he : s y y').resolve_right fun ⟨i, hi, _⟩ =>
      hy ⟨i, ((hc i).symm.subset hi).symm⟩
  obtain ⟨p, hp, hps, hinj, hshr, hpoff, -⟩ := exists_side hX (fun i => hY.sphereTube i) hcross
    hoff continuous_quotient_mk' Quotient.mk_surjective c hc hπinj
  obtain ⟨p', hp', hps', hinj', hshr', hpoff', hpon'⟩ := exists_side hY
    (fun i => hX.sphereTube i) hcross' (fun i j hij => (hoff (Ne.symm hij)).symm)
    continuous_quotient_mk' Quotient.mk_surjective c
    (fun i => (hc i).trans (union_comm _ _)) hπinj
  -- the image of `U`
  have hKU : ∀ i, K i ⊆ U := fun i =>
    union_subset ((subset_iUnion (fun i => F i '' {q | q.2 = 0}) i).trans hFU)
      ((subset_iUnion (fun i => G i '' {q | q.2 = 0}) i).trans hGU)
  have hsat : ∀ y y', π y = π y' → y ∈ U → y' ∈ U := fun y y' he hy => by
    rcases (Quotient.exact he : s y y') with rfl | ⟨i, -, hi⟩
    exacts [hy, hKU i hi]
  have hV : IsOpen (π '' U) := by
    rw [← (isQuotientMap_quotient_mk' (s := s)).isOpen_preimage]
    rwa [show Quotient.mk' ⁻¹' (π '' U) = U from
      subset_antisymm (fun y ⟨z, hz, he⟩ => hsat z y he hz) (subset_preimage_image π U)]
  have hcU : range c ⊆ π '' U := range_subset_iff.2 fun i =>
    ⟨_, hKU i (hne i).some_mem, rfl⟩
  obtain ⟨f, hf⟩ := exists_homeomorph_of_common_collapse hp hps hp' hps'
    (S := Finset.univ.image c) (by simpa using hinj) (by simpa using hinj')
    (fun y hy => hshr y (by simpa using hy)) (fun y hy => hshr' y (by simpa using hy)) hV
    (by simpa using hcU)
  refine ⟨f, fun x hx hxU => ?_⟩
  have hpx : p x ∉ π '' U := by
    rw [hpoff x hx]
    exact fun ⟨z, hz, he⟩ => hxU (hsat z _ he hz)
  have hfx := hf x hpx
  have hfc : f x ∉ circles T' := fun hc' => hpx (hcU (hfx ▸ hpon' _ hc'))
  refine ⟨hfc, ?_⟩
  rw [hpoff' _ hfc, hpoff x hx] at hfx
  refine hπinj _ _ hfx fun hr => hpx (hcU ?_)
  rwa [hpoff x hx, ← hfx]

end TopManifold.SphereSurgery
