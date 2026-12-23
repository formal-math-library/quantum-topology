/-
The automorphisms of a curve with two nodes and those of the curves cut at them.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.GluedParts
import Canon.Lemmas.StableMappingClass.Moduli.Maps.DisjointUnion
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Counting automorphisms at a curve glued in two ways

The automorphisms of curves glued make the automorphisms of the glued curve fixing the joined
branches.  So for a curve glued at a node `a`, at a node `b`, and at both, the orders satisfy
`|Aut C| |Aut Z| = |Aut X| |Aut P|` as soon as every automorphism of `C` moves the branches at
`a` as one fixing those at `b` does, which holds at a point met once.

## Main definitions

* `StableMappingClass.Moduli.gluedPairs`: the nodes of the glued curve made by the joins.

## Main results

* `IsGluingVia.exists_mem_join`, `IsGluingVia.exists_range_map`: where pieces go.
* `IsGluingVia.exists_pieceIso`, `IsGluingVia.exists_automorphism_of_pieceIso`: restriction and
  extension of automorphisms.
* `IsGluingVia.prod_natCard_automorphisms`: the automorphisms of the pieces.
* `natCard_automorphisms_mul_eq`: the count.
-/

open Set Function Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {ι κ : Type} {gs ns : ι → ℕ} {gs' ns' : κ → ℕ} {C : StableNodalCurve g n}
  {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}
  {Ds : ∀ w, StableNodalCurve (gs' w) (ns' w)} {joins' : Set (Sym2 (Σ w, Fin (ns' w)))}
  {leg' : Fin n → Σ w, Fin (ns' w)} {j : ∀ w, (Ds w).carrier → C.carrier}

/-- The pairs of branches of the glued curve made by the joins. -/
def gluedPairs (Cs : ∀ v, StableNodalCurve (gs v) (ns v)) (joins : Set (Sym2 (Σ v, Fin (ns v))))
    (i : ∀ v, (Cs v).carrier → C.carrier) : Set (Sym2 C.carrier) :=
  Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) '' joins

/-- An automorphism is continuous. -/
theorem continuous_of_mem_automorphisms {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C) :
    Continuous σ := by
  obtain ⟨e, -, rfl⟩ := hσ
  exact e.mdifferentiable_toFun.continuous

/-- An automorphism permutes the node pairs. -/
theorem map_mem_nodePairs {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    {z : Sym2 C.carrier} (hz : z ∈ C.nodePairs) : Sym2.map σ z ∈ C.nodePairs := by
  obtain ⟨e, he, rfl⟩ := hσ
  exact he.1 ▸ mem_image_of_mem _ hz

/-- **Two nodes which are not exchanged are kept.** -/
theorem map_eq_self_of_ne {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    {za zb : Sym2 C.carrier} (hC : C.nodePairs = {za, zb}) (hne : Sym2.map σ za ≠ zb) :
    Sym2.map σ za = za ∧ Sym2.map σ zb = zb := by
  have ha := map_mem_nodePairs hσ (show za ∈ C.nodePairs by simp [hC])
  have hb := map_mem_nodePairs hσ (show zb ∈ C.nodePairs by simp [hC])
  simp only [hC, mem_insert_iff, mem_singleton_iff] at ha hb
  refine ⟨ha.resolve_right hne, hb.elim (fun h => ?_) id⟩
  have := Sym2.map.injective σ.injective (h.trans (ha.resolve_right hne).symm)
  rw [this, ha.resolve_right hne]

namespace IsGluingVia

/-- The glued pairs are nodes. -/
theorem gluedPairs_subset (hG : IsGluingVia C Cs joins leg i) :
    gluedPairs Cs joins i ⊆ C.nodePairs :=
  hG.nodePairs_eq ▸ subset_union_right

/-- A node of a piece is not one made by a join. -/
theorem map_notMem_gluedPairs (hG : IsGluingVia C Cs joins leg i) {v : ι}
    {z : Sym2 (Cs v).carrier} (hz : z ∈ (Cs v).nodePairs) :
    Sym2.map (i v) z ∉ gluedPairs Cs joins i := by
  rintro ⟨z₀, -, he⟩
  obtain ⟨x, hx⟩ : ∃ x, x ∈ z := ⟨_, z.out_fst_mem⟩
  have hm : i v x ∈ Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) z₀ :=
    he ▸ Sym2.mem_map.2 ⟨x, hx, rfl⟩
  obtain ⟨⟨w, a⟩, -, ha⟩ := Sym2.mem_map.1 hm
  obtain rfl := hG.eq_of_apply_eq ha
  obtain rfl := (hG.isOpenEmbedding w).injective ha
  exact mark_notMem_branchSet (Cs w) a (mem_branchSet_iff.2 ⟨z, hz, hx⟩)

/-- **A gluing followed by an automorphism is a gluing.** -/
theorem comp_automorphism (hG : IsGluingVia C Cs joins leg i) {σ : Equiv.Perm C.carrier}
    (hσ : σ ∈ automorphisms C) : IsGluingVia C Cs joins leg fun v => σ ∘ i v := by
  obtain ⟨e, he, rfl⟩ := hσ
  refine ⟨hG.covers, fun v => e.mdifferentiable_toFun.comp (hG.mdifferentiable v),
    fun v => (biholHomeomorph e).isOpenEmbedding.comp (hG.isOpenEmbedding v),
    e.toEquiv.bijective.comp hG.bijective, ?_, fun k => ?_⟩
  · refine he.1.symm.trans ?_
    rw [hG.nodePairs_eq, image_union, image_iUnion]
    simp only [← image_comp, comp_def, Sym2.map_map]
  · rw [he.2 k, hG.mark_eq]
    rfl

/-- A node is made by a join or is a node of a piece. -/
theorem mem_gluedPairs_or (hG : IsGluingVia C Cs joins leg i) {z : Sym2 C.carrier}
    (hz : z ∈ C.nodePairs) :
    z ∈ gluedPairs Cs joins i ∨ ∃ v, ∃ y ∈ (Cs v).nodePairs, Sym2.map (i v) y = z := by
  rw [hG.nodePairs_eq] at hz
  rcases hz with hz | hz
  · obtain ⟨v, y, hy, he⟩ := mem_iUnion.1 hz
    exact Or.inr ⟨v, y, hy, he⟩
  · exact Or.inl hz

/-- The pairs made by a gluing followed by a map. -/
theorem gluedPairs_comp (σ : C.carrier → C.carrier) :
    gluedPairs Cs joins (fun v => σ ∘ i v) = Sym2.map σ '' gluedPairs Cs joins i := by
  rw [gluedPairs, gluedPairs, ← image_comp]
  simp only [comp_def, Sym2.map_map]

/-- The joins make as many nodes. -/
theorem ncard_gluedPairs (hG : IsGluingVia C Cs joins leg i) :
    (gluedPairs Cs joins i).ncard = joins.ncard :=
  ncard_image_of_injective _
    (Sym2.map.injective (hG.bijective.1.comp (injective_markOf Cs)))

/-- **Every piece has a joined mark**, as the glued curve is connected. -/
theorem exists_mem_join (hG : IsGluingVia C Cs joins leg i) (hne : joins.Nonempty) (v : ι) :
    ∃ z ∈ joins, ∃ p ∈ z, p.1 = v := by
  by_contra! hno
  obtain ⟨x₀⟩ : Nonempty (Cs v).carrier := by
    have := (Cs v).connected
    obtain ⟨q⟩ := (inferInstance : Nonempty (Cs v).Glued)
    exact ⟨q.out⟩
  have huniv := eq_univ_of_nodePairs_subset C
    (isClopen_range_of_partition hG.isOpenEmbedding hG.bijective v) ⟨_, x₀, rfl⟩
    fun z hz x hx ⟨a, ha⟩ y hy => ?_
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨a, ha⟩ := eq_univ_iff_forall.1 huniv (i z.out.1.1 ((Cs z.out.1.1).mark z.out.1.2))
    exact hno z hz _ z.out_fst_mem (hG.eq_of_apply_eq ha).symm
  rcases hG.mem_gluedPairs_or hz with ⟨z₀, hz₀, rfl⟩ | ⟨u, y₀, -, rfl⟩
  · obtain ⟨p, hp, hpx⟩ := Sym2.mem_map.1 hx
    exact absurd (hG.eq_of_apply_eq (hpx.trans ha.symm)) (hno z₀ hz₀ p hp)
  · obtain ⟨b, -, hb⟩ := Sym2.mem_map.1 hx
    obtain ⟨c, -, rfl⟩ := Sym2.mem_map.1 hy
    obtain rfl := hG.eq_of_apply_eq (hb.trans ha.symm)
    exact mem_range_self c

/-- **An automorphism carries each piece into one piece** of a second gluing, if every node
joined there comes from a node joined here. -/
theorem exists_range_map (hG : IsGluingVia C Cs joins leg i) (hH : IsGluingVia C Ds joins' leg' j)
    {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    (h : gluedPairs Ds joins' j ⊆ Sym2.map σ '' gluedPairs Cs joins i) (v : ι) :
    ∃ w, ∀ x, σ (i v x) ∈ range (j w) := by
  obtain ⟨x₀⟩ : Nonempty (Cs v).carrier := by
    have := (Cs v).connected
    obtain ⟨q⟩ := (inferInstance : Nonempty (Cs v).Glued)
    exact ⟨q.out⟩
  obtain ⟨⟨w, y₀⟩, hy₀⟩ := hH.bijective.2 (σ (i v x₀))
  refine ⟨w, eq_univ_iff_forall.1 (eq_univ_of_nodePairs_subset (Cs v)
    ((isClopen_range_of_partition hH.isOpenEmbedding hH.bijective w).preimage
      ((continuous_of_mem_automorphisms hσ).comp (hG.isOpenEmbedding v).continuous))
    ⟨x₀, y₀, hy₀⟩ fun z hz x hx hxw y hy => ?_)⟩
  have hmem : Sym2.map (i v) z ∈ C.nodePairs := by
    rw [hG.nodePairs_eq]
    exact Or.inl (mem_iUnion.2 ⟨v, z, hz, rfl⟩)
  have hside : ∀ {x}, x ∈ z → σ (i v x) ∈ Sym2.map σ (Sym2.map (i v) z) := fun hx =>
    Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨_, hx, rfl⟩, rfl⟩
  rcases hH.mem_gluedPairs_or (map_mem_nodePairs hσ hmem) with hj | ⟨u, y', -, hy'⟩
  · obtain ⟨z₀, hz₀, he⟩ := h hj
    exact absurd (Sym2.map.injective σ.injective he ▸ hz₀) (hG.map_notMem_gluedPairs hz)
  · obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 (hy' ▸ hside hx)
    obtain ⟨b, -, hb⟩ := Sym2.mem_map.1 (hy' ▸ hside hy)
    obtain ⟨c, hc⟩ := hxw
    obtain rfl := hH.eq_of_apply_eq (ha.trans hc.symm)
    exact ⟨b, hb⟩

variable {Cs' : ∀ v, StableNodalCurve (gs v) (ns v)} {i' : ∀ v, (Cs' v).carrier → C.carrier}

/-- A map over an automorphism carrying joined marks to joined marks carries nodes to nodes. -/
private theorem map_image_nodePairs_subset (hG : IsGluingVia C Cs joins leg i)
    (hG' : IsGluingVia C Cs' joins leg i') {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    (h : gluedPairs Cs' joins i' ⊆ Sym2.map σ '' gluedPairs Cs joins i) {v : ι}
    {f : (Cs v).carrier → (Cs' v).carrier} (hf : ∀ x, i' v (f x) = σ (i v x)) :
    Sym2.map f '' (Cs v).nodePairs ⊆ (Cs' v).nodePairs := by
  rintro _ ⟨z, hz, rfl⟩
  have hmem : Sym2.map (i v) z ∈ C.nodePairs := by
    rw [hG.nodePairs_eq]
    exact Or.inl (mem_iUnion.2 ⟨v, z, hz, rfl⟩)
  have hfz : Sym2.map (i' v) (Sym2.map f z) = Sym2.map σ (Sym2.map (i v) z) := by
    simp only [Sym2.map_map, comp_def, hf]
  rcases hG'.mem_gluedPairs_or (map_mem_nodePairs hσ hmem) with hj | ⟨u, y, hy, hy'⟩
  · obtain ⟨z₀, hz₀, he⟩ := h hj
    exact absurd (Sym2.map.injective σ.injective he ▸ hz₀) (hG.map_notMem_gluedPairs hz)
  · rw [← hfz] at hy'
    have hm : i' v (f z.out.1) ∈ Sym2.map (i' u) y :=
      hy' ▸ Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨_, z.out_fst_mem, rfl⟩, rfl⟩
    obtain ⟨a, -, ha⟩ := Sym2.mem_map.1 hm
    obtain rfl := hG'.eq_of_apply_eq ha
    rwa [← Sym2.map.injective (hG'.isOpenEmbedding u).injective hy']

/-- **An automorphism carrying the joined marks of one gluing to those of another restricts to
isomorphisms of the pieces.** -/
theorem exists_pieceIso (hG : IsGluingVia C Cs joins leg i)
    (hG' : IsGluingVia C Cs' joins leg i') (hne : ∀ v, ∃ z ∈ joins, ∃ p ∈ z, p.1 = v)
    {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    (hpt : ∀ z ∈ joins, ∀ p ∈ z,
      σ (i p.1 ((Cs p.1).mark p.2)) = i' p.1 ((Cs' p.1).mark p.2)) (v : ι) :
    ∃ φ : RiemannSurface.Biholomorph (Cs v).carrier (Cs' v).carrier,
      IsNodalIso (Cs v) (Cs' v) φ ∧ ∀ x, σ (i v x) = i' v (φ.toEquiv x) := by
  have hsymm : σ.symm ∈ automorphisms C := (automorphisms C).inv_mem hσ
  have hmap : ∀ z ∈ joins, Sym2.map (fun p : Σ v, Fin (ns v) => i' p.1 ((Cs' p.1).mark p.2)) z =
      Sym2.map σ (Sym2.map (fun p : Σ v, Fin (ns v) => i p.1 ((Cs p.1).mark p.2)) z) :=
    fun z hz => by
      rw [Sym2.map_map]
      exact (Sym2.map_congr fun p hp => hpt z hz p hp).symm
  have h₁ : gluedPairs Cs' joins i' ⊆ Sym2.map σ '' gluedPairs Cs joins i := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, mem_image_of_mem _ hz, (hmap z hz).symm⟩
  have h₂ : gluedPairs Cs joins i ⊆ Sym2.map σ.symm '' gluedPairs Cs' joins i' := by
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨_, mem_image_of_mem _ hz, ?_⟩
    rw [hmap z hz, Sym2.map_map]
    simp
  obtain ⟨z₀, hz₀, p₀, hp₀, rfl⟩ := hne v
  obtain ⟨w, hw⟩ := hG.exists_range_map hG' hσ h₁ p₀.1
  obtain ⟨w', hw'⟩ := hG'.exists_range_map hG hsymm h₂ p₀.1
  obtain ⟨y, hy⟩ := hw ((Cs p₀.1).mark p₀.2)
  obtain rfl := hG'.eq_of_apply_eq (hy.trans (hpt z₀ hz₀ p₀ hp₀))
  obtain ⟨y', hy'⟩ := hw' ((Cs' p₀.1).mark p₀.2)
  obtain rfl := hG.eq_of_apply_eq (hy'.trans (σ.symm_apply_eq.2 (hpt z₀ hz₀ p₀ hp₀).symm))
  choose f hf using hw
  choose f' hf' using hw'
  have hff' : ∀ y, f (f' y) = y := fun y => (hG'.isOpenEmbedding _).injective
    ((hf _).trans ((congrArg σ (hf' y)).trans (σ.apply_symm_apply _)))
  have hf'f : ∀ x, f' (f x) = x := fun x => (hG.isOpenEmbedding _).injective
    ((hf' _).trans ((congrArg σ.symm (hf x)).trans (σ.symm_apply_apply _)))
  obtain ⟨E, hE⟩ : ∃ E : RiemannSurface.Biholomorph C.carrier C.carrier, ⇑E.toEquiv = σ := by
    obtain ⟨E, -, rfl⟩ := hσ
    exact ⟨E, rfl⟩
  have hfeq : i' p₀.1 ∘ f = σ ∘ i p₀.1 := funext hf
  have hopen : IsOpenEmbedding f := IsOpenEmbedding.of_comp f (hG'.isOpenEmbedding p₀.1) (hfeq ▸
    (hE ▸ (biholHomeomorph E).isOpenEmbedding).comp (hG.isOpenEmbedding p₀.1))
  have hd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x => by
    have : Nonempty (Cs' p₀.1).carrier := ⟨f x⟩
    have hσd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (σ ∘ i p₀.1) :=
      (show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) σ from
        hE ▸ (show MDifferentiable 𝓘(ℂ) 𝓘(ℂ) ⇑E.toEquiv from E.mdifferentiable_toFun)).comp
          (hG.mdifferentiable p₀.1)
    refine (((mdifferentiableOn_invFun (hG'.mdifferentiable p₀.1)
      (hG'.isOpenEmbedding p₀.1)).mdifferentiableAt
        ((hG'.isOpenEmbedding p₀.1).isOpen_range.mem_nhds ⟨f x, hf x⟩)).comp x (hσd x)
      ).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    simp only [comp_apply, ← hf, leftInverse_invFun (hG'.isOpenEmbedding p₀.1).injective _]
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_bijective hd hopen
    ⟨LeftInverse.injective hf'f, RightInverse.surjective hff'⟩
  refine ⟨φ, ⟨Subset.antisymm ?_ fun z hz => ?_, fun a => ?_⟩, fun x => by rw [hφ, hf]⟩
  · rw [hφ]
    exact hG.map_image_nodePairs_subset hG' hσ h₁ hf
  · refine ⟨Sym2.map f' z, hG'.map_image_nodePairs_subset hG hsymm h₂ hf'
      (mem_image_of_mem _ hz), ?_⟩
    rw [hφ, Sym2.map_map]
    simp [hff']
  · rw [hφ]
    apply (hG'.isOpenEmbedding p₀.1).injective
    rw [hf]
    rcases hG.covers ⟨p₀.1, a⟩ with ⟨k, hk⟩ | ⟨z, hz, hp⟩
    · have h := apply_mark_of_mem_automorphisms hσ k
      have e₁ := hG.mark_eq k
      have e₂ := hG'.mark_eq k
      rw [hk] at e₁ e₂
      conv_rhs at h => rw [e₂]
      rw [e₁] at h
      exact h.symm
    · exact (hpt z hz ⟨_, a⟩ hp).symm

/-- **Isomorphisms of the pieces of two gluings make an automorphism.** -/
theorem exists_automorphism_of_pieceIso (hG : IsGluingVia C Cs joins leg i)
    (hG' : IsGluingVia C Cs' joins leg i')
    (φ : ∀ v, RiemannSurface.Biholomorph (Cs v).carrier (Cs' v).carrier)
    (hφ : ∀ v, IsNodalIso (Cs v) (Cs' v) (φ v)) :
    ∃ τ ∈ automorphisms C, ∀ v x, τ (i v x) = i' v ((φ v).toEquiv x) := by
  obtain ⟨H, hH, hHi⟩ := exists_isNodalIso_of_gluingMaps
    (fun v => ⟨hG.mdifferentiable v, hG.isOpenEmbedding v⟩) hG.bijective hG.nodePairs_eq
    hG.mark_eq (fun v => ⟨hG'.mdifferentiable v, hG'.isOpenEmbedding v⟩) hG'.bijective
    hG'.nodePairs_eq hG'.mark_eq (Equiv.refl ι) φ id (fun v => (hφ v).1)
    (fun p => Sigma.ext rfl (heq_of_eq ((hφ p.1).2 p.2))) (by rw [Sym2.map_id, image_id])
    fun _ => rfl
  exact ⟨H.toEquiv, ⟨H, hH, rfl⟩, hHi⟩

/-- **The automorphisms of the pieces** are those of the glued curve fixing the joined branches. -/
theorem prod_natCard_automorphisms [Fintype ι] (hG : IsGluingVia C Cs joins leg i)
    (hne : ∀ v, ∃ z ∈ joins, ∃ p ∈ z, p.1 = v) :
    ∏ v, Nat.card (automorphisms (Cs v)) =
      Nat.card ↥(automorphisms C ⊓
        fixingSubgroup (Equiv.Perm C.carrier) {x | ∃ z ∈ gluedPairs Cs joins i, x ∈ z}) := by
  rw [← Nat.card_pi]
  have hfix : ∀ σ : ↥(automorphisms C ⊓ fixingSubgroup (Equiv.Perm C.carrier)
      {x | ∃ z ∈ gluedPairs Cs joins i, x ∈ z}), ∀ z ∈ joins, ∀ p ∈ z,
      σ.1 (i p.1 ((Cs p.1).mark p.2)) = i p.1 ((Cs p.1).mark p.2) := fun σ z hz p hp =>
    (mem_fixingSubgroup_iff (Equiv.Perm C.carrier)).1 σ.2.2 _
      ⟨_, mem_image_of_mem _ hz, Sym2.mem_map.2 ⟨p, hp, rfl⟩⟩
  choose φ hφ hφσ using fun σ v => hG.exists_pieceIso hG hne
    (Subgroup.mem_inf.1 (Subtype.prop σ)).1 (hfix σ) v
  refine (Nat.card_congr (Equiv.ofBijective
    (fun σ v => (⟨(φ σ v).toEquiv, φ σ v, hφ σ v, rfl⟩ : automorphisms (Cs v)))
    ⟨fun σ τ h => ?_, fun γ => ?_⟩)).symm
  · refine Subtype.ext (Equiv.ext fun x => ?_)
    obtain ⟨⟨v, y⟩, rfl⟩ := hG.bijective.2 x
    exact (hφσ σ v y).trans ((congrArg (fun e : automorphisms (Cs v) => i v (e.1 y))
      (congrFun h v)).trans (hφσ τ v y).symm)
  · choose e he heγ using fun v => mem_automorphisms.1 (γ v).2
    obtain ⟨τ, hτ, hτe⟩ := hG.exists_automorphism_of_pieceIso hG e he
    have hτfix : τ ∈ fixingSubgroup (Equiv.Perm C.carrier)
        {x | ∃ z ∈ gluedPairs Cs joins i, x ∈ z} := by
      rw [mem_fixingSubgroup_iff]
      rintro _ ⟨_, ⟨z, -, rfl⟩, hx⟩
      obtain ⟨p, -, rfl⟩ := Sym2.mem_map.1 hx
      rw [Equiv.Perm.smul_def, hτe, ← (he p.1).2]
    refine ⟨⟨τ, hτ, hτfix⟩, funext fun v => Subtype.ext (Equiv.ext fun x => ?_)⟩
    rw [← heγ v]
    exact (hG.isOpenEmbedding v).injective ((hφσ _ v x).symm.trans (hτe v x))

/-- **The branches of a node cutting the curve are fixed** by the automorphisms fixing it and
another node. -/
theorem apply_eq_self_of_separating (hH : IsGluingVia C Ds joins' leg' j)
    {p q : Σ w, Fin (ns' w)} (hjoins : joins' = {s(p, q)}) (hpq : p.1 ≠ q.1)
    (hne : ∀ w, w = p.1 ∨ w = q.1) {σ : Equiv.Perm C.carrier} (hσ : σ ∈ automorphisms C)
    {zb y : Sym2 C.carrier} (hb : gluedPairs Ds joins' j = {zb}) (hy : y ∈ C.nodePairs)
    (hyb : y ≠ zb) (hσb : Sym2.map σ zb = zb) (hσy : Sym2.map σ y = y) :
    ∀ x ∈ zb, σ x = x := by
  set a := j p.1 ((Ds p.1).mark p.2)
  set b := j q.1 ((Ds q.1).mark q.2)
  have hzb : zb = s(a, b) := by
    rw [gluedPairs, hjoins, image_singleton, Sym2.map_mk, singleton_eq_singleton_iff] at hb
    exact hb.symm
  subst hzb
  rw [Sym2.map_mk, Sym2.eq_iff] at hσb
  rcases hσb with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · intro x hx
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> assumption
  have hsub : gluedPairs Ds joins' j ⊆ Sym2.map σ '' gluedPairs Ds joins' j := by
    rw [hb, image_singleton, Sym2.map_mk, h₁, h₂, Sym2.eq_swap]
  obtain ⟨u, hu⟩ := hH.exists_range_map hH hσ hsub p.1
  obtain ⟨u', hu'⟩ := hH.exists_range_map hH hσ hsub q.1
  obtain ⟨_, ha⟩ := hu ((Ds p.1).mark p.2)
  obtain ⟨_, hb'⟩ := hu' ((Ds q.1).mark q.2)
  obtain rfl := hH.eq_of_apply_eq (ha.trans h₁)
  obtain rfl := hH.eq_of_apply_eq (hb'.trans h₂)
  exfalso
  obtain ⟨t, y', -, rfl⟩ := (hH.mem_gluedPairs_or hy).resolve_left fun h => hyb (by rwa [hb] at h)
  have hm : σ (j t y'.out.1) ∈ Sym2.map (j t) y' :=
    hσy ▸ Sym2.mem_map.2 ⟨_, Sym2.mem_map.2 ⟨_, y'.out_fst_mem, rfl⟩, rfl⟩
  obtain ⟨c, -, hc⟩ := Sym2.mem_map.1 hm
  rcases hne t with rfl | rfl
  · obtain ⟨d, hd⟩ := hu y'.out.1
    exact hpq (hH.eq_of_apply_eq (hc.trans hd.symm))
  · obtain ⟨d, hd⟩ := hu' y'.out.1
    exact hpq (hH.eq_of_apply_eq (hd.trans hc.symm))

/-- **The branches of a node between two pieces are fixed** when one of them carries a mark. -/
theorem apply_eq_self_of_leg (hG : IsGluingVia C Cs joins leg i) {σ : Equiv.Perm C.carrier}
    (hσ : σ ∈ automorphisms C)
    (h : gluedPairs Cs joins i ⊆ Sym2.map σ '' gluedPairs Cs joins i)
    {p q : Σ v, Fin (ns v)} (hpq : p.1 ≠ q.1) {k : Fin n} (hk : (leg k).1 = p.1)
    (hz : Sym2.map σ s(i p.1 ((Cs p.1).mark p.2), i q.1 ((Cs q.1).mark q.2)) =
      s(i p.1 ((Cs p.1).mark p.2), i q.1 ((Cs q.1).mark q.2))) :
    σ (i p.1 ((Cs p.1).mark p.2)) = i p.1 ((Cs p.1).mark p.2) ∧
      σ (i q.1 ((Cs q.1).mark q.2)) = i q.1 ((Cs q.1).mark q.2) := by
  rw [Sym2.map_mk, Sym2.eq_iff] at hz
  refine hz.resolve_right fun ⟨hpq', _⟩ => hpq ?_
  obtain ⟨u, hu⟩ := hG.exists_range_map hG hσ h p.1
  obtain ⟨_, hp⟩ := hu ((Cs p.1).mark p.2)
  obtain rfl := hG.eq_of_apply_eq (hp.trans hpq')
  generalize hl : leg k = l at hk
  obtain ⟨u, a⟩ := l
  subst hk
  obtain ⟨_, hm⟩ := hu ((Cs p.1).mark a)
  have he : C.mark k = i p.1 ((Cs p.1).mark a) := by
    have := hG.mark_eq k
    rwa [hl] at this
  rw [← he, apply_mark_of_mem_automorphisms hσ, he] at hm
  exact (hG.eq_of_apply_eq hm).symm

end IsGluingVia

end StableMappingClass.Moduli

namespace StableMappingClass.Recon

open StableMappingClass.Moduli

variable {g n : ℕ} {ι κ μ : Type} {gs ns : ι → ℕ} {gs' ns' : κ → ℕ} {gs'' ns'' : μ → ℕ}
  {C : StableNodalCurve g n}
  {Cs : ∀ v, StableNodalCurve (gs v) (ns v)} {joins : Set (Sym2 (Σ v, Fin (ns v)))}
  {leg : Fin n → Σ v, Fin (ns v)} {i : ∀ v, (Cs v).carrier → C.carrier}
  {Ds : ∀ w, StableNodalCurve (gs' w) (ns' w)} {joins' : Set (Sym2 (Σ w, Fin (ns' w)))}
  {leg' : Fin n → Σ w, Fin (ns' w)} {j : ∀ w, (Ds w).carrier → C.carrier}
  {Es : ∀ u, StableNodalCurve (gs'' u) (ns'' u)} {joins'' : Set (Sym2 (Σ u, Fin (ns'' u)))}
  {leg'' : Fin n → Σ u, Fin (ns'' u)} {k : ∀ u, (Es u).carrier → C.carrier}

/-- Two subgroups of a group of which it is the product. -/
theorem natCard_mul_natCard_inf {H : Type*} [Group H] {G A B : Subgroup H} (hA : A ≤ G)
    (hB : B ≤ G) (h : ∀ γ ∈ G, ∃ β ∈ B, β⁻¹ * γ ∈ A) :
    Nat.card G * Nat.card ↥(A ⊓ B) = Nat.card A * Nat.card B := by
  choose β hβ hβA using h
  rw [← Nat.card_prod, ← Nat.card_prod]
  have hmem : ∀ p : A × B, p.2.1 * p.1.1 ∈ G := fun p => G.mul_mem (hB p.2.2) (hA p.1.2)
  refine Nat.card_congr
    { toFun := fun p => ⟨⟨p.2.1⁻¹ * ((β p.1.1 p.1.2)⁻¹ * p.1.1),
          A.mul_mem (A.inv_mem p.2.2.1) (hβA _ _)⟩,
        ⟨β p.1.1 p.1.2 * p.2.1, B.mul_mem (hβ _ _) p.2.2.2⟩⟩
      invFun := fun p => ⟨⟨p.2.1 * p.1.1, hmem p⟩,
        ⟨(β _ (hmem p))⁻¹ * p.2.1, ?_, B.mul_mem (B.inv_mem (hβ _ _)) p.2.2⟩⟩
      left_inv := fun p => ?_
      right_inv := fun p => ?_ }
  · have := A.mul_mem (hβA _ (hmem p)) (A.inv_mem p.1.2)
    simpa [mul_assoc] using this
  · ext <;> simp [mul_assoc]
  · ext <;> simp [mul_assoc]

/-- **The orders of the automorphism groups at a curve glued at `a`, at `b` and at both.** -/
theorem natCard_automorphisms_mul_eq [Fintype ι] [Fintype κ] [Fintype μ]
    (hX : IsGluingVia C Cs joins leg i) (hP : IsGluingVia C Ds joins' leg' j)
    (hZ : IsGluingVia C Es joins'' leg'' k)
    (hab : gluedPairs Es joins'' k = gluedPairs Cs joins i ∪ gluedPairs Ds joins' j)
    (nX : ∀ v, ∃ z ∈ joins, ∃ p ∈ z, p.1 = v) (nP : ∀ w, ∃ z ∈ joins', ∃ p ∈ z, p.1 = w)
    (nZ : ∀ u, ∃ z ∈ joins'', ∃ p ∈ z, p.1 = u)
    (hagree : ∀ σ ∈ automorphisms C, ∃ τ ∈ automorphisms C,
      (∀ z ∈ gluedPairs Ds joins' j, ∀ x ∈ z, τ x = x) ∧
        ∀ z ∈ gluedPairs Cs joins i, ∀ x ∈ z, τ x = σ x) :
    Nat.card (automorphisms C) * ∏ u, Nat.card (automorphisms (Es u)) =
      (∏ v, Nat.card (automorphisms (Cs v))) * ∏ w, Nat.card (automorphisms (Ds w)) := by
  rw [hX.prod_natCard_automorphisms nX, hP.prod_natCard_automorphisms nP,
    hZ.prod_natCard_automorphisms nZ, hab,
    ← natCard_mul_natCard_inf (G := automorphisms C) inf_le_left inf_le_left fun σ hσ => ?_]
  · rw [← inf_inf_distrib_left, ← fixingSubgroup_union]
    simp [← ofPred_or, or_and_right, exists_or]
  · obtain ⟨τ, hτ, hτb, hτa⟩ := hagree σ hσ
    refine ⟨τ, ⟨hτ, (mem_fixingSubgroup_iff _).2 fun x hx => ?_⟩,
      (automorphisms C).mul_mem ((automorphisms C).inv_mem hτ) hσ,
      (mem_fixingSubgroup_iff _).2 fun x hx => ?_⟩
    · obtain ⟨z, hz, hxz⟩ := hx
      exact hτb z hz x hxz
    · obtain ⟨z, hz, hxz⟩ := hx
      exact (τ.symm_apply_eq).2 (hτa z hz x hxz).symm

end StableMappingClass.Recon
