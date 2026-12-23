/-
The symmetries of a stable graph act on the curves at its vertices.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.BoundaryPoints
import Canon.Lemmas.StableMappingClass.Moduli.Maps.StableGraph
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SmoothLocus
import Canon.Lemmas.StableMappingClass.Recon.Detection.Strata

/-!
# The symmetry group of a star stratum

A symmetry of a stable graph permutes the vertices and the marked points at them, keeping the
genera, the legs and the pairs joined by edges.  It carries curves at the vertices to curves at
the vertices with the same gluing.  For a star graph the converse holds on the star stratum: an
isomorphism of two glued curves fixes the component of the central leg, so it sends the joins to
the joins, the remaining nodes to the remaining nodes, and hence vertex curves to vertex curves.

## Main definitions

* `StableMappingClass.Recon.graphSymmetries Γ`: the symmetries of a stable graph.
* `StableMappingClass.Recon.IsCarried a Cs Ds`: the symmetry `a` carries `Cs` to `Ds`.

## Main results

* `StableMappingClass.Recon.exists_starGroup`: a finite group acts on `starDomain` by
  homeomorphisms, with the fibres of `starMap` as orbits.
-/

open Function Set ModuliIntersectionData StableMappingClass.Moduli Topology
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

variable {g n : ℕ} {Γ : StableGraph g n}

/-- The **symmetries** of a stable graph: a permutation of the vertices and one of the marked
points over it, keeping genera, legs and joins. -/
def graphSymmetries (Γ : StableGraph g n) :
    Subgroup (Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v))) where
  carrier := {a | (∀ v, Γ.genus (a.1 v) = Γ.genus v) ∧ (∀ p, (a.2 p).1 = a.1 p.1) ∧
    (∀ j, a.2 (graphLeg Γ j) = graphLeg Γ j) ∧ Sym2.map a.2 '' graphJoins Γ = graphJoins Γ}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    refine ⟨fun v => by simp [ha.1, hb.1], fun p => by simp [ha.2.1, hb.2.1],
      fun j => by simp [ha.2.2.1, hb.2.2.1], ?_⟩
    calc Sym2.map (a * b).2 '' graphJoins Γ
        = Sym2.map a.2 '' (Sym2.map b.2 '' graphJoins Γ) := by
          simp [← image_comp, Sym2.map_map]
      _ = graphJoins Γ := by rw [hb.2.2.2, ha.2.2.2]
  inv_mem' {a} ha := by
    refine ⟨fun v => ?_, fun p => ?_, fun j => ?_, ?_⟩
    · simpa using (ha.1 (a.1⁻¹ v)).symm
    · have h := ha.2.1 (a.2⁻¹ p)
      rw [show a.2 (a.2⁻¹ p) = p from a.2.apply_symm_apply p] at h
      simp [h]
    · exact Equiv.Perm.inv_eq_iff_eq.2 (ha.2.2.1 j).symm
    · conv_lhs => rw [← ha.2.2.2]
      simp [← image_comp, Sym2.map_map]

/-- A symmetry maps the marked points at a vertex onto those at its image. -/
theorem exists_markEquiv {a : Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v))}
    (ha : a ∈ graphSymmetries Γ) (v : Fin Γ.numVertices) :
    ∃ θ : Fin (Γ.valence v) ≃ Fin (Γ.valence (a.1 v)), ∀ i, a.2 ⟨v, i⟩ = ⟨a.1 v, θ i⟩ := by
  have key : ∀ i, ∃ j, a.2 ⟨v, i⟩ = ⟨a.1 v, j⟩ := fun i => by
    have h := ha.2.1 ⟨v, i⟩
    generalize a.2 ⟨v, i⟩ = p at h
    obtain ⟨w, j⟩ := p
    obtain rfl : w = a.1 v := h
    exact ⟨j, rfl⟩
  choose f hf using key
  refine ⟨Equiv.ofBijective f ⟨fun i i' h => ?_, fun j => ?_⟩, hf⟩
  · have := a.2.injective ((hf i).trans (h ▸ (hf i').symm))
    exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
  · obtain ⟨⟨w, i⟩, hp⟩ := a.2.surjective ⟨a.1 v, j⟩
    have h := ha.2.1 ⟨w, i⟩
    rw [hp] at h
    obtain rfl := a.1.injective h
    exact ⟨i, eq_of_heq (Sigma.mk.inj_iff.1 ((hf i).symm.trans hp)).2⟩

/-- **The symmetry `a` carries the curves `Cs` to the curves `Ds`.** -/
def IsCarried (a : Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v)))
    (Cs Ds : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) : Prop :=
  ∀ v, ∃ φ : RiemannSurface.Biholomorph (Cs v).carrier (Ds (a.1 v)).carrier,
    Sym2.map φ.toEquiv '' (Cs v).nodePairs = (Ds (a.1 v)).nodePairs ∧
      ∀ i, markOf Ds (a.2 ⟨v, i⟩) = ⟨a.1 v, φ.toEquiv ((Cs v).mark i)⟩

/-- A curve is carried to a curve with renamed marks. -/
theorem exists_renamed {g g' n n' : ℕ} (hg : g' = g) (θ : Fin n ≃ Fin n')
    (C : StableNodalCurve g n) :
    ∃ (D : StableNodalCurve g' n') (φ : RiemannSurface.Biholomorph C.carrier D.carrier),
      Sym2.map φ.toEquiv '' C.nodePairs = D.nodePairs ∧
        ∀ i, D.mark (θ i) = φ.toEquiv (C.mark i) := by
  subst hg
  obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨θ⟩
  obtain ⟨D, -, i, hi, hb, hN, hm⟩ :=
    exists_isGluing (isGluingPattern_relabel g' θ) fun _ => C
  have hbi : Bijective (i ()) :=
    ⟨(hi ()).2.injective, fun y => by obtain ⟨⟨u, x⟩, hx⟩ := hb.2 y; exact ⟨x, hx⟩⟩
  obtain ⟨φ, hφ⟩ := exists_biholomorph_of_bijective (hi ()).1 (hi ()).2 hbi
  refine ⟨D, φ, ?_, fun j => ?_⟩
  · rw [hφ, hN, image_empty, union_empty]
    exact (Set.iUnion_const _).symm
  · rw [hm, hφ]
    simp

/-- Every family of curves is carried somewhere. -/
theorem exists_isCarried {a : Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v))}
    (ha : a ∈ graphSymmetries Γ) (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) :
    ∃ Ds, IsCarried a Cs Ds := by
  choose θ hθ using exists_markEquiv ha
  have key : ∀ w, ∃ D : StableNodalCurve (Γ.genus w) (Γ.valence w), ∀ v (h : a.1 v = w),
      ∃ φ : RiemannSurface.Biholomorph (Cs v).carrier D.carrier,
        Sym2.map φ.toEquiv '' (Cs v).nodePairs = D.nodePairs ∧
          ∀ i, D.mark (h ▸ θ v i) = φ.toEquiv ((Cs v).mark i) := fun w => by
    obtain ⟨v, rfl⟩ := a.1.surjective w
    obtain ⟨D, φ, hn, hm⟩ := exists_renamed (ha.1 v) (θ v) (Cs v)
    refine ⟨D, fun v' h => ?_⟩
    obtain rfl := a.1.injective h
    exact ⟨φ, hn, hm⟩
  choose Ds hDs using key
  refine ⟨Ds, fun v => ?_⟩
  obtain ⟨φ, hn, hm⟩ := hDs _ v rfl
  refine ⟨φ, hn, fun i => ?_⟩
  rw [hθ]
  exact Sigma.ext rfl (heq_of_eq (hm i))

/-- The neutral symmetry carries every family to itself. -/
theorem isCarried_one (Cs : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) :
    IsCarried 1 Cs Cs :=
  fun v => ⟨biholRefl (Cs v).carrier, by
    show Sym2.map id '' (Cs v).nodePairs = (Cs v).nodePairs
    rw [Sym2.map_id, image_id], fun _ => rfl⟩

/-- Carrying composes. -/
theorem IsCarried.trans
    {a b : Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v))}
    (hb : b ∈ graphSymmetries Γ)
    {Cs Ds Es : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)} (h : IsCarried b Cs Ds)
    (h' : IsCarried a Ds Es) : IsCarried (a * b) Cs Es := fun v => by
  obtain ⟨φ, hφn, hφm⟩ := h v
  obtain ⟨ψ, hψn, hψm⟩ := h' (b.1 v)
  refine ⟨biholTrans φ ψ, ?_, fun i => ?_⟩
  · show Sym2.map (ψ.toEquiv ∘ φ.toEquiv) '' (Cs v).nodePairs = (Es (a.1 (b.1 v))).nodePairs
    rw [← hψn, ← hφn, ← image_comp, ← Sym2.map_comp]
  · obtain ⟨θ, hθ⟩ := exists_markEquiv hb v
    have hmark := hφm i
    rw [hθ] at hmark
    show markOf Es (a.2 (b.2 ⟨v, i⟩)) = ⟨a.1 (b.1 v), ψ.toEquiv (φ.toEquiv ((Cs v).mark i))⟩
    rw [hθ, hψm, eq_of_heq (Sigma.mk.inj_iff.1 hmark).2]

/-- Carried curves have isomorphic gluings. -/
theorem IsCarried.isomorphic
    {a : Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v))}
    (ha : a ∈ graphSymmetries Γ) {Cs Ds : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)}
    (h : IsCarried a Cs Ds) {C D : StableNodalCurve g n}
    (hC : C.IsGluing Cs (graphJoins Γ) (graphLeg Γ))
    (hD : D.IsGluing Ds (graphJoins Γ) (graphLeg Γ)) : Isomorphic C D := by
  choose φ hn hm using h
  exact isomorphic_of_isGluing hC hD a.1 φ a.2 hn (fun p => hm p.1 p.2) ha.2.2.2 ha.2.2.1

/-- Nodes and marks determine the genus. -/
theorem genus_eq_of_biholomorph {g g' n n' : ℕ} {C : StableNodalCurve g n}
    {D : StableNodalCurve g' n'} (φ : RiemannSurface.Biholomorph C.carrier D.carrier)
    (h : Sym2.map φ.toEquiv '' C.nodePairs = D.nodePairs) : g = g' := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : Finite (ConnectedComponents C.carrier) := finite_of_compact_of_discrete
  obtain ⟨hs, hc⟩ := sum_genus_and_card_of_partition (ι := Unit) (i := fun _ => φ.toEquiv)
    (fun _ => (biholHomeomorph φ).isOpenEmbedding)
    ⟨fun p q hpq => Sigma.ext rfl (heq_of_eq (φ.toEquiv.injective hpq)),
      fun y => ⟨⟨(), φ.toEquiv.symm y⟩, φ.toEquiv.apply_symm_apply y⟩⟩
  have hg := C.genus_eq
  have hg' := D.genus_eq
  simp only [Finset.univ_unique, Finset.sum_singleton] at hs hc
  rw [← ncard_nodePairs, hs, hc, ← h,
    ncard_image_of_injective _ (Sym2.map.injective φ.toEquiv.injective), ncard_nodePairs] at hg'
  omega

section Orbit

variable {G : ℕ} {q : Fin n} {C D : StableNodalCurve g n}
  {Cs Ds : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)}

/-- The vertex of the marked point of a leg. -/
theorem fst_graphLeg (j : Fin n) : (graphLeg Γ j).1 = Γ.legVertex j := by
  rw [← slotVertex_slot Γ (graphLeg Γ j).1 (graphLeg Γ j).2, slot_graphLeg]
  rfl

/-- In a glued star the nodes off the central component are those of the vertices, and the
others are the joins. -/
theorem nodePairs_star (hΓ : IsStarGraph Γ G q) (h0 : (Cs (Γ.legVertex q)).nodes = 0)
    {i : ∀ v, (Cs v).carrier → C.carrier}
    (hb : Bijective fun p : Σ v, (Cs v).carrier => i p.1 p.2)
    (hn : C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪
      Sym2.map (fun p => i p.1 ((Cs p.1).mark p.2)) '' graphJoins Γ) :
    (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) =
        {z ∈ C.nodePairs | ∀ x ∈ z, x ∉ range (i (Γ.legVertex q))} ∧
      Sym2.map (fun p => i p.1 ((Cs p.1).mark p.2)) '' graphJoins Γ =
        {z ∈ C.nodePairs | ∃ x ∈ z, x ∈ range (i (Γ.legVertex q))} := by
  have hin : ∀ z ∈ ⋃ v, Sym2.map (i v) '' (Cs v).nodePairs,
      ∀ x ∈ z, x ∉ range (i (Γ.legVertex q)) := by
    intro z hz x hx ⟨y, hy⟩
    obtain ⟨v, z', hz', rfl⟩ := mem_iUnion.1 hz
    obtain ⟨x', -, rfl⟩ := Sym2.mem_map.1 hx
    obtain rfl : Γ.legVertex q = v := congrArg Sigma.fst (hb.1 (a₁ := ⟨_, y⟩) (a₂ := ⟨v, x'⟩) hy)
    simp [nodePairs_eq_empty h0] at hz'
  have hjn : ∀ z ∈ Sym2.map (fun p => i p.1 ((Cs p.1).mark p.2)) '' graphJoins Γ,
      ∃ x ∈ z, x ∈ range (i (Γ.legVertex q)) := by
    rintro _ ⟨_, ⟨k, a, b, ha, hb', rfl⟩, rfl⟩
    have hend : ∀ (p : Σ v, Fin (Γ.valence v)) (c : Bool), Γ.slot p.1 p.2 = Sum.inr (k, c) →
        p.1 = Γ.endVertex k c := fun p c hp => by
      rw [← slotVertex_slot Γ p.1 p.2, hp]
      rfl
    rcases hΓ.endVertex_eq k with h | h
    · refine ⟨i a.1 ((Cs a.1).mark a.2), by simp, ?_⟩
      rw [← h, ← hend a false ha]
      exact mem_range_self _
    · refine ⟨i b.1 ((Cs b.1).mark b.2), by simp, ?_⟩
      rw [← h, ← hend b true hb']
      exact mem_range_self _
  refine ⟨Subset.antisymm (fun z hz => ⟨hn ▸ Or.inl hz, hin z hz⟩) ?_,
    Subset.antisymm (fun z hz => ⟨hn ▸ Or.inr hz, hjn z hz⟩) ?_⟩
  · rintro z ⟨hz, hz'⟩
    rcases hn ▸ hz with h | h
    · exact h
    · obtain ⟨x, hx, hxr⟩ := hjn z h
      exact absurd hxr (hz' x hx)
  · rintro z ⟨hz, x, hx, hxr⟩
    rcases hn ▸ hz with h | h
    · exact absurd hxr (hin z h x hx)
    · exact h

/-- A homeomorphism matching the nodes off a part maps every vertex curve into one vertex
curve. -/
theorem exists_vertex (φ : C.carrier ≃ₜ D.carrier)
    {i : ∀ v, (Cs v).carrier → C.carrier} {k : ∀ v, (Ds v).carrier → D.carrier}
    (hi : ∀ v, IsOpenEmbedding (i v)) (hk : ∀ v, IsOpenEmbedding (k v))
    (hkb : Bijective fun p : Σ v, (Ds v).carrier => k p.1 p.2)
    (h : Sym2.map φ '' (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ⊆
      ⋃ v, Sym2.map (k v) '' (Ds v).nodePairs) (v : Fin Γ.numVertices) :
    ∃ w, ∀ x, φ (i v x) ∈ range (k w) := by
  obtain ⟨x₀⟩ : Nonempty (Cs v).carrier := by
    obtain ⟨p⟩ := (Cs v).connected.toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep p
    exact ⟨x⟩
  obtain ⟨⟨w, y⟩, hy⟩ := hkb.2 (φ (i v x₀))
  refine ⟨w, fun x => ?_⟩
  have hP : IsClopen ((φ ∘ i v) ⁻¹' range (k w)) :=
    (isClopen_range_of_partition hk hkb w).preimage (φ.continuous.comp (hi v).continuous)
  refine eq_univ_iff_forall.1 (eq_univ_of_nodePairs_subset (Cs v) hP ⟨x₀, y, hy⟩ ?_) x
  intro z hz a ha ⟨a', ha'⟩ b hb
  obtain ⟨u, z', -, hz'⟩ := mem_iUnion.1 (h (mem_image_of_mem _ (mem_iUnion.2 ⟨v,
    mem_image_of_mem _ hz⟩)))
  have hmem : ∀ c ∈ z, φ (i v c) ∈ range (k u) := fun c hc => by
    have : φ (i v c) ∈ Sym2.map (k u) z' := by
      rw [hz', Sym2.map_map]
      exact Sym2.mem_map.2 ⟨c, hc, rfl⟩
    obtain ⟨c', -, hc'⟩ := Sym2.mem_map.1 this
    exact ⟨c', hc'⟩
  obtain ⟨a'', ha''⟩ := hmem a ha
  obtain rfl : w = u :=
    congrArg Sigma.fst (hkb.1 (a₁ := ⟨w, a'⟩) (a₂ := ⟨u, a''⟩) (ha'.trans ha''.symm))
  exact hmem b hb

/-- A biholomorphism carrying the image of one curve onto that of another restricts to one
between the two curves. -/
theorem exists_biholomorph_of_range {g₁ n₁ g₂ n₂ : ℕ} {A : StableNodalCurve g₁ n₁}
    {B : StableNodalCurve g₂ n₂} (φ : RiemannSurface.Biholomorph C.carrier D.carrier)
    {i : A.carrier → C.carrier} {k : B.carrier → D.carrier}
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i)
    (hk : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) k ∧ IsOpenEmbedding k) (hA : Nonempty A.carrier)
    (h : ∀ x, biholHomeomorph φ (i x) ∈ range k)
    (h' : ∀ y, ∃ x, biholHomeomorph φ (i x) = k y) :
    ∃ ψ : RiemannSurface.Biholomorph A.carrier B.carrier,
      ∀ x, k (ψ.toEquiv x) = biholHomeomorph φ (i x) := by
  have : Nonempty B.carrier := ⟨(h hA.some).choose⟩
  let f : A.carrier → B.carrier := fun x => invFun k (biholHomeomorph φ (i x))
  have hf : ∀ x, k (f x) = biholHomeomorph φ (i x) := fun x => invFun_eq (h x)
  have hfe : IsOpenEmbedding f := by
    refine IsOpenEmbedding.of_comp f hk.2 ?_
    rw [show k ∘ f = biholHomeomorph φ ∘ i from funext hf]
    exact (biholHomeomorph φ).isOpenEmbedding.comp hi.2
  have hfd : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f := fun x =>
    ((mdifferentiableOn_invFun hk.1 hk.2).mdifferentiableAt
      (hk.2.isOpen_range.mem_nhds (h x))).comp x ((φ.mdifferentiable_toFun.comp hi.1) x)
  obtain ⟨ψ, hψ⟩ := exists_biholomorph_of_bijective hfd hfe ⟨hfe.injective, fun y => by
    obtain ⟨x, hx⟩ := h' y
    exact ⟨x, hk.2.injective ((hf x).trans hx)⟩⟩
  exact ⟨ψ, fun x => by rw [hψ, hf]⟩

/-- **Isomorphic gluings on a star stratum come from a symmetry.** -/
theorem exists_isCarried_of_isomorphic (hΓ : IsStarGraph Γ G q)
    (hC0 : (Cs (Γ.legVertex q)).nodes = 0) (hD0 : (Ds (Γ.legVertex q)).nodes = 0)
    (hC : C.IsGluing Cs (graphJoins Γ) (graphLeg Γ))
    (hD : D.IsGluing Ds (graphJoins Γ) (graphLeg Γ)) (h : Isomorphic C D) :
    ∃ a ∈ graphSymmetries Γ, IsCarried a Cs Ds := by
  obtain ⟨hcov, i, hi, hib, hin, him⟩ := hC
  obtain ⟨-, k, hk, hkb, hkn, hkm⟩ := hD
  obtain ⟨φ, hφn, hφm⟩ := h
  obtain ⟨hIC, hJC⟩ := nodePairs_star hΓ hC0 hib hin
  obtain ⟨hID, hJD⟩ := nodePairs_star hΓ hD0 hkb hkn
  set c := Γ.legVertex q
  let F : C.carrier ≃ₜ D.carrier := biholHomeomorph φ
  -- the central components correspond
  have hcomp : ∀ {E : StableNodalCurve g n}
      {Es : ∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)}
      {j : ∀ v, (Es v).carrier → E.carrier}, (∀ v, IsOpenEmbedding (j v)) →
      Bijective (fun p : Σ v, (Es v).carrier => j p.1 p.2) → (Es c).nodes = 0 →
      E.mark q = j (graphLeg Γ q).1 ((Es (graphLeg Γ q).1).mark (graphLeg Γ q).2) →
      connectedComponent (E.mark q) = range (j c) := by
    intro E Es j hj hjb hE0 hm
    have hfst := fst_graphLeg (Γ := Γ) q
    generalize graphLeg Γ q = p at hm hfst
    obtain ⟨v, a⟩ := p
    obtain rfl : v = c := hfst
    rw [hm, connectedComponent_apply hj hjb, (genus_connectedComponent_eq hE0 _).1, image_univ]
  have hcen : F '' range (i c) = range (k c) := by
    rw [← hcomp (fun v => (hi v).2) hib hC0 (him q), ← hcomp (fun v => (hk v).2) hkb hD0 (hkm q),
      hφm q]
    exact (connectedComponent_apply (ι := Unit) (i := fun _ => F) (fun _ => F.isOpenEmbedding)
      ⟨fun _ _ e => Sigma.ext rfl (heq_of_eq (F.injective e)),
        fun y => ⟨⟨(), F.symm y⟩, F.apply_symm_apply y⟩⟩ () _).symm
  have hcen' : ∀ x, F x ∈ range (k c) ↔ x ∈ range (i c) := fun x => by
    rw [← hcen, F.injective.mem_set_image]
  -- so do the two kinds of nodes
  have hI : Sym2.map F '' (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) =
      ⋃ v, Sym2.map (k v) '' (Ds v).nodePairs := by
    rw [hIC, hID]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, ⟨hz, hz'⟩, rfl⟩
      refine ⟨hφn.le (mem_image_of_mem _ hz), fun x hx => ?_⟩
      obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.1 hx
      exact fun hr => hz' x' hx' ((hcen' x').1 hr)
    · obtain ⟨z', hz', rfl⟩ := hφn.ge hz.1
      exact ⟨z', ⟨hz', fun x hx hr => hz.2 (F x) (Sym2.mem_map.2 ⟨x, hx, rfl⟩) ((hcen' x).2 hr)⟩,
        rfl⟩
  have hJ : Sym2.map F '' (Sym2.map (fun p => i p.1 ((Cs p.1).mark p.2)) '' graphJoins Γ) =
      Sym2.map (fun p => k p.1 ((Ds p.1).mark p.2)) '' graphJoins Γ := by
    rw [hJC, hJD]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, ⟨hz, x, hx, hxr⟩, rfl⟩
      exact ⟨hφn.le (mem_image_of_mem _ hz), F x, Sym2.mem_map.2 ⟨x, hx, rfl⟩, (hcen' x).2 hxr⟩
    · obtain ⟨z', hz', rfl⟩ := hφn.ge hz.1
      obtain ⟨y, hy, hyr⟩ := hz.2
      obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hy
      exact ⟨z', ⟨hz', x, hx, (hcen' x).1 hyr⟩, rfl⟩
  -- the vertices
  choose π hπ using exists_vertex F (fun v => (hi v).2) (fun v => (hk v).2) hkb hI.le
  choose π' hπ' using exists_vertex F.symm (fun v => (hk v).2) (fun v => (hi v).2) hib (by
    rw [← hI, ← image_comp]
    simp [Sym2.map_map])
  have hfst : ∀ {v w} (x : (Cs v).carrier), i v x ∈ range (i w) → v = w :=
    fun {v w} x ⟨y, hy⟩ => (congrArg Sigma.fst (hib.1 (a₁ := ⟨w, y⟩) (a₂ := ⟨v, x⟩) hy)).symm
  have hne : ∀ v, Nonempty (Cs v).carrier := fun v => by
    obtain ⟨p⟩ := (Cs v).connected.toNonempty
    obtain ⟨x, -⟩ := Quot.exists_rep p
    exact ⟨x⟩
  have hππ : ∀ v, π' (π v) = v := fun v => by
    obtain ⟨x⟩ := hne v
    obtain ⟨y, hy⟩ := hπ v x
    have := hπ' (π v) y
    rw [hy, F.symm_apply_apply] at this
    exact (hfst x this).symm
  have hπinj : Injective π := LeftInverse.injective hππ
  -- the maps between vertex curves
  have hsurj : ∀ v (y : (Ds (π v)).carrier), ∃ x, F (i v x) = k (π v) y := fun v y => by
    have key : ∀ u, u = v → F.symm (k (π v) y) ∈ range (i u) →
        ∃ x, F (i v x) = k (π v) y := by
      rintro u rfl ⟨x, hx⟩
      exact ⟨x, by rw [hx, F.apply_symm_apply]⟩
    exact key _ (hππ v) (hπ' (π v) y)
  have hψ : ∀ v, ∃ ψ : RiemannSurface.Biholomorph (Cs v).carrier (Ds (π v)).carrier,
      ∀ x, k (π v) (ψ.toEquiv x) = F (i v x) := fun v =>
    exists_biholomorph_of_range φ (hi v) (hk (π v)) (hne v) (hπ v) (hsurj v)
  choose ψ hψ using hψ
  have hψn : ∀ v, Sym2.map (ψ v).toEquiv '' (Cs v).nodePairs = (Ds (π v)).nodePairs := fun v => by
    have hmap : ∀ z, Sym2.map (k (π v)) (Sym2.map (ψ v).toEquiv z) =
        Sym2.map F (Sym2.map (i v) z) := fun z => by simp only [Sym2.map_map, comp_def, hψ]
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨z, hz, rfl⟩
      obtain ⟨u, z', hz', he⟩ := mem_iUnion.1
        (hI.le (mem_image_of_mem _ (mem_iUnion.2 ⟨v, mem_image_of_mem _ hz⟩)))
      induction z using Sym2.ind with | h a b => ?_
      have ha : F (i v a) ∈ Sym2.map (k u) z' := by rw [he]; simp
      obtain ⟨c', -, hc'⟩ := Sym2.mem_map.1 ha
      obtain rfl : π v = u :=
        congrArg Sigma.fst (hkb.1 (a₁ := ⟨_, (ψ v).toEquiv a⟩) (a₂ := ⟨u, c'⟩)
          ((hψ v a).trans hc'.symm))
      rw [← hmap] at he
      rwa [← Sym2.map.injective (hk _).2.injective he]
    · obtain ⟨_, hu, he⟩ := hI.ge (mem_iUnion.2 ⟨π v, mem_image_of_mem _ hz⟩)
      obtain ⟨u, z', hz', rfl⟩ := mem_iUnion.1 hu
      induction z' using Sym2.ind with | h a b => ?_
      have ha : F (i u a) ∈ Sym2.map (k (π v)) z := by rw [← he]; simp
      obtain ⟨c', -, hc'⟩ := Sym2.mem_map.1 ha
      obtain rfl : u = v := hπinj (congrArg Sigma.fst
        (hkb.1 (a₁ := ⟨π u, (ψ u).toEquiv a⟩) (a₂ := ⟨π v, c'⟩) ((hψ u a).trans hc'.symm)))
      refine ⟨_, hz', Sym2.map.injective (hk (π u)).2.injective ?_⟩
      rw [hmap, he]
  -- the marked points
  have hmk : Injective fun p : Σ v, Fin (Γ.valence v) => k p.1 ((Ds p.1).mark p.2) :=
    hkb.1.comp (injective_markOf Ds)
  have hmi : Injective fun p : Σ v, Fin (Γ.valence v) => i p.1 ((Cs p.1).mark p.2) :=
    hib.1.comp (injective_markOf Cs)
  have hΘ : ∀ p : Σ v, Fin (Γ.valence v), ∃ p' : Σ v, Fin (Γ.valence v),
      k p'.1 ((Ds p'.1).mark p'.2) = F (i p.1 ((Cs p.1).mark p.2)) := fun p => by
    rcases hcov p with ⟨j, rfl⟩ | ⟨z, hz, hp⟩
    · exact ⟨graphLeg Γ j, ((hkm j).symm.trans (hφm j)).trans (congrArg F (him j))⟩
    · obtain ⟨z', -, he⟩ := hJ.le (mem_image_of_mem _ (mem_image_of_mem _ hz))
      have : F (i p.1 ((Cs p.1).mark p.2)) ∈
          Sym2.map (fun p => k p.1 ((Ds p.1).mark p.2)) z' := by
        rw [he, Sym2.map_map]
        exact Sym2.mem_map.2 ⟨p, hp, rfl⟩
      obtain ⟨p', -, hp'⟩ := Sym2.mem_map.1 this
      exact ⟨p', hp'⟩
  choose Θ hΘ using hΘ
  have hΘinj : Injective Θ := fun p p' e => hmi (F.injective (by rw [← hΘ, e, hΘ]))
  have hΘmark : ∀ p, markOf Ds (Θ p) = ⟨π p.1, (ψ p.1).toEquiv ((Cs p.1).mark p.2)⟩ := fun p =>
    hkb.1 (((hΘ p).trans (hψ p.1 _).symm))
  let a : Equiv.Perm (Fin Γ.numVertices) × Equiv.Perm (Σ v, Fin (Γ.valence v)) :=
    (Equiv.ofBijective π ⟨hπinj, Finite.injective_iff_surjective.1 hπinj⟩,
      Equiv.ofBijective Θ ⟨hΘinj, Finite.injective_iff_surjective.1 hΘinj⟩)
  refine ⟨a, ⟨fun v => (genus_eq_of_biholomorph (ψ v) (hψn v)).symm,
    fun p => congrArg Sigma.fst (hΘmark p), fun j => ?_, ?_⟩,
    fun v => ⟨ψ v, hψn v, fun x => hΘmark ⟨v, x⟩⟩⟩
  · exact hmk ((hΘ _).trans ((congrArg F (him j)).symm.trans ((hφm j).symm.trans (hkm j))))
  · refine (Sym2.map.injective hmk).image_injective ?_
    rw [← hJ, ← image_comp, ← image_comp]
    refine image_congr fun z _ => ?_
    rw [comp_apply, comp_apply, Sym2.map_map, Sym2.map_map]
    exact Sym2.map_congr fun p _ => hΘ p

end Orbit

/-- **The symmetry group of a star stratum**: a finite group acts on it by homeomorphisms, and
the fibres of the gluing map are its orbits. -/
theorem exists_starGroup {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford)
    {G : ℕ} {q : Fin n} (hΓ : IsStarGraph Γ G q) :
    ∃ (A : Type) (_ : Group A) (_ : Fintype A) (_ : MulAction A (starDomain M Γ q))
      (_ : ContinuousConstSMul A (starDomain M Γ q)),
      (∀ (a : A) x, starMap M Γ q (a • x) = starMap M Γ q x) ∧
        ∀ x y, starMap M Γ q x = starMap M Γ q y → ∃ a : A, a • x = y := by
  obtain ⟨e, hrel, hsep, hnonsep, hglue, -⟩ := hM
  let pt : (∀ v, StableNodalCurve (Γ.genus v) (Γ.valence v)) →
      ∀ v, M.space (Γ.genus v) (Γ.valence v) := fun Cs v => (e _ _).symm (.mk (Cs v))
  have hpt : ∀ x, ∃ Cs, pt Cs = x := fun x => by
    choose Cs hCs using fun v => exists_mk_eq (e _ _ (x v))
    exact ⟨Cs, funext fun v => by simp only [pt, hCs, Homeomorph.symm_apply_apply]⟩
  have hgl : ∀ Cs C, C.IsGluing Cs (graphJoins Γ) (graphLeg Γ) →
      M.glueGraph Γ (pt Cs) = (e g n).symm (.mk C) := fun Cs C hC =>
    (e g n).eq_symm_apply.2 (hglue g n Γ Cs C _ (slot_graphLeg Γ) hC)
  set c := Γ.legVertex q
  have hdom : ∀ Cs, pt Cs ∈ starDomain M Γ q ↔ (Cs c).nodes = 0 := fun Cs => by
    constructor
    · intro h
      by_contra h0
      exact h (mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep _ h0)
    · exact fun h hb => nodes_ne_zero_of_mem_boundary M e hrel hsep hnonsep hb h
  -- the transport of one factor
  have hT : ∀ {g g' n n' : ℕ} (hg : g' = g) (θ : Fin n ≃ Fin n'),
      ∃ T : C(M.space g n, M.space g' n'), ∀ (C : StableNodalCurve g n)
        (D : StableNodalCurve g' n') (φ : RiemannSurface.Biholomorph C.carrier D.carrier),
        Sym2.map φ.toEquiv '' C.nodePairs = D.nodePairs →
        (∀ i, D.mark (θ i) = φ.toEquiv (C.mark i)) →
          T ((e g n).symm (.mk C)) = (e g' n').symm (.mk D) := by
    intro g g' n n' hg θ
    subst hg
    obtain rfl : n = n' := Fin.equiv_iff_eq.1 ⟨θ⟩
    refine ⟨(M.relabel θ).hom, fun C D φ hn hm =>
      (e g' n).eq_symm_apply.2 (hrel g' n θ C D ?_)⟩
    refine ⟨fun p => Or.inl ⟨θ p.2, Sigma.ext rfl (heq_of_eq (θ.symm_apply_apply p.2))⟩,
      fun _ => φ.toEquiv, fun _ => ⟨φ.mdifferentiable_toFun, (biholHomeomorph φ).isOpenEmbedding⟩,
      ⟨fun p r h => Sigma.ext rfl (heq_of_eq (φ.toEquiv.injective h)),
        fun y => ⟨⟨(), φ.toEquiv.symm y⟩, φ.toEquiv.apply_symm_apply y⟩⟩, ?_, fun j => ?_⟩
    · rw [image_empty, union_empty, ← hn]
      exact (Set.iUnion_const _).symm
    · show D.mark j = φ.toEquiv (C.mark (θ.symm j))
      rw [← hm, θ.apply_symm_apply]
  have hF : ∀ a : graphSymmetries Γ, ∃ F : C(∀ v, M.space (Γ.genus v) (Γ.valence v),
      ∀ v, M.space (Γ.genus v) (Γ.valence v)),
        ∀ Cs Ds, IsCarried (a : _ × _) Cs Ds → F (pt Cs) = pt Ds := fun ⟨a, ha⟩ => by
    choose θ hθ using exists_markEquiv ha
    have key : ∀ w, ∃ f : C(∀ v, M.space (Γ.genus v) (Γ.valence v),
        M.space (Γ.genus w) (Γ.valence w)), ∀ Cs Ds, IsCarried a Cs Ds → f (pt Cs) = pt Ds w :=
      fun w => by
        obtain ⟨v, rfl⟩ := a.1.surjective w
        obtain ⟨T, hT⟩ := hT (ha.1 v) (θ v)
        refine ⟨T.comp ⟨fun x => x v, continuous_apply v⟩, fun Cs Ds h => ?_⟩
        obtain ⟨φ, hn, hm⟩ := h v
        refine hT _ _ φ hn fun i => ?_
        have := hm i
        rw [hθ] at this
        exact eq_of_heq (Sigma.mk.inj_iff.1 this).2
    choose f hf using key
    exact ⟨ContinuousMap.pi f, fun Cs Ds h => funext fun w => hf w Cs Ds h⟩
  choose F hF using hF
  have hmem : ∀ (a : graphSymmetries Γ) x, x ∈ starDomain M Γ q → F a x ∈ starDomain M Γ q := by
    rintro ⟨a, ha⟩ x hx
    obtain ⟨Cs, rfl⟩ := hpt x
    obtain ⟨Ds, hDs⟩ := exists_isCarried ha Cs
    rw [hF ⟨a, ha⟩ Cs Ds hDs, hdom]
    have hc : a.1 c = c := by
      have := ha.2.1 (graphLeg Γ q)
      rw [ha.2.2.1, fst_graphLeg] at this
      exact this.symm
    obtain ⟨φ, hn, -⟩ := hDs c
    have key : ∀ w, w = c → (Sym2.map φ.toEquiv '' (Cs c).nodePairs).ncard = 0 →
        (Ds (a.1 c)).nodePairs.ncard = 0 → a.1 c = w → (Ds w).nodes = 0 := by
      rintro w - - h0 rfl
      rwa [ncard_nodePairs] at h0
    have h0 : (Sym2.map φ.toEquiv '' (Cs c).nodePairs).ncard = 0 := by
      rw [nodePairs_eq_empty ((hdom Cs).1 hx), image_empty, ncard_empty]
    exact key c rfl h0 (hn ▸ h0) hc
  let : MulAction (graphSymmetries Γ) (starDomain M Γ q) :=
    { smul := fun a x => ⟨F a x, hmem a x x.2⟩
      one_smul := fun ⟨x, hx⟩ => Subtype.ext (by
        obtain ⟨Cs, rfl⟩ := hpt x
        exact hF 1 Cs Cs (isCarried_one Cs))
      mul_smul := fun a b ⟨x, hx⟩ => Subtype.ext (by
        obtain ⟨Cs, rfl⟩ := hpt x
        obtain ⟨Ds, hDs⟩ := exists_isCarried b.2 Cs
        obtain ⟨Es, hEs⟩ := exists_isCarried a.2 Ds
        show F (a * b) (pt Cs) = F a (F b (pt Cs))
        rw [hF b Cs Ds hDs, hF a Ds Es hEs]
        exact hF (a * b) Cs Es (hDs.trans b.2 hEs)) }
  have hsmul : ∀ (a : graphSymmetries Γ) (x : starDomain M Γ q),
      ((a • x : starDomain M Γ q) : ∀ v, M.space (Γ.genus v) (Γ.valence v)) = F a x :=
    fun _ _ => rfl
  have hcont : ContinuousConstSMul (graphSymmetries Γ) (starDomain M Γ q) :=
    ⟨fun a => ((F a).continuous.comp continuous_subtype_val).subtype_mk fun x => hmem a x x.2⟩
  refine ⟨graphSymmetries Γ, inferInstance, Fintype.ofFinite _, inferInstance, hcont,
    fun a ⟨x, hx⟩ => ?_, fun ⟨x, hx⟩ ⟨y, hy⟩ hxy => ?_⟩
  · obtain ⟨Cs, rfl⟩ := hpt x
    obtain ⟨Ds, hDs⟩ := exists_isCarried a.2 Cs
    obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
    obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_graph Γ) Ds
    show M.glueGraph Γ (F a (pt Cs)) = M.glueGraph Γ (pt Cs)
    rw [hF a Cs Ds hDs, hgl Ds D hD, hgl Cs C hC,
      mk_eq_mk_iff.2 (hDs.isomorphic a.2 hC hD)]
  · obtain ⟨Cs, rfl⟩ := hpt x
    obtain ⟨Ds, rfl⟩ := hpt y
    obtain ⟨C, hC⟩ := exists_isGluing (isGluingPattern_graph Γ) Cs
    obtain ⟨D, hD⟩ := exists_isGluing (isGluingPattern_graph Γ) Ds
    replace hxy : M.glueGraph Γ (pt Cs) = M.glueGraph Γ (pt Ds) := hxy
    rw [hgl Cs C hC, hgl Ds D hD] at hxy
    obtain ⟨a, ha, hcar⟩ := exists_isCarried_of_isomorphic hΓ ((hdom Cs).1 hx) ((hdom Ds).1 hy)
      hC hD (mk_eq_mk_iff.1 ((e g n).symm.injective hxy))
    exact ⟨⟨a, ha⟩, Subtype.ext (hF ⟨a, ha⟩ Cs Ds hcar)⟩

end StableMappingClass.Recon
