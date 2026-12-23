/-
The stable graph of a set of nodes and renumberings between graphs of one cut.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Maps.GraphCut.Gluing

/-!
# The graph of a cut

Any set of nodes of a stable curve is the set of edges of a stable graph along which the curve is
cut: the vertices are the parts into which the other nodes join the components.  Two graphs that
cut a curve at the same nodes differ by a renumbering of vertices and half-edges, and this carries
every cut along the one to a cut along the other.

## Main results

* `exists_graphCut`: the graph of a set of nodes.
* `GraphCut.exists_vertexEquiv`, `GraphCut.exists_slotEquiv`: the renumbering.
* `GraphCut.exists_transfer`: cuts go from one graph to the other.
* `GraphCut.inner_eq_empty_iff`: a vertex without inner nodes.
* `isGluing_of_isomorphic`: gluings are gluings of isomorphic curves.
-/

open Function Set Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

open scoped Classical in
/-- **Every set of nodes is the set of edges of a stable graph** cutting the curve. -/
theorem exists_graphCut (C : StableNodalCurve g n) {S : Set (Sym2 C.carrier)}
    (hS : S ⊆ C.nodePairs) :
    ∃ (Γ : StableGraph g n) (d : GraphCut Γ C), cutPairs d.point = S := by
  have := C.compactSpace
  have := ChartedSpace.locallyConnectedSpace ℂ C.carrier
  have : DiscreteTopology (ConnectedComponents C.carrier) :=
    ConnectedComponents.discreteTopology_iff.2 fun _ => isOpen_connectedComponent
  have := finite_connectedComponents_carrier C
  obtain ⟨x₀⟩ := C.connected.toNonempty.map Quot.out
  -- the parts
  let R : ConnectedComponents C.carrier → ConnectedComponents C.carrier → Prop := fun a b =>
    ∃ z ∈ C.nodePairs \ S, ∃ x ∈ z, ∃ y ∈ z, ConnectedComponents.mk x = a ∧
      ConnectedComponents.mk y = b
  obtain ⟨N₀, ⟨eQ⟩⟩ := Finite.exists_equiv_fin (Quot R)
  let V : C.carrier → Fin N₀ := fun x => eQ (Quot.mk R (ConnectedComponents.mk x))
  have hV : Continuous V :=
    (continuous_of_discreteTopology (f := fun K => eQ (Quot.mk R K))).comp
      ConnectedComponents.continuous_coe
  have hVS : ∀ z ∈ C.nodePairs \ S, ∀ x ∈ z, ∀ y ∈ z, V x = V y := fun z hz x hx y hy =>
    congrArg eQ (Quot.sound ⟨z, hz, x, hx, y, hy, rfl, rfl⟩)
  have hsurj : ∀ v, ∃ x, V x = v := fun v => by
    obtain ⟨a, rfl⟩ := eQ.surjective v
    obtain ⟨K, rfl⟩ := Quot.exists_rep a
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    exact ⟨x, rfl⟩
  have hconn : ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs \ S, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
      ∀ x y, V x = V y → F x = F y := by
    intro F hF hFS x y hxy
    have hcomp : ∀ a b, ConnectedComponents.mk a = ConnectedComponents.mk b → F a = F b :=
      fun a b hab => isPreconnected_connectedComponent.constant hF.continuousOn
        (ConnectedComponents.coe_eq_coe'.1 hab) mem_connectedComponent
    have hrel := Quot.eqvGen_exact (eQ.injective hxy)
    suffices h : ∀ K L, Relation.EqvGen R K L →
        ∀ a b, ConnectedComponents.mk a = K → ConnectedComponents.mk b = L → F a = F b from
      h _ _ hrel x y rfl rfl
    intro K L hKL
    induction hKL with
    | rel K L hKL =>
      obtain ⟨z, hz, u, hu, w, hw, rfl, rfl⟩ := hKL
      exact fun a b ha hb => (hcomp a u ha).trans ((hFS z hz u hu w hw).trans (hcomp b w hb).symm)
    | refl K => exact fun a b ha hb => hcomp a b (ha.trans hb.symm)
    | symm K L _ ih => exact fun a b ha hb => (ih b a hb ha).symm
    | trans K L M _ _ ih ih' =>
      intro a b ha hb
      obtain ⟨c, rfl⟩ := ConnectedComponents.surjective_coe L
      exact (ih a c ha rfl).trans (ih' c b rfl hb)
  -- the cut nodes
  obtain ⟨E, ⟨κ⟩⟩ := Finite.exists_equiv_fin
    {k : Fin C.nodes // s((C.node k).1, (C.node k).2) ∈ S}
  let p : Fin n ⊕ Fin E × Bool → C.carrier := Sum.elim C.mark fun q =>
    if q.2 then (C.node (κ.symm q.1).1).2 else (C.node (κ.symm q.1).1).1
  have hpinj : Injective p := C.injective_mark.sumElim
    (fun a b h => by
      have h' := C.injective_branch (a₁ := ((κ.symm a.1).1, a.2)) (a₂ := ((κ.symm b.1).1, b.2)) h
      simp only [Prod.mk.injEq] at h'
      exact Prod.ext (κ.symm.injective (Subtype.ext h'.1)) h'.2)
    fun i q => C.mark_ne_branch i ((κ.symm q.1).1, q.2)
  have hcut : cutPairs p = S := by
    refine Subset.antisymm (range_subset_iff.2 fun k => ?_) fun z hz => ?_
    · simpa [p] using (κ.symm k).2
    · obtain ⟨k, rfl⟩ := hS hz
      exact ⟨κ ⟨k, hz⟩, by simp [p]⟩
  have hsub : cutPairs p ⊆ C.nodePairs := hcut ▸ hS
  have hVp : ∀ z ∈ C.nodePairs \ cutPairs p, ∀ x ∈ z, ∀ y ∈ z, V x = V y := hcut ▸ hVS
  -- genera
  let gen : Fin N₀ → ℕ := fun v => (genusDefect V v + (innerPairs C S V v).ncard + 1).toNat
  have hgen : ∀ v, (gen v : ℤ) = genusDefect V v + (innerPairs C S V v).ncard + 1 := fun v => by
    obtain ⟨x, rfl⟩ := hsurj v
    exact Int.toNat_of_nonneg (genusDefect_add_ncard_nonneg C hV hVS hconn x)
  have hspec : ∀ v, fibreEuler C V v =
      2 * (gen v : ℤ) - 2 + Nat.card {s // V (p s) = v} := fun v => by
    rw [fibreEuler, ncard_special_fibre C hpinj (fun _ => rfl) hsub hVp, hcut, hgen]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hpos : ∀ v, 1 ≤ fibreEuler C V v := fun v => by
    have hh : ∀ x : C.carrier, 1 ≤ 2 * (Surface.genus (connectedComponent x) : ℤ) - 2 +
        ((range C.mark ∪ C.branchSet) ∩ connectedComponent x).ncard := fun x => by
      have := three_le_genus_add_ncard C x
      omega
    have := Fintype.ofFinite (ConnectedComponents C.carrier)
    rw [fibreEuler_eq_sum C hV v (fun K =>
        2 * (Surface.genus {y // ConnectedComponents.mk y = K} : ℤ)
      - 2 + ((range C.mark ∪ C.branchSet) ∩ ConnectedComponents.mk ⁻¹' {K}).ncard) fun x => by
        rw [genus_component, connectedComponents_preimage_singleton],
      finsum_mem_eq_toFinset_sum]
    obtain ⟨x, hx⟩ := hsurj v
    refine le_trans ?_ (Finset.single_le_sum (a := ConnectedComponents.mk x) (fun K _ => ?_) ?_)
    · rw [genus_component, connectedComponents_preimage_singleton]
      exact hh x
    · obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe K
      rw [genus_component, connectedComponents_preimage_singleton]
      exact zero_le_one.trans (hh y)
    · exact mem_toFinset.2 ⟨x, hx, rfl⟩
  have htotal : ∑ v, gen v + E + 1 = g + N₀ := by
    have hfin : ∀ v, Finite (ConnectedComponents (fibreOpen C hV v)) :=
      finite_connectedComponents_fibreOpen C hV
    have he : ∀ v, IsOpenEmbedding (Subtype.val : fibreOpen C hV v → C.carrier) :=
      fun v => (fibreOpen C hV v).isOpen.isOpenEmbedding_subtypeVal
    obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition he (bijective_fibreOpen C hV)
    have hdef : ∀ v, genusDefect V v = _ :=
      fun v => genusDefect_eq_of_partition he (bijective_fibreOpen C hV) (fun w x => x.2) v
    have hinner : ∑ v, (innerPairs C S V v).ncard = (C.nodePairs \ S).ncard := by
      rw [← finsum_eq_sum_of_fintype, ← ncard_iUnion_of_finite
        (fun v => (finite_range _).subset fun z hz => hz.1.1) fun v w hvw =>
          disjoint_left.2 fun z hz hz' => ?_]
      · refine congrArg ncard (Subset.antisymm (iUnion_subset fun v z hz => hz.1) fun z hz => ?_)
        induction z using Sym2.ind with
        | h a b =>
          exact mem_iUnion.2 ⟨V a, hz, fun c hc => hVS _ hz c hc a (Sym2.mem_mk_left a b)⟩
      · induction z using Sym2.ind with
        | h a b =>
          exact hvw ((hz.2 a (Sym2.mem_mk_left a b)).symm.trans (hz'.2 a (Sym2.mem_mk_left a b)))
    have hE : S.ncard = E := by
      rw [← hcut, cutPairs, ← Nat.card_coe_set_eq, Nat.card_range_of_injective, Nat.card_fin]
      intro a b h
      refine κ.symm.injective (Subtype.ext (nodePair_injective C ?_))
      simpa [p] using h
    have hdiff := ncard_sdiff_add_ncard_of_subset hS (finite_range _)
    rw [ncard_nodePairs, hE, ← hinner] at hdiff
    have hg := C.genus_eq
    rw [hsum, hcc, ← hdiff] at hg
    have hadd : ((∑ v, gen v : ℕ) : ℤ) = ((∑ v, ∑ᶠ K : ConnectedComponents (fibreOpen C hV v),
        Surface.genus {x // ConnectedComponents.mk x = K} : ℕ) : ℤ) -
          (∑ v, Nat.card (ConnectedComponents (fibreOpen C hV v)) : ℕ) +
          (∑ v, (innerPairs C S V v).ncard : ℕ) + N₀ := by
      rw [Nat.cast_sum, Nat.cast_sum, Nat.cast_sum, Nat.cast_sum]
      simp only [hgen, hdef, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_one]
    omega
  have hendp : ∀ s : Fin n ⊕ Fin E × Bool, V (p s) =
      Sum.elim (fun j => V (C.mark j)) (fun q => V (p (Sum.inr (q.1, q.2)))) s := fun s => by
    cases s <;> rfl
  let Γ : StableGraph g n :=
    Recon.Cut.ofIncidence N₀ E gen (fun k b => V (p (Sum.inr (k, b)))) (fun j => V (C.mark j))
      (Fin.pos (V x₀)) (fun v w => by
        obtain ⟨x, rfl⟩ := hsurj v
        obtain ⟨y, rfl⟩ := hsurj w
        set rel : Fin N₀ → Fin N₀ → Prop :=
          Recon.Cut.Adjacent fun k b => V (p (Sum.inr (k, b)))
        have := constant_of_eq_on_nodePairs C
          (F := fun u => decide (Relation.EqvGen rel (V x) (V u)))
          ((continuous_of_discreteTopology
            (f := fun a => decide (Relation.EqvGen rel (V x) a))).comp hV)
          (fun z hz a ha b hb => by
            refine decide_eq_decide.2 ?_
            suffices h : Relation.EqvGen rel (V a) (V b) from
              ⟨fun h' => h'.trans _ _ _ h, fun h' => h'.trans _ _ _ h.symm⟩
            by_cases hzS : z ∈ S
            · obtain ⟨k, rfl⟩ := hcut.ge hzS
              rcases Sym2.mem_iff.1 ha with rfl | rfl <;> rcases Sym2.mem_iff.1 hb with rfl | rfl
              exacts [.refl _, .rel _ _ ⟨k, rfl, rfl⟩, (Relation.EqvGen.rel _ _ ⟨k, rfl, rfl⟩).symm,
                .refl _]
            · rw [hVS z ⟨hz, hzS⟩ a ha b hb]
              exact .refl _) x y
        exact of_decide_eq_true (this.symm.trans (decide_eq_true (.refl _)))) htotal fun v => by
        have h := hspec v
        have := hpos v
        rw [Nat.card_congr
            (Equiv.subtypeEquivRight fun t => Iff.of_eq (congrArg (· = v) (hendp t))),
          Nat.card_eq_fintype_card] at h
        omega
  have hslot : ∀ s : Γ.Slot, V (p s) = Γ.slotVertex s := fun s => by cases s <;> rfl
  refine ⟨Γ, { vertex := V, continuous_vertex := hV, point := p, injective_point := hpinj,
               point_leg := fun _ => rfl, vertex_point := hslot, cut_subset := hsub,
               vertex_eq := hVp, connected := hcut ▸ hconn,
               fibreEuler_eq := fun v => ?_ }, hcut⟩
  exact (hspec v).trans (congrArg (fun m : ℕ => 2 * (Γ.genus v : ℤ) - 2 + m)
    ((Nat.card_congr (Equiv.subtypeEquivRight fun t =>
      Iff.of_eq (congrArg (· = v) (hslot t)))).trans (natCard_slotVertex Γ v)))

/-- A curve isomorphic to a gluing is one. -/
theorem isGluing_of_isomorphic {ι : Type} {gs ns : ι → ℕ} {Cs : ∀ v, StableNodalCurve (gs v) (ns v)}
    {joins : Set (Sym2 (Σ v, Fin (ns v)))} {leg : Fin n → Σ v, Fin (ns v)}
    {C D : StableNodalCurve g n} (hC : C.IsGluing Cs joins leg) (h : Isomorphic C D) :
    D.IsGluing Cs joins leg := by
  obtain ⟨e, he⟩ := h
  obtain ⟨hcov, i, hi, hb, hn, hm⟩ := hC
  refine ⟨hcov, fun v => e.toEquiv ∘ i v, fun v => ⟨e.mdifferentiable_toFun.comp (hi v).1,
    (biholHomeomorph e).isOpenEmbedding.comp (hi v).2⟩, e.toEquiv.bijective.comp hb, ?_,
    fun j => (he.2 j).trans (congrArg e.toEquiv (hm j))⟩
  rw [← he.1, hn, image_union, image_iUnion]
  simp only [← image_comp, comp_def, Sym2.map_map]

namespace GraphCut

variable {C C₂ : StableNodalCurve g n} {Γ Γ' : StableGraph g n}

/-- The mark of a leg lies at its vertex. -/
theorem vertex_mark (d : GraphCut Γ C) (j : Fin n) : d.vertex (C.mark j) = Γ.legVertex j := by
  rw [← d.point_leg, d.vertex_point]
  rfl

/-- A vertex has no inner nodes exactly when the node pairs meeting it are all cut. -/
theorem inner_eq_empty_iff (d : GraphCut Γ C) (v : Fin Γ.numVertices) :
    d.inner v = ∅ ↔ ∀ z ∈ C.nodePairs, ∀ x ∈ z, d.vertex x = v → z ∈ cutPairs d.point := by
  refine ⟨fun h z hz x hx hxv => ?_, fun h => eq_empty_of_forall_notMem fun z hz => ?_⟩
  · by_contra hzc
    exact h.le ⟨⟨hz, hzc⟩, fun c hc => (d.vertex_eq z ⟨hz, hzc⟩ c hc x hx).trans hxv⟩
  · induction z using Sym2.ind with
    | h a b => exact hz.1.2 (h _ hz.1.1 a (Sym2.mem_mk_left a b) (hz.2 a (Sym2.mem_mk_left a b)))

/-- **Graphs cutting at the same nodes have corresponding vertices.** -/
theorem exists_vertexEquiv (d : GraphCut Γ C) (d' : GraphCut Γ' C)
    (hcut : cutPairs d'.point = cutPairs d.point) :
    ∃ π : Fin Γ.numVertices ≃ Fin Γ'.numVertices, ∀ x, d'.vertex x = π (d.vertex x) := by
  classical
  choose a ha using d.exists_vertex_eq
  have key : ∀ x, d'.vertex x = d'.vertex (a (d.vertex x)) := fun x => by
    have h := d.connected (fun u => decide (d'.vertex u = d'.vertex x))
      ((continuous_of_discreteTopology (f := fun v => decide (v = d'.vertex x))).comp
        d'.continuous_vertex)
      (fun z hz u hu w hw => by rw [d'.vertex_eq z (hcut ▸ hz) u hu w hw])
      x (a (d.vertex x)) (ha _).symm
    simp only [decide_true] at h
    exact (of_decide_eq_true h.symm).symm
  refine ⟨Equiv.ofBijective (fun v => d'.vertex (a v)) ⟨fun v w h => ?_, fun v => ?_⟩, key⟩
  · have h' := d'.connected (fun u => decide (d.vertex u = v))
      ((continuous_of_discreteTopology (f := fun v' => decide (v' = v))).comp d.continuous_vertex)
      (fun z hz u hu b hb => by rw [d.vertex_eq z (hcut ▸ hz) u hu b hb]) (a v) (a w) h
    rw [ha, ha, decide_eq_true rfl] at h'
    exact (of_decide_eq_true h'.symm).symm
  · obtain ⟨x, rfl⟩ := d'.exists_vertex_eq v
    exact ⟨_, (key x).symm⟩

/-- The points of the legs and half-edges are those of the other graph. -/
theorem range_point_subset (d : GraphCut Γ C) (d' : GraphCut Γ' C)
    (hcut : cutPairs d'.point = cutPairs d.point) : range d'.point ⊆ range d.point := by
  rintro _ ⟨j | ⟨k, b⟩, rfl⟩
  · exact ⟨Sum.inl j, (d.point_leg j).trans (d'.point_leg j).symm⟩
  · obtain ⟨z, hz, hzm⟩ := exists_mem_cutPairs d'.point k b
    obtain ⟨l, rfl⟩ := hcut.le hz
    rcases Sym2.mem_iff.1 hzm with h | h <;> exact ⟨_, h.symm⟩

/-- **Graphs cutting at the same nodes have corresponding legs and half-edges.** -/
theorem exists_slotEquiv (d : GraphCut Γ C) (d' : GraphCut Γ' C)
    (hcut : cutPairs d'.point = cutPairs d.point) :
    ∃ β : Γ'.Slot ≃ Γ.Slot, ∀ s, d.point (β s) = d'.point s := by
  choose β hβ using fun s => range_point_subset d d' hcut (mem_range_self s)
  refine ⟨Equiv.ofBijective β ⟨fun s t h => d'.injective_point (by rw [← hβ, ← hβ, h]),
    fun t => ?_⟩, hβ⟩
  obtain ⟨s, hs⟩ := range_point_subset d' d hcut.symm (mem_range_self t)
  exact ⟨s, d.injective_point ((hβ s).trans hs)⟩

/-- **Cuts go from one graph to the other.** -/
theorem exists_transfer (d : GraphCut Γ C) (d' : GraphCut Γ' C)
    (hcut : cutPairs d'.point = cutPairs d.point) (d₂ : GraphCut Γ C₂) :
    ∃ d₂' : GraphCut Γ' C₂, cutPairs d₂'.point = cutPairs d₂.point ∧
      ∀ x y, d₂'.vertex x = d₂'.vertex y ↔ d₂.vertex x = d₂.vertex y := by
  obtain ⟨π, hπ⟩ := exists_vertexEquiv d d' hcut
  obtain ⟨β, hβ⟩ := exists_slotEquiv d d' hcut
  have hleg : ∀ j, β (Sum.inl j) = Sum.inl j := fun j =>
    d.injective_point ((hβ _).trans ((d'.point_leg j).trans (d.point_leg j).symm))
  have hSym : ∀ k l, s(d'.point (Sum.inr (k, false)), d'.point (Sum.inr (k, true))) =
      s(d.point (Sum.inr (l, false)), d.point (Sum.inr (l, true))) →
      s(d₂.point (β (Sum.inr (k, false))), d₂.point (β (Sum.inr (k, true)))) =
        s(d₂.point (Sum.inr (l, false)), d₂.point (Sum.inr (l, true))) := fun k l h => by
    rw [← hβ, ← hβ, ← Sym2.map_mk, ← Sym2.map_mk (f := d.point)] at h
    exact congrArg (Sym2.map d₂.point) (Sym2.map.injective d.injective_point h)
  have hcut₂ : cutPairs (d₂.point ∘ β) = cutPairs d₂.point := by
    ext z
    constructor
    · rintro ⟨k, rfl⟩
      obtain ⟨l, hl⟩ := hcut.le (mem_range_self k)
      exact ⟨l, (hSym k l hl.symm).symm⟩
    · rintro ⟨l, rfl⟩
      obtain ⟨k, hk⟩ := hcut.ge (mem_range_self l)
      exact ⟨k, hSym k l hk⟩
  have hfib : ∀ {D : StableNodalCurve g n} (V : D.carrier → Fin Γ.numVertices)
      (v : Fin Γ.numVertices),
      fibreEuler D (π ∘ V) (π v) = fibreEuler D V v := fun V v => by
    simp [fibreEuler, genusDefect, preimage_comp, π.injective.preimage_image,
      ← image_singleton]
  refine ⟨{ vertex := π ∘ d₂.vertex
            continuous_vertex := continuous_of_discreteTopology.comp d₂.continuous_vertex
            point := d₂.point ∘ β
            injective_point := d₂.injective_point.comp β.injective
            point_leg := fun j => by rw [comp_apply, hleg, d₂.point_leg]
            vertex_point := fun s => by
              rw [comp_apply, comp_apply, d₂.vertex_point, ← d.vertex_point, hβ, ← hπ,
                d'.vertex_point]
            cut_subset := hcut₂ ▸ d₂.cut_subset
            vertex_eq := fun z hz x hx y hy =>
              congrArg π (d₂.vertex_eq z (hcut₂ ▸ hz) x hx y hy)
            connected := fun F hF hFP x y h =>
              d₂.connected F hF (hcut₂ ▸ hFP) x y (π.injective h)
            fibreEuler_eq := fun v => ?_ }, hcut₂, fun x y => π.injective.eq_iff⟩
  obtain ⟨v, rfl⟩ := π.surjective v
  rw [← d'.fibreEuler_eq, show d'.vertex = π ∘ d.vertex from funext hπ, hfib, hfib,
    d.fibreEuler_eq, d₂.fibreEuler_eq]

end GraphCut

end StableMappingClass.Moduli
