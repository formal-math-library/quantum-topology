/-
Curves with a node are values of the gluing maps.
-/
import Canon.AlgebraicGeometry.Moduli.StableCurve.DeligneMumford
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Components
import Canon.Lemmas.StableMappingClass.Moduli.Maps.ModuliMaps
import Canon.Lemmas.StableMappingClass.Moduli.Maps.Stabilisation
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# The boundary of the moduli spaces

Cutting a stable curve at one node leaves one stable curve with two more marked points, when the
other nodes still connect it, or two stable curves otherwise.  So the classes of curves with a
node lie in the boundary of the intersection data of the Deligne–Mumford spaces; in a locally
path connected moduli space a path then joins every point to the boundary as soon as every
nonempty clopen set contains such a class.

## Main results

* `StableMappingClass.Moduli.card_connectedComponents_le_ncard_add_one`: connecting takes pairs.
* `StableMappingClass.Moduli.exists_gluingMaps_of_separated`,
  `StableMappingClass.Moduli.exists_gluingMaps_nonseparating`: the cuts at a given pair.
* `StableMappingClass.Moduli.exists_isGluing_of_separated`: the cut at a node that separates.
* `StableMappingClass.Moduli.exists_isGluing_of_nodes_ne_zero`: the cut at a node.
* `StableMappingClass.Moduli.exists_boundary_joined`: paths to the boundary.
* `StableMappingClass.Moduli.exists_boundary_joined_succ`: paths to the boundary with one more
  marked point.
-/

open Function Set Topology Filter
open scoped Manifold

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- **Connecting takes pairs**: a compact surface connected through a finite set of pairs of
points has at most one component more than there are pairs. -/
theorem card_connectedComponents_le_ncard_add_one {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [CompactSpace X] [Nonempty X] {P : Set (Sym2 X)} (hP : P.Finite)
    (hconn : ∀ F : X → Bool, Continuous F → (∀ z ∈ P, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
      ∀ x y, F x = F y) :
    Nat.card (ConnectedComponents X) ≤ P.ncard + 1 := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ X
  have : DiscreteTopology (ConnectedComponents X) :=
    ConnectedComponents.discreteTopology_iff.2 fun x => isOpen_connectedComponent
  have : Finite (ConnectedComponents X) := finite_of_compact_of_discrete
  set G := SimpleGraph.fromEdgeSet (Sym2.map ConnectedComponents.mk '' P) with hG
  have hpre : G.Preconnected := fun K L => by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe K
    obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe L
    have h := hconn (fun u => decide (G.Reachable (ConnectedComponents.mk x)
      (ConnectedComponents.mk u)))
      (continuous_of_discreteTopology
          (f := fun K => decide (G.Reachable (ConnectedComponents.mk x) K))
        |>.comp ConnectedComponents.continuous_coe) (fun z hz u hu w hw => ?_) x y
    · exact of_decide_eq_true (h.symm.trans (decide_eq_true (SimpleGraph.Reachable.refl _)))
    · refine decide_eq_decide.2 ?_
      rcases eq_or_ne (ConnectedComponents.mk u) (ConnectedComponents.mk w) with he | he
      · rw [he]
      · have hz' : z = s(u, w) := (Sym2.mem_and_mem_iff fun h => he (congrArg _ h)).1 ⟨hu, hw⟩
        have hadj : G.Adj (ConnectedComponents.mk u) (ConnectedComponents.mk w) :=
          (SimpleGraph.fromEdgeSet_adj _).2 ⟨⟨z, hz, by rw [hz', Sym2.map_mk]⟩, he⟩
        exact ⟨fun h => h.trans hadj.reachable, fun h => h.trans hadj.symm.reachable⟩
  have : Nonempty (ConnectedComponents X) := ‹Nonempty X›.map ConnectedComponents.mk
  refine (SimpleGraph.Connected.card_vert_le_card_edgeSet_add_one ⟨hpre⟩).trans
    (Nat.add_le_add_right ?_ 1)
  rw [hG, SimpleGraph.edgeSet_fromEdgeSet, Nat.card_coe_set_eq]
  exact (ncard_le_ncard sdiff_subset (hP.image _)).trans (ncard_image_le hP)

/-- A curve with its marks permuted. -/
theorem exists_relabelled (C : StableNodalCurve g n) (σ : Equiv.Perm (Fin n)) :
    ∃ (C' : StableNodalCurve g n) (f : RiemannSurface.Biholomorph C.carrier C'.carrier),
      Sym2.map f.toEquiv '' C.nodePairs = C'.nodePairs ∧
        (∀ j, C'.mark j = f.toEquiv (C.mark (σ j))) ∧
        C.IsGluing (ι := Unit) (fun _ => C') ∅ fun j => ⟨(), σ.symm j⟩ := by
  have := C.compactSpace
  obtain ⟨q⟩ := C.connected.toNonempty
  have : Nonempty C.carrier := ⟨q.out⟩
  obtain ⟨C', f, hP, hm⟩ := exists_stableNodalCurve g C.nodePairs (finite_range _)
    (fun z hz => not_isDiag_of_mem_nodePairs hz)
    (fun z hz z' hz' x hx hx' => eq_of_mem_nodePairs hz hz' hx hx') (C.mark ∘ σ)
    (C.injective_mark.comp σ.injective)
    (fun i z hz h => mark_notMem_branchSet C (σ i) (mem_branchSet_iff.2 ⟨z, hz, h⟩))
    (fun F hF h => constant_of_eq_on_nodePairs C hF h)
    (by rw [ncard_nodePairs]; exact C.genus_eq) fun x => by
      rw [σ.surjective.range_comp,
        show {y | ∃ z ∈ C.nodePairs, y ∈ z} = C.branchSet from
          Set.ext fun y => mem_branchSet_iff.symm]
      exact three_le_genus_add_ncard C x
  refine ⟨C', f, hP, hm, (isGluingPattern_relabel g σ).covers, fun _ => f.toEquiv.symm,
    fun _ => ⟨f.mdifferentiable_invFun, (biholHomeomorph f).symm.isOpenEmbedding⟩,
    ⟨fun p q h => Sigma.ext rfl (heq_of_eq (f.toEquiv.symm.injective h)),
      fun x => ⟨⟨(), f.toEquiv x⟩, f.toEquiv.symm_apply_apply x⟩⟩, ?_, fun j => ?_⟩
  · rw [image_empty, union_empty, iUnion_const, ← hP, ← image_comp]
    simp [Sym2.map_map]
  · simp [hm]

/-- The other pairs of a curve at a node. -/
theorem nodePairs_eq_insert (C : StableNodalCurve g n) (k : Fin C.nodes) :
    C.nodePairs = insert s((C.node k).1, (C.node k).2)
        (C.nodePairs \ {s((C.node k).1, (C.node k).2)}) ∧
      (C.nodePairs \ {s((C.node k).1, (C.node k).2)}).ncard + 1 = C.nodes := by
  have hk : s((C.node k).1, (C.node k).2) ∈ C.nodePairs := mem_range_self k
  have hfin : C.nodePairs.Finite := finite_range _
  exact ⟨(insert_sdiff_self_of_mem hk).symm,
    by rw [ncard_sdiff_singleton_add_one hk hfin, ncard_nodePairs]⟩

/-- **Cutting at a pair that does not separate**: the surface without the pair, its two points
marked last, is a stable curve, and the pair joins its last two marks. -/
theorem exists_gluingMaps_nonseparating (C : StableNodalCurve g n) {a b : C.carrier}
    (hab' : s(a, b) ∈ C.nodePairs)
    (hconn : ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs \ {s(a, b)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
      ∀ x y, F x = F y) :
    ∃ g', g' + 1 = g ∧ ∃ (C₀ : StableNodalCurve g' (n + 2)) (i : C₀.carrier → C.carrier),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i ∧ IsOpenEmbedding i ∧ Bijective i ∧
        C.nodePairs = Sym2.map i '' C₀.nodePairs ∪ {s(a, b)} ∧
          i (C₀.mark (Fin.last n).castSucc) = a ∧ i (C₀.mark (Fin.last (n + 1))) = b ∧
            ∀ j, i (C₀.mark j.castSucc.castSucc) = C.mark j := by
  have := C.compactSpace
  have : Nonempty C.carrier := ⟨a⟩
  have hins : C.nodePairs = insert s(a, b) (C.nodePairs \ {s(a, b)}) :=
    (insert_sdiff_self_of_mem hab').symm
  have hcard := (ncard_sdiff_singleton_add_one hab' (finite_range _)).trans (ncard_nodePairs C)
  set P := C.nodePairs \ {s(a, b)}
  have hPf : P.Finite := (finite_range _).sdiff
  have hle := card_connectedComponents_le_ncard_add_one hPf hconn
  have hgen := C.genus_eq
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
  have hab : a ≠ b := fun h =>
    not_isDiag_of_mem_nodePairs (C := C) hab' (Sym2.mk_isDiag_iff.2 h)
  have hmem : ∀ x ∈ s(a, b), x ∈ C.branchSet := fun x hx =>
    mem_branchSet_iff.2 ⟨_, hab', hx⟩
  have ha : a ∉ range C.mark := fun ⟨j, hj⟩ =>
    mark_notMem_branchSet C j (hj ▸ hmem a (Sym2.mem_mk_left _ _))
  have hb : b ∉ range (Fin.snoc C.mark a) := by
    rw [Fin.range_snoc, mem_insert_iff, not_or]
    exact ⟨hab.symm, fun ⟨j, hj⟩ => mark_notMem_branchSet C j (hj ▸ hmem b (Sym2.mem_mk_right _ _))⟩
  have hoff : ∀ z ∈ P, ∀ x ∈ s(a, b), x ∉ z := fun z hz x hx hxz =>
    hz.2 (eq_of_mem_nodePairs hz.1 hab' hxz hx)
  obtain ⟨C₀, e, hPe, hm⟩ := exists_stableNodalCurve g' P hPf
    (fun z hz => not_isDiag_of_mem_nodePairs hz.1)
    (fun z hz z' hz' x hx hx' => eq_of_mem_nodePairs hz.1 hz'.1 hx hx')
    (Fin.snoc (Fin.snoc C.mark a) b)
    (Fin.snoc_injective_iff.2 ⟨Fin.snoc_injective_iff.2 ⟨C.injective_mark, ha⟩, hb⟩)
    (fun i z hz => by
      induction i using Fin.lastCases with
      | last => rw [Fin.snoc_last]; exact hoff z hz b (Sym2.mem_mk_right _ _)
      | cast i =>
        rw [Fin.snoc_castSucc]
        induction i using Fin.lastCases with
        | last => rw [Fin.snoc_last]; exact hoff z hz a (Sym2.mem_mk_left _ _)
        | cast i =>
          rw [Fin.snoc_castSucc]
          exact fun h => mark_notMem_branchSet C i (mem_branchSet_iff.2 ⟨z, hz.1, h⟩))
    hconn (by omega) fun x => by
      refine (three_le_genus_add_ncard C x).trans (le_of_eq ?_)
      congr 2
      refine congrArg (· ∩ _) (Set.ext fun y => ?_)
      rw [Fin.range_snoc, Fin.range_snoc, mem_union, mem_union, mem_insert_iff, mem_insert_iff,
        mem_branchSet_iff, hins]
      simp only [mem_ofPred_eq, mem_insert_iff, exists_eq_or_imp, Sym2.mem_iff]
      tauto
  have key : ∀ i, e.toEquiv.symm (C₀.mark i) = (Fin.snoc (Fin.snoc C.mark a) b :
      Fin (n + 2) → C.carrier) i := fun i => by rw [hm, e.toEquiv.symm_apply_apply]
  refine ⟨g', rfl, C₀, e.toEquiv.symm, e.mdifferentiable_invFun,
    (biholHomeomorph e).symm.isOpenEmbedding, e.toEquiv.symm.bijective, ?_, by simp [key],
    by simp [key], fun j => by simp [key]⟩
  rw [← hPe, ← image_comp, union_singleton]
  simp [Sym2.map_map]
  exact hins

/-- **Cutting at a node that does not separate.** -/
theorem exists_isGluing_nonseparating (C : StableNodalCurve g n) (k : Fin C.nodes)
    (hconn : ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs \ {s((C.node k).1, (C.node k).2)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
      ∀ x y, F x = F y) :
    ∃ g', g' + 1 = g ∧ ∃ C₀ : StableNodalCurve g' (n + 2), C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      fun j => ⟨(), j.castSucc.castSucc⟩ := by
  obtain ⟨g', hg, C₀, i, hi, hio, hib, hP, ha, hb, hm⟩ :=
    exists_gluingMaps_nonseparating C (mem_range_self k) hconn
  refine ⟨g', hg, C₀, (isGluingPattern_nonsep hg).covers, fun _ => i, fun _ => ⟨hi, hio⟩,
    ⟨fun p q h => Sigma.ext rfl (heq_of_eq (hib.1 h)),
      fun x => (hib.2 x).elim fun y hy => ⟨⟨(), y⟩, hy⟩⟩, ?_, fun j => (hm j).symm⟩
  rw [iUnion_const, image_singleton, Sym2.map_mk, hP]
  simp only [ha, hb]

/-- **Cutting at a node that separates**: a continuous two-valued function that tells apart the
branches of one node alone, and the marks in the order of their labels, cuts the curve in two. -/
theorem exists_gluingMaps_of_separated (C : StableNodalCurve g n) {a b : C.carrier}
    (hab : s(a, b) ∈ C.nodePairs) (F : C.carrier → Bool) (hF : Continuous F)
    (hFP : ∀ z ∈ C.nodePairs \ {s(a, b)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y)
    (hFk : ∀ v, F (if v then b else a) = v) {ns : Bool → ℕ} (hn : ns false + ns true = n)
    (hm : ∀ j, F (C.mark j) = (sepLeg ns hn j).1) :
    ∃ (gs : Bool → ℕ) (_ : gs false + gs true = g)
      (Cs : ∀ v, StableNodalCurve (gs v) (ns v + 1)) (i : ∀ v, (Cs v).carrier → C.carrier),
      (∀ v, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (i v) ∧ IsOpenEmbedding (i v) ∧ range (i v) = F ⁻¹' {v}) ∧
        C.nodePairs = (⋃ v, Sym2.map (i v) '' (Cs v).nodePairs) ∪ {s(a, b)} ∧
          (∀ v, i v ((Cs v).mark (Fin.last _)) = if v then b else a) ∧
            ∀ j, C.mark j = i (sepLeg ns hn j).1 ((Cs _).mark (sepLeg ns hn j).2) := by
  classical
  have := C.compactSpace
  have hins : C.nodePairs = insert s(a, b) (C.nodePairs \ {s(a, b)}) :=
    (insert_sdiff_self_of_mem hab).symm
  have hcard := (ncard_sdiff_singleton_add_one hab (finite_range _)).trans (ncard_nodePairs C)
  set P' := C.nodePairs \ {s(a, b)}
  let U : Bool → TopologicalSpace.Opens C.carrier := fun v =>
    ⟨F ⁻¹' {v}, (isOpen_discrete _).preimage hF⟩
  let i : ∀ v, U v → C.carrier := fun v => Subtype.val
  have hcl : ∀ v, IsClosed (U v : Set C.carrier) := fun v =>
    (isClosed_discrete ({v} : Set Bool)).preimage hF
  have : ∀ v, CompactSpace (U v) := fun v => isCompact_iff_compactSpace.1 (hcl v).isCompact
  let pt : ∀ v, U v := fun v => ⟨if v then b else a, hFk v⟩
  have : ∀ v, Nonempty (U v) := fun v => ⟨pt v⟩
  have he : ∀ v, IsOpenEmbedding (i v) := fun v => (U v).isOpen.isOpenEmbedding_subtypeVal
  have hb : Bijective fun p : Σ v, U v => i p.1 p.2 := by
    refine ⟨?_, fun x => ⟨⟨F x, x, rfl⟩, rfl⟩⟩
    rintro ⟨v, x, hx⟩ ⟨w, y, hy⟩ (rfl : x = y)
    obtain rfl : v = w := hx.symm.trans hy
    rfl
  let P : ∀ v, Set (Sym2 (U v)) := fun v => Sym2.map (i v) ⁻¹' P'
  have hinj : ∀ v, Injective (Sym2.map (i v)) := fun v => Sym2.map.injective Subtype.val_injective
  have hPfin : ∀ v, (P v).Finite := fun v => (finite_range _).sdiff.preimage (hinj v).injOn
  have hsplit : ∀ z ∈ P', ∀ x ∈ z, ∃ w ∈ P (F x), Sym2.map (i (F x)) w = z := by
    intro z hz x hx
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.1 hx
    refine ⟨s(⟨x, rfl⟩, ⟨y, (hFP _ hz x (Sym2.mem_mk_left _ _) y (Sym2.mem_mk_right _ _)).symm⟩),
      ?_, rfl⟩
    exact hz
  have hPU : P' = ⋃ v, Sym2.map (i v) '' P v := by
    refine Subset.antisymm (fun z hz => ?_) (iUnion_subset fun v => image_preimage_subset _ _)
    induction z using Sym2.ind with
    | h x y =>
      obtain ⟨w, hw, hwz⟩ := hsplit _ hz x (Sym2.mem_mk_left _ _)
      exact mem_iUnion.2 ⟨F x, w, hw, hwz⟩
  -- each side is connected through its pairs
  have hconn : ∀ v, ∀ G : U v → Bool, Continuous G →
      (∀ z ∈ P v, ∀ x ∈ z, ∀ y ∈ z, G x = G y) → ∀ x y, G x = G y := by
    intro v G hG hGP
    let H : C.carrier → Bool := fun x => if h : F x = v then G ⟨x, h⟩ else G (pt v)
    have hH : ∀ x (h : F x = v), H x = G ⟨x, h⟩ := fun x h => dif_pos h
    have hH' : ∀ x, F x ≠ v → H x = G (pt v) := fun x h => dif_neg h
    have hcont : Continuous H := by
      refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_isOpen_fiber).2 fun c => ?_)
      have : H ⁻¹' {c} = i v '' (G ⁻¹' {c}) ∪
          (if c = G (pt v) then (U v : Set C.carrier)ᶜ else ∅) := by
        ext x
        by_cases hx : F x = v
        · simp [i, U, H, hx]
        · simp [i, U, H, hx, eq_comm (a := c)]
      rw [this]
      refine ((he v).isOpenMap _ ((isOpen_discrete _).preimage hG)).union ?_
      split_ifs
      exacts [(hcl v).isOpen_compl, isOpen_empty]
    have hconst := constant_of_eq_on_nodePairs C hcont fun z hz x hx y hy => by
      rw [hins] at hz
      rcases mem_insert_iff.1 hz with rfl | hz
      · have hab : ∀ x ∈ s(a, b), H x = G (pt v) := fun x hx => by
          by_cases h : F x = v
          · rw [hH x h]
            refine congrArg G (Subtype.ext ?_)
            rcases Sym2.mem_iff.1 hx with rfl | rfl
            · obtain rfl : false = v := (hFk false).symm.trans h
              rfl
            · obtain rfl : true = v := (hFk true).symm.trans h
              rfl
          · exact hH' x h
        rw [hab x hx, hab y hy]
      · by_cases h : F x = v
        · subst h
          obtain ⟨w, hw, rfl⟩ := hsplit z hz x hx
          obtain ⟨x', hx', hxx⟩ := Sym2.mem_map.1 hx
          obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.1 hy
          rw [hH x rfl, hH (i _ y') y'.2]
          exact (congrArg G (Subtype.ext hxx.symm)).trans (hGP w hw x' hx' y' hy')
        · rw [hH' x h, hH' y fun hy' => h ((hFP z hz x hx y hy).trans hy')]
    intro x y
    rw [← hH x x.2, ← hH y y.2]
    exact hconst _ _
  have : ∀ v, LocallyConnectedSpace (U v) := fun v => ChartedSpace.locallyConnectedSpace ℂ (U v)
  have : ∀ v, DiscreteTopology (ConnectedComponents (U v)) := fun v =>
    ConnectedComponents.discreteTopology_iff.2 fun x => isOpen_connectedComponent
  have : ∀ v, Finite (ConnectedComponents (U v)) := fun v => finite_of_compact_of_discrete
  obtain ⟨hsum, hcc⟩ := sum_genus_and_card_of_partition he hb
  have hle := fun v => card_connectedComponents_le_ncard_add_one (hPfin v) (hconn v)
  let gs : Bool → ℕ := fun v => (∑ᶠ K : ConnectedComponents (U v),
    Surface.genus {x // ConnectedComponents.mk x = K}) + (P v).ncard + 1 -
      Nat.card (ConnectedComponents (U v))
  have hPcard : P'.ncard = (P false).ncard + (P true).ncard := by
    rw [hPU, show (⋃ v, Sym2.map (i v) '' P v) =
        Sym2.map (i false) '' P false ∪ Sym2.map (i true) '' P true from by
      ext z; simp [Bool.exists_bool], ncard_union_eq ?_ ((hPfin _).image _) ((hPfin _).image _),
      ncard_image_of_injective _ (hinj _), ncard_image_of_injective _ (hinj _)]
    refine disjoint_left.2 ?_
    rintro _ ⟨z, -, rfl⟩ ⟨w, -, hzw⟩
    induction z using Sym2.ind with
    | h x y =>
      obtain ⟨u, -, hux⟩ := Sym2.mem_map.1
        (hzw.symm ▸ Sym2.mem_map.2 ⟨x, Sym2.mem_mk_left _ _, rfl⟩ :
        (x : C.carrier) ∈ Sym2.map (i true) w)
      exact absurd (u.2.symm.trans ((congrArg F hux).trans x.2)) (by decide)
  have hgs : gs false + gs true = g := by
    have h := C.genus_eq
    rw [hsum, hcc, Fintype.sum_bool, Fintype.sum_bool] at h
    have := hle false
    have := hle true
    simp only [gs]
    omega
  -- the labels of the two sides
  let lab : ∀ v, Fin (ns v) → Fin n := fun v l =>
    Fin.cast hn (Bool.rec (motive := fun v => Fin (ns v) → Fin (ns false + ns true))
      (fun l => finSumFinEquiv (Sum.inl l)) (fun l => finSumFinEquiv (Sum.inr l)) v l)
  have hlab : ∀ v l, sepLeg ns hn (lab v l) = ⟨v, l.castSucc⟩ := fun v l => by
    cases v <;> simp [sepLeg, lab]
  have hlabF : ∀ v l, F (C.mark (lab v l)) = v := fun v l =>
    (hm _).trans (congrArg Sigma.fst (hlab v l))
  have hlabi : ∀ v, Injective (lab v) := fun v l l' h => Fin.castSucc_injective _
    (eq_of_heq (Sigma.mk.inj_iff.1 ((hlab v l).symm.trans ((congrArg _ h).trans (hlab v l')))).2)
  have hlabs : ∀ j, ∃ l, lab (F (C.mark j)) l = j := fun j => by
    obtain ⟨v, l, rfl⟩ : ∃ v l, lab v l = j := by
      obtain ⟨t, rfl⟩ := (finSumFinEquiv.trans (finCongr hn)).surjective j
      rcases t with l | l
      exacts [⟨false, l, rfl⟩, ⟨true, l, rfl⟩]
    rw [hlabF v l]
    exact ⟨l, rfl⟩
  let m : ∀ v, Fin (ns v + 1) → U v :=
    fun v => Fin.snoc (fun l => ⟨C.mark (lab v l), hlabF v l⟩) (pt v)
  have hptb : ∀ v, (pt v : C.carrier) ∈ s(a, b) := fun v => by cases v <;> simp [pt]
  have hoff : ∀ z ∈ P', ∀ x ∈ s(a, b), x ∉ z := fun z hz x hx hxz =>
    hz.2 (eq_of_mem_nodePairs hz.1 hab hxz hx)
  have hbr : ∀ x ∈ s(a, b), x ∈ C.branchSet := fun x hx => mem_branchSet_iff.2 ⟨_, hab, hx⟩
  have hspecial : ∀ v, i v '' (range (m v) ∪ {y | ∃ z ∈ P v, y ∈ z}) =
      (range C.mark ∪ C.branchSet) ∩ (U v : Set C.carrier) := by
    intro v
    ext x
    constructor
    · rintro ⟨x, ⟨j, rfl⟩ | ⟨z, hz, hx⟩, rfl⟩
      · refine ⟨?_, (m v j).2⟩
        induction j using Fin.lastCases with
        | last => simp only [m, Fin.snoc_last]; exact Or.inr (hbr _ (hptb v))
        | cast j => simp only [m, Fin.snoc_castSucc]; exact Or.inl ⟨_, rfl⟩
      · exact ⟨Or.inr (mem_branchSet_iff.2 ⟨_, hz.1, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩), x.2⟩
    · rintro ⟨⟨j, rfl⟩ | hx, hxv⟩
      · obtain rfl : F (C.mark j) = v := hxv
        obtain ⟨l, hl⟩ := hlabs j
        exact ⟨_, Or.inl ⟨l.castSucc, rfl⟩, by simp [m, i, hl]⟩
      · obtain ⟨z, hz, hxz⟩ := mem_branchSet_iff.1 hx
        rw [hins] at hz
        rcases mem_insert_iff.1 hz with rfl | hz
        · refine ⟨pt v, Or.inl ⟨Fin.last _, Fin.snoc_last _ _⟩, ?_⟩
          rcases Sym2.mem_iff.1 hxz with rfl | rfl
          · obtain rfl : false = v := (hFk false).symm.trans hxv
            rfl
          · obtain rfl : true = v := (hFk true).symm.trans hxv
            rfl
        · obtain rfl : F x = v := hxv
          obtain ⟨w, hw, rfl⟩ := hsplit z hz x hxz
          obtain ⟨x', hx', hxx⟩ := Sym2.mem_map.1 hxz
          exact ⟨x', Or.inr ⟨w, hw, hx'⟩, hxx⟩
  choose Cs e hPe hme using fun v => exists_stableNodalCurve (gs v) (P v) (hPfin v)
    (fun z hz hd => not_isDiag_of_mem_nodePairs hz.1 (Sym2.IsDiag.map hd))
    (fun z hz z' hz' x hx hx' => hinj v (eq_of_mem_nodePairs hz.1 hz'.1
      (Sym2.mem_map.2 ⟨x, hx, rfl⟩) (Sym2.mem_map.2 ⟨x, hx', rfl⟩))) (m v)
    (Fin.snoc_injective_iff.2 ⟨fun j l h => hlabi v
      (C.injective_mark (congrArg Subtype.val h)), fun ⟨j, hj⟩ =>
        mark_notMem_branchSet C (lab v j) (by
          rw [show C.mark (lab v j) = (pt v : C.carrier) from congrArg Subtype.val hj]
          exact hbr _ (hptb v))⟩)
    (fun j z hz hjz => by
      have hmem : (m v j : C.carrier) ∈ Sym2.map (i v) z := Sym2.mem_map.2 ⟨_, hjz, rfl⟩
      induction j using Fin.lastCases with
      | last =>
        simp only [m, Fin.snoc_last] at hmem
        exact hoff _ hz _ (hptb v) hmem
      | cast j =>
        simp only [m, Fin.snoc_castSucc] at hmem
        exact mark_notMem_branchSet C _ (mem_branchSet_iff.2 ⟨_, hz.1, hmem⟩))
    (hconn v) (by have := hle v; simp only [gs]; omega) fun x => by
      refine (three_le_genus_add_ncard C (i v x)).trans (le_of_eq ?_)
      rw [genus_connectedComponent_apply he hb v x, ← ncard_image_of_injective _ (he v).injective,
        image_inter (he v).injective, hspecial, inter_assoc, connectedComponent_apply he hb v x,
        inter_eq_right.2 (image_subset_iff.2 fun y _ => y.2 :
          i v '' connectedComponent x ⊆ (U v : Set C.carrier))]
  have hie : ∀ v y, i v ((e v).toEquiv.symm ((e v).toEquiv y)) = i v y := fun v y => by
    rw [(e v).toEquiv.symm_apply_apply]
  refine ⟨gs, hgs, Cs, fun v c => i v ((e v).toEquiv.symm c),
    fun v => ⟨((contMDiff_subtype_val (n := 1)).mdifferentiable one_ne_zero).comp
        (e v).mdifferentiable_invFun,
      (he v).comp (biholHomeomorph (e v)).symm.isOpenEmbedding,
      ((e v).toEquiv.symm.surjective.range_comp (i v)).trans Subtype.range_coe⟩, ?_,
    fun v => by simp [hme, m, i, pt], fun j => ?_⟩
  · rw [hins, hPU, union_singleton]
    simp only [← hPe, ← image_comp, comp_def, Sym2.map_map, hie]
  · obtain ⟨l, hl⟩ := hlabs j
    have hj := (congrArg (sepLeg ns hn) hl).symm.trans (hlab _ l)
    rw [hj]
    simp [hme, m, i, hl]

/-- **Cutting at a node that separates**: the two sides glue to the curve. -/
theorem exists_isGluing_of_separated (C : StableNodalCurve g n) {a b : C.carrier}
    (hab : s(a, b) ∈ C.nodePairs) (F : C.carrier → Bool) (hF : Continuous F)
    (hFP : ∀ z ∈ C.nodePairs \ {s(a, b)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y)
    (hFk : ∀ v, F (if v then b else a) = v) {ns : Bool → ℕ} (hn : ns false + ns true = n)
    (hm : ∀ j, F (C.mark j) = (sepLeg ns hn j).1) :
    ∃ (gs : Bool → ℕ) (_ : gs false + gs true = g)
      (Cs : ∀ v, StableNodalCurve (gs v) (ns v + 1)),
      C.IsGluing Cs {s((⟨false, Fin.last _⟩ : Σ v, Fin (ns v + 1)), ⟨true, Fin.last _⟩)}
        (sepLeg ns hn) := by
  obtain ⟨gs, hgs, Cs, i, hi, hP, hl, hmk⟩ :=
    exists_gluingMaps_of_separated C hab F hF hFP hFk hn hm
  have hFi : ∀ v x, F (i v x) = v := fun v x => (hi v).2.2.subset (mem_range_self x)
  refine ⟨gs, hgs, Cs, (isGluingPattern_sep gs ns hgs hn).covers, i,
    fun v => ⟨(hi v).1, (hi v).2.1⟩, ⟨?_, fun x => ?_⟩, ?_, hmk⟩
  · rintro ⟨v, x⟩ ⟨w, y⟩ (h : i v x = i w y)
    obtain rfl : v = w := (hFi v x).symm.trans ((congrArg F h).trans (hFi w y))
    rw [(hi v).2.1.injective h]
  · obtain ⟨y, hy⟩ := (hi (F x)).2.2.ge (rfl : F x = F x)
    exact ⟨⟨F x, y⟩, hy⟩
  · rw [hP, image_singleton, Sym2.map_mk]
    simp only [hl]
    rfl

/-- **Cutting at a node that separates**, up to the order of the marks. -/
theorem exists_isGluing_separating (C : StableNodalCurve g n) (k : Fin C.nodes)
    (F : C.carrier → Bool) (hF : Continuous F)
    (hFP : ∀ z ∈ C.nodePairs \ {s((C.node k).1, (C.node k).2)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y)
    (hFk : ∀ v, F (if v then (C.node k).2 else (C.node k).1) = v) :
    ∃ (gs ns : Bool → ℕ) (_ : gs false + gs true = g) (hn : ns false + ns true = n)
      (Cs : ∀ v, StableNodalCurve (gs v) (ns v + 1)) (C' : StableNodalCurve g n)
      (σ : Equiv.Perm (Fin n)),
      C'.IsGluing Cs {s((⟨false, Fin.last _⟩ : Σ v, Fin (ns v + 1)), ⟨true, Fin.last _⟩)}
          (sepLeg ns hn) ∧
        C.IsGluing (ι := Unit) (fun _ => C') ∅ fun j => ⟨(), σ.symm j⟩ := by
  classical
  let ns : Bool → ℕ := fun v => Nat.card {j : Fin n // F (C.mark j) = v}
  let em : ∀ v, Fin (ns v) ≃ {j : Fin n // F (C.mark j) = v} := fun v => (Finite.equivFin _).symm
  let τ : Fin (ns false) ⊕ Fin (ns true) ≃ Fin n :=
    (Equiv.sumCongr (em false) ((em true).trans
      (Equiv.subtypeEquivRight fun j => by simp))).trans (Equiv.sumCompl _)
  have hn : ns false + ns true = n := by simpa using Fintype.card_congr τ
  let σ : Equiv.Perm (Fin n) := (finCongr hn.symm).trans (finSumFinEquiv.symm.trans τ)
  obtain ⟨C', f, hfP, hfm, hCC'⟩ := exists_relabelled C σ
  have hs : ∀ x, f.toEquiv.symm (f.toEquiv x) = x := f.toEquiv.symm_apply_apply
  obtain ⟨gs, hgs, Cs, h⟩ := exists_isGluing_of_separated C'
    (a := f.toEquiv (C.node k).1) (b := f.toEquiv (C.node k).2)
    (hfP ▸ ⟨_, mem_range_self k, rfl⟩) (fun x => F (f.toEquiv.symm x))
    (hF.comp (biholHomeomorph f).symm.continuous) (fun z hz x hx y hy => by
      rw [← hfP] at hz
      obtain ⟨⟨w, hw, rfl⟩, hne⟩ := hz
      obtain ⟨x', hx', rfl⟩ := Sym2.mem_map.1 hx
      obtain ⟨y', hy', rfl⟩ := Sym2.mem_map.1 hy
      rw [hs, hs]
      exact hFP w ⟨hw, fun h => hne (congrArg (Sym2.map f.toEquiv) h)⟩ x' hx' y' hy')
    (fun v => by rw [← apply_ite f.toEquiv, hs]; exact hFk v) hn fun j => by
      rw [hfm, hs, show σ j = τ (finSumFinEquiv.symm (Fin.cast hn.symm j)) from rfl, sepLeg]
      rcases finSumFinEquiv.symm (Fin.cast hn.symm j) with l | l
      exacts [(em false l).2, (em true l).2]
  exact ⟨gs, ns, hgs, hn, Cs, C', σ, h, hCC'⟩

/-- **Cutting at a node**: a curve with a node is a gluing of one or two stable curves, up to
relabelling. -/
theorem exists_isGluing_of_nodes_ne_zero (C : StableNodalCurve g n) (h : C.nodes ≠ 0) :
    (∃ (gs ns : Bool → ℕ) (_ : gs false + gs true = g) (hn : ns false + ns true = n)
      (Cs : ∀ v, StableNodalCurve (gs v) (ns v + 1)) (C' : StableNodalCurve g n)
      (σ : Equiv.Perm (Fin n)),
      C'.IsGluing Cs {s((⟨false, Fin.last _⟩ : Σ v, Fin (ns v + 1)), ⟨true, Fin.last _⟩)}
          (sepLeg ns hn) ∧
        C.IsGluing (ι := Unit) (fun _ => C') ∅ fun j => ⟨(), σ.symm j⟩) ∨
    ∃ g', g' + 1 = g ∧ ∃ C₀ : StableNodalCurve g' (n + 2), C.IsGluing (ι := Unit) (fun _ => C₀)
      {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
      fun j => ⟨(), j.castSucc.castSucc⟩ := by
  let k : Fin C.nodes := ⟨0, Nat.pos_of_ne_zero h⟩
  by_cases hconn : ∀ F : C.carrier → Bool, Continuous F →
      (∀ z ∈ C.nodePairs \ {s((C.node k).1, (C.node k).2)}, ∀ x ∈ z, ∀ y ∈ z, F x = F y) →
      ∀ x y, F x = F y
  · exact Or.inr (exists_isGluing_nonseparating C k hconn)
  simp only [not_forall] at hconn
  obtain ⟨F, hF, hFP, x, y, hxy⟩ := hconn
  have hne : F (C.node k).1 ≠ F (C.node k).2 := fun he => hxy
    (constant_of_eq_on_nodePairs C hF (fun z hz u hu w hw => by
      rw [(nodePairs_eq_insert C k).1] at hz
      rcases mem_insert_iff.1 hz with rfl | hz
      · rcases Sym2.mem_iff.1 hu with rfl | rfl <;> rcases Sym2.mem_iff.1 hw with rfl | rfl
        exacts [rfl, he, he.symm, rfl]
      · exact hFP z hz u hu w hw) x y)
  refine Or.inl (exists_isGluing_separating C k (fun w => F w != F (C.node k).1)
    ((continuous_of_discreteTopology (f := fun c => c != F (C.node k).1)).comp hF)
    (fun z hz u hu w hw => by rw [hFP z hz u hu w hw]) fun v => ?_)
  cases v
  · simp
  · simpa using hne.symm

/-- **A curve with a node lies in the boundary** of data whose maps glue curves. -/
theorem mem_boundary_of_nodes_ne_zero (M : ModuliIntersectionData.{1})
    (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hrel : ∀ (g n : ℕ) (σ : Equiv.Perm (Fin n)) (C D : StableNodalCurve g n),
      D.IsGluing (ι := Unit) (fun _ => C) ∅ (fun j => ⟨(), σ.symm j⟩) →
        e g n (M.relabel σ ((e g n).symm (.mk C))) = .mk D)
    (hsep : ∀ (gs ns : Bool → ℕ) (g n : ℕ) (h : gs false + gs true = g)
      (h' : ns false + ns true = n)
      (Cs : ∀ b, StableNodalCurve (gs b) (ns b + 1)) (C : StableNodalCurve g n),
      C.IsGluing Cs {s((⟨false, Fin.last _⟩ : Σ b, Fin (ns b + 1)), ⟨true, Fin.last _⟩)}
          (sepLeg ns h') →
        e g n (M.glueSep h h' ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true)))) =
          .mk C)
    (hnonsep : ∀ (g g' n : ℕ) (h : g' + 1 = g) (C₀ : StableNodalCurve g' (n + 2))
      (C : StableNodalCurve g n),
      C.IsGluing (ι := Unit) (fun _ => C₀)
        {s(⟨(), (Fin.last n).castSucc⟩, ⟨(), Fin.last (n + 1)⟩)}
        (fun j => ⟨(), j.castSucc.castSucc⟩) →
        e g n (M.glueNonsep h ((e _ _).symm (.mk C₀))) = .mk C)
    (C : StableNodalCurve g n) (h : C.nodes ≠ 0) :
    (e g n).symm (.mk C) ∈ M.toModularGluingData.boundary g n := by
  simp only [ModularGluingData.boundary, mem_union, mem_iUnion, mem_range]
  rcases exists_isGluing_of_nodes_ne_zero C h with
    ⟨gs, ns, hg, hn, Cs, C', σ, hC', hC⟩ | ⟨g', hg, C₀, hC⟩
  · refine Or.inl ⟨gs false, ns false, gs true, ns true, hg, hn, σ,
      ((e _ _).symm (.mk (Cs false)), (e _ _).symm (.mk (Cs true))), ?_⟩
    rw [TopCat.comp_app, ← (e g n).symm_apply_apply (M.glueSep hg hn _),
      hsep gs ns g n hg hn Cs C' hC', (e g n).eq_symm_apply, hrel g n σ C' C hC]
  · refine Or.inr ⟨g', hg, 1, (e _ _).symm (.mk C₀), ?_⟩
    rw [M.relabel_one, CategoryTheory.Category.comp_id, (e g n).eq_symm_apply,
      hnonsep g g' n hg C₀ C hC]

/-- **Paths to the boundary**: in a locally path connected moduli space of which every nonempty
clopen set holds a curve with a node, every point is joined to a point of the boundary. -/
theorem exists_boundary_joined [LocallyPathConnectedSpace (StableNodalCurve.Moduli g n)]
    (M : ModuliIntersectionData.{1}) (e : ∀ g n, M.space g n ≃ₜ StableNodalCurve.Moduli g n)
    (hmem : ∀ C : StableNodalCurve g n, C.nodes ≠ 0 →
      (e g n).symm (.mk C) ∈ M.toModularGluingData.boundary g n)
    (hbd : ∀ V : Set (StableNodalCurve.Moduli g n), IsClopen V → V.Nonempty →
      ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0) (x : M.space g n) :
    ∃ y ∈ M.toModularGluingData.boundary g n, Joined y x := by
  obtain ⟨C, hCx, hC⟩ := hbd _ (IsClopen.pathComponent (e g n x)) ⟨_, mem_pathComponent_self _⟩
  obtain ⟨γ⟩ : Joined (e g n x) (.mk C) := hCx
  exact ⟨_, hmem C hC, ⟨((γ.map (e g n).symm.continuous).cast
    ((e g n).symm_apply_apply x).symm rfl).symm⟩⟩

/-- **Paths to the boundary with one more marked point**: if every nonempty clopen set of the
space with `n` marked points holds a curve with a node, every point of the space of Deligne–Mumford
data with `n + 1` marked points is joined to a point of the boundary. -/
theorem exists_boundary_joined_succ [CompactSpace (StableNodalCurve.Moduli g (n + 1))]
    [T2Space (StableNodalCurve.Moduli g n)]
    [LocallyPathConnectedSpace (StableNodalCurve.Moduli g (n + 1))]
    {M : ModuliIntersectionData.{1}} (hM : M.IsDeligneMumford) (hg : 2 < 2 * g + n)
    (hbd : ∀ V : Set (StableNodalCurve.Moduli g n), IsClopen V → V.Nonempty →
      ∃ C, StableNodalCurve.Moduli.mk C ∈ V ∧ C.nodes ≠ 0) (x : M.space g (n + 1)) :
    ∃ y ∈ M.toModularGluingData.boundary g (n + 1), Joined y x := by
  obtain ⟨e, hrel, hsep, hnonsep, -, hforget, -⟩ := hM
  refine exists_boundary_joined M e (mem_boundary_of_nodes_ne_zero M e hrel hsep hnonsep)
    (fun V hV hne => exists_nodes_of_isClopen hg
      (p := fun z => e g n (M.forget hg ((e g (n + 1)).symm z)))
      (Continuous.comp (e g n).continuous
        (Continuous.comp (map_continuous _) (e g (n + 1)).symm.continuous))
      (fun C' C h => hforget g n hg C' C h) hbd hV hne) x

end StableMappingClass.Moduli
