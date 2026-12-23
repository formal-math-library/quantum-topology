import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Straight
import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.Count

/-!
# Cycles of the layers in a glued pattern

When the copies of a layer are points of another pattern and its arcs are arcs there, the cycles of
the layer are carried along. Those that bound inside the layer bound in the new pattern; the only
others come from the lift of a circuit.

## Main definitions

* `Canon.TetraComplex.Pattern.moved`: chains carried along a map of points.
* `Canon.TetraComplex.Pattern.Layering.IsCarried`: the maps which take arcs of a layer to arcs.
-/

namespace Canon.TetraComplex.Pattern

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern}

/-- Chains carried along a map of points. -/
def moved (P : K.Pattern) (f : Finset V × ℤ → Finset V × ℤ) :
    (Finset V → Finset V × ℤ → ZMod 2) →ₗ[ZMod 2] (Finset V → Finset V × ℤ → ZMod 2) where
  toFun z F q := ∑ x ∈ P.pts with f x = q, z F x
  map_add' a b := by ext F q; simp [Finset.sum_add_distrib]
  map_smul' r a := by ext F q; simp [Finset.mul_sum]

/-- Along an injective map the values are kept. -/
theorem moved_apply {f : Finset V × ℤ → Finset V × ℤ} (hf : ∀ x y, f x = f y → x = y)
    (z : Finset V → Finset V × ℤ → ZMod 2) (F : Finset V) {x : Finset V × ℤ} (hx : x ∈ P.pts) :
    P.moved f z F (f x) = z F x :=
  Finset.sum_eq_single_of_mem x (Finset.mem_filter.2 ⟨hx, rfl⟩)
    fun y hy hne => absurd (hf y x (Finset.mem_filter.1 hy).2) hne

/-- Where a carried chain is non-zero there is an original point. -/
theorem exists_of_moved_ne_zero {f : Finset V × ℤ → Finset V × ℤ}
    {z : Finset V → Finset V × ℤ → ZMod 2} {F : Finset V} {q : Finset V × ℤ}
    (h : P.moved f z F q ≠ 0) : ∃ x ∈ P.pts, f x = q ∧ z F x ≠ 0 := by
  obtain ⟨x, hx, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, (Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2, hne⟩

/-- A map that keeps the edges commutes with the boundary. -/
theorem boundary_moved {f : Finset V × ℤ → Finset V × ℤ} (hf : ∀ x, (f x).1 = x.1)
    (z : Finset V → Finset V × ℤ → ZMod 2) (q : Finset V × ℤ) :
    boundary (K := K) (P.moved f z) q = ∑ x ∈ P.pts with f x = q, boundary (K := K) z x := by
  simp only [boundary, moved, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (Finset.mem_filter.1 hx).2, hf]

namespace Layering

variable (L : P.Layering) {F : Finset V} {x q : Finset V × ℤ} {c : ZMod 2}
  {g : (Finset V × ℤ) × (Finset V × ℤ)} {Q : K.Pattern} {f : Finset V × ℤ → Finset V × ℤ}
  {w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2}

/-- A map of points which takes the arcs of a layer to arcs of a pattern. -/
structure IsCarried (c : ZMod 2) (Q : K.Pattern) (f : Finset V × ℤ → Finset V × ℤ) : Prop where
  fst_eq : ∀ x, (f x).1 = x.1
  inj : ∀ x y, f x = f y → x = y
  mem : ∀ x ∈ L.supp c, f x ∈ Q.pts
  partner : ∀ F x, P.IsIncidence F x → L.IsIn c F x → Q.partner F (f x) = f (P.partner F x)

/-- The flow passes every gap evenly. -/
def IsCircuit : Prop := ∀ g ∈ P.gaps, ∑ F ∈ K.trianglesAt g.1.1, L.flow F g = 0

variable {L}

/-- An incidence of a layer is carried to an incidence. -/
theorem IsCarried.incidence (hQ : L.IsCarried c Q f) (hi : P.IsIncidence F x)
    (hin : L.IsIn c F x) : Q.IsIncidence F (f x) :=
  ⟨hi.1, hQ.mem x (L.mem_supp_of_isIn hi hin), (hQ.fst_eq x).symm ▸ hi.2.2⟩

/-- A chain of a layer is carried to a chain. -/
theorem IsCarried.moved_mem_chains (hQ : L.IsCarried c Q f)
    {z : Finset V → Finset V × ℤ → ZMod 2} (hz : z ∈ P.chains)
    (hin : ∀ F x, z F x ≠ 0 → L.IsIn c F x) : P.moved f z ∈ Q.chains := by
  have inc : ∀ {F x}, z F x ≠ 0 → P.IsIncidence F x := fun h => by_contra fun hn => h (hz.1 _ _ hn)
  refine ⟨fun F q hn => by_contra fun h => hn ?_, fun F q hi => ?_⟩
  · obtain ⟨x, -, rfl, hne⟩ := exists_of_moved_ne_zero h
    exact hQ.incidence (inc hne) (hin F x hne)
  · by_cases h : P.moved f z F q = 0
    · rw [h]
      by_contra h'
      obtain ⟨x, hx, hfx, hne⟩ := exists_of_moved_ne_zero h'
      have hq : f (P.partner F x) = q := by
        rw [← hQ.partner F x (inc hne) (hin F x hne), hfx, hi.partner_partner]
      rw [← hq, moved_apply hQ.inj z F (inc hne).partner.2.1, hz.2 F x (inc hne)] at h
      exact hne h
    · obtain ⟨x, hx, rfl, hne⟩ := exists_of_moved_ne_zero h
      rw [hQ.partner F x (inc hne) (hin F x hne),
        moved_apply hQ.inj z F (inc hne).partner.2.1, moved_apply hQ.inj z F hx]
      exact hz.2 F x (inc hne)

/-- A cycle of a layer is carried to a cycle. -/
theorem IsCarried.moved_mem_cycles (hQ : L.IsCarried c Q f)
    {z : Finset V → Finset V × ℤ → ZMod 2} (hz : z ∈ P.cycles)
    (hin : ∀ F x, z F x ≠ 0 → L.IsIn c F x) : P.moved f z ∈ Q.cycles := by
  refine ⟨hQ.moved_mem_chains hz.1 hin, LinearMap.mem_ker.2 (funext fun q => ?_)⟩
  rw [boundary_moved hQ.fst_eq]
  exact Finset.sum_eq_zero fun x _ => congrFun (LinearMap.mem_ker.1 hz.2) x

open Classical in
/-- The frontier of a region inside a layer is carried to a boundary. -/
theorem IsCarried.moved_frontier_mem (hQ : L.IsCarried c Q f)
    {R : Finset V → Finset V × ℤ → ZMod 2} (hR : R ∈ P.regions)
    (hle : ∀ s x, R s x ≠ 0 → L.region c s x ≠ 0) : P.moved f (P.frontier R) ∈ Q.boundaries := by
  let piece : Finset V → Finset V → Finset V × ℤ → ZMod 2 := fun s t x => if t = s then R t x else 0
  have hsum : R = ∑ s ∈ K.tets, piece s := by
    ext t x
    simp only [piece, Finset.sum_apply, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · exact hR.1 t x (Or.inl h)
  rw [hsum, map_sum, map_sum]
  refine Submodule.sum_mem _ fun s hs => Submodule.mem_iSup_of_mem s
    (Submodule.mem_iSup_of_mem hs ?_)
  have hp : piece s ∈ P.regions := ⟨fun t x h => by simp [piece, hR.1 t x h],
    fun t F x ht hi hFt => by simp [piece, hR.2 t F x ht hi hFt]⟩
  have hne : ∀ F x, P.frontier (piece s) F x ≠ 0 → F ⊆ s ∧ L.IsIn c F x := by
    intro F x h
    have hi : P.IsIncidence F x := by_contra fun hn => h (by simp [frontier, hn])
    rw [frontier_apply hi] at h
    obtain ⟨t, ht, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain rfl : t = s := by_contra fun e => hne (if_neg e)
    exact ⟨(Finset.mem_filter.1 ht).2, t, ht, hle t x (by simpa [piece] using hne)⟩
  refine ⟨hQ.moved_mem_cycles (frontier_mem_cycles hp) fun F x h => (hne F x h).2,
    fun F q hF => by_contra fun h => ?_⟩
  obtain ⟨x, -, -, hx⟩ := exists_of_moved_ne_zero h
  exact hF (hne F x hx).1

variable (L)

/-- The boundary of pushed weights at a lift point is their total at the gap. -/
theorem boundary_pushFlow_node (hw : ∀ F g, L.flow F g = 0 → w F g = 0)
    (hg : g ∈ P.nodes L.flow) :
    boundary (K := K) (P.pushFlow L.lift c w) (L.node c g) =
      ∑ F ∈ K.trianglesAt g.1.1, w F g := by
  classical
  simp only [boundary, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c).2]
  exact Finset.sum_congr rfl fun F _ =>
    pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift hw hg F

/-- Pushed weights have no boundary off the lift. -/
theorem boundary_pushFlow_eq_zero (hw : ∀ F g, L.flow F g = 0 → w F g = 0)
    (hx : ∀ g ∈ P.nodes L.flow, L.node c g ≠ x) :
    boundary (K := K) (P.pushFlow L.lift c w) x = 0 :=
  Finset.sum_eq_zero fun F _ => pushFlow_eq_zero L.isMinimalFlow hw hx F

/-- Pushed weights run inside the layer. -/
theorem isIn_of_pushFlow_ne_zero (hw : ∀ F g, L.flow F g = 0 → w F g = 0)
    (h : P.pushFlow L.lift c w F x ≠ 0) : L.IsIn c F x := by
  obtain ⟨g, hg, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hg
  exact L.isIn_node fun h0 => hne (hw F g h0)

/-- Pushed weights carried along a map sit at the images of the lift points. -/
theorem moved_pushFlow (F : Finset V) (q : Finset V × ℤ) :
    P.moved f (P.pushFlow L.lift c w) F q = ∑ g ∈ P.gaps with f (L.node c g) = q, w F g := by
  classical
  simp only [moved, LinearMap.coe_mk, AddHom.coe_mk, pushFlow]
  refine (Finset.sum_comm' fun x g => ?_).trans (Finset.sum_congr rfl fun g _ =>
    (Finset.sum_singleton (fun _ => w F g) (L.node c g)))
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨⟨_, hfx⟩, hg, he⟩ => ⟨he.symm, hg, by rw [node, he, hfx]⟩,
    fun ⟨hx, hg, hfx⟩ => hx ▸ ⟨⟨(liftPoint_spec hg c).1, hfx⟩, hg, rfl⟩⟩

/-- Weights on the strips of the flow with given totals at the gaps, when these totals add up to
zero. -/
theorem exists_weight (e : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2)
    (he : ∑ g ∈ P.nodes L.flow, e g = 0) :
    ∃ w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2,
      (∀ F g, L.flow F g = 0 → w F g = 0) ∧
      (∀ F g, L.flow F g ≠ 0 → w F (P.mate F g) = w F g) ∧
      ∀ g ∈ P.nodes L.flow, ∑ F ∈ K.trianglesAt g.1.1, w F g = e g := by
  classical
  have hz := L.isMinimalFlow
  let W : Submodule (ZMod 2) (Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2) :=
    { carrier := {w | (∀ F g, L.flow F g = 0 → w F g = 0) ∧
        ∀ F g, L.flow F g ≠ 0 → w F (P.mate F g) = w F g}
      add_mem' := fun {a b} ha hb => ⟨fun F g h => by simp [ha.1 F g h, hb.1 F g h],
        fun F g h => by simp [ha.2 F g h, hb.2 F g h]⟩
      zero_mem' := ⟨fun _ _ _ => rfl, fun _ _ _ => rfl⟩
      smul_mem' := fun r a ha => ⟨fun F g h => by simp [ha.1 F g h],
        fun F g h => by simp [ha.2 F g h]⟩ }
  let N := P.nodes L.flow
  let T : W →ₗ[ZMod 2] (N → ZMod 2) :=
    { toFun := fun w g => ∑ F ∈ K.trianglesAt g.1.1.1, w.1 F g.1
      map_add' := fun a b => funext fun g => by simp [Finset.sum_add_distrib]
      map_smul' := fun r a => funext fun g => by simp [Finset.mul_sum] }
  suffices h : (fun g : N => e g) ∈ LinearMap.range T by
    obtain ⟨w, hw⟩ := h
    exact ⟨w.1, w.2.1, w.2.2, fun g hg => congrFun hw ⟨g, hg⟩⟩
  by_contra hno
  obtain ⟨ψ, hψe, hψ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hno inferInstance
  let q : N → ZMod 2 := fun g => ψ (Pi.single g 1)
  have hdec : ∀ v, ψ v = ∑ g, v g * q g := fun v => by
    have hv : v = ∑ g, v g • (Pi.single g 1 : N → ZMod 2) := by
      ext j
      rw [Finset.sum_apply, Finset.sum_eq_single_of_mem j (Finset.mem_univ j)
        fun i _ hi => by simp [hi.symm]]
      simp
    conv_lhs => rw [hv]
    simp [q, map_sum]
  let φ : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun g => if h : g ∈ N then q ⟨g, h⟩ else 0
  have hmate : ∀ F g, L.flow F g ≠ 0 → φ (P.mate F g) = φ g := by
    intro F g hne
    obtain ⟨hne', hmm⟩ := L.flow_mate hne
    have hg : g ∈ N := (mem_nodes hz.1).2 ⟨F, hne⟩
    have hg' : P.mate F g ∈ N := (mem_nodes hz.1).2 ⟨F, hne'⟩
    by_cases hgg : P.mate F g = g
    · rw [hgg]
    let w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun H h =>
      if H = F ∧ (h = g ∨ h = P.mate F g) then 1 else 0
    have hw : w ∈ W := by
      refine ⟨fun H h h0 => if_neg ?_, fun H h h0 => if_congr ?_ rfl rfl⟩
      · rintro ⟨rfl, rfl | rfl⟩
        exacts [hne h0, hne' h0]
      · refine and_congr_right fun e => ?_
        subst e
        have := (L.flow_mate h0).2
        constructor
        · rintro (e | e)
          · exact Or.inr (by rw [← this, e])
          · exact Or.inl (by rw [← this, e, hmm])
        · rintro (e | e)
          · exact Or.inr (by rw [e])
          · exact Or.inl (by rw [e, hmm])
    have h0 : ψ (T ⟨w, hw⟩) = 0 :=
      (Submodule.mem_bot _).1 (hψ ▸ Submodule.mem_map_of_mem (LinearMap.mem_range_self T ⟨w, hw⟩))
    rw [hdec] at h0
    have hT : ∀ k : N, T ⟨w, hw⟩ k = if k.1 = g ∨ k.1 = P.mate F g then 1 else 0 := fun k => by
      show ∑ H ∈ K.trianglesAt k.1.1.1, w H k.1 = _
      split_ifs with h
      · have hF : F ∈ K.trianglesAt k.1.1.1 := by
          rcases h with e | e <;> rw [e]
          exacts [mem_trianglesAt_of_ne_zero hz.1 hne, mem_trianglesAt_of_ne_zero hz.1 hne']
        rw [Finset.sum_eq_single_of_mem F hF fun H _ hH => if_neg fun e => hH e.1]
        exact if_pos ⟨rfl, h⟩
      · exact Finset.sum_eq_zero fun H _ => if_neg fun e => h e.2
    rw [← Finset.sum_subset (s₁ := ({⟨g, hg⟩, ⟨_, hg'⟩} : Finset N)) (Finset.subset_univ _)
      (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or, ← Subtype.coe_inj] at hk
        simp [hT k, hk]),
      Finset.sum_pair fun h => hgg (congrArg Subtype.val h).symm] at h0
    simp only [hT, true_or, or_true, if_true, one_mul] at h0
    simp only [φ, dif_pos hg, dif_pos hg']
    exact (CharTwo.add_eq_zero.1 h0).symm
  obtain ⟨g₀, hg₀⟩ := hz.nodes_nonempty
  have hconst : ∀ g : N, q g = q ⟨g₀, hg₀⟩ := by
    intro g
    obtain ⟨F, hF⟩ := (mem_nodes hz.1).1 g.2
    obtain ⟨G, hG⟩ := (mem_nodes hz.1).1 hg₀
    simpa [φ, g.2, hg₀, N] using hz.eq_of_constant (φ := fun _ g => φ g) hmate
      (fun _ _ _ _ _ _ => rfl) hF hG
  refine hψe ?_
  rw [hdec, Finset.sum_congr rfl fun g _ => by rw [hconst g], ← Finset.sum_mul,
    Finset.sum_coe_sort N e, he, zero_mul]

/-- When the flow is a circuit a region has one value along the boundary; if this is zero, the
lift is its whole frontier. -/
theorem IsCircuit.exists_region_value {L : P.Layering} (hcl : L.IsCircuit) (hP : P.IsAcyclic)
    (hc : P.IsConnected) (c : ZMod 2) :
    ∃ t, (∀ F x, P.IsIncidence F x → K.IsBoundaryTriangle F → ∀ s ∈ K.tetsAt F,
        L.region c s x = t) ∧
      (t = 0 → P.frontier (L.region c) = P.pushFlow L.lift c L.flow) := by
  classical
  have hzf := L.isMinimalFlow.1
  have hz : P.pushFlow L.lift c L.flow ∈ P.cycles := by
    refine ⟨pushFlow_mem_chains L.isMinimalFlow L.isReduced L.isLift (fun _ _ h => h)
      (fun F g h => hzf.2.1 F g (isStrip_of_ne_zero hzf h).1) c,
      LinearMap.mem_ker.2 (funext fun y => ?_)⟩
    rw [boundary_pushFlow]
    exact Finset.sum_eq_zero fun g hg => hcl g (Finset.mem_filter.1 hg).1
  obtain ⟨R, hR, hRz⟩ :=
    exists_region hP (add_mem (frontier_mem_cycles (L.region_mem (c := c))) hz)
  obtain ⟨t, ht⟩ := eq_zero_or_one_of_frontier_eq_zero L.isPseudoManifold hc hR fun G y hy hG => by
    rw [hRz, Pi.add_apply, Pi.add_apply, L.frontier_region hy hG]
    exact CharTwo.add_self_eq_zero _
  refine ⟨t, fun F x hi hb s hs => ?_, fun h0 => ?_⟩
  · obtain ⟨s', hs'⟩ := Finset.card_eq_one.1 hb.2
    obtain rfl : s = s' := by simpa [hs'] using hs
    have e := congrFun (congrFun hRz F) x
    rw [frontier_apply hi, hs', Finset.sum_singleton, Pi.add_apply, Pi.add_apply,
      frontier_apply hi, hs', Finset.sum_singleton, ht s (Finset.mem_filter.1 hs).1 x
        (Finset.mem_filter.2 ⟨hi.2.1, hi.2.2.trans (Finset.mem_filter.1 hs).2⟩),
      show P.pushFlow L.lift c L.flow F x = 0 from
        Finset.sum_eq_zero fun g _ => hzf.1 F g fun h => h.2 hb, add_zero] at e
    exact e.symm
  · have hR0 : R = 0 := funext fun s => funext fun y => by
      by_cases hy : s ∈ K.tets ∧ y ∈ P.ptsIn s
      · exact (ht s hy.1 y hy.2).trans h0
      · exact hR.1 s y (by tauto)
    rw [hR0, map_zero] at hRz
    funext G y
    exact CharTwo.add_eq_zero.1 (congrFun (congrFun hRz G) y).symm

/-- When the flow is a circuit and the regions are complementary somewhere on the boundary, one of
them has the lift as its whole frontier. -/
theorem IsCircuit.exists_frontier_eq {L : P.Layering} (hcl : L.IsCircuit) (hP : P.IsAcyclic)
    (hc : P.IsConnected) (hi : P.IsIncidence F x) (hb : K.IsBoundaryTriangle F) {s : Finset V}
    (hs : s ∈ K.tetsAt F) (hone : L.region 0 s x + L.region 1 s x = 1) :
    ∃ c, P.frontier (L.region c) = P.pushFlow L.lift c L.flow := by
  obtain ⟨t₀, h₀, e₀⟩ := hcl.exists_region_value hP hc 0
  obtain ⟨t₁, h₁, e₁⟩ := hcl.exists_region_value hP hc 1
  rw [h₀ F x hi hb s hs, h₁ F x hi hb s hs] at hone
  rcases (by decide : ∀ a b : ZMod 2, a + b = 1 → a = 0 ∨ b = 0) _ _ hone with h | h
  exacts [⟨0, e₀ h⟩, ⟨1, e₁ h⟩]

variable {L}

/-- A cycle of a layer is carried to a boundary, provided that the lift of a circuit is. -/
theorem IsCarried.moved_mem_boundaries (hQ : L.IsCarried c Q f) (hP : P.IsAcyclic)
    {z : Finset V → Finset V × ℤ → ZMod 2} (hz : z ∈ P.cycles)
    (hin : ∀ F x, z F x ≠ 0 → L.IsIn c F x)
    (hcl : L.IsCircuit → P.moved f (P.pushFlow L.lift c L.flow) ∈ Q.boundaries) :
    P.moved f z ∈ Q.boundaries := by
  classical
  obtain ⟨R, hR, rfl⟩ := exists_region hP hz
  let inside : Finset V → Finset V × ℤ → ZMod 2 := fun s x => L.region c s x * R s x
  have hinside : inside ∈ P.regions :=
    ⟨fun s x h => by simp [inside, hR.1 s x h], fun s F x hs hi hFs => by
      simp [inside, hR.2 s F x hs hi hFs, L.region_mem.2 s F x hs hi hFs]⟩
  set r := P.frontier R + P.frontier inside with hr
  have hrc : r ∈ P.cycles := add_mem hz (frontier_mem_cycles hinside)
  suffices h : P.moved f r ∈ Q.boundaries by
    have e : P.frontier R = r + P.frontier inside := funext fun F => funext fun x => by
      simp only [hr, Pi.add_apply, add_assoc, CharTwo.add_self_eq_zero, add_zero]
    rw [e, map_add]
    exact add_mem h (hQ.moved_frontier_mem hinside fun s x h h0 => h (by simp [inside, h0]))
  have hinc : ∀ {F x}, r F x ≠ 0 → P.IsIncidence F x := fun h =>
    by_contra fun hn => h (hrc.1.1 _ _ hn)
  -- what is left runs along the lift
  have hsupp : ∀ F x, r F x ≠ 0 → P.pushFlow L.lift c L.flow F x ≠ 0 := by
    intro F x hne h0
    have hi := hinc hne
    obtain ⟨s, hs, h1⟩ : L.IsIn c F x := by
      by_cases h : P.frontier R F x = 0
      · have h' : P.frontier inside F x ≠ 0 := fun e => hne (by simp [hr, h, e])
        rw [frontier_apply hi] at h'
        obtain ⟨s, hs, h1⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
        exact ⟨s, hs, fun e => h1 (by simp [inside, e])⟩
      · exact hin F x h
    refine hne ?_
    rw [hr, Pi.add_apply, Pi.add_apply, frontier_apply hi, frontier_apply hi,
      ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun v hv => ?_
    have e : L.region c v x = 1 := (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _
      (L.region_eq_of_tetsAt hi h0 hs hv ▸ h1)
    simp [inside, e, CharTwo.add_self_eq_zero]
  have hzm := L.isMinimalFlow
  let w : Finset V → (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun F g =>
    if L.flow F g = 0 then 0 else r F (L.node c g)
  have hw0 : ∀ F g, L.flow F g = 0 → w F g = 0 := fun F g h => if_pos h
  have hrw : r = P.pushFlow L.lift c w := by
    funext F x
    by_cases hn : ∃ g ∈ P.nodes L.flow, L.node c g = x
    · obtain ⟨g, hg, rfl⟩ := hn
      rw [pushFlow_apply hzm L.isReduced L.isCoorientation L.isLift hw0 hg F]
      simp only [w]
      split_ifs with h
      · by_contra hne
        exact hsupp F _ hne
          ((pushFlow_apply hzm L.isReduced L.isCoorientation L.isLift (fun _ _ h =>
            h) hg F).trans h)
      · rfl
    · push Not at hn
      rw [pushFlow_eq_zero hzm hw0 hn F]
      exact by_contra fun hne => hsupp F x hne (pushFlow_eq_zero hzm (fun _ _ h => h) hn F)
  have htot : ∀ g ∈ P.gaps, ∑ F ∈ K.trianglesAt g.1.1, w F g = 0 := by
    intro g hg
    by_cases hgn : g ∈ P.nodes L.flow
    · rw [← L.boundary_pushFlow_node (c := c) hw0 hgn, ← hrw]
      exact congrFun (LinearMap.mem_ker.1 hrc.2) _
    · exact Finset.sum_eq_zero fun F _ => hw0 F g <| by_contra fun h =>
        hgn ((mem_nodes hzm.1).2 ⟨F, h⟩)
  have hwf : w ∈ P.flows := by
    refine ⟨fun F g hn => hw0 F g (hzm.1.1 F g hn), fun F g hs => ?_, fun g hg _ => htot g hg⟩
    by_cases h : L.flow F g = 0
    · rw [hw0 F g h, hw0 F _ (by rw [hzm.1.2.1 F g hs, h])]
    · obtain ⟨h', -⟩ := L.flow_mate h
      simp only [w, if_neg h, if_neg h']
      rw [← L.partner_node h]
      exact hrc.1.2 F _ (L.incidence_node ((mem_nodes hzm.1).2 ⟨F, h⟩)
        (mem_trianglesAt_of_ne_zero hzm.1 h))
  rcases hzm.2.2 w hwf hw0 with e | e
  · rw [hrw, e, show P.pushFlow L.lift c 0 = 0 from
      funext fun F => funext fun x => Finset.sum_eq_zero fun _ _ => rfl, map_zero]
    exact zero_mem _
  · rw [hrw, e]
    exact hcl fun g hg =>
      (Finset.sum_congr rfl fun F _ => congrFun (congrFun e.symm F) g).trans (htot g hg)

end Layering

end Canon.TetraComplex.Pattern
