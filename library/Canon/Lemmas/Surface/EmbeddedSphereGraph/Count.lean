/-
Euler's formula for the faces of a graph in the sphere.
-/
import Canon.Lemmas.Combinatorics.CycleCount
import Canon.Lemmas.SphereArcs.Count
import Canon.Lemmas.Surface.EmbeddedSphereGraph.Sides

/-!
# The faces of a graph in the sphere

With a midpoint on every edge the graph is a system of arcs between points, so the count of the
regions of such systems applies: the faces number one more than the edges and the parts less the
vertices.  A face at one part only has a connected complement, and it has one boundary walk, as
the map of that part would otherwise have more walks than Euler's inequality allows.

## Main results

* `Surface.EmbeddedSphereGraph.exists_face_eq`: every face lies beside a dart.
* `Surface.EmbeddedSphereGraph.exists_count`: the count of the faces.
* `Surface.EmbeddedSphereGraph.sameCycle_of_connected`: in a connected graph, one walk a face.
-/

noncomputable section

open Set Filter Metric Function
open scoped Topology

namespace Surface.EmbeddedSphereGraph

open SphereArcs (S2 IsChord chordRegion closure_connectedComponentIn_inter_subset)

attribute [local instance] SphereArcs.locallyConnectedSpace_S2 SphereArcs.preconnectedSpace_S2

variable {V D : Type*} (G : EmbeddedSphereGraph V D)

/-- Every face lies beside a dart, if every vertex has one. -/
theorem exists_face_eq [Finite V] [Nonempty V] [Finite D] (hbase : Surjective G.base) {x : S2}
    (hx : x ∉ G.carrier) : ∃ d, connectedComponentIn G.carrierᶜ x = G.face d := by
  set R := connectedComponentIn G.carrierᶜ x with hR
  have hco := G.isClosed_carrier.isOpen_compl
  have hRo : IsOpen R := hco.connectedComponentIn
  have key : ∀ {v w}, w ∈ ball (0 : ℂ) 1 → G.chart v w ∈ R → ∃ d, R = G.face d := fun hw hy => by
    obtain ⟨d, -, hd⟩ := G.exists_face_of_chart (hbase _) hw (connectedComponentIn_subset _ _ hy)
    exact ⟨d, by rw [G.face_eq_of_mem hd, hR, connectedComponentIn_eq hy]⟩
  have near : ∀ {z v}, z ∈ closure R → z ∈ G.chart v '' ball 0 1 → ∃ d, R = G.face d := by
    intro z v hz hzv
    obtain ⟨_, ⟨w, hw, rfl⟩, hy⟩ := mem_closure_iff_nhds.1 hz _
      ((G.isOpen_image_chart v isOpen_ball subset_rfl).mem_nhds hzv)
    exact key hw hy
  obtain ⟨z, hz, hzR⟩ : ∃ z ∈ closure R, z ∉ R := by
    by_contra! h
    exact connectedComponentIn_subset _ _
      (isPreconnected_univ.subset_of_closure_inter_subset hRo
        ⟨x, trivial, mem_connectedComponentIn hx⟩ (fun z hz => h z hz.1)
        (mem_univ (G.chart (Classical.arbitrary V) 0))) (Or.inl ⟨_, rfl⟩)
  have hzc : z ∈ G.carrier := by_contra fun hc => hzR
    (closure_connectedComponentIn_inter_subset hco x ⟨hz, hc⟩)
  rcases hzc with ⟨v, rfl⟩ | h
  · exact near hz ⟨0, mem_ball_self one_pos, rfl⟩
  obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
  -- the first part of the edge is a chord of the rest of the graph
  set u := (t + 1) / 2 with hu
  have hu0 : t < u ∧ u < 1 := by constructor <;> simp only [hu] <;> linarith [ht.2]
  set X := range (fun v => G.chart v 0) ∪
    ((⋃ e ∈ {e | e ≠ d ∧ e ≠ G.flip d}, G.arc e '' Icc 0 1) ∪ G.arc d '' Icc u 1)
  have hsub : Icc u 1 ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc_left (ht.1.trans hu0.1).le
  have hmul : ∀ {τ : ℝ}, τ ∈ Icc (0 : ℝ) 1 → u * τ ∈ Ico (0 : ℝ) 1 := fun hτ =>
    ⟨mul_nonneg (ht.1.trans hu0.1).le hτ.1,
      (mul_le_of_le_one_right (ht.1.trans hu0.1).le hτ.2).trans_lt hu0.2⟩
  have hoff : ∀ {s : ℝ}, s ∈ Ioo 0 u → G.arc d s ∉ X := by
    rintro s hs (⟨v, hv⟩ | h | ⟨s', hs', h⟩)
    · exact G.arc_ne_vertex ⟨hs.1, hs.2.trans hu0.2⟩ v hv.symm
    · obtain ⟨e, he, s', hs', h⟩ := mem_iUnion₂.1 h
      rcases G.eq_of_arc_mem ⟨hs.1, hs.2.trans hu0.2⟩ hs' h with ⟨h, -⟩ | ⟨h, -⟩
      exacts [he.1 h, he.2 h]
    · rcases G.eq_of_arc_mem ⟨hs.1, hs.2.trans hu0.2⟩ (hsub hs') h with ⟨-, h⟩ | ⟨h, -⟩
      · linarith [hs'.1, hs.2]
      · exact G.flip_ne d h.symm
  set c : ℝ → S2 := fun τ => G.arc d (u * τ)
  have hch : IsChord X c :=
    { isClosed := (Set.finite_range _).isClosed.union
        (((Set.toFinite _).isClosed_biUnion fun e _ =>
          (isCompact_Icc.image_of_continuousOn (G.continuousOn_arc e)).isClosed).union
          (isCompact_Icc.image_of_continuousOn ((G.continuousOn_arc d).mono hsub)).isClosed)
      continuousOn := (G.continuousOn_arc d).comp (by fun_prop)
        fun τ hτ => Ico_subset_Icc_self (hmul hτ)
      injOn := fun a ha b hb h =>
        mul_left_cancel₀ (ht.1.trans hu0.1).ne' (G.injOn_arc d (hmul ha) (hmul hb) h)
      left_mem := Or.inl ⟨G.base d, by simp [c, G.arc_zero]⟩
      right_mem := Or.inr (Or.inr ⟨u, ⟨le_rfl, hu0.2.le⟩, by simp [c]⟩)
      notMem := fun τ hτ => hoff ⟨mul_pos (ht.1.trans hu0.1) hτ.1,
        mul_lt_of_lt_one_right (ht.1.trans hu0.1) hτ.2⟩ }
  have hcar : X ∪ c '' Icc 0 1 = G.carrier := by
    rw [G.carrier_eq]
    refine Subset.antisymm ?_ ?_
    · rintro y ((hy | hy | hy) | ⟨τ, hτ, rfl⟩)
      · exact Or.inl hy
      · exact Or.inr (iUnion₂_subset (fun e _ => subset_iUnion (fun e => G.arc e '' Icc 0 1) e) hy)
      · exact Or.inr (mem_iUnion.2 ⟨d, image_mono hsub hy⟩)
      · exact Or.inr (mem_iUnion.2 ⟨d, _, Ico_subset_Icc_self (hmul hτ), rfl⟩)
    · rintro y (hy | hy)
      · exact Or.inl (Or.inl hy)
      obtain ⟨e, s, hs, rfl⟩ := mem_iUnion.1 hy
      have hd : ∀ s ∈ Icc (0 : ℝ) 1, G.arc d s ∈ X ∪ c '' Icc 0 1 := fun s hs => by
        rcases le_total u s with h | h
        · exact Or.inl (Or.inr (Or.inr ⟨s, ⟨h, hs.2⟩, rfl⟩))
        · exact Or.inr ⟨s / u, ⟨div_nonneg hs.1 (ht.1.trans hu0.1).le,
            (div_le_one (ht.1.trans hu0.1)).2 h⟩, by
              simp [c, mul_div_cancel₀ _ (ht.1.trans hu0.1).ne']⟩
      by_cases h1 : e = d
      · exact h1 ▸ hd s hs
      by_cases h2 : e = G.flip d
      · rw [h2, G.arc_flip d s hs]
        exact hd _ ⟨by linarith [hs.2], by linarith [hs.1]⟩
      · exact Or.inl (Or.inr (Or.inl (mem_biUnion (x := e) ⟨h1, h2⟩ ⟨s, hs, rfl⟩)))
  have hpre : IsPreconnected (R ∪ {G.arc d t}) :=
    isPreconnected_connectedComponentIn.subset_closure subset_union_left
      (union_subset subset_closure (singleton_subset_iff.2 hz))
  have hRX : R ∪ {G.arc d t} ⊆ Xᶜ := union_subset
    ((connectedComponentIn_subset _ _).trans
      (compl_subset_compl.2 (hcar ▸ subset_union_left)))
    (singleton_subset_iff.2 (hoff ⟨ht.1, hu0.1⟩))
  have hτ : t / u ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos ht.1 (ht.1.trans hu0.1), (div_lt_one (ht.1.trans hu0.1)).2 hu0.1⟩
  have hct : c (t / u) = G.arc d t := by simp [c, mul_div_cancel₀ _ (ht.1.trans hu0.1).ne']
  have hx' : x ∈ chordRegion X c \ c '' Icc 0 1 := by
    refine ⟨?_, fun h' => hx (hcar ▸ Or.inr h')⟩
    rw [chordRegion, connectedComponentIn_eq (hch.apply_mem_chordRegion hτ), hct]
    exact hpre.subset_connectedComponentIn (Or.inr rfl) hRX (Or.inl (mem_connectedComponentIn hx))
  obtain ⟨δ, hδ, hvel⟩ := G.exists_velocity d
  have hs : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ.1, half_lt_self hδ.1⟩
  set τ := min (t / u) (δ / 2)
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := ⟨lt_min hτ.1 hs.1, (min_le_left _ _).trans_lt hτ.2⟩
  have hmem : u * τ ∈ Ioo 0 δ := ⟨mul_pos (ht.1.trans hu0.1) hτ'.1,
    (mul_le_of_le_one_left hτ'.1.le hu0.2.le).trans_lt ((min_le_right _ _).trans_lt hs.2)⟩
  obtain ⟨r, hr, -, -, harc, -⟩ := hvel _ hmem
  have hcl := hch.apply_mem_closure hx' hτ'
  rw [hcar] at hcl
  exact near hcl ⟨_, G.mul_point_mem_ball d (Ioo_subset_Ico_self hr), harc.symm⟩

/-- A choice of one dart on each edge. -/
theorem exists_half [Finite D] :
    ∃ A : Set D, (∀ d, G.flip d ∈ A ↔ d ∉ A) ∧ 2 * Nat.card A = Nat.card D := by
  obtain ⟨n, ⟨o⟩⟩ := Finite.exists_equiv_fin D
  set A := {d | o d < o (G.flip d)} with hAdef
  have hA : ∀ d, G.flip d ∈ A ↔ d ∉ A := fun d => by
    have hne : o (G.flip d) ≠ o d := fun h => G.flip_ne d (o.injective h)
    simp only [hAdef, Set.mem_ofPred_eq, G.flip_flip, not_lt]
    exact ⟨le_of_lt, fun h => lt_of_le_of_ne h hne⟩
  refine ⟨A, hA, ?_⟩
  have e : Nat.card A = Nat.card (Aᶜ : Set D) := Nat.card_congr
    { toFun := fun d => ⟨G.flip d, fun h => (hA d).1 h d.2⟩
      invFun := fun d => ⟨G.flip d, (hA d).2 d.2⟩
      left_inv := fun d => Subtype.ext (G.flip_flip d)
      right_inv := fun d => Subtype.ext (G.flip_flip d) }
  have := A.ncard_add_ncard_compl
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq] at this
  omega

/-- Finitely many points do not separate the sphere. -/
theorem isPreconnected_compl_finite {s : Set S2} (hs : s.Finite) : IsPreconnected sᶜ := by
  induction s, hs using Set.Finite.induction_on with
  | empty => simpa using isPreconnected_univ
  | @insert a s _ hfin ih =>
    rw [show (insert a s)ᶜ = sᶜ \ {a} by ext; simp [and_comm]]
    exact SphereArcs.isPreconnected_diff_singleton hfin.isClosed.isOpen_compl ih a

section Half

variable (A : Set D) (hA : ∀ d, G.flip d ∈ A ↔ d ∉ A)

open scoped Classical in
/-- The chosen dart of the edge of a dart. -/
def chosen (d : D) : A := if h : d ∈ A then ⟨d, h⟩ else ⟨G.flip d, (hA d).2 h⟩

theorem arc_chosen_half (d : D) : G.arc (G.chosen A hA d) (1 / 2) = G.arc d (1 / 2) := by
  rw [chosen]
  split_ifs
  · rfl
  · show G.arc (G.flip d) (1 / 2) = _
    rw [G.arc_flip d (1 / 2) ⟨by norm_num, by norm_num⟩]
    norm_num

theorem chosen_flip (d : D) : G.chosen A hA (G.flip d) = G.chosen A hA d := by
  by_cases h : d ∈ A
  · have h' : G.flip d ∉ A := fun h' => (hA d).1 h' h
    simp [chosen, h, h', G.flip_flip]
  · simp [chosen, h, (hA d).2 h]

/-- The piece of a vertex or of the middle of an edge: the point alone. -/
def node : V ⊕ A → S2 :=
  Sum.elim (fun v => G.chart v 0) fun a => G.arc a (1 / 2)

/-- The graph as a system of arcs: half edges between the vertices and the middles of the edges. -/
def arcSystem [Finite V] [Finite D] (d₀ : D) : SphereArcs.ArcSystem (V ⊕ A) D where
  piece x := {G.node A x}
  arc d t := G.arc d (t / 2)
  first d := Sum.inl (G.base d)
  last d := Sum.inr (G.chosen A hA d)
  isClosed_piece _ := isClosed_singleton
  isPreconnected_piece _ := isPreconnected_singleton
  piece_nonempty _ := singleton_nonempty _
  piece_disjoint x y hxy := disjoint_singleton.2 fun h => by
    have h2 : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by norm_num
    rcases x with v | a <;> rcases y with w | b <;>
      simp only [node, Sum.elim_inl, Sum.elim_inr] at h
    · exact hxy (congrArg Sum.inl (G.disjoint_chart.eq fun hd => hd.ne_of_mem
        (mem_image_of_mem _ (mem_ball_self one_pos)) (mem_image_of_mem _ (mem_ball_self one_pos))
        h))
    · exact G.arc_ne_vertex h2 v h.symm
    · exact G.arc_ne_vertex h2 w h
    · rcases G.eq_of_arc_mem h2 (Ioo_subset_Icc_self h2) h with ⟨e, -⟩ | ⟨e, -⟩
      · exact hxy (congrArg Sum.inr (Subtype.ext e))
      · exact (hA b).1 (e ▸ a.2) b.2
  isPreconnected_compl := by
    rw [← range_eq_iUnion]
    exact isPreconnected_compl_finite (Set.finite_range _)
  compl_nonempty := ⟨G.midSector d₀, fun h => G.midSector_notMem d₀ (by
    obtain ⟨x, hx⟩ := mem_iUnion.1 h
    rw [mem_singleton_iff] at hx
    rw [hx]
    rcases x with v | a
    · exact Or.inl ⟨v, rfl⟩
    · exact G.arc_mem_carrier a ⟨by norm_num, by norm_num⟩)⟩
  continuousOn_arc d := (G.continuousOn_arc d).comp (by fun_prop) fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  injOn_arc d a ha b hb h := by
    have := G.injOn_arc d (⟨by linarith [ha.1], by linarith [ha.2]⟩ : a / 2 ∈ Ico (0 : ℝ) 1)
      ⟨by linarith [hb.1], by linarith [hb.2]⟩ h
    linarith
  arc_zero d := by simp [node, G.arc_zero]
  arc_one d := (G.arc_chosen_half A hA d).symm
  arc_notMem d x t ht h := by
    have h2 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [mem_singleton_iff] at h
    rcases x with v | a
    · exact G.arc_ne_vertex h2 v h
    · rcases G.eq_of_arc_mem h2 ⟨by norm_num, by norm_num⟩ h.symm with ⟨-, e⟩ | ⟨-, e⟩ <;>
        linarith [ht.2]
  arc_ne e e' hne t ht s hs h := by
    have h2 : t / 2 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rcases G.eq_of_arc_mem h2 ⟨by linarith [hs.1], by linarith [hs.2]⟩ h.symm with ⟨e, -⟩ | ⟨-, e⟩
    · exact hne e.symm
    · linarith [ht.2, hs.2]

theorem carrier_arcSystem [Finite V] [Fintype D] (d₀ : D) :
    (G.arcSystem A hA d₀).carrier Finset.univ = G.carrier := by
  refine Subset.antisymm (union_subset (iUnion_subset fun x => singleton_subset_iff.2 ?_)
    (iUnion₂_subset fun d _ => ?_)) ?_
  · rcases x with v | a
    · exact Or.inl ⟨v, rfl⟩
    · exact G.arc_mem_carrier a ⟨by norm_num, by norm_num⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact G.arc_mem_carrier d ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · rintro y (⟨v, rfl⟩ | h)
    · exact Or.inl (mem_iUnion.2 ⟨Sum.inl v, rfl⟩)
    obtain ⟨d, t, ht, rfl⟩ := mem_iUnion.1 h
    have hmem : ∀ e, ∀ s ∈ Icc (0 : ℝ) (1 / 2),
        G.arc e s ∈ (G.arcSystem A hA d₀).carrier Finset.univ := fun e s hs =>
      Or.inr (mem_biUnion (x := e) (Finset.mem_univ e)
        ⟨2 * s, ⟨by linarith [hs.1], by linarith [hs.2]⟩, congrArg (G.arc e) (by ring)⟩)
    rcases le_total t (1 / 2) with h | h
    · exact hmem d t ⟨ht.1.le, h⟩
    · have := hmem (G.flip d) (1 - t) ⟨by linarith [ht.2], by linarith⟩
      rwa [G.arc_flip d _ ⟨by linarith [ht.2], by linarith [ht.1]⟩, sub_sub_cancel] at this

theorem regions_arcSystem [Finite V] [Fintype D] (d₀ : D) :
    (G.arcSystem A hA d₀).regions Finset.univ = G.faces := by
  rw [SphereArcs.ArcSystem.regions, carrier_arcSystem]
  rfl

end Half

/-- **The count of the faces**: with joined parts on which the labels `f` are constant, the faces
are one more than the edges and the parts less the vertices. -/
theorem exists_count [Fintype V] [Fintype D] [DecidableEq V] [DecidableEq D] (A : Set D)
    [Fintype A] (hA : ∀ d, G.flip d ∈ A ↔ d ∉ A) (hcard : 2 * Nat.card A = Nat.card D) (d₀ : D) :
    ∃ (f : V ⊕ A → V ⊕ A) (S : Finset (Set S2)), (S : Set (Set S2)) = G.faces ∧
      (∀ d, f (Sum.inl (G.base d)) = f (Sum.inr (G.chosen A hA d))) ∧
      (∀ q, IsPreconnected ((G.arcSystem A hA d₀).part f Finset.univ q)) ∧
      2 * (S.card : ℤ) + 2 * Nat.card V =
        Nat.card D + 2 * (Finset.univ.image f).card + 2 ∧
      ∑ R ∈ S, ((((G.arcSystem A hA d₀).touched f Finset.univ R).card : ℤ) - 1) ≤
        (Finset.univ.image f).card - 1 := by
  obtain ⟨f, S, hS, hf, hpre, hcount, hsum⟩ :=
    (G.arcSystem A hA d₀).exists_count Finset.univ
  refine ⟨f, S, hS.trans (G.regions_arcSystem A hA d₀), fun d => hf d (Finset.mem_univ d), hpre,
    ?_, hsum⟩
  rw [Finset.card_univ, Fintype.card_sum] at hcount
  simp only [Nat.card_eq_fintype_card] at hcard ⊢
  omega

/-- **One walk a face in a connected graph.** -/
theorem sameCycle_of_connected [Finite V] [Nonempty V] [Finite D] (hbase : Surjective G.base)
    (hconn : ∀ r : Setoid D, (∀ x, r x (G.rotation.symm x)) → (∀ x, r x (G.flip x)) → ∀ x y, r x y)
    {d d' : D} (h : G.face d = G.face d') : G.faceStep.SameCycle d d' := by
  classical
  have := Fintype.ofFinite V
  have := Fintype.ofFinite D
  obtain ⟨A, hA, hcard⟩ := G.exists_half
  obtain ⟨f, S, hS, -, -, hcount, -⟩ := G.exists_count A hA hcard d
  have hC : 1 ≤ (Finset.univ.image f).card :=
    Finset.card_pos.2 (Finset.univ_nonempty.image f)
  let φ : Quotient (Equiv.Perm.SameCycle.setoid G.faceStep) → G.faces :=
    Quotient.lift (fun d => ⟨G.face d, G.face_mem_faces d⟩) fun a b
        (hab : G.faceStep.SameCycle a b) => by
      refine Subtype.ext ?_
      show G.face a = G.face b
      obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
      clear hab
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, G.face_faceStep]; exact ih
  have hφ : Surjective φ := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨e, he⟩ := G.exists_face_eq hbase hx
    exact ⟨Quotient.mk _ e, Subtype.ext he.symm⟩
  have hSc : Nat.card G.faces = S.card := by
    rw [← hS, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hfin : Finite G.faces := hS ▸ S.finite_toSet.to_subtype
  have hineq : 2 * (G.faceStep.numCycles + Equiv.Perm.numCycles G.rotation.symm) ≤
      Nat.card D + 4 :=
    Equiv.Perm.two_mul_numCycles_mul_add_le G.flip_flip G.flip_ne hconn
  have hV : Nat.card V ≤ Equiv.Perm.numCycles G.rotation.symm :=
    Nat.card_le_card_of_surjective (Quotient.lift G.base fun a b
        (hab : Equiv.Perm.SameCycle G.rotation.symm a b) => by
      obtain ⟨n, rfl⟩ := hab.exists_nat_pow_eq
      clear hab
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, G.base_symm]; exact ih)
      fun v => (hbase v).elim fun e he => ⟨Quotient.mk _ e, he⟩
  have hle : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid G.faceStep)) ≤ Nat.card G.faces := by
    show G.faceStep.numCycles ≤ _
    omega
  have hb : Bijective φ := (Nat.bijective_iff_surjective_and_card φ).2
    ⟨hφ, le_antisymm hle (Nat.card_le_card_of_surjective φ hφ)⟩
  exact Quotient.exact (hb.1 (Subtype.ext h : φ (Quotient.mk _ d) = φ (Quotient.mk _ d')))

/-- The graph on a set of vertices that no edge leaves. -/
def restrict (P : V → Prop) (hP : ∀ d, P (G.base d) → P (G.base (G.flip d))) :
    EmbeddedSphereGraph {v // P v} {d // P (G.base d)} where
  chart v := G.chart v
  contDiffOn_chart v := G.contDiffOn_chart v
  injOn_chart v := G.injOn_chart v
  tripleProduct_pos v := G.tripleProduct_pos v
  disjoint_chart _ _ h := G.disjoint_chart (Subtype.coe_ne_coe.2 h)
  base d := ⟨G.base d, d.2⟩
  direction d := G.direction d
  direction_injective h h' := Subtype.ext (G.direction_injective (congrArg Subtype.val h) h')
  flip := G.flip.subtypePerm fun d => ⟨fun h => G.flip_flip d ▸ hP _ h, hP d⟩
  flip_flip d := Subtype.ext (G.flip_flip d)
  flip_ne d h := G.flip_ne d (congrArg Subtype.val h)
  rotation := G.rotation.subtypePerm fun d => by rw [G.base_rotation]
  base_rotation d := Subtype.ext (G.base_rotation d)
  rotation_next d := (G.rotation_next d).imp fun _ h =>
    ⟨h.1, h.2.1, fun e he => h.2.2 e (congrArg Subtype.val he)⟩
  arc d := G.arc d
  continuousOn_arc d := G.continuousOn_arc d
  contDiffOn_arc d := G.contDiffOn_arc d
  deriv_arc_ne_zero d := G.deriv_arc_ne_zero d
  arc_zero d := G.arc_zero d
  arc_flip d := G.arc_flip d
  eq_of_arc_eq hs ht h := (G.eq_of_arc_eq hs ht h).imp
    (fun h => ⟨Subtype.ext h.1, h.2⟩) fun h => ⟨Subtype.ext h.1, h.2⟩
  exists_radius d := G.exists_radius d
  mem_radius v w hw d t ht h := by
    obtain ⟨e, he, hr⟩ := G.mem_radius v w hw d t ht h
    exact ⟨⟨e, he ▸ v.2⟩, Subtype.ext he, hr⟩

/-- A face lies in the face beside the same dart of a smaller graph. -/
theorem face_subset_restrict {P : V → Prop} {hP : ∀ d, P (G.base d) → P (G.base (G.flip d))}
    (d : {d // P (G.base d)}) : G.face d ⊆ (G.restrict P hP).face d :=
  connectedComponentIn_mono _ (compl_subset_compl.2 (union_subset_union
    (range_subset_iff.2 fun v => ⟨(v : V), rfl⟩)
    (iUnion_subset fun e => subset_iUnion (fun e => G.arc e '' Ioo 0 1) e.1)))

end Surface.EmbeddedSphereGraph

end
