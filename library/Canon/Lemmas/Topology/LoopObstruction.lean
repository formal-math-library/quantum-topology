import Canon.Lemmas.InfinityCat.OperadicNerveCube.SquareFilling
import Canon.Lemmas.Topology.BipartiteRealization
import Mathlib.Algebra.Group.MinimalAxioms
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.HSpaces
import Mathlib.Topology.Homotopy.Product

/-!
# An obstruction for maps of graphs into a loop space

The loop space of a simply connected space is connected and its fundamental group is abelian,
with the pointwise product inducing the addition.  Hence maps of parts of a bipartite graph into
it can be corrected by one map of the whole graph to null-homotopic ones as soon as their edge
classes are corrected by a cochain on the edges, up to coboundaries on each part.

* `BipartiteRealization.exists_continuous_of_edges`: maps given on vertices and edges.
* `BipartiteRealization.exists_nullhomotopic_trans`: the obstruction statement.
-/

open Set Topology
open scoped unitInterval

namespace BipartiteRealization

variable {α β : Type*} [Fintype α] [Fintype β] (r : α → β → Prop) (S : Set (α ⊕ β))

omit [Fintype α] [Fintype β] in
/-- The edge starts at its first vertex. -/
theorem edgePoint_zero (a : α) (b : β) : edgePoint a b 0 = vertexPoint (.inl a) := by
  classical
  simp [edgePoint, vertexPoint]

omit [Fintype α] [Fintype β] in
/-- The edge ends at its second vertex. -/
theorem edgePoint_one (a : α) (b : β) : edgePoint a b 1 = vertexPoint (.inr b) := by
  classical
  simp [edgePoint, vertexPoint]

omit [Fintype α] [Fintype β] in
/-- Distinct vertices have distinct points. -/
theorem vertexPoint_injective : Function.Injective (vertexPoint : α ⊕ β → α ⊕ β → ℝ) := by
  classical
  intro u v h
  by_contra hne
  simpa [vertexPoint, hne] using congrFun h u

/-- Maps given on the vertices and on the edges, agreeing at the ends, glue, also with a
parameter. -/
theorem exists_continuous_of_edges {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [T2Space Y] (g : ∀ v ∈ S, C(Y, Z))
    (F : ∀ a b, r a b → .inl a ∈ S → .inr b ∈ S → C(Y × I, Z))
    (h0 : ∀ a b h ha hb y, F a b h ha hb (y, 0) = g (.inl a) ha y)
    (h1 : ∀ a b h ha hb y, F a b h ha hb (y, 1) = g (.inr b) hb y) :
    ∃ f : C(Y × carrier r S, Z),
      (∀ v hv y, f (y, ⟨vertexPoint v, vertexPoint_mem r S hv⟩) = g v hv y) ∧
        ∀ a b h ha hb y t,
          f (y, ⟨edgePoint a b t, edgePoint_mem r S h ha hb t⟩) = F a b h ha hb (y, t) := by
  classical
  have hex : ∀ z : carrier r S, (¬∃ v, ∃ _ : v ∈ S, z.1 = vertexPoint v) →
      ∃ a b t, ∃ _ : r a b, ∃ _ : .inl a ∈ S, ∃ _ : .inr b ∈ S, z.1 = edgePoint a b t := by
    intro z hz
    rcases exists_eq r S z.2 with ⟨v, hv, he⟩ | ⟨a, b, t, h, ha, hb, he⟩
    · exact absurd ⟨v, hv, he⟩ hz
    · exact ⟨a, b, t, h, ha, hb, he⟩
  let f : Y × carrier r S → Z := fun p =>
    if hp : ∃ v, ∃ _ : v ∈ S, p.2.1 = vertexPoint v then
      g hp.choose hp.choose_spec.choose p.1
    else
      have q := hex p.2 hp
      F q.choose q.choose_spec.choose q.choose_spec.choose_spec.choose_spec.choose
        q.choose_spec.choose_spec.choose_spec.choose_spec.choose
        q.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose
        (p.1, q.choose_spec.choose_spec.choose)
  have hv : ∀ v hv y, f (y, ⟨vertexPoint v, vertexPoint_mem r S hv⟩) = g v hv y := by
    intro v hv y
    have hp : ∃ w, ∃ _ : w ∈ S, vertexPoint v = vertexPoint w := ⟨v, hv, rfl⟩
    have key : ∀ w (hw : w ∈ S), w = v → g w hw y = g v hv y := by rintro w hw rfl; rfl
    simp only [f, dif_pos hp]
    exact key _ _ (vertexPoint_injective hp.choose_spec.choose_spec).symm
  have he : ∀ a b h ha hb y t,
      f (y, ⟨edgePoint a b t, edgePoint_mem r S h ha hb t⟩) = F a b h ha hb (y, t) := by
    intro a b h ha hb y t
    by_cases ht0 : t = 0
    · subst ht0
      have := hv (.inl a) ha y
      simp only [edgePoint_zero]
      rw [h0]
      exact this
    by_cases ht1 : t = 1
    · subst ht1
      have := hv (.inr b) hb y
      simp only [edgePoint_one]
      rw [h1]
      exact this
    have hval : edgePoint a b t (.inl a) = 1 - (t : ℝ) ∧ edgePoint a b t (.inr b) = t := by
      simp [edgePoint]
    have hta : (1 : ℝ) - t ≠ 0 := sub_ne_zero.2 fun h' => ht1 (Subtype.ext h'.symm)
    have htb : (t : ℝ) ≠ 0 := fun h' => ht0 (Subtype.ext h')
    have hn : ¬∃ v, ∃ _ : v ∈ S, edgePoint a b t = vertexPoint v := by
      rintro ⟨v, -, hv'⟩
      rcases eq_or_ne v (.inl a) with rfl | hne
      · exact htb (hval.2.symm.trans (by rw [hv']; simp [vertexPoint]))
      · exact hta (hval.1.symm.trans (by rw [hv']; simp [vertexPoint, hne.symm]))
    have huniq : ∀ a' b' t', edgePoint a b t = edgePoint a' b' t' → a' = a ∧ b' = b ∧ t' = t := by
      intro a' b' t' heq
      have haa : a' = a := by
        by_contra hne
        exact hta (hval.1.symm.trans (by rw [heq]; simp [edgePoint, Ne.symm hne]))
      have hbb : b' = b := by
        by_contra hne
        exact htb (hval.2.symm.trans (by rw [heq]; simp [edgePoint, Ne.symm hne]))
      subst haa hbb
      refine ⟨rfl, rfl, Subtype.ext ?_⟩
      have := congrFun heq (.inr b')
      simpa [edgePoint] using this.symm
    have key : ∀ a' b' t' h' ha' hb', (a' = a ∧ b' = b ∧ t' = t) →
        F a' b' h' ha' hb' (y, t') = F a b h ha hb (y, t) := by
      rintro a' b' t' h' ha' hb' ⟨rfl, rfl, rfl⟩; rfl
    simp only [f, dif_neg hn]
    generalize hq : hex (⟨edgePoint a b t, edgePoint_mem r S h ha hb t⟩ : carrier r S) hn = q
    exact key _ _ _ _ _ _
      (huniq _ _ _ q.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec)
  refine ⟨⟨f, continuous_dom r S (fun v hv' => ?_) fun a b h ha hb => ?_⟩, hv, he⟩
  · exact (g v hv').continuous.congr fun y => (hv v hv' y).symm
  · exact (F a b h ha hb).continuous.congr fun p => (he a b h ha hb p.1 p.2).symm

end BipartiteRealization

namespace Path.Homotopic.Quotient

variable {Y : Type*} [TopologicalSpace Y]

/-- The image of a composite is the composite of the images. -/
theorem map_trans' {Z : Type*} [TopologicalSpace Z] {a b c : Y}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) (f : C(Y, Z)) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p using Path.Homotopic.Quotient.ind with | _ p => ?_
  induction q using Path.Homotopic.Quotient.ind with | _ q => ?_
  simp only [← mk_trans, ← mk_map, Path.map_trans]

/-- A map homotopic to the identity relative to the base point fixes the classes of loops. -/
theorem map_eq_cast {e : Y} (f : C(Y, Y)) (hf : f.HomotopicRel (ContinuousMap.id Y) {e})
    (he : f e = e) (p : Path.Homotopic.Quotient e e) : p.map f = p.cast he he := by
  induction p using Path.Homotopic.Quotient.ind with | _ p => ?_
  obtain ⟨H⟩ := hf
  rw [← mk_map, ← mk_cast, eq]
  refine ⟨⟨⟨⟨fun q => H (q.1, p q.2), by fun_prop⟩, fun t => by simp, fun t => by simp⟩, ?_⟩⟩
  rintro s t ht
  simp only [mem_insert_iff, mem_singleton_iff] at ht
  rcases ht with rfl | rfl
  · simpa using H.eq_fst s (show p 0 ∈ ({e} : Set Y) by simp)
  · simpa using H.eq_fst s (show p 1 ∈ ({e} : Set Y) by simp)

/-- Transport of the base point is additive. -/
theorem cast_trans_cast {a d : Y} (h : d = a) (p q : Path.Homotopic.Quotient a a) :
    (p.cast h h).trans (q.cast h h) = (p.trans q).cast h h := by
  subst h; simp

/-- Transport of the constant loop. -/
theorem refl_cast' {a d : Y} (h : d = a) : (refl a).cast h h = refl d := by
  subst h; simp

variable [HSpace Y]

/-- The pointwise product of two loops is their composite. -/
theorem map_hmul_prod (p q : Path.Homotopic.Quotient (HSpace.e : Y) HSpace.e) :
    (Path.Homotopic.prod p q).map HSpace.hmul =
        (p.trans q).cast HSpace.hmul_e_e HSpace.hmul_e_e ∧
      (Path.Homotopic.prod p q).map HSpace.hmul =
        (q.trans p).cast HSpace.hmul_e_e HSpace.hmul_e_e := by
  have hL : (Path.Homotopic.prod p (refl (HSpace.e : Y))).map HSpace.hmul =
      p.cast HSpace.hmul_e_e HSpace.hmul_e_e := by
    refine Eq.trans ?_ (map_eq_cast (HSpace.hmul.comp ((ContinuousMap.id Y).prodMk
      (.const Y HSpace.e))) ⟨HSpace.hmulE⟩ HSpace.hmul_e_e p)
    induction p using Path.Homotopic.Quotient.ind with | _ p => ?_
    rfl
  have hR : (Path.Homotopic.prod (refl (HSpace.e : Y)) q).map HSpace.hmul =
      q.cast HSpace.hmul_e_e HSpace.hmul_e_e := by
    refine Eq.trans ?_ (map_eq_cast (HSpace.hmul.comp ((ContinuousMap.const Y HSpace.e).prodMk
      (.id Y))) ⟨HSpace.eHmul⟩ HSpace.hmul_e_e q)
    induction q using Path.Homotopic.Quotient.ind with | _ q => ?_
    rfl
  constructor
  · rw [← cast_trans_cast, ← hL, ← hR, ← map_trans', Path.Homotopic.comp_prod_eq_prod_comp,
      trans_refl, refl_trans]
  · rw [← cast_trans_cast, ← hL, ← hR, ← map_trans', Path.Homotopic.comp_prod_eq_prod_comp,
      trans_refl, refl_trans]

/-- Loops at the unit of an H-space commute up to homotopy. -/
theorem trans_comm_of_hSpace (p q : Path.Homotopic.Quotient (HSpace.e : Y) HSpace.e) :
    p.trans q = q.trans p := by
  have h := congrArg (fun z => z.cast HSpace.hmul_e_e.symm HSpace.hmul_e_e.symm)
    ((map_hmul_prod p q).1.symm.trans (map_hmul_prod p q).2)
  simpa [cast_cast] using h

end Path.Homotopic.Quotient

namespace BipartiteRealization

universe u

variable {X : Type u} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- The loop space of a simply connected space is path connected. -/
theorem joined_loops {x₀ : X} (p q : Path x₀ x₀) : Joined p q := by
  obtain ⟨F⟩ := SimplyConnectedSpace.paths_homotopic p q
  exact ⟨{ toFun := F.eval
           continuous_toFun := Path.continuous_uncurry_iff.1 F.continuous
           source' := F.eval_zero
           target' := F.eval_one }⟩

/-- **The obstruction.**  Maps `φ c` of parts of a bipartite graph into the loop space of a simply
connected space are made null-homotopic by composing with one map of the whole graph, provided
every cochain on the incidences is a cochain of edges up to coboundaries on each part. -/
theorem exists_nullhomotopic_trans {x₀ : X} {α β γ : Type} [Fintype α] [Fintype β]
    (r : α → β → Prop) (S : γ → Set (α ⊕ β)) (φ : ∀ c, C(carrier r (S c), Path x₀ x₀))
    (hyp : ∀ (A : Type u) [AddCommGroup A] (k : α → β → γ → A),
      ∃ (τ₀ : α → γ → A) (τ₁ : β → γ → A) (ω : α → β → A), ∀ x y c, r x y → .inl x ∈ S c →
        .inr y ∈ S c → k x y c = ω x y + τ₁ y c - τ₀ x c) :
    ∃ s : C(carrier r univ, Path x₀ x₀), ∀ c, ∀ g : C(carrier r (S c), Path x₀ x₀),
      (∀ z : carrier r (S c), g z =
        (s ⟨z.1, z.2.1, z.2.2.1, z.2.2.2.1, z.2.2.2.2.1, fun _ _ => mem_univ _⟩).trans (φ c z)) →
        g.Nullhomotopic := by
  classical
  let e : Path x₀ x₀ := HSpace.e
  let μ : C(Path x₀ x₀ × Path x₀ x₀, Path x₀ x₀) := HSpace.hmul
  let Cls := Path.Homotopic.Quotient e e
  let : Add Cls := ⟨Path.Homotopic.Quotient.trans⟩
  let : Zero Cls := ⟨Path.Homotopic.Quotient.refl e⟩
  let : Neg Cls := ⟨Path.Homotopic.Quotient.symm⟩
  let : AddCommGroup Cls :=
    { AddGroup.ofLeftAxioms (G := Cls) Path.Homotopic.Quotient.trans_assoc
        Path.Homotopic.Quotient.refl_trans Path.Homotopic.Quotient.symm_trans with
      add_comm := Path.Homotopic.Quotient.trans_comm_of_hSpace }
  -- the edge of a part and the classes
  let ed : ∀ c a b (h : r a b) (ha : .inl a ∈ S c) (hb : .inr b ∈ S c),
      Path (φ c ⟨vertexPoint (.inl a), vertexPoint_mem r _ ha⟩)
        (φ c ⟨vertexPoint (.inr b), vertexPoint_mem r _ hb⟩) := fun c a b h ha hb =>
    { toFun := fun t => φ c ⟨edgePoint a b t, edgePoint_mem r _ h ha hb t⟩
      continuous_toFun := (φ c).continuous.comp ((continuous_edgePoint a b).subtype_mk _)
      source' := by simp only [edgePoint_zero]
      target' := by simp only [edgePoint_one] }
  let η : ∀ c v (hv : v ∈ S c), Path.Homotopic.Quotient e (φ c ⟨vertexPoint v, vertexPoint_mem r _ hv⟩) :=
    fun c v hv => .mk (joined_loops e (φ c ⟨vertexPoint v, vertexPoint_mem r _ hv⟩)).somePath
  let k : α → β → γ → Cls := fun a b c =>
    if h : r a b ∧ .inl a ∈ S c ∧ .inr b ∈ S c then
      ((η c _ h.2.1).trans (.mk (ed c a b h.1 h.2.1 h.2.2))).trans (η c _ h.2.2).symm
    else Path.Homotopic.Quotient.refl e
  obtain ⟨τ₀, τ₁, ω, hk⟩ := hyp Cls k
  -- the map of the whole graph
  let ρ : ∀ a b, Path e e := fun a b => (Path.Homotopic.Quotient.mk_surjective (-ω a b)).choose
  have hρ : ∀ a b, Path.Homotopic.Quotient.mk (ρ a b) = -ω a b := fun a b =>
    (Path.Homotopic.Quotient.mk_surjective (-ω a b)).choose_spec
  obtain ⟨s₀, hsv, hse⟩ := exists_continuous_of_edges (Y := Unit) r univ
    (fun _ _ => ContinuousMap.const Unit e)
    (fun a b _ _ _ => ⟨fun p => ρ a b p.2, by fun_prop⟩) (fun a b _ _ _ _ => (ρ a b).source)
    fun a b _ _ _ _ => (ρ a b).target
  refine ⟨⟨fun z => s₀ ((), z), by fun_prop⟩, fun c g hg => ?_⟩
  -- the corrected paths to the vertices
  let η' : ∀ v (hv : v ∈ S c), Path.Homotopic.Quotient e (φ c ⟨vertexPoint v, vertexPoint_mem r _ hv⟩) :=
    fun v hv => Path.Homotopic.Quotient.trans (Sum.elim (τ₀ · c) (τ₁ · c) v) (η c v hv)
  let κ : ∀ v (hv : v ∈ S c), Path e (φ c ⟨vertexPoint v, vertexPoint_mem r _ hv⟩) :=
    fun v hv => (Path.Homotopic.Quotient.mk_surjective (η' v hv)).choose
  have hκ : ∀ v hv, Path.Homotopic.Quotient.mk (κ v hv) = η' v hv := fun v hv =>
    (Path.Homotopic.Quotient.mk_surjective (η' v hv)).choose_spec
  let d := μ (e, e)
  let P : ∀ v (hv : v ∈ S c), Path (μ (e, φ c ⟨vertexPoint v, vertexPoint_mem r _ hv⟩)) d :=
    fun v hv => ((Path.refl e).prod (κ v hv).symm).map μ.continuous
  let bottom : ∀ a b (h : r a b) (ha : .inl a ∈ S c) (hb : .inr b ∈ S c),
      Path (μ (e, φ c ⟨vertexPoint (.inl a), vertexPoint_mem r _ ha⟩))
        (μ (e, φ c ⟨vertexPoint (.inr b), vertexPoint_mem r _ hb⟩)) :=
    fun a b h ha hb => ((ρ a b).prod (ed c a b h ha hb)).map μ.continuous
  have hsquare : ∀ a b h ha hb, (((P (.inl a) ha).symm.trans (bottom a b h ha hb)).trans
      (P (.inr b) hb)).Homotopic (Path.refl d) := by
    intro a b h ha hb
    set A := η c (.inl a) ha
    set B := η c (.inr b) hb
    set E := Path.Homotopic.Quotient.mk (ed c a b h ha hb)
    have hkab := hk a b c h ha hb
    have hh : r a b ∧ .inl a ∈ S c ∧ .inr b ∈ S c := ⟨h, ha, hb⟩
    simp only [k, dif_pos hh] at hkab
    have hω : ((η' (.inl a) ha).trans E).trans (η' (.inr b) hb).symm = ω a b := by
      have hsymm : (η' (.inr b) hb).symm = B.symm.trans (-τ₁ b c : Cls) := by
        change (Path.Homotopic.Quotient.trans (τ₁ b c : Cls) B).symm = B.symm.trans (Path.Homotopic.Quotient.symm (τ₁ b c : Cls))
        induction B using Path.Homotopic.Quotient.ind with | _ q => ?_
        induction (τ₁ b c : Cls) using Path.Homotopic.Quotient.ind with | _ p => ?_
        simp only [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
      rw [hsymm]
      change ((Path.Homotopic.Quotient.trans (τ₀ a c : Cls) A).trans E).trans (B.symm.trans (-τ₁ b c : Cls)) = ω a b
      simp only [Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc A E, ← Path.Homotopic.Quotient.trans_assoc (A.trans E) B.symm]
      change (τ₀ a c + (((A.trans E).trans B.symm : Cls) + -τ₁ b c) : Cls) = ω a b
      rw [hkab]
      abel
    have hρω : Path.Homotopic.Quotient.mk (ρ a b) = (ω a b : Cls).symm := hρ a b
    rw [← Path.Homotopic.Quotient.eq]
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, P, bottom, Path.Homotopic.Quotient.mk_map,
      ← Path.Homotopic.prod_lift, Path.Homotopic.Quotient.mk_refl, hκ, hρω]
    have hsm : ∀ {p q : Path x₀ x₀ × Path x₀ x₀} (w : Path.Homotopic.Quotient p q),
        (w.map μ).symm = w.symm.map μ := fun w => by
      induction w using Path.Homotopic.Quotient.ind with | _ w => ?_
      simp only [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_symm, Path.map_symm]
    have hps : ∀ {p q : Path x₀ x₀} (w : Path.Homotopic.Quotient p q),
        (Path.Homotopic.prod (Path.Homotopic.Quotient.refl e) w).symm =
          Path.Homotopic.prod (Path.Homotopic.Quotient.refl e) w.symm := fun w => by
      induction w using Path.Homotopic.Quotient.ind with | _ w => ?_
      rfl
    have hss : ∀ {p q : Path x₀ x₀} (w : Path.Homotopic.Quotient p q), w.symm.symm = w := fun w => by
      induction w using Path.Homotopic.Quotient.ind with | _ w => ?_
      simp only [← Path.Homotopic.Quotient.mk_symm, Path.symm_symm]
    rw [hsm, hps, hss, ← Path.Homotopic.Quotient.map_trans', ← Path.Homotopic.Quotient.map_trans',
      Path.Homotopic.comp_prod_eq_prod_comp, Path.Homotopic.comp_prod_eq_prod_comp,
      Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_refl, hω, (Path.Homotopic.Quotient.map_hmul_prod _ _).1,
      Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_cast']
  choose F hF0 hFr hFl hF1 using fun a b h ha hb =>
    FactorizationHomology.Bridge.exists_square (bottom := bottom a b h ha hb)
      (right := P (.inr b) hb) (left := P (.inl a) ha) (top := Path.refl d) (by
      have hs := Path.Homotopic.Quotient.eq.2 (hsquare a b h ha hb)
      rw [← Path.Homotopic.Quotient.eq]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
        Path.Homotopic.Quotient.mk_refl] at hs ⊢
      rw [← hs, ← Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans])
  obtain ⟨H, hHv, hHe⟩ := exists_continuous_of_edges (Y := I) r (S c)
    (fun v hv => (P v hv).toContinuousMap)
    (fun a b h ha hb => (F a b h ha hb).comp .prodSwap)
    (fun a b h ha hb u => hFl a b h ha hb u) fun a b h ha hb u => hFr a b h ha hb u
  have hgz : ∀ z, H (0, z) = g z := by
    rintro ⟨z, hz⟩
    rw [hg]
    rcases exists_eq r (S c) hz with ⟨v, hv, rfl⟩ | ⟨a, b, t, h, ha, hb, rfl⟩
    · rw [hHv v hv]
      change P v hv 0 = μ (s₀ ((), ⟨vertexPoint v, _⟩), φ c _)
      rw [hsv v (mem_univ _)]
      exact (P v hv).source
    · rw [hHe a b h ha hb]
      change F a b h ha hb (t, 0) = μ (s₀ ((), ⟨edgePoint a b t, _⟩), φ c _)
      rw [hF0, hse a b h (mem_univ _) (mem_univ _)]
      rfl
  have hend : ∀ z, H (1, z) = d := by
    rintro ⟨z, hz⟩
    rcases exists_eq r (S c) hz with ⟨v, hv, rfl⟩ | ⟨a, b, t, h, ha, hb, rfl⟩
    · rw [hHv v hv]
      exact (P v hv).target
    · rw [hHe a b h ha hb]
      exact hF1 a b h ha hb t
  exact ⟨d, ⟨⟨H, hgz, hend⟩⟩⟩

end BipartiteRealization
