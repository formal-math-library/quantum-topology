/-
Labelled cell decompositions as fields.
-/
import Canon.Lemmas.StatementNotions.PLFields.CollarHomotopy
import Canon.Lemmas.StatementNotions.PLFields.Isotopy
import Canon.Lemmas.StatementNotions.PLManifold.Interval
import Canon.Lemmas.StatementNotions.PLManifold.Maps
import Canon.Lemmas.StatementNotions.PLTopology.DecompositionParts
import Canon.Lemmas.Topology.GermPullback
import Canon.Lemmas.Topology.MeagreReal
import Mathlib.Combinatorics.Quiver.Symmetric

/-!
# Labelled cell decompositions as fields

Let `O` be the set of objects of a category with an involution that reverses the morphisms.  A field
on a manifold of dimension zero labels its points by objects.  A field on a manifold of dimension
one consists of finitely many points in the interior, a label by an object for each interval between
them, and a label by a morphism for each of these points, whose source and target are the labels of
the two sides.  To label a point by `m : a ⟶ b` in one direction is to label it by the reverse
`b ⟶ a` in the other direction.

Such a field is given by its germs: at a point labelled by a morphism, the germ sends the points of
each side to the morphism from there to the other side.

## Main definitions

* `PLBlob.CellField O X`: the labelled cell decompositions of `X`.
* `PLBlob.cells O`: they form a system of fields.
* `PLBlob.cellsZeroEquiv`: a field on a manifold of dimension zero is a labelling by objects.

## Main results

* `PLBlob.interval.exists_cellField`: a morphism `a ⟶ b` is a field on the interval with the labels
  `a` and `b` at the ends.
* `PLBlob.interval.map_reflection_ne`: the direction of the morphism at a point counts.
* `PLBlob.CellField.nonempty_points`: different labels are separated by a point.
-/

open Filter Function Set Topology

noncomputable section

namespace PLBlob

/-- Away from the boundary a gluing is a local homeomorphism. -/
theorem Gluing.isLocalHomeomorphOn_proj {k : ℕ} {X W : Manifold (k + 1)} (g : Gluing X W) :
    IsLocalHomeomorphOn g.proj (range X.incl)ᶜ := by
  have hc := g.isPL_proj.continuous
  refine (hc.isLocalHomeomorphOn_preimage (V := (g.proj '' range X.incl)ᶜ)
    ((isCompact_range X.isPL_incl.continuous).image hc).isClosed.isOpen_compl
    (fun _ _ => g.proj_surjective _) fun a ha b _ hab =>
      g.eq_of_proj_eq (fun h => ha (mem_image_of_mem _ h)) hab).mono ?_
  rintro q hq ⟨b, hb, hbq⟩
  exact hq (g.eq_of_proj_eq hq hbq.symm ▸ hb)

/-- What a labelled cell decomposition shows near a point of it. -/
inductive CellLabel (O : Type) [Quiver.{0} O] : Type
  /-- A cell of dimension zero. -/
  | point
  /-- A cell of dimension one and its label. -/
  | object (a : O)
  /-- The label of a cell of dimension zero, seen from one side. -/
  | morphism {a b : O} (m : a ⟶ b)

namespace CellLabel

variable {O : Type} [Quiver.{0} O] {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']
  {D : ∀ p : T, Germ (𝓝 p) (CellLabel O)} {D' : ∀ p : T', Germ (𝓝 p) (CellLabel O)}

/-- Near `p` there is only a cell with the label `a`. -/
def IsObjectAt (D : ∀ p : T, Germ (𝓝 p) (CellLabel O)) (p : T) (a : O) : Prop :=
  ∀ᶠ q in 𝓝 p, D q = (fun _ => .object a : T → CellLabel O)

theorem IsObjectAt.value {p : T} {a : O} (h : IsObjectAt D p a) : (D p).value = .object a := by
  rw [h.self_of_nhds]
  rfl

theorem IsObjectAt.pull {f : T' → T} {q : T'} {a : O} (hf : ContinuousAt f q)
    (h : ∀ q, IsGermPullback f D D' q) (hD : IsObjectAt D (f q) a) : IsObjectAt D' q a := by
  filter_upwards [hf.eventually hD] with q' h' using h _ _ h'

variable [Quiver.HasInvolutiveReverse O]

/-- The point `0` of the line is labelled by the morphism `m` in the positive direction. -/
def crossing {a b : O} (m : a ⟶ b) (t : ℝ) : CellLabel O :=
  if t < 0 then .morphism m else if 0 < t then .morphism (Quiver.reverse m) else .point

/-- The label `m` in one direction is its reverse in the other. -/
theorem crossing_reverse {a b : O} (m : a ⟶ b) (t : ℝ) :
    crossing (Quiver.reverse m) (-t) = crossing m t := by
  obtain h | rfl | h := lt_trichotomy t 0 <;> simp [crossing, *, not_lt_of_gt]

/-- The point `p` is labelled by a morphism between the labels of the two sides. -/
def IsCrossingAt (D : ∀ p : T, Germ (𝓝 p) (CellLabel O)) (p : T) : Prop :=
  ∃ e : OpenPartialHomeomorph T ℝ, p ∈ e.source ∧ e p = 0 ∧ ∃ (a b : O) (m : a ⟶ b),
    D p = (crossing m ∘ e : T → CellLabel O) ∧ ∀ᶠ q in 𝓝 p,
      (e q < 0 → D q = (fun _ => .object a : T → CellLabel O)) ∧
        (0 < e q → D q = (fun _ => .object b : T → CellLabel O))

theorem IsCrossingAt.value {p : T} (h : IsCrossingAt D p) : (D p).value = .point := by
  obtain ⟨e, -, he, a, b, m, hm, -⟩ := h
  rw [hm, Germ.value_ofFun, comp_apply, he]
  simp [crossing]

variable (D) in
/-- Near `p` the germs `D` are those of a labelled cell decomposition. -/
def IsCellAt (p : T) : Prop := (∃ a, IsObjectAt D p a) ∨ IsCrossingAt D p

theorem IsCellAt.pull (φ : OpenPartialHomeomorph T' T) {q : T'} (hq : q ∈ φ.source)
    (h : ∀ᶠ q' in 𝓝 q, IsGermPullback φ D D' q') : IsCellAt D (φ q) → IsCellAt D' q := by
  rintro (⟨a, ha⟩ | ⟨e, he, he0, a, b, m, hm, hab⟩)
  · refine .inl ⟨a, ?_⟩
    filter_upwards [h, (φ.continuousAt hq).eventually ha] with q' h' h'' using h' _ h''
  · refine .inr ⟨φ.trans e, ⟨hq, he⟩, he0, a, b, m, h.self_of_nhds _ hm, ?_⟩
    filter_upwards [h, (φ.continuousAt hq).eventually hab] with q' h' h''
    exact ⟨fun hl => h' _ (h''.1 hl), fun hl => h' _ (h''.2 hl)⟩

theorem IsCellAt.push {f : T' → T} {s : Set T'} (hf : IsLocalHomeomorphOn f s) {q : T'}
    (hq : q ∈ s) (h : ∀ q, IsGermPullback f D D' q) (hD : IsCellAt D' q) : IsCellAt D (f q) := by
  obtain ⟨φ, hφ, rfl⟩ := hf q hq
  refine .pull φ.symm (φ.map_source hφ) ?_ ((φ.left_inv hφ).symm ▸ hD)
  filter_upwards [φ.open_target.mem_nhds (φ.map_source hφ)] with p hp using (h _).symm hp

/-- The points labelled by morphisms are isolated. -/
theorem IsCellAt.eventually_value_ne {p : T} (h : IsCellAt D p) :
    ∀ᶠ q in 𝓝 p, q ≠ p → (D q).value ≠ .point := by
  obtain ⟨a, ha⟩ | ⟨e, hp, hp0, a, b, m, -, h⟩ := h
  · filter_upwards [ha] with q hq _
    rw [hq]
    exact nofun
  · filter_upwards [h, e.open_source.mem_nhds hp] with q hq hqe hqp
    obtain h1 | h1 := lt_or_gt_of_ne fun h' : e q = 0 => hqp (e.injOn hqe hp (h'.trans hp0.symm))
    · rw [hq.1 h1]
      exact nofun
    · rw [hq.2 h1]
      exact nofun

end CellLabel

open CellLabel

variable {O : Type} [Quiver.{0} O] [Quiver.HasInvolutiveReverse O] {k l : ℕ}

variable (O) in
/-- A **labelled cell decomposition** of a manifold of dimension at most one, given by its germs. -/
@[ext]
structure CellField (X : Manifold k) : Type where
  /-- The germs. -/
  germ : ∀ p : X, Germ (𝓝 p) (CellLabel O)
  dim_le : k ≤ 1
  isCellAt : ∀ p, IsCellAt germ p

namespace CellField

variable {X : Manifold k} {Z : Manifold l} (x : CellField O X) {f : Z → X} {z : CellField O Z}

/-- The points labelled by morphisms. -/
def points : Set X := {p | (x.germ p).value = .point}

theorem isCrossingAt {p : X} (hp : p ∈ x.points) : IsCrossingAt x.germ p :=
  (x.isCellAt p).resolve_left fun ⟨_, h⟩ => nomatch hp.symm.trans h.value

theorem exists_isObjectAt {p : X} (hp : p ∉ x.points) : ∃ a, IsObjectAt x.germ p a :=
  (x.isCellAt p).resolve_right fun h => hp h.value

theorem isObjectAt {p : X} {a : O} (h : (x.germ p).value = .object a) : IsObjectAt x.germ p a := by
  obtain ⟨b, hb⟩ := x.exists_isObjectAt fun hp => nomatch hp.symm.trans h
  exact CellLabel.object.inj (hb.value.symm.trans h) ▸ hb

/-- Finitely many points are labelled by morphisms. -/
theorem finite_points : x.points.Finite := by
  choose U hU h using fun p => (x.isCellAt p).eventually_value_ne.exists_mem
  obtain ⟨t, ht⟩ := CompactSpace.elim_nhds_subcover U hU
  refine t.finite_toSet.subset fun p hp => ?_
  obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht.ge (mem_univ p))
  by_contra hne
  exact h q p hpq (fun h' => hne (h' ▸ hq)) hp

/-- The points labelled by morphisms lie in the interior. -/
theorem disjoint_rim : Disjoint x.points X.rim := by
  refine Set.disjoint_left.2 fun p hp hr => ?_
  obtain ⟨e, he, -⟩ := x.isCrossingAt hp
  cases k with
  | zero => exact hr
  | succ k =>
    obtain rfl : k = 0 := Nat.succ_le_succ_iff.1 x.dim_le |> Nat.le_zero.1
    exact TopManifold.notMem_boundary_of_mem_source (e.transHomeomorph
      ((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (.funUnique (Fin 1) ℝ)).symm) he
      (Manifold.mem_range_incl_iff.1 hr)

theorem notMem_points_incl {X : Manifold (k + 1)} (x : CellField O X) (b : X.boundary) :
    X.incl b ∉ x.points :=
  fun h => Set.disjoint_left.1 x.disjoint_rim h ⟨b, rfl⟩

theorem points_eq_empty (hk : k < 1) : x.points = ∅ := by
  obtain rfl := Nat.lt_one_iff.1 hk
  refine eq_empty_of_forall_notMem fun p hp => ?_
  obtain ⟨e, he, -⟩ := x.isCrossingAt hp
  have := PLTopology.discreteTopology_zero X
  have h := e.isOpen_image_of_subset_source (isOpen_discrete {p}) (singleton_subset_iff.2 he)
  exact not_isOpen_singleton _ (image_singleton ▸ h)

/-- A labelled cell decomposition of a space is pulled back along the maps that are local
homeomorphisms at the points above those labelled by morphisms. -/
theorem exists_isGermPullback {T : Type} [TopologicalSpace T]
    {D : ∀ p : T, Germ (𝓝 p) (CellLabel O)} (hD : ∀ p, IsCellAt D p) (hl : l ≤ 1) {f : Z → T}
    (hf : Continuous f) (h : IsLocalHomeomorphOn f {q | (D (f q)).value = .point}) :
    ∃ z : CellField O Z, ∀ q, IsGermPullback f D z.germ q := by
  let D' (q : Z) : Germ (𝓝 q) (CellLabel O) := (D (f q)).compTendsto f hf.continuousAt
  have hD' (q : Z) : IsGermPullback f D D' q := fun u hu => by
    show (D (f q)).compTendsto f hf.continuousAt = _
    rw [hu]
    rfl
  refine ⟨⟨D', hl, fun q => ?_⟩, hD'⟩
  obtain ⟨a, ha⟩ | hc := hD (f q)
  · exact .inl ⟨a, ha.pull hf.continuousAt hD'⟩
  · obtain ⟨φ, hφ, rfl⟩ := h q hc.value
    exact .pull φ hφ (.of_forall hD') (.inr hc)

/-- The field `x` on `X` can be pulled back along `f`, with result `z`. -/
def Restricts (f : Z → X) (x : CellField O X) (z : CellField O Z) : Prop :=
  Continuous f ∧ IsLocalHomeomorphOn f z.points ∧ ∀ q, IsGermPullback f x.germ z.germ q

theorem exists_restricts (hl : l ≤ 1) (hf : Continuous f)
    (h : IsLocalHomeomorphOn f (f ⁻¹' x.points)) : ∃ z, Restricts f x z :=
  (exists_isGermPullback x.isCellAt hl hf h).imp fun _ hz =>
    ⟨hf, h.mono fun q hq => (hz q).value.symm.trans hq, hz⟩

variable {x}

theorem restricts_id (x : CellField O X) : Restricts id x x :=
  ⟨continuous_id, (Homeomorph.refl _).isLocalHomeomorph.isLocalHomeomorphOn, fun _ _ => id⟩

theorem Restricts.mem_points_iff (h : Restricts f x z) {q : Z} :
    q ∈ z.points ↔ f q ∈ x.points := by
  show (z.germ q).value = _ ↔ _
  rw [(h.2.2 q).value]
  rfl

/-- The pullback determines the germs on the image. -/
theorem Restricts.germ_eq {x' : CellField O X} (h : Restricts f x z) (h' : Restricts f x' z)
    (q : Z) : x.germ (f q) = x'.germ (f q) := by
  by_cases hq : q ∈ z.points
  · exact (h.2.2 q).eq (h.2.1.map_nhds_eq hq) (h'.2.2 q)
  · obtain ⟨a, ha⟩ := x.exists_isObjectAt (mt h.mem_points_iff.2 hq)
    exact ha.self_of_nhds.trans (x'.isObjectAt
      ((h'.2.2 q).value.symm.trans ((h.2.2 q).value.trans ha.value))).self_of_nhds.symm

/-- Fields are local: fields that agree on the image of `g` have the same pullbacks to it. -/
theorem Restricts.of_range_subset {m : ℕ} {W : Manifold m} {g : W → X} {w : CellField O W}
    {x' : CellField O X} (hr : range f ⊆ range g) (hw : Restricts g x w) (hw' : Restricts g x' w)
    (h : Restricts f x z) : Restricts f x' z := by
  refine ⟨h.1, h.2.1, fun q u hu => h.2.2 q u ?_⟩
  obtain ⟨r, hr⟩ := hr (mem_range_self q)
  have := hw.germ_eq hw' r
  rw [hr] at this
  exact this.trans hu

theorem Restricts.comp {m : ℕ} {Y : Manifold m} {g : Y → Z} {y : CellField O Y}
    (h : Restricts f x z) (h' : Restricts g z y) : Restricts (f ∘ g) x y :=
  ⟨h.1.comp h'.1, h.2.1.comp h'.2.1 fun _ hr => h'.mem_points_iff.1 hr,
    fun r => (h.2.2 _).comp (h'.2.2 r)⟩

theorem Restricts.of_comp {m : ℕ} {Y : Manifold m} {g : Y → Z} {y : CellField O Y}
    (hg : Continuous g) (h : Restricts f x z) (h' : Restricts (f ∘ g) x y) : Restricts g z y := by
  have hp (r) : IsGermPullback g z.germ y.germ r := .of_comp hg.continuousAt (h.2.2 _) (h'.2.2 r)
  refine ⟨hg, h'.2.1.of_comp_left (h.2.1.mono ?_) fun r _ => hg.continuousAt, hp⟩
  rintro _ ⟨r, hr, rfl⟩
  exact (hp r).value.symm.trans hr

/-- A field splits along a cut that contains no point labelled by a morphism. -/
theorem exists_restricts_proj {X W : Manifold (k + 1)} (g : Gluing X W) (w : CellField O W)
    {e : W.Homeo W} (h : ∀ p ∈ w.points, e.symm p ∉ g.proj '' range X.incl) :
    ∃ x : CellField O X, Restricts (e ∘ g.proj) w x :=
  w.exists_restricts w.dim_le ((map_continuous e).comp g.isPL_proj.continuous)
    (e.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn.comp (g.isLocalHomeomorphOn_proj.mono
      fun q hq hr => h _ hq ⟨q, hr, (e.symm_apply_apply _).symm⟩) fun _ _ => mem_univ _)

/-- Different labels are separated by a point labelled by a morphism. -/
theorem nonempty_points [PreconnectedSpace X] (x : CellField O X) {p q : X} {a b : O}
    (hp : (x.germ p).value = .object a) (hq : (x.germ q).value = .object b) (h : a ≠ b) :
    x.points.Nonempty := by
  by_contra h0
  have hc : IsLocallyConstant fun p => (x.germ p).value :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun p => by
      obtain ⟨c, hc⟩ := x.exists_isObjectAt fun hp => h0 ⟨p, hp⟩
      filter_upwards [hc] with q hq
      rw [hc.value, hq]
      rfl
  exact h (CellLabel.object.inj (hp.symm.trans ((hc.apply_eq_of_preconnectedSpace p q).trans hq)))

end CellField

open CellField

variable (O) in
/-- **Labelled cell decompositions** form a system of fields. -/
def cells : SystemOfFields 1 where
  Field := CellField O
  Restricts := CellField.Restricts
  isEmpty_field X h := ⟨fun x => h.not_ge x.dim_le⟩
  nonempty_field X h hX := ⟨⟨isEmptyElim, h, isEmptyElim⟩⟩
  restricts_id := CellField.restricts_id
  restricts_unique h h' := CellField.ext (funext fun q => (h.2.2 q).unique (h'.2.2 q))
  restricts_comp := .comp
  restricts_of_comp hg h h' := h.of_comp hg.continuous h'
  restricts_of_range_eq _ h := .of_range_subset h.subset
  exists_restricts_homeo e x := x.exists_restricts x.dim_le (map_continuous e)
    e.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn
  exists_restricts_boundary {k X} x := x.exists_restricts ((Nat.le_succ k).trans x.dim_le)
    X.isPL_incl.continuous fun b hb => (x.notMem_points_incl b hb).elim
  exists_restricts_summand h z := z.exists_restricts z.dim_le h.isPL_left.continuous
    h.isOpenEmbedding_left.isLocalHomeomorph.isLocalHomeomorphOn
  exists_sum {k X Y Z i j} h x y := by
    have hi := h.isOpenEmbedding_left.isLocalHomeomorph.isLocalHomeomorphOn (s := univ)
    have hj := (PLTopology.IsSum.symm h).isOpenEmbedding_left.isLocalHomeomorph.isLocalHomeomorphOn
      (s := univ)
    have hij := Set.disjoint_left.1 h.isCompl_range.disjoint
    have key (r : Z) : ∃ γ : Germ (𝓝 r) (CellLabel O), ∀ u : Z → CellLabel O, γ = u →
        (∀ p, i p = r → x.germ p = (u ∘ i : X → CellLabel O)) ∧
          ∀ p, j p = r → y.germ p = (u ∘ j : Y → CellLabel O) := by
      obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := PLTopology.IsSum.exists_left_or_right h r
      · exact (exists_germ_push hi (mem_univ p) (x.germ p)).imp fun γ hγ u hu =>
          ⟨fun p' hp' => h.injective_left hp' ▸ hγ u hu,
            fun p' hp' => (hij ⟨p, rfl⟩ ⟨p', hp'⟩).elim⟩
      · exact (exists_germ_push hj (mem_univ p) (y.germ p)).imp fun γ hγ u hu =>
          ⟨fun p' hp' => (hij ⟨p', hp'⟩ ⟨p, rfl⟩).elim,
            fun p' hp' => h.injective_right hp' ▸ hγ u hu⟩
    choose D hD using key
    have hx (p) : IsGermPullback i D x.germ p := fun u hu => (hD _ u hu).1 p rfl
    have hy (p) : IsGermPullback j D y.germ p := fun u hu => (hD _ u hu).2 p rfl
    refine ⟨⟨D, x.dim_le, fun r => ?_⟩, ⟨h.isPL_left.continuous, hi.mono (subset_univ _), hx⟩,
      h.isPL_right.continuous, hj.mono (subset_univ _), hy⟩
    obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := PLTopology.IsSum.exists_left_or_right h r
    · exact (x.isCellAt p).push hi (mem_univ p) hx
    · exact (y.isCellAt p).push hj (mem_univ p) hy
  restricts_sum {_ _ X Y Z _ i j f w x y z} h hx hy hfx hfy := by
    have hi := h.isOpenEmbedding_left
    have hj := (PLTopology.IsSum.symm h).isOpenEmbedding_left
    have key (r : Z) : ContinuousAt f r ∧ IsGermPullback f w.germ z.germ r ∧
        (r ∈ z.points → r ∈ i '' x.points ∪ j '' y.points) := by
      obtain ⟨p, rfl⟩ | ⟨p, rfl⟩ := PLTopology.IsSum.exists_left_or_right h r
      · exact ⟨hi.continuousAt_iff.1 hfx.1.continuousAt,
          .of_comp_right (hi.map_nhds_eq p) (hx.2.2 p) (hfx.2.2 p),
          fun hr => .inl ⟨p, hx.mem_points_iff.2 hr, rfl⟩⟩
      · exact ⟨hj.continuousAt_iff.1 hfy.1.continuousAt,
          .of_comp_right (hj.map_nhds_eq p) (hy.2.2 p) (hfy.2.2 p),
          fun hr => .inr ⟨p, hy.mem_points_iff.2 hr, rfl⟩⟩
    exact ⟨continuous_iff_continuousAt.2 fun r => (key r).1, fun r hr => ((key r).2.2 hr).elim
      (hfx.2.1.of_comp_right hx.2.1 r) (hfy.2.1.of_comp_right hy.2.1 r), fun r => (key r).2.1⟩
  existsUnique_glue {k X W} g x y h h' := by
    have hb : x.points ⊆ (range X.incl)ᶜ := Set.disjoint_left.1 x.disjoint_rim
    have hv (p p' : X) (hp : g.proj p = g.proj p') : (x.germ p).value = (x.germ p').value := by
      have h1 (s) : (x.germ (X.incl (g.fst s))).value = (x.germ (X.incl (g.snd s))).value :=
        (h.2.2 s).value.symm.trans (h'.2.2 s).value
      obtain rfl | ⟨s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (g.proj_eq_iff p p').1 hp
      exacts [rfl, h1 s, (h1 s).symm]
    have key (r : W) : ∃ γ : Germ (𝓝 r) (CellLabel O), ∀ p, g.proj p = r →
        (∀ a, (x.germ p).value = .object a → γ = (fun _ => .object a : W → CellLabel O)) ∧
          ∀ u : W → CellLabel O, γ = u → x.germ p = (u ∘ g.proj : X → CellLabel O) := by
      obtain ⟨p, rfl⟩ := g.proj_surjective r
      by_cases hp : p ∈ x.points
      · refine (exists_germ_push g.isLocalHomeomorphOn_proj (hb hp) (x.germ p)).imp
          fun γ hγ p' hp' => ?_
        obtain rfl := g.eq_of_proj_eq (hb hp) hp'.symm
        exact ⟨fun a ha => (nomatch hp.symm.trans ha), hγ⟩
      · obtain ⟨a, ha⟩ := x.exists_isObjectAt hp
        refine ⟨(fun _ => .object a : W → CellLabel O), fun p' hp' => ?_⟩
        have hp'' := (hv p' p hp').trans ha.value
        refine ⟨fun b hb => by rw [CellLabel.object.inj (hp''.symm.trans hb)], fun u hu => ?_⟩
        have hu' : (fun _ => .object a) =ᶠ[𝓝 (g.proj p')] u := hp' ▸ Germ.coe_eq.1 hu
        exact (x.isObjectAt hp'').self_of_nhds.trans
          (Germ.coe_eq.2 (g.isPL_proj.continuous.continuousAt.eventually hu'))
    choose D hD using key
    have hp (p) : IsGermPullback g.proj D x.germ p := (hD _ p rfl).2
    refine existsUnique_of_exists_of_unique ⟨⟨D, x.dim_le, fun r => ?_⟩, g.isPL_proj.continuous,
      g.isLocalHomeomorphOn_proj.mono hb, hp⟩ fun w w' hw hw' => CellField.ext (funext fun r => ?_)
    all_goals obtain ⟨p, rfl⟩ := g.proj_surjective r
    · by_cases hpx : p ∈ x.points
      · exact (x.isCellAt p).push g.isLocalHomeomorphOn_proj (hb hpx) hp
      · obtain ⟨a, ha⟩ := x.exists_isObjectAt hpx
        have hA : IsOpen {r | D r = (fun _ => .object a : W → CellLabel O)} := by
          refine g.isQuotientMap_proj.isOpen_preimage.1 (isOpen_iff_mem_nhds.2 fun p' hp' => ?_)
          have hp' := (hp p').value.trans (congrArg Germ.value hp')
          filter_upwards [x.isObjectAt hp'] with p'' h'' using
            (hD _ p'' rfl).1 a (congrArg Germ.value h'')
        exact .inl ⟨a, hA.mem_nhds ((hD _ p rfl).1 a ha.value)⟩
    · exact hw.germ_eq hw' p
  exists_restricts_seam {k X W} g w x h := x.exists_restricts ((Nat.le_succ k).trans x.dim_le)
    (X.isPL_incl.continuous.comp g.isPL_fst.continuous)
    fun s hs => (x.notMem_points_incl _ hs).elim
  restricts_glue g f v w x hw hv := by
    have hf := g.isQuotientMap_proj.continuous_iff.2 hv.1
    refine ⟨hf, fun q hq => ?_, fun q => ?_⟩
    all_goals obtain ⟨p, rfl⟩ := g.proj_surjective q
    · exact hv.2.1.of_comp_right hw.2.1 _ ⟨p, hw.mem_points_iff.2 hq, rfl⟩
    · by_cases hp : p ∈ x.points
      · exact .of_comp_right (hw.2.1.map_nhds_eq hp) (hw.2.2 p) (hv.2.2 p)
      · obtain ⟨a, ha⟩ := w.exists_isObjectAt (mt hw.mem_points_iff.2 hp)
        have hb := v.isObjectAt ((hv.2.2 p).value.symm.trans ((hw.2.2 p).value.trans ha.value))
        exact fun u hu => ha.self_of_nhds.trans (Germ.coe_eq.2
          (hf.continuousAt.eventually (Germ.coe_eq.1 (hb.self_of_nhds.symm.trans hu))))
  restricts_boundary_glue {k X W} g _ _ _ _ _ _ h h' hb hb' := .of_range_subset (fun r hr => by
    obtain ⟨p, rfl⟩ := g.proj_surjective r
    obtain ⟨b, rfl⟩ := g.mem_range_incl_of_proj hr
    exact mem_range_self b) (h.comp hb) (h'.comp hb')
  exists_productField {k Y E π _} hk h _ _ _ y := y.exists_restricts hk h.continuous fun q hq =>
    (y.points_eq_empty hk ▸ hq : π q ∈ (∅ : Set Y)).elim
  exists_splitting_near g w ε hε := by
    obtain ⟨e, -, hed, he⟩ :=
      exists_isIsotopicToId_avoid g.dense_compl_image w.finite_points w.disjoint_rim hε
    obtain ⟨x, hx⟩ := exists_restricts_proj g w (e := e.symm) he
    refine ⟨e.symm, x, fun p => ?_, hx⟩
    have h := hed (e.symm p)
    rwa [e.apply_symm_apply, dist_comm] at h
  exists_isMeagre_restricts_sublevel {k X} h hh x :=
    ⟨h '' x.points, (x.finite_points.image h).isMeagre, fun t ht L i hi hinj hr =>
      x.exists_restricts x.dim_le hi.continuous ((hi.continuous.isLocalHomeomorphOn_preimage
        (isOpen_lt hh.1 continuous_const) (hr ▸ fun p (hp : h p < t) => show h p ≤ t from hp.le)
          hinj.injOn).mono fun q hq => lt_of_le_of_ne
            (hr ▸ mem_range_self q : i q ∈ {p | h p ≤ t}) fun h' => ht ⟨i q, hq, h'⟩)⟩
  exists_eqvGen_glue {k X W} g w _ _ _ _ _ _ := by
    obtain ⟨e, hei, -, he⟩ :=
      exists_isIsotopicToId_avoid g.dense_compl_image w.finite_points w.disjoint_rim one_pos
    obtain ⟨w', hw'⟩ := w.exists_restricts w.dim_le (map_continuous e.symm)
      e.symm.toHomeomorph.isLocalHomeomorph.isLocalHomeomorphOn
    obtain ⟨x, hx⟩ := exists_restricts_proj g w' (e := .refl _) fun p hp => by
      have h := he _ (hw'.mem_points_iff.1 hp)
      rwa [e.apply_symm_apply] at h
    refine ⟨w', x, hx, .rel _ _ (.inl ⟨e, hei, hw'.of_comp (map_continuous e) ?_⟩)⟩
    rw [show (e.symm ∘ e : W → W) = id from funext fun p => e.symm_apply_apply p]
    exact restricts_id w

/-- **A field on a manifold of dimension zero** is a labelling of its points by objects. -/
def cellsZeroEquiv (X : Manifold 0) : (X → O) ≃ (cells O).Field X :=
  have := PLTopology.discreteTopology_zero X
  .ofBijective (fun a => ⟨fun p => (fun q => .object (a q) : X → CellLabel O), zero_le_one, fun p =>
    .inl ⟨a p, by simp [IsObjectAt, nhds_discrete, EventuallyEq]⟩⟩) ⟨fun a a' h => funext fun p =>
      CellLabel.object.inj (congrArg (fun x : CellField O X => (x.germ p).value) h), fun x => by
    choose a ha using fun p => x.exists_isObjectAt (p := p) (by simp [x.points_eq_empty one_pos])
    refine ⟨a, CellField.ext (funext fun p => ?_)⟩
    rw [(ha p).self_of_nhds]
    exact Germ.coe_eq.2 (by simp [EventuallyEq, nhds_discrete])⟩

/-- The germs of the line with the point `0` labelled by `m : a ⟶ b`. -/
def lineGerm {a b : O} (m : a ⟶ b) (t : ℝ) : Germ (𝓝 t) (CellLabel O) :=
  if t < 0 then (fun _ => .object a : ℝ → CellLabel O) else
    if 0 < t then (fun _ => .object b : ℝ → CellLabel O) else (crossing m : ℝ → CellLabel O)

theorem isCellAt_lineGerm {a b : O} (m : a ⟶ b) (t : ℝ) : IsCellAt (lineGerm m) t := by
  obtain h | rfl | h := lt_trichotomy t 0
  · refine .inl ⟨a, ?_⟩
    filter_upwards [gt_mem_nhds h] with s hs using if_pos hs
  · refine .inr ⟨.refl ℝ, trivial, rfl, a, b, m, by simp [lineGerm], .of_forall fun s => ?_⟩
    exact ⟨fun hs => if_pos hs, fun hs => (if_neg hs.not_gt).trans (if_pos hs)⟩
  · refine .inl ⟨b, ?_⟩
    filter_upwards [lt_mem_nhds h] with s hs using (if_neg (not_lt_of_gt hs)).trans (if_pos hs)

namespace interval

theorem isLocalHomeomorphOn_coord_sub :
    IsLocalHomeomorphOn (fun q => coord q - 1 / 2) {q | coord q = 1 / 2} := by
  have hc : Continuous fun q => coord q - 1 / 2 := continuous_coord.sub continuous_const
  refine (hc.isLocalHomeomorphOn_preimage (isOpen_Ioo (a := -(1 / 2)) (b := 1 / 2)) (fun t ht =>
    ⟨mk (t + 1 / 2) ⟨by linarith [ht.1], by linarith [ht.2]⟩, add_sub_cancel_right t _⟩)
    fun _ _ _ _ h => ext (sub_left_injective h)).mono fun q hq => ?_
  rw [mem_preimage, show coord q = 1 / 2 from hq]
  norm_num

/-- **A morphism as a field**: the middle of the interval is labelled by `m : a ⟶ b`, and the two
halves by `a` and `b`. -/
theorem exists_cellField {a b : O} (m : a ⟶ b) : ∃ x : (cells O).Field interval,
    (∀ p, coord p < 1 / 2 → (x.germ p).value = .object a) ∧
    (∀ p, 1 / 2 < coord p → (x.germ p).value = .object b) ∧
    ∀ p, coord p = 1 / 2 → x.germ p = (fun q => crossing m (coord q - 1 / 2) : interval → _) := by
  obtain ⟨x, hx⟩ := exists_isGermPullback (f := fun q : interval => coord q - 1 / 2)
    (isCellAt_lineGerm m) le_rfl (continuous_coord.sub continuous_const)
    (isLocalHomeomorphOn_coord_sub.mono fun q hq => by
      replace hq : (lineGerm m (coord q - 1 / 2)).value = .point := hq
      by_contra h
      obtain h | h := lt_or_gt_of_ne (sub_ne_zero.2 h)
      · rw [lineGerm, if_pos h] at hq
        exact nomatch hq
      · rw [lineGerm, if_neg h.not_gt, if_pos h] at hq
        exact nomatch hq)
  refine ⟨x, fun p hp => (hx p).value.trans ?_, fun p hp => (hx p).value.trans ?_, fun p hp =>
    hx p (crossing m) ?_⟩
  · rw [lineGerm, if_pos (sub_neg.2 hp)]
    rfl
  · rw [lineGerm, if_neg (sub_pos.2 hp).not_gt, if_pos (sub_pos.2 hp)]
    rfl
  · simp [lineGerm, hp]

/-- The reflection of the interval. -/
def reflection : interval.Homeo interval :=
  have h : Continuous (reflect (univ : Set (Fin 1))) := (reflect _).continuous_of_finiteDimensional
  .ofAffine (reflect univ) (reflect univ) h h (fun _ => reflect_mem univ) (fun _ => reflect_mem _)
    (fun x _ => reflect_reflect univ x) fun x _ => reflect_reflect univ x

theorem coord_reflection (p : interval) : coord (reflection p) = 1 - coord p :=
  (reflect_apply univ p.1 0).trans (if_pos (mem_univ _))

/-- **The direction of a morphism counts**: a point labelled by a morphism that is not its own
reverse is a field that the reflection of the interval changes. -/
theorem map_reflection_ne {a : O} {m : a ⟶ a} (hm : Quiver.reverse m ≠ m)
    {x : (cells O).Field interval} (hx : ∀ p, coord p = 1 / 2 →
      x.germ p = (fun q => crossing m (coord q - 1 / 2) : interval → _)) :
    (cells O).map reflection x ≠ x := fun h => by
  replace h := (cells O).restricts_homeo_iff.2 h
  let p : interval := mk (1 / 2) (by norm_num)
  have hp : coord p = 1 / 2 := coord_mk _
  have h1 := Germ.coe_eq.1 ((hx p hp).symm.trans (h.2.2 p _ (hx _ (by
    rw [coord_reflection, hp]
    norm_num))))
  have h2 : ∀ᶠ t in 𝓝 (0 : ℝ), crossing m t = crossing m (-t) := by
    rw [show (0 : ℝ) = coord p - 1 / 2 by rw [hp, sub_self],
      ← isLocalHomeomorphOn_coord_sub.map_nhds_eq hp]
    refine eventually_map.2 ?_
    filter_upwards [h1] with q hq
    rw [hq, comp_apply, coord_reflection]
    ring_nf
  obtain ⟨t, ht, ht0⟩ := ((h2.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Iio (0 : ℝ) ∈ 𝓝[<] 0)).exists
  rw [crossing, if_pos ht0, crossing, if_neg (neg_pos.2 ht0).not_gt, if_pos (neg_pos.2 ht0)] at ht
  exact hm (eq_of_heq (CellLabel.morphism.inj ht).2.2).symm

end interval

end PLBlob

end
