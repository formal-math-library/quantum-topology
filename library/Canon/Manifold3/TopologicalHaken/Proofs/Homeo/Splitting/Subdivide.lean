/-
Subdividing the inverted edges of an extended splitting.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Subdividing inverted edges

Let a group `O` act on a tree and extend the action of a subgroup `P` with a rigid splitting,
keeping adjacency and small vertices.  An edge that some element of `O` inverts joins two rigid
vertices.  With such edges subdivided, their middle points counted as small, the action of `O`
is a rigid splitting with respect to `P`.

## Main results

* `LowDimensionalTopology.Splitting.Subdivided`: the vertices of the subdivided tree.
* `LowDimensionalTopology.Splitting.isRigidSplitting_subdivide`.
-/

open SimpleGraph MulAction Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting

universe u

variable (O : Type u) [Group O] {V : Type} [MulAction O V] (T : SimpleGraph V)

/-- An edge exchanged end for end by some element, all whose translates are edges. -/
def IsInverted (e : Sym2 V) : Prop :=
  ∃ v w, e = s(v, w) ∧ (∀ g : O, T.Adj (g • v) (g • w)) ∧ ∃ g : O, g • v = w ∧ g • w = v

/-- The vertices of the tree with the inverted edges subdivided. -/
inductive Subdivided : Type
  /-- An old vertex. -/
  | old (v : V)
  /-- The middle point of an inverted edge. -/
  | mid (e : {e : Sym2 V // IsInverted O T e})

variable {O T}

/-- Translates of inverted edges are inverted. -/
theorem IsInverted.map {e : Sym2 V} (he : IsInverted O T e) (g : O) :
    IsInverted O T (e.map (g • ·)) := by
  obtain ⟨v, w, rfl, hadj, k, hk₁, hk₂⟩ := he
  refine ⟨g • v, g • w, rfl, fun l => ?_, g * k * g⁻¹, ?_, ?_⟩
  · simpa [mul_smul] using hadj (l * g)
  · rw [mul_smul, mul_smul, inv_smul_smul, hk₁]
  · rw [mul_smul, mul_smul, inv_smul_smul, hk₂]

/-- The ends of an inverted edge are adjacent. -/
theorem IsInverted.mem_edgeSet {e : Sym2 V} (he : IsInverted O T e) : e ∈ T.edgeSet := by
  obtain ⟨v, w, rfl, hadj, -⟩ := he
  simpa using hadj 1

instance : SMul O (Subdivided O T) where
  smul g
    | .old v => .old (g • v)
    | .mid e => .mid ⟨e.1.map (g • ·), e.2.map g⟩

@[simp] theorem smul_old (g : O) (v : V) :
    g • (Subdivided.old v : Subdivided O T) = .old (g • v) := rfl

@[simp] theorem smul_mid (g : O) (e : {e : Sym2 V // IsInverted O T e}) :
    g • (Subdivided.mid e : Subdivided O T) = .mid ⟨e.1.map (g • ·), e.2.map g⟩ := rfl

instance : MulAction O (Subdivided O T) where
  one_smul x := by
    cases x <;> simp
  mul_smul g k x := by
    cases x <;> simp [mul_smul, Sym2.map_map]

variable (O T)

/-- Adjacency in the subdivided tree. -/
def subdivideAdj : Subdivided O T → Subdivided O T → Prop
  | .old v, .old w => T.Adj v w ∧ ¬ IsInverted O T s(v, w)
  | .old v, .mid e => v ∈ e.1
  | .mid e, .old v => v ∈ e.1
  | .mid _, .mid _ => False

/-- The tree with the inverted edges subdivided. -/
def subdivide : SimpleGraph (Subdivided O T) where
  Adj := subdivideAdj O T
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp only [subdivideAdj] at h ⊢
    · exact ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩
    · exact h
    · exact h⟩
  loopless := ⟨fun x h => by
    cases x <;> simp [subdivideAdj] at h⟩

/-- The small vertices of the subdivided tree: the old ones and the middle points. -/
def subdivideSmall (small : Set V) : Set (Subdivided O T)
  | .old v => v ∈ small
  | .mid _ => True

/-- Fibres on the subdivided tree. -/
def subdivideFibre (fibre : V → O) : Subdivided O T → O
  | .old v => fibre v
  | .mid _ => 1

variable {O T}

@[simp] theorem subdivide_old_old {v w : V} :
    (subdivide O T).Adj (.old v) (.old w) ↔ T.Adj v w ∧ ¬ IsInverted O T s(v, w) := Iff.rfl

@[simp] theorem subdivide_old_mid {v : V} {e : {e : Sym2 V // IsInverted O T e}} :
    (subdivide O T).Adj (.old v) (.mid e) ↔ v ∈ e.1 := Iff.rfl

@[simp] theorem subdivide_mid_old {v : V} {e : {e : Sym2 V // IsInverted O T e}} :
    (subdivide O T).Adj (.mid e) (.old v) ↔ v ∈ e.1 := Iff.rfl

@[simp] theorem not_subdivide_mid_mid {e e' : {e : Sym2 V // IsInverted O T e}} :
    ¬ (subdivide O T).Adj (.mid e) (.mid e') := not_false

@[simp] theorem old_mem_subdivideSmall {small : Set V} {v : V} :
    (Subdivided.old v : Subdivided O T) ∈ subdivideSmall O T small ↔ v ∈ small := Iff.rfl

/-- Subdividing keeps adjacency under the group. -/
theorem subdivide_preservesAdj (hadj : PreservesAdj O T) :
    PreservesAdj O (subdivide O T) := by
  intro g x y h
  cases x with
  | old v =>
    cases y with
    | old w =>
      refine ⟨hadj g h.1, fun hi => h.2 ?_⟩
      simpa using hi.map g⁻¹
    | mid e => exact Sym2.mem_map.2 ⟨v, h, rfl⟩
  | mid e =>
    cases y with
    | old w => exact Sym2.mem_map.2 ⟨w, h, rfl⟩
    | mid e' => exact h

/-- An edge away from another stays on one side of it. -/
theorem reachable_deleteEdges_iff {a b u v : V} (huv : T.Adj u v) (hne : s(u, v) ≠ s(a, b)) :
    (T.deleteEdges {s(a, b)}).Reachable u a ↔ (T.deleteEdges {s(a, b)}).Reachable v a := by
  have h : (T.deleteEdges {s(a, b)}).Adj u v := by simp [huv, hne]
  exact ⟨h.reachable.symm.trans, h.reachable.trans⟩

/-- The subdivided graph of a tree is a tree. -/
theorem subdivide_isTree (hT : T.IsTree) : (subdivide O T).IsTree := by
  classical
  have hconn : ∀ v w : V, (subdivide O T).Reachable (.old v) (.old w) := fun v w => by
    obtain ⟨W⟩ := hT.connected.preconnected v w
    induction W with
    | nil => exact Reachable.refl _
    | @cons v x w hvx W ih =>
      refine Reachable.trans ?_ ih
      by_cases hi : IsInverted O T s(v, x)
      · exact ((subdivide_old_mid (e := ⟨_, hi⟩)).2 (Sym2.mem_mk_left v x)).reachable.trans
          ((subdivide_mid_old (e := ⟨_, hi⟩)).2 (Sym2.mem_mk_right v x)).reachable
      · exact (subdivide_old_old.2 ⟨hvx, hi⟩).reachable
  obtain ⟨v₀⟩ := hT.connected.nonempty
  refine ⟨(connected_iff _).2 ⟨fun x y => ?_, ⟨.old v₀⟩⟩,
    isAcyclic_iff_forall_adj_isBridge.2 fun x y hxy => ?_⟩
  · have key : ∀ z, (subdivide O T).Reachable z (.old v₀) := fun z => by
      cases z with
      | old v => exact hconn v v₀
      | mid e =>
        exact ((subdivide_mid_old (e := e)).2 e.1.out_fst_mem).reachable.trans (hconn _ v₀)
    exact (key x).trans (key y).symm
  -- it suffices that the ends of an edge that leaves an old vertex are separated
  suffices key : ∀ (a : V) (z : Subdivided O T), (subdivide O T).Adj (.old a) z →
      (subdivide O T).IsBridge s(.old a, z) by
    cases x with
    | old a => exact key a y hxy
    | mid e =>
      cases y with
      | old a => rw [Sym2.eq_swap]; exact key a _ hxy.symm
      | mid e' => exact absurd hxy not_subdivide_mid_mid
  intro a z haz
  -- the other end `b` of the old edge
  obtain ⟨b, hab, hz⟩ : ∃ b, T.Adj a b ∧
      ((z = .old b ∧ ¬ IsInverted O T s(a, b)) ∨ ∃ e, z = .mid e ∧ e.1 = s(a, b)) := by
    cases z with
    | old b => exact ⟨b, haz.1, Or.inl ⟨rfl, haz.2⟩⟩
    | mid e =>
      obtain ⟨b, hb⟩ := Sym2.mem_iff_exists.1 (show a ∈ e.1 from haz)
      exact ⟨b, by simpa [hb] using e.2.mem_edgeSet, Or.inr ⟨e, rfl, hb⟩⟩
  set T₀ := T.deleteEdges {s(a, b)} with hT₀
  have hsep : ¬ T₀.Reachable b a := fun hr =>
    isBridge_iff.1 (isAcyclic_iff_forall_adj_isBridge.1 hT.isAcyclic hab) hr.symm
  -- the side of a vertex
  let side : Subdivided O T → Prop
    | .old v => T₀.Reachable v a
    | .mid e => e.1 ≠ s(a, b) ∧ ∀ v ∈ e.1, T₀.Reachable v a
  have hside : ∀ p q, ((subdivide O T).deleteEdges {s(.old a, z)}).Adj p q →
      (side p ↔ side q) := by
    have hmid : ∀ (v : V) (e : {e : Sym2 V // IsInverted O T e}), v ∈ e.1 →
        ((subdivide O T).deleteEdges {s(.old a, z)}).Adj (.old v) (.mid e) →
        (side (.old v) ↔ side (.mid e)) := fun v e hv hadj => by
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 hv
      by_cases he : e.1 = s(a, b)
      · have hvb : v = b := by
          rcases Sym2.mem_iff.1 (he ▸ hv) with rfl | rfl
          · exfalso
            rcases hz with ⟨-, hn⟩ | ⟨e', rfl, he'⟩
            · exact hn (he ▸ e.2)
            · simp [show e' = e from Subtype.ext (he'.trans he.symm)] at hadj
          · rfl
        subst hvb
        exact iff_of_false hsep fun hs => hs.1 he
      · have hvw : T.Adj v w := by simpa [hw] using e.2.mem_edgeSet
        have h := reachable_deleteEdges_iff (a := a) (b := b) hvw (hw ▸ he)
        refine ⟨fun hs => ⟨he, fun x hx => ?_⟩, fun hs => hs.2 v hv⟩
        rcases Sym2.mem_iff.1 (hw ▸ hx) with rfl | rfl
        exacts [hs, h.1 hs]
    intro p q hpq
    cases p with
    | old v =>
      cases q with
      | old w =>
        simp only [deleteEdges_adj, subdivide_old_old, Set.mem_singleton_iff] at hpq
        refine reachable_deleteEdges_iff hpq.1.1 fun he => ?_
        rcases hz with ⟨rfl, -⟩ | ⟨e', -, he'⟩
        · apply hpq.2
          rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [rfl, Sym2.eq_swap]
        · exact hpq.1.2 (he ▸ he' ▸ e'.2)
      | mid e => exact hmid v e (deleteEdges_adj.1 hpq).1 hpq
    | mid e =>
      cases q with
      | old w => exact (hmid w e (deleteEdges_adj.1 hpq).1 hpq.symm).symm
      | mid e' => exact absurd (deleteEdges_adj.1 hpq).1 not_subdivide_mid_mid
  refine isBridge_iff.2 fun hr => ?_
  obtain ⟨W⟩ := hr
  have hall : ∀ {p q}, ((subdivide O T).deleteEdges {s(.old a, z)}).Walk p q →
      (side p ↔ side q) := fun W => by
    induction W with
    | nil => exact Iff.rfl
    | cons h _ ih => exact (hside _ _ h).trans ih
  have hza : side z := (hall W).1 (Reachable.refl a)
  rcases hz with ⟨rfl, -⟩ | ⟨e', rfl, he'⟩
  · exact hsep hza
  · exact hza.1 he'

variable {P : Subgroup O} {small : Set V} {fibre : V → ↥P} [MulAction ↥P V]

/-- **The subdivided tree is a rigid splitting of the larger group.** -/
theorem isRigidSplitting_subdivide [P.Normal]
    (h : IsRigidSplitting (⊤ : Subgroup ↥P) T small fibre)
    (hc : ∀ (p : ↥P) (v : V), (p : O) • v = p • v) (hadj : PreservesAdj O T)
    (hsm : ∀ (g : O) (v : V), g • v ∈ small ↔ v ∈ small) :
    IsRigidSplitting P (subdivide O T) (subdivideSmall O T small)
      (subdivideFibre O T fun v => (fibre v : O)) := by
  -- ends of inverted edges
  have hends : ∀ e : {e : Sym2 V // IsInverted O T e}, ∃ a b, e.1 = s(a, b) ∧ T.Adj a b ∧
      a ∉ small ∧ b ∉ small ∧ ∃ g : O, g • a = b ∧ g • b = a := fun ⟨e, he⟩ => by
    obtain ⟨a, b, rfl, hab, g, hg₁, hg₂⟩ := he
    have hab : T.Adj a b := by simpa using hab 1
    have : a ∉ small := fun ha =>
      h.notMem_of_adj ha hab (hg₁ ▸ (hsm g a).2 ha)
    exact ⟨a, b, rfl, hab, this, fun hb => this (hg₂ ▸ (hsm g b).2 hb), g, hg₁, hg₂⟩
  -- elements of the subgroup fixing a middle point fix the ends
  have hfix : ∀ g ∈ P, ∀ (e : {e : Sym2 V // IsInverted O T e}),
      g • (Subdivided.mid e : Subdivided O T) = .mid e → ∀ x ∈ e.1, g • x = x := by
    intro g hg e hge x hx
    obtain ⟨a, b, he, hab, -, -, -⟩ := hends e
    have hm : e.1.map (g • ·) = e.1 := congrArg Subtype.val (by simpa using hge)
    rw [he, Sym2.map_mk, Sym2.eq_iff] at hm
    rcases hm with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [he, Sym2.mem_iff] at hx
      rcases hx with rfl | rfl <;> assumption
    · rw [hc ⟨g, hg⟩] at ha hb
      exact absurd hb (h.noInversion ⟨g, hg⟩ hab ha)
  -- an edge of the new tree gives an old edge with the same elements of the subgroup fixing it
  have hedge : ∀ (v : V) (z : Subdivided O T), (subdivide O T).Adj (.old v) z →
      ∃ w, T.Adj v w ∧ (∀ g ∈ P, g • z = z → g • v = v → g • w = w) ∧
        (∀ g : O, g • w = w → g • v = v → g • z = z) ∧
        ((z = .old w) ∨ ∃ e, z = .mid e ∧ e.1 = s(v, w)) := by
    intro v z hz
    cases z with
    | old w => exact ⟨w, hz.1, fun g _ hgz _ => by simpa using hgz, fun g hg _ => by simpa using hg,
        Or.inl rfl⟩
    | mid e =>
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.1 (show v ∈ e.1 from hz)
      refine ⟨w, by simpa [hw] using e.2.mem_edgeSet,
        fun g hg hgz _ => hfix g hg e hgz w (by simp [hw]), fun g hgw hgv => ?_,
        Or.inr ⟨e, rfl, hw⟩⟩
      rw [smul_mid]
      exact congrArg Subdivided.mid (Subtype.ext (by simp [hw, hgv, hgw]))
  have hcomm : ∀ ⦃v w : V⦄, T.Adj v w → ∀ g ∈ P, ∀ k ∈ P, g • v = v → g • w = w → k • v = v →
      k • w = w → Commute g k := fun v w hvw g hg k hk h₁ h₂ h₃ h₄ => by
    rw [hc ⟨g, hg⟩] at h₁ h₂
    rw [hc ⟨k, hk⟩] at h₃ h₄
    exact congrArg Subtype.val (h.commute hvw ⟨g, hg⟩ trivial ⟨k, hk⟩ trivial h₁ h₂ h₃ h₄).eq
  have hnc : ∀ ⦃v w : V⦄, T.Adj v w → ∃ x ∈ P, ∃ y ∈ P, x • v = v ∧ x • w = w ∧ y • v = v ∧
      y • w = w ∧ IndependentPair x y := fun v w hvw => by
    obtain ⟨x, -, y, -, h₁, h₂, h₃, h₄, hind⟩ := h.noncyclic hvw
    rw [← hc] at h₁ h₂ h₃ h₄
    exact ⟨x, x.2, y, y.2, h₁, h₂, h₃, h₄,
      fun m n hmn => hind m n (Subtype.ext (by simpa using hmn))⟩
  exact
  { isTree := subdivide_isTree h.isTree
    preservesAdj := subdivide_preservesAdj hadj
    noInversion := fun g x y hxy h₁ h₂ => by
      cases x with
      | old v =>
        cases y with
        | old w =>
          simp only [smul_old, Subdivided.old.injEq] at h₁ h₂
          exact hxy.2 ⟨v, w, rfl, fun l => hadj l hxy.1, g, h₁, h₂⟩
        | mid e => simp at h₁
      | mid e =>
        cases y with
        | old w => simp at h₁
        | mid e' => exact not_subdivide_mid_mid hxy
    torsionFree := fun g hg n hn hgn =>
      congrArg Subtype.val (h.torsionFree ⟨g, hg⟩ trivial n hn (Subtype.ext (by simpa using hgn)))
    commute := fun x y hxy g hg k hk h₁ h₂ h₃ h₄ => by
      cases x with
      | old v =>
        obtain ⟨w, hvw, hto, -⟩ := hedge v y hxy
        simp only [smul_old, Subdivided.old.injEq] at h₁ h₃
        exact hcomm hvw g hg k hk h₁ (hto g hg h₂ h₁) h₃ (hto k hk h₄ h₃)
      | mid e =>
        cases y with
        | old v =>
          obtain ⟨w, hvw, hto, -⟩ := hedge v (.mid e) hxy.symm
          simp only [smul_old, Subdivided.old.injEq] at h₂ h₄
          exact hcomm hvw g hg k hk h₂ (hto g hg h₁ h₂) h₄ (hto k hk h₃ h₄)
        | mid e' => exact absurd hxy not_subdivide_mid_mid
    noncyclic := fun x y hxy => by
      cases x with
      | old v =>
        obtain ⟨w, hvw, -, hfrom, -⟩ := hedge v y hxy
        obtain ⟨a, ha, b, hb, h₁, h₂, h₃, h₄, hind⟩ := hnc hvw
        exact ⟨a, ha, b, hb, by simp [h₁], hfrom a h₂ h₁, by simp [h₃], hfrom b h₄ h₃, hind⟩
      | mid e =>
        cases y with
        | old v =>
          obtain ⟨w, hvw, -, hfrom, -⟩ := hedge v (.mid e) hxy.symm
          obtain ⟨a, ha, b, hb, h₁, h₂, h₃, h₄, hind⟩ := hnc hvw
          exact ⟨a, ha, b, hb, hfrom a h₂ h₁, by simp [h₁], hfrom b h₄ h₃, by simp [h₃], hind⟩
        | mid e' => exact absurd hxy not_subdivide_mid_mid
    star := fun x hx y z hy hz hyz g hg h₁ h₂ h₃ => by
      cases x with
      | mid e => exact absurd trivial hx
      | old v =>
        obtain ⟨w, hvw, hto, -, hw⟩ := hedge v y hy
        obtain ⟨w', hvw', hto', -, hw'⟩ := hedge v z hz
        simp only [smul_old, Subdivided.old.injEq] at h₂
        have hne : w ≠ w' := by
          rintro rfl
          rcases hw with rfl | ⟨e, rfl, he⟩ <;> rcases hw' with rfl | ⟨e', rfl, he'⟩
          · exact hyz rfl
          · exact hy.2 (he' ▸ e'.2)
          · exact hz.2 (he ▸ e.2)
          · exact hyz (congrArg Subdivided.mid (Subtype.ext (he.trans he'.symm)))
        have e₁ := hto g hg h₁ h₂
        have e₂ := hto' g hg h₃ h₂
        rw [hc ⟨g, hg⟩] at h₂ e₁ e₂
        obtain ⟨n, hn, j, hj⟩ := h.star v hx hvw hvw' hne ⟨g, hg⟩ trivial e₁ h₂ e₂
        exact ⟨n, hn, j, by simpa [subdivideFibre] using congrArg Subtype.val hj⟩
    fibre_ne := fun x y hxy m n hmn => by
      obtain ⟨hx, hy, hn⟩ := hxy
      cases x with
      | mid e => exact absurd trivial hx
      | old v =>
        cases y with
        | mid e => exact absurd trivial hy
        | old w =>
          have hvw : Neighbours T small v w := by
            refine ⟨hx, hy, ?_⟩
            rcases hn with hn | ⟨hne, s, hs, hsv, hsw⟩
            · exact Or.inl hn.1
            · cases s with
              | old s =>
                exact Or.inr ⟨fun e => hne (congrArg Subdivided.old e), s, hs, hsv.1, hsw.1⟩
              | mid e =>
                have he := (Sym2.mem_and_mem_iff (fun e => hne (congrArg Subdivided.old e))).1
                  ⟨(show v ∈ e.1 from hsv), (show w ∈ e.1 from hsw)⟩
                exact Or.inl (by simpa [he] using e.2.mem_edgeSet)
          simpa [subdivideFibre] using congrArg Subtype.val
            (h.fibre_ne hvw m n (Subtype.ext (by simpa [subdivideFibre] using hmn)))
    small_nbrs := fun s hs => by
      cases s with
      | old s =>
        obtain ⟨a, b, ha, hb, hab, hiff, g, hgs, hga⟩ := h.small_nbrs s hs
        rw [← hc] at hgs hga
        refine ⟨.old a, .old b, ha, hb, fun e => hab (Subdivided.old.inj e), fun x => ?_,
          g, by simp [hgs], by simp [hga]⟩
        cases x with
        | old x =>
          simp only [subdivide_old_old, Subdivided.old.injEq, hiff]
          refine and_iff_left_of_imp fun hx hi => ?_
          obtain ⟨c, d, hcd, -, k, hk, hk'⟩ := hi
          have hks : k • s = x ∨ k • x = s := by
            rcases Sym2.eq_iff.1 hcd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
          rcases hks with e | e
          · exact h.notMem_of_adj hs ((hiff x).2 hx) (e ▸ (hsm k s).2 hs)
          · exact h.notMem_of_adj hs ((hiff x).2 hx) ((hsm k x).1 (e ▸ hs))
        | mid e =>
          refine iff_of_false (fun hse => ?_) (by simp)
          obtain ⟨c, d, he, -, hc', hd', -⟩ := hends e
          rcases Sym2.mem_iff.1 (he ▸ (show s ∈ e.1 from hse)) with rfl | rfl <;> contradiction
      | mid e =>
        obtain ⟨a, b, he, hab, ha, hb, g, hg₁, hg₂⟩ := hends e
        refine ⟨.old a, .old b, ha, hb, fun h' => hab.ne (Subdivided.old.inj h'), fun x => ?_,
          g, ?_, by simp [hg₁]⟩
        · cases x with
          | old x => simp [he]
          | mid e' => simp
        · rw [smul_mid]
          exact congrArg Subdivided.mid (Subtype.ext (by simp [he, hg₁, hg₂, Sym2.eq_swap]))
    small_squares := fun s hs g hg k hk h₁ h₂ => by
      cases s with
      | old s =>
        simp only [smul_old, Subdivided.old.injEq] at h₁ h₂
        rw [hc ⟨g, hg⟩] at h₁
        rw [hc ⟨k, hk⟩] at h₂
        exact congrArg Subtype.val (h.small_squares s hs ⟨g, hg⟩ trivial ⟨k, hk⟩ trivial h₁ h₂).eq
      | mid e =>
        obtain ⟨a, b, he, hab, -⟩ := hends e
        have hm : ∀ x ∈ e.1, g • x = x ∧ k • x = x := fun x hx =>
          ⟨hfix g hg e h₁ x hx, hfix k hk e h₂ x hx⟩
        obtain ⟨ga, ka⟩ := hm a (by simp [he])
        obtain ⟨gb, kb⟩ := hm b (by simp [he])
        have := hcomm hab g hg k hk ga gb ka kb
        exact (this.mul_left this).mul_right (this.mul_left this)
    rigid := fun x hx => by
      cases x with
      | mid e => exact absurd trivial hx
      | old v =>
        refine (h.rigid v hx).congr
          { toFun := fun p => ⟨p.1.1, by
              simpa [hc] using p.2.1, p.1.2⟩
            invFun := fun p => ⟨⟨p.1, p.2.2⟩, by
              show (⟨p.1, p.2.2⟩ : ↥P) • v = v
              rw [← hc]
              exact Subdivided.old.inj p.2.1, trivial⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            map_mul' := fun _ _ => rfl } }

end LowDimensionalTopology.Splitting
