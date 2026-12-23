/-
The rigid splitting of a graph of groups with rigid and small vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Tree
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.Basic

/-!
# Rigid splittings from graphs of groups

A finite set of conditions on the vertices and darts of a graph of groups, relative to a normal
subgroup `P` of its group, makes the tree of the graph a rigid splitting.  At a vertex the fibre
is kept or inverted by conjugation, so the conjugate fibre does not depend on the representative
of a coset beyond a sign.

## Main definitions

* `LowDimensionalTopology.Splitting.IsRigidGraph`: the conditions.

## Main results

* `LowDimensionalTopology.Splitting.IsRigidGraph.isRigidSplitting`.
-/

noncomputable section

open SimpleGraph MulAction Canon.TreeSplitting

namespace LowDimensionalTopology.Splitting

variable {K V D : Type} [Group K] (Γ : GraphGroup K V D)

/-- The conditions on the vertices and darts of a graph of groups, relative to a subgroup of its
group, under which its tree is a rigid splitting. -/
structure IsRigidGraph (P : Subgroup Γ.Group) (small : Set V) (t : V → K) : Prop where
  /-- The fibre lies in the group of the vertex. -/
  fibre_mem : ∀ v, t v ∈ Γ.grp v
  /-- It is kept or inverted there. -/
  fibre_conj : ∀ v, ∀ g ∈ Γ.grp v, g * t v * g⁻¹ = t v ∨ g * t v * g⁻¹ = (t v)⁻¹
  /-- The subgroup meets the vertex groups without torsion. -/
  torsionFree : ∀ v, ∀ a : Γ.grp v, Γ.vert v a ∈ P → ∀ n : ℕ, 0 < n → a ^ n = 1 → a = 1
  /-- It meets the groups of darts in commutative groups. -/
  commute : ∀ d, ∀ a b : Γ.grp (Γ.src d), a.1 ∈ Γ.edge d → b.1 ∈ Γ.edge d →
    Γ.vert _ a ∈ P → Γ.vert _ b ∈ P → Commute a b
  /-- These are not cyclic. -/
  noncyclic : ∀ d, ∃ a b : Γ.grp (Γ.src d), a.1 ∈ Γ.edge d ∧ b.1 ∈ Γ.edge d ∧
    Γ.vert _ a ∈ P ∧ Γ.vert _ b ∈ P ∧ IndependentPair a b
  /-- Two edges at a rigid vertex share only the fibre. -/
  star : ∀ d d' : D, Γ.src d ∉ small → Γ.src d' = Γ.src d →
    ∀ g : K, g ∈ Γ.grp (Γ.src d) → (d = d' → g ∉ Γ.edge d) →
      ∀ a : Γ.grp (Γ.src d), a.1 ∈ Γ.edge d → g⁻¹ * a.1 * g ∈ Γ.edge d' → Γ.vert _ a ∈ P →
        ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, a.1 ^ n = t (Γ.src d) ^ j
  /-- The fibres at the ends of a dart between rigid vertices differ. -/
  fibre_ne : ∀ d, Γ.src d ∉ small → Γ.tgt d ∉ small → ∀ m n : ℤ,
    t (Γ.src d) ^ m ∈ Γ.edge d → Γ.tr d (t (Γ.src d) ^ m) = t (Γ.tgt d) ^ n →
      t (Γ.src d) ^ m = 1
  /-- The two fibres beside a small vertex differ. -/
  fibre_ne_small : ∀ d, Γ.src d ∈ small → Γ.tgt d ∉ small →
    ∀ g ∈ Γ.grp (Γ.src d), g ∉ Γ.edge d → ∀ m n : ℤ, t (Γ.tgt d) ^ m ∈ Γ.edge (Γ.rev d) →
      t (Γ.tgt d) ^ n ∈ Γ.edge (Γ.rev d) →
      Γ.tr (Γ.rev d) (t (Γ.tgt d) ^ m) = g * Γ.tr (Γ.rev d) (t (Γ.tgt d) ^ n) * g⁻¹ →
        t (Γ.tgt d) ^ m = 1
  /-- A small vertex has one dart, with a subgroup of index two, to a rigid vertex. -/
  small_dart : ∀ v ∈ small, ∃ d, Γ.src d = v ∧ (∀ d', Γ.src d' = v → d' = d) ∧
    Γ.tgt d ∉ small ∧ ∃ g ∈ Γ.grp v, g ∉ Γ.edge d ∧
      ∀ k ∈ Γ.grp v, k ∈ Γ.edge d ∨ g⁻¹ * k ∈ Γ.edge d
  /-- Squares at a small vertex commute. -/
  small_squares : ∀ v ∈ small, ∀ a b : Γ.grp v, Γ.vert v a ∈ P → Γ.vert v b ∈ P →
    Commute (a * a) (b * b)
  /-- The group of a rigid vertex meets the subgroup in a rigid group. -/
  rigid : ∀ v ∉ small, IsRigid ↥(P.comap (Γ.vert v))

/-- The fibre at a vertex of the tree. -/
def treeFibre (t : V → K) (a : Γ.Vertex) : Γ.Group :=
  a.2.out * Γ.vertOf a.1 (t a.1) * a.2.out⁻¹

/-- The small vertices of the tree. -/
def treeSmall (small : Set V) : Set Γ.Vertex := {a | a.1 ∈ small}

variable {Γ}

/-- The stabiliser of a vertex of the tree. -/
theorem smul_eq_iff {v : V} {x z : Γ.Group} :
    z • (⟨v, (x : Γ.Group)⟩ : Γ.Vertex) = ⟨v, (x : Γ.Group)⟩ ↔
      ∃ a : Γ.grp v, z = x * Γ.vert v a * x⁻¹ := by
  show (⟨v, ((z * x : Γ.Group) : Γ.Group)⟩ : Γ.Vertex) = _ ↔ _
  rw [Γ.vertex_eq_iff]
  constructor
  · rintro ⟨-, a, ha⟩
    exact ⟨a⁻¹, by rw [map_inv, ha]; group⟩
  · rintro ⟨a, rfl⟩
    exact ⟨rfl, a⁻¹, by rw [map_inv]; group⟩

/-- The neighbours of a vertex. -/
theorem exists_of_adj {v : V} {x : Γ.Group} {b : Γ.Vertex}
    (h : Γ.tree.Adj ⟨v, (x : Γ.Group)⟩ b) :
    ∃ d, Γ.src d = v ∧ ∃ g ∈ Γ.grp (Γ.src d),
      b = ⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩ := by
  obtain ⟨d, y, ha, rfl⟩ := Γ.tree_adj_iff.1 h
  obtain ⟨rfl, g, hg⟩ := Γ.vertex_eq_iff.1 ha
  exact ⟨d, rfl, g.1, g.2, by rw [Γ.vertOf_mem g.2, hg, mul_inv_cancel_left]⟩

/-- A vertex along a dart is a neighbour. -/
theorem adj_dart (d : D) (x : Γ.Group) {g : K} (hg : g ∈ Γ.grp (Γ.src d)) :
    Γ.tree.Adj ⟨Γ.src d, (x : Γ.Group)⟩
      ⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩ := by
  refine Γ.tree_adj_iff.2 ⟨d, x * Γ.vertOf (Γ.src d) g, ?_, rfl⟩
  exact Γ.vertex_eq_iff.2 ⟨rfl, ⟨g, hg⟩, by rw [inv_mul_cancel_left, Γ.vertOf_mem hg]⟩

/-- The stabiliser of an edge. -/
theorem edge_of_fixed {d : D} {x : Γ.Group} {g : K} (hg : g ∈ Γ.grp (Γ.src d))
    {a : Γ.grp (Γ.src d)}
    (h : (x * Γ.vert _ a * x⁻¹) • (⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩ :
      Γ.Vertex) = ⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩) :
    g⁻¹ * a.1 * g ∈ Γ.edge d := by
  have hag := mul_mem a.2 hg
  have e : x * Γ.vert _ a * x⁻¹ * (x * Γ.vertOf (Γ.src d) g * Γ.dart d) =
      x * Γ.vertOf (Γ.src d) (a.1 * g) * Γ.dart d := by
    rw [Γ.vertOf_mul a.2 hg, Γ.vertOf_mem a.2, Subtype.coe_eta]; group
  replace h : (⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) (a.1 * g) * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
      ⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩ := e ▸ h
  rw [show g⁻¹ * a.1 * g = (g⁻¹ * (a.1 * g)) by group]
  exact (Γ.dart_coset_eq_iff x hg hag).1 h.symm

/-- What fixes the two ends of an edge comes from the subgroup of the dart. -/
theorem exists_of_fixed {d : D} {x z : Γ.Group}
    (h1 : z • (⟨Γ.src d, (x : Γ.Group)⟩ : Γ.Vertex) = ⟨Γ.src d, (x : Γ.Group)⟩)
    (h2 : z • (⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
      ⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩) :
    ∃ a : Γ.grp (Γ.src d), a.1 ∈ Γ.edge d ∧ z = x * Γ.vert _ a * x⁻¹ := by
  obtain ⟨a, rfl⟩ := smul_eq_iff.1 h1
  refine ⟨a, ?_, rfl⟩
  have h3 := edge_of_fixed (x := x) (g := 1) (one_mem (Γ.grp (Γ.src d))) (a := a)
  simp only [Γ.vertOf_one, mul_one, inv_one, one_mul] at h3
  exact h3 h2

/-- An element of the subgroup of a dart, carried along it. -/
theorem vert_mul_dart' {d : D} (a : Γ.grp (Γ.src d)) (ha : a.1 ∈ Γ.edge d) :
    Γ.vert _ a * Γ.dart d = Γ.dart d * Γ.vert (Γ.tgt d) ⟨Γ.tr d a.1, Γ.tr_mem_grp ha⟩ :=
  Γ.vert_mul_dart ha

namespace IsRigidGraph

variable {P : Subgroup Γ.Group} {small : Set V} {t : V → K} (h : IsRigidGraph Γ P small t)
include h

/-- The conjugate fibre is the fibre up to sign, whatever the representative. -/
theorem treeFibre_eq (v : V) (x : Γ.Group) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ treeFibre Γ t ⟨v, (x : Γ.Group)⟩ =
      x * Γ.vert v ⟨t v, h.fibre_mem v⟩ ^ s * x⁻¹ := by
  obtain ⟨⟨_, g, rfl⟩, hg⟩ := QuotientGroup.mk_out_eq_mul (Γ.vert v).range x
  unfold treeFibre
  rw [Γ.vertOf_mem (h.fibre_mem v), hg]
  have e : x * Γ.vert v g * Γ.vert v ⟨t v, h.fibre_mem v⟩ * (x * Γ.vert v g)⁻¹ =
      x * Γ.vert v (g * ⟨t v, h.fibre_mem v⟩ * g⁻¹) * x⁻¹ := by
    simp only [map_mul, map_inv]; group
  rcases h.fibre_conj v g g.2 with h1 | h1
  · refine ⟨1, Or.inl rfl, e.trans ?_⟩
    rw [zpow_one, show (g * ⟨t v, h.fibre_mem v⟩ * g⁻¹ : Γ.grp v) = ⟨t v, h.fibre_mem v⟩ from
      Subtype.ext h1]
  · refine ⟨-1, Or.inr rfl, e.trans ?_⟩
    rw [show (g * ⟨t v, h.fibre_mem v⟩ * g⁻¹ : Γ.grp v) = ⟨t v, h.fibre_mem v⟩⁻¹ from
      Subtype.ext h1, map_inv, zpow_neg_one]

variable [hP : P.Normal]

omit h in
/-- A conjugate lies in the normal subgroup with the element. -/
theorem conj_mem_iff {x a : Γ.Group} : x * a * x⁻¹ ∈ P ↔ a ∈ P := by
  refine ⟨fun ha => ?_, fun ha => hP.conj_mem a ha x⟩
  simpa [mul_assoc] using hP.conj_mem _ ha x⁻¹

/-- The subgroup is torsion free: what has finite order fixes a vertex. -/
theorem eq_one_of_pow {z : Γ.Group} (hz : z ∈ P) {n : ℕ} (hn : 0 < n) (h1 : z ^ n = 1) :
    z = 1 := by
  let H := Subgroup.zpowers z
  let a₀ : Γ.Vertex := Γ.endVertex []
  have hfin : IsOfFinOrder z := isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, h1⟩
  have horb : (MulAction.orbit H a₀).Finite := by
    have : Finite H := hfin.finite_zpowers.to_subtype
    exact Set.finite_range _
  obtain ⟨B, hB⟩ := ((horb.prod horb).image fun p => Γ.tree.dist p.1 p.2).bddAbove
  obtain ⟨⟨v, x⟩, hv⟩ := exists_fixed_of_bounded (G := H) (S := MulAction.orbit H a₀) Γ.isTree_tree
    (fun g _ _ hab => Γ.tree_adj_smul g.1 hab)
    (fun g _ _ hab e1 e2 => Γ.smul_ne_of_adj g.1 hab e1 e2)
    ⟨a₀, mem_orbit_self a₀⟩
    (fun p hp q hq => hB ⟨(p, q), ⟨hp, hq⟩, rfl⟩)
    fun g p ⟨k, hk⟩ => ⟨g * k, by rw [← hk]; exact mul_smul g k a₀⟩
  induction x using QuotientGroup.induction_on with | H x =>
  obtain ⟨a, rfl⟩ := smul_eq_iff.1 (hv ⟨z, Subgroup.mem_zpowers z⟩)
  rw [h.torsionFree v a (conj_mem_iff.1 hz) n hn (Γ.vert_injective v (by
    have e := h1; rw [conj_pow] at e; rw [map_pow, map_one]
    simpa [mul_assoc] using congrArg (fun w => x⁻¹ * w * x) e))]
  simp

omit hP in
/-- A power of the fibre at a vertex fixes it. -/
theorem smul_treeFibre (a : Γ.Vertex) (m : ℤ) : treeFibre Γ t a ^ m • a = a := by
  obtain ⟨v, x⟩ := a
  induction x using QuotientGroup.induction_on with | H x =>
  obtain ⟨s, -, e⟩ := h.treeFibre_eq v x
  rw [e, conj_zpow, ← map_zpow, ← map_zpow]
  exact smul_eq_iff.2 ⟨_, rfl⟩

omit hP in
/-- The fibres of neighbours have no power in common. -/
theorem noCommonPower {a b : Γ.Vertex}
    (hab : Neighbours Γ.tree (treeSmall Γ small) a b) :
    NoCommonPower (treeFibre Γ t a) (treeFibre Γ t b) := by
  intro m n e
  have hzb : treeFibre Γ t a ^ m • b = b := e ▸ h.smul_treeFibre b n
  have hza := h.smul_treeFibre a m
  obtain ⟨ha, hb, hadj | ⟨hne, c, hc, hca, hcb⟩⟩ := hab
  · obtain ⟨d, x, rfl, rfl⟩ := Γ.tree_adj_iff.1 hadj
    obtain ⟨w, hw, hw'⟩ := exists_of_fixed hza hzb
    obtain ⟨s, -, hs⟩ := h.treeFibre_eq (Γ.src d) x
    obtain ⟨s', -, hs'⟩ := h.treeFibre_eq (Γ.tgt d) (x * Γ.dart d)
    rw [hs, conj_zpow, ← zpow_mul, ← map_zpow] at hw' e ⊢
    rw [hs', conj_zpow, ← zpow_mul, ← map_zpow] at e
    have hw1 : (⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.src d)) ^ (s * m) = w :=
      Γ.vert_injective _ (by simpa using hw')
    have e' : Γ.dart d * Γ.vert _ ⟨Γ.tr d w.1, Γ.tr_mem_grp hw⟩ =
        Γ.dart d * Γ.vert _ ((⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.tgt d)) ^ (s' * n)) := by
      rw [← vert_mul_dart' w hw, ← hw1]
      have := congrArg (fun z => x⁻¹ * z * (x * Γ.dart d)) e
      simpa [mul_assoc] using this
    have e'' := congrArg Subtype.val (Γ.vert_injective _ (mul_left_cancel e'))
    have h1 := h.fibre_ne d ha hb (s * m) (s' * n) (by simpa [← hw1] using hw)
      (by simpa [← hw1] using e'')
    rw [show (⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.src d)) ^ (s * m) = 1 from
      Subtype.ext (by simpa using h1)]
    simp
  · have hzc : treeFibre Γ t a ^ m • c = c := by
      set z := treeFibre Γ t a ^ m
      by_contra hzc
      have p1 : (Walk.cons hca.symm (Walk.cons hcb Walk.nil)).IsPath := by
        simp [hca.symm.ne, hcb.ne, hne]
      have h2 : Γ.tree.Adj (z • c) a ∧ Γ.tree.Adj (z • c) b :=
        ⟨by simpa [hza] using Γ.tree_adj_smul z hca, by simpa [hzb] using Γ.tree_adj_smul z hcb⟩
      have p2 : (Walk.cons h2.1.symm (Walk.cons h2.2 Walk.nil)).IsPath := by
        simp [h2.1.symm.ne, h2.2.ne, hne]
      exact hzc (Eq.symm (by
        simpa using congrArg Walk.snd ((Γ.isTree_tree.existsUnique_path a b).unique p1 p2)))
    obtain ⟨v, x⟩ := c
    induction x using QuotientGroup.induction_on with | H x =>
    obtain ⟨d, rfl, g₁, hg₁, rfl⟩ := exists_of_adj hca
    obtain ⟨d', hd', g₂, hg₂, rfl⟩ := exists_of_adj hcb
    obtain ⟨d₀, -, honly, -⟩ := h.small_dart _ hc
    obtain rfl : d = d' := (honly d rfl).trans (honly d' hd').symm
    have hg : g₁⁻¹ * g₂ ∉ Γ.edge d := fun hm => hne ((Γ.dart_coset_eq_iff x hg₁ hg₂).2 hm)
    obtain ⟨w, hw⟩ := smul_eq_iff.1 hzc
    rw [hw] at hza hzb
    have h1 := edge_of_fixed hg₁ hza
    have h2 := edge_of_fixed hg₂ hzb
    obtain ⟨s, -, hs⟩ := h.treeFibre_eq (Γ.tgt d) (x * Γ.vertOf (Γ.src d) g₁ * Γ.dart d)
    obtain ⟨s', -, hs'⟩ := h.treeFibre_eq (Γ.tgt d) (x * Γ.vertOf (Γ.src d) g₂ * Γ.dart d)
    have key : ∀ (g : K) (hg : g ∈ Γ.grp (Γ.src d)) (h1 : g⁻¹ * w.1 * g ∈ Γ.edge d) (k : ℤ),
        x * Γ.vert _ w * x⁻¹ = (x * Γ.vertOf (Γ.src d) g * Γ.dart d) *
          Γ.vert _ ((⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.tgt d)) ^ k) *
            (x * Γ.vertOf (Γ.src d) g * Γ.dart d)⁻¹ →
        Γ.tr d (g⁻¹ * w.1 * g) = t (Γ.tgt d) ^ k := by
      intro g hg h1 k hk
      have e3 := vert_mul_dart' (⟨g⁻¹, inv_mem hg⟩ * w * ⟨g, hg⟩) h1
      rw [map_mul, map_mul, show Γ.vert (Γ.src d) ⟨g⁻¹, inv_mem hg⟩ = (Γ.vert _ ⟨g, hg⟩)⁻¹ from
        map_inv (Γ.vert (Γ.src d)) ⟨g, hg⟩] at e3
      have e4 := congrArg (fun z => (x * Γ.vert (Γ.src d) ⟨g, hg⟩ * Γ.dart d)⁻¹ * z *
        (x * Γ.vert (Γ.src d) ⟨g, hg⟩ * Γ.dart d)) hk
      rw [Γ.vertOf_mem hg] at e4
      have e5 : Γ.dart d * Γ.vert _ ⟨_, Γ.tr_mem_grp h1⟩ =
          Γ.dart d * Γ.vert _ ((⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.tgt d)) ^ k) := by
        refine e3.symm.trans ?_
        have := congrArg (fun z => Γ.dart d * z) e4
        simpa [mul_assoc] using this
      simpa using congrArg Subtype.val (Γ.vert_injective _ (mul_left_cancel e5))
    rw [hs, conj_zpow, ← zpow_mul, ← map_zpow] at hw e
    rw [hs', conj_zpow, ← zpow_mul, ← map_zpow] at e
    have k1 := key g₁ hg₁ h1 (s * m) hw.symm
    have k2 := key g₂ hg₂ h2 (s' * n) (hw.symm.trans e)
    have m1 := Γ.tr_mem d _ h1
    have m2 := Γ.tr_mem d _ h2
    rw [k1] at m1
    rw [k2] at m2
    have h3 := h.fibre_ne_small d hc ha _ (mul_mem (inv_mem hg₁) hg₂) hg _ _ m1 m2 (by
      rw [← k1, ← k2, Γ.tr_rev d _ h1, Γ.tr_rev d _ h2]; group)
    rw [hs, conj_zpow, ← zpow_mul, ← map_zpow,
      show (⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.tgt d)) ^ (s * m) = 1 from
        Subtype.ext (by simpa using h3)]
    simp

/-- Two edges at a rigid vertex share only the fibre. -/
theorem star_tree {c : Γ.Vertex} (hc : c ∉ treeSmall Γ small) {a b : Γ.Vertex}
    (hca : Γ.tree.Adj c a) (hcb : Γ.tree.Adj c b) (hab : a ≠ b) {z : Γ.Group} (hz : z ∈ P)
    (hza : z • a = a) (hzc : z • c = c) (hzb : z • b = b) :
    ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, z ^ n = treeFibre Γ t c ^ j := by
  obtain ⟨v, x⟩ := c
  induction x using QuotientGroup.induction_on with | H x =>
  obtain ⟨d, rfl, g₁, hg₁, rfl⟩ := exists_of_adj hca
  obtain ⟨d', hd', g₂, hg₂, rfl⟩ := exists_of_adj hcb
  rw [hd'] at hg₂
  obtain ⟨w, rfl⟩ := smul_eq_iff.1 hzc
  have h1 := edge_of_fixed hg₁ hza
  have key : ∀ (v : V), Γ.src d' = v → ∀ (w : Γ.grp v) (g : K), g ∈ Γ.grp v →
      (x * Γ.vert v w * x⁻¹) • (⟨Γ.tgt d', (x * Γ.vertOf (Γ.src d') g * Γ.dart d' : Γ.Group)⟩ :
        Γ.Vertex) = ⟨Γ.tgt d', (x * Γ.vertOf (Γ.src d') g * Γ.dart d' : Γ.Group)⟩ →
      g⁻¹ * w.1 * g ∈ Γ.edge d' := by
    rintro v rfl w g hg hfix
    exact edge_of_fixed hg hfix
  have h2 : g₂⁻¹ * w.1 * g₂ ∈ Γ.edge d' := key _ hd' w g₂ hg₂ hzb
  set g₁' : Γ.grp (Γ.src d) := ⟨g₁, hg₁⟩
  have hmem : Γ.vert _ (g₁'⁻¹ * w * g₁') ∈ P := by
    simpa using (conj_mem_iff (x := (Γ.vert _ g₁')⁻¹)).2 (conj_mem_iff.1 hz)
  obtain ⟨n, hn, j, hj⟩ := h.star d d' hc hd' (g₁⁻¹ * g₂) (mul_mem (inv_mem hg₁) hg₂)
    (fun e hm => hab (by subst e; exact (Γ.dart_coset_eq_iff x hg₁ hg₂).2 hm))
    (g₁'⁻¹ * w * g₁') h1 (by
      show (g₁⁻¹ * g₂)⁻¹ * (g₁⁻¹ * w.1 * g₁) * (g₁⁻¹ * g₂) ∈ _
      simpa [mul_assoc] using h2) hmem
  refine ⟨n, hn, ?_⟩
  obtain ⟨s, hs1, hs⟩ := h.treeFibre_eq (Γ.src d) x
  obtain ⟨r, hr⟩ : ∃ r : ℤ, w ^ n = (⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.src d)) ^ r := by
    have hw : w ^ n = g₁' * (⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.src d)) ^ j * g₁'⁻¹ := by
      rw [← show (g₁'⁻¹ * w * g₁') ^ n = (⟨t _, h.fibre_mem _⟩ : Γ.grp (Γ.src d)) ^ j from
        Subtype.ext (by simpa using hj), show g₁'⁻¹ * w * g₁' = g₁'⁻¹ * w * g₁'⁻¹⁻¹ by simp,
        conj_pow]
      group
    rw [← conj_zpow] at hw
    rcases h.fibre_conj _ g₁ hg₁ with h1 | h1
    · exact ⟨j, hw.trans (congrArg (· ^ j) (Subtype.ext h1))⟩
    · exact ⟨-j, hw.trans ((congrArg (· ^ j) (Subtype.ext (a2 := ⟨t _, h.fibre_mem _⟩⁻¹) h1)).trans
        (by rw [inv_zpow, zpow_neg]))⟩
  refine ⟨s * r, ?_⟩
  rw [hs, conj_pow, conj_zpow, ← map_pow, hr, ← zpow_mul, ← map_zpow,
    show s * (s * r) = r by rcases hs1 with rfl | rfl <;> simp]

/-- **The tree of the graph of groups is a rigid splitting.** -/
theorem isRigidSplitting :
    IsRigidSplitting P Γ.tree (treeSmall Γ small) (treeFibre Γ t) where
  isTree := Γ.isTree_tree
  preservesAdj g _ _ hab := Γ.tree_adj_smul g hab
  noInversion g _ _ hab h1 h2 := Γ.smul_ne_of_adj g hab h1 h2
  torsionFree _ hg _ hn h1 := h.eq_one_of_pow hg hn h1
  commute := fun a b hab z hz k hk h1 h2 h3 h4 => by
    obtain ⟨d, x, rfl, rfl⟩ := Γ.tree_adj_iff.1 hab
    obtain ⟨u, hu, rfl⟩ := exists_of_fixed h1 h2
    obtain ⟨w, hw, rfl⟩ := exists_of_fixed h3 h4
    exact Commute.conj ((h.commute d u w hu hw (conj_mem_iff.1 hz) (conj_mem_iff.1 hk)).map _) x
  noncyclic := fun a b hab => by
    obtain ⟨d, x, rfl, rfl⟩ := Γ.tree_adj_iff.1 hab
    obtain ⟨u, w, hu, hw, huP, hwP, hind⟩ := h.noncyclic d
    have fix : ∀ u : Γ.grp (Γ.src d), u.1 ∈ Γ.edge d →
        (x * Γ.vert _ u * x⁻¹) • (⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ : Γ.Vertex) =
          ⟨Γ.tgt d, (x * Γ.dart d : Γ.Group)⟩ := fun u hu => smul_eq_iff.2
      ⟨⟨_, Γ.tr_mem_grp hu⟩, by rw [mul_assoc x (Γ.dart d), ← vert_mul_dart' u hu]; group⟩
    exact ⟨_, conj_mem_iff.2 huP, _, conj_mem_iff.2 hwP, smul_eq_iff.2 ⟨u, rfl⟩, fix u hu,
      smul_eq_iff.2 ⟨w, rfl⟩, fix w hw, fun m n e => hind m n (Γ.vert_injective _ (by
        rw [conj_zpow, conj_zpow] at e; simpa using e))⟩
  star := fun c hc a b hca hcb hab z hz h1 h2 h3 => h.star_tree hc hca hcb hab hz h1 h2 h3
  fibre_ne := fun _ _ hab => h.noCommonPower hab
  small_nbrs := fun s hs => by
    obtain ⟨v, x⟩ := s
    induction x using QuotientGroup.induction_on with | H x =>
    obtain ⟨d, rfl, honly, hrig, g, hg, hgn, hcov⟩ := h.small_dart v hs
    refine ⟨⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) 1 * Γ.dart d : Γ.Group)⟩,
      ⟨Γ.tgt d, (x * Γ.vertOf (Γ.src d) g * Γ.dart d : Γ.Group)⟩, hrig, hrig,
      fun e => hgn (by simpa using (Γ.dart_coset_eq_iff x (one_mem _) hg).1 e),
      fun b => ⟨fun hb => ?_, ?_⟩, x * Γ.vert _ ⟨g, hg⟩ * x⁻¹, smul_eq_iff.2 ⟨_, rfl⟩, ?_⟩
    · obtain ⟨d', hd', k, hk, rfl⟩ := exists_of_adj hb
      obtain rfl := honly d' hd'
      rcases hcov k hk with hm | hm
      · exact Or.inl ((Γ.dart_coset_eq_iff x (one_mem _) hk).2 (by simpa using hm)).symm
      · exact Or.inr ((Γ.dart_coset_eq_iff x hg hk).2 hm).symm
    · rintro (rfl | rfl)
      exacts [adj_dart d x (one_mem _), adj_dart d x hg]
    · show (⟨Γ.tgt d, ((_ * _ : Γ.Group) : Γ.Group)⟩ : Γ.Vertex) = _
      rw [Γ.vertOf_mem hg, Γ.vertOf_one]
      congr 2
      group
  small_squares := fun s hs z hz k hk h1 h2 => by
    obtain ⟨v, x⟩ := s
    induction x using QuotientGroup.induction_on with | H x =>
    obtain ⟨u, rfl⟩ := smul_eq_iff.1 h1
    obtain ⟨w, rfl⟩ := smul_eq_iff.1 h2
    rw [conj_mul, conj_mul, ← map_mul, ← map_mul]
    exact Commute.conj ((h.small_squares v hs u w (conj_mem_iff.1 hz) (conj_mem_iff.1 hk)).map _) x
  rigid := fun a ha => by
    obtain ⟨v, x⟩ := a
    induction x using QuotientGroup.induction_on with | H x =>
    refine (h.rigid v ha).congr
      (MulEquiv.ofBijective
        (MonoidHom.mk' (fun u => ⟨x * Γ.vert v u.1 * x⁻¹, smul_eq_iff.2 ⟨_, rfl⟩,
          conj_mem_iff.2 u.2⟩) fun u w => Subtype.ext (by simp [mul_assoc])) ⟨?_, ?_⟩)
    · intro u w e
      exact Subtype.ext (Γ.vert_injective v (by simpa using congrArg Subtype.val e))
    · rintro ⟨z, hz1, hz2⟩
      obtain ⟨u, rfl⟩ := smul_eq_iff.1 hz1
      exact ⟨⟨u, conj_mem_iff.1 hz2⟩, rfl⟩

end IsRigidGraph

end LowDimensionalTopology.Splitting
