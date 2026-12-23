/-
Graphs of groups with standard marked vertices have rigid splittings.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphSystems.VertexMembers
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Splitting.OfGraph

/-!
# Standard vertices and standard graphs

A standard vertex has injective ends of even translations and odd reflections, an even part
without torsion, and a fibre that is kept or inverted.  It is small, with one end of index two,
or rigid, and then two ends share only the fibre.  A standard graph has standard vertices, one
end for each dart and independent fibres across each dart.  Its tree is a rigid splitting.

## Main definitions

* `LowDimensionalTopology.Refuter.IsStandardVertex`, `LowDimensionalTopology.Refuter.IsStandardGraph`.

## Main results

* `LowDimensionalTopology.Refuter.IsStandardGraph.isRigidGraph`.
-/

open LowDimensionalTopology.GraphSystems LowDimensionalTopology.Splitting DihedralGroup

namespace LowDimensionalTopology.Refuter

variable {G : Type} [Group G]

/-- The parities on an end: even translations, odd reflections. -/
def IsEvenEnd (parity : G →* Multiplicative (ZMod 2)) : MarkedEnd G → Prop
  | .inl m => ∀ y, parity (m y) = 1
  | .inr m => (∀ t, parity (m (t, 1)) = 1) ∧
      ∀ i, parity (m (1, sr i)) = Multiplicative.ofAdd 1

/-- **The conditions on one marked vertex**, small or rigid. -/
structure IsStandardVertex (X : MarkedVertex G) (small : Prop) : Prop where
  /-- The fibre is kept or inverted. -/
  fibre_conj : ∀ g, g * X.fibre * g⁻¹ = X.fibre ∨ g * X.fibre * g⁻¹ = X.fibre⁻¹
  /-- The even part has no torsion. -/
  torsionFree : ∀ a, X.parity a = 1 → IsOfFinOrder a → a = 1
  /-- The ends are injective. -/
  injective : ∀ e ∈ X.ends, (X.mark e).Injective
  /-- The ends have the standard parities. -/
  evenEnd : ∀ e ∈ X.ends, IsEvenEnd X.parity (X.mark e)
  /-- Two ends of a rigid vertex share only the fibre. -/
  star : ¬ small → ∀ e ∈ X.ends, ∀ e' ∈ X.ends, ∀ g, (e = e' → g ∉ (X.mark e).range) →
    ∀ a ∈ (X.mark e).range, g⁻¹ * a * g ∈ (X.mark e').range → X.parity a = 1 →
      ∃ n : ℕ, 0 < n ∧ ∃ j : ℤ, a ^ n = X.fibre ^ j
  /-- The even part of a rigid vertex is rigid. -/
  rigid : ¬ small → IsRigid ↥X.parity.ker
  /-- A small vertex has one end, of index two. -/
  small_end : small → ∃ e, X.ends = [e] ∧ ∃ g, g ∉ (X.mark e).range ∧
    ∀ k, k ∈ (X.mark e).range ∨ g⁻¹ * k ∈ (X.mark e).range
  /-- Squares of even elements of a small vertex commute. -/
  small_squares : small → ∀ a b, X.parity a = 1 → X.parity b = 1 → Commute (a * a) (b * b)

/-- The even elements of an end commute. -/
theorem commute_of_mem_range {X : MarkedVertex G} {small : Prop} (h : IsStandardVertex X small)
    {e : ℕ} (he : e ∈ X.ends) {a b : G} (ha : a ∈ (X.mark e).range)
    (hb : b ∈ (X.mark e).range) (ha' : X.parity a = 1) (hb' : X.parity b = 1) : Commute a b := by
  have hev := h.evenEnd e he
  rcases hm : X.mark e with m | m <;> rw [hm] at ha hb hev
  · obtain ⟨y, rfl⟩ := ha
    obtain ⟨z, rfl⟩ := hb
    exact (Commute.all y z).map m
  · obtain ⟨⟨t, p⟩, rfl⟩ := ha
    obtain ⟨⟨t', q⟩, rfl⟩ := hb
    have key : ∀ (t : Multiplicative ℤ) (p : DihedralGroup 0),
        X.parity (m (t, p)) = 1 → ∃ i, p = r i := by
      intro t p hp
      rcases p with i | i
      · exact ⟨i, rfl⟩
      · have h1 : (t, (sr i : DihedralGroup 0)) = (t, 1) * ((1 : Multiplicative ℤ), sr i) := by
          simp
        rw [h1, map_mul, map_mul, hev.1, hev.2, one_mul] at hp
        exact absurd hp (by decide)
    obtain ⟨i, rfl⟩ := key t p ha'
    obtain ⟨j, rfl⟩ := key t' q hb'
    exact (Commute.prod (Commute.all t t') (by
      rw [commute_iff_eq, r_mul_r, r_mul_r, add_comm])).map m

/-- An end holds an independent pair of even elements. -/
theorem exists_independent {X : MarkedVertex G} {small : Prop} (h : IsStandardVertex X small)
    {e : ℕ} (he : e ∈ X.ends) :
    ∃ a ∈ (X.mark e).range, ∃ b ∈ (X.mark e).range, X.parity a = 1 ∧ X.parity b = 1 ∧
      IndependentPair a b := by
  have hev := h.evenEnd e he
  have hinj := h.injective e he
  rcases hm : X.mark e with m | m <;> rw [hm] at hev hinj
  · refine ⟨_, ⟨Multiplicative.ofAdd (Pi.single 0 1), rfl⟩,
      _, ⟨Multiplicative.ofAdd (Pi.single 1 1), rfl⟩, hev _, hev _, fun k l hkl => ?_⟩
    rw [← map_zpow m, ← map_zpow m] at hkl
    have h1 := congrArg Multiplicative.toAdd (hinj hkl)
    simp only [toAdd_zpow, toAdd_ofAdd] at h1
    exact ⟨by simpa using congrFun h1 0, by simpa [eq_comm] using congrFun h1 1⟩
  · refine ⟨_, ⟨(Multiplicative.ofAdd 1, 1), rfl⟩, _, ⟨((1 : Multiplicative ℤ), r 1), rfl⟩,
      hev.1 _, ?_, fun k l hkl => ?_⟩
    · rw [show ((1 : Multiplicative ℤ), (r 1 : DihedralGroup 0)) = (1, sr 0) * (1, sr 1) by simp,
        map_mul, map_mul, hev.2, hev.2]
      decide
    · rw [← map_zpow, ← map_zpow] at hkl
      obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hinj hkl)
      refine ⟨by simpa using congrArg Multiplicative.toAdd h1, ?_⟩
      have h3 : (r 1 : DihedralGroup 0) ^ l = r 0 := by
        rw [Prod.pow_snd, Prod.pow_snd, one_zpow] at h2
        exact h2.symm
      rw [r_one_zpow] at h3
      exact DihedralGroup.r.inj h3

variable {K V D : Type} [Group K] (Γ : GraphGroup K V D)

/-- **A graph of groups with standard vertices.** -/
structure IsStandardGraph (χ : Γ.Group →* Multiplicative (ZMod 2))
    (X : ∀ v, MarkedVertex ↥(Γ.grp v)) (small : Set V) (endOf : D → ℕ) : Prop where
  /-- The vertices are standard. -/
  vertex : ∀ v, IsStandardVertex (X v) (v ∈ small)
  /-- Their parities are that of the graph. -/
  parity_eq : ∀ v a, χ (Γ.vert v a) = (X v).parity a
  /-- The end of a dart is at its start. -/
  mem_ends : ∀ d, endOf d ∈ (X (Γ.src d)).ends
  /-- Different darts at one vertex have different ends. -/
  inj : ∀ d d', Γ.src d = Γ.src d' → endOf d = endOf d' → d = d'
  /-- The subgroup of a dart is the group of its end. -/
  edge_eq : ∀ d, Γ.edge d = ((X (Γ.src d)).mark (endOf d)).range.map (Γ.grp (Γ.src d)).subtype
  /-- A small vertex has a dart, to a rigid vertex. -/
  small_dart : ∀ v ∈ small, ∃ d, Γ.src d = v ∧ Γ.tgt d ∉ small
  /-- The fibres across a dart between rigid vertices differ. -/
  fibre_ne : ∀ d, Γ.src d ∉ small → Γ.tgt d ∉ small → ∀ m n : ℤ,
    ((X (Γ.src d)).fibre : K) ^ m ∈ Γ.edge d →
    Γ.tr d (((X (Γ.src d)).fibre : K) ^ m) = ((X (Γ.tgt d)).fibre : K) ^ n →
      ((X (Γ.src d)).fibre : K) ^ m = 1
  /-- The two fibres beside a small vertex differ. -/
  fibre_ne_small : ∀ d, Γ.src d ∈ small → Γ.tgt d ∉ small →
    ∀ g ∈ Γ.grp (Γ.src d), g ∉ Γ.edge d → ∀ m n : ℤ,
      ((X (Γ.tgt d)).fibre : K) ^ m ∈ Γ.edge (Γ.rev d) →
      ((X (Γ.tgt d)).fibre : K) ^ n ∈ Γ.edge (Γ.rev d) →
      Γ.tr (Γ.rev d) (((X (Γ.tgt d)).fibre : K) ^ m) =
        g * Γ.tr (Γ.rev d) (((X (Γ.tgt d)).fibre : K) ^ n) * g⁻¹ →
      ((X (Γ.tgt d)).fibre : K) ^ m = 1

variable {Γ} {χ : Γ.Group →* Multiplicative (ZMod 2)} {X : ∀ v, MarkedVertex ↥(Γ.grp v)}
  {small : Set V} {endOf : D → ℕ} (h : IsStandardGraph Γ χ X small endOf)
include h

namespace IsStandardGraph

/-- The subgroup of a dart, inside the vertex group. -/
theorem mem_edge_iff {d : D} {a : Γ.grp (Γ.src d)} :
    a.1 ∈ Γ.edge d ↔ a ∈ ((X (Γ.src d)).mark (endOf d)).range := by
  rw [h.edge_eq]
  exact ⟨fun ⟨b, hb, e⟩ => Subtype.ext e ▸ hb, fun ha => ⟨a, ha, rfl⟩⟩

/-- Membership in the kernel of the parity at a vertex. -/
theorem vert_mem_ker {v : V} {a : Γ.grp v} : Γ.vert v a ∈ χ.ker ↔ (X v).parity a = 1 := by
  rw [MonoidHom.mem_ker, h.parity_eq]

/-- The small vertex condition of a rigid graph. -/
theorem exists_small_dart {v : V} (hv : v ∈ small) :
    ∃ d, Γ.src d = v ∧ (∀ d', Γ.src d' = v → d' = d) ∧ Γ.tgt d ∉ small ∧
      ∃ g ∈ Γ.grp v, g ∉ Γ.edge d ∧ ∀ k ∈ Γ.grp v, k ∈ Γ.edge d ∨ g⁻¹ * k ∈ Γ.edge d := by
  obtain ⟨d, rfl, hd⟩ := h.small_dart v hv
  obtain ⟨e, he, g, hg, hcov⟩ := (h.vertex _).small_end hv
  have hend : ∀ d', Γ.src d' = Γ.src d → endOf d' = e := fun d' hd' => by
    have hmem := h.mem_ends d'
    rw [hd', he] at hmem
    exact List.mem_singleton.1 hmem
  refine ⟨d, rfl, fun d' hd' => h.inj _ _ hd' ((hend d' hd').trans (hend d rfl).symm), hd,
    g.1, g.2, fun hm => hg (by simpa [hend d rfl] using h.mem_edge_iff.1 hm), fun k hk => ?_⟩
  rcases hcov ⟨k, hk⟩ with h1 | h1
  · exact Or.inl ((h.mem_edge_iff (a := ⟨k, hk⟩)).2 (by rwa [hend d rfl]))
  · exact Or.inr ((h.mem_edge_iff (a := g⁻¹ * ⟨k, hk⟩)).2 (by rwa [hend d rfl]))

/-- **The graph is rigid for the kernel of the parity.** -/
theorem isRigidGraph : IsRigidGraph Γ χ.ker small fun v => ((X v).fibre : K) where
  fibre_mem v := (X v).fibre.2
  fibre_conj v g hg := by
    rcases (h.vertex v).fibre_conj ⟨g, hg⟩ with h1 | h1
    · exact Or.inl (congrArg Subtype.val h1)
    · exact Or.inr (congrArg Subtype.val h1)
  torsionFree v a ha n hn e := (h.vertex v).torsionFree a (h.vert_mem_ker.1 ha)
    (isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, e⟩)
  commute d a b ha hb ha' hb' := commute_of_mem_range (h.vertex _) (h.mem_ends d)
    (h.mem_edge_iff.1 ha) (h.mem_edge_iff.1 hb) (h.vert_mem_ker.1 ha') (h.vert_mem_ker.1 hb')
  noncyclic d := by
    obtain ⟨a, ha, b, hb, ha', hb', hind⟩ := exists_independent (h.vertex _) (h.mem_ends d)
    exact ⟨a, b, h.mem_edge_iff.2 ha, h.mem_edge_iff.2 hb, h.vert_mem_ker.2 ha',
      h.vert_mem_ker.2 hb', hind⟩
  star d d' hsmall hd' g hg hne a ha hga haP := by
    have key : ∀ v (hv : Γ.src d' = v) (b : Γ.grp v), b.1 ∈ Γ.edge d' →
        b ∈ ((X v).mark (endOf d')).range := by
      rintro v rfl b hb
      exact h.mem_edge_iff.1 hb
    obtain ⟨n, hn, j, hj⟩ := (h.vertex _).star hsmall _ (h.mem_ends d) _ (hd' ▸ h.mem_ends d')
      ⟨g, hg⟩ (fun e hm => hne (h.inj d d' hd'.symm e) (h.mem_edge_iff.2 hm)) a
      (h.mem_edge_iff.1 ha) (key _ hd' (⟨g, hg⟩⁻¹ * a * ⟨g, hg⟩) hga) (h.vert_mem_ker.1 haP)
    exact ⟨n, hn, j, by simpa using congrArg Subtype.val hj⟩
  fibre_ne := h.fibre_ne
  fibre_ne_small := h.fibre_ne_small
  small_dart _ hv := h.exists_small_dart hv
  small_squares v hv a b ha hb :=
    (h.vertex v).small_squares hv a b (h.vert_mem_ker.1 ha) (h.vert_mem_ker.1 hb)
  rigid v hv := ((h.vertex v).rigid hv).congr (MulEquiv.subgroupCongr (by
    ext a
    exact h.vert_mem_ker.symm))

end IsStandardGraph

end LowDimensionalTopology.Refuter
