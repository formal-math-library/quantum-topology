/-
Finite generation of the vertex groups of a graph of groups.
-/
import Canon.Lemmas.LowDimensionalTopology.GraphGroup.Iso.Hom
import Mathlib.GroupTheory.Finiteness

/-!
# Finite generation of the vertex groups

Smaller vertex groups that still contain the subgroups of the darts give a graph of groups with
the same representatives, so its normal words are normal words of the whole graph.  By uniqueness
of normal forms, an element of a vertex group that comes from the smaller graph lies in the
smaller vertex group.  Hence the vertex groups of a finite graph with finitely generated group
and finitely generated subgroups at its darts are finitely generated.

## Main results

* `LowDimensionalTopology.GraphGroup.mem_of_restrict`: vertex groups are seen in the smaller graph.
* `LowDimensionalTopology.GraphGroup.fg_grp`: the vertex groups are finitely generated.
-/

noncomputable section

namespace LowDimensionalTopology.GraphGroup

universe u

variable {K : Type u} [_root_.Group K] {V D : Type} (Γ : GraphGroup K V D)

/-- The graph with smaller vertex groups. -/
abbrev restrict (H : V → Subgroup K) (hedge : ∀ d, Γ.edge d ≤ H (Γ.src d)) : GraphGroup K V D :=
  { Γ with
    grp := H
    edge_le := hedge }

variable {H : V → Subgroup K} (hedge : ∀ d, Γ.edge d ≤ H (Γ.src d))

/-- The paths of the smaller graph end where they end in the whole. -/
theorem endPoint_restrict (v : V) (l : List (K × D)) :
    (Γ.restrict H hedge).endPoint v l = Γ.endPoint v l := by
  induction l generalizing v with
  | nil => rfl
  | cons p l ih => exact ih _

/-- Normal words of the smaller graph are normal words. -/
theorem isNormal_restrict (hle : ∀ v, H v ≤ Γ.grp v) {v : V} {w : List (K × D) × K}
    (hw : (Γ.restrict H hedge).IsNormal v w) : Γ.IsNormal v w := by
  obtain ⟨l, k⟩ := w
  obtain ⟨hl, hk⟩ := hw
  refine ⟨?_, hle _ (Γ.endPoint_restrict hedge v l ▸ hk)⟩
  clear hk
  induction l generalizing v with
  | nil => trivial
  | cons p l ih =>
    obtain ⟨hsrc, hp, hrep, hl', hback⟩ := hl
    exact ⟨hsrc, hle _ hp, hrep, ih hl', hback⟩

/-- Pushing keeps the last element. -/
theorem push_snd (d : D) (w : List (K × D) × K) : (Γ.push d w).2 = w.2 := by
  obtain ⟨_ | ⟨p, l⟩, k⟩ := w
  · rfl
  · simp only [push]; split <;> rfl

/-- The spanning tree keeps the last element. -/
theorem gauge_snd (v : V) (w : Γ.Word v) : (Γ.gauge v w).1.2 = w.1.2 := by
  induction v using gauge.induct Γ with
  | case1 => rw [Γ.gauge_root]
  | case2 v h ih =>
    rw [Γ.gauge_of_ne v h, ih]
    exact Γ.push_snd _ _

/-- The values of the smaller graph go to the values of the whole. -/
theorem value_restrict (hle : ∀ v, H v ≤ Γ.grp v) {φ : (Γ.restrict H hedge).Group →* Γ.Group}
    (hv : ∀ v a, φ ((Γ.restrict H hedge).vert v a) = Γ.vert v ⟨a, hle v a.2⟩)
    (hd : ∀ d, φ ((Γ.restrict H hedge).dart d) = Γ.dart d) {v : V} {l : List (K × D)} {k : K}
    (hw : (Γ.restrict H hedge).IsNormal v (l, k)) :
    φ ((Γ.restrict H hedge).value v l k) = Γ.value v l k := by
  have hof : ∀ u, ∀ a ∈ H u, φ ((Γ.restrict H hedge).vertOf u a) = Γ.vertOf u a := fun u a ha => by
    rw [(Γ.restrict H hedge).vertOf_mem (v := u) ha, hv, Γ.vertOf_mem (hle u ha)]
  induction l generalizing v with
  | nil => exact hof v k hw.2
  | cons p l ih =>
    obtain ⟨⟨-, hp, -, hl, -⟩, hk⟩ := hw
    simp only [value, map_mul, hof v p.1 hp, hd]
    exact congrArg _ (ih ⟨hl, hk⟩)

/-- **Elements of a vertex group that come from the smaller graph lie in its vertex group.** -/
theorem mem_of_restrict (hle : ∀ v, H v ≤ Γ.grp v) {φ : (Γ.restrict H hedge).Group →* Γ.Group}
    (hv : ∀ v a, φ ((Γ.restrict H hedge).vert v a) = Γ.vert v ⟨a, hle v a.2⟩)
    (hd : ∀ d, φ ((Γ.restrict H hedge).dart d) = Γ.dart d) {v : V} (a : Γ.grp v)
    (ha : Γ.vert v a ∈ φ.range) : (a : K) ∈ H v := by
  obtain ⟨y, hy⟩ := ha
  obtain ⟨⟨⟨l, k⟩, hw⟩, hw'⟩ := (Γ.restrict H hedge).value_bijective.2 (v, y)
  obtain ⟨he, hval⟩ := Prod.ext_iff.1 hw'
  change (Γ.restrict H hedge).endPoint Γ.root l = v at he
  change (Γ.restrict H hedge).value Γ.root l k = y at hval
  let u : Γ.Word v := ⟨([], a), trivial, a.2⟩
  have hu : (⟨(l, k), Γ.isNormal_restrict hedge hle hw⟩ : Γ.Word Γ.root) = Γ.gauge v u := by
    refine Γ.value_bijective.1 (Prod.ext ?_ ?_)
    · show Γ.endPoint Γ.root l = Γ.wordEnd (Γ.gauge v u)
      rw [(Γ.wordValue_gauge v u).2, ← Γ.endPoint_restrict hedge, he]
      rfl
    · show Γ.value Γ.root l k = Γ.wordValue (Γ.gauge v u)
      rw [(Γ.wordValue_gauge v u).1, ← Γ.value_restrict hedge hle hv hd hw]
      exact (congrArg φ hval).trans (hy.trans (Γ.vertOf_mem a.2).symm)
  have hka : k = (a : K) := (congrArg (fun w => w.1.2) hu).trans (Γ.gauge_snd v u)
  exact he ▸ hka ▸ hw.2

/-- **The vertex groups are finitely generated** when the graph is finite, its group is finitely
generated and so are the subgroups at its darts. -/
theorem fg_grp [Finite D] [_root_.Group.FG Γ.Group] (hfg : ∀ d, (Γ.edge d).FG) (v : V) :
    (Γ.grp v).FG := by
  classical
  choose E hE using fun d => (Subgroup.fg_iff (Γ.edge d)).1 (hfg d)
  -- every element needs finitely many elements of the vertex groups
  let gen : Set (Σ v, Γ.grp v) → Subgroup Γ.Group := fun F =>
    Subgroup.closure (Set.range Γ.dart ∪ (fun x => Γ.vert x.1 x.2) '' F)
  have hmono : ∀ F F', F ⊆ F' → gen F ≤ gen F' := fun F F' h =>
    Subgroup.closure_mono (Set.union_subset_union_right _ (Set.image_mono h))
  have hall : ∀ g, ∃ F : Finset (Σ v, Γ.grp v), g ∈ gen F := by
    intro g
    refine Γ.generated_by
      { carrier := {g | ∃ F : Finset (Σ v, Γ.grp v), g ∈ gen F}
        mul_mem' := ?_
        one_mem' := ⟨∅, one_mem _⟩
        inv_mem' := fun ⟨F, h⟩ => ⟨F, inv_mem h⟩ }
      (fun w a => ⟨{⟨w, a⟩}, Subgroup.subset_closure (Or.inr ⟨⟨w, a⟩, by simp, rfl⟩)⟩)
      (fun d => ⟨∅, Subgroup.subset_closure (Or.inl ⟨d, rfl⟩)⟩) g
    rintro a b ⟨F, ha⟩ ⟨F', hb⟩
    exact ⟨F ∪ F', mul_mem (hmono _ _ (by simp) ha) (hmono _ _ (by simp) hb)⟩
  choose F hF using hall
  obtain ⟨S, hS⟩ := _root_.Group.fg_def.1 ‹_root_.Group.FG Γ.Group›
  let T : Finset (Σ v, Γ.grp v) := S.biUnion F
  have hgen : gen (T : Set _) = ⊤ := by
    rw [eq_top_iff, ← hS, Subgroup.closure_le]
    exact fun s hs => hmono _ _ (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem F hs)) (hF s)
  -- the smaller graph
  let Ω : V → Set K := fun w =>
    (⋃ d ∈ {d | Γ.src d = w}, E d) ∪ Subtype.val '' {a : Γ.grp w | (⟨w, a⟩ : Σ v, Γ.grp v) ∈ T}
  have hΩ : ∀ w, (Ω w).Finite := fun w =>
    ((Set.toFinite _).biUnion fun d _ => (hE d).2).union
      (((T.finite_toSet).preimage (f := Sigma.mk w) sigma_mk_injective.injOn).image _)
  let H : V → Subgroup K := fun w => Subgroup.closure (Ω w)
  have hedge : ∀ d, Γ.edge d ≤ H (Γ.src d) := fun d => by
    conv_lhs => rw [← (hE d).1]
    exact Subgroup.closure_mono fun x hx =>
      Or.inl (Set.mem_iUnion₂.2 ⟨d, rfl, hx⟩)
  have hle : ∀ w, H w ≤ Γ.grp w := fun w => (Subgroup.closure_le _).2 fun x hx => by
    rcases hx with hx | ⟨a, -, rfl⟩
    · obtain ⟨d, hdw, hxd⟩ := Set.mem_iUnion₂.1 hx
      have hxe : x ∈ Γ.edge d := (hE d).1 ▸ Subgroup.subset_closure hxd
      exact (show Γ.src d = w from hdw) ▸ Γ.edge_le d hxe
    · exact a.2
  obtain ⟨φ, hv, hd⟩ := (Γ.restrict H hedge).exists_hom
    (fun w => (Γ.vert w).comp (Subgroup.inclusion (hle w))) Γ.dart Γ.dart_mul_dart_rev
    (fun d a ha => Γ.vert_mul_dart ha) Γ.dart_parent
  have htop : φ.range = ⊤ := by
    rw [eq_top_iff, ← hgen, Subgroup.closure_le]
    rintro x (⟨d, rfl⟩ | ⟨⟨w, a⟩, hwa, rfl⟩)
    · exact ⟨_, hd d⟩
    · exact ⟨_, hv w ⟨a, Subgroup.subset_closure (Or.inr ⟨a, hwa, rfl⟩)⟩⟩
  refine (Subgroup.fg_iff _).2 ⟨Ω v, le_antisymm (hle v) fun a ha => ?_, hΩ v⟩
  exact Γ.mem_of_restrict hedge hle (fun w a => hv w a) hd ⟨a, ha⟩
    (htop ▸ Subgroup.mem_top _)

end LowDimensionalTopology.GraphGroup
