/-
Expanding a fat graph along a partition of its darts without crossings.
-/
import Canon.Lemmas.Surface.FatGraph.RealisedComp
import Canon.Lemmas.Surface.FatGraph.Splitting.VertexSplit

/-!
# Expansions along partitions

Splitting vertices one interval at a time gives a graph in which the classes of a partition
without crossings are at vertices of their own.  Its new edges can be collapsed, and the collapse
is induced by a homeomorphism of the thickenings.

* `Surface.FatGraph.Expansion`: a graph which collapses to another one, with its darts.
* `Surface.FatGraph.exists_expansion`: the expansion along a partition.
-/

noncomputable section

open Classical

namespace Surface

namespace FatGraph

variable {Y : FatGraph}

/-- A graph which collapses onto `Y` by a map induced by a homeomorphism of the thickenings,
with the darts which are kept. -/
structure Expansion (Y : FatGraph) where
  /-- The expanded graph. -/
  graph : FatGraph
  /-- The dart over a dart. -/
  lift : Y.Dart → graph.Dart
  /-- The collapse. -/
  map : WalkMap graph Y
  /-- The homeomorphism of the thickenings. -/
  homeo : graph.Thickening ≃ₜ Y.Thickening
  /-- The collapse is induced by it. -/
  isInducedBy : map.IsInducedBy homeo
  /-- Different darts have different lifts. -/
  injective_lift : Function.Injective lift
  /-- The lifts commute with reversal. -/
  lift_τ : ∀ a, lift (Y.τ a) = graph.τ (lift a)
  /-- A lifted dart goes to its dart. -/
  word_lift : ∀ a, map.word (lift a) = [a]
  /-- The other darts vanish. -/
  word_of_notMem : ∀ x, x ∉ Set.range lift → map.word x = []

namespace Expansion

/-- The graph itself. -/
def refl (Y : FatGraph) : Y.Expansion where
  graph := Y
  lift := id
  map := WalkMap.id Y
  homeo := Homeomorph.refl _
  isInducedBy := WalkMap.isInducedBy_refl (WalkMap.isSpaceMap_id Y) (.refl _)
  injective_lift := Function.injective_id
  lift_τ _ := rfl
  word_lift _ := rfl
  word_of_notMem x h := absurd ⟨x, rfl⟩ h

variable (X : Y.Expansion)

/-- An expansion followed by a split of one of its vertices. -/
theorem exists_split (P : X.graph.IntervalSplit) :
    ∃ X' : Y.Expansion,
      (∀ a b, X'.graph.SameVertex (X'.lift a) (X'.lift b) ↔
        P.graph.SameVertex (.inl (X.lift a)) (.inl (X.lift b))) ∧
      (∀ a b c, X'.graph.Btw (X'.lift a) (X'.lift b) (X'.lift c) →
        P.graph.Btw (.inl (X.lift a)) (.inl (X.lift b)) (.inl (X.lift c))) ∧
      ((∀ x, X.graph.σ x ≠ x) → ∀ x, X'.graph.σ x ≠ x) ∧
      ∃ x, x ∉ Set.range X'.lift := by
  obtain ⟨Φ, hΦ⟩ := P.isEdgeCollapse.exists_isInducedBy
  obtain ⟨A, hA⟩ := P.collapse.exists_isSpaceMap
  obtain ⟨B, hB⟩ := X.map.exists_isSpaceMap
  obtain ⟨M, hM⟩ := (X.map.comp P.collapse).exists_isSpaceMap
  refine ⟨{
    graph := P.graph
    lift := fun a => .inl (X.lift a)
    map := X.map.comp P.collapse
    homeo := Φ.trans X.homeo
    isInducedBy := hΦ.comp X.isInducedBy hA hB hM (WalkMap.homotopic_comp (g := P.collapse)
      (fun _ => SameVertex.refl _ _) (fun _ => PathEquiv.refl _) hA hB hM)
    injective_lift := fun a b e => X.injective_lift (Sum.inl.inj e)
    lift_τ := fun a => congrArg Sum.inl (X.lift_τ a)
    word_lift := fun a => ?_
    word_of_notMem := ?_ }, fun _ _ => Iff.rfl, fun _ _ _ h => h, fun h => P.σ_ne h,
    ⟨.inr true, ?_⟩⟩
  · show X.map.wordImage [X.lift a] = [a]
    simp [WalkMap.wordImage, X.word_lift]
  · rintro (x | b) hx
    · show X.map.wordImage [x] = []
      simp [WalkMap.wordImage, X.word_of_notMem x fun ⟨a, e⟩ => hx ⟨a, congrArg Sum.inl e⟩]
    · rfl
  · rintro ⟨a, e⟩
    exact Sum.inl_ne_inr e

end Expansion

/-- The first and last dart of a class, seen from a dart outside it. -/
theorem exists_ends {G : FatGraph} {D : Type*} [Finite D] {j : D → G.Dart}
    (hj : Function.Injective j) {r : D → D → Prop} {p q : D}
    (hv : ∀ z, r p z → G.SameVertex (j q) (j z)) (hp : r p p)
    (htwo : ∃ z, r p z ∧ z ≠ p) :
    ∃ a b, r p a ∧ r p b ∧ G.steps (j q) (j a) < G.steps (j q) (j b) ∧
      ∀ z, r p z → G.steps (j q) (j a) ≤ G.steps (j q) (j z) ∧
        G.steps (j q) (j z) ≤ G.steps (j q) (j b) := by
  have : Fintype D := Fintype.ofFinite D
  have hne : (Finset.univ.filter (r p)).Nonempty := ⟨p, by simpa⟩
  obtain ⟨a, ha, hamin⟩ := Finset.exists_min_image _ (fun z => G.steps (j q) (j z)) hne
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image _ (fun z => G.steps (j q) (j z)) hne
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hamin hbmax
  refine ⟨a, b, ha, hb, ?_, fun z hz => ⟨hamin z hz, hbmax z hz⟩⟩
  obtain ⟨z, hz, hzp⟩ := htwo
  by_contra hlt
  have hp' := hamin p hp
  have hp'' := hbmax p hp
  have hz' := hamin z hz
  have hz'' := hbmax z hz
  exact hzp (hj (eq_of_steps_eq (hv z hz) (hv p hp) (by omega)))

/-- A vertex with two classes has an interval which is one class. -/
theorem exists_intervalSplit {Z : FatGraph} {D : Type*} [Finite D] {j : D → Z.Dart}
    (hj : Function.Injective j) {R : D → D → Prop} (hR : Equivalence R)
    (hv : ∀ a b, R a b → Z.SameVertex (j a) (j b))
    (hcross : ∀ a b c d, R a c → R b d → Z.Btw (j a) (j b) (j c) → Z.Btw (j c) (j d) (j a) →
      R a b)
    (htwo : ∀ a, ∃ b, R a b ∧ b ≠ a) {p₀ q₀ : D}
    (h₀ : Z.SameVertex (j p₀) (j q₀)) (h₀' : ¬ R p₀ q₀) :
    ∃ (P : Z.IntervalSplit) (a q : D), ¬ R a q ∧
      Z.SameVertex (j a) (j q) ∧ P.near (.inl (j a)) ∧ ¬ P.near (.inl (j q)) ∧
      ∀ x y, R x y → P.near (.inl (j x)) → P.near (.inl (j y)) := by
  have : Fintype D := Fintype.ofFinite D
  let Cand : D × D → Prop := fun ab => R ab.1 ab.2 ∧ ab.1 ≠ ab.2 ∧
    (∃ q, Z.SameVertex (j ab.1) (j q) ∧ ¬ R ab.1 q) ∧
    ∀ z, R ab.1 z → z = ab.1 ∨ z = ab.2 ∨ Z.Btw (j ab.1) (j z) (j ab.2)
  -- a class and a dart outside it give such a pair
  have hcand : ∀ p q, Z.SameVertex (j q) (j p) → ¬ R p q → ∃ a b, Cand (a, b) ∧ R p a ∧ R p b ∧
      Z.steps (j q) (j a) < Z.steps (j q) (j b) := by
    intro p q hpq hn
    have hvq : ∀ z, R p z → Z.SameVertex (j q) (j z) := fun z hz => hpq.trans (hv p z hz)
    obtain ⟨a, b, ha, hb, hlt, hall⟩ := exists_ends hj hvq (hR.refl p) (htwo p)
    have hne : ∀ z, R p z → j q ≠ j z := fun z hz e => hn (hj e ▸ hz)
    refine ⟨a, b, ⟨hR.trans (hR.symm ha) hb, fun e => by simp only at e; subst e; omega,
      ⟨q, (hvq a ha).symm, fun h => hn (hR.trans ha h)⟩, fun z hz => ?_⟩, ha, hb, hlt⟩
    have hz' : R p z := hR.trans ha hz
    obtain ⟨h₁, h₂⟩ := hall z hz'
    by_cases hza : z = a
    · exact Or.inl hza
    by_cases hzb : z = b
    · exact Or.inr (Or.inl hzb)
    refine Or.inr (Or.inr ?_)
    show Z.Btw (j a) (j z) (j b)
    have hN : Z.valence (j q) = Z.steps (j q) (j q) := rfl
    rw [← pow_steps (hvq a ha), ← pow_steps (hvq z hz'), ← pow_steps (hvq b hb),
      btw_pow_iff (steps_lt_self (hvq a ha) (hne a ha))
        (steps_lt_self (hvq z hz') (hne z hz')) (steps_lt_self (hvq b hb) (hne b hb))]
    refine Or.inl ⟨lt_of_le_of_ne h₁ fun e => hza (hj ?_).symm,
      lt_of_le_of_ne h₂ fun e => hzb (hj ?_)⟩
    · exact eq_of_steps_eq (hvq a ha) (hvq z hz') e
    · exact eq_of_steps_eq (hvq z hz') (hvq b hb) e
  -- the shortest one
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := Finset.exists_min_image (Finset.univ.filter Cand)
    (fun ab => Z.steps (j ab.1) (j ab.2)) (by
      obtain ⟨a, b, h, -⟩ := hcand p₀ q₀ h₀.symm h₀'
      exact ⟨(a, b), by simpa using h⟩)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab hmin
  obtain ⟨hRab, hne, ⟨q, hqv, hqn⟩, hblock⟩ := hab
  simp only at hRab hne hqv hqn hblock
  have hvab := hv a b hRab
  have hN : Z.valence (j a) = Z.steps (j a) (j a) := rfl
  -- only the class lies between its ends
  have hinside : ∀ z, Z.Btw (j a) (j z) (j b) → R a z := by
    intro z hz
    by_contra hn
    have hall : ∀ w, R z w → Z.SameVertex (j a) (j w) ∧
        Z.steps (j a) (j w) < Z.steps (j a) (j b) := by
      intro w hw
      have hvw : Z.SameVertex (j a) (j w) := hz.1.trans (hv z w hw)
      have hwa : w ≠ a := fun e => hn (hR.symm (e ▸ hw))
      have hwb : w ≠ b := fun e => hn (hR.trans hRab (hR.symm (e ▸ hw)))
      refine ⟨hvw, ?_⟩
      by_contra hle
      have hb' : Z.Btw (j a) (j b) (j w) := ⟨hvab, hvw, hj.ne hne, hj.ne hwa.symm,
        lt_of_le_of_ne (not_lt.1 hle) fun e => hwb (hj (eq_of_steps_eq hvab hvw e)).symm⟩
      exact hn (hcross a z b w hRab hw hz (hb'.rotate))
    obtain ⟨a', b', hC, ha', hb', hlt⟩ := hcand z a hz.1 fun h => hn (hR.symm h)
    have h₁ := hmin (a', b') hC
    obtain ⟨hva, hsa⟩ := hall a' ha'
    obtain ⟨hvb, hsb⟩ := hall b' hb'
    have hlt' := steps_lt_self hvb fun e => hn (hR.symm ((hj e).symm ▸ hb'))
    have h₂ : Z.steps (j a') (j b') = Z.steps (j a) (j b') - Z.steps (j a) (j a') := by
      conv_lhs => rw [← pow_steps hva, ← pow_steps hvb]
      exact steps_pow_pow hlt (by omega)
    simp only at h₁
    omega
  have hqa : a ≠ q := fun e => hqn (e ▸ hR.refl a)
  have hqb : b ≠ q := fun e => hqn (e ▸ hRab)
  have hsq : Z.steps (j a) (j b) < Z.steps (j a) (j q) := by
    refine lt_of_le_of_ne (not_lt.1 fun hlt => hqn (hinside q
      ⟨hqv, hvab, hj.ne hqa, hj.ne hne, hlt⟩)) fun e => hqb ?_
    exact hj (eq_of_steps_eq hvab hqv e)
  have hlt := steps_lt_self hqv (hj.ne hqa)
  let P : Z.IntervalSplit :=
    { first := j a
      len := Z.steps (j a) (j b)
      len_pos := steps_pos hvab
      len_lt := by omega }
  have hnear : ∀ x, P.near (.inl (j x)) ↔ x = a ∨ x = b ∨ Z.Btw (j a) (j x) (j b) := by
    intro x
    constructor
    · rintro ⟨i, hi, e⟩
      simp only [P] at hi e
      rcases Nat.eq_zero_or_pos i with rfl | hpos
      · exact Or.inl (hj e).symm
      rcases eq_or_lt_of_le hi with rfl | hlt'
      · rw [pow_steps hvab] at e
        exact Or.inr (Or.inl (hj e).symm)
      · refine Or.inr (Or.inr ?_)
        have := btw_pow (a := j a) hpos hlt' (by omega)
        rwa [e, pow_steps hvab] at this
    · rintro (rfl | rfl | h)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨_, le_rfl, pow_steps hvab⟩
      · exact ⟨_, h.2.2.2.2.le, pow_steps h.1⟩
  have hclass : ∀ x, P.near (.inl (j x)) ↔ R a x := fun x =>
    ⟨fun h => ((hnear x).1 h).elim (fun e => e ▸ hR.refl a)
      fun h => h.elim (fun e => e ▸ hRab) (hinside x), fun h => (hnear x).2 (hblock x h)⟩
  exact ⟨P, a, q, hqn, hqv, (hclass a).2 (hR.refl a), fun h => hqn ((hclass q).1 h),
    fun x y hxy hx => (hclass y).2 (hR.trans ((hclass x).1 hx) hxy)⟩

namespace Expansion

variable {R : Y.Dart → Y.Dart → Prop}

/-- The darts of one vertex of the expansion in different classes. -/
def badPairs (X : Y.Expansion) (R : Y.Dart → Y.Dart → Prop) : Finset (Y.Dart × Y.Dart) :=
  Finset.univ.filter fun ab => X.graph.SameVertex (X.lift ab.1) (X.lift ab.2) ∧ ¬ R ab.1 ab.2

/-- The expansion can be refined until its vertices meet one class each. -/
theorem exists_refine (X : Y.Expansion) (hR : Equivalence R)
    (hv : ∀ a b, R a b → X.graph.SameVertex (X.lift a) (X.lift b))
    (hcross : ∀ a b c d, R a c → R b d → X.graph.Btw (X.lift a) (X.lift b) (X.lift c) →
      X.graph.Btw (X.lift c) (X.lift d) (X.lift a) → R a b)
    (htwo : ∀ a, ∃ b, R a b ∧ b ≠ a) :
    ∃ X' : Y.Expansion,
      (∀ a b, X'.graph.SameVertex (X'.lift a) (X'.lift b) ↔ R a b) ∧
      ((∀ x, X.graph.σ x ≠ x) → ∀ x, X'.graph.σ x ≠ x) ∧
      ((X.badPairs R).Nonempty ∨ (∃ x, x ∉ Set.range X.lift) →
        ∃ x, x ∉ Set.range X'.lift) := by
  obtain ⟨n, hn⟩ : ∃ n, (X.badPairs R).card = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing X with
  | _ n ih =>
  by_cases hb : (X.badPairs R).Nonempty
  swap
  · refine ⟨X, fun a b => ⟨fun h => by_contra fun hab => hb ⟨(a, b), ?_⟩, hv a b⟩, id,
      fun h => h.resolve_left hb⟩
    simp [badPairs, h, hab]
  obtain ⟨⟨p₀, q₀⟩, h₀⟩ := hb
  simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₀
  obtain ⟨P, a, q, haq, hvaq, hPa, hPq, hclosed⟩ :=
    exists_intervalSplit X.injective_lift hR hv hcross htwo h₀.1 h₀.2
  obtain ⟨X₁, hsv, hbtw, hne, hx⟩ := X.exists_split P
  have hv₁ : ∀ x y, R x y → X₁.graph.SameVertex (X₁.lift x) (X₁.lift y) := fun x y h =>
    (hsv x y).2 (P.sameVertex_inl_iff.2 ⟨hv x y h, hclosed x y h, hclosed y x (hR.symm h)⟩)
  have hsub : X₁.badPairs R ⊂ X.badPairs R := by
    refine Finset.ssubset_iff_subset_ne.2 ⟨fun xy hxy => ?_, fun e => ?_⟩
    · simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      exact ⟨(P.sameVertex_inl_iff.1 ((hsv _ _).1 hxy.1)).1, hxy.2⟩
    · have hmem : (a, q) ∈ X₁.badPairs R := by
        rw [e]
        simp [badPairs, hvaq, haq]
      simp only [badPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
      exact hPq ((P.sameVertex_inl_iff.1 ((hsv _ _).1 hmem.1)).2.1 hPa)
  obtain ⟨X₂, h₂, hne₂, hx₂⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) X₁ hv₁
    (fun a b c d hac hbd h h' => hcross a b c d hac hbd
      (P.btw_inl (hbtw _ _ _ h)) (P.btw_inl (hbtw _ _ _ h'))) rfl
  exact ⟨X₂, h₂, fun h => hne₂ (hne h), fun _ => hx₂ (Or.inr hx)⟩

end Expansion

/-- **The expansion along a partition without crossings.** -/
theorem exists_expansion {R : Y.Dart → Y.Dart → Prop} (hR : Y.IsVertexPartition R)
    (htwo : ∀ a, ∃ b, R a b ∧ b ≠ a) {a b : Y.Dart} (hab : Y.SameVertex a b) (hab' : ¬ R a b) :
    ∃ X : Y.Expansion,
      (∀ a b, X.graph.SameVertex (X.lift a) (X.lift b) ↔ R a b) ∧
      (∀ x, X.graph.σ x ≠ x) ∧ ∃ x, x ∉ Set.range X.lift := by
  obtain ⟨X, h₁, h₂, h₃⟩ := (Expansion.refl Y).exists_refine hR.equivalence
    (fun _ _ h => hR.sameVertex h) (fun _ _ _ _ h h' => hR.noncrossing h h') htwo
  refine ⟨X, h₁, h₂ fun x e => ?_, h₃ (Or.inl ⟨(a, b), Finset.mem_filter.2
    ⟨Finset.mem_univ _, hab, hab'⟩⟩)⟩
  obtain ⟨z, hz, hne⟩ := htwo x
  exact hne (Equiv.Perm.SameCycle.eq_of_left (hR.sameVertex hz) e).symm

end FatGraph

end Surface

end
