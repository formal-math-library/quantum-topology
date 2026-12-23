import Canon.Lemmas.SurfaceSubgroups.Pocset.Complex
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# Group actions on the dual complex of a pocset

A group acting on a pocset and moving the base orientation only finitely acts on the dual
complex by cellular homeomorphisms. The action is free when no power of a nontrivial element
fixes a vertex, and cocompact when there are finitely many orbits of maximal families of pairwise
crossing walls.

## Main results

* `SurfaceSubgroups.Pocset.smul_ne_self`: the criterion for a free action.
* `SurfaceSubgroups.Pocset.exists_isCompact_iUnion_smul`: the criterion for a cocompact action.
-/

universe u v

open Set
open scoped Pointwise

namespace SurfaceSubgroups.Pocset

variable {P : Type u} [PartialOrder P] [Compl P]

/-- An action by automorphisms of the pocset that moves the base orientation only finitely. -/
class IsBaseAction (G : Type v) [Group G] [MulAction G P] (o : Base P) : Prop where
  smul_le_smul : ∀ (g : G) {a b : P}, a ≤ b → g • a ≤ g • b
  smul_compl : ∀ (g : G) (a : P), g • aᶜ = (g • a)ᶜ
  finite_smul_diff : ∀ g : G, (g • o.carrier \ o.carrier).Finite

/-- The halfspaces left undecided by a partial orientation. -/
def undecided (σ : Set P) : Set P :=
  {a | a ∉ σ ∧ aᶜ ∉ σ}

/-- A maximal finite family of pairwise crossing walls, given with both sides of each wall. -/
structure IsMaxCrossing (T : Set P) : Prop where
  finite : T.Finite
  compl_mem : ∀ a ∈ T, aᶜ ∈ T
  crosses : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → a ≠ bᶜ → Crosses a b
  maximal : ∀ c ∉ T, ∃ a ∈ T, ¬Crosses c a

variable [IsPocset P] {o : Base P} {G : Type v} [Group G] [MulAction G P] [hG : IsBaseAction G o]

include hG in
omit [IsPocset P] in
/-- The translate of the complement is in a translate exactly when the complement is. -/
theorem compl_mem_smul {g : G} {σ : Set P} {a : P} : aᶜ ∈ g • σ ↔ (g⁻¹ • a)ᶜ ∈ σ := by
  rw [Set.mem_smul_set_iff_inv_smul_mem, IsBaseAction.smul_compl (o := o)]

include hG in
omit [IsPocset P] in
/-- Undecided halfspaces are carried along by the action. -/
theorem undecided_smul (g : G) (σ : Set P) : undecided (g • σ) = g • undecided σ := by
  ext a
  simp only [undecided, Set.mem_smul_set_iff_inv_smul_mem, Set.mem_ofPred_eq,
    IsBaseAction.smul_compl (o := o)]

/-- Undecided halfspaces are free or complements of free ones. -/
theorem undecided_eq {σ : Set P} : undecided σ = free o σ ∪ compl '' free o σ := by
  ext a
  constructor
  · intro ha
    rcases mem_free_or_compl_mem_free (o := o) ha.1 ha.2 with h | h
    · exact Or.inl h
    · exact Or.inr ⟨aᶜ, h, compl_compl' a⟩
  · rintro (h | ⟨b, h, rfl⟩)
    · exact h.2
    · exact ⟨h.2.2, by rw [compl_compl']; exact h.2.1⟩

/-- The undecided halfspaces of a cube are finitely many. -/
theorem IsCube.finite_undecided {σ : Set P} (h : IsCube o σ) : (undecided σ).Finite := by
  rw [undecided_eq (o := o)]
  exact h.finite_free.union (h.finite_free.image _)

/-- A translate of a cube is a cube. -/
theorem IsCube.smul {σ : Set P} (h : IsCube o σ) (g : G) : IsCube o (g • σ) := by
  have hle : ∀ {a b : P} (k : G), a ≤ b → k • a ≤ k • b := fun k hab =>
    IsBaseAction.smul_le_smul (o := o) k hab
  refine ⟨fun a ha ha' => ?_, fun a b ha hab => ?_, ?_, ?_, fun a ha b hb hne => ?_⟩
  · rw [compl_mem_smul (o := o)] at ha'
    exact h.compl_notMem (Set.mem_smul_set_iff_inv_smul_mem.1 ha) ha'
  · rw [Set.mem_smul_set_iff_inv_smul_mem] at ha ⊢
    exact h.up ha (hle g⁻¹ hab)
  · refine (h.finite_undecided.image fun a => g • a).subset fun a ha => ?_
    have ha' : a ∈ g • undecided σ := by rw [← undecided_smul (o := o)]; exact ha.2
    exact ha'
  · refine ((h.finite_diff.image fun a => g • a).union
      (IsBaseAction.finite_smul_diff (o := o) g)).subset fun a ha => ?_
    by_cases h' : g⁻¹ • a ∈ o.carrier
    · exact Or.inr ⟨Set.mem_smul_set_iff_inv_smul_mem.2 h', ha.2⟩
    · exact Or.inl ⟨g⁻¹ • a, ⟨Set.mem_smul_set_iff_inv_smul_mem.1 ha.1, h'⟩, smul_inv_smul g a⟩
  · have ha' : a ∈ g • undecided σ := undecided_smul (o := o) g σ ▸ ha.2
    have hb' : b ∈ g • undecided σ := undecided_smul (o := o) g σ ▸ hb.2
    obtain ⟨a', ha'', rfl⟩ := ha'
    obtain ⟨b', hb'', rfl⟩ := hb'
    dsimp only at ha hb hne ⊢
    have hcr := h.crosses_of_not_mem ha''.1 ha''.2 hb''.1 hb''.2 (fun e => hne (by rw [e]))
      (fun e => (o.isOrientation.mem_iff _).1 hb.1 (by
        rw [← IsBaseAction.smul_compl (o := o), ← e]; exact ha.1))
    have hrefl : ∀ {x y : P}, g • x ≤ g • y → x ≤ y := fun hxy => by
      simpa using hle g⁻¹ hxy
    refine ⟨fun e => hcr.1 (hrefl e), fun e => hcr.2.1 (hrefl ?_), fun e => hcr.2.2.1 (hrefl ?_),
      fun e => hcr.2.2.2 (hrefl ?_)⟩ <;> simpa only [IsBaseAction.smul_compl (o := o)] using e

variable (o) in
/-- The action on the points of the dual complex. -/
noncomputable instance : MulAction G (Point o) where
  smul g p :=
    { toFun := fun a => p.toFun (g⁻¹ • a)
      mem_Icc := fun a => p.mem_Icc _
      compl_eq := fun a => by rw [IsBaseAction.smul_compl (o := o), p.compl_eq]
      isCube := by
        have : {a | p.toFun (g⁻¹ • a) = 1} = g • {a | p.toFun a = 1} := by
          ext a
          simp [Set.mem_smul_set_iff_inv_smul_mem]
        rw [this]
        exact p.isCube.smul g }
  one_smul p := Point.ext (funext fun a => by show p.toFun ((1 : G)⁻¹ • a) = _; simp)
  mul_smul g k p := Point.ext (funext fun a => by
    show p.toFun ((g * k)⁻¹ • a) = p.toFun (k⁻¹ • g⁻¹ • a)
    rw [mul_inv_rev, mul_smul])

/-- The value of a translated point. -/
theorem Point.smul_apply (g : G) (p : Point o) (a : P) :
    (g • p).toFun a = p.toFun (g⁻¹ • a) :=
  rfl

/-- The action is by homeomorphisms. -/
instance : ContinuousConstSMul G (Point o) where
  continuous_const_smul g := by
    refine Point.continuous_iff_cells.2 fun k c => ?_
    refine Point.continuous_of_bounded
      (fun a => (Point.continuous_apply (g⁻¹ • a)).comp c.continuous_point)
      (D := {a | a ∈ o.carrier ∧ a ∉ g • c.carrier})
      ?_ fun x a ha hne => ⟨ha, fun h => hne
        (c.coord_of_mem x (Set.mem_smul_set_iff_inv_smul_mem.1 h))⟩
    refine ((c.isCube.smul g).finite_free.union
      ((c.isCube.smul g).finite_diff.image compl)).subset fun a ha => ?_
    by_cases h : aᶜ ∈ g • c.carrier
    · exact Or.inr ⟨aᶜ, ⟨h, (o.isOrientation.mem_iff a).1 ha.1⟩, compl_compl' a⟩
    · exact Or.inl ⟨ha.1, ha.2, h⟩

/-- A translate of a cube is a cube, its parametrisation changed by an isometry of the cube. -/
theorem exists_cell_smul {n : ℕ} (g : G) (c : Cell o n) :
    ∃ (d : Cell o n) (σ : CubeComplex.CubeIsometry n),
      ∀ x, g • c.point x = d.point (σ.apply x) := by
  classical
  let pick : free o c.carrier → P := fun a =>
    if g • (a : P) ∈ o.carrier then g • (a : P) else (g • (a : P))ᶜ
  have hpick : ∀ a, pick a ∈ free o (g • c.carrier) := fun a => by
    have : g • (a : P) ∈ undecided (g • c.carrier) := by
      rw [undecided_smul (o := o)]; exact Set.smul_mem_smul_set a.2.2
    simp only [pick]
    split_ifs with h
    · exact ⟨h, this⟩
    · exact ⟨(o.isOrientation.compl_mem_iff _).2 h, this.2, by
        rw [compl_compl']; exact this.1⟩
  have hinj : Function.Injective pick := by
    intro a b hab
    have hcl : ∀ {x y : free o c.carrier}, g • (x : P) = (g • (y : P))ᶜ → False := fun {x y} h => by
      rw [← IsBaseAction.smul_compl (o := o)] at h
      exact (o.isOrientation.mem_iff _).1 y.2.1 (MulAction.injective g h ▸ x.2.1)
    simp only [pick] at hab
    split_ifs at hab
    · exact Subtype.ext (MulAction.injective g hab)
    · exact (hcl hab).elim
    · exact (hcl hab.symm).elim
    · exact Subtype.ext (MulAction.injective g (compl_injective' hab))
  have hsurj : ∀ b ∈ free o (g • c.carrier), ∃ a, pick a = b := fun b hb => by
    have hb' : b ∈ undecided (g • c.carrier) := hb.2
    rw [undecided_smul (o := o), undecided_eq (o := o)] at hb'
    obtain ⟨x, hx | ⟨y, hy, rfl⟩, rfl⟩ := hb'
    · exact ⟨⟨x, hx⟩, if_pos hb.1⟩
    · refine ⟨⟨y, hy⟩, ?_⟩
      have hb1 : g • yᶜ ∈ o.carrier := hb.1
      rw [IsBaseAction.smul_compl (o := o), o.isOrientation.compl_mem_iff] at hb1
      simp [pick, hb1, IsBaseAction.smul_compl (o := o)]
  have hcard : (free o (g • c.carrier)).ncard = n := by
    have e : Function.Bijective fun a => (⟨pick a, hpick a⟩ : free o (g • c.carrier)) :=
      ⟨fun a b h => hinj (congrArg Subtype.val h),
        fun b => (hsurj b b.2).imp fun a h => Subtype.ext h⟩
    refine Eq.trans ?_ c.card
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    exact (Nat.card_eq_of_bijective _ e).symm
  let d : Cell o n := ⟨_, c.isCube.smul g, hcard⟩
  choose f hf using fun j => hsurj _ (d.label j).2
  have hfinj : Function.Injective fun j => c.label.symm (f j) := fun j k h => by
    have := congrArg c.label h
    simp only [Equiv.apply_symm_apply] at this
    exact d.label.injective (Subtype.ext (by rw [← hf j, this, hf k]))
  refine ⟨d, ⟨Equiv.ofBijective _ hfinj.bijective_of_finite,
    fun j => decide (g • (f j : P) ∉ o.carrier)⟩, fun x => d.eq_point _ _ (fun a ha => ?_)
      fun j => ?_⟩
  · exact c.coord_of_mem x (Set.mem_smul_set_iff_inv_smul_mem.1 ha)
  · show c.coord x (g⁻¹ • (d.label j : P)) = _
    rw [← hf j]
    have hval : c.coord x (f j : P) = x (c.label.symm (f j)) := by
      have := c.coord_label x (c.label.symm (f j))
      rwa [Equiv.apply_symm_apply] at this
    by_cases h : g • (f j : P) ∈ o.carrier
    · simp [pick, h, hval, CubeComplex.CubeIsometry.apply]
    · simp [pick, h, IsBaseAction.smul_compl (o := o), c.coord_compl, hval,
        CubeComplex.CubeIsometry.apply, unitInterval.coe_symm_eq]

/-- The action is free when no positive power of a nontrivial element fixes a vertex. -/
theorem smul_ne_self
    (hfix : ∀ g : G, g ≠ 1 → ∀ k : ℕ, 0 < k → ∀ ω, IsCube o ω → free o ω = ∅ → g ^ k • ω ≠ ω)
    {g : G} (hg : g ≠ 1) (p : Point o) : g • p ≠ p := by
  classical
  intro h
  let σ : Set P := {a | p.toFun a = 1}
  have hσ : g • σ = σ := by
    ext a
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    exact iff_of_eq (congrArg (fun q : Point o => q.toFun a = 1) h)
  let U : Set P := undecided σ
  have hU : g • U = U := by
    show g • undecided σ = undecided σ
    rw [← undecided_smul (o := o), hσ]
  have hmaps : Set.BijOn (fun a => g • a) U U := by
    refine ⟨fun a ha => hU ▸ Set.smul_mem_smul_set ha, (MulAction.injective g).injOn,
      fun a ha => ?_⟩
    rw [← hU] at ha
    exact ha
  have : Finite U := p.isCube.finite_undecided.to_subtype
  let π : Equiv.Perm U := hmaps.equiv
  have hπ : ∀ (m : ℕ) (a : U), ((π ^ m) a : P) = g ^ m • (a : P) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      intro a
      rw [pow_succ', Equiv.Perm.mul_apply, pow_succ', mul_smul]
      show g • ((π ^ m) a : P) = _
      rw [ih]
  obtain ⟨k, hk, hk1⟩ : ∃ k, 0 < k ∧ π ^ k = 1 :=
    ⟨orderOf π, orderOf_pos π, pow_orderOf_eq_one π⟩
  have hfixU : ∀ a ∈ U, g ^ k • a = a := fun a ha => by
    rw [← hπ k ⟨a, ha⟩, hk1, Equiv.Perm.one_apply]
  have hpow : g ^ k • σ = σ := by
    have : g ^ k ∈ MulAction.stabilizer G σ :=
      pow_mem (MulAction.mem_stabilizer_iff.2 hσ : g ∈ MulAction.stabilizer G σ) k
    exact MulAction.mem_stabilizer_iff.1 this
  have hω : IsCube o (σ ∪ free o σ) :=
    p.isCube.isCube_resolve p.isCube.finite_free (fun a ha => ha.2)
      fun a ha ha' => (o.isOrientation.mem_iff a).1 ha.1 ha'.1
  refine hfix g hg k hk _ hω (Set.eq_empty_iff_forall_notMem.2 fun a ha => ha.2.1 (Or.inr
    ⟨ha.1, fun h' => ha.2.1 (Or.inl h'), fun h' => ha.2.2 (Or.inl h')⟩)) ?_
  rw [Set.smul_set_union, hpow]
  congr 1
  have hsub : free o σ ⊆ U := fun a ha => ha.2
  refine Set.ext fun a => ⟨?_, fun ha => ⟨a, ha, hfixU a (hsub ha)⟩⟩
  rintro ⟨b, hb, rfl⟩
  show g ^ k • b ∈ _
  rwa [hfixU b (hsub hb)]

omit [IsPocset P] in
/-- A cube is contained in a cube with the same maximal family of crossing walls. -/
theorem IsCube.subset_of_undecided_eq {σ τ : Set P} (hσ : IsCube o σ) (hτ : IsCube o τ)
    (heq : undecided σ = undecided τ) (hmax : IsMaxCrossing (undecided σ)) : σ ⊆ τ := by
  intro a ha
  have haT : a ∉ undecided σ := fun h => h.1 ha
  obtain ⟨t, ht, hnc⟩ := hmax.maximal a haT
  by_contra hna
  have hna' : aᶜ ∈ τ := by
    by_contra h
    exact haT (heq ▸ ⟨hna, h⟩)
  have ht' : t ∈ undecided τ := heq ▸ ht
  refine hnc ⟨fun h => ht.1 (hσ.up ha h), fun h => ht.2 (hσ.up ha h),
    fun h => ht'.1 (hτ.up hna' h), fun h => ht'.2 (hτ.up hna' h)⟩

/-- In bounded dimension every cube is a face of a cube with a maximal family of crossing
walls. -/
theorem exists_maximal_cell (hb : Bounded o) (p : Point o) :
    ∃ (n : ℕ) (d : Cell o n), IsMaxCrossing (undecided d.carrier) ∧ p ∈ Set.range d.point := by
  classical
  obtain ⟨N, hN⟩ := hb
  let S : Set ℕ := {k | ∃ τ, IsCube o τ ∧ τ ⊆ {a | p.toFun a = 1} ∧ (free o τ).ncard = k}
  have hSne : S.Nonempty := ⟨_, _, p.isCube, subset_rfl, rfl⟩
  have hSbdd : BddAbove S := ⟨N, by rintro k ⟨τ, hτ, -, rfl⟩; exact hN τ hτ⟩
  obtain ⟨τ, hτ, hsub, hk⟩ := Nat.sSup_mem hSne hSbdd
  refine ⟨_, ⟨τ, hτ, rfl⟩, ⟨hτ.finite_undecided, fun a ha => ⟨ha.2, by
    rw [compl_compl']; exact ha.1⟩, fun a ha b hb hab hab' =>
      hτ.crosses_of_not_mem ha.1 ha.2 hb.1 hb.2 hab hab', fun c hc => ?_⟩, ?_⟩
  · by_contra hall
    push Not at hall
    obtain ⟨c', hc', hcross⟩ : ∃ c' ∈ τ, ∀ b, b ∉ τ → bᶜ ∉ τ → Crosses c' b := by
      by_cases h : c ∈ τ
      · exact ⟨c, h, fun b h₁ h₂ => hall b ⟨h₁, h₂⟩⟩
      · have h' : cᶜ ∈ τ := by
          by_contra h'
          exact hc ⟨h, h'⟩
        exact ⟨cᶜ, h', fun b h₁ h₂ => (hall b ⟨h₁, h₂⟩).compl_left⟩
    obtain ⟨k, hkτ, hcube⟩ := hτ.exists_extension hc' hcross
    have hss : free o τ ⊂ free o (τ \ {k}) := by
      refine ⟨fun a ha => ⟨ha.1, fun h => ha.2.1 h.1, fun h => ha.2.2 h.1⟩, fun h => ?_⟩
      rcases o.mem_or_compl_mem k with hk' | hk'
      · exact (h ⟨hk', fun h' => h'.2 rfl, fun h' => hτ.compl_notMem hkτ h'.1⟩).2.1 hkτ
      · exact (h ⟨hk', fun h' => hτ.compl_notMem hkτ h'.1,
          fun h' => h'.2 (compl_compl' k)⟩).2.2 (by rwa [compl_compl'])
    have hmem : (free o (τ \ {k})).ncard ∈ S :=
      ⟨_, hcube, fun a ha => hsub ha.1, rfl⟩
    have := le_csSup hSbdd hmem
    have := Set.ncard_lt_ncard hss hcube.finite_free
    omega
  · exact ⟨fun i => ⟨p.toFun (Cell.label ⟨τ, hτ, rfl⟩ i), p.mem_Icc _⟩,
      (Cell.eq_point _ _ _ (fun a ha => hsub ha) fun i => rfl).symm⟩

/-- The action is cocompact when the dimension is bounded and there are finitely many orbits of
maximal families of crossing walls. -/
theorem exists_isCompact_iUnion_smul (hb : Bounded o)
    (hfin : ∃ 𝒯 : Set (Set P), 𝒯.Finite ∧ ∀ T : Set P, IsMaxCrossing T → ∃ g : G, g • T ∈ 𝒯) :
    ∃ K : Set (Point o), IsCompact K ∧ ⋃ g : G, (fun p => g • p) '' K = univ := by
  obtain ⟨𝒯, h𝒯, hfin⟩ := hfin
  let good : Set (Σ n, Cell o n) :=
    {q | IsMaxCrossing (undecided q.2.carrier) ∧ undecided q.2.carrier ∈ 𝒯}
  have hinj : Set.InjOn (fun q : Σ n, Cell o n => undecided q.2.carrier) good := by
    rintro ⟨n, c⟩ hc ⟨m, d⟩ hd h
    have hcd : c.carrier = d.carrier := Set.Subset.antisymm
      (c.isCube.subset_of_undecided_eq d.isCube h hc.1)
      (d.isCube.subset_of_undecided_eq c.isCube h.symm hd.1)
    obtain rfl : n = m := by rw [← c.card, hcd, d.card]
    obtain rfl : c = d := Cell.ext hcd
    rfl
  have hgood : good.Finite :=
    Set.Finite.of_finite_image (h𝒯.subset (by rintro _ ⟨q, hq, rfl⟩; exact hq.2)) hinj
  refine ⟨⋃ q ∈ good, Set.range q.2.point,
    hgood.isCompact_biUnion fun q _ => isCompact_range q.2.continuous_point,
    Set.eq_univ_of_forall fun p => ?_⟩
  obtain ⟨n, d, hd, x, rfl⟩ := exists_maximal_cell hb p
  obtain ⟨g, hg⟩ := hfin _ hd
  obtain ⟨d', σ, hσ⟩ := exists_cell_smul g d
  refine Set.mem_iUnion.2 ⟨g⁻¹, g • d.point x, ?_, inv_smul_smul g _⟩
  have hd' : d'.carrier = g • d.carrier := by
    let half : CubeComplex.Cube n := fun _ => ⟨1 / 2, by norm_num, by norm_num⟩
    have hi : CubeComplex.IsInterior half := fun i => by constructor <;> norm_num [half]
    have hi' : CubeComplex.IsInterior (σ.apply half) := fun i => by
      cases h : σ.flip i <;>
        constructor <;> norm_num [CubeComplex.CubeIsometry.apply, h, half]
    rw [← d'.setOf_point_eq_one hi', ← hσ half]
    ext a
    rw [Set.mem_smul_set_iff_inv_smul_mem, ← d.setOf_point_eq_one hi]
    rfl
  have hu : undecided d'.carrier = g • undecided d.carrier := by
    rw [hd', undecided_smul (o := o)]
  refine Set.mem_biUnion (x := (⟨n, d'⟩ : Σ k, Cell o k)) ⟨?_, hu ▸ hg⟩ ⟨σ.apply x, (hσ x).symm⟩
  refine ⟨d'.isCube.finite_undecided, fun a ha => ⟨ha.2, by rw [compl_compl']; exact ha.1⟩,
    fun a ha b hb hab hab' =>
      d'.isCube.crosses_of_not_mem ha.1 ha.2 hb.1 hb.2 hab hab', fun c hc => ?_⟩
  obtain ⟨t, ht, hnc⟩ := hd.maximal (g⁻¹ • c) fun h => hc (hu ▸
    Set.mem_smul_set_iff_inv_smul_mem.2 h)
  refine ⟨g • t, hu ▸ Set.smul_mem_smul_set ht, fun h => hnc ?_⟩
  have hle : ∀ {a b : P}, a ≤ b → g • a ≤ g • b := fun hab =>
    IsBaseAction.smul_le_smul (o := o) g hab
  refine ⟨fun e => h.1 ?_, fun e => h.2.1 ?_, fun e => h.2.2.1 ?_, fun e => h.2.2.2 ?_⟩ <;>
    simpa [IsBaseAction.smul_compl (o := o)] using hle e

end SurfaceSubgroups.Pocset
