/-
The crossing components of the translates of a plane.
-/
import Canon.Lemmas.TorusTheorem.Axis
import Canon.Lemmas.TorusTheorem.NestedFamily
import Mathlib.Logic.Relation

/-!
# The crossing components of the translates of a plane

The translates of a plane and their other sides fall into components under crossing. Two points
are in one branch at a component when no plane of it separates them. All planes of one component
lie in one branch at another component, so the branches of all components form a nested family,
and all crossing pairs in one component have the same stabiliser.
-/

open Set Relation
open scoped Pointwise

namespace TorusTheorem

variable {G W : Type*} [Group G] [MulAction G W]

/-- The translates of a set and their other sides. -/
def sides (G : Type*) [Group G] [MulAction G W] (Z : Set W) : Set (Set W) :=
  {P | ∃ g : G, P = g • Z ∨ P = (g • Z)ᶜ}

variable {A : Subgroup G} {Z P Q : Set W}

/-- The other side of a side is a side. -/
theorem compl_mem_sides (h : P ∈ sides G Z) : Pᶜ ∈ sides G Z := by
  obtain ⟨g, rfl | rfl⟩ := h
  exacts [⟨g, .inr rfl⟩, ⟨g, .inl (compl_compl _)⟩]

/-- A translate of a side is a side. -/
theorem smul_mem_sides (h : P ∈ sides G Z) (g : G) : g • P ∈ sides G Z := by
  obtain ⟨a, rfl | rfl⟩ := h
  exacts [⟨g * a, .inl (smul_smul _ _ _)⟩, ⟨g * a, .inr (by rw [smul_set_compl, smul_smul])⟩]

/-- Every side of a plane is a plane. -/
theorem exists_isPlane (h : IsPlane A Z) (hQ : P ∈ sides G Z) : ∃ B : Subgroup G, IsPlane B P := by
  obtain ⟨g, rfl | rfl⟩ := hQ
  exacts [⟨_, h.smul g⟩, ⟨_, (h.smul g).compl⟩]

/-- Finitely many translates of a cut separate two points. -/
theorem finite_sides_separating (h : IsCut A Z) (w w' : W) :
    {P ∈ sides G Z | w ∈ P ∧ w' ∉ P}.Finite := by
  obtain ⟨T, hT⟩ := h.2 w w'
  refine ((T.finite_toSet.image fun f => f⁻¹ • Z).union
    (T.finite_toSet.image fun f => (f⁻¹ • Z)ᶜ)).subset ?_
  rintro P ⟨⟨g, hg⟩, hw, hw'⟩
  have hsep : ¬ (g⁻¹ • w ∈ Z ↔ g⁻¹ • w' ∈ Z) := by
    rw [← mem_smul_set_iff_inv_smul_mem, ← mem_smul_set_iff_inv_smul_mem]
    rcases hg with rfl | rfl
    exacts [fun e => hw' (e.1 hw), fun e => hw (e.2 (not_not.1 hw'))]
  obtain ⟨f, hf, hgf⟩ := hT _ hsep
  have e : g • Z = f⁻¹ • Z := by
    conv_lhs => rw [← h.smul_eq hgf, smul_smul, ← mul_assoc, mul_inv_cancel, one_mul]
  rcases hg with rfl | rfl
  exacts [.inl ⟨f, hf, e.symm⟩, .inr ⟨f, hf, (congrArg compl e).symm⟩]

variable (G) in
/-- The component of a side under crossing. -/
def component (Z P : Set W) : Set (Set W) :=
  {Q | ReflTransGen (fun Q Q' => Q' ∈ sides G Z ∧ Crosses Q Q') P Q}

/-- The planes of a component are sides. -/
theorem component_subset_sides (hP : P ∈ sides G Z) : component G Z P ⊆ sides G Z := by
  intro Q hQ
  induction hQ with
  | refl => exact hP
  | tail _ h _ => exact h.1

/-- Components of two of its planes agree. -/
theorem component_eq (hP : P ∈ sides G Z) (hQ : Q ∈ component G Z P) :
    component G Z Q = component G Z P := by
  have hPQ : P ∈ component G Z Q := by
    induction hQ with
    | refl => exact ReflTransGen.refl
    | tail h h' ih => exact ReflTransGen.head ⟨component_subset_sides hP h, h'.2.symm⟩ ih
  exact subset_antisymm (fun _ h => ReflTransGen.trans hQ h) fun _ h => ReflTransGen.trans hPQ h

/-- Translates of components are components of translates. -/
theorem smul_mem_component (g : G) (hQ : Q ∈ component G Z P) :
    g • Q ∈ component G Z (g • P) := by
  induction hQ with
  | refl => exact ReflTransGen.refl
  | tail _ h ih => exact ReflTransGen.tail ih ⟨smul_mem_sides h.1 g, h.2.smul g⟩

/-- In a component of a crossing side every plane crosses one of the component. -/
theorem exists_crosses (hX : ∃ Q ∈ sides G Z, Crosses P Q)
    (hQ : Q ∈ component G Z P) : ∃ R ∈ component G Z P, Crosses Q R := by
  induction hQ with
  | refl =>
    obtain ⟨R, hR, hPR⟩ := hX
    exact ⟨R, ReflTransGen.single ⟨hR, hPR⟩, hPR⟩
  | tail h h' _ => exact ⟨_, h, h'.2.symm⟩

/-- A component of a crossing side contains the other side of each of its planes. -/
theorem compl_mem_component (hP : P ∈ sides G Z) (hX : ∃ Q ∈ sides G Z, Crosses P Q)
    (hQ : Q ∈ component G Z P) : Qᶜ ∈ component G Z P := by
  obtain ⟨R, hR, hQR⟩ := exists_crosses hX hQ
  exact ReflTransGen.tail hR
    ⟨compl_mem_sides (component_subset_sides hP hQ), hQR.symm.compl_right⟩

/-- All crossing pairs in a component have one stabiliser. -/
theorem stabilizer_inf_eq_of_mem_component (hS : IsPlaneSystem G W) (h : IsPlane A Z)
    (hP : P ∈ sides G Z) {R : Set W} (hR : R ∈ sides G Z) (hPR : Crosses P R)
    (hQ : Q ∈ component G Z P) : ∀ R' ∈ sides G Z, Crosses Q R' →
      MulAction.stabilizer G Q ⊓ MulAction.stabilizer G R' =
        MulAction.stabilizer G P ⊓ MulAction.stabilizer G R := by
  induction hQ with
  | refl =>
    intro R' hR' hX
    obtain ⟨B, hB⟩ := exists_isPlane h hP
    obtain ⟨C, hC⟩ := exists_isPlane h hR
    obtain ⟨C', hC'⟩ := exists_isPlane h hR'
    exact hB.stabilizer_inf_eq hS hC' hC hX hPR
  | @tail Q₁ Q₂ hQ₁ h₁₂ ih =>
    intro R' hR' hX
    obtain ⟨B, hB⟩ := exists_isPlane h h₁₂.1
    obtain ⟨C, hC⟩ := exists_isPlane h (component_subset_sides hP hQ₁)
    obtain ⟨C', hC'⟩ := exists_isPlane h hR'
    rw [hB.stabilizer_inf_eq hS hC' hC hX h₁₂.2.symm, inf_comm, ih _ h₁₂.1 h₁₂.2]

/-- The branch of a point at a family of sets: the points on the same side of each. -/
def branch (U : Set (Set W)) (w : W) : Set W :=
  {w' | ∀ P ∈ U, w ∈ P ↔ w' ∈ P}

/-- A point is in its branch. -/
theorem self_mem_branch (U : Set (Set W)) (w : W) : w ∈ branch U w := fun _ _ => Iff.rfl

/-- Branches at one family that meet are equal. -/
theorem branch_eq_of_mem {U : Set (Set W)} {w w' : W} (h : w' ∈ branch U w) :
    branch U w' = branch U w :=
  ext fun _ => forall₂_congr fun P hP => by rw [h P hP]

/-- Branches at one family are equal or disjoint. -/
theorem branch_eq_or_disjoint (U : Set (Set W)) (w w' : W) :
    branch U w' = branch U w ∨ Disjoint (branch U w') (branch U w) :=
  or_iff_not_imp_right.2 fun h => by
    obtain ⟨v, hv, hv'⟩ := not_disjoint_iff.1 h
    rw [← branch_eq_of_mem hv, branch_eq_of_mem hv']

/-- Translates of branches are branches. -/
theorem smul_branch_component (g : G) (P : Set W) (w : W) :
    g • branch (component G Z P) w = branch (component G Z (g • P)) (g • w) := by
  ext v
  rw [mem_smul_set_iff_inv_smul_mem]
  constructor
  · intro hv R hR
    have := hv (g⁻¹ • R) (by simpa using smul_mem_component g⁻¹ hR)
    rwa [mem_smul_set_iff_inv_smul_mem, inv_inv, mem_smul_set_iff_inv_smul_mem, inv_inv,
      smul_inv_smul] at this
  · intro hv R hR
    have := hv (g • R) (smul_mem_component g hR)
    rwa [smul_mem_smul_set_iff, mem_smul_set_iff_inv_smul_mem] at this

/-- Crossing sets have four corners. -/
theorem Crosses.nonempty_inter {S T : Set W} (h : Crosses S T) :
    (S ∩ T).Nonempty ∧ (S ∩ Tᶜ).Nonempty ∧ (Sᶜ ∩ T).Nonempty ∧ (Sᶜ ∩ Tᶜ).Nonempty := by
  obtain ⟨h₁, h₂, ⟨v, hv⟩, h₄⟩ := h
  obtain ⟨w, hw⟩ := (ne_univ_iff_exists_notMem _).1 h₄
  exact ⟨h₁, h₂, ⟨v, hv.2, hv.1⟩, ⟨w, fun e => hw (.inl e), fun e => hw (.inr e)⟩⟩

/-- Two different components have branches that cover everything: each is seen by the other on
one side only. -/
theorem exists_branch_union_eq_univ {P' : Set W} (hP : P ∈ sides G Z) (hP' : P' ∈ sides G Z)
    (hX : ∃ Q ∈ sides G Z, Crosses P Q) (hX' : ∃ Q ∈ sides G Z, Crosses P' Q)
    (hne : component G Z P ≠ component G Z P') (w₀ : W) :
    ∃ u u', branch (component G Z P) u ∪ branch (component G Z P') u' = univ := by
  -- the planes of the first component on which those of the second are constant
  let Const : Set W → Prop := fun S => ∀ R ∈ component G Z P', S ⊆ R ∨ S ⊆ Rᶜ
  have hoff : ∀ R ∈ component G Z P', R ∉ component G Z P := fun R hR hR' =>
    hne (by rw [← component_eq hP hR', component_eq hP' hR])
  have hone : ∀ S ∈ component G Z P, ∀ R ∈ component G Z P',
      (S ⊆ R ∨ S ⊆ Rᶜ) ∨ Sᶜ ⊆ R ∨ Sᶜ ⊆ Rᶜ := by
    intro S hS R hR
    by_contra hh
    simp only [not_or, not_subset, mem_compl_iff, not_not] at hh
    obtain ⟨⟨⟨a, ha, ha'⟩, b, hb, hb'⟩, ⟨c, hc, hc'⟩, d, hd, hd'⟩ := hh
    exact hoff R hR (ReflTransGen.tail hS ⟨component_subset_sides hP' hR, ⟨b, hb, hb'⟩,
      ⟨a, ha, ha'⟩, ⟨d, hd', hd⟩, (ne_univ_iff_exists_notMem _).2 ⟨c, fun e => e.elim hc hc'⟩⟩)
  have hside : ∀ S ∈ component G Z P, Const S ∨ Const Sᶜ := by
    intro S hS
    have hstep : ∀ R R', Crosses R R' → (S ⊆ R ∨ S ⊆ Rᶜ) → ¬ (Sᶜ ⊆ R' ∨ Sᶜ ⊆ R'ᶜ) := by
      intro R R' hX h h'
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩⟩ := hX.nonempty_inter
      rcases h with h | h <;> rcases h' with h' | h'
      · exact (em (d ∈ S)).elim (fun e => hd.1 (h e)) fun e => hd.2 (h' e)
      · exact (em (c ∈ S)).elim (fun e => hc.1 (h e)) fun e => h' e hc.2
      · exact (em (b ∈ S)).elim (fun e => h e hb.1) fun e => hb.2 (h' e)
      · exact (em (a ∈ S)).elim (fun e => h e ha.1) fun e => h' e ha.2
    rcases hone S hS P' ReflTransGen.refl with h | h
    · refine Or.inl fun R hR => ?_
      induction hR with
      | refl => exact h
      | tail h₁ h₂ ih =>
        exact (hone S hS _ (ReflTransGen.tail h₁ h₂)).resolve_right (hstep _ _ h₂.2 ih)
    · refine Or.inr fun R hR => ?_
      induction hR with
      | refl => exact h
      | tail h₁ h₂ ih =>
        exact (hone S hS _ (ReflTransGen.tail h₁ h₂)).resolve_left fun h' =>
          hstep _ _ h₂.2.symm h' ih
  have hboth : ∀ S ∈ component G Z P, Const S → ¬ Const Sᶜ := by
    intro S hS hc hc'
    obtain ⟨T, -, hT⟩ := hX'
    obtain ⟨⟨a, ha, -⟩, -, ⟨b, hb, -⟩, -⟩ := hT.nonempty_inter
    rcases hc P' ReflTransGen.refl with h | h <;> rcases hc' P' ReflTransGen.refl with h' | h'
    · exact hb ((em (b ∈ S)).elim (fun e => h e) fun e => h' e)
    · exact hoff P' ReflTransGen.refl
        (by rwa [← subset_antisymm h fun x hx => by_contra fun e => h' e hx])
    · refine hoff P' ReflTransGen.refl ?_
      have e : Sᶜ = P' := subset_antisymm h' fun x hx hxS => h hxS hx
      rw [← e]
      exact compl_mem_component hP hX hS
    · exact (em (a ∈ S)).elim (fun e => h e ha) fun e => h' e ha
  -- all of them lie in one branch at the second component
  have hconst : ∀ {S : Set W} {v : W}, Const S → v ∈ S →
      S ⊆ branch (component G Z P') v := by
    intro S v hS hv x hx R hR
    rcases hS R hR with h | h
    exacts [iff_of_true (h hv) (h hx), iff_of_false (h hv) (h hx)]
  obtain ⟨Q₀, hQ₀, hc₀⟩ : ∃ Q₀ ∈ component G Z P, Const Q₀ := by
    rcases hside P ReflTransGen.refl with h | h
    exacts [⟨P, ReflTransGen.refl, h⟩, ⟨Pᶜ, compl_mem_component hP hX ReflTransGen.refl, h⟩]
  obtain ⟨u', hu'⟩ : Q₀.Nonempty := by
    obtain ⟨R, -, h⟩ := exists_crosses hX hQ₀
    exact h.1.mono inter_subset_left
  have hall : ∀ S ∈ component G Z P, (Const S → S ⊆ branch (component G Z P') u') ∧
      (Const Sᶜ → Sᶜ ⊆ branch (component G Z P') u') := by
    intro S hS
    rw [← component_eq hP hQ₀] at hS
    induction hS with
    | refl => exact ⟨fun _ => hconst hc₀ hu', fun hc => absurd hc (hboth Q₀ hQ₀ hc₀)⟩
    | @tail S₁ S₂ h₁ h₂ ih =>
      have hS₁ : S₁ ∈ component G Z P := by rw [← component_eq hP hQ₀]; exact h₁
      obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, ⟨d, hd, hd'⟩⟩ := h₂.2.nonempty_inter
      rcases hside S₁ hS₁ with h | h
      · exact ⟨fun k => branch_eq_of_mem (ih.1 h ha) ▸ hconst k ha',
          fun k => branch_eq_of_mem (ih.1 h hb) ▸ hconst k hb'⟩
      · exact ⟨fun k => branch_eq_of_mem (ih.2 h hc) ▸ hconst k hc',
          fun k => branch_eq_of_mem (ih.2 h hd) ▸ hconst k hd'⟩
  -- the other points lie in one branch at the first
  by_cases hB : ∀ x, x ∈ branch (component G Z P') u'
  · exact ⟨w₀, u', eq_univ_of_forall fun x => .inr (hB x)⟩
  push Not at hB
  obtain ⟨u, hu⟩ := hB
  refine ⟨u, u', eq_univ_of_forall fun x =>
    (em (x ∈ branch (component G Z P') u')).elim .inr fun hx => .inl fun S hS => ?_⟩
  rcases hside S hS with h | h
  · exact iff_of_false (fun e => hu ((hall S hS).1 h e)) fun e => hx ((hall S hS).1 h e)
  · exact iff_of_true (by_contra fun e => hu ((hall S hS).2 h e))
      (by_contra fun e => hx ((hall S hS).2 h e))

/-- A component of a crossing side has more than two branches. -/
theorem branch_ne_compl (hX : ∃ Q ∈ sides G Z, Crosses P Q) (w v : W) :
    branch (component G Z P) v ≠ (branch (component G Z P) w)ᶜ := by
  intro he
  obtain ⟨Q, hQ, hPQ⟩ := hX
  have hQ' : Q ∈ component G Z P := ReflTransGen.single ⟨hQ, hPQ⟩
  have key : ∀ R ∈ component G Z P, ∀ x y, (x ∈ branch (component G Z P) w ↔
      y ∈ branch (component G Z P) w) → (x ∈ R ↔ y ∈ R) := by
    intro R hR x y hxy
    by_cases hx : x ∈ branch (component G Z P) w
    · exact (hx R hR).symm.trans (hxy.1 hx R hR)
    · exact (he.ge hx R hR).symm.trans (he.ge (fun e => hx (hxy.2 e)) R hR)
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, ⟨c, hc, hc'⟩, -⟩ := hPQ.nonempty_inter
  -- two of three corners fall in one branch
  by_cases h₁ : a ∈ branch (component G Z P) w ↔ b ∈ branch (component G Z P) w
  · exact hb' ((key Q hQ' a b h₁).1 ha')
  by_cases h₂ : a ∈ branch (component G Z P) w ↔ c ∈ branch (component G Z P) w
  · exact hc ((key P ReflTransGen.refl a c h₂).1 ha)
  have h₃ : b ∈ branch (component G Z P) w ↔ c ∈ branch (component G Z P) w :=
    (not_iff.1 h₁).symm.trans (not_iff.1 h₂)
  exact hc ((key P ReflTransGen.refl b c h₃).1 hb)

/-- A branch belongs to one component only. -/
theorem component_eq_of_branch_eq {P' : Set W} (hP : P ∈ sides G Z) (hP' : P' ∈ sides G Z)
    (hX : ∃ Q ∈ sides G Z, Crosses P Q) (hX' : ∃ Q ∈ sides G Z, Crosses P' Q) {w w' : W}
    (he : branch (component G Z P) w = branch (component G Z P') w') :
    component G Z P = component G Z P' := by
  by_contra hne
  obtain ⟨u, u', hu⟩ := exists_branch_union_eq_univ hP hP' hX hX' hne w
  have hcov := eq_univ_iff_forall.1 hu
  rcases branch_eq_or_disjoint (component G Z P) u w with e | e
  · rcases branch_eq_or_disjoint (component G Z P') u' w' with e' | e'
    · obtain ⟨Q, hQ, hPQ⟩ := hX
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩, -, -⟩ := hPQ.nonempty_inter
      have hall : ∀ x, x ∈ branch (component G Z P) w := fun x =>
        (hcov x).elim (fun h => e.ge h) fun h => he.ge (e'.ge h)
      have hQ' : Q ∈ component G Z P := ReflTransGen.single ⟨hQ, hPQ⟩
      exact hb.2 (((hall a Q hQ').symm.trans (hall b Q hQ')).1 ha.2)
    · refine branch_ne_compl hX' w' u' (subset_antisymm (fun x hx => disjoint_right.1 e' hx) ?_)
      exact fun x hx => (hcov x).resolve_left fun h => hx (he.le (e.ge h))
  · refine branch_ne_compl hX w u (subset_antisymm (fun x hx => disjoint_right.1 e hx) ?_)
    intro x hx
    refine (hcov x).resolve_right fun h => hx ?_
    have hw : w' ∈ branch (component G Z P) w := he.ge (self_mem_branch _ _)
    have e' : branch (component G Z P') w' = branch (component G Z P') u' :=
      (branch_eq_or_disjoint _ u' w').resolve_right fun d => disjoint_left.1 d
        (self_mem_branch _ _) ((hcov w').resolve_left (disjoint_left.1 e hw))
    exact he.ge (e'.ge h)

/-- The branches at the components of translates of a crossing side, with their other sides. -/
def branches (G : Type*) [Group G] [MulAction G W] (Z P : Set W) : Set (Set W) :=
  {E | ∃ (g : G) (w : W), E = branch (component G Z (g • P)) w ∨
    E = (branch (component G Z (g • P)) w)ᶜ}

/-- The branches form a nested family. -/
theorem isNestedFamily_branches (h : IsPlane A Z) (hP : P ∈ sides G Z)
    (hX : ∃ Q ∈ sides G Z, Crosses P Q) : IsNestedFamily G (branches G Z P) := by
  have hXg : ∀ g : G, ∃ Q ∈ sides G Z, Crosses (g • P) Q := fun g =>
    let ⟨Q, hQ, hPQ⟩ := hX
    ⟨g • Q, smul_mem_sides hQ g, hPQ.smul g⟩
  have hnested : ∀ (g g' : G) (w w' : W),
      let β := branch (component G Z (g • P)) w
      let β' := branch (component G Z (g' • P)) w'
      β ⊆ β' ∨ β' ⊆ β ∨ Disjoint β β' ∨ β ∪ β' = univ := by
    intro g g' w w' β β'
    by_cases he : component G Z (g • P) = component G Z (g' • P)
    · rcases branch_eq_or_disjoint (component G Z (g' • P)) w' w with e | e
      · exact Or.inl (by simp only [β, β', he, e, subset_rfl])
      · exact Or.inr (Or.inr (Or.inl (by simpa only [β, β', he] using e)))
    obtain ⟨u, u', hu⟩ := exists_branch_union_eq_univ (smul_mem_sides hP g)
      (smul_mem_sides hP g') (hXg g) (hXg g') he w
    set U := component G Z (g • P)
    set U' := component G Z (g' • P)
    have hcov : ∀ x, x ∉ branch U u → x ∈ branch U' u' := fun x hx =>
      ((eq_univ_iff_forall.1 hu) x).resolve_left hx
    rcases branch_eq_or_disjoint U u w with e | e <;>
      rcases branch_eq_or_disjoint U' u' w' with e' | e'
    · exact Or.inr (Or.inr (Or.inr (by show branch U w ∪ branch U' w' = univ; rw [e, e', hu])))
    · refine Or.inr (Or.inl fun x hx => ?_)
      by_contra hx'
      exact disjoint_left.1 e' hx (hcov x fun hu' => hx' (e.ge hu'))
    · exact Or.inl fun x hx => e'.ge (hcov x (disjoint_left.1 e hx))
    · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hx hx' =>
        disjoint_left.1 e' hx' (hcov x (disjoint_left.1 e hx)))))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro a _ ⟨g, w, rfl | rfl⟩
    · exact ⟨a * g, a • w, .inl (by rw [smul_branch_component, smul_smul])⟩
    · exact ⟨a * g, a • w, .inr (by rw [smul_set_compl, smul_branch_component, smul_smul])⟩
  · rintro _ ⟨g, w, rfl | rfl⟩
    exacts [⟨g, w, .inr rfl⟩, ⟨g, w, .inl (compl_compl _)⟩]
  · rintro _ ⟨g, w, rfl | rfl⟩
    · exact ⟨w, self_mem_branch _ _⟩
    · obtain ⟨Q, hQ, hPQ⟩ := hXg g
      obtain ⟨x, hx⟩ := hPQ.2.1
      obtain ⟨y, hy⟩ := hPQ.1
      have hQ' : Q ∈ component G Z (g • P) := ReflTransGen.single ⟨hQ, hPQ⟩
      by_cases hw : w ∈ Q
      exacts [⟨x, fun e => hx.2 ((e Q hQ').1 hw)⟩, ⟨y, fun e => hw ((e Q hQ').2 hy.2)⟩]
  · rintro _ ⟨g, w, rfl | rfl⟩ _ ⟨g', w', rfl | rfl⟩
    · exact hnested g g' w w'
    all_goals rcases hnested g g' w w' with h' | h' | h' | h'
    · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hx hx' => hx' (h' hx))))
    · exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x =>
        (em (x ∈ branch (component G Z (g • P)) w)).elim .inl fun e => .inr fun e' => e (h' e'))))
    · exact Or.inl h'.subset_compl_right
    · exact Or.inr (Or.inl fun x hx => ((eq_univ_iff_forall.1 h') x).resolve_right hx)
    · exact Or.inr (Or.inr (Or.inr (eq_univ_of_forall fun x =>
        (em (x ∈ branch (component G Z (g' • P)) w')).elim .inr fun e => .inl fun e' => e (h' e'))))
    · exact Or.inr (Or.inr (Or.inl (disjoint_left.2 fun x hx hx' => hx (h' hx'))))
    · exact Or.inr (Or.inl h'.symm.subset_compl_right)
    · exact Or.inl fun x hx => ((eq_univ_iff_forall.1 h') x).resolve_left hx
    · exact Or.inr (Or.inl (compl_subset_compl.2 h'))
    · exact Or.inl (compl_subset_compl.2 h')
    · exact Or.inr (Or.inr (Or.inr (by rw [← compl_inter, h'.inter_eq, compl_empty])))
    · exact Or.inr (Or.inr (Or.inl (by
        rw [disjoint_iff_inter_eq_empty, ← compl_union, h', compl_univ])))
  · intro w w'
    refine (((finite_sides_separating h.isCut w w').image fun R =>
      branch (component G Z R) w).union ((finite_sides_separating h.isCut w w').image fun R =>
      (branch (component G Z R) w')ᶜ)).subset ?_
    rintro E ⟨⟨g, v, hE⟩, hw, hw'⟩
    obtain ⟨R, hR, hwR, hwR'⟩ : ∃ R ∈ component G Z (g • P), w ∈ R ∧ w' ∉ R := by
      have : ∃ R ∈ component G Z (g • P), ¬ (w ∈ R ↔ w' ∈ R) := by
        by_contra hcon
        push Not at hcon
        have hvw : w' ∈ branch (component G Z (g • P)) w := hcon
        rcases hE with rfl | rfl
        · rw [← branch_eq_of_mem hw] at hw'
          exact hw' hvw
        · exact hw (by rw [← branch_eq_of_mem (not_not.1 hw')]; exact fun R hR => (hcon R hR).symm)
      obtain ⟨R, hR, hsep⟩ := this
      by_cases hwR : w ∈ R
      · exact ⟨R, hR, hwR, fun e => hsep (iff_of_true hwR e)⟩
      · exact ⟨Rᶜ, compl_mem_component (smul_mem_sides hP g) (hXg g) hR, hwR,
          fun e => hsep (iff_of_false hwR e)⟩
    have hc := component_eq (smul_mem_sides hP g) hR
    have hmem : R ∈ {P ∈ sides G Z | w ∈ P ∧ w' ∉ P} :=
      ⟨component_subset_sides (smul_mem_sides hP g) hR, hwR, hwR'⟩
    rcases hE with rfl | rfl
    · exact .inl ⟨R, hmem, by simp only [hc, branch_eq_of_mem hw]⟩
    · exact .inr ⟨R, hmem, by simp only [hc, branch_eq_of_mem (not_not.1 hw')]⟩

end TorusTheorem
