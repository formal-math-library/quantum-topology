import Canon.Lemmas.SimplicialPresheaf.DiscreteDelta

/-! # The simplicial set of chains of a relation

The simplicial set of chains of a relation is a supply of levelwise discrete Δ-spaces that see
Segal's maps `φ_{a,b}` and the completeness map `N(J) → Y_[0]` as bijections on maps, or fail to:
chains of a transitive relation compose uniquely, and maps from the nerve of the walking
isomorphism to the chains of an antisymmetric relation are constant. -/

open CategoryTheory Limits MonoidalCategory Opposite Simplicial

noncomputable section

namespace CategoryTheory.DiscretePresheaf

section RelNerve

variable {T : Type}

/-- The simplicial set of chains of a relation `r` on `T`: an `n`-simplex is a family
`t₀, …, tₙ` with `r tᵢ tⱼ` whenever `i ≤ j`, and a simplicial operator reindexes the family. For
a partial order this is its nerve; for the relation that always holds it is the nerve of the
groupoid with objects `T` and exactly one morphism between any two of them. -/
def relNerve (r : T → T → Prop) : SSet.{0} where
  obj n := {f : Fin (n.unop.len + 1) → T // ∀ i j, i ≤ j → r (f i) (f j)}
  map φ := TypeCat.ofHom fun f =>
    ⟨f.1 ∘ φ.unop.toOrderHom, fun _ _ hij => f.2 _ _ (φ.unop.toOrderHom.monotone hij)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The `i`th member of a chain is the vertex of the simplex at `i`. -/
theorem relNerve_map_const (r : T → T → Prop) (n : SimplexCategory)
    (z : (relNerve r).obj (op n)) (i : Fin (n.len + 1)) :
    ((relNerve r).map (SimplexCategory.const ⦋0⦌ n i).op z).1 0 = z.1 i :=
  rfl

/-- A map into the simplicial set of chains is determined by its values on vertices. -/
theorem relNerve_hom_ext {r : T → T → Prop} {Y : SSet.{0}} {φ ψ : Y ⟶ relNerve r}
    (h : ∀ y : Y _⦋0⦌, φ.app _ y = ψ.app _ y) : φ = ψ := by
  have key : ∀ (χ : Y ⟶ relNerve r) (n : SimplexCategoryᵒᵖ) (y : Y.obj n)
      (i : Fin (n.unop.len + 1)),
      (χ.app n y).1 i =
        (χ.app (op ⦋0⦌) (Y.map (SimplexCategory.const ⦋0⦌ n.unop i).op y)).1 0 := fun χ n y i =>
    (congrArg (fun z : (relNerve r).obj (op ⦋0⦌) => z.1 0)
      (NatTrans.naturality_apply χ (SimplexCategory.const ⦋0⦌ n.unop i).op y)).symm
  ext n y
  exact Subtype.ext (funext fun i => (key φ n y i).trans ((congrArg (fun z :
    (relNerve r).obj (op ⦋0⦌) => z.1 0) (h _)).trans (key ψ n y i).symm))

/-- The value of a restricted chain: along the subinterval `[l] ⟶ [n]` starting at `j`, the
`i`th member is the `(i + j)`th member of the chain. -/
theorem relNerve_map_subinterval (r : T → T → Prop) {n : ℕ} (j l : ℕ) (hjl : j + l ≤ n)
    (z : (relNerve r) _⦋n⦌) (i : Fin (l + 1)) :
    ((relNerve r).map (SimplexCategory.subinterval j l hjl).op z).1 i =
      z.1 (⟨i.1 + j, by omega⟩ : Fin (n + 1)) :=
  rfl

/-- Chains of a transitive relation compose uniquely: a chain of length `a` and a chain of
length `b`, the last member of the first being the first member of the second, are the two ends
of exactly one chain of length `a + b`. -/
theorem relNerve_existsUnique_filler {r : T → T → Prop}
    (htrans : ∀ x y z, r x y → r y z → r x z) (a b : ℕ)
    (p : (relNerve r) _⦋a⦌) (q : (relNerve r) _⦋b⦌)
    (hpq : (relNerve r).map (SimplexCategory.const ⦋0⦌ ⦋a⦌ (Fin.last a)).op p =
      (relNerve r).map (SimplexCategory.const ⦋0⦌ ⦋b⦌ 0).op q) :
    ∃! z : (relNerve r) _⦋a + b⦌,
      (relNerve r).map (SimplexCategory.subinterval 0 a (by omega)).op z = p ∧
        (relNerve r).map (SimplexCategory.subinterval a b le_rfl).op z = q := by
  let pf : Fin (a + 1) → T := p.1
  let qf : Fin (b + 1) → T := q.1
  have hp : ∀ i j : Fin (a + 1), i ≤ j → r (pf i) (pf j) := p.2
  have hq : ∀ i j : Fin (b + 1), i ≤ j → r (qf i) (qf j) := q.2
  have h0 : pf (Fin.last a) = qf 0 :=
    congrArg (fun z : (relNerve r) _⦋0⦌ => z.1 0) hpq
  let g : Fin (a + b + 1) → T := fun i =>
    if h : (i : ℕ) ≤ a then pf ⟨i, by omega⟩ else qf ⟨i - a, by omega⟩
  have hg : ∀ i j : Fin (a + b + 1), i ≤ j → r (g i) (g j) := by
    intro i j hij
    have hij' : (i : ℕ) ≤ j := hij
    by_cases hj : (j : ℕ) ≤ a
    · have hi : (i : ℕ) ≤ a := hij'.trans hj
      simp only [g, dif_pos hi, dif_pos hj]
      exact hp _ _ hij'
    · by_cases hi : (i : ℕ) ≤ a
      · simp only [g, dif_pos hi, dif_neg hj]
        refine htrans _ _ _ (hp ⟨i, by omega⟩ (Fin.last a) (Fin.le_last _)) ?_
        rw [h0]
        exact hq 0 _ (Fin.zero_le _)
      · simp only [g, dif_neg hi, dif_neg hj]
        exact hq _ _ (show (i : ℕ) - a ≤ (j : ℕ) - a by omega)
  refine ⟨⟨g, hg⟩, ⟨Subtype.ext (funext fun (i : Fin (a + 1)) => ?_),
    Subtype.ext (funext fun (i : Fin (b + 1)) => ?_)⟩,
    fun z' hz' => Subtype.ext (funext fun (i : Fin (a + b + 1)) => ?_)⟩
  · change g ⟨i.1 + 0, by omega⟩ = pf i
    have hi : ((⟨i.1 + 0, by omega⟩ : Fin (a + b + 1)) : ℕ) ≤ a := by
      simp only [add_zero]; omega
    simp only [g, dif_pos hi]
    rfl
  · change g ⟨i.1 + a, by omega⟩ = qf i
    by_cases hi : (i : ℕ) = 0
    · have hi' : ((⟨i.1 + a, by omega⟩ : Fin (a + b + 1)) : ℕ) ≤ a := by
        simp only [hi, zero_add, le_refl]
      simp only [g, dif_pos hi']
      have e1 : (⟨i.1 + a, by omega⟩ : Fin (a + 1)) = Fin.last a := Fin.ext (by simp [hi])
      have e2 : i = 0 := Fin.ext hi
      rw [e1, h0, e2]
    · have hi' : ¬ ((⟨i.1 + a, by omega⟩ : Fin (a + b + 1)) : ℕ) ≤ a := by
        simp only [not_le]; omega
      simp only [g, dif_neg hi']
      exact congrArg qf (Fin.ext (by simp))
  · let zf : Fin (a + b + 1) → T := z'.1
    change zf i = g i
    by_cases hi : (i : ℕ) ≤ a
    · simp only [g, dif_pos hi]
      have e := congrArg (fun w : (relNerve r) _⦋a⦌ => w.1 (⟨i, by omega⟩ : Fin (a + 1)))
        hz'.1
      change zf ⟨i.1 + 0, by omega⟩ = pf ⟨i, by omega⟩ at e
      rw [← e]
      exact congrArg zf (Fin.ext (by simp))
    · simp only [g, dif_neg hi]
      have e := congrArg (fun w : (relNerve r) _⦋b⦌ => w.1 (⟨i - a, by omega⟩ : Fin (b + 1)))
        hz'.2
      change zf ⟨i.1 - a + a, by omega⟩ = qf ⟨i - a, by omega⟩ at e
      rw [← e]
      exact congrArg zf (Fin.ext (by simp; omega))

/-- The value of a constant map on a vertex. -/
theorem const_app_vertex {Y X : SSet.{0}} (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (SSet.const x : Y ⟶ X).app (op ⦋0⦌) y = x := by
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op x = x
  have e : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by
    ext i
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  rw [e, op_id, X.map_id]
  rfl

/-- Every vertex of the nerve of the walking isomorphism is one of its two vertices. -/
theorem coherentIso_vertex (y : SSet.coherentIso.{0} _⦋0⦌) :
    y = SSet.coherentIso.x₀ ∨ y = SSet.coherentIso.x₁ := by
  have hw : ∀ w : WalkingIso.{0}, w = WalkingIso.zero ∨ w = WalkingIso.one := by
    intro w
    induction w
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hw ((show ComposableArrows WalkingIso.{0} 0 from y).obj 0) with h | h
  · exact Or.inl (ComposableArrows.ext₀ h)
  · exact Or.inr (ComposableArrows.ext₀ h)

/-- A map from the nerve of the walking isomorphism to the simplicial set of chains of an
antisymmetric relation takes the same value on the two vertices: the two edges between them
give `r s t` and `r t s`. -/
theorem app_coherentIso_x₁ {r : T → T → Prop} (hanti : ∀ x y, r x y → r y x → x = y)
    (f : SSet.coherentIso.{0} ⟶ relNerve r) :
    f.app _ SSet.coherentIso.x₁ = f.app _ SSet.coherentIso.x₀ := by
  have src : ∀ e : SSet.coherentIso.{0} _⦋1⦌,
      (f.app _ (SSet.coherentIso.map (SimplexCategory.δ (1 : Fin 2)).op e)).1 0 =
        ((f.app _ e).1 : Fin 2 → T) 0 := fun e =>
    congrArg (fun z : (relNerve r) _⦋0⦌ => z.1 0)
      (NatTrans.naturality_apply f (SimplexCategory.δ (1 : Fin 2)).op e)
  have tgt : ∀ e : SSet.coherentIso.{0} _⦋1⦌,
      (f.app _ (SSet.coherentIso.map (SimplexCategory.δ (0 : Fin 2)).op e)).1 0 =
        ((f.app _ e).1 : Fin 2 → T) 1 := fun e =>
    congrArg (fun z : (relNerve r) _⦋0⦌ => z.1 0)
      (NatTrans.naturality_apply f (SimplexCategory.δ (0 : Fin 2)).op e)
  have h01 : r ((f.app _ SSet.coherentIso.x₀).1 0) ((f.app _ SSet.coherentIso.x₁).1 0) := by
    have e1 := src SSet.coherentIso.hom.edge
    have e2 := tgt SSet.coherentIso.hom.edge
    rw [show SSet.coherentIso.map (SimplexCategory.δ (1 : Fin 2)).op SSet.coherentIso.hom.edge =
      SSet.coherentIso.x₀ from SSet.coherentIso.hom.src_eq] at e1
    rw [show SSet.coherentIso.map (SimplexCategory.δ (0 : Fin 2)).op SSet.coherentIso.hom.edge =
      SSet.coherentIso.x₁ from SSet.coherentIso.hom.tgt_eq] at e2
    rw [e1, e2]
    exact (f.app _ SSet.coherentIso.hom.edge).2 0 1 (by decide)
  have h10 : r ((f.app _ SSet.coherentIso.x₁).1 0) ((f.app _ SSet.coherentIso.x₀).1 0) := by
    have e1 := src SSet.coherentIso.inv.edge
    have e2 := tgt SSet.coherentIso.inv.edge
    rw [show SSet.coherentIso.map (SimplexCategory.δ (1 : Fin 2)).op SSet.coherentIso.inv.edge =
      SSet.coherentIso.x₁ from SSet.coherentIso.inv.src_eq] at e1
    rw [show SSet.coherentIso.map (SimplexCategory.δ (0 : Fin 2)).op SSet.coherentIso.inv.edge =
      SSet.coherentIso.x₀ from SSet.coherentIso.inv.tgt_eq] at e2
    rw [e1, e2]
    exact (f.app _ SSet.coherentIso.inv.edge).2 0 1 (by decide)
  refine Subtype.ext (funext fun (i : Fin 1) => ?_)
  have hi : i = 0 := Subsingleton.elim _ _
  rw [hi]
  exact hanti _ _ h10 h01

/-- Every map from the nerve of the walking isomorphism to the simplicial set of chains of an
antisymmetric relation factors through the point, in exactly one way. -/
theorem bijective_from_coherentIso_comp_relNerve {r : T → T → Prop}
    (hanti : ∀ x y, r x y → r y x → x = y) :
    Function.Bijective fun v : Δ[0] ⟶ relNerve r =>
      SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v := by
  have hv : ∀ v : Δ[0] ⟶ relNerve r, v = SSet.const (SSet.yonedaEquiv v) := fun v => by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  constructor
  · intro v v' h
    rw [hv v, hv v'] at h ⊢
    have e := congrArg (fun φ : SSet.coherentIso ⟶ relNerve r =>
      φ.app (op ⦋0⦌) SSet.coherentIso.x₀) h
    simp only [SSet.comp_const, const_app_vertex] at e
    rw [e]
  · intro f
    refine ⟨SSet.const (f.app _ SSet.coherentIso.x₀), ?_⟩
    change SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫
      SSet.const (f.app _ SSet.coherentIso.x₀) = f
    rw [SSet.comp_const]
    refine relNerve_hom_ext fun y => ?_
    rw [const_app_vertex]
    rcases coherentIso_vertex y with rfl | rfl
    · rfl
    · exact (app_coherentIso_x₁ hanti f).symm

/-- The map from the nerve of the walking isomorphism to the simplicial set of chains of the
relation on the truth values that always holds, sending a chain of objects to the chain of
their names. -/
def coherentIsoToChains : SSet.coherentIso.{0} ⟶ relNerve (fun _ _ : Bool => True) where
  app n := TypeCat.ofHom fun F =>
    ⟨fun i => WalkingIso.equivBool ((show ComposableArrows WalkingIso.{0} n.unop.len from F).obj i),
      fun _ _ _ => trivial⟩
  naturality _ _ _ := rfl

/-- The map from the nerve of the walking isomorphism to the chains of truth values does not
factor through the point: it separates the two vertices. -/
theorem from_coherentIso_comp_ne_coherentIsoToChains
    (v : Δ[0] ⟶ relNerve (fun _ _ : Bool => True)) :
    SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v ≠ coherentIsoToChains := by
  intro hv'
  have e : v = SSet.const (SSet.yonedaEquiv v) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [e, SSet.comp_const] at hv'
  have h0 := congrArg (fun φ : SSet.coherentIso ⟶ relNerve (fun _ _ : Bool => True) =>
    (φ.app (op ⦋0⦌) SSet.coherentIso.x₀).1 0) hv'
  have h1 := congrArg (fun φ : SSet.coherentIso ⟶ relNerve (fun _ _ : Bool => True) =>
    (φ.app (op ⦋0⦌) SSet.coherentIso.x₁).1 0) hv'
  simp only [const_app_vertex] at h0 h1
  exact Bool.false_ne_true (h0.symm.trans h1)

/-- The nerve of the walking isomorphism has a map to the simplicial set of chains of the
relation on the truth values that always holds which does not factor through the point: it
separates the two vertices. -/
theorem not_bijective_from_coherentIso_comp_relNerve_top :
    ¬ Function.Bijective fun v : Δ[0] ⟶ relNerve (fun _ _ : Bool => True) =>
      SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso ≫ v := fun h =>
  (h.2 coherentIsoToChains).elim fun v hv => from_coherentIso_comp_ne_coherentIsoToChains v hv

/-- Made levelwise discrete Δ-spaces, the map from the nerve of the walking isomorphism to the
chains of truth values still does not factor through the point `Y_[0]`. -/
theorem whiskerRight_from_coherentIso_comp_ne
    (ψ : (Δ[0] : SSet.{0}) ⋙ Functor.const SimplexCategoryᵒᵖ ⟶
      relNerve (fun _ _ : Bool => True) ⋙ Functor.const SimplexCategoryᵒᵖ) :
    Functor.whiskerRight (SSet.stdSimplex.isTerminalObj₀.from SSet.coherentIso)
        (Functor.const SimplexCategoryᵒᵖ) ≫ ψ ≠
      Functor.whiskerRight coherentIsoToChains (Functor.const SimplexCategoryᵒᵖ) := fun h =>
  from_coherentIso_comp_ne_coherentIsoToChains (discHomEquiv _ _ ψ)
    (congrArg (discHomEquiv SSet.coherentIso (relNerve fun _ _ : Bool => True)) h)

/-- The relation on `{0, 1, 2}` of the two steps `0 ≤ 1` and `1 ≤ 2`, without their composite:
`i` is related to `j` when `i ≤ j ≤ i + 1`. Its chains are the simplices of the union of the two
edges `0 → 1` and `1 → 2` of the triangle. -/
def stepRel (i j : Fin 3) : Prop := i ≤ j ∧ (j : ℕ) ≤ i + 1

/-- The step relation is antisymmetric. -/
theorem stepRel_antisymm (i j : Fin 3) (h : stepRel i j) (h' : stepRel j i) : i = j :=
  le_antisymm h.1 h'.1

/-- Chains of the step relation do not compose: the edges `0 → 1` and `1 → 2` are not the two
ends of any chain of length two. -/
theorem not_relNerve_stepRel_filler :
    ¬ ∀ (p q : (relNerve stepRel) _⦋1⦌),
      (relNerve stepRel).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ (Fin.last 1)).op p =
        (relNerve stepRel).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op q →
      ∃! z : (relNerve stepRel) _⦋1 + 1⦌,
        (relNerve stepRel).map (SimplexCategory.subinterval 0 1 (by omega)).op z = p ∧
          (relNerve stepRel).map (SimplexCategory.subinterval 1 1 le_rfl).op z = q := by
  intro h
  let p : (relNerve stepRel) _⦋1⦌ := ⟨(![0, 1] : Fin 2 → Fin 3), by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (constructor <;> decide)⟩
  let q : (relNerve stepRel) _⦋1⦌ := ⟨(![1, 2] : Fin 2 → Fin 3), by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | (constructor <;> decide)⟩
  obtain ⟨z, ⟨hz1, hz2⟩, -⟩ := h p q (Subtype.ext (funext fun (i : Fin 1) => rfl))
  have e0 := congrArg (fun w : (relNerve stepRel) _⦋1⦌ => w.1 (0 : Fin 2)) hz1
  have e2 := congrArg (fun w : (relNerve stepRel) _⦋1⦌ => w.1 (1 : Fin 2)) hz2
  change z.1 (⟨0 + 0, by omega⟩ : Fin 3) = 0 at e0
  change z.1 (⟨1 + 1, by omega⟩ : Fin 3) = 2 at e2
  have hz := z.2 (⟨0 + 0, by omega⟩ : Fin 3) (⟨1 + 1, by omega⟩ : Fin 3)
    (show (0 + 0 : ℕ) ≤ 1 + 1 by omega)
  rw [e0, e2] at hz
  exact absurd hz.2 (by decide)

/-- The walking arrow, the nerve of `{0 ≤ 1}`, has a map from the `1`-simplex which does not
factor through the point: its nondegenerate edge. -/
theorem not_bijective_from_stdSimplex_one_comp_relNerve_le :
    ¬ Function.Bijective fun v : Δ[0] ⟶ relNerve (fun i j : Fin 2 => i ≤ j) =>
      SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ v := by
  intro h
  let e : (relNerve (fun i j : Fin 2 => i ≤ j)) _⦋1⦌ := ⟨(id : Fin 2 → Fin 2), fun _ _ hij => hij⟩
  obtain ⟨v, hv⟩ := h.2 (SSet.yonedaEquiv.symm e)
  have hv' : SSet.stdSimplex.isTerminalObj₀.from Δ[1] ≫ v = SSet.yonedaEquiv.symm e := hv
  have ev : v = SSet.const (SSet.yonedaEquiv v) := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [ev, SSet.comp_const] at hv'
  have key : ∀ i : Fin 2, (SSet.yonedaEquiv v).1 0 = i := fun i => by
    have hi := congrArg (fun φ : Δ[1] ⟶ relNerve (fun i j : Fin 2 => i ≤ j) =>
      (φ.app (op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌ i))).1 0) hv'
    simp only [const_app_vertex] at hi
    rw [hi]
    rfl
  exact absurd ((key 0).symm.trans (key 1)) (by decide)

end RelNerve

end CategoryTheory.DiscretePresheaf
