import Canon.Models.FurtherTheory.SetHomology.PieceEdges

/-!
# Labelled cubes in framed manifolds

An algebra over the little cubes in sets labels the cubes of an embedding in a family of framed
manifolds.  A map of algebras to a functor of framed manifolds turns these into elements of its
values.

## Main definitions and results

* `FurtherTheory.SetHomology.Labelled`: the labelled cubes.
* `FurtherTheory.SetHomology.exists_merge`: labelled cubes in the members of a family come from
  labelled cubes in the family.
-/

open CategoryTheory SSet Simplicial Opposite
open InfinityCat FactorizationHomology ChainFactorization.TruthValueTheories

noncomputable section

namespace FurtherTheory.SetHomology

variable {n : ℕ}

/-- The family of `N` single cubes. -/
abbrev ones (n N : ℕ) : RectFam.{1} n := RectFam.cubes fun _ : Fin N => 1

/-- Single cubes in the members of a family of framed manifolds with labels in an algebra. -/
structure Labelled (A : Family (cubeFamilies.proj.{1} n)) (y : (FrOp.{1} n) _⦋0⦌) where
  /-- The number of cubes. -/
  number : ℕ
  /-- The embedding of the cubes. -/
  edge : Edge (FrOp.vertex (ones n number).1) y
  /-- The labels. -/
  label : ∀ w, A.mem (cubesVertex fun _ : Fin number => 1) w

/-- A map from an algebra to a functor of framed manifolds. -/
structure Probe (A : Family (cubeFamilies.proj.{1} n)) where
  /-- The functor. -/
  target : Family (FrOp.proj.{1} n)
  /-- It is symmetric monoidal. -/
  isStrong : target.IsStrong
  /-- The map. -/
  hom : A.Hom (target.restrict (cubeFamilies.{1} n).ι)

variable {A : Family (cubeFamilies.proj.{1} n)} {y : (FrOp.{1} n) _⦋0⦌}

/-- The elements given by labelled cubes. -/
def Labelled.value (d : Labelled A y) (i : Fin (size (FrOp.proj n) y)) (P : Probe A) :
    P.target.mem y i :=
  P.target.act d.edge i fun w _ => P.hom.app (cubesVertex fun _ : Fin d.number => 1) w (d.label w)

theorem inclCubes_eq_id {I : Type} (e : (Σ _ : I, Fin 1) ≃ Fin 1) (i : I) :
    Emb1.inclCubes (n := n) e i = Emb1.id (Sum.inl 1) :=
  Emb1.ext (ContinuousMap.ext fun _ => Prod.ext (Subsingleton.elim (α := Fin 1) _ _) rfl) rfl

theorem slot_comp_id {Y Z : FrFam.{1} n} (g : Y ⟶ Z) (j : Fin Y.card) :
    FrFam.Slot.comp g.1 (Sum.inr ⟨j, Emb1.id _⟩ : FrFam.Slot (Y.piece j) Y) = g.1 j := by
  rcases h : g.1 j with u | ⟨k, ε⟩
  · exact FrFam.Slot.comp_inr_inl g.1 j _ h
  · rw [FrFam.Slot.comp_inr_inr g.1 j _ h, Emb1.comp_id]

theorem exists_merge (hA : A.IsStrong) (Y : FrFam.{1} n)
    (d : Fin Y.card → Labelled A (FrOp.vertex Y)) :
    ∃ D : Labelled A (FrOp.vertex Y), ∀ i : Fin Y.card, D.value i = (d i).value i := by
  classical
  let N : Fin Y.card → ℕ := fun i => (d i).number
  choose g hg using fun i => exists_eq_pieceEdge (d i).edge
  let e : Fin (∑ i, N i) ≃ Σ i, Fin (N i) := finSigmaFinEquiv.symm
  let α : ∀ i, Fin (∑ i, N i) → Option (Fin (N i)) := fun i w =>
    if h : (e w).1 = i then some (h ▸ (e w).2) else none
  have hα : ∀ i w y, α i w = some y ↔ e w = ⟨i, y⟩ := by
    intro i w y
    simp only [α]
    generalize e w = s
    obtain ⟨i', y'⟩ := s
    by_cases h : i' = i
    · subst h
      simp
    · simp [h]
  have u : ∀ i y, (Σ _ : {w // α i w = some y}, Fin 1) ≃ Fin 1 := fun i y =>
    Fintype.equivFinOfCardEq (Fintype.card_eq_one_iff.2
      ⟨⟨⟨e.symm ⟨i, y⟩, (hα _ _ _).2 (e.apply_symm_apply _)⟩, 0⟩, fun ⟨⟨w, hw⟩, z⟩ => by
        obtain rfl := e.eq_symm_apply.2 ((hα _ _ _).1 hw)
        obtain rfl := Subsingleton.elim z 0
        rfl⟩)
  let π : ∀ i, ones n (∑ i, N i) ⟶ ones n (N i) := fun i => RectFam.unionHom (u i)
  have hπ : ∀ i w y, α i w = some y → (π i).1.1 w = Sum.inr ⟨y, Emb1.id _⟩ := fun i w y h =>
    (RectFam.unionSlot_of_some.{1} (n := n) (k := fun _ => 1) (N := fun _ => 1) (u i) h).trans
      (congrArg (fun ε => (Sum.inr ⟨y, ε⟩ : FrFam.Slot (Sum.inl 1) (ones n (N i)).1))
        (inclCubes_eq_id (u i y) ⟨w, h⟩))
  have hidx : ∀ i, FrFam.Hom.index (π i).1 = α i := fun i =>
    RectFam.index_unionHom.{1} (n := n) (k := fun _ => 1) (N := fun _ => 1) (u i)
  obtain ⟨a, ha⟩ := hA.exists_act_eq (fun i => cubeEdge (π i))
    (fun i => RectFam.isCoCartesianEdge_unionHom.{1} (k := fun _ => 1) (N := fun _ => 1) (u i))
    (fun w => ⟨(e w).1, (e w).2, by
      rw [idx_cubeEdge, hidx]
      exact (hα _ _ _).2 rfl⟩) (fun w i i' y y' h h' => by
      rw [idx_cubeEdge, hidx] at h h'
      exact congrArg Sigma.fst (((hα _ _ _).1 h).symm.trans ((hα _ _ _).1 h')))
    fun i => (d i).label
  let F : (Σ i, Fin (N i)) → FrFam.Slot (Sum.inl 1 : Piece n) Y := fun s =>
    if ((g s.1).1 s.2).index = some s.1 then (g s.1).1 s.2 else Sum.inl PUnit.unit
  have hF : ∀ s j ε, F s = Sum.inr ⟨j, ε⟩ → ∃ y, s = ⟨j, y⟩ ∧ (g j).1 y = Sum.inr ⟨j, ε⟩ := by
    rintro ⟨i, y⟩ j ε h
    by_cases hi : ((g i).1 y).index = some i
    · have h' : (g i).1 y = Sum.inr ⟨j, ε⟩ := (if_pos hi).symm.trans h
      obtain rfl : j = i := Option.some.inj ((congrArg FrFam.Slot.index h').symm.trans hi)
      exact ⟨y, rfl, h'⟩
    · exact (Sum.inl_ne_inr ((if_neg hi).symm.trans h)).elim
  let G : (ones n (∑ i, N i)).1 ⟶ Y := ⟨fun w => F (e w), fun w w' j ε ε' hne h h' => by
    obtain ⟨y, hy, hg⟩ := hF _ _ _ h
    obtain ⟨y', hy', hg'⟩ := hF _ _ _ h'
    refine (g j).2 y y' j ε ε' (fun hyy => hne (e.injective ?_)) hg hg'
    rw [hy, hy', hyy]⟩
  refine ⟨⟨∑ i, N i, pieceEdge G, a⟩, fun i => funext fun P => ?_⟩
  have h₁ := Family.IsStrong.act_eq P.isStrong (f := G) (f' := (π i).1 ≫ g i) i (fun w => ?_)
    fun w => P.hom.app (cubesVertex fun _ : Fin (∑ i, N i) => 1) w (a w)
  · refine h₁.trans ((P.target.act_comp_apply _ _ _ _).trans (Eq.trans ?_
      (Family.act_congr (F := P.target) (hg i) i _).symm))
    refine congrArg (P.target.act (pieceEdge (g i)) i) (funext₂ fun y _ => ?_)
    exact (P.hom.naturality (cubeEdge (π i)) y fun w _ => a w).symm.trans
      (congrArg (P.hom.app (cubesVertex fun _ : Fin (N i) => 1) y) (ha i y))
  · by_cases hw : (e w).1 = i
    · obtain ⟨y, hy⟩ : ∃ y, e w = ⟨i, y⟩ := ⟨hw ▸ (e w).2, by subst hw; rfl⟩
      have hc : ((π i).1 ≫ g i).1 w = (g i).1 y := by
        rw [FrFam.comp_val, hπ i w y ((hα _ _ _).2 hy)]
        exact slot_comp_id _ _
      have hG : G.1 w = F ⟨i, y⟩ := congrArg F hy
      by_cases hi : ((g i).1 y).index = some i
      · exact .inl (hG.trans ((if_pos hi).trans hc.symm))
      · refine .inr ⟨fun h => Option.some_ne_none i ?_, fun h => hi ?_⟩
        · exact h.symm.trans (congrArg FrFam.Slot.index (hG.trans (if_neg hi)))
        · exact (congrArg FrFam.Slot.index hc).symm.trans h
    · refine .inr ⟨fun h => ?_, fun h => ?_⟩
      · obtain ⟨ε, hε⟩ := FrFam.Hom.exists_slot G h
        obtain ⟨y, hy, -⟩ := hF _ _ _ hε
        exact hw (congrArg Sigma.fst hy)
      · obtain ⟨y, hy, -⟩ := Option.bind_eq_some_iff.1
          ((FrFam.Slot.index_comp (g i).1 ((π i).1.1 w)).symm.trans h)
        exact hw (congrArg Sigma.fst ((hα i w y).1 ((congrFun (hidx i) w).symm.trans hy)))

/-- Elements of an algebra are labelled cubes. -/
theorem exists_split (hA : A.IsStrong) {m : ℕ} (k : Fin m → ℕ)
    (z : ∀ i, A.mem (cubesVertex (n := n) k) i) :
    ∃ D : Labelled A (cubesVertex (n := n) k).1, ∀ i : Fin m,
      D.value i = fun P => P.hom.app (cubesVertex k) i (z i) := by
  let e : Fin (∑ i, k i) ≃ Σ i, Fin (k i) := finSigmaFinEquiv.symm
  let α : Fin (∑ i, k i) → Option (Fin m) := fun w => some (e w).1
  let u : ∀ i, (Σ _ : {w // α w = some i}, Fin 1) ≃ Fin (k i) := fun i =>
    (Equiv.ofBijective (fun c => (⟨⟨e.symm ⟨i, c⟩, by simp [α]⟩, 0⟩ :
        Σ _ : {w // α w = some i}, Fin 1))
      ⟨fun c c' h => eq_of_heq (Sigma.mk.inj (e.symm.injective (congrArg (fun q => q.1.1) h))).2,
        fun ⟨⟨w, hw⟩, z⟩ => by
          obtain ⟨⟨i', c⟩, rfl⟩ := e.symm.surjective w
          obtain rfl : i' = i := by simpa [α] using hw
          obtain rfl := Subsingleton.elim z 0
          exact ⟨c, rfl⟩⟩).symm
  let f : ones n (∑ i, k i) ⟶ RectFam.cubes k := RectFam.unionHom u
  have hidx : FrFam.Hom.index f.1 = α :=
    RectFam.index_unionHom.{1} (n := n) (k := fun _ => 1) (N := k) u
  obtain ⟨a, ha⟩ := hA.exists_act_eq (fun _ : Unit => cubeEdge f)
    (fun _ => RectFam.isCoCartesianEdge_unionHom.{1} (k := fun _ => 1) (N := k) u)
    (fun w => ⟨(), (e w).1, (idx_cubeEdge f ▸ congrFun hidx w :)⟩) (fun _ _ _ _ _ _ _ => rfl)
    fun _ => z
  exact ⟨⟨_, pieceEdge f.1, a⟩, fun i => funext fun P =>
    (P.hom.naturality (cubeEdge f) i fun w _ => a w).symm.trans
      (congrArg (P.hom.app (cubesVertex k) i) (ha () i))⟩

end FurtherTheory.SetHomology
