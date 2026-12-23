import Canon.Other.Proofs.HigherCategory.EnAlgebra.EnMonoidal
import Canon.Other.Proofs.HigherCategory.Morita.Composite
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.EquivalentMaps

/-!
# Tensor products of maps into an `E_n`-monoidal quasicategory

Maps `A ⟶ C` indexed by the cells of a box lift to a map into the value at the box; pushed along
the map onto its end points this is their tensor product, unique up to equivalence. Cutting a box
in one direction makes it the binary product of the tensor products of the two halves.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

namespace Canon

namespace MultiSimplex

variable {n : ℕ}

/-- The box with `a i` cells in the direction `i`. -/
abbrev box (a : Fin n → ℕ) : MultiSimplex n := fun i ↦ ⦋a i⦌

/-- Maps of boxes agree when they agree on every vertex. -/
theorem box_hom_ext {a : Fin n → ℕ} {k : MultiSimplex n} {f g : k ⟶ box a}
    (h : ∀ i x, ((f i).toOrderHom x : ℕ) = (g i).toOrderHom x) : f = g :=
  funext fun i ↦ SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun x ↦ Fin.ext (h i x)))

/-- A map of boxes given by its values on vertices. -/
def boxMap {a b : Fin n → ℕ} (φ : Fin n → ℕ → ℕ) (hφ : ∀ i, Monotone (φ i))
    (hb : ∀ i, φ i (a i) ≤ b i) : box a ⟶ box b :=
  fun i ↦ SimplexCategory.mkHom
    ⟨fun x ↦ ⟨φ i x, Nat.lt_succ_of_le ((hφ i (Nat.le_of_lt_succ x.2)).trans (hb i))⟩,
      fun _ _ h ↦ hφ i h⟩

theorem cellMap_apply {k : MultiSimplex n} (c : Cell k) (i : Fin n)
    (x : Fin ((one n i).len + 1)) :
    (((cellMap c) i).toOrderHom x : ℕ) = c i + x := by
  obtain ⟨_ | _ | x, hx⟩ := x
  · rfl
  · rfl
  · simp at hx

theorem endsMap_apply (k : MultiSimplex n) (i : Fin n) (x : Fin ((one n i).len + 1)) :
    (((endsMap k) i).toOrderHom x : ℕ) = x * (k i).len := by
  obtain ⟨_ | _ | x, hx⟩ := x
  · simp [endsMap]; rfl
  · simp [endsMap]; rfl
  · simp at hx

/-- Two cells in the direction `i`. -/
abbrev twoIn (i : Fin n) : Fin n → ℕ := Function.update (fun _ ↦ 1) i 2

end MultiSimplex

namespace EnMonoidalQuasicategory

open MultiSimplex SSet

variable {n : ℕ} (C : EnMonoidalQuasicategory.{u} n) {A A' : SSet.{u}}

/-- `g` is the tensor product over the box `a` of the maps `f c` at its cells. -/
def IsTensor (a : Fin n → ℕ) (f : (Fin n → ℕ) → (A ⟶ C.underlying))
    (g : A ⟶ C.underlying) : Prop :=
  ∃ Φ : A ⟶ C.diagram.obj (op (box a)),
    (∀ c : Cell (box a),
      AreEquivalentMaps (Φ ≫ C.diagram.map (cellMap c).op) (f fun i ↦ c i)) ∧
    AreEquivalentMaps (Φ ≫ C.diagram.map (endsMap (box a)).op) g

/-- `g` is the tensor product in the direction `i` of `x` and `y`. -/
def IsBinaryTensor (i : Fin n) (x y g : A ⟶ C.underlying) : Prop :=
  C.IsTensor (twoIn i) (fun c ↦ if c i = 0 then x else y) g

variable {C}

/-- Maps into the value at a multi-simplex are equivalent if their components at cells are. -/
theorem areEquivalentMaps_of_cells {k : MultiSimplex n} {Φ Ψ : A ⟶ C.diagram.obj (op k)}
    (h : ∀ c, AreEquivalentMaps (Φ ≫ C.diagram.map (cellMap c).op)
      (Ψ ≫ C.diagram.map (cellMap c).op)) : AreEquivalentMaps Φ Ψ :=
  AreEquivalentMaps.of_postcomp (C.segal k) (AreEquivalentMaps.pi fun c ↦ by
    simpa only [Category.assoc, Pi.lift_π] using h c)

/-- Maps indexed by the cells lift to the value at the multi-simplex up to equivalence. -/
theorem exists_lift_cells {k : MultiSimplex n} (f : Cell k → (A ⟶ C.underlying)) :
    ∃ Φ : A ⟶ C.diagram.obj (op k),
      ∀ c, AreEquivalentMaps (Φ ≫ C.diagram.map (cellMap c).op) (f c) := by
  obtain ⟨Φ, hΦ⟩ := (C.segal k).exists_areEquivalentMaps (Pi.lift f)
  exact ⟨Φ, fun c ↦ by simpa using hΦ.postcomp (Pi.π _ c)⟩

namespace IsTensor

variable {a : Fin n → ℕ} {f f' : (Fin n → ℕ) → (A ⟶ C.underlying)} {g g' : A ⟶ C.underlying}

variable (a f) in
/-- Tensor products exist. -/
theorem exists_tensor : ∃ g, C.IsTensor a f g := by
  obtain ⟨Φ, hΦ⟩ := exists_lift_cells (C := C) (k := box a) fun c ↦ f fun i ↦ c i
  exact ⟨_, Φ, hΦ, .refl _⟩

/-- Tensor products depend only on the classes of the factors. -/
theorem congr (h : C.IsTensor a f g)
    (hf : ∀ c, (∀ i, c i < a i) → AreEquivalentMaps (f c) (f' c))
    (hg : AreEquivalentMaps g g') : C.IsTensor a f' g' :=
  let ⟨Φ, hΦ, hΦg⟩ := h
  ⟨Φ, fun c ↦ (hΦ c).trans (hf _ fun i ↦ (c i).2), hΦg.trans hg⟩

/-- Tensor products are unique up to equivalence. -/
theorem unique (h : C.IsTensor a f g) (h' : C.IsTensor a f g') : AreEquivalentMaps g g' := by
  obtain ⟨Φ, hΦ, hg⟩ := h
  obtain ⟨Ψ, hΨ, hg'⟩ := h'
  exact hg.symm.trans
    (((areEquivalentMaps_of_cells fun c ↦ (hΦ c).trans (hΨ c).symm).postcomp _).trans hg')

/-- Tensor products commute with maps into the source. -/
theorem precomp (h : C.IsTensor a f g) (p : A' ⟶ A) :
    C.IsTensor a (fun c ↦ p ≫ f c) (p ≫ g) :=
  let ⟨Φ, hΦ, hΦg⟩ := h
  ⟨p ≫ Φ, fun c ↦ by simpa using (hΦ c).precomp p, by simpa using hΦg.precomp p⟩

/-- The tensor product of one map is this map. -/
theorem one (h : C.IsTensor (fun _ ↦ 1) f g) : AreEquivalentMaps g (f fun _ ↦ 0) := by
  obtain ⟨Φ, hΦ, hg⟩ := h
  let c : Cell (box fun _ : Fin n ↦ 1) := fun _ ↦ ⟨0, Nat.one_pos⟩
  have e : cellMap c = endsMap (box fun _ : Fin n ↦ 1) := box_hom_ext fun i x ↦ by
    rw [cellMap_apply, endsMap_apply]; simp [c]
  exact hg.symm.trans (e ▸ hΦ c)

/-- The box in the direction `i` from `s` with length `m` in the box `a`. -/
def subBox (a : Fin n → ℕ) (i : Fin n) (s m : ℕ) (h : s + m ≤ a i) :
    box (Function.update a i m) ⟶ box a :=
  boxMap (fun l x ↦ if l = i then s + x else x)
    (fun l x y hxy ↦ by dsimp only; split_ifs <;> omega) fun l ↦ by
      by_cases e : l = i
      · subst e; simpa using h
      · simp [e]

/-- A part of a box cut off in one direction has as tensor product that of its cells. -/
theorem part {Φ : A ⟶ C.diagram.obj (op (box a))}
    (hΦ : ∀ c : Cell (box a),
      AreEquivalentMaps (Φ ≫ C.diagram.map (cellMap c).op) (f fun i ↦ c i))
    (i : Fin n) (s m : ℕ) (h : s + m ≤ a i) :
    C.IsTensor (Function.update a i m) (fun c ↦ f (Function.update c i (s + c i)))
      (Φ ≫ C.diagram.map (subBox a i s m h).op ≫
        C.diagram.map (endsMap (box (Function.update a i m))).op) := by
  refine ⟨Φ ≫ C.diagram.map (subBox a i s m h).op, fun c ↦ ?_, .of_eq (Category.assoc _ _ _)⟩
  let d : Cell (box a) := fun l ↦ ⟨if l = i then s + c l else c l, by
    show _ < a l
    have := (c l).2
    by_cases e : l = i
    · subst e; simp at this ⊢; omega
    · simpa [e] using this⟩
  have e : cellMap c ≫ subBox a i s m h = cellMap d := box_hom_ext fun l x ↦ by
    show ((subBox a i s m h l).toOrderHom ((cellMap c l).toOrderHom x) : ℕ) = _
    rw [cellMap_apply]
    show (if l = i then s + ((cellMap c l).toOrderHom x : ℕ) else
      ((cellMap c l).toOrderHom x : ℕ)) = _
    rw [cellMap_apply]
    simp only [d]
    split_ifs <;> omega
  rw [Category.assoc, ← C.diagram.map_comp, ← op_comp, e]
  refine (hΦ d).trans (.of_eq (congrArg f (funext fun l ↦ ?_)))
  by_cases e : l = i
  · subst e; simp [d]
  · simp [d, e]

/-- Cutting a box in the direction `i` gives the tensor product of those of the two parts. -/
theorem cut (h : C.IsTensor a f g) (i : Fin n) {p q : ℕ} (hpq : p + q = a i)
    {g₀ g₁ : A ⟶ C.underlying} (h₀ : C.IsTensor (Function.update a i p) f g₀)
    (h₁ : C.IsTensor (Function.update a i q) (fun c ↦ f (Function.update c i (p + c i))) g₁) :
    C.IsBinaryTensor i g₀ g₁ g := by
  obtain ⟨Φ, hΦ, hg⟩ := h
  let α : box (twoIn i) ⟶ box a := boxMap
    (fun l x ↦ if l = i then (if x = 0 then 0 else if x = 1 then p else p + q) else
      if x = 0 then 0 else a l)
    (fun l x y hxy ↦ by dsimp only; split_ifs <;> omega) fun l ↦ by
      by_cases e : l = i
      · subst e; simp [hpq]
      · simp [e]
  refine ⟨Φ ≫ C.diagram.map α.op, fun c ↦ ?_, ?_⟩
  · rw [Category.assoc, ← C.diagram.map_comp, ← op_comp]
    have hc : ∀ l, (c l : ℕ) < twoIn i l := fun l ↦ (c l).2
    have hp : 0 + p ≤ a i := by omega
    by_cases c0 : (c i : ℕ) = 0
    · have e : cellMap c ≫ α = endsMap (box (Function.update a i p)) ≫
          subBox a i 0 p hp := box_hom_ext fun l x ↦ by
        show ((α l).toOrderHom ((cellMap c l).toOrderHom x) : ℕ) =
          (subBox a i 0 p hp l).toOrderHom ((endsMap _ l).toOrderHom x)
        simp only [α, subBox, boxMap]
        show (if l = i then _ else _) = (if l = i then 0 + _ else _)
        rw [cellMap_apply, endsMap_apply]
        have := hc l
        have hx : (x : ℕ) < 2 := x.2
        by_cases e : l = i
        · subst e
          obtain hx | hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
          all_goals simp [c0, hx]
        · obtain hx | hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
          all_goals simp [e] at this ⊢
          all_goals simp [this, hx, Fin.ext_iff]
      rw [e, op_comp, C.diagram.map_comp]; simp only [c0, if_true]
      refine (part hΦ i 0 p hp).unique (h₀.congr (fun d hd ↦ .of_eq ?_) (.refl _))
      simp
    · have c1 : (c i : ℕ) = 1 := by have := hc i; simp at this; omega
      have e : cellMap c ≫ α = endsMap (box (Function.update a i q)) ≫
          subBox a i p q hpq.le := box_hom_ext fun l x ↦ by
        show ((α l).toOrderHom ((cellMap c l).toOrderHom x) : ℕ) =
          (subBox a i p q hpq.le l).toOrderHom ((endsMap _ l).toOrderHom x)
        simp only [α, subBox, boxMap]
        show (if l = i then _ else _) = (if l = i then p + _ else _)
        rw [cellMap_apply, endsMap_apply]
        have := hc l
        have hx : (x : ℕ) < 2 := x.2
        by_cases e : l = i
        · subst e
          obtain hx | hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
          all_goals simp [c1, hx]
        · obtain hx | hx : (x : ℕ) = 0 ∨ (x : ℕ) = 1 := by omega
          all_goals simp [e] at this ⊢
          all_goals simp [this, hx, Fin.ext_iff]
      rw [e, op_comp, C.diagram.map_comp]; simp only [c0, if_false]
      exact (part hΦ i p q hpq.le).unique h₁
  · rw [Category.assoc, ← C.diagram.map_comp, ← op_comp]
    have e : endsMap (box (twoIn i)) ≫ α = endsMap (box a) := endsMap_comp fun l ↦ by
      refine ⟨Fin.ext ?_, Fin.ext ?_⟩
      · simp [α, boxMap]
      · by_cases e : l = i
        · subst e; simp [α, boxMap, hpq]
        · simp [α, boxMap, e]
    rwa [e]

end IsTensor

end EnMonoidalQuasicategory

end Canon
