import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Fill
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Slices over a simplex

The simplices of a join of a simplicial set with `⦋n⦌` ending in a given simplex, whose vertices
on the left have a property, form a simplicial set. In a quasicategory its restriction to the
first vertex of the simplex is a trivial fibration.

## Main results

* `Canon.RelativeExtension.rlp_toFirst`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.RelativeExtension

open RelativeJoin

variable {X : SSet.{u}} {n : ℕ}

/-- The inclusion of a vertex. -/
abbrev vertexMap {a : SimplexCategory} (i : Fin (a.len + 1)) : ⦋0⦌ ⟶ a :=
  SimplexCategory.const ⦋0⦌ a i

theorem map_vertexMap {a b : SimplexCategory} (f : a ⟶ b) (σ : X.obj (op b))
    (i : Fin (a.len + 1)) :
    X.map (vertexMap i).op (X.map f.op σ) = X.map (vertexMap (f.toOrderHom i)).op σ := by
  rw [← X.map_comp_apply, ← op_comp]
  rfl

theorem map_op_map_op {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (σ : X.obj (op c)) :
    X.map f.op (X.map g.op σ) = X.map (f ≫ g).op σ :=
  (X.map_comp_apply g.op f.op σ).symm

/-- The slice over a simplex, with the vertices on the left having a property. -/
def overSimplex (P : X _⦋0⦌ → Prop) (ρ : X _⦋n⦌) : (joinShift n X).Subcomplex where
  obj a := {σ | X.map (rightIncl n a.unop).op σ = ρ ∧
    ∀ i : Fin (a.unop.len + 1), P (X.map (vertexMap (left (n := n) i)).op σ)}
  map {a b} g σ hσ := by
    refine ⟨?_, fun i ↦ ?_⟩
    · refine (map_op_map_op (rightIncl n b.unop) (joinMap n g.unop) _).trans ?_
      rw [rightIncl_comp]
      exact hσ.1
    · refine (congrArg P ((map_vertexMap (joinMap n g.unop) _ (left i)).trans ?_)).mpr
        (hσ.2 (g.unop.toOrderHom i))
      exact congrArg (fun z ↦ X.map (vertexMap z).op σ) (joinFun_left g.unop i)

/-- The join of the identity with a monotone map of the right part, on vertices. -/
def rightFun {k : ℕ} {a : SimplexCategory} (v : ⦋k⦌ ⟶ ⦋n⦌) (z : Fin (a.len + k + 1 + 1)) :
    Fin (a.len + n + 1 + 1) :=
  if h : (z : ℕ) < a.len + 1 then left ⟨z, h⟩
  else right (v.toOrderHom ⟨z - (a.len + 1), show _ < k + 1 by omega⟩)

theorem rightFun_left {k : ℕ} {a : SimplexCategory} (v : ⦋k⦌ ⟶ ⦋n⦌) (i : Fin (a.len + 1)) :
    rightFun v (left i) = left i :=
  dif_pos i.isLt

theorem rightFun_right {k : ℕ} {a : SimplexCategory} (v : ⦋k⦌ ⟶ ⦋n⦌) (j : Fin (k + 1)) :
    rightFun (a := a) v (right j) = right (v.toOrderHom j) := by
  rw [rightFun, dif_neg (by simp only [right]; omega)]
  exact congrArg (fun z ↦ right (v.toOrderHom z)) (Fin.ext (by simp [right]))

theorem monotone_rightFun {k : ℕ} {a : SimplexCategory} (v : ⦋k⦌ ⟶ ⦋n⦌) :
    Monotone (rightFun (a := a) v) := fun x y h ↦ by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := k) x <;>
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := a.len) (n := k) y
  · rw [rightFun_left, rightFun_left]
    exact left_le_left h
  · rw [rightFun_left, rightFun_right]
    exact left_le_right _ _
  · exact absurd (le_antisymm h (left_le_right _ _)) (left_ne_right _ _).symm
  · rw [rightFun_right, rightFun_right]
    refine right_le_right (v.toOrderHom.monotone ?_)
    rw [Fin.le_def] at h ⊢
    simp only [right] at h
    omega

/-- The join of the identity with a monotone map of the right part. -/
def rightMap {k : ℕ} (v : ⦋k⦌ ⟶ ⦋n⦌) (a : SimplexCategory) : joinObj k a ⟶ joinObj n a :=
  SimplexCategory.Hom.mk ⟨rightFun v, monotone_rightFun v⟩

theorem rightIncl_rightMap {k : ℕ} (v : ⦋k⦌ ⟶ ⦋n⦌) (a : SimplexCategory) :
    rightIncl k a ≫ rightMap v a = v ≫ rightIncl n a :=
  hom_ext fun i ↦ rightFun_right v i

theorem rightMap_joinMap {k : ℕ} (v : ⦋k⦌ ⟶ ⦋n⦌) {a b : SimplexCategory} (f : a ⟶ b) :
    rightMap v a ≫ joinMap n f = joinMap k f ≫ rightMap v b :=
  hom_ext fun z ↦ by
    show joinFun f (rightFun v z) = rightFun v (joinFun f z)
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := a.len) (n := k) z
    · rw [rightFun_left, joinFun_left, joinFun_left, rightFun_left]
    · rw [rightFun_right, joinFun_right, joinFun_right, rightFun_right]

variable (P : X _⦋0⦌ → Prop)

/-- Restriction of slices along a monotone map into the simplex. -/
def restrictRight {k : ℕ} (v : ⦋k⦌ ⟶ ⦋n⦌) {ρ : X _⦋n⦌} {ρ' : X _⦋k⦌}
    (hρ : X.map v.op ρ = ρ') :
    (overSimplex P ρ : SSet.{u}) ⟶ overSimplex P ρ' where
  app a := ↾fun σ ↦ ⟨X.map (rightMap v a.unop).op σ.1, by
    refine ⟨?_, fun i ↦ ?_⟩
    · refine (map_op_map_op (rightIncl k a.unop) (rightMap v a.unop) _).trans ?_
      rw [rightIncl_rightMap]
      refine (map_op_map_op v (rightIncl n a.unop) _).symm.trans ?_
      exact (congrArg (X.map v.op) σ.2.1).trans hρ
    · refine (congrArg P ((map_vertexMap (rightMap v a.unop) _ (left i)).trans ?_)).mpr (σ.2.2 i)
      exact congrArg (fun z ↦ X.map (vertexMap z).op σ.1) (rightFun_left v i)⟩
  naturality a b g := ConcreteCategory.hom_ext _ _ fun σ ↦ Subtype.ext (by
    refine (map_op_map_op (rightMap v b.unop) (joinMap n g.unop) σ.1).trans
      (Eq.trans ?_ (map_op_map_op (joinMap k g.unop) (rightMap v a.unop) σ.1).symm)
    rw [rightMap_joinMap])

/-- The first vertex of a simplex. -/
abbrev firstVertex (ρ : X _⦋n⦌) : X _⦋0⦌ := X.map (vertexMap (0 : Fin (n + 1))).op ρ

/-- Restriction of a slice to the first vertex of its simplex. -/
abbrev toFirst (ρ : X _⦋n⦌) :
    (overSimplex P ρ : SSet.{u}) ⟶ overSimplex P (firstVertex ρ) :=
  restrictRight P (vertexMap (0 : Fin (n + 1))) rfl

namespace FirstVertex

variable (m n : ℕ)

/-- The bottom vertices: those on the right after the first. -/
def IsBottom (z : Fin (m + n + 1 + 1)) : Prop := m + 1 < (z : ℕ)

/-- The first vertex on the right. -/
def IsMid (_ z : Fin (m + n + 1 + 1)) : Prop := (z : ℕ) = m + 1

/-- The chains on the left and the first vertex on the right. -/
def firstChains : (nerve (Fin (m + n + 1 + 1))).Subcomplex where
  obj k := {x | ∀ l : Fin (k.unop.len + 1), ((x : ComposableArrows _ k.unop.len).obj l : ℕ) ≤ m + 1}
  map g _ hx l := hx (g.unop.toOrderHom l)

/-- The chains on the right. -/
def rightChains : (nerve (Fin (m + n + 1 + 1))).Subcomplex where
  obj k := {x | ∀ l : Fin (k.unop.len + 1), m + 1 ≤ ((x : ComposableArrows _ k.unop.len).obj l : ℕ)}
  map g _ hx l := hx (g.unop.toOrderHom l)

/-- The chains missing a vertex on the left. -/
def missLeft (j : Fin (m + 1)) : (nerve (Fin (m + n + 1 + 1))).Subcomplex where
  obj k := {x | ∀ l : Fin (k.unop.len + 1), (x : ComposableArrows _ k.unop.len).obj l ≠ left j}
  map g _ hx l := hx (g.unop.toOrderHom l)

/-- The three kinds of parts. -/
def parts {ι : Type} (c : ι → Fin (m + 1)) :
    Fin 2 ⊕ ι → (nerve (Fin (m + n + 1 + 1))).Subcomplex
  | .inl 0 => firstChains m n
  | .inl 1 => rightChains m n
  | .inr i => missLeft m n (c i)

variable {m n}

theorem notMem_parts {ι : Type} {c : ι → Fin (m + 1)} {k : SimplexCategoryᵒᵖ}
    {x : (nerve (Fin (m + n + 1 + 1))).obj k} :
    x ∉ (⨆ i, parts m n c i : (nerve (Fin (m + n + 1 + 1))).Subcomplex).obj k ↔
      ∀ i, x ∉ (parts m n c i).obj k := by
  simp

theorem exists_bottom_notMid {ι : Type} {c : ι → Fin (m + 1)} {k : ℕ}
    {x : ComposableArrows (Fin (m + n + 1 + 1)) k}
    (hx : x ∉ (⨆ i, parts m n c i : (nerve (Fin (m + n + 1 + 1))).Subcomplex).obj (op ⦋k⦌)) :
    (∃ l, IsBottom m n (x.obj l)) ∧ ∃ l, (x.obj l : ℕ) < m + 1 := by
  have h := notMem_parts.1 hx
  obtain ⟨l, hl⟩ := not_forall.1 (h (.inl 0))
  obtain ⟨l', hl'⟩ := not_forall.1 (h (.inl 1))
  exact ⟨⟨l, not_le.1 hl⟩, l', not_le.1 hl'⟩

theorem data {ι : Type} (c : ι → Fin (m + 1)) :
    NerveInsertion.Data (IsBottom m n) (IsMid m n)
      (⨆ i, parts m n c i : (nerve (Fin (m + n + 1 + 1))).Subcomplex) where
  bot_of_hom {y z} f h := lt_of_lt_of_le h (Fin.le_def.1 (leOfHom f))
  not_bot {w z} h := by simp only [IsMid, IsBottom] at h ⊢; omega
  exists_reflection {y w} hw hy _ f := by
    have hy' : (y : ℕ) ≤ m + 1 := not_lt.1 hy
    have hw' : m + 1 < (w : ℕ) := hw
    refine ⟨⟨m + 1, by omega⟩, homOfLE (Fin.le_def.2 hy'), rfl, fun z hz ↦
      ⟨fun g g' _ ↦ Subsingleton.elim g g', fun g ↦ ?_⟩⟩
    have hz' : m + 1 ≤ (z : ℕ) := hz.elim (fun h : (z : ℕ) = m + 1 ↦ h.ge) fun h ↦ h ▸ hw'.le
    exact ⟨homOfLE (Fin.le_def.2 hz'), Subsingleton.elim _ _⟩
  exists_vertex k x hx := by
    classical
    obtain ⟨⟨l₀, hl₀⟩, l, hl⟩ := exists_bottom_notMid hx
    let s : Finset (Fin (k + 1)) := Finset.univ.filter fun l ↦ IsBottom m n (x.obj l)
    have hs : s.Nonempty := ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl₀⟩⟩
    have hmin := (Finset.mem_filter.1 (s.min'_mem hs)).2
    refine ⟨s.min' hs, hmin, fun l' hl' h ↦
      not_le.2 hl' (s.min'_le l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), l, ?_, ?_⟩
    · by_contra hle
      have : x.obj (s.min' hs) ≤ x.obj l := leOfHom (x.map (homOfLE (not_lt.1 hle)))
      have h' : m + 1 < (x.obj (s.min' hs) : ℕ) := hmin
      rw [Fin.le_def] at this
      omega
    · simp only [IsMid]
      omega
  omit_notMem k x p b hx hp hT _ := by
    have hb : m + 1 < (x.obj b.succ : ℕ) := hp.bot
    have hy : ¬ IsBottom m n (x.obj p.castSucc.castSucc) :=
      hp.not_bot _ (Fin.lt_def.2 hp.lt)
    have hne : ¬ IsMid m n (x.obj b.succ) (x.obj p.castSucc.castSucc) := hp.not_mem
    have hp' : (x.obj p.castSucc.succ : ℕ) = m + 1 := hT
    have hx' := notMem_parts.1 hx
    refine notMem_parts.2 fun i h ↦ ?_
    obtain ⟨b', hb'⟩ | hb' :=
      (Fin.eq_self_or_eq_succAbove p.castSucc.succ b.succ).symm
    swap
    · rw [hb'] at hb
      omega
    obtain ⟨q, hq⟩ | hq :=
      (Fin.eq_self_or_eq_succAbove p.castSucc.succ p.castSucc.castSucc).symm
    swap
    · exact (Fin.castSucc_lt_succ).ne hq
    rcases i with i | i
    · fin_cases i
      · have := h b'
        change ((x.obj (p.castSucc.succ.succAbove b')) : ℕ) ≤ m + 1 at this
        rw [← hb'] at this
        omega
      · have := h q
        change m + 1 ≤ ((x.obj (p.castSucc.succ.succAbove q)) : ℕ) at this
        rw [← hq] at this
        exact hne (le_antisymm (not_lt.1 hy) this)
    · refine hx' (.inr i) fun l hl ↦ ?_
      obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p.castSucc.succ l
      · rw [show x.obj p.castSucc.succ = left (c i) from hl] at hp'
        have := (c i).isLt
        simp [left] at hp'
        omega
      · exact h l' hl

end FirstVertex

/-- A map of simplices as a chain. -/
abbrev toChain {N : ℕ} {k : SimplexCategoryᵒᵖ} (f : k.unop ⟶ ⦋N⦌) :
    (nerve (Fin (N + 1))).obj k :=
  f.toOrderHom.monotone.functor

/-- A chain as a map of simplices. -/
abbrev ofChain {N : ℕ} {k : SimplexCategoryᵒᵖ} (x : (nerve (Fin (N + 1))).obj k) :
    k.unop ⟶ ⦋N⦌ :=
  SimplexCategory.Hom.mk ⟨fun l ↦ (x : ComposableArrows _ k.unop.len).obj l,
    fun _ _ h ↦ leOfHom ((x : ComposableArrows _ k.unop.len).map (homOfLE h))⟩

variable [SSet.Quasicategory X] (ρ : X _⦋n⦌)

/-- The retraction onto the left part and the first vertex on the right. -/
def toFirstHom (m n : ℕ) : ⦋m + n + 1⦌ ⟶ ⦋m + 0 + 1⦌ :=
  rightMap (a := ⦋m⦌) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0)

/-- The position in the right part, the left part sent to its first vertex. -/
def toRightHom (m n : ℕ) : ⦋m + n + 1⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk ⟨fun z : Fin (m + n + 1 + 1) ↦
    (⟨(z : ℕ) - (m + 1), by omega⟩ : Fin (n + 1)), fun a b h ↦ by
    rw [Fin.le_def] at h ⊢; show (a : ℕ) - (m + 1) ≤ b - (m + 1); omega⟩

theorem toFirstHom_apply {m n : ℕ} {z : Fin (m + n + 1 + 1)} (h : (z : ℕ) ≤ m + 1) :
    ((toFirstHom m n).toOrderHom z : ℕ) = z := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m) (n := n) z
  · exact congrArg Fin.val (rightFun_left (a := ⦋m⦌) _ i)
  · refine (congrArg Fin.val (rightFun_right (a := ⦋m⦌) _ i)).trans ?_
    simp only [right] at h ⊢
    show m + 1 + 0 = _
    omega

/-- Values on the parts given by the first vertex, the simplex and a family missing vertices on
the left fill to a simplex of the slice. -/
theorem exists_fill {m : ℕ} (τ : (overSimplex P (firstVertex ρ) : SSet.{u}).obj (op ⦋m⦌))
    {ι : Type} (c : ι → Fin (m + 1))
    (w : ∀ (_ : ι) (k : SimplexCategoryᵒᵖ), (nerve (Fin (m + n + 1 + 1))).obj k → X.obj k)
    (hw : ∀ i {k k'} (g : k ⟶ k') x, w i k' ((nerve _).map g x) = X.map g (w i k x))
    (hwf : ∀ i k x, x ∈ (FirstVertex.missLeft m n (c i)).obj k →
      x ∈ (FirstVertex.firstChains m n).obj k →
        w i k x = X.map (ofChain x ≫ toFirstHom m n).op τ.1)
    (hwr : ∀ i k x, x ∈ (FirstVertex.missLeft m n (c i)).obj k →
      x ∈ (FirstVertex.rightChains m n).obj k →
        w i k x = X.map (ofChain x ≫ toRightHom m n).op ρ)
    (hww : ∀ i j k x, x ∈ (FirstVertex.missLeft m n (c i)).obj k →
      x ∈ (FirstVertex.missLeft m n (c j)).obj k → w i k x = w j k x) :
    ∃ σ : (overSimplex P ρ : SSet.{u}).obj (op ⦋m⦌),
      (toFirst P ρ).app _ σ = τ ∧
        ∀ i k x, x ∈ (FirstVertex.missLeft m n (c i)).obj k →
          X.map (ofChain x).op σ.1 = w i k x := by
  have hfr : ∀ k x, x ∈ (FirstVertex.firstChains m n).obj k →
      x ∈ (FirstVertex.rightChains m n).obj k →
        X.map (ofChain x ≫ toFirstHom m n).op τ.1 = X.map (ofChain x ≫ toRightHom m n).op ρ :=
    fun k x h h' ↦ by
    have e₁ : ofChain x ≫ toFirstHom m n =
        SimplexCategory.const _ _ 0 ≫ rightIncl 0 ⦋m⦌ := hom_ext fun l ↦ Fin.ext (by
      refine (toFirstHom_apply (h l)).trans ?_
      show _ = m + 1 + 0
      have := h l
      have := h' l
      omega)
    have e₂ : ofChain x ≫ toRightHom m n =
        SimplexCategory.const _ _ 0 ≫ vertexMap (0 : Fin (n + 1)) := hom_ext fun l ↦ Fin.ext (by
      have := h l
      show ((x : ComposableArrows _ k.unop.len).obj l : ℕ) - (m + 1) = 0
      omega)
    rw [e₁, e₂]
    refine (map_op_map_op (SimplexCategory.const k.unop ⦋0⦌ 0) (rightIncl 0 ⦋m⦌) _).symm.trans
      (Eq.trans ?_ (map_op_map_op (SimplexCategory.const k.unop ⦋0⦌ 0) (vertexMap 0) ρ))
    exact congrArg _ τ.2.1
  obtain ⟨g₀, hg₀⟩ := NerveExtension.exists_glue (FirstVertex.parts m n c)
    (fun i k x _ ↦ match i with
      | .inl 0 => X.map (ofChain x ≫ toFirstHom m n).op τ.1
      | .inl 1 => X.map (ofChain x ≫ toRightHom m n).op ρ
      | .inr i => w i k x)
    (fun i k k' g x hx ↦ match i with
      | .inl 0 => X.map_comp_apply (ofChain x ≫ toFirstHom m n).op g τ.1
      | .inl 1 => X.map_comp_apply (ofChain x ≫ toRightHom m n).op g ρ
      | .inr i => hw i g x)
    (fun i j k x hi hj ↦ match i, j, hi, hj with
      | .inl 0, .inl 0, _, _ => rfl
      | .inl 1, .inl 1, _, _ => rfl
      | .inl 0, .inl 1, hi, hj => hfr k x hi hj
      | .inl 1, .inl 0, hi, hj => (hfr k x hj hi).symm
      | .inl 0, .inr j, hi, hj => (hwf j k x hj hi).symm
      | .inr i, .inl 0, hi, hj => hwf i k x hi hj
      | .inl 1, .inr j, hi, hj => (hwr j k x hj hi).symm
      | .inr i, .inl 1, hi, hj => hwr i k x hi hj
      | .inr i, .inr j, hi, hj => hww i j k x hi hj)
  obtain ⟨g, rfl⟩ := NerveExtension.exists_extension (FirstVertex.data c) g₀
  let s : X _⦋m + n + 1⦌ := g.app _ ⟨toChain (𝟙 ⦋m + n + 1⦌)⟩
  have hs : ∀ k (x : (nerve (Fin (m + n + 1 + 1))).obj k),
      X.map (ofChain x).op s = g.app k ⟨x⟩ := fun k x ↦
    (NatTrans.naturality_apply g (ofChain x).op _).symm
  have hfirst : ∀ k (x : (nerve (Fin (m + n + 1 + 1))).obj k),
      x ∈ (FirstVertex.firstChains m n).obj k →
        X.map (ofChain x).op s = X.map (ofChain x ≫ toFirstHom m n).op τ.1 :=
    fun k x h ↦ (hs k x).trans (hg₀ (.inl 0) k x h)
  have hright : X.map (rightIncl n ⦋m⦌).op s = ρ := by
    have h : (toChain (rightIncl n ⦋m⦌) : (nerve (Fin (m + n + 1 + 1))).obj (op ⦋n⦌)) ∈
        (FirstVertex.rightChains m n).obj _ := fun l ↦ Nat.le_add_right _ _
    refine ((hs (op ⦋n⦌) (toChain (rightIncl n ⦋m⦌))).trans (hg₀ (.inl 1) _ _ h)).trans ?_
    refine (congrArg (fun q ↦ X.map (Quiver.Hom.op q) ρ) (?_ : _ = 𝟙 ⦋n⦌)).trans
      (X.map_id_apply _ ρ)
    exact hom_ext fun l ↦ Fin.ext (by
      show (m + 1 + (l : ℕ)) - (m + 1) = l
      omega)
  refine ⟨⟨s, hright, fun (i : Fin (m + 1)) ↦ ?_⟩, Subtype.ext ?_, fun i k x hx ↦
    (hs k x).trans (hg₀ (.inr i) k x hx)⟩
  · have h : (toChain (vertexMap (left (n := n) i) : ⦋0⦌ ⟶ ⦋m + n + 1⦌) :
        (nerve (Fin (m + n + 1 + 1))).obj (op ⦋0⦌)) ∈ (FirstVertex.firstChains m n).obj _ :=
      fun _ ↦ by show (i : ℕ) ≤ m + 1; omega
    refine (congrArg P ((hfirst (op ⦋0⦌) _ h).trans ?_)).mpr (τ.2.2 i)
    refine congrArg (fun q ↦ X.map (Quiver.Hom.op q) τ.1) (hom_ext fun _ ↦ Fin.ext ?_)
    exact toFirstHom_apply (z := left i) (by show (i : ℕ) ≤ m + 1; omega)
  · show X.map (rightMap (vertexMap (0 : Fin (n + 1))) ⦋m⦌).op s = τ.1
    have h : (toChain (rightMap (vertexMap (0 : Fin (n + 1))) ⦋m⦌) :
        (nerve (Fin (m + n + 1 + 1))).obj (op ⦋m + 0 + 1⦌)) ∈
          (FirstVertex.firstChains m n).obj _ := fun z ↦ by
      show (rightFun (a := ⦋m⦌) (vertexMap (0 : Fin (n + 1))) z : ℕ) ≤ m + 1
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m) (n := 0) z
      · refine (congrArg Fin.val (rightFun_left (a := ⦋m⦌) _ i)).trans_le ?_
        show (i : ℕ) ≤ m + 1
        omega
      · exact (congrArg Fin.val (rightFun_right (a := ⦋m⦌) _ i)).trans_le le_rfl
    refine (hfirst (op ⦋m + 0 + 1⦌) _ h).trans ?_
    refine (congrArg (fun q ↦ X.map (Quiver.Hom.op q) τ.1) (?_ : _ = 𝟙 ⦋m + 0 + 1⦌)).trans
      (X.map_id_apply _ τ.1)
    refine hom_ext fun z ↦ Fin.ext ((toFirstHom_apply (h z)).trans ?_)
    show ((rightFun (a := ⦋m⦌) (vertexMap (0 : Fin (n + 1))) z) : ℕ) = (z : ℕ)
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m) (n := 0) z
    · exact congrArg Fin.val (rightFun_left (a := ⦋m⦌) _ i)
    · refine (congrArg Fin.val (rightFun_right (a := ⦋m⦌) _ i)).trans ?_
      simp [right]

/-- Restriction of a slice to the first vertex of its simplex lifts boundaries. -/
theorem hasLiftingProperty_toFirst (m : ℕ) :
    HasLiftingProperty (∂Δ[m] : SSet.Subcomplex.{u} _).ι (toFirst P ρ) := by
  refine ⟨fun {f v} sq ↦ ?_⟩
  let τ := SSet.yonedaEquiv v
  obtain _ | k := m
  · obtain ⟨σ, hσ, -⟩ := exists_fill P ρ τ (PEmpty.elim : PEmpty.{1} → Fin 1)
      (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim) (fun i ↦ i.elim)
    refine ⟨⟨⟨SSet.yonedaEquiv.symm σ, SSet.boundary.hom_ext₀, ?_⟩⟩⟩
    exact SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hσ)
  let B : ∀ {a : SimplexCategory} (α : a ⟶ ⦋k + 1⦌), (∃ j, ∀ i, α.toOrderHom i ≠ j) →
      (overSimplex P ρ : SSet.{u}).obj (op a) := fun {a} α h ↦
    f.app (op a) ⟨SSet.stdSimplex.objEquiv.symm α, fun hs ↦
      h.elim fun j hj ↦ (hs j).elim fun i hi ↦ hj i hi⟩
  have hB : ∀ {a b : SimplexCategory} (g : a ⟶ b) (α : b ⟶ ⦋k + 1⦌) (hα)
      (α' : a ⟶ ⦋k + 1⦌) (hα'), g ≫ α = α' →
        X.map (joinMap n g).op (B α hα).1 = (B α' hα').1 := by
    rintro a b g α hα _ hα' rfl
    exact (congrArg Subtype.val (NatTrans.naturality_apply f g.op
      ⟨SSet.stdSimplex.objEquiv.symm α, fun hs ↦
        hα.elim fun j hj ↦ (hs j).elim fun i hi ↦ hj i hi⟩)).symm
  have hδ : ∀ j : Fin (k + 2), ∃ c, ∀ i, (SimplexCategory.δ j).toOrderHom i ≠ c :=
    fun j ↦ ⟨j, fun i ↦ Fin.succAbove_ne j i⟩
  let ret : Fin (k + 2) → (⦋k + 1 + n + 1⦌ ⟶ ⦋k + n + 1⦌) := fun j ↦
    joinMap n (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j)
  let w : ∀ (_ : Fin (k + 2)) (l : SimplexCategoryᵒᵖ),
      (nerve (Fin (k + 1 + n + 1 + 1))).obj l → X.obj l :=
    fun j _ x ↦ X.map (ofChain x ≫ ret j).op (B (SimplexCategory.δ j) (hδ j)).1
  have hfix : ∀ j l (x : (nerve (Fin (k + 1 + n + 1 + 1))).obj l),
      x ∈ (FirstVertex.missLeft (k + 1) n j).obj l →
        ofChain x ≫ ret j ≫ joinMap n (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) =
          ofChain x := fun j l x hx ↦ hom_ext fun t ↦ by
    show joinFun (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) (joinFun (a := ⦋k + 1⦌)
      (b := ⦋k⦌) (retraction j) ((x : ComposableArrows _ l.unop.len).obj t)) =
        (x : ComposableArrows _ l.unop.len).obj t
    have := hx t
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := exists_left_or_right (m := k + 1) (n := n)
      ((x : ComposableArrows _ l.unop.len).obj t)
    · rw [hi] at this ⊢
      rw [show joinFun (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j) (left i) = _ from
        joinFun_left (a := ⦋k + 1⦌) _ i, joinFun_left]
      exact congrArg left (retraction_δ_apply fun h ↦ this (h ▸ rfl))
    · rw [hi, show joinFun (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j) (right i) = _ from
        joinFun_right (a := ⦋k + 1⦌) _ i, joinFun_right]
  have hwr : ∀ j l x, x ∈ (FirstVertex.rightChains (k + 1) n).obj l →
      w j l x = X.map (ofChain x ≫ toRightHom (k + 1) n).op ρ := fun j l x hx ↦ by
    have e : ofChain x ≫ ret j =
        (ofChain x ≫ toRightHom (k + 1) n) ≫ rightIncl n ⦋k⦌ := hom_ext fun t ↦ by
      show joinFun (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j)
          ((x : ComposableArrows _ l.unop.len).obj t) = _
      have := hx t
      obtain ⟨i, hi⟩ | ⟨i, hi⟩ := exists_left_or_right (m := k + 1) (n := n)
        ((x : ComposableArrows _ l.unop.len).obj t)
      · rw [hi] at this
        simp [left] at this
        omega
      · rw [hi, show joinFun (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j) (right i) = _ from
          joinFun_right (a := ⦋k + 1⦌) _ i]
        refine congrArg right (Fin.ext ?_)
        show (i : ℕ) = ((x : ComposableArrows _ l.unop.len).obj t : ℕ) - (k + 1 + 1)
        rw [hi]
        simp [right]
    show X.map (ofChain x ≫ ret j).op _ = _
    rw [e]
    refine (map_op_map_op (ofChain x ≫ toRightHom (k + 1) n) (rightIncl n ⦋k⦌) _).symm.trans ?_
    exact congrArg _ (B _ (hδ j)).2.1
  have hw : ∀ j {l l'} (g : l ⟶ l') x,
      w j l' ((nerve _).map g x) = X.map g (w j l x) := fun j {l l'} g x ↦ by
    exact X.map_comp_apply (ofChain x ≫ ret j).op g _
  have hwf : ∀ j l x, x ∈ (FirstVertex.missLeft (k + 1) n j).obj l →
      x ∈ (FirstVertex.firstChains (k + 1) n).obj l →
        w j l x = X.map (ofChain x ≫ toFirstHom (k + 1) n).op τ.1 := fun j l x hj hx ↦ by
    let e₀ : l.unop ⟶ ⦋k + 0 + 1⦌ := ofChain x ≫ toFirstHom (k + 1) n ≫
      joinMap 0 (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j)
    have e : ofChain x ≫ ret j = e₀ ≫ rightMap (vertexMap (0 : Fin (n + 1))) ⦋k⦌ :=
      hom_ext fun t ↦ by
      show joinFun (a := ⦋k + 1⦌) (b := ⦋k⦌) (retraction j)
          ((x : ComposableArrows _ l.unop.len).obj t) =
        rightFun (a := ⦋k⦌) (vertexMap (0 : Fin (n + 1)))
            (joinFun (n := 0) (a := ⦋k + 1⦌) (b := ⦋k⦌)
          (retraction j) ((toFirstHom (k + 1) n).toOrderHom
            ((x : ComposableArrows _ l.unop.len).obj t)))
      have := hx t
      obtain ⟨i, hi⟩ | ⟨i, hi⟩ := exists_left_or_right (m := k + 1) (n := n)
        ((x : ComposableArrows _ l.unop.len).obj t)
      · rw [hi, show (toFirstHom (k + 1) n).toOrderHom (left i) = left (m := k + 1) (n := 0) i from
          rightFun_left (a := ⦋k + 1⦌) _ i]
        exact (joinFun_left (a := ⦋k + 1⦌) _ i).trans ((congrArg (rightFun _)
          (joinFun_left (a := ⦋k + 1⦌) _ i)).trans (rightFun_left (a := ⦋k⦌) _ _)).symm
      · obtain rfl : i = 0 := by
          rw [hi] at this
          simp [right] at this
          exact Fin.ext (by simpa using this)
        rw [hi, show (toFirstHom (k + 1) n).toOrderHom (right 0) =
            right (m := k + 1) (n := 0) 0 from
          rightFun_right (a := ⦋k + 1⦌) _ 0]
        exact (joinFun_right (a := ⦋k + 1⦌) _ _).trans ((congrArg (rightFun _)
          (joinFun_right (n := 0) (a := ⦋k + 1⦌) (retraction j) 0)).trans
            (rightFun_right (a := ⦋k⦌) (vertexMap (0 : Fin (n + 1))) 0)).symm
    have hτ : X.map (rightMap (vertexMap (0 : Fin (n + 1))) ⦋k⦌).op (B _ (hδ j)).1 =
        X.map (joinMap 0 (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j)).op τ.1 := by
      let s : (Δ[k + 1] : SSet.{u}).obj (op ⦋k⦌) :=
        SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ j)
      have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w (op ⦋k⦌))
        ⟨s, fun hs ↦ (hδ j).elim fun c hc ↦ (hs c).elim fun i hi ↦ hc i hi⟩
      refine (congrArg Subtype.val h₁).trans (Eq.trans ?_ (congrArg Subtype.val
        (NatTrans.naturality_apply v (SimplexCategory.δ j).op
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k + 1⦌)))))
      exact congrArg (fun z ↦ (v.app (op ⦋k⦌) z).1)
        (SSet.stdSimplex.objEquiv.injective (Category.comp_id _).symm)
    show X.map (ofChain x ≫ ret j).op _ = _
    rw [e]
    refine (map_op_map_op e₀ (rightMap (vertexMap (0 : Fin (n + 1))) ⦋k⦌) _).symm.trans ?_
    refine (congrArg (X.map e₀.op) hτ).trans
      ((X.map_comp_apply _ e₀.op τ.1).symm.trans ?_)
    refine congrArg (fun q ↦ X.map (Quiver.Hom.op q) τ.1) (hom_ext fun t ↦ ?_)
    show joinFun (n := 0) (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j)
        (joinFun (n := 0) (a := ⦋k + 1⦌)
      (b := ⦋k⦌) (retraction j) ((toFirstHom (k + 1) n).toOrderHom
        ((x : ComposableArrows _ l.unop.len).obj t))) = _
    have := hj t
    obtain ⟨i, hi⟩ | ⟨i, hi⟩ := exists_left_or_right (m := k + 1) (n := n)
      ((x : ComposableArrows _ l.unop.len).obj t)
    · rw [hi] at this
      show _ = (toFirstHom (k + 1) n).toOrderHom ((x : ComposableArrows _ l.unop.len).obj t)
      rw [hi, show (toFirstHom (k + 1) n).toOrderHom (left i) = left (m := k + 1) (n := 0) i from
        rightFun_left (a := ⦋k + 1⦌) _ i]
      exact (congrArg (joinFun _) (joinFun_left (a := ⦋k + 1⦌) _ i)).trans
        ((joinFun_left (a := ⦋k⦌) _ _).trans
          (congrArg left (retraction_δ_apply fun h ↦ this (h ▸ rfl))))
    · show _ = (toFirstHom (k + 1) n).toOrderHom ((x : ComposableArrows _ l.unop.len).obj t)
      rw [hi, show (toFirstHom (k + 1) n).toOrderHom (right i) = right (m := k + 1) (n := 0) 0 from
        rightFun_right (a := ⦋k + 1⦌) _ i]
      exact (congrArg (joinFun _) (joinFun_right (a := ⦋k + 1⦌) _ _)).trans
        (joinFun_right (a := ⦋k⦌) _ _)
  have hww : ∀ i j l x, x ∈ (FirstVertex.missLeft (k + 1) n i).obj l →
      x ∈ (FirstVertex.missLeft (k + 1) n j).obj l → w i l x = w j l x :=
    fun i j l x hi hj ↦ by
    by_cases hij : i = j
    · rw [hij]
    by_cases hall : x ∈ (FirstVertex.rightChains (k + 1) n).obj l
    · rw [hwr i l x hall, hwr j l x hall]
    obtain ⟨t, ht⟩ := not_forall.1 hall
    obtain ⟨c, hc⟩ | ⟨c, hc⟩ := exists_left_or_right (m := k + 1) (n := n)
      ((x : ComposableArrows _ l.unop.len).obj t)
    swap
    · rw [hc] at ht
      exact absurd (Nat.le_add_right _ _) ht
    have hci : c ≠ i := fun h ↦ hi t (h ▸ hc)
    have hcj : c ≠ j := fun h ↦ hj t (h ▸ hc)
    obtain ⟨a, rfl⟩ := (Fin.eq_self_or_eq_succAbove i j).resolve_left (Ne.symm hij)
    obtain _ | k := k
    · exact absurd (Subsingleton.elim (α := Fin 1) _ _)
        (show (retraction i).toOrderHom c ≠ a from fun h ↦ hcj (by
          rw [← h]; exact (retraction_δ_apply hci).symm))
    let β : ⦋k⦌ ⟶ ⦋k + 2⦌ := SimplexCategory.δ a ≫ SimplexCategory.δ i
    let rβ : ⦋k + 2⦌ ⟶ ⦋k⦌ := retraction i ≫ retraction a
    let y : l.unop ⟶ ⦋k + n + 1⦌ := ofChain x ≫ joinMap n rβ
    have hy : y ≫ joinMap n β = ofChain x := hom_ext fun t ↦ by
      show joinFun β (joinFun rβ ((x : ComposableArrows _ l.unop.len).obj t)) = _
      obtain ⟨v, hv⟩ | ⟨v, hv⟩ := exists_left_or_right (m := k + 2) (n := n)
        ((x : ComposableArrows _ l.unop.len).obj t)
      · show _ = (x : ComposableArrows _ l.unop.len).obj t
        rw [hv, show joinFun rβ (left v) = _ from joinFun_left (a := ⦋k + 2⦌) rβ v, joinFun_left]
        refine congrArg left ?_
        have hvi : v ≠ i := fun h ↦ hi t (h ▸ hv)
        have hva : (retraction i).toOrderHom v ≠ a := fun h ↦ hj t (hv.trans (congrArg left (by
          rw [← h]; exact (retraction_δ_apply hvi).symm)))
        show i.succAbove (a.succAbove ((retraction a).toOrderHom ((retraction i).toOrderHom v))) =
          v
        rw [show a.succAbove ((retraction a).toOrderHom ((retraction i).toOrderHom v)) =
          (retraction i).toOrderHom v from retraction_δ_apply hva]
        exact retraction_δ_apply hvi
      · show _ = (x : ComposableArrows _ l.unop.len).obj t
        rw [hv, show joinFun rβ (right v) = _ from joinFun_right (a := ⦋k + 2⦌) rβ v,
          joinFun_right]
    have hβi : ∀ q, β.toOrderHom q ≠ i := fun q ↦ Fin.succAbove_ne i _
    have hβj : ∀ q, β.toOrderHom q ≠ i.succAbove a := fun q h ↦
      Fin.succAbove_ne a _ (Fin.succAbove_right_injective h)
    have key : ∀ q, (hq : ∀ t, β.toOrderHom t ≠ q) →
        w q l x = X.map y.op (B β ⟨q, hq⟩).1 := fun q hq ↦ by
      have e : (β ≫ retraction q) ≫ SimplexCategory.δ q = β :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun t ↦ retraction_δ_apply (hq t)))
      show X.map (ofChain x ≫ ret q).op _ = _
      rw [← hy, Category.assoc]
      refine (map_op_map_op y (joinMap n β ≫ ret q) _).symm.trans ?_
      refine congrArg _ ((congrArg (fun h ↦ X.map (Quiver.Hom.op h) _) ?_).trans
        (hB _ (SimplexCategory.δ q) (hδ q) β ⟨q, hq⟩ e))
      exact (joinMap_comp (n := n) β _).symm
    rw [key i hβi, key _ hβj]
  obtain ⟨σ, hσ, hσw⟩ := exists_fill P ρ τ id w hw hwf (fun j l x _ hx ↦ hwr j l x hx) hww
  refine ⟨⟨⟨SSet.yonedaEquiv.symm σ, ?_, SSet.yonedaEquiv.injective (by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; exact hσ)⟩⟩⟩
  refine SSet.boundary.hom_ext fun j ↦ SSet.yonedaEquiv.injective (Subtype.ext ?_)
  let d : ⦋k + n + 1⦌ ⟶ ⦋k + 1 + n + 1⦌ :=
    joinMap n (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j)
  have hd : (toChain d : (nerve (Fin (k + 1 + n + 1 + 1))).obj (op ⦋k + n + 1⦌)) ∈
      (FirstVertex.missLeft (k + 1) n j).obj _ := fun z h ↦ by
    change joinFun (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) z = left j at h
    obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := k) (n := n) z
    · rw [show joinFun (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) (left i) = _ from
        joinFun_left (a := ⦋k⦌) _ i] at h
      exact Fin.succAbove_ne j i (Fin.ext (congrArg Fin.val h :))
    · rw [show joinFun (a := ⦋k⦌) (b := ⦋k + 1⦌) (SimplexCategory.δ j) (right i) = _ from
        joinFun_right (a := ⦋k⦌) _ i] at h
      exact left_ne_right _ _ h.symm
  refine Eq.trans ?_ ((hσw j _ _ hd).trans ?_)
  · rfl
  · show X.map (d ≫ ret j).op (B _ (hδ j)).1 = _
    rw [show d ≫ ret j = 𝟙 _ by
      rw [← joinMap_comp, δ_retraction]; exact joinMap_id (n := n) ⦋k⦌]
    exact X.map_id_apply _ _

/-- Restriction of a slice to the first vertex of its simplex is a trivial fibration. -/
theorem rlp_toFirst : (MorphismProperty.monomorphisms SSet.{u}).rlp (toFirst P ρ) := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨m⟩
  exact hasLiftingProperty_toFirst P ρ m

end Canon.RelativeExtension
