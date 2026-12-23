import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveExtension
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.RelativeJoin.Positions

/-!
# The cylinder poset over a join of simplices

Two copies of the product of `⦋m⦌` and `⦋n⦌` at levels `0` and `1`, followed by `⦋n⦌`. Its chains
in the upper levels, those avoiding level `0` and those missing a vertex of `⦋n⦌`, together with
those missing a given vertex of `⦋m⦌`, miss only chains which pair by insertion.
-/

open CategoryTheory Simplicial Opposite

namespace Canon.RelativeJoin

/-- The vertices of the cylinder. -/
inductive Pos (m n : ℕ) : Type
  /-- A vertex at an upper level. -/
  | up (j : Fin (m + 1)) (i : Fin (n + 1)) (e : Fin 2)
  /-- A vertex at the bottom. -/
  | bot (i : Fin (n + 1))

variable {m n : ℕ}

namespace Pos

/-- The order of the cylinder. -/
protected def le : Pos m n → Pos m n → Prop
  | .up j i e, .up j' i' e' => j ≤ j' ∧ i ≤ i' ∧ e ≤ e'
  | .up _ i _, .bot i' => i ≤ i'
  | .bot _, .up _ _ _ => False
  | .bot i, .bot i' => i ≤ i'

instance : Preorder (Pos m n) where
  le := Pos.le
  le_refl := by
    rintro (⟨j, i, e⟩ | i)
    exacts [⟨le_rfl, le_rfl, le_rfl⟩, le_refl i]
  le_trans := by
    rintro (⟨j, i, e⟩ | i) (⟨j', i', e'⟩ | i') (⟨j'', i'', e''⟩ | i'') h h'
    exacts [⟨h.1.trans h'.1, h.2.1.trans h'.2.1, h.2.2.trans h'.2.2⟩, le_trans h.2.1 h',
      h'.elim, le_trans (α := Fin _) h h', h.elim, h.elim, h'.elim, le_trans (α := Fin _) h h']

/-- The value in `⦋n⦌`. -/
def value : Pos m n → Fin (n + 1)
  | .up _ i _ => i
  | .bot i => i

theorem value_mono {z z' : Pos m n} (h : z ≤ z') : z.value ≤ z'.value := by
  cases z <;> cases z'
  exacts [h.2.1, h, h.elim, h]

/-- The bottom vertices. -/
def IsBottom : Pos m n → Prop
  | .up _ _ _ => False
  | .bot _ => True

/-- A vertex at level `0`. -/
def IsLevelZero : Pos m n → Prop
  | .up _ _ e => e = 0
  | .bot _ => False

/-- The level `1` at the value of `w`. -/
def IsMid (w z : Pos m n) : Prop := ∃ j, z = .up j w.value 1

theorem not_isBottom_of_isMid {w z : Pos m n} (h : IsMid w z) : ¬ IsBottom z := by
  obtain ⟨j, rfl⟩ := h
  exact id

/-- The vertex in `⦋m⦌` of an upper vertex. -/
def coord : Pos m n → Fin (m + 1)
  | .up j _ _ => j
  | .bot _ => Fin.last m

theorem coord_mono {z z' : Pos m n} (h : z ≤ z') : z.coord ≤ z'.coord := by
  cases z <;> cases z'
  exacts [h.1, Fin.le_last _, h.elim, le_rfl]

/-- The level of an upper vertex. -/
def level : Pos m n → Fin 2
  | .up _ _ e => e
  | .bot _ => 1

theorem level_mono {z z' : Pos m n} (h : z ≤ z') : z.level ≤ z'.level := by
  cases z <;> cases z'
  exacts [h.2.2, Fin.le_last _, h.elim, le_rfl]

/-- Level `0` is left, the others right. -/
def foldFirst : Pos m n → Fin (m + n + 1 + 1)
  | .up j i e => if e = 0 then RelativeJoin.left j else RelativeJoin.right i
  | .bot i => RelativeJoin.right i

theorem foldFirst_mono {z z' : Pos m n} (h : z ≤ z') : foldFirst z ≤ foldFirst z' := by
  rcases z with ⟨j, i, e⟩ | i <;> rcases z' with ⟨j', i', e'⟩ | i' <;> simp only [foldFirst]
  · split_ifs with he he' he'
    · exact left_le_left h.1
    · exact left_le_right _ _
    · exact absurd (le_antisymm (he' ▸ h.2.2) (Fin.zero_le _)) he
    · exact right_le_right h.2.1
  · split_ifs
    exacts [left_le_right _ _, right_le_right h]
  · exact h.elim
  · exact right_le_right h

/-- The upper levels are left, the bottom right. -/
def foldBoth : Pos m n → Fin (m + n + 1 + 1)
  | .up j _ _ => RelativeJoin.left j
  | .bot i => RelativeJoin.right i

theorem foldBoth_mono {z z' : Pos m n} (h : z ≤ z') : foldBoth z ≤ foldBoth z' := by
  rcases z with ⟨j, i, e⟩ | i <;> rcases z' with ⟨j', i', e'⟩ | i'
  exacts [left_le_left h.1, left_le_right _ _, h.elim, right_le_right h]

/-- Level `1` moved to level `0`. -/
def lowerLevel : Pos m n → Pos m n
  | .up j i _ => .up j i 0
  | .bot i => .bot i

theorem lowerLevel_mono {z z' : Pos m n} (h : z ≤ z') : lowerLevel z ≤ lowerLevel z' := by
  rcases z with ⟨j, i, e⟩ | i <;> rcases z' with ⟨j', i', e'⟩ | i'
  exacts [⟨h.1, h.2.1, le_rfl⟩, h, h, h]

theorem foldFirst_lowerLevel (z : Pos m n) : foldFirst (lowerLevel z) = foldBoth z := by
  rcases z with ⟨j, i, e⟩ | i
  · show (if (0 : Fin 2) = 0 then RelativeJoin.left j else RelativeJoin.right i) =
      RelativeJoin.left j
    exact if_pos rfl
  · rfl

/-- A vertex of the join in the cylinder: left at level `0`, right at the bottom. -/
def ofJoin (k : Fin (m + n + 1 + 1)) : Pos m n :=
  if h : (k : ℕ) < m + 1 then .up ⟨k, h⟩ 0 0 else .bot ⟨k - (m + 1), by omega⟩

theorem ofJoin_left (i : Fin (m + 1)) :
    ofJoin (RelativeJoin.left i : Fin (m + n + 1 + 1)) = .up i 0 0 :=
  dif_pos i.isLt

theorem ofJoin_right (j : Fin (n + 1)) :
    ofJoin (RelativeJoin.right j : Fin (m + n + 1 + 1)) = .bot j := by
  rw [ofJoin, dif_neg (by simp only [RelativeJoin.right]; omega)]
  exact congrArg bot (Fin.ext (by simp [RelativeJoin.right]))

theorem ofJoin_mono {k k' : Fin (m + n + 1 + 1)} (h : k ≤ k') : ofJoin k ≤ ofJoin k' := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m) (n := n) k <;>
    obtain ⟨j, rfl⟩ | ⟨j, rfl⟩ := exists_left_or_right (m := m) (n := n) k'
  · rw [ofJoin_left, ofJoin_left]
    exact ⟨h, le_rfl, le_rfl⟩
  · rw [ofJoin_left, ofJoin_right]
    exact Fin.zero_le _
  · exact absurd (le_antisymm h (left_le_right _ _)) (left_ne_right _ _).symm
  · rw [ofJoin_right, ofJoin_right]
    show i ≤ j
    rw [Fin.le_def] at h ⊢
    simp only [RelativeJoin.right] at h
    omega

theorem foldBoth_ofJoin (k : Fin (m + n + 1 + 1)) : foldBoth (ofJoin k) = k := by
  obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := exists_left_or_right (m := m) (n := n) k
  · rw [ofJoin_left]; rfl
  · rw [ofJoin_right]; rfl

/-- The cylinder moved along a monotone map of the left part. -/
def mapPos {a b : SimplexCategory} (f : a ⟶ b) : Pos a.len n → Pos b.len n
  | .up j i e => .up (f.toOrderHom j) i e
  | .bot i => .bot i

theorem mapPos_mono {a b : SimplexCategory} (f : a ⟶ b) {z z' : Pos a.len n} (h : z ≤ z') :
    mapPos f z ≤ mapPos f z' := by
  rcases z with ⟨j, i, e⟩ | i <;> rcases z' with ⟨j', i', e'⟩ | i'
  exacts [⟨f.toOrderHom.monotone h.1, h.2.1, h.2.2⟩, h, h, h]

end Pos

open Pos

/-- A chain of the cylinder. -/
abbrev Chain (m n : ℕ) (k : SimplexCategoryᵒᵖ) : Type := (nerve (Pos m n)).obj k

/-- The vertex of a chain. -/
abbrev vert {k : SimplexCategoryᵒᵖ} (x : Chain m n k) (l : Fin (k.unop.len + 1)) : Pos m n :=
  (show ComposableArrows (Pos m n) k.unop.len from x).obj l

theorem vert_mono {k : SimplexCategoryᵒᵖ} (x : Chain m n k) {l l' : Fin (k.unop.len + 1)}
    (h : l ≤ l') : vert x l ≤ vert x l' :=
  leOfHom ((show ComposableArrows (Pos m n) k.unop.len from x).map (homOfLE h))

theorem chain_ext {k : SimplexCategoryᵒᵖ} {x y : Chain m n k} (h : ∀ l, vert x l = vert y l) :
    x = y :=
  CategoryTheory.Functor.hext h fun a b f ↦ by
    have : ∀ {p q p' q' : Pos m n} (u : p ⟶ q) (v : p' ⟶ q'), p = p' → q = q' → HEq u v := by
      rintro p q _ _ u v rfl rfl
      exact heq_of_eq (Subsingleton.elim _ _)
    exact this _ _ (h a) (h b)

variable (m n) in
/-- The chains in the upper levels. -/
def topChains : (nerve (Pos m n)).Subcomplex where
  obj k := {x | ∀ l : Fin (k.unop.len + 1), ¬ IsBottom (vert x l)}
  map g _ hx l := hx (g.unop.toOrderHom l)

variable (m n) in
/-- The chains avoiding level `0`. -/
def lowChains : (nerve (Pos m n)).Subcomplex where
  obj k := {x | ∀ l : Fin (k.unop.len + 1), ¬ IsLevelZero (vert x l)}
  map g _ hx l := hx (g.unop.toOrderHom l)

variable (m n) in
/-- The chains missing a value. -/
def missChains : (nerve (Pos m n)).Subcomplex where
  obj k := {x | ∃ i, ∀ l : Fin (k.unop.len + 1), (vert x l).value ≠ i}
  map g _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩

variable (m n) in
/-- The chains missing a value outside level `0`. -/
def missLowChains : (nerve (Pos m n)).Subcomplex where
  obj k := {x | ∃ i, ∀ l : Fin (k.unop.len + 1), ¬ IsLevelZero (vert x l) → (vert x l).value ≠ i}
  map g _ := fun ⟨i, hi⟩ ↦ ⟨i, fun l ↦ hi (g.unop.toOrderHom l)⟩

variable (m n) in
/-- The chains whose upper vertices miss a vertex of the left part. -/
def missCoord (j : Fin (m + 1)) : (nerve (Pos m n)).Subcomplex where
  obj k := {x | ∀ l : Fin (k.unop.len + 1), ∀ i e, vert x l ≠ .up j i e}
  map g _ hx l := hx (g.unop.toOrderHom l)

variable (m n) in
/-- The parts on which the first stage is given. -/
def firstParts : Fin 3 → (nerve (Pos m n)).Subcomplex
  | 0 => topChains m n
  | 1 => lowChains m n
  | 2 => missChains m n

variable (m n) in
/-- The parts on which the second stage is given. -/
def secondParts : Fin 3 → (nerve (Pos m n)).Subcomplex
  | 0 => topChains m n
  | 1 => lowChains m n
  | 2 => missLowChains m n

theorem not_isLevelZero_of_isBottom_le {z z' : Pos m n} (hz : IsBottom z) (h : z ≤ z') :
    ¬ IsLevelZero z' := by
  rcases z with ⟨j, i, e⟩ | i
  · exact hz.elim
  rcases z' with ⟨j, i', e⟩ | i'
  exacts [h.elim, id]

theorem isReflection_le {w y L : Pos m n} {η : y ⟶ L}
    (h : NerveInsertion.IsReflection IsMid w η) {z : Pos m n} (hz : IsMid w z) (hyz : y ≤ z) :
    L ≤ z :=
  ((h.2 z (Or.inl hz)).2 (homOfLE hyz)).elim fun g _ ↦ leOfHom g

theorem exists_reflection {w y : Pos m n} (hw : IsBottom w) (hy : ¬ IsBottom y) (f : y ≤ w) :
    ∃ (L : Pos m n) (η : y ⟶ L), NerveInsertion.IsReflection IsMid w η := by
  rcases w with ⟨j', i', e'⟩ | i
  · exact hw.elim
  rcases y with ⟨j, i', e⟩ | i'
  · refine ⟨.up j i 1, homOfLE ⟨le_rfl, f, Fin.le_last e⟩, ⟨j, rfl⟩, fun z hz ↦
      ⟨fun g g' _ ↦ Subsingleton.elim g g', fun g ↦ ?_⟩⟩
    have hg := leOfHom g
    obtain ⟨j', rfl⟩ | rfl := hz
    · exact ⟨homOfLE ⟨hg.1, le_rfl, le_rfl⟩, Subsingleton.elim _ _⟩
    · exact ⟨homOfLE (show Pos.up j i 1 ≤ Pos.bot i from le_refl i), Subsingleton.elim _ _⟩
  · exact absurd trivial hy

/-- A vertex in the class reached by a reflection keeps the vertex on the left. -/
theorem coord_eq_of_isReflection {w y L : Pos m n} {η : y ⟶ L}
    (h : NerveInsertion.IsReflection IsMid w η) {j : Fin (m + 1)} {i : Fin (n + 1)} {e : Fin 2}
    (hy : y = .up j i e) (hw : y ≤ w) : L = .up j w.value 1 := by
  obtain ⟨j', rfl⟩ := h.1
  have h₁ : j ≤ j' := by
    have := leOfHom η
    subst hy
    exact this.1
  have h₂ : j' ≤ j := (isReflection_le h ⟨j, rfl⟩ (by
    subst hy
    exact ⟨le_rfl, Pos.value_mono hw, Fin.le_last e⟩)).1
  rw [le_antisymm h₂ h₁]

variable {S : (nerve (Pos m n)).Subcomplex}

/-- Chains to be filled have a bottom vertex and one at level `0`, and omitting an inserted
vertex keeps them to be filled. -/
theorem data
    (h₀ : ∀ k (x : Chain m n (op ⦋k⦌)), x ∉ S.obj _ →
      (∃ l, IsBottom (vert x l)) ∧ ∃ l, IsLevelZero (vert x l))
    (hS : ∀ k (x : Chain m n (op ⦋k + 1⦌)) (p q : Fin (k + 2)) (l : Fin (k + 2)),
      x ∉ S.obj _ → IsBottom (vert x l) → IsMid (vert x l) (vert x p) → q ≠ p →
      ¬ IsBottom (vert x q) → (vert x q).coord = (vert x p).coord →
        (nerve (Pos m n)).δ p x ∉ S.obj _) :
    NerveInsertion.Data IsBottom IsMid S where
  bot_of_hom {y z} f h := by
    have := leOfHom f
    rcases y with ⟨j, i, e⟩ | i
    · exact h.elim
    rcases z with ⟨j, i', e⟩ | i'
    exacts [this.elim, trivial]
  not_bot h := not_isBottom_of_isMid h
  exists_reflection hw hy _ f := exists_reflection hw hy (leOfHom f)
  exists_vertex k x hx := by
    classical
    obtain ⟨⟨l₀, hl₀⟩, l, hl⟩ := h₀ k x hx
    let s : Finset (Fin (k + 1)) := Finset.univ.filter fun l ↦ IsBottom (x.obj l)
    have hs : s.Nonempty := ⟨l₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl₀⟩⟩
    have hmin := (Finset.mem_filter.1 (s.min'_mem hs)).2
    refine ⟨s.min' hs, hmin, fun l' hl' h ↦
      not_le.2 hl' (s.min'_le l' (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)), l, ?_, ?_⟩
    · by_contra hle
      exact not_isLevelZero_of_isBottom_le hmin (vert_mono x (not_lt.1 hle)) hl
    · rintro ⟨j', h⟩
      rw [show vert x l = Pos.up j' _ 1 from h] at hl
      exact absurd (show (1 : Fin 2) = 0 from hl) (by decide)
  omit_notMem k x p b hx hp hT hr := by
    have hy := hp.not_bot p.castSucc.castSucc (Fin.lt_def.2 hp.lt)
    have hle : vert x p.castSucc.castSucc ≤ vert x b.succ := vert_mono x (Fin.le_def.2 hp.lt.le)
    refine hS k x _ p.castSucc.castSucc b.succ hx hp.bot hT (Fin.castSucc_lt_succ).ne hy ?_
    cases hyv : vert x p.castSucc.castSucc with
    | up j i e =>
      have hL := coord_eq_of_isReflection hr hyv hle
      exact (congrArg Pos.coord hL).symm
    | bot i =>
      rw [show x.obj p.castSucc.castSucc = _ from hyv] at hy
      exact absurd trivial hy

theorem notMem_iSup {ι : Type} {P : ι → (nerve (Pos m n)).Subcomplex} {k : SimplexCategoryᵒᵖ}
    {x : Chain m n k} :
    x ∉ (⨆ i, P i : (nerve (Pos m n)).Subcomplex).obj k ↔ ∀ i, x ∉ (P i).obj k := by
  simp

theorem exists_bot_zero {k : ℕ} {x : Chain m n (op ⦋k⦌)}
    (h₁ : x ∉ (topChains m n).obj _) (h₂ : x ∉ (lowChains m n).obj _) :
    (∃ l, IsBottom (vert x l)) ∧ ∃ l, IsLevelZero (vert x l) := by
  obtain ⟨l, hl⟩ := not_forall.1 h₁
  obtain ⟨l', hl'⟩ := not_forall.1 h₂
  exact ⟨⟨l, not_not.1 hl⟩, l', not_not.1 hl'⟩

section

variable {k : ℕ} {x : Chain m n (op ⦋k + 1⦌)} {p q l : Fin (k + 2)}

theorem omit_top (hl : IsBottom (vert x l)) (hp : IsMid (vert x l) (vert x p)) :
    (nerve (Pos m n)).δ p x ∉ (topChains m n).obj _ := fun h ↦ by
  obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p l
  · exact not_isBottom_of_isMid hp hl
  · exact h l' hl

theorem omit_low (hp : IsMid (vert x l) (vert x p)) (hx : x ∉ (lowChains m n).obj _) :
    (nerve (Pos m n)).δ p x ∉ (lowChains m n).obj _ := fun h ↦ hx fun j ↦ by
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · obtain ⟨b, hb⟩ := hp
    rw [hb]
    exact show ¬ (1 : Fin 2) = 0 by decide
  · exact h j'

theorem omit_value (hl : IsBottom (vert x l)) (hp : IsMid (vert x l) (vert x p)) :
    (vert x p).value = (vert x l).value ∧ ∃ l', p.succAbove l' = l := by
  obtain ⟨a, ha⟩ := hp
  refine ⟨(congrArg Pos.value ha).trans rfl, ?_⟩
  obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p l
  · rw [ha] at hl
    exact hl.elim
  · exact ⟨l', rfl⟩

theorem omit_miss (hl : IsBottom (vert x l)) (hp : IsMid (vert x l) (vert x p))
    (hx : x ∉ (missChains m n).obj _) :
    (nerve (Pos m n)).δ p x ∉ (missChains m n).obj _ := fun ⟨i, hi⟩ ↦ hx ⟨i, fun j ↦ by
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · obtain ⟨hc, l', rfl⟩ := omit_value hl hp
    exact fun e ↦ hi l' (hc.symm.trans e)
  · exact hi j'⟩

theorem omit_missLow (hl : IsBottom (vert x l)) (hp : IsMid (vert x l) (vert x p))
    (hx : x ∉ (missLowChains m n).obj _) :
    (nerve (Pos m n)).δ p x ∉ (missLowChains m n).obj _ := fun ⟨i, hi⟩ ↦ hx ⟨i, fun j hj ↦ by
  obtain rfl | ⟨j', rfl⟩ := Fin.eq_self_or_eq_succAbove p j
  · obtain ⟨hc, l', rfl⟩ := omit_value hl hp
    exact fun e ↦ hi l' (not_isLevelZero_of_isBottom_le hl le_rfl) (hc.symm.trans e)
  · exact hi j' hj⟩

theorem omit_missCoord (hne : q ≠ p) (hq : ¬ IsBottom (vert x q))
    (hc : (vert x q).coord = (vert x p).coord) {j : Fin (m + 1)}
    (hx : x ∉ (missCoord m n j).obj _) :
    (nerve (Pos m n)).δ p x ∉ (missCoord m n j).obj _ := fun h ↦ hx fun l i e he ↦ by
  obtain rfl | ⟨l', rfl⟩ := Fin.eq_self_or_eq_succAbove p l
  · obtain ⟨q', rfl⟩ := (Fin.eq_self_or_eq_succAbove l q).resolve_left hne
    rw [he] at hc
    cases hqv : vert x (l.succAbove q') with
    | up j' i' e' =>
      rw [hqv] at hc
      obtain rfl : j' = j := hc
      exact h q' i' e' hqv
    | bot i' =>
      rw [hqv] at hq
      exact hq trivial
  · exact h l' i e he

end

/-- The first parts, with the chains missing one of some given vertices on the left, are inner
anodyne. -/
theorem firstParts_data {ι : Type} (c : ι → Fin (m + 1)) :
    NerveInsertion.Data IsBottom IsMid
      (⨆ i : Fin 3 ⊕ ι, Sum.elim (firstParts m n) (fun i ↦ missCoord m n (c i)) i :
        (nerve (Pos m n)).Subcomplex) :=
  data (fun _ _ hx ↦
      exists_bot_zero (notMem_iSup.1 hx (.inl 0)) (notMem_iSup.1 hx (.inl 1)))
    fun _ _ _ _ _ hx hl hp hne hq hc ↦ notMem_iSup.2 fun i ↦ match i with
      | .inl 0 => omit_top hl hp
      | .inl 1 => omit_low hp (notMem_iSup.1 hx (.inl 1))
      | .inl 2 => omit_miss hl hp (notMem_iSup.1 hx (.inl 2))
      | .inr i => omit_missCoord hne hq hc (notMem_iSup.1 hx (.inr i))

/-- The second parts, with the chains missing one of some given vertices on the left, are inner
anodyne. -/
theorem secondParts_data {ι : Type} (c : ι → Fin (m + 1)) :
    NerveInsertion.Data IsBottom IsMid
      (⨆ i : Fin 3 ⊕ ι, Sum.elim (secondParts m n) (fun i ↦ missCoord m n (c i)) i :
        (nerve (Pos m n)).Subcomplex) :=
  data (fun _ _ hx ↦
      exists_bot_zero (notMem_iSup.1 hx (.inl 0)) (notMem_iSup.1 hx (.inl 1)))
    fun _ _ _ _ _ hx hl hp hne hq hc ↦ notMem_iSup.2 fun i ↦ match i with
      | .inl 0 => omit_top hl hp
      | .inl 1 => omit_low hp (notMem_iSup.1 hx (.inl 1))
      | .inl 2 => omit_missLow hl hp (notMem_iSup.1 hx (.inl 2))
      | .inr i => omit_missCoord hne hq hc (notMem_iSup.1 hx (.inr i))

end Canon.RelativeJoin
