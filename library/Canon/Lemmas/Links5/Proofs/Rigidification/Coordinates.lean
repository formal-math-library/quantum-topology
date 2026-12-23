/-
Coordinates of a cube and chains of sets of vertices.
-/
import Canon.Bordism.Higher.CobordismHypothesisModels.Proofs.CoherentLimits.CoherentLimitInitial
import Canon.Published5.CoherentRigidification

/-!
# Coordinates of a cube and chains of sets of vertices

A simplex of the cube `Δ[1]ⁿ` is a chain of sets of vertices of `[n]` that contain the last vertex:
the coordinate of a vertex tells from where on it belongs to the sets.

## Main definitions

* `Links5.Rigidification.stops`: the chain of sets of a simplex of the cube.
* `Links5.Rigidification.coords`: the simplex of the cube of a chain of sets.
-/

open CategoryTheory Opposite Simplicial CobordismGeneral.CoherentLimits Published5

namespace Links5.Rigidification

variable {q : SimplexCategoryᵒᵖ}

/-- The sets of the last vertex and of the vertices at which the coordinate is `1`. -/
def stops (n : ℕ) (t : ℕ → (Δ[1] : SSet.{0}).obj q) :
    Fin (q.unop.len + 1) →o ConePaths.{0} (Fin.last n) where
  toFun l := ⟨{i | i = Fin.last n ∨ SSet.stdSimplex.asOrderHom (t i) l = 1}, .inl rfl,
    fun i _ => Fin.le_last i⟩
  monotone' _ _ h i := Or.imp_right fun hi => le_antisymm (Fin.le_last _)
    (hi.symm.trans_le ((SSet.stdSimplex.asOrderHom (t i)).monotone h))

/-- The vertices of the sets. -/
theorem mem_stops {n : ℕ} {t : ℕ → (Δ[1] : SSet.{0}).obj q} {l : Fin (q.unop.len + 1)}
    {i : Fin (n + 1)} : i ∈ (stops n t l).1 ↔
      i = Fin.last n ∨ SSet.stdSimplex.asOrderHom (t i) l = 1 :=
  Iff.rfl

/-- The first coordinate tells whether the first vertex belongs to the set. -/
theorem stops_succ (n : ℕ) (t : ℕ → (Δ[1] : SSet.{0}).obj q) (l : Fin (q.unop.len + 1)) :
    stops (n + 1) t l =
      (stops n (fun i => t (i + 1)) l).prepend (SSet.stdSimplex.asOrderHom (t 0) l) := by
  refine ConePaths.ext (Set.ext fun i => ?_)
  change i = Fin.last (n + 1) ∨ _ ↔ i ∈ Fin.succ '' _ ∨ i = 0 ∧ _
  cases i using Fin.cases with
  | zero =>
    refine (or_iff_right (Fin.last_pos (n := n)).ne).trans
      ((or_iff_right fun h => ?_).trans (and_iff_right rfl)).symm
    exact Fin.succ_ne_zero _ h.choose_spec.2
  | succ i =>
    rw [(Fin.succ_injective _).mem_set_image, mem_stops, ← Fin.succ_last, Fin.succ_inj]
    exact (or_iff_left fun h => Fin.succ_ne_zero i h.1).symm

/-- The sets of the vertices are extended along an extended monotone map. -/
theorem stops_extend {m' m : ℕ} {θ : Fin (m' + 1) →o Fin (m + 1)}
    {T : Fin (q.unop.len + 1) →o Paths (θ (Fin.last m')) (Fin.last m)}
    {t t' : ℕ → (Δ[1] : SSet.{0}).obj q} (h₀ : t 0 = t' 0)
    (h : stops m (fun i => t (i + 1)) =
      coneCompChain (coneMapChain θ (stops m' fun i => t' (i + 1))) T) :
    stops (m + 1) t =
      coneCompChain (coneMapChain (extendHom θ) (stops (m' + 1) t')) (mapChain (succHom m) T) :=
  OrderHom.ext _ _ <| funext fun l => by
    rw [stops_succ, h, h₀]
    exact (ConePaths.prepend_comp_map θ _ (T l) _).trans (congrArg (fun x =>
      (x.map (extendHom θ)).comp ((T l).map (succHom m))) (stops_succ m' t' l).symm)

/-- The monotone map that repeats the first value. -/
def collapseHom (n : ℕ) : Fin (n + 2) →o Fin (n + 1) where
  toFun := Fin.cases 0 id
  monotone' i j h := by
    cases i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd h (by simp)
      | succ j => exact Fin.succ_le_succ_iff.1 h

/-- The maximum of the first two coordinates tells whether one of the first two vertices belongs to
the set. -/
theorem stops_merge (n k : ℕ) (t : ℕ → (Δ[1] : SSet.{0}).obj q) :
    stops n (fun i => merge k t (k + i)) =
      coneCompChain (coneMapChain (collapseHom n) (stops (n + 1) fun i => t (k + i)))
        (constChain (Paths.refl (Fin.last n))) := by
  refine OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.ext fun i => ?_))
  change i = Fin.last n ∨ SSet.stdSimplex.asOrderHom (merge k t (k + i)) l = 1 ↔
    i ∈ collapseHom n '' (stops (n + 1) (fun i => t (k + i)) l).1 ∨ i = Fin.last n
  have h : i ∈ collapseHom n '' (stops (n + 1) (fun i => t (k + i)) l).1 ↔
      (i = Fin.last n ∨ SSet.stdSimplex.asOrderHom (t (k + (i + 1))) l = 1) ∨
        i = 0 ∧ SSet.stdSimplex.asOrderHom (t k) l = 1 := by
    rw [stops_succ]
    constructor
    · rintro ⟨_, ⟨j, hj, rfl⟩ | ⟨rfl, h⟩, rfl⟩
      exacts [.inl hj, .inr ⟨rfl, h⟩]
    · rintro (h | ⟨rfl, h⟩)
      exacts [⟨i.succ, .inl ⟨i, h, rfl⟩, rfl⟩, ⟨0, .inr ⟨rfl, h⟩, rfl⟩]
  rw [h]
  obtain ⟨_ | i, hi⟩ := i
  · have h : SSet.stdSimplex.asOrderHom (merge k t k) l = 1 ↔
        SSet.stdSimplex.asOrderHom (t k) l = 1 ∨ SSet.stdSimplex.asOrderHom (t (k + 1)) l = 1 := by
      rw [merge, if_neg (Nat.lt_irrefl k), if_pos rfl]
      exact (by decide : ∀ a b : Fin 2, a ⊔ b = 1 ↔ a = 1 ∨ b = 1) _ _
    simp only [Nat.add_zero, h, Fin.zero_eta, true_and, Nat.zero_add]
    tauto
  · have h : merge k t (k + (i + 1)) = t (k + (i + 1 + 1)) :=
      (if_neg (by omega)).trans (if_neg (by omega))
    simp only [h, Fin.ext_iff, Fin.val_zero, Nat.succ_ne_zero, false_and, or_false]
    tauto

/-- Where the first two vertices are equal, the coordinate of the second does not matter. -/
theorem mapChain_collapseHom (n : ℕ) (t : ℕ → (Δ[1] : SSet.{0}).obj q) :
    mapChain (collapseHom (n + 1)) ((shiftHom (n + 1)).app q (stops (n + 1) t)) =
      (shiftHom n).app q (stops n (skip 0 t)) := by
  refine OrderHom.ext _ _ (funext fun l => Paths.ext (Set.ext fun i => ?_))
  change i ∈ collapseHom (n + 1) '' insert 0 (Fin.succ '' (stops (n + 1) t l).1) ↔
    i = 0 ∨ i ∈ Fin.succ '' (stops n (skip 0 t) l).1
  rw [stops_succ]
  constructor
  · rintro ⟨_, rfl | ⟨_, ⟨j, hj, rfl⟩ | ⟨rfl, -⟩, rfl⟩, rfl⟩
    exacts [.inl rfl, .inr ⟨j, hj, rfl⟩, .inl rfl]
  · rintro (rfl | ⟨j, hj, rfl⟩)
    exacts [⟨0, .inl rfl, rfl⟩, ⟨j.succ.succ, .inr ⟨j.succ, .inl ⟨j, hj, rfl⟩, rfl⟩, rfl⟩]

open Classical in
/-- The coordinates of a chain of sets: they are `1` at the elements. -/
noncomputable def coords {n : ℕ} (s : Fin (q.unop.len + 1) →o ConePaths (Fin.last n)) (i : ℕ) :
    (Δ[1] : SSet.{0}).obj q :=
  SSet.stdSimplex.objMk ⟨fun l => if ∃ j ∈ (s l).1, (j : ℕ) = i then 1 else 0, fun l l' h => by
    dsimp only
    split_ifs with h₁ h₂
    exacts [le_rfl, (h₂ (h₁.imp fun _ hj => ⟨s.monotone h hj.1, hj.2⟩)).elim, Fin.zero_le _,
      le_rfl]⟩

/-- The coordinates are `1` at the elements. -/
theorem coords_eq_one {n : ℕ} {s : Fin (q.unop.len + 1) →o ConePaths (Fin.last n)} {i : ℕ}
    {l : Fin (q.unop.len + 1)} :
    SSet.stdSimplex.asOrderHom (coords s i) l = 1 ↔ ∃ j ∈ (s l).1, (j : ℕ) = i := by
  classical
  change (if _ then (1 : Fin 2) else 0) = 1 ↔ _
  split_ifs with h
  exacts [iff_of_true rfl h, iff_of_false Fin.zero_ne_one h]

/-- A chain of sets is that of its coordinates. -/
theorem stops_coords {n : ℕ} (s : Fin (q.unop.len + 1) →o ConePaths (Fin.last n)) :
    stops n (coords s) = s := by
  refine OrderHom.ext _ _ (funext fun l => ConePaths.ext (Set.ext fun i => ?_))
  rw [mem_stops, coords_eq_one]
  constructor
  · rintro (rfl | ⟨j, hj, h⟩)
    exacts [(s l).2.1, Fin.ext h ▸ hj]
  · exact fun h => .inr ⟨i, h, rfl⟩

/-- The coordinates of the chain of sets of a simplex. -/
theorem coords_stops {n : ℕ} (t : ℕ → (Δ[1] : SSet.{0}).obj q) {i : ℕ} (hi : i < n) :
    coords (stops n t) i = t i := by
  refine SSet.stdSimplex.ext (d := q.unop.len) _ _ fun l =>
    (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b) _ _ (coords_eq_one.trans ?_)
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact hj.resolve_left fun h => hi.ne (congrArg Fin.val h)
  · exact fun h => ⟨⟨i, hi.trans n.lt_succ_self⟩, .inr h, rfl⟩

/-- A monotone map that does not take the first value. -/
theorem exists_succHom_comp {m' m : ℕ} {θ : Fin (m' + 1) →o Fin (m + 2)} (h : θ 0 ≠ 0) :
    ∃ η : Fin (m' + 1) →o Fin (m + 1), θ = (succHom m).comp η := by
  have h' (i : Fin (m' + 1)) : θ i ≠ 0 := fun hi =>
    h (le_antisymm (hi ▸ θ.monotone (Fin.zero_le i)) (Fin.zero_le _))
  exact ⟨⟨fun i => (θ i).pred (h' i), fun i j hij => Fin.pred_le_pred_iff.2 (θ.monotone hij)⟩,
    OrderHom.ext _ _ (funext fun i => (Fin.succ_pred _ (h' i)).symm)⟩

/-- A monotone map that takes the first value only once. -/
theorem exists_extendHom {m' m : ℕ} {θ : Fin (m' + 2) →o Fin (m + 2)} (h₀ : θ 0 = 0)
    (h₁ : θ 1 ≠ 0) : ∃ η : Fin (m' + 1) →o Fin (m + 1), θ = extendHom η := by
  obtain ⟨η, hη⟩ := exists_succHom_comp (θ := θ.comp (succHom m')) h₁
  refine ⟨η, OrderHom.ext _ _ (funext fun i => ?_)⟩
  cases i using Fin.cases with
  | zero => exact h₀
  | succ i => exact DFunLike.congr_fun hη i

/-- A monotone map with two equal first values. -/
theorem eq_comp_collapseHom {m' m : ℕ} {θ : Fin (m' + 2) →o Fin (m + 1)} (h : θ 0 = θ 1) :
    θ = (θ.comp (succHom m')).comp (collapseHom m') := by
  refine OrderHom.ext _ _ (funext fun i => ?_)
  cases i using Fin.cases with
  | zero => exact h
  | succ i => rfl

/-- A chain of paths between successors. -/
theorem exists_mapChain {k m : ℕ} {i j : Fin (m + 1)} (T : Fin k →o Paths i.succ j.succ) :
    ∃ S : Fin k →o Paths i j, T = mapChain (succHom m) S := by
  refine ⟨⟨fun l => ⟨{v | v.succ ∈ (T l).1}, (T l).2.1, (T l).2.2.1, fun v hv =>
    ⟨Fin.succ_le_succ_iff.1 ((T l).2.2.2 hv).1, Fin.succ_le_succ_iff.1 ((T l).2.2.2 hv).2⟩⟩,
      fun l l' h v hv => T.monotone h hv⟩, OrderHom.ext _ _ (funext fun l => Paths.ext ?_)⟩
  refine Set.ext fun v => ⟨fun hv => ?_, ?_⟩
  · obtain ⟨v, rfl⟩ := Fin.exists_succ_eq.2 fun h : v = 0 =>
      absurd (h ▸ ((T l).2.2.2 hv).1 : i.succ ≤ 0) (by simp)
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact hv

/-- A path with or without the new first element determines both. -/
theorem prepend_inj {n : ℕ} {x y : ConePaths (Fin.last n)} {s s' : Fin 2}
    (h : x.prepend s = y.prepend s') : x = y ∧ s = s' := by
  have h (i : Fin (n + 2)) : i ∈ Fin.succ '' x.1 ∨ i = 0 ∧ s = 1 ↔
      i ∈ Fin.succ '' y.1 ∨ i = 0 ∧ s' = 1 := Set.ext_iff.1 (congrArg ConePaths.val h) i
  refine ⟨ConePaths.ext (Set.ext fun i => ?_), ?_⟩
  · simpa [Fin.succ_ne_zero] using h i.succ
  · have := h 0
    simp only [Set.mem_image, Fin.succ_ne_zero, and_false, exists_false, true_and, false_or] at this
    exact (by decide : ∀ a b : Fin 2, (a = 1 ↔ b = 1) → a = b) _ _ this

/-- A path through a monotone map that does not take the first value. -/
theorem comp_succHom_comp {m' m : ℕ} (η : Fin (m' + 1) →o Fin (m + 1))
    (x : ConePaths (Fin.last m')) (p : Paths (η (Fin.last m')) (Fin.last m)) :
    ConePaths.comp (j := Fin.last (m + 1)) (x.map ((succHom m).comp η)) (p.map (succHom m)) =
      ((x.map η).comp p).prepend 0 := by
  apply ConePaths.ext
  change (Fin.succ ∘ η) '' x.1 ∪ Fin.succ '' p.1 =
    Fin.succ '' (η '' x.1 ∪ p.1) ∪ {l | l = 0 ∧ (0 : Fin 2) = 1}
  simp [Set.image_union, Set.image_image]

end Links5.Rigidification
