import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve

/-!
# Chains of arrows as simplices of a nerve

A simplex of the nerve of a category is determined by its arrows between successive vertices; it
is degenerate when one of them is an identity, and a vertex can be inserted at a factorisation
of one of them.
-/

open CategoryTheory Simplicial

universe v w

namespace Canon.NerveChain

variable {C : Type w} [Category.{v} C] {k : ℕ}

/-- The arrow between successive vertices of a chain. -/
abbrev step (x : ComposableArrows C k) (i : Fin k) : Arrow C :=
  Arrow.mk (x.map (homOfLE (Fin.castSucc_le_succ i)))

theorem map_eq_eqToHom (x : ComposableArrows C k) {a b : Fin (k + 1)} (h : a = b) (f : a ⟶ b) :
    x.map f = eqToHom (congrArg x.obj h) := by
  subst h
  rw [Subsingleton.elim f (𝟙 a), x.map_id]
  rfl

theorem map_arrow (x : ComposableArrows C k) {a b a' b' : Fin (k + 1)} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) (f' : a' ⟶ b') : Arrow.mk (x.map f) = Arrow.mk (x.map f') := by
  subst ha hb
  rw [Subsingleton.elim f f']

/-- Chains with the same vertices and the same steps are equal. -/
theorem ext_step {x y : ComposableArrows C k} (h₀ : ∀ i, x.obj i = y.obj i)
    (h : ∀ i, step x i = step y i) : x = y := by
  refine ComposableArrows.ext h₀ fun i hi ↦ ?_
  obtain ⟨_, _, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 (h ⟨i, hi⟩)
  exact e

theorem step_δ_lt (x : ComposableArrows C (k + 1)) {p : Fin (k + 2)} {i : Fin k}
    (h : (i : ℕ) + 1 < p) : step ((nerve C).δ p x) i = step x i.castSucc :=
  map_arrow x (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega))
    ((Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)).trans rfl) _ _

theorem step_δ_ge (x : ComposableArrows C (k + 1)) {p : Fin (k + 2)} {i : Fin k}
    (h : (p : ℕ) ≤ i) : step ((nerve C).δ p x) i = step x i.succ :=
  map_arrow x ((Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)).trans
    (Fin.succ_castSucc i)) (Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)) _ _

/-- The face omitting a middle vertex composes the steps around it. -/
theorem step_δ_eq (x : ComposableArrows C (k + 1)) (i : Fin k) :
    step ((nerve C).δ i.succ.castSucc x) i =
      Arrow.mk (x.map (homOfLE (Fin.castSucc_le_succ i.castSucc)) ≫
        x.map (homOfLE (show i.castSucc.succ ≤ i.succ.succ by simp [Fin.le_def]))) := by
  rw [← Functor.map_comp]
  exact map_arrow x (Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]))
    (Fin.succAbove_of_le_castSucc _ _ le_rfl) _ _

/-- A chain with an identity step is the degeneracy of the face omitting its target. -/
theorem σ_δ_of_step (x : ComposableArrows C (k + 1)) (i : Fin (k + 1))
    (h : step x i = Arrow.mk (𝟙 (x.obj i.castSucc))) :
    (nerve C).σ i ((nerve C).δ i.succ x) = x := by
  obtain ⟨_, ht, e⟩ := (Arrow.mk_eq_mk_iff _ _).1 h
  -- the map collapsing `i.succ` onto `i.castSucc`, with identities as comparisons
  let φ : Fin (k + 2) → Fin (k + 2) := fun c ↦ i.succ.succAbove (i.predAbove c)
  have hφ : φ i.succ = i.castSucc := by
    simp only [φ, Fin.predAbove_succ_self, Fin.succAbove_succ_self]
  have hcmp : ∀ c, ∃ (hc : φ c ≤ c) (hobj : x.obj (φ c) = x.obj c),
      x.map (homOfLE hc) = eqToHom hobj := by
    intro c
    by_cases hc : c = i.succ
    · subst hc
      refine ⟨hφ.le.trans (Fin.castSucc_le_succ i), (congrArg x.obj hφ).trans ht.symm, ?_⟩
      rw [← homOfLE_comp hφ.le (Fin.castSucc_le_succ i), Functor.map_comp, e,
        map_eq_eqToHom x hφ]
      simp
    · have hc' : φ c = c := Fin.succ_succAbove_predAbove hc
      exact ⟨hc'.le, congrArg x.obj hc', map_eq_eqToHom x hc' _⟩
  choose hle hobj hmap using hcmp
  have key : ∀ {c d : Fin (k + 2)} (f : φ c ⟶ φ d) (g : c ⟶ d),
      Arrow.mk (x.map f) = Arrow.mk (x.map g) := by
    intro c d f g
    refine (Arrow.mk_eq_mk_iff _ _).2 ⟨hobj c, hobj d, ?_⟩
    rw [← cancel_mono (eqToHom (hobj d))]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rw [← hmap, ← hmap, ← x.map_comp, ← x.map_comp]
    rfl
  exact ext_step hobj fun j ↦ key _ _

/-- A chain is degenerate when one of its steps is an identity. -/
theorem mem_degenerate_of_step (x : ComposableArrows C (k + 1)) (i : Fin (k + 1))
    (h : step x i = Arrow.mk (𝟙 (x.obj i.castSucc))) :
    (x : (nerve C) _⦋k + 1⦌) ∈ (nerve C).degenerate (k + 1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ]
  exact Set.mem_iUnion.2 ⟨i, (nerve C).δ i.succ x, σ_δ_of_step x i h⟩

/-- A degenerate chain has an identity among its steps. -/
theorem exists_step_of_mem_degenerate {x : ComposableArrows C (k + 1)}
    (h : (x : (nerve C) _⦋k + 1⦌) ∈ (nerve C).degenerate (k + 1)) :
    ∃ i, step x i = Arrow.mk (𝟙 (x.obj i.castSucc)) := by
  rw [SSet.degenerate_eq_iUnion_range_σ] at h
  replace h := Set.mem_iUnion.1 h
  obtain ⟨i, y, rfl⟩ := h
  refine ⟨i, ?_⟩
  refine (map_arrow y rfl (show i.predAbove i.succ = i.predAbove i.castSucc by
    rw [Fin.predAbove_succ_self, Fin.predAbove_castSucc_self]) _ (𝟙 _)).trans ?_
  rw [y.map_id]
  rfl

/-- A chain is nondegenerate exactly when none of its steps is an identity. -/
theorem mem_nonDegenerate_iff {x : ComposableArrows C k} :
    (x : (nerve C) _⦋k⦌) ∈ (nerve C).nonDegenerate k ↔
      ∀ i, step x i ≠ Arrow.mk (𝟙 (x.obj i.castSucc)) := by
  cases k with
  | zero =>
    exact iff_of_true ((Set.ext_iff.1 (nerve C).nondegenerate_zero x).2 trivial) fun i ↦ i.elim0
  | succ k =>
    exact ((nerve C).mem_nonDegenerate_iff_notMem_degenerate x).trans
      ⟨fun h i hi ↦ h (mem_degenerate_of_step x i hi), fun h h' ↦
        (exists_step_of_mem_degenerate h').elim h⟩

theorem δ_precomp (x : ComposableArrows C (k + 1)) {c : C} (f : c ⟶ x.left) (p : Fin (k + 1)) :
    ((nerve C).δ p.succ.succ (x.precomp f) : ComposableArrows C (k + 1)) =
      ComposableArrows.precomp ((nerve C).δ p.succ x : ComposableArrows C k) f := by
  refine ext_step (fun i ↦ ?_) fun i ↦ ?_
  · cases i using Fin.cases with
    | zero => rfl
    | succ j => exact congrArg (x.precomp f).obj (Fin.succ_succAbove_succ p.succ j)
  · cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      exact map_arrow (x.precomp f) (a' := (p.succ.succAbove j.castSucc).succ)
        (b' := (p.succ.succAbove j.succ).succ) (Fin.succ_succAbove_succ p.succ _)
        (Fin.succ_succAbove_succ p.succ _)
        (homOfLE ((Fin.strictMono_succAbove p.succ.succ).monotone (Fin.castSucc_le_succ j.succ)))
        (homOfLE (Fin.succ_le_succ_iff.2 ((Fin.strictMono_succAbove p.succ).monotone
          (Fin.castSucc_le_succ j))))

/-- A vertex can be inserted at a factorisation of a step. -/
theorem exists_insert (x : ComposableArrows C k) (p : Fin k) {u : C}
    (a : x.obj p.castSucc ⟶ u) (b : u ⟶ x.obj p.succ)
    (h : a ≫ b = x.map (homOfLE (Fin.castSucc_le_succ p))) :
    ∃ y : ComposableArrows C (k + 1), (nerve C).δ p.castSucc.succ y = x ∧
      step y p.castSucc = Arrow.mk a ∧ step y p.succ = Arrow.mk b := by
  induction k with
  | zero => exact p.elim0
  | succ k ih =>
    obtain ⟨x₀, c, f, rfl⟩ := ComposableArrows.precomp_surjective x
    cases p using Fin.cases with
    | zero =>
      refine ⟨(x₀.precomp b).precomp a, ?_, rfl, rfl⟩
      refine ext_step (fun i ↦ ?_) fun i ↦ ?_
      · cases i using Fin.cases <;> rfl
      · cases i using Fin.cases with
        | zero => exact congrArg Arrow.mk h
        | succ j => rfl
    | succ q =>
      obtain ⟨y, hy, hya, hyb⟩ := ih x₀ q a b h
      have hl : x₀.left = y.left := (congrArg (fun z : ComposableArrows C k ↦ z.left) hy.symm :)
      refine ⟨y.precomp (f ≫ eqToHom hl), ?_, hya, hyb⟩
      refine (δ_precomp y _ q.castSucc).trans ?_
      refine ext_step (fun i ↦ ?_) fun i ↦ ?_
      · cases i using Fin.cases with
        | zero => rfl
        | succ j => exact congrArg (fun z : ComposableArrows C k ↦ z.obj j) hy
      · cases i using Fin.cases with
        | zero =>
          refine (Arrow.mk_eq_mk_iff _ _).2 ⟨rfl, hl.symm, ?_⟩
          show f ≫ eqToHom hl = 𝟙 c ≫ f ≫ eqToHom hl
          exact (Category.id_comp _).symm
        | succ j => exact congrArg (fun z : ComposableArrows C k ↦ step z j) hy

/-- A chain is determined by a face and the two steps at the vertex which the face omits. -/
theorem ext_insert {y y' : ComposableArrows C (k + 1)} {p : Fin k}
    (h : (nerve C).δ p.castSucc.succ y = (nerve C).δ p.castSucc.succ y')
    (h₁ : step y p.castSucc = step y' p.castSucc) (h₂ : step y p.succ = step y' p.succ) :
    y = y' := by
  refine ext_step (fun i ↦ ?_) fun i ↦ ?_
  · obtain rfl | ⟨j, rfl⟩ := Fin.eq_self_or_eq_succAbove p.castSucc.succ i
    · exact congrArg (fun a : Arrow C ↦ a.right) h₁
    · exact congrArg (fun z : ComposableArrows C k ↦ z.obj j) h
  · rcases lt_trichotomy (i : ℕ) p with hi | hi | hi
    · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.castSucc :=
        ⟨⟨i, lt_trans hi p.isLt⟩, rfl⟩
      have hj : (j : ℕ) + 1 < (p.castSucc.succ : Fin (k + 2)) := by simp at hi ⊢; omega
      rw [← step_δ_lt y hj, ← step_δ_lt y' hj, h]
    · obtain rfl : i = p.castSucc := Fin.ext hi
      exact h₁
    · by_cases hi' : (i : ℕ) = p + 1
      · obtain rfl : i = p.succ := Fin.ext hi'
        exact h₂
      · obtain ⟨j, rfl⟩ : ∃ j : Fin k, i = j.succ :=
          ⟨⟨i - 1, by omega⟩, Fin.ext (by simp; omega)⟩
        have hj : ((p.castSucc.succ : Fin (k + 2)) : ℕ) ≤ j := by simp at hi hi' ⊢; omega
        rw [← step_δ_ge y hj, ← step_δ_ge y' hj, h]

end Canon.NerveChain
