/-
Descent for equivalences of complexes of functors along an endofunctor.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.FunctorComplex
import Mathlib.Tactic.Abel

/-!
# Descent by iterated mapping cones

Let `T` be an endofunctor with natural maps `E → T E` and `T (T E) → T E`.  If a complex of functors
`G` is exact in low degrees after every number of mapping cones along `E → T E`, then `G` satisfies
descent: a morphism `f` that is an equivalence in degrees below `n` after `T`, `T²`, … is injective
in degree `n` on the classes that die after `T`.

## Main results

* `EtaleCohomology.FunctorComplex.exists_of_isEquivAt`: descent.
-/

open CategoryTheory

universe w v₁ u₁

namespace StatementNotions.EtaleCohomology.FunctorComplex

variable {C : Type u₁} [Category.{v₁} C] {G : FunctorComplex.{w} C} {n : ℤ} {T : C ⥤ C}
  (η : 𝟭 C ⟶ T) {E E' : C} {f : E ⟶ E'}

/-- Equivalences after a mapping cone, in terms of elements. -/
lemma isEquivAt_cone_iff : (G.cone η).IsEquivAt n f ↔
    ∀ (x : G.obj (n + 1 + 1 + 1) E) (x' : G.obj (n + 1 + 1) (T.obj E)) (y : G.obj (n + 1 + 1) E')
      (y' : G.obj (n + 1) (T.obj E')), G.d _ _ x = 0 → G.map _ (toObj η E) x = G.d _ _ x' →
      G.map _ f x = G.d _ _ y → G.map _ (T.map f) x' = G.map _ (toObj η E') y - G.d _ _ y' →
      ∃ w w' v v', G.d _ _ w = x ∧ G.map _ (toObj η E) w - G.d _ _ w' = x' ∧
        G.map _ f w - G.d _ _ v = y ∧
        G.map _ (T.map f) w' - (G.map _ (toObj η E') v - G.d _ _ v') = y' := by
  refine ⟨fun h x x' y y' h1 h2 h3 h4 ↦ ?_, fun h x y hx hy ↦ ?_⟩
  · obtain ⟨w, v, h, h'⟩ := h (x, x') (y, y') (Prod.ext h1 (sub_eq_zero.2 h2)) (Prod.ext h3 h4)
    exact ⟨w.1, w.2, v.1, v.2, congr_arg Prod.fst h, congr_arg Prod.snd h, congr_arg Prod.fst h',
      congr_arg Prod.snd h'⟩
  · obtain ⟨w, w', v, v', h1, h2, h3, h4⟩ := h x.1 x.2 y.1 y.2 (congr_arg Prod.fst hx)
      (sub_eq_zero.1 (congr_arg Prod.snd hx)) (congr_arg Prod.fst hy) (congr_arg Prod.snd hy)
    exact ⟨(w, w'), (v, v'), Prod.ext h1 h2, Prod.ext h3 h4⟩

/-- An equivalence after a mapping cone from an equivalence after `T` and solutions in the first
components. -/
private lemma isEquivAt_cone_of (h : G.IsEquivAt n (T.map f))
    (H : ∀ (x : G.obj (n + 1 + 1 + 1) E) (x' : G.obj (n + 1 + 1) (T.obj E))
      (y : G.obj (n + 1 + 1) E') (y' : G.obj (n + 1) (T.obj E')), G.d _ _ x = 0 →
      G.map _ (toObj η E) x = G.d _ _ x' →
      G.map _ f x = G.d _ _ y → G.map _ (T.map f) x' = G.map _ (toObj η E') y - G.d _ _ y' →
      ∃ w v, G.d _ _ w = x ∧ G.map _ f w - G.d _ _ v = y) : (G.cone η).IsEquivAt n f := by
  refine (isEquivAt_cone_iff η).2 fun x x' y y' h1 h2 h3 h4 ↦ ?_
  obtain ⟨w, v, hw, hv⟩ := H x x' y y' h1 h2 h3 h4
  obtain ⟨w', v', hw', hv'⟩ := h (G.map _ (toObj η E) w - x') (G.map _ (toObj η E') v + y')
    (by rw [map_sub, d_map, hw, h2, sub_self]) (by
      rw [map_sub, h4, ← hv, map_sub, map_add, ← map_comp, ← map_comp, toObj_naturality, d_map]
      abel)
  exact ⟨w, w', v, -v', hw, by rw [hw', sub_sub_cancel], hv, by
    rw [map_neg, sub_neg_eq_add, ← sub_sub, sub_right_comm, hv', add_sub_cancel_left]⟩

/-- Mapping cones preserve equivalences. -/
lemma IsEquivAt.cone (h : G.IsEquivAt (n + 1) f) (h' : G.IsEquivAt n (T.map f)) :
    (G.cone η).IsEquivAt n f :=
  isEquivAt_cone_of η h' fun x _ y _ h1 _ h3 _ ↦ h x y h1 h3

/-- If `E → T E` and `E' → T E'` have compatible retractions, the mapping cones are equivalent where
`T E` and `T E'` are. -/
lemma IsEquivAt.cone_of_retraction (h : G.IsEquivAt n (T.map f)) {σ : T.obj E ⟶ E}
    {σ' : T.obj E' ⟶ E'} (hσ : toObj η E ≫ σ = 𝟙 E) (hσ' : toObj η E' ≫ σ' = 𝟙 E')
    (hf : σ ≫ f = T.map f ≫ σ') : (G.cone η).IsEquivAt n f :=
  isEquivAt_cone_of η h fun x x' y y' _ h2 _ h4 ↦ ⟨G.map _ σ x', -G.map _ σ' y', by
    rw [d_map, ← h2, ← map_comp, hσ, map_id], by
    rw [← map_comp, hf, map_comp, h4, map_sub, ← map_comp, hσ', map_id, map_neg, d_map,
      sub_neg_eq_add, sub_add_cancel]⟩

/-- A class that dies after `T` is zero if the mapping cones are equivalent. -/
lemma IsEquivAt.exists_of_cone (h : (G.cone η).IsEquivAt n f) {x : G.obj (n + 1 + 1 + 1) E}
    {y : G.obj (n + 1 + 1) E'} (hx : G.d _ _ x = 0) (hy : G.map _ f x = G.d _ _ y)
    {u : G.obj (n + 1 + 1) (T.obj E)} {v : G.obj (n + 1) (T.obj E')}
    (hu : G.d _ _ u = G.map _ (toObj η E) x)
    (hv : G.map _ (T.map f) u - G.d _ _ v = G.map _ (toObj η E') y) :
    ∃ w v, G.d _ _ w = x ∧ G.map _ f w - G.d _ _ v = y := by
  obtain ⟨w, -, v', -, h1, -, h2, -⟩ := (isEquivAt_cone_iff η).1 h x u y (-v) hx hu.symm hy
    (by rw [map_neg, sub_neg_eq_add, ← hv, sub_add_cancel])
  exact ⟨w, v', h1, h2⟩

/-- Iterated mapping cones along `E → T E`. -/
def cones (G : FunctorComplex.{w} C) : ℕ → FunctorComplex.{w} C
  | 0 => G
  | m + 1 => (cones G m).cone η

/-- Iterated mapping cones preserve equivalences. -/
lemma IsEquivAt.cones {P : MorphismProperty C} (hP : ∀ ⦃E E' : C⦄ (f : E ⟶ E'), P f → P (T.map f))
    (hG : ∀ ⦃E E' : C⦄ (f : E ⟶ E'), P f → ∀ j ≤ n, G.IsEquivAt j f) (m : ℕ) {j : ℤ}
    (hj : j + m ≤ n) (hf : P f) : (G.cones η m).IsEquivAt j f := by
  induction m generalizing E E' j with
  | zero => exact hG f hf j (by simpa using hj)
  | succ m ih =>
    push_cast at hj
    exact (ih (by omega) hf).cone η (ih (by omega) (hP f hf))

/-- Descent: if iterated mapping cones of `G` are equivalent in low degrees and `T f`, `T² f`, … are
equivalences in degrees up to `n + 1`, then a class of `f` in degree `n + 2` that dies after `T` is
zero. -/
theorem exists_of_isEquivAt (μ : ∀ E, T.obj (T.obj E) ⟶ T.obj E)
    (hμ : ∀ E, toObj η (T.obj E) ≫ μ E = 𝟙 _)
    (hμ' : ∀ ⦃E E' : C⦄ (f : E ⟶ E'), μ E ≫ T.map f = T.map (T.map f) ≫ μ E')
    {P : MorphismProperty C} (hP : ∀ ⦃E E' : C⦄ (f : E ⟶ E'), P f → P (T.map f))
    (hG : ∀ ⦃E E' : C⦄ (f : E ⟶ E'), P f → ∀ j ≤ n, G.IsEquivAt j f) (hf : P (T.map f)) {n₀ : ℤ}
    (hlow : ∀ (m : ℕ), ∀ j ≤ n₀, (G.cones η m).IsEquivAt j f) {x : G.obj (n + 1 + 1 + 1) E}
    {y : G.obj (n + 1 + 1) E'} (hx : G.d _ _ x = 0) (hy : G.map _ f x = G.d _ _ y)
    {u : G.obj (n + 1 + 1) (T.obj E)} {v : G.obj (n + 1) (T.obj E')}
    (hu : G.d _ _ u = G.map _ (toObj η E) x)
    (hv : G.map _ (T.map f) u - G.d _ _ v = G.map _ (toObj η E') y) :
    ∃ w v, G.d _ _ w = x ∧ G.map _ f w - G.d _ _ v = y := by
  have key (k : ℕ) : ∀ (m : ℕ) (j : ℤ), j + m = n → j ≤ n₀ + k →
      (G.cones η (m + 1)).IsEquivAt j f := by
    induction k with
    | zero => exact fun m j _ hj ↦ hlow _ j (by simpa using hj)
    | succ k ih =>
      intro m j hm hj
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      push_cast at hj
      have h := ih (m + 1) i (by push_cast; omega) (by omega)
      have h' : (G.cones η (m + 1)).IsEquivAt (i + 1) (T.map f) :=
        (IsEquivAt.cones η hP hG m hm.le (hP _ hf)).cone_of_retraction η (hμ E) (hμ E') (hμ' f)
      intro x y hx hy
      obtain ⟨u, v, hu, hv⟩ := h' (map _ _ (toObj η E) x) (map _ _ (toObj η E') y)
        (by rw [d_map, hx, map_zero])
        (by rw [← map_comp, ← toObj_naturality, map_comp, hy, d_map])
      exact h.exists_of_cone η hx hy hu hv
  exact (key (n - n₀).toNat 0 n (by simp) (by omega)).exists_of_cone η hx hy hu hv

end StatementNotions.EtaleCohomology.FunctorComplex
