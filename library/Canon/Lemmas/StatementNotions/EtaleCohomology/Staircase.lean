/-
Amitsur complexes of a pointed endofunctor and the passage from local to global exactness.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.FunctorComplex
import Mathlib.Tactic.Abel

/-!
# Amitsur complexes of a pointed endofunctor

An endofunctor `T` of a category with a natural map `E → T E`, for example the extension of scalars
to a covering algebra, gives for each functor `G` to abelian groups and each object `E` the Amitsur
complex `G E → G (T E) → G (T² E) → ⋯`.  It is exact when `G(E) → G(T E)` has a natural retraction.
For a complex of such functors that is exact in lower degrees on the objects `T^q E`, a cocycle at
`E` is a coboundary as soon as it is one at `T E`.

## Main results

* `EtaleCohomology.FunctorComplex.amitsur_amitsur`, `exists_amitsur_eq`: the Amitsur complex and
  its exactness.
* `EtaleCohomology.FunctorComplex.exists_d_eq_of_map`: coboundaries at `T E` are coboundaries at
  `E`.
-/

open CategoryTheory

namespace StatementNotions.EtaleCohomology.FunctorComplex

universe w v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {T : C ⥤ C} (η : 𝟭 C ⟶ T)

/-- The object `T^q E`. -/
def power (T : C ⥤ C) (E : C) : ℕ → C
  | 0 => E
  | q + 1 => T.obj (power T E q)

/-- The natural map `G(E) → G(T E)`. -/
def mapToObj (G : C ⥤ AddCommGrpCat.{w}) : G ⟶ T ⋙ G where
  app E := G.map (toObj η E)
  naturality _ _ f := by
    rw [Functor.comp_map, ← G.map_comp, ← G.map_comp, toObj_naturality]

/-- The differential `G (T^q E) → G (T^(q+1) E)` of the Amitsur complex: the alternating sum of the
maps that insert `T` at one of the `q + 1` places. -/
def amitsur : ∀ (q : ℕ) (G : C ⥤ AddCommGrpCat.{w}) (E : C),
    G.obj (power T E q) →+ G.obj (power T E (q + 1))
  | 0, G, E => ((mapToObj η G).app E).hom
  | q + 1, G, E =>
    let a : G.obj (power T E (q + 1)) →+ G.obj (power T E (q + 2)) := ((mapToObj η G).app _).hom
    let b : G.obj (power T E (q + 1)) →+ G.obj (power T E (q + 2)) := amitsur q (T ⋙ G) E
    a - b

variable {η} {G H : C ⥤ AddCommGrpCat.{w}}

/-- The Amitsur differential is natural in the functor. -/
theorem amitsur_naturality (φ : G ⟶ H) (q : ℕ) (E : C) (x : G.obj (power T E q)) :
    amitsur η q H E ((φ.app _).hom x) = (φ.app _).hom (amitsur η q G E x) := by
  induction q generalizing G H with
  | zero => exact (ConcreteCategory.congr_hom (φ.naturality (toObj η E)) x).symm
  | succ q ih =>
    refine (congr_arg₂ (· - ·) ?_ ?_).trans (map_sub (φ.app (power T E (q + 2))).hom _ _).symm
    · exact (ConcreteCategory.congr_hom (φ.naturality (toObj η (power T E (q + 1)))) x).symm
    · exact ih (Functor.whiskerLeft T φ) x

/-- The Amitsur complex is a complex. -/
theorem amitsur_amitsur (q : ℕ) (E : C) (x : G.obj (power T E q)) :
    amitsur η (q + 1) G E (amitsur η q G E x) = 0 := by
  induction q generalizing G with
  | zero => exact sub_eq_zero.2 (amitsur_naturality (mapToObj η G) 0 E x).symm
  | succ q ih =>
    refine Eq.trans ?_ (ih (G := T ⋙ G) x)
    refine (congr_arg (· - amitsur η (q + 1) (T ⋙ G) E (amitsur η (q + 1) G E x))
      (amitsur_naturality (mapToObj η G) (q + 1) E x).symm).trans ?_
    refine (map_sub (amitsur η (q + 1) (T ⋙ G) E) _ _).symm.trans (congr_arg _ ?_)
    exact sub_sub_cancel _ _

/-- The Amitsur complex of a functor with a natural retraction is exact. -/
theorem exists_amitsur_eq (r : T ⋙ G ⟶ G) (hr : mapToObj η G ≫ r = 𝟙 G) (q : ℕ) {E : C}
    {y : G.obj (power T E (q + 1))} (hy : amitsur η (q + 1) G E y = 0) :
    ∃ x, amitsur η q G E x = y := by
  refine ⟨(r.app (power T E q)).hom y, ?_⟩
  rw [amitsur_naturality r q E y]
  have h := congr_arg (r.app (power T E (q + 1))).hom (sub_eq_zero.1 hy)
  exact h.symm.trans (ConcreteCategory.congr_hom (congr_arg (fun f ↦ f.app _) hr) y)

/-- The Amitsur complex of a functor with a natural retraction is exact at the first place. -/
theorem amitsur_zero_injective (r : T ⋙ G ⟶ G) (hr : mapToObj η G ≫ r = 𝟙 G) (E : C) :
    Function.Injective (amitsur η 0 G E) :=
  Function.LeftInverse.injective (g := (r.app E).hom)
    fun x ↦ ConcreteCategory.congr_hom (congr_arg (fun f ↦ f.app E) hr) x

section Staircase

variable {G : FunctorComplex.{w} C} (r : ∀ n, T ⋙ G.X n ⟶ G.X n)
  (hr : ∀ n, mapToObj η (G.X n) ≫ r n = 𝟙 _) {E : C}

lemma d_amitsur (n : ℤ) (q : ℕ) (x : G.obj n (power T E q)) :
    G.d n _ (amitsur η q (G.X n) E x) = amitsur η q (G.X (n + 1)) E (G.d n _ x) :=
  (amitsur_naturality (G.differential n) q E x).symm

include hr

/-- The steps of the staircase. -/
private theorem exists_of_amitsur_eq {n₀ n : ℤ} (hn : n₀ ≤ n)
    (h0 : ∀ (E : C) (x : G.obj n₀ E), x = 0)
    (h : ∀ j < n, ∀ q, G.IsExactAt j (power T E (q + 2))) (q : ℕ)
    {y : G.obj (n + 1) (power T E (q + 1))} {u : G.obj n (power T E (q + 2))}
    (hy : amitsur η (q + 1) (G.X (n + 1)) E y = G.d n _ u) :
    ∃ x v, y = amitsur η q (G.X (n + 1)) E x + G.d n _ v := by
  induction n, hn using Int.leInduction generalizing q with
  | base =>
    obtain ⟨x, rfl⟩ := exists_amitsur_eq (r _) (hr _) q (by rw [hy, h0 _ u, map_zero])
    exact ⟨x, 0, by rw [map_zero, add_zero]⟩
  | succ n hn ih =>
    obtain ⟨u', hu'⟩ := h n (by omega) (q + 1) (amitsur η (q + 2) _ E u)
      (by rw [d_amitsur, ← hy, amitsur_amitsur])
    obtain ⟨w, v, rfl⟩ := ih (fun j hj ↦ h j (by omega)) (q + 1) hu'.symm
    rw [map_add, d_d, add_zero, d_amitsur, ← sub_eq_zero, ← map_sub] at hy
    obtain ⟨x, hx⟩ := exists_amitsur_eq (r _) (hr _) q hy
    exact ⟨x, w, by rw [hx, sub_add_cancel]⟩

private theorem exists_d_eq_of_amitsur_eq {n₀ n : ℤ} (hn : n₀ ≤ n)
    (h0 : ∀ (E : C) (x : G.obj n₀ E), x = 0)
    (h : ∀ j ≤ n, ∀ q, G.IsExactAt j (power T E (q + 2))) {z : G.obj (n + 1 + 1) (power T E 0)}
    {y : G.obj (n + 1) (power T E 1)} (hy : G.d _ _ y = amitsur η 0 _ E z) :
    ∃ x, G.d _ _ x = z := by
  obtain ⟨u, hu⟩ := h n le_rfl 0 (amitsur η 1 _ E y) (by rw [d_amitsur, hy, amitsur_amitsur])
  obtain ⟨x, v, rfl⟩ := exists_of_amitsur_eq r hr hn h0 (fun j hj ↦ h j hj.le) 0 hu.symm
  rw [map_add, d_d, add_zero, d_amitsur] at hy
  exact ⟨x, amitsur_zero_injective (r _) (hr _) E hy⟩

/-- A cocycle that becomes a coboundary after `T` is a coboundary, if the complex is exact in lower
degrees after `T²`, `T³`, …. -/
theorem exists_d_eq_of_map {n₀ n : ℤ} (hn : n₀ ≤ n) (h0 : ∀ (E : C) (x : G.obj n₀ E), x = 0)
    (h : ∀ j ≤ n, ∀ q, G.IsExactAt j (power T E (q + 2))) {z : G.obj (n + 1 + 1) E}
    {y : G.obj (n + 1) (T.obj E)} (hy : G.d _ _ y = G.map _ (toObj η E) z) :
    ∃ x, G.d _ _ x = z :=
  exists_d_eq_of_amitsur_eq r hr hn h0 h hy

end Staircase

end StatementNotions.EtaleCohomology.FunctorComplex
