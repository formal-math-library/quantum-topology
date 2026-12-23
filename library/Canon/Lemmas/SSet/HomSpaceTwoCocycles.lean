import Canon.Lemmas.HigherCat.TwoCochains
import Canon.Lemmas.SSet.HomSpaceNerveCat

/-!
# Mapping spaces that are not discrete: cochains and cocycles with values in `Bool`

The simplicial set `twoCochains` of normalised `2`-cochains with values in `Bool` is
contractible, and its subcomplex `twoCocycles` of cocycles is the Eilenberg–MacLane space
`K(ℤ/2, 2)` without its group structure. Both have one vertex and one edge, so their mapping
spaces at the vertex have exactly one vertex; but the mapping space of `twoCochains` is
contractible without being discrete, and that of `twoCocycles` is connected without being
contractible. They separate the condition 'the mapping space is contractible' from 'it has a
vertex' and from 'it has a vertex and is connected'.

A map `Y ⟶ twoCochains` is the same as a function on the triangles of `Y` with values in `Bool`
that vanishes on the degenerate ones (`HigherCat.cochainOf`, `HigherCat.ofCochain`); such a
function extends by `false` along a monomorphism. A map to `twoCocycles` is one whose function
adds up to zero over the faces of every tetrahedron. On the prism `Δ[1] ⊗ Δ[2]`, cut into three
tetrahedra, this says that the values on the bottom and on the top triangle add up to the sum
of the values on the six triangles of the sides (`HigherCat.cochainOf_prism`). So a sphere
`∂Δ[2] ⟶ Map(v, v)` with odd sum over the sides has no filler: a filler is constant on the
bottom and on the top.

## Main definitions and results

* `HigherCat.TwoCochain.coboundary`, `HigherCat.twoCocycles`: the subcomplex of cocycles.
* `HigherCat.TwoCochain.coboundary_eq_false_of_not_injective`: the coboundary of a normalised
  cochain vanishes at the tetrahedra that are not injective.
* `HigherCat.nonempty_unique_twoCocycles_vertex`,
  `HigherCat.nonempty_unique_homSpace_twoCocycles_vertex`,
  `HigherCat.not_trivialFibrations_toUnit_homSpace_twoCocycles`: `K(ℤ/2, 2)` has one vertex, its
  mapping space at the vertex has one vertex and is not contractible.
* `HigherCat.quasicategory_twoCochains`,
  `HigherCat.trivialFibrations_toUnit_homSpace_twoCochains`,
  `HigherCat.exists_ne_edge_homSpace_twoCochains`: the simplicial set of all cochains is a
  quasi-category whose mapping spaces are contractible and not discrete.
-/

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Simplicial Opposite Limits

namespace HigherCat

variable {Y : SSet.{0}}

/-- The cochain of a map `f` to `twoCochains`: the function on the triangles `y` of the source
whose value is the value of the cochain `f y` of the triangle on the triangle itself. -/
def cochainOf (f : Y ⟶ twoCochains) (y : Y _⦋2⦌) : Bool :=
  (f.app (op ⦋2⦌) y).1 OrderHom.id

/-- The value of a map `f` to `twoCochains` at a simplex `y`, on a triangle `σ` of `y`, is the
value of the cochain of `f` on the face `σ` of `y`. -/
theorem app_val_eq_cochainOf (f : Y ⟶ twoCochains) {n : ℕ} (y : Y _⦋n⦌)
    (σ : Fin 3 →o Fin (n + 1)) :
    (f.app (op ⦋n⦌) y).1 σ = cochainOf f (Y.map (SimplexCategory.mkHom σ).op y) := by
  have := NatTrans.naturality_apply f (SimplexCategory.mkHom σ).op y
  unfold cochainOf
  rw [this]
  rfl

/-- Maps to `twoCochains` with the same cochain are equal. -/
theorem hom_ext_cochainOf {f g : Y ⟶ twoCochains} (h : ∀ y, cochainOf f y = cochainOf g y) :
    f = g := by
  ext m y
  induction m using Opposite.rec with | _ m
  induction m using SimplexCategory.rec with | _ n
  refine Subtype.ext (funext fun σ => ?_)
  exact (app_val_eq_cochainOf f y σ).trans ((h _).trans (app_val_eq_cochainOf g y σ).symm)

/-- The cochain of a composite `j ≫ f` is the cochain of `f` on the images under `j`. -/
theorem cochainOf_comp {Z : SSet.{0}} (j : Z ⟶ Y) (f : Y ⟶ twoCochains) (z : Z _⦋2⦌) :
    cochainOf (j ≫ f) z = cochainOf f (j.app _ z) := rfl

/-- The cochain of a map to `twoCochains` vanishes on the degenerate triangles. -/
theorem cochainOf_σ (f : Y ⟶ twoCochains) (i : Fin 2) (z : Y _⦋1⦌) :
    cochainOf f (Y.σ i z) = false := by
  have := NatTrans.naturality_apply f (SimplexCategory.σ i).op z
  unfold cochainOf
  erw [this]
  refine (f.app (op ⦋1⦌) z).2 _ fun h => ?_
  have := Fintype.card_le_of_injective _ h
  simp at this

/-- A monotone map from `Fin 3` that is not injective factors through a codegeneracy. -/
theorem exists_σ_comp_of_not_injective {n : ℕ} (σ : Fin 3 →o Fin (n + 1))
    (hσ : ¬ Function.Injective σ) :
    ∃ (i : Fin 2) (τ : ⦋1⦌ ⟶ ⦋n⦌), SimplexCategory.mkHom σ = SimplexCategory.σ i ≫ τ := by
  have h : σ 0 = σ 1 ∨ σ 1 = σ 2 := by
    by_contra hne
    rw [not_or] at hne
    have h01 : σ 0 < σ 1 := lt_of_le_of_ne (σ.monotone (by decide)) hne.1
    have h12 : σ 1 < σ 2 := lt_of_le_of_ne (σ.monotone (by decide)) hne.2
    refine hσ (StrictMono.injective ?_)
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    fin_cases i
    · exact h01
    · exact h12
  rcases h with h | h
  · refine ⟨0, SimplexCategory.δ 0 ≫ SimplexCategory.mkHom σ, ?_⟩
    ext i : 3
    fin_cases i
    · exact h
    · rfl
    · rfl
  · refine ⟨1, SimplexCategory.δ 2 ≫ SimplexCategory.mkHom σ, ?_⟩
    ext i : 3
    fin_cases i
    · rfl
    · rfl
    · exact h.symm

/-- The map to `twoCochains` of a function on the `2`-simplices that vanishes on the
degenerate ones. -/
def ofCochain (φ : Y _⦋2⦌ → Bool) (hφ : ∀ (i : Fin 2) (z : Y _⦋1⦌), φ (Y.σ i z) = false) :
    Y ⟶ twoCochains where
  app m := ↾fun y => (⟨fun σ => φ (Y.map (SimplexCategory.mkHom σ).op y), fun σ hσ => by
    obtain ⟨i, τ, h⟩ := exists_σ_comp_of_not_injective σ hσ
    change φ (Y.map (SimplexCategory.mkHom σ).op y) = false
    rw [h, op_comp, Functor.map_comp_apply]
    exact hφ i _⟩ : TwoCochain m.unop.len)
  naturality m m' g := by
    ext y
    refine Subtype.ext (funext fun σ => ?_)
    change φ (Y.map _ (Y.map g y)) = φ (Y.map _ y)
    rw [← Functor.map_comp_apply]
    rfl

/-- The cochain of the map of a function is the function. -/
theorem cochainOf_ofCochain (φ : Y _⦋2⦌ → Bool)
    (hφ : ∀ (i : Fin 2) (z : Y _⦋1⦌), φ (Y.σ i z) = false) (y : Y _⦋2⦌) :
    cochainOf (ofCochain φ hφ) y = φ y := by
  change φ (Y.map (SimplexCategory.mkHom OrderHom.id).op y) = φ y
  rw [show SimplexCategory.mkHom OrderHom.id = 𝟙 ⦋2⦌ from rfl, op_id, Functor.map_id_apply]

/-- Every map to `twoCochains` extends along a monomorphism: its cochain is extended by the
value `false` on the triangles off the image. -/
theorem exists_comp_eq_of_mono {A : SSet.{0}} (j : A ⟶ Y) [Mono j] (f : A ⟶ twoCochains) :
    ∃ F : Y ⟶ twoCochains, j ≫ F = f ∧
      ∀ y : Y _⦋2⦌, (∀ a, j.app _ a ≠ y) → cochainOf F y = false := by
  classical
  have hinj : ∀ m, Function.Injective (j.app m) := fun m =>
    (mono_iff_injective (j.app m)).1 inferInstance
  let φ : Y _⦋2⦌ → Bool := fun y => if h : ∃ a, j.app _ a = y then cochainOf f h.choose else false
  have hφ : ∀ (i : Fin 2) (z : Y _⦋1⦌), φ (Y.σ i z) = false := by
    intro i z
    by_cases h : ∃ a, j.app _ a = Y.σ i z
    · have key : Y.δ i.succ (Y.σ i z) = z := by
        change Y.map (SimplexCategory.δ i.succ).op (Y.map (SimplexCategory.σ i).op z) = z
        rw [← Functor.map_comp_apply, ← op_comp, SimplexCategory.δ_comp_σ_succ, op_id,
          Functor.map_id_apply]
      have h1 : j.app _ (A.σ i (A.δ i.succ h.choose)) = Y.σ i (j.app _ (A.δ i.succ h.choose)) :=
        NatTrans.naturality_apply j (SimplexCategory.σ i).op (A.δ i.succ h.choose)
      have h2 : j.app _ (A.δ i.succ h.choose) = Y.δ i.succ (j.app _ h.choose) :=
        NatTrans.naturality_apply j (SimplexCategory.δ i.succ).op h.choose
      have e : h.choose = A.σ i (A.δ i.succ h.choose) := by
        apply hinj
        rw [h1, h2, h.choose_spec, key]
      have : φ (Y.σ i z) = cochainOf f h.choose := dif_pos h
      rw [this, e]
      exact cochainOf_σ f i _
    · exact dif_neg h
  refine ⟨ofCochain φ hφ, hom_ext_cochainOf fun a => ?_, fun y hy => ?_⟩
  · rw [cochainOf_comp, cochainOf_ofCochain]
    have h : ∃ a', j.app _ a' = j.app _ a := ⟨a, rfl⟩
    have : φ (j.app _ a) = cochainOf f h.choose := dif_pos h
    rw [this]
    exact congrArg (cochainOf f) (hinj _ h.choose_spec)
  · rw [cochainOf_ofCochain]
    exact dif_neg fun ⟨a, ha⟩ => hy a ha

/-- The cochain of a constant map vanishes. -/
theorem cochainOf_const {Z : SSet.{0}} (c : twoCochains _⦋0⦌) (z : Z _⦋2⦌) :
    cochainOf (SSet.const c : Z ⟶ twoCochains) z = false :=
  c.2 _ fun h => by
    have := Fintype.card_le_of_injective _ h
    simp at this

/-- Maps to `twoCochains` from a simplicial set of dimension `< 2` are equal. -/
theorem hom_ext_of_hasDimensionLT [Y.HasDimensionLT 2] (f g : Y ⟶ twoCochains) : f = g := by
  refine hom_ext_cochainOf fun y => ?_
  have hy : y ∈ Y.degenerate 2 := by
    rw [Y.degenerate_eq_univ_of_hasDimensionLT 2 2 le_rfl]
    exact Set.mem_univ _
  rw [SSet.degenerate_eq_iUnion_range_σ] at hy
  obtain ⟨i, z, rfl⟩ := Set.mem_iUnion.1 hy
  exact (cochainOf_σ f i z).trans (cochainOf_σ g i z).symm

/-- The coboundary of a normalised `2`-cochain `c` of the `n`-simplex at a tetrahedron `τ`: the
sum modulo `2` of the values of `c` on the four faces of `τ`. -/
def TwoCochain.coboundary {n : ℕ} (c : TwoCochain n) (τ : Fin 4 →o Fin (n + 1)) : Bool :=
  (c.1 (τ.comp (Fin.succAboveOrderEmb 0).toOrderHom) ^^
      c.1 (τ.comp (Fin.succAboveOrderEmb 1).toOrderHom)) ^^
    (c.1 (τ.comp (Fin.succAboveOrderEmb 2).toOrderHom) ^^
      c.1 (τ.comp (Fin.succAboveOrderEmb 3).toOrderHom))

/-- The normalised `2`-cocycles with values in `Bool`: the cochains whose coboundary vanishes on
every tetrahedron. With its group structure forgotten this is the Eilenberg–MacLane space
`K(ℤ/2, 2)`. -/
def twoCocycles : twoCochains.Subcomplex where
  obj m := {c | ∀ τ : Fin 4 →o Fin (m.unop.len + 1),
    TwoCochain.coboundary (n := m.unop.len) c τ = false}
  map f _ hc τ := hc (f.unop.toOrderHom.comp τ)

/-- The coboundary of a normalised cochain vanishes at a tetrahedron `τ` with two equal
consecutive vertices: the two faces that omit one of them are equal, and the other two faces are
degenerate. -/
theorem TwoCochain.coboundary_eq_false_of_apply_castSucc_eq {n : ℕ} (c : TwoCochain n)
    (τ : Fin 4 →o Fin (n + 1)) {i : Fin 3} (hi : τ i.castSucc = τ i.succ) :
    TwoCochain.coboundary c τ = false := by
  have hdeg : ∀ (e : Fin 3 →o Fin (n + 1)) (a b : Fin 3), a ≠ b → e a = e b → c.1 e = false :=
    fun e a b hab h => c.2 e fun hinj => hab (hinj h)
  unfold TwoCochain.coboundary
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  rcases hi' with rfl | rfl | rfl
  · change τ 0 = τ 1 at hi
    have e01 : τ.comp (Fin.succAboveOrderEmb 0).toOrderHom =
        τ.comp (Fin.succAboveOrderEmb 1).toOrderHom := by
      ext k : 2
      fin_cases k
      · exact hi.symm
      · rfl
      · rfl
    rw [e01, hdeg (τ.comp (Fin.succAboveOrderEmb 2).toOrderHom) 0 1 (by decide) hi,
      hdeg (τ.comp (Fin.succAboveOrderEmb 3).toOrderHom) 0 1 (by decide) hi]
    simp
  · change τ 1 = τ 2 at hi
    have e12 : τ.comp (Fin.succAboveOrderEmb 1).toOrderHom =
        τ.comp (Fin.succAboveOrderEmb 2).toOrderHom := by
      ext k : 2
      fin_cases k
      · rfl
      · exact hi.symm
      · rfl
    rw [e12, hdeg (τ.comp (Fin.succAboveOrderEmb 0).toOrderHom) 0 1 (by decide) hi,
      hdeg (τ.comp (Fin.succAboveOrderEmb 3).toOrderHom) 1 2 (by decide) hi]
    simp
  · change τ 2 = τ 3 at hi
    have e23 : τ.comp (Fin.succAboveOrderEmb 2).toOrderHom =
        τ.comp (Fin.succAboveOrderEmb 3).toOrderHom := by
      ext k : 2
      fin_cases k
      · rfl
      · rfl
      · exact hi.symm
    rw [e23, hdeg (τ.comp (Fin.succAboveOrderEmb 0).toOrderHom) 1 2 (by decide) hi,
      hdeg (τ.comp (Fin.succAboveOrderEmb 1).toOrderHom) 1 2 (by decide) hi]
    simp

/-- The coboundary of a normalised cochain vanishes at every tetrahedron that is not
injective. -/
theorem TwoCochain.coboundary_eq_false_of_not_injective {n : ℕ} (c : TwoCochain n)
    (τ : Fin 4 →o Fin (n + 1)) (hτ : ¬ Function.Injective τ) :
    TwoCochain.coboundary c τ = false := by
  have hex : ∃ i : Fin 3, τ i.castSucc = τ i.succ := by
    by_contra hne
    rw [not_exists] at hne
    refine hτ (StrictMono.injective ?_)
    rw [Fin.strictMono_iff_lt_succ]
    exact fun i => lt_of_le_of_ne (τ.monotone (Fin.castSucc_le_succ i)) (hne i)
  obtain ⟨i, hi⟩ := hex
  exact TwoCochain.coboundary_eq_false_of_apply_castSucc_eq c τ hi

/-- Maps to `twoCocycles` from a simplicial set of dimension `< 2` are equal. -/
theorem twoCocycles_hom_ext_of_hasDimensionLT [Y.HasDimensionLT 2]
    (f g : Y ⟶ (twoCocycles : SSet.{0})) : f = g := by
  rw [← cancel_mono twoCocycles.ι]
  exact hom_ext_of_hasDimensionLT _ _

/-- The cocycle condition of a map to `twoCocycles` at a `3`-simplex: the values of its cochain
on the four faces add up to zero. -/
theorem cochainOf_δ_xor (G : Y ⟶ (twoCocycles : SSet.{0})) (y : Y _⦋3⦌) :
    ((cochainOf (G ≫ twoCocycles.ι) (Y.δ 0 y) ^^ cochainOf (G ≫ twoCocycles.ι) (Y.δ 1 y)) ^^
      (cochainOf (G ≫ twoCocycles.ι) (Y.δ 2 y) ^^ cochainOf (G ≫ twoCocycles.ι) (Y.δ 3 y))) =
      false := by
  have key : ∀ j : Fin 4, ((G.app (op ⦋3⦌) y).1).1
      ((OrderHom.id : Fin 4 →o Fin 4).comp (Fin.succAboveOrderEmb j).toOrderHom) =
        cochainOf (G ≫ twoCocycles.ι) (Y.δ j y) :=
    fun j => app_val_eq_cochainOf (G ≫ twoCocycles.ι) y _
  have h := (G.app (op ⦋3⦌) y).2 OrderHom.id
  unfold TwoCochain.coboundary at h
  rw [key 0, key 1, key 2, key 3] at h
  exact h


section Prism

open SSet MonoidalCategory

/-- The three nondegenerate `3`-simplices of the prism `Δ[1] ⊗ Δ[2]`: the `i`-th one runs along
the bottom triangle up to its vertex `i`, climbs there, and goes on along the top triangle. -/
def prismSimplex (i : Fin 3) : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋3⦌ :=
  (stdSimplex.objMk₁ i.succ.castSucc, stdSimplex.objEquiv.symm (SimplexCategory.σ i))

/-- The six triangles on the sides of the prism `Δ[1] ⊗ Δ[2]`. -/
def prismSides : List ((Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋2⦌) :=
  [(Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 2), (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 1 (prismSimplex 2),
    (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 1), (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 1),
    (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 2 (prismSimplex 0), (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 0)]

/-- The cochain of a map from the prism to `twoCocycles` takes on the bottom and on the top
triangle values whose sum is the sum of its values on the six triangles of the sides. -/
theorem cochainOf_prism (G : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})) :
    (cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)) ^^
      cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0))) =
      (prismSides.map (cochainOf (G ≫ twoCocycles.ι))).foldr xor false := by
  have e1 : (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 2 (prismSimplex 2) =
      (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 2 (prismSimplex 1) :=
    Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have e2 : (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 1 (prismSimplex 1) =
      (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 1 (prismSimplex 0) :=
    Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  have h1 := cochainOf_δ_xor G (prismSimplex 2)
  have h2 := cochainOf_δ_xor G (prismSimplex 1)
  have h3 := cochainOf_δ_xor G (prismSimplex 0)
  rw [e1] at h1
  rw [e2] at h2
  simp only [prismSides, List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil]
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 2)) = x1 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 1 (prismSimplex 2)) = x2 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 2 (prismSimplex 1)) = x3 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)) = x4 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 1)) = x5 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 1 (prismSimplex 0)) = x6 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 1)) = x7 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) = x8 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 2 (prismSimplex 0)) = x9 at *
  generalize cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 0)) = y at *
  revert x1 x2 x3 x4 x5 x6 x7 x8 x9 y
  decide


/-- The second components of the six triangles on the sides of the prism lie in the boundary of
the triangle. -/
theorem snd_mem_boundary_of_mem_prismSides {x : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋2⦌}
    (hx : x ∈ prismSides) : x.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌) := by
  simp only [prismSides, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · intro hs
    obtain ⟨i, hi⟩ := hs 0
    fin_cases i <;> exact absurd hi (by decide)
  · intro hs
    obtain ⟨i, hi⟩ := hs 1
    fin_cases i <;> exact absurd hi (by decide)
  · intro hs
    obtain ⟨i, hi⟩ := hs 0
    fin_cases i <;> exact absurd hi (by decide)
  · intro hs
    obtain ⟨i, hi⟩ := hs 2
    fin_cases i <;> exact absurd hi (by decide)
  · intro hs
    obtain ⟨i, hi⟩ := hs 1
    fin_cases i <;> exact absurd hi (by decide)
  · intro hs
    obtain ⟨i, hi⟩ := hs 2
    fin_cases i <;> exact absurd hi (by decide)

/-- Two maps from the prism to `twoCocycles` that agree over the boundary of the triangle have
cochains with the same values on the triangles over the boundary. -/
theorem cochainOf_eq_of_whiskerLeft_comp_eq
    {G G' : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0})}
    (h : (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ G =
      (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ G')
    {x : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋2⦌}
    (hx : x.2 ∈ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)) :
    cochainOf (G ≫ twoCocycles.ι) x = cochainOf (G' ≫ twoCocycles.ι) x :=
  congrArg (fun K : (Δ[1] ⊗ ((∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0})) ⟶
      (twoCocycles : SSet.{0}) => cochainOf (K ≫ twoCocycles.ι)
        (show (Δ[1] ⊗ ((∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex) : SSet.{0}) : SSet.{0}) _⦋2⦌ from
          (x.1, ⟨x.2, hx⟩))) h


/-- A map from the prism to `twoCocycles` that is constant on the bottom triangle has a cochain
that vanishes there. -/
theorem cochainOf_prism_bottom (G : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))
    (v : (twoCocycles : SSet.{0}) _⦋0⦌)
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[2] : SSet.{0})) ≫ G = SSet.const v) :
    cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)) = false := by
  have e : (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2) =
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[2] : SSet.{0}))).app (op ⦋2⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :=
    Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  rw [e]
  change cochainOf ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[2] : SSet.{0})) ≫ G) ≫
    twoCocycles.ι) _ = false
  rw [h, SSet.const_comp]
  exact cochainOf_const _ _

/-- A map from the prism to `twoCocycles` that is constant on the top triangle has a cochain
that vanishes there. -/
theorem cochainOf_prism_top (G : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))
    (w : (twoCocycles : SSet.{0}) _⦋0⦌)
    (h : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{0})) ≫ G = SSet.const w) :
    cochainOf (G ≫ twoCocycles.ι) ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) = false := by
  have e : (Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0) =
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{0}))).app (op ⦋2⦌)
        (stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :=
    Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
      (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
  rw [e]
  change cochainOf ((lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[2] : SSet.{0})) ≫ G) ≫
    twoCocycles.ι) _ = false
  rw [h, SSet.const_comp]
  exact cochainOf_const _ _

/-- The cochain of the triangle with the value `true` on the nondegenerate triangle is a
cocycle: no tetrahedron of the triangle is injective. -/
theorem top_mem_twoCocycles : twoCochains.top ∈ twoCocycles.obj (op ⦋2⦌) := fun τ =>
  TwoCochain.coboundary_eq_false_of_not_injective _ τ fun h => by
    have := Fintype.card_le_of_injective _ h
    simp at this

/-- The map from the prism `Δ[1] ⊗ Δ[2]` to the triangle that is the identity on the top
triangle and sends the bottom triangle to the vertex `0`. -/
def prismCollapse : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ Δ[2] where
  app m := ↾fun x => stdSimplex.objMk
    ⟨fun k => if stdSimplex.asOrderHom x.1 k = 0 then 0 else stdSimplex.asOrderHom x.2 k,
      fun k k' hkk' => by
        have h1 := (stdSimplex.asOrderHom x.1).monotone hkk'
        have h2 := (stdSimplex.asOrderHom x.2).monotone hkk'
        by_cases hk' : stdSimplex.asOrderHom x.1 k' = 0
        · have hk : stdSimplex.asOrderHom x.1 k = 0 := le_antisymm (hk' ▸ h1) (Fin.zero_le _)
          simp only [hk, hk', if_true, le_refl]
        · simp only [hk', if_false]
          split_ifs
          · exact Fin.zero_le _
          · exact h2⟩
  naturality m m' f := rfl


/-- The map from the prism to `K(ℤ/2, 2)` that is the nonzero cocycle of the triangle on the top
and is constant on the bottom. -/
noncomputable def prismCocycle : (Δ[1] ⊗ Δ[2] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}) :=
  prismCollapse ≫ SSet.yonedaEquiv.symm
    (⟨twoCochains.top, top_mem_twoCocycles⟩ : (twoCocycles : SSet.{0}) _⦋2⦌)

/-- The cochain of `prismCocycle` at a triangle `(a, b)` of the prism tells whether the map
`k ↦ 0` if `a k = 0`, `k ↦ b k` otherwise, is injective. -/
theorem cochainOf_prismCocycle (x : (Δ[1] ⊗ Δ[2] : SSet.{0}) _⦋2⦌) :
    cochainOf (prismCocycle ≫ twoCocycles.ι) x =
      decide (Function.Injective fun k : Fin 3 => if x.1 k = 0 then 0 else x.2 k) :=
  rfl

end Prism

/-- `K(ℤ/2, 2)` has one vertex. -/
theorem nonempty_unique_twoCocycles_vertex : Nonempty (Unique ((twoCocycles : SSet.{0}) _⦋0⦌)) :=
  ⟨{ default := ⟨twoCochains.zero (op ⦋0⦌), fun _ => rfl⟩
     uniq := fun c => Subtype.ext ((subsingleton_twoCochains 0 (by decide)).elim _ _) }⟩

/-- The mapping space of `K(ℤ/2, 2)` at its vertex has exactly one vertex. -/
theorem nonempty_unique_homSpace_twoCocycles_vertex (v w : (twoCocycles : SSet.{0}) _⦋0⦌) :
    Nonempty (Unique ((SSet.homSpace (twoCocycles : SSet.{0}) v w) _⦋0⦌)) := by
  have hdim : (Δ[1] ⊗ Δ[0] : SSet.{0}).HasDimensionLT 2 :=
    (inferInstance : (Δ[1] ⊗ Δ[0] : SSet.{0}).HasDimensionLE (1 + 0))
  have hdim' : (Δ[0] : SSet.{0}).HasDimensionLT 2 := SSet.hasDimensionLT_of_le _ 1 2
  obtain ⟨k, -⟩ := SSet.exists_homSpaceCylinder_eq (x := v) (y := w)
    (SSet.const v : (Δ[1] ⊗ Δ[0] : SSet.{0}) ⟶ (twoCocycles : SSet.{0}))
    (twoCocycles_hom_ext_of_hasDimensionLT _ _) (twoCocycles_hom_ext_of_hasDimensionLT _ _)
  refine ⟨{ default := SSet.yonedaEquiv k, uniq := fun p => ?_ }⟩
  apply SSet.yonedaEquiv.symm.injective
  apply SSet.homSpaceCylinder_injective
  exact twoCocycles_hom_ext_of_hasDimensionLT _ _

/-- The mapping space of `K(ℤ/2, 2)` at its vertex is connected and not contractible: some
sphere `∂Δ[2] ⟶ Map(v, w)` has no filler. -/
theorem not_trivialFibrations_toUnit_homSpace_twoCocycles (v w : (twoCocycles : SSet.{0}) _⦋0⦌) :
    ¬ SSet.trivialFibrations (toUnit (SSet.homSpace (twoCocycles : SSet.{0}) v w)) := by
  intro hfib
  obtain ⟨s, hs⟩ := SSet.exists_homSpaceCylinder_eq (x := v) (y := w)
    ((Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ prismCocycle)
    (twoCocycles_hom_ext_of_hasDimensionLT _ _) (twoCocycles_hom_ext_of_hasDimensionLT _ _)
  obtain ⟨d, hd⟩ := (SSet.trivialFibrations_toUnit_iff_boundary _).1 hfib 2 s
  have hH : (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ SSet.homSpaceCylinder d =
      (Δ[1] ◁ (∂Δ[2] : (Δ[2] : SSet.{0}).Subcomplex).ι) ≫ prismCocycle := by
    rw [← SSet.homSpaceCylinder_comp, hd, hs]
  have hb : cochainOf (prismCocycle ≫ twoCocycles.ι)
      ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 3 (prismSimplex 2)) = false :=
    (cochainOf_prismCocycle _).trans
      (decide_eq_false fun h => absurd (h (a₁ := 0) (a₂ := 1) rfl) (by decide))
  have ht : cochainOf (prismCocycle ≫ twoCocycles.ι)
      ((Δ[1] ⊗ Δ[2] : SSet.{0}).δ 0 (prismSimplex 0)) = true :=
    (cochainOf_prismCocycle _).trans (decide_eq_true fun a b h => by
      fin_cases a <;> fin_cases b <;> first | rfl | exact absurd h (by decide))
  have p1 := cochainOf_prism (SSet.homSpaceCylinder d)
  have p2 := cochainOf_prism prismCocycle
  rw [cochainOf_prism_bottom _ v (SSet.lift_const_zero_homSpaceCylinder d),
    cochainOf_prism_top _ w (SSet.lift_const_one_homSpaceCylinder d),
    List.map_congr_left fun x hx => cochainOf_eq_of_whiskerLeft_comp_eq hH
      (snd_mem_boundary_of_mem_prismSides hx), ← p2, hb, ht] at p1
  exact absurd p1 (by decide)

/-- The simplicial set of all normalised `2`-cochains is a quasi-category. -/
theorem quasicategory_twoCochains : twoCochains.Quasicategory where
  hornFilling' n i σ₀ _ _ := by
    obtain ⟨F, hF, -⟩ := exists_comp_eq_of_mono Λ[n + 2, i].ι σ₀
    exact ⟨F, hF.symm⟩

/-- Every mapping space of the simplicial set of all normalised `2`-cochains is contractible. -/
theorem trivialFibrations_toUnit_homSpace_twoCochains (v w : twoCochains _⦋0⦌) :
    SSet.trivialFibrations (toUnit (SSet.homSpace twoCochains v w)) := by
  rw [SSet.trivialFibrations_toUnit_iff_boundary]
  intro n s
  have hmono : Mono (Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι) := by
    rw [NatTrans.mono_iff_mono_app]
    intro m
    rw [mono_iff_injective]
    rintro ⟨a, b⟩ ⟨a', b'⟩ h
    exact Prod.ext (show a = a' from congrArg Prod.fst h)
      (Subtype.ext (show b.1 = b'.1 from congrArg Prod.snd h))
  obtain ⟨H, hH, hoff⟩ := exists_comp_eq_of_mono
    (Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι) (SSet.homSpaceCylinder s)
  have hend : ∀ (i : Fin 2) (c : twoCochains _⦋0⦌),
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
        (𝟙 ((∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0})) ≫ SSet.homSpaceCylinder s =
          SSet.const c →
      lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) (𝟙 (Δ[n] : SSet.{0})) ≫ H =
        SSet.const c := by
    intro i c hi
    refine hom_ext_cochainOf fun b => ?_
    rw [cochainOf_const]
    by_cases hb : b ∈ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).obj (op ⦋2⦌)
    · change cochainOf ((lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i))
        (𝟙 ((∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0})) ≫
          Δ[1] ◁ (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι) ≫ H)
        (⟨b, hb⟩ : ((∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex) : SSet.{0}) _⦋2⦌) = false
      rw [Category.assoc, hH, hi]
      exact cochainOf_const _ _
    · refine hoff _ fun a ha => hb ?_
      have e : a.2.1 = b := congrArg Prod.snd ha
      exact e ▸ a.2.2
  obtain ⟨d, hd⟩ := SSet.exists_homSpaceCylinder_eq H
    (hend 0 v (SSet.lift_const_zero_homSpaceCylinder s))
    (hend 1 w (SSet.lift_const_one_homSpaceCylinder s))
  refine ⟨d, SSet.homSpaceCylinder_injective ?_⟩
  rw [SSet.homSpaceCylinder_comp, hd, hH]

/-- The mapping space of the simplicial set of all normalised `2`-cochains is not discrete: it
has one vertex and more than one edge. -/
theorem exists_ne_edge_homSpace_twoCochains (v w : twoCochains _⦋0⦌) :
    Nonempty (Unique ((SSet.homSpace twoCochains v w) _⦋0⦌)) ∧
      ∃ e e' : (SSet.homSpace twoCochains v w) _⦋1⦌, e ≠ e' := by
  have hdim : (Δ[1] ⊗ Δ[0] : SSet.{0}).HasDimensionLT 2 :=
    (inferInstance : (Δ[1] ⊗ Δ[0] : SSet.{0}).HasDimensionLE (1 + 0))
  have hdim₀ : (Δ[0] : SSet.{0}).HasDimensionLT 2 := SSet.hasDimensionLT_of_le _ 1 2
  have hdim₁ : (Δ[1] : SSet.{0}).HasDimensionLT 2 :=
    (inferInstance : (Δ[1] : SSet.{0}).HasDimensionLE 1)
  constructor
  · obtain ⟨k, -⟩ := SSet.exists_homSpaceCylinder_eq (x := v) (y := w)
      (SSet.const v : (Δ[1] ⊗ Δ[0] : SSet.{0}) ⟶ twoCochains)
      (hom_ext_of_hasDimensionLT _ _) (hom_ext_of_hasDimensionLT _ _)
    refine ⟨{ default := SSet.yonedaEquiv k, uniq := fun p => ?_ }⟩
    apply SSet.yonedaEquiv.symm.injective
    apply SSet.homSpaceCylinder_injective
    exact hom_ext_of_hasDimensionLT _ _
  · classical
    -- the triangle `(0, 0) ≤ (0, 1) ≤ (1, 1)` of the square
    let x₀ : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌ := (SSet.stdSimplex.objMk₁ 2, SSet.stdSimplex.objMk₁ 1)
    have hx₀ : ∀ (i : Fin 2) (z : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋1⦌),
        (Δ[1] ⊗ Δ[1] : SSet.{0}).σ i z ≠ x₀ := by
      intro i z h
      have hi : i = 0 ∨ i = 1 := by
        fin_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rcases hi with rfl | rfl
      · have h0 : (((Δ[1] ⊗ Δ[1] : SSet.{0}).σ 0 z).2 : (Δ[1] : SSet.{0}) _⦋2⦌) 0 =
            (((Δ[1] ⊗ Δ[1] : SSet.{0}).σ 0 z).2 : (Δ[1] : SSet.{0}) _⦋2⦌) 1 := rfl
        rw [h] at h0
        exact absurd h0 (by decide)
      · have h1 : (((Δ[1] ⊗ Δ[1] : SSet.{0}).σ 1 z).1 : (Δ[1] : SSet.{0}) _⦋2⦌) 1 =
            (((Δ[1] ⊗ Δ[1] : SSet.{0}).σ 1 z).1 : (Δ[1] : SSet.{0}) _⦋2⦌) 2 := rfl
        rw [h] at h1
        exact absurd h1 (by decide)
    obtain ⟨k, hk⟩ := SSet.exists_homSpaceCylinder_eq (x := v) (y := w)
      (SSet.const v : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ twoCochains)
      (hom_ext_of_hasDimensionLT _ _) (hom_ext_of_hasDimensionLT _ _)
    obtain ⟨k', hk'⟩ := SSet.exists_homSpaceCylinder_eq (x := v) (y := w)
      (ofCochain (fun x : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌ => decide (x = x₀))
        fun i z => decide_eq_false (hx₀ i z))
      (hom_ext_of_hasDimensionLT _ _) (hom_ext_of_hasDimensionLT _ _)
    refine ⟨SSet.yonedaEquiv k, SSet.yonedaEquiv k', fun h => ?_⟩
    have hkk' := congrArg SSet.homSpaceCylinder (SSet.yonedaEquiv.injective h)
    rw [hk, hk'] at hkk'
    have hval := congrArg (fun K => cochainOf K x₀) hkk'
    simp only [cochainOf_const, cochainOf_ofCochain, decide_true] at hval
    exact absurd hval (by decide)

end HigherCat
