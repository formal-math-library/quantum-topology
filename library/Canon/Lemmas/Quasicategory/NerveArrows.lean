import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.StrictSegal

/-!
# Families of arrows in the nerve of a category

A map `Δ¹ × Δⁿ ⟶ N(C)` that is constant on the two ends `{0} × Δⁿ` and `{1} × Δⁿ` does not
depend on the second variable: the arrows of a nerve between two fixed objects form a discrete
simplicial set. Stated over Mathlib alone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

namespace SSet

namespace stdSimplex

/-- A `1`-simplex of a standard simplex is the edge between its two vertices. -/
theorem eq_edge {n : ℕ} (s : (Δ[n] : SSet.{u}) _⦋1⦌) :
    s = edge n (s 0) (s 1) (monotone_apply s (Fin.zero_le 1)) := by
  refine stdSimplex.ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The face of a triangle of a standard simplex opposite to its first vertex. -/
theorem δ_zero_triangle {n : ℕ} (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    (Δ[n] : SSet.{u}).δ 0 (triangle a b c hab hbc) = edge n b c hbc := by
  refine stdSimplex.ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The face of a triangle of a standard simplex opposite to its middle vertex. -/
theorem δ_one_triangle {n : ℕ} (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    (Δ[n] : SSet.{u}).δ 1 (triangle a b c hab hbc) = edge n a c (hab.trans hbc) := by
  refine stdSimplex.ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- The face of a triangle of a standard simplex opposite to its last vertex. -/
theorem δ_two_triangle {n : ℕ} (a b c : Fin (n + 1)) (hab : a ≤ b) (hbc : b ≤ c) :
    (Δ[n] : SSet.{u}).δ 2 (triangle a b c hab hbc) = edge n a b hab := by
  refine stdSimplex.ext _ _ fun i => ?_
  fin_cases i <;> rfl

/-- A constant map into a standard simplex sends every edge to the degenerate edge at its
value. -/
theorem const_app_one {K : SSet.{u}} {n : ℕ} (a : Fin (n + 1)) (β : K _⦋1⦌) :
    (SSet.const (obj₀Equiv.symm a) : K ⟶ Δ[n]).app (op ⦋1⦌) β = edge n a a le_rfl := by
  refine stdSimplex.ext _ _ fun i => ?_
  fin_cases i <;> rfl

end stdSimplex

/-- A constant map sends every edge to the degenerate edge at its value. -/
theorem const_app_one_eq_σ {K X : SSet.{u}} (x : X _⦋0⦌) (β : K _⦋1⦌) :
    (const x : K ⟶ X).app (op ⦋1⦌) β = X.σ 0 x := by
  have : SimplexCategory.const ⦋1⦌ ⦋0⦌ 0 = SimplexCategory.σ 0 := by
    ext i; fin_cases i <;> rfl
  change X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op x = X.map (SimplexCategory.σ 0).op x
  rw [this]

end SSet

namespace CategoryTheory.nerve

open SSet

universe v

variable {C : Type u} [Category.{v} C]

/-- In a `2`-simplex of a nerve whose edge from the vertex `1` to the vertex `2` is degenerate,
the edges from the vertex `0` to the vertices `1` and `2` are equal. -/
theorem δ_one_eq_δ_two_of_δ_zero_eq_σ (τ : (nerve C) _⦋2⦌) (z : (nerve C) _⦋0⦌)
    (h : (nerve C).δ 0 τ = (nerve C).σ 0 z) : (nerve C).δ 1 τ = (nerve C).δ 2 τ := by
  obtain ⟨X₀, X₁, X₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective τ
  obtain ⟨Z, rfl⟩ := ComposableArrows.mk₀_surjective z
  rw [nerve.δ₀_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  rw [nerve.δ₁_mk₂_eq, nerve.δ₂_mk₂_eq]
  have h1 : X₁ = Z := congrArg (fun F : ComposableArrows C 1 => F.obj 0) h
  subst h1
  have h2 : X₂ = X₁ := congrArg (fun F : ComposableArrows C 1 => F.obj 1) h
  subst h2
  have h3 : g = 𝟙 X₂ := (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv h)
  rw [h3, Category.comp_id]

/-- In a `2`-simplex of a nerve whose edge from the vertex `0` to the vertex `1` is degenerate,
the edges from the vertices `0` and `1` to the vertex `2` are equal. -/
theorem δ_one_eq_δ_zero_of_δ_two_eq_σ (τ : (nerve C) _⦋2⦌) (z : (nerve C) _⦋0⦌)
    (h : (nerve C).δ 2 τ = (nerve C).σ 0 z) : (nerve C).δ 1 τ = (nerve C).δ 0 τ := by
  obtain ⟨X₀, X₁, X₂, f, g, rfl⟩ := ComposableArrows.mk₂_surjective τ
  obtain ⟨Z, rfl⟩ := ComposableArrows.mk₀_surjective z
  rw [nerve.δ₂_mk₂_eq, nerve.σ₀_mk₀_eq] at h
  rw [nerve.δ₁_mk₂_eq, nerve.δ₀_mk₂_eq]
  have h1 : X₀ = Z := congrArg (fun F : ComposableArrows C 1 => F.obj 0) h
  subst h1
  have h2 : X₁ = X₀ := congrArg (fun F : ComposableArrows C 1 => F.obj 1) h
  subst h2
  have h3 : f = 𝟙 X₁ := (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv h)
  rw [h3, Category.id_comp]

/-- Two maps into a nerve that agree on vertices and on edges are equal. -/
theorem hom_ext_of_edges {K : SSet.{max u v}} {f g : K ⟶ nerve C}
    (h₀ : ∀ v : K _⦋0⦌, f.app _ v = g.app _ v) (h₁ : ∀ e : K _⦋1⦌, f.app _ e = g.app _ e) :
    f = g := by
  ext m σ
  induction m using Opposite.rec with | _ m => ?_
  induction m using SimplexCategory.rec with | _ d => ?_
  apply (CategoryTheory.Nerve.strictSegal C).spineInjective
  change (nerve C).spine d _ = (nerve C).spine d _
  refine SSet.Path.ext ?_ ?_
  · funext i
    rw [SSet.spine_vertex, SSet.spine_vertex]
    exact (NatTrans.naturality_apply f _ σ).symm.trans ((h₀ _).trans
      (NatTrans.naturality_apply g _ σ))
  · funext i
    rw [SSet.spine_arrow, SSet.spine_arrow]
    exact (NatTrans.naturality_apply f _ σ).symm.trans ((h₁ _).trans
      (NatTrans.naturality_apply g _ σ))

/-- A map `Δ¹ × Δⁿ ⟶ N(C)` that is constant on `{0} × Δⁿ` and on `{1} × Δⁿ` does not depend on
the second variable. -/
theorem whiskerLeft_const_comp_of_ends {n : ℕ} (h : Δ[1] ⊗ Δ[n] ⟶ nerve C)
    {x y : (nerve C) _⦋0⦌}
    (h₀ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[n]) ≫ h = SSet.const x)
    (h₁ : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[n]) ≫ h = SSet.const y)
    (v : (Δ[n] : SSet.{max u v}) _⦋0⦌) :
    (Δ[1] ◁ (SSet.const v : Δ[n] ⟶ Δ[n])) ≫ h = h := by
  -- the value of `h` on the edges over the two ends
  have A₀ : ∀ α : (Δ[n] : SSet.{max u v}) _⦋1⦌,
      h.app (op ⦋1⦌) (stdSimplex.edge 1 0 0 le_rfl, α) = (nerve C).σ 0 x := fun α => by
    have e : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[n])).app (op ⦋1⦌) α =
        (stdSimplex.edge 1 0 0 le_rfl, α) := Prod.ext (stdSimplex.const_app_one 0 α) rfl
    rw [← e]
    exact (congrArg (fun k : Δ[n] ⟶ nerve C => k.app (op ⦋1⦌) α) h₀).trans
      (const_app_one_eq_σ x α)
  have A₁ : ∀ α : (Δ[n] : SSet.{max u v}) _⦋1⦌,
      h.app (op ⦋1⦌) (stdSimplex.edge 1 1 1 le_rfl, α) = (nerve C).σ 0 y := fun α => by
    have e : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[n])).app (op ⦋1⦌) α =
        (stdSimplex.edge 1 1 1 le_rfl, α) := Prod.ext (stdSimplex.const_app_one 1 α) rfl
    rw [← e]
    exact (congrArg (fun k : Δ[n] ⟶ nerve C => k.app (op ⦋1⦌) α) h₁).trans
      (const_app_one_eq_σ y α)
  -- faces of the image of a `2`-simplex
  have hδ : ∀ (i : Fin 3) (T : (Δ[1] ⊗ Δ[n] : SSet.{max u v}) _⦋2⦌),
      (nerve C).δ i (h.app (op ⦋2⦌) T) = h.app (op ⦋1⦌) ((Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ i T) :=
    fun i T => (NatTrans.naturality_apply h (SimplexCategory.δ i).op T).symm
  -- the value of `h` on the edges over the nondegenerate edge of `Δ¹`
  have B₁ : ∀ (a b : Fin (n + 1)) (hab : a ≤ b),
      h.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a b hab) =
        h.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a a le_rfl) := by
    intro a b hab
    have d0 : (Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ 0 (stdSimplex.triangle 0 1 1 (Fin.zero_le 1) le_rfl,
        stdSimplex.triangle a a b le_rfl hab) =
        (stdSimplex.edge 1 1 1 le_rfl, stdSimplex.edge n a b hab) :=
      Prod.ext (stdSimplex.δ_zero_triangle (0 : Fin 2) 1 1 (Fin.zero_le 1) le_rfl)
        (stdSimplex.δ_zero_triangle a a b le_rfl hab)
    have d1 : (Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ 1 (stdSimplex.triangle 0 1 1 (Fin.zero_le 1) le_rfl,
        stdSimplex.triangle a a b le_rfl hab) =
        (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a b hab) :=
      Prod.ext (stdSimplex.δ_one_triangle (0 : Fin 2) 1 1 (Fin.zero_le 1) le_rfl)
        (stdSimplex.δ_one_triangle a a b le_rfl hab)
    have d2 : (Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ 2 (stdSimplex.triangle 0 1 1 (Fin.zero_le 1) le_rfl,
        stdSimplex.triangle a a b le_rfl hab) =
        (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a a le_rfl) :=
      Prod.ext (stdSimplex.δ_two_triangle (0 : Fin 2) 1 1 (Fin.zero_le 1) le_rfl)
        (stdSimplex.δ_two_triangle a a b le_rfl hab)
    have t := δ_one_eq_δ_two_of_δ_zero_eq_σ _ y ((hδ 0 _).trans
      ((congrArg (h.app (op ⦋1⦌)) d0).trans (A₁ _)))
    exact ((congrArg (h.app (op ⦋1⦌)) d1).symm.trans (hδ 1 _).symm).trans
      (t.trans ((hδ 2 _).trans (congrArg (h.app (op ⦋1⦌)) d2)))
  have B₂ : ∀ (a b : Fin (n + 1)) (hab : a ≤ b),
      h.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a b hab) =
        h.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n b b le_rfl) := by
    intro a b hab
    have d0 : (Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ 0 (stdSimplex.triangle 0 0 1 le_rfl (Fin.zero_le 1),
        stdSimplex.triangle a b b hab le_rfl) =
        (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n b b le_rfl) :=
      Prod.ext (stdSimplex.δ_zero_triangle (0 : Fin 2) 0 1 le_rfl (Fin.zero_le 1))
        (stdSimplex.δ_zero_triangle a b b hab le_rfl)
    have d1 : (Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ 1 (stdSimplex.triangle 0 0 1 le_rfl (Fin.zero_le 1),
        stdSimplex.triangle a b b hab le_rfl) =
        (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a b hab) :=
      Prod.ext (stdSimplex.δ_one_triangle (0 : Fin 2) 0 1 le_rfl (Fin.zero_le 1))
        (stdSimplex.δ_one_triangle a b b hab le_rfl)
    have d2 : (Δ[1] ⊗ Δ[n] : SSet.{max u v}).δ 2 (stdSimplex.triangle 0 0 1 le_rfl (Fin.zero_le 1),
        stdSimplex.triangle a b b hab le_rfl) =
        (stdSimplex.edge 1 0 0 le_rfl, stdSimplex.edge n a b hab) :=
      Prod.ext (stdSimplex.δ_two_triangle (0 : Fin 2) 0 1 le_rfl (Fin.zero_le 1))
        (stdSimplex.δ_two_triangle a b b hab le_rfl)
    have t := δ_one_eq_δ_zero_of_δ_two_eq_σ _ x ((hδ 2 _).trans
      ((congrArg (h.app (op ⦋1⦌)) d2).trans (A₀ _)))
    exact ((congrArg (h.app (op ⦋1⦌)) d1).symm.trans (hδ 1 _).symm).trans
      (t.trans ((hδ 0 _).trans (congrArg (h.app (op ⦋1⦌)) d0)))
  -- over the nondegenerate edge, every edge of `Δⁿ` gives the value at the vertex `0`
  have B : ∀ (a b : Fin (n + 1)) (hab : a ≤ b),
      h.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n a b hab) =
        h.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1), stdSimplex.edge n 0 0 le_rfl) :=
    fun a b hab => (B₁ a b hab).trans ((B₂ 0 a (Fin.zero_le a)).symm.trans
      (B₁ 0 a (Fin.zero_le a)))
  have key : ∀ (p q : Fin 2) (hpq : p ≤ q) (a b a' b' : Fin (n + 1)) (hab : a ≤ b)
      (hab' : a' ≤ b'),
      h.app (op ⦋1⦌) (stdSimplex.edge 1 p q hpq, stdSimplex.edge n a b hab) =
        h.app (op ⦋1⦌) (stdSimplex.edge 1 p q hpq, stdSimplex.edge n a' b' hab') := by
    intro p q hpq a b a' b' hab hab'
    fin_cases p <;> fin_cases q
    · exact (A₀ _).trans (A₀ _).symm
    · exact (B _ _ _).trans (B _ _ _).symm
    · exact absurd hpq (by decide)
    · exact (A₁ _).trans (A₁ _).symm
  refine hom_ext_of_edges (fun w => ?_) (fun w => ?_)
  · obtain ⟨e, a⟩ := w
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective e
    fin_cases i
    · exact (congrArg (fun k : Δ[n] ⟶ nerve C => k.app (op ⦋0⦌) ((SSet.const v :
        Δ[n] ⟶ Δ[n]).app _ a)) h₀).trans
        (congrArg (fun k : Δ[n] ⟶ nerve C => k.app (op ⦋0⦌) a) h₀).symm
    · exact (congrArg (fun k : Δ[n] ⟶ nerve C => k.app (op ⦋0⦌) ((SSet.const v :
        Δ[n] ⟶ Δ[n]).app _ a)) h₁).trans
        (congrArg (fun k : Δ[n] ⟶ nerve C => k.app (op ⦋0⦌) a) h₁).symm
  · obtain ⟨ε, α⟩ := w
    change h.app (op ⦋1⦌) (ε, (SSet.const v : Δ[n] ⟶ Δ[n]).app _ α) = h.app (op ⦋1⦌) (ε, α)
    generalize (SSet.const v : Δ[n] ⟶ Δ[n]).app _ α = α'
    rw [stdSimplex.eq_edge ε, stdSimplex.eq_edge α, stdSimplex.eq_edge α']
    exact key _ _ _ _ _ _ _ _ _

end CategoryTheory.nerve
