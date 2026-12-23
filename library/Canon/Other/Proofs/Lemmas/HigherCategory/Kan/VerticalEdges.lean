import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Edges in the fibres of a Kan fibration

Two vertices of the total space of a Kan fibration are vertically joined when an edge over a point
joins them. This is an equivalence relation, and passes along pairs of edges over one edge of the
base, by filling horns over degenerate triangles.
-/

open CategoryTheory Simplicial HomotopicalAlgebra Opposite
open SSet.modelCategoryQuillen

universe u

namespace Canon

variable {E M : SSet.{u}} (p : E ⟶ M) [Fibration p]

/-- A horn in the total space of a Kan fibration over a triangle has a filler over it. -/
theorem exists_triangle_over (i : Fin 3) (x : Fin 3 → E _⦋1⦌) (σ : M _⦋2⦌)
    (compat : ∀ j k : Fin 3, j ≠ i → k ≠ i → ∀ h : j < k,
      E.δ (k.pred (Fin.ne_zero_of_lt h)) (x j) = E.δ (j.castPred (Fin.ne_last_of_lt h)) (x k))
    (over : ∀ j, j ≠ i → p.app _ (x j) = M.δ j σ) :
    ∃ τ : E _⦋2⦌, (∀ j, j ≠ i → E.δ j τ = x j) ∧ p.app _ τ = σ := by
  have hd : ∀ {X : SSet.{u}} {m : ℕ} (j : Fin (m + 2)) (y : X _⦋m + 1⦌),
      SSet.stdSimplex.δ j ≫ SSet.yonedaEquiv.symm y = SSet.yonedaEquiv.symm (X.δ j y) :=
    fun {_ _} j y ↦ SSet.stdSimplex.δ_comp_yonedaEquiv_symm y j
  have hc : ∀ {m : ℕ} (y : E _⦋m⦌),
      SSet.yonedaEquiv.symm y ≫ p = SSet.yonedaEquiv.symm (p.app _ y) := fun y ↦
    SSet.yonedaEquiv.injective (by simp)
  let f : ∀ j : Fin 3, j ≠ i → ((Δ[1] : SSet.{u}) ⟶ E) := fun j _ ↦ SSet.yonedaEquiv.symm (x j)
  obtain ⟨φ, hφ, hφ'⟩ := SSet.horn.IsCompatible.exists_lift (f := f) (i := i)
    (fun j k hj hk hjk ↦ (hd _ _).trans
      ((congrArg _ (compat j k hj hk hjk)).trans (hd _ _).symm))
    p (SSet.yonedaEquiv.symm σ)
    (fun j hj ↦ (hc _).trans ((congrArg _ (over j hj)).trans (hd _ _).symm))
  refine ⟨SSet.yonedaEquiv φ, fun j hj ↦ ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    rw [← hd, Equiv.symm_apply_apply]
    exact hφ j hj
  · apply SSet.yonedaEquiv.symm.injective
    rw [← hc, Equiv.symm_apply_apply]
    exact hφ'

/-- Two vertices are vertically joined when an edge over a point leads from one to the other. -/
def IsVerticallyJoined (a b : E _⦋0⦌) : Prop :=
  ∃ h : E _⦋1⦌, E.δ 1 h = a ∧ E.δ 0 h = b ∧ p.app _ h = M.σ 0 (p.app _ a)

omit [Fibration p] in
/-- A vertex is vertically joined to itself. -/
theorem IsVerticallyJoined.refl (a : E _⦋0⦌) : IsVerticallyJoined p a a :=
  ⟨E.σ 0 a, ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := (0 : Fin 1))) a,
    ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := (0 : Fin 1))) a,
    NatTrans.naturality_apply p (SimplexCategory.σ (0 : Fin 1)).op a⟩

omit [Fibration p] in
/-- The simplicial identities between the faces of the edges of a triangle, and those between the
faces of the two degenerate triangles on an edge. -/
theorem triangle_faces {X : SSet.{u}} (τ : X _⦋2⦌) (e : X _⦋1⦌) :
    (X.δ 0 (X.δ 1 τ) = X.δ 0 (X.δ 0 τ) ∧ X.δ 0 (X.δ 2 τ) = X.δ 1 (X.δ 0 τ) ∧
      X.δ 1 (X.δ 2 τ) = X.δ 1 (X.δ 1 τ)) ∧
    (X.δ 0 (X.σ 0 e) = e ∧ X.δ 1 (X.σ 0 e) = e ∧ X.δ 2 (X.σ 0 e) = X.σ 0 (X.δ 1 e)) ∧
      X.δ 0 (X.σ 1 e) = X.σ 0 (X.δ 0 e) ∧ X.δ 1 (X.σ 1 e) = e ∧ X.δ 2 (X.σ 1 e) = e :=
  ⟨⟨(ConcreteCategory.congr_hom (X.δ_comp_δ_self (i := (0 : Fin 2))) τ).symm,
    ConcreteCategory.congr_hom (X.δ_comp_δ (i := (0 : Fin 2)) (j := 1) (by decide)) τ,
    (ConcreteCategory.congr_hom (X.δ_comp_δ_self (i := (1 : Fin 2))) τ).symm⟩,
  ⟨ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := (0 : Fin 2))) e,
    ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := (0 : Fin 2))) e,
    ConcreteCategory.congr_hom
      (X.δ_comp_σ_of_gt (i := (1 : Fin 2)) (j := (0 : Fin 1)) (by decide)) e⟩,
  ConcreteCategory.congr_hom (X.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl) e,
    ConcreteCategory.congr_hom (X.δ_comp_σ_self (i := (1 : Fin 2))) e,
    ConcreteCategory.congr_hom (X.δ_comp_σ_succ (i := (1 : Fin 2))) e⟩

omit [Fibration p] in
/-- A map commutes with faces. -/
theorem app_δ {X Y : SSet.{u}} (f : X ⟶ Y) {m : ℕ} (j : Fin (m + 2)) (y : X _⦋m + 1⦌) :
    f.app _ (X.δ j y) = Y.δ j (f.app _ y) :=
  NatTrans.naturality_apply f (SimplexCategory.δ j).op y

omit [Fibration p] in
/-- A map commutes with degeneracies. -/
theorem app_σ {X Y : SSet.{u}} (f : X ⟶ Y) {m : ℕ} (j : Fin (m + 1)) (y : X _⦋m⦌) :
    f.app _ (X.σ j y) = Y.σ j (f.app _ y) :=
  NatTrans.naturality_apply f (SimplexCategory.σ j).op y

/-- Vertical joins pass forwards along two edges over one edge of the base. -/
theorem IsVerticallyJoined.forward {a b a' b' : E _⦋0⦌} (z z' : E _⦋1⦌)
    (ha : E.δ 1 z = a) (hb : E.δ 0 z = b) (ha' : E.δ 1 z' = a') (hb' : E.δ 0 z' = b')
    (hz : p.app _ z = p.app _ z') (hr : IsVerticallyJoined p a a') : IsVerticallyJoined p b b' := by
  obtain ⟨h, h₁, h₀, hp⟩ := hr
  obtain ⟨-, ⟨s0, s1, s2⟩, t0, t1, t2⟩ :=
    triangle_faces (M.σ 0 (p.app _ z)) (p.app _ z)
  obtain ⟨τ, hτ, hpτ⟩ := exists_triangle_over p 1 ![z', z', h] (M.σ 0 (p.app _ z))
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      exact ha'.trans h₀.symm)
    (fun j hj ↦ by
      fin_cases j
      · exact hz.symm.trans s0.symm
      · exact absurd rfl hj
      · refine hp.trans (Eq.trans ?_ s2.symm)
        rw [← app_δ, ha])
  obtain ⟨⟨τ01, τ02, τ12⟩, -⟩ := triangle_faces τ (E.δ 1 τ)
  obtain ⟨υ, hυ, hpυ⟩ := exists_triangle_over p 0 ![z, E.δ 1 τ, z] (M.σ 1 (p.app _ z))
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      exact (τ12.symm.trans ((congrArg (E.δ 1) (hτ 2 (by decide))).trans h₁)).trans ha.symm)
    (fun j hj ↦ by
      fin_cases j
      · exact absurd rfl hj
      · exact ((app_δ p 1 τ).trans ((congrArg _ hpτ).trans s1)).trans t1.symm
      · exact t2.symm)
  obtain ⟨⟨υ01, υ02, -⟩, -⟩ := triangle_faces υ (E.δ 1 υ)
  refine ⟨E.δ 0 υ, ?_, ?_, ?_⟩
  · exact υ02.symm.trans ((congrArg (E.δ 0) (hυ 2 (by decide))).trans hb)
  · refine υ01.symm.trans ((congrArg (E.δ 0) (hυ 1 (by decide))).trans ?_)
    refine τ01.trans ((congrArg (E.δ 0) (hτ 0 (by decide))).trans ?_)
    exact hb'
  · rw [app_δ, hpυ, t0, ← app_δ, hb]

/-- Vertical joins pass backwards along two edges over one edge of the base. -/
theorem IsVerticallyJoined.backward {a b a' b' : E _⦋0⦌} (z z' : E _⦋1⦌)
    (ha : E.δ 1 z = a) (hb : E.δ 0 z = b) (ha' : E.δ 1 z' = a') (hb' : E.δ 0 z' = b')
    (hz : p.app _ z = p.app _ z') (hr : IsVerticallyJoined p b b') : IsVerticallyJoined p a a' := by
  obtain ⟨h, h₁, h₀, hp⟩ := hr
  obtain ⟨-, ⟨s0, s1, s2⟩, t0, t1, t2⟩ :=
    triangle_faces (M.σ 0 (p.app _ z)) (p.app _ z)
  obtain ⟨τ, hτ, hpτ⟩ := exists_triangle_over p 1 ![h, h, z] (M.σ 1 (p.app _ z))
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      exact h₁.trans hb.symm)
    (fun j hj ↦ by
      fin_cases j
      · refine hp.trans (Eq.trans ?_ t0.symm)
        rw [← app_δ, hb]
      · exact absurd rfl hj
      · exact t2.symm)
  obtain ⟨⟨τ01, τ02, τ12⟩, -⟩ := triangle_faces τ (E.δ 1 τ)
  obtain ⟨υ, hυ, hpυ⟩ := exists_triangle_over p 2 ![z', E.δ 1 τ, z] (M.σ 0 (p.app _ z))
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 1 := by fin_cases j <;> fin_cases k <;> simp_all
      refine hb'.trans (Eq.symm ?_)
      exact τ01.trans ((congrArg (E.δ 0) (hτ 0 (by decide))).trans h₀))
    (fun j hj ↦ by
      fin_cases j
      · exact hz.symm.trans s0.symm
      · exact ((app_δ p 1 τ).trans ((congrArg _ hpτ).trans t1)).trans s1.symm
      · exact absurd rfl hj)
  obtain ⟨⟨-, υ02, υ12⟩, -⟩ := triangle_faces υ (E.δ 1 υ)
  refine ⟨E.δ 2 υ, ?_, ?_, ?_⟩
  · refine υ12.trans ((congrArg (E.δ 1) (hυ 1 (by decide))).trans ?_)
    exact τ12.symm.trans ((congrArg (E.δ 1) (hτ 2 (by decide))).trans ha)
  · refine υ02.trans ((congrArg (E.δ 1) (hυ 0 (by decide))).trans ?_)
    exact ha'
  · rw [app_δ, hpυ, s2, ← app_δ, ha]

/-- An edge over a point can be reversed. -/
theorem IsVerticallyJoined.symm {a b : E _⦋0⦌} (hab : IsVerticallyJoined p a b) :
    IsVerticallyJoined p b a := by
  obtain ⟨h, h₁, h₀, hp⟩ := hab
  refine IsVerticallyJoined.forward p h (E.σ 0 a) h₁ h₀ ?_ ?_ ?_ (.refl p a)
  · exact ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := (0 : Fin 1))) a
  · exact ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := (0 : Fin 1))) a
  · exact hp.trans (app_σ p 0 a).symm

/-- Edges over a point can be composed. -/
theorem IsVerticallyJoined.trans {a b c : E _⦋0⦌} (hab : IsVerticallyJoined p a b)
    (hbc : IsVerticallyJoined p b c) : IsVerticallyJoined p a c := by
  obtain ⟨h, h₁, h₀, hp⟩ := hbc
  have e : p.app _ a = p.app _ b := by
    obtain ⟨g, g₁, g₀, hg⟩ := hab
    have := congrArg (M.δ 0) hg
    rw [← app_δ, g₀] at this
    exact (this.trans (ConcreteCategory.congr_hom (M.δ_comp_σ_self (i := (0 : Fin 1))) _)).symm
  refine IsVerticallyJoined.forward p (E.σ 0 a) h ?_ ?_ h₁ h₀ ?_ hab
  · exact ConcreteCategory.congr_hom (E.δ_comp_σ_succ (i := (0 : Fin 1))) a
  · exact ConcreteCategory.congr_hom (E.δ_comp_σ_self (i := (0 : Fin 1))) a
  · exact (app_σ p 0 a).trans ((congrArg _ e).trans hp.symm)

omit [Fibration p] in
/-- A map of the total space over a map of the base keeps vertices joined. -/
theorem IsVerticallyJoined.map (f : E ⟶ E)
    (hf : ∀ {m : SimplexCategoryᵒᵖ} (s t : E.obj m), p.app m s = p.app m t →
      p.app m (f.app m s) = p.app m (f.app m t))
    {a b : E _⦋0⦌} (hab : IsVerticallyJoined p a b) :
    IsVerticallyJoined p (f.app _ a) (f.app _ b) := by
  obtain ⟨h, h₁, h₀, hp⟩ := hab
  refine ⟨f.app _ h, (app_δ f 1 h).symm.trans (congrArg _ h₁),
    (app_δ f 0 h).symm.trans (congrArg _ h₀), ?_⟩
  rw [hf h (E.σ 0 a) (hp.trans (app_σ p 0 a).symm), app_σ f, app_σ p]

/-- For two maps that agree after `p` on the edges of a subcomplex, that the images of a vertex are
vertically joined is constant on the components of the subcomplex. -/
theorem IsVerticallyJoined.of_π₀_eq (f g : E ⟶ E) (K : E.Subcomplex)
    (hK : ∀ z : E _⦋1⦌, z ∈ K.obj _ → p.app _ (f.app _ z) = p.app _ (g.app _ z)) {a b : E _⦋0⦌}
    {ha : a ∈ K.obj _} {hb : b ∈ K.obj _}
    (h : SSet.π₀.mk (X := (K : SSet)) ⟨a, ha⟩ = SSet.π₀.mk (X := (K : SSet)) ⟨b, hb⟩)
    (hr : IsVerticallyJoined p (f.app _ a) (g.app _ a)) :
    IsVerticallyJoined p (f.app _ b) (g.app _ b) := by
  have h := (SSet.π₀.mk_eq_mk_iff _ _).1 h
  suffices ∀ {s t : (K : SSet) _⦋0⦌}, Relation.EqvGen SSet.π₀Rel s t →
      (IsVerticallyJoined p (f.app _ s.1) (g.app _ s.1) ↔
        IsVerticallyJoined p (f.app _ t.1) (g.app _ t.1)) from (this h).1 hr
  intro s t hst
  induction hst with
  | rel s t e =>
    obtain ⟨e⟩ := e
    have hz := hK _ e.edge.2
    have hs : ∀ u : E ⟶ E, E.δ 1 (u.app _ e.edge.1) = u.app _ s.1 := fun u ↦
      (app_δ u 1 _).symm.trans (congrArg _ (congrArg Subtype.val e.src_eq))
    have ht : ∀ u : E ⟶ E, E.δ 0 (u.app _ e.edge.1) = u.app _ t.1 := fun u ↦
      (app_δ u 0 _).symm.trans (congrArg _ (congrArg Subtype.val e.tgt_eq))
    exact ⟨fun h ↦ h.forward p _ _ (hs f) (ht f) (hs g) (ht g) hz,
      fun h ↦ h.backward p _ _ (hs f) (ht f) (hs g) (ht g) hz⟩
  | refl s => exact Iff.rfl
  | symm s t _ ih => exact ih.symm
  | trans s t u _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Canon
