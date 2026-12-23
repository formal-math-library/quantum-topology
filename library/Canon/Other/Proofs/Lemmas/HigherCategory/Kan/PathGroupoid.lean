import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The path groupoid of a Kan complex

The homotopy category of the `2`-truncation of a Kan complex is a groupoid: its morphisms are
homotopy classes of edges relative to their end points.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon

variable {X Y Z : SSet.{u}}

/-- A `2`-simplex of the truncation and its map out of the standard simplex have the same faces. -/
theorem yonedaEquiv_symm_δ (s : X _⦋2⦌) (i : Fin 3) :
    SSet.stdSimplex.δ i ≫ SSet.yonedaEquiv.symm s = SSet.yonedaEquiv.symm (X.δ i s) :=
  SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _

/-- The faces of the filler of a horn of dimension three. -/
theorem δ_δ_eq (σ : Δ[3] ⟶ X) {i j : Fin 3} (h : i ≤ j) :
    X.δ j (SSet.yonedaEquiv (SSet.stdSimplex.δ i.castSucc ≫ σ)) =
      X.δ i (SSet.yonedaEquiv (SSet.stdSimplex.δ j.succ ≫ σ)) := by
  apply SSet.yonedaEquiv.symm.injective
  rw [← yonedaEquiv_symm_δ, ← yonedaEquiv_symm_δ, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← Category.assoc, ← Category.assoc, SSet.stdSimplex.δ_comp_δ h]

/-- The simplicial identity for two faces, evaluated at a simplex. -/
theorem δ_δ_apply {n : ℕ} {i j : Fin (n + 2)} (h : i ≤ j) (s : X _⦋n + 2⦌) :
    X.δ i (X.δ j.succ s) = X.δ j (X.δ i.castSucc s) :=
  ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ X h) s

/-- The truncation of a quasicategory has the fillers that its homotopy category needs. -/
instance instQuasicategoryTwoTruncation [SSet.Quasicategory X] :
    SSet.Truncated.Quasicategory₂ ((SSet.truncation 2).obj X) where
  fill21 {x₀ x₁ x₂} e e' := by
    let a := SSet.Edge.ofTruncated e
    let b := SSet.Edge.ofTruncated e'
    let f : ∀ (j : Fin 3) (_ : j ≠ 1), (Δ[1] : SSet.{u}) ⟶ X := fun j _ ↦
      if j = 0 then SSet.yonedaEquiv.symm b.edge else SSet.yonedaEquiv.symm a.edge
    obtain ⟨τ, hτ⟩ := SSet.horn.IsCompatible.exists_desc (n := 1) (i := 1) (f := f)
      ((SSet.horn.isCompatible_iff f).2 fun j k hj hk hjk ↦ by
        obtain ⟨rfl, rfl⟩ : j = 0 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
        refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (Eq.trans ?_
          (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
        exact congrArg SSet.yonedaEquiv.symm (b.src_eq.trans a.tgt_eq.symm))
    obtain ⟨φ, rfl⟩ := SSet.Quasicategory.hornFilling (S := X) (by decide : (0 : Fin 3) < 1)
      (by decide) τ
    have hφ : ∀ (j : Fin 3) (hj : j ≠ 1), SSet.stdSimplex.δ j ≫ φ = f j hj := fun j hj ↦
      (SSet.horn.ι_ι_assoc 1 j hj φ).symm.trans (hτ j hj)
    let s := SSet.yonedaEquiv φ
    have hs : ∀ (j : Fin 3) (hj : j ≠ 1), X.δ j s = SSet.yonedaEquiv (f j hj) := fun j hj ↦ by
      rw [← hφ j hj, SSet.stdSimplex.yonedaEquiv_δ_comp]
    have h0 : X.δ 0 s = b.edge := (hs 0 (by decide)).trans (Equiv.apply_symm_apply _ _)
    have h2 : X.δ 2 s = a.edge := (hs 2 (by decide)).trans (Equiv.apply_symm_apply _ _)
    let c : SSet.Edge (X := X) x₀ x₂ := SSet.Edge.mk (X.δ 1 s)
      (by rw [← a.src_eq, ← h2]; exact (δ_δ_apply (i := (1 : Fin 2)) (j := 1) le_rfl s).symm)
      (by rw [← b.tgt_eq, ← h0]; exact δ_δ_apply (i := (0 : Fin 2)) (j := 0) le_rfl s)
    exact ⟨⟨c.toTruncated, (SSet.Edge.CompStruct.mk (e₀₁ := a) (e₁₂ := b) (e₀₂ := c) s
      h2 h0 rfl).toTruncated⟩⟩
  fill31 {x₀ x₁ x₂ x₃ a b c ab bc abc} t₃ t₀ t₂ := by
    obtain ⟨s₃, h32, h30, h31⟩ := t₃
    obtain ⟨s₀, h02, h00, h01⟩ := t₀
    obtain ⟨s₂, h22, h20, h21⟩ := t₂
    obtain ⟨ψ, hψ⟩ := SSet.Quasicategory.hornFilling (S := X) (by decide : (0 : Fin 4) < 1)
      (by decide) (SSet.horn₃₁.desc (SSet.yonedaEquiv.symm s₀) (SSet.yonedaEquiv.symm s₂)
        (SSet.yonedaEquiv.symm s₃)
        ((yonedaEquiv_symm_δ _ _).trans ((congrArg _ (h02.trans h30.symm)).trans
          (yonedaEquiv_symm_δ _ _).symm))
        ((yonedaEquiv_symm_δ _ _).trans ((congrArg _ (h01.trans h20.symm)).trans
          (yonedaEquiv_symm_δ _ _).symm))
        ((yonedaEquiv_symm_δ _ _).trans ((congrArg _ (h22.trans h32.symm)).trans
          (yonedaEquiv_symm_δ _ _).symm)))
    have face : ∀ (j : Fin 4) (hj : j ≠ 1),
        SSet.horn.ι (1 : Fin 4) j hj ≫ SSet.horn₃₁.desc _ _ _ _ _ _ = SSet.stdSimplex.δ j ≫ ψ :=
      fun j hj ↦ (congrArg (_ ≫ ·) hψ).trans (SSet.horn.ι_ι_assoc 1 j hj ψ)
    have e₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 4) ≫ ψ) = s₀ := by
      rw [← face 0 (by decide), SSet.horn₃₁.ι₀_desc]; exact Equiv.apply_symm_apply _ _
    have e₂ : SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 4) ≫ ψ) = s₂ := by
      rw [← face 2 (by decide), SSet.horn₃₁.ι₂_desc]; exact Equiv.apply_symm_apply _ _
    have e₃ : SSet.yonedaEquiv (SSet.stdSimplex.δ (3 : Fin 4) ≫ ψ) = s₃ := by
      rw [← face 3 (by decide), SSet.horn₃₁.ι₃_desc]; exact Equiv.apply_symm_apply _ _
    refine ⟨⟨SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 4) ≫ ψ), ?_, ?_, ?_⟩⟩
    · exact ((δ_δ_eq ψ (i := 1) (j := 2) (by decide)).trans
        (congrArg (fun t ↦ X.δ 1 t) e₃)).trans h31
    · exact ((δ_δ_eq ψ (i := 0) (j := 0) le_rfl).symm.trans
        (congrArg (fun t ↦ X.δ 0 t) e₀)).trans h00
    · exact ((δ_δ_eq ψ (i := 1) (j := 1) le_rfl).trans
        (congrArg (fun t ↦ X.δ 1 t) e₂)).trans h21
  fill32 {x₀ x₁ x₂ x₃ a b c ab bc abc} t₃ t₀ t₁ := by
    obtain ⟨s₃, h32, h30, h31⟩ := t₃
    obtain ⟨s₀, h02, h00, h01⟩ := t₀
    obtain ⟨s₁, h12, h10, h11⟩ := t₁
    obtain ⟨ψ, hψ⟩ := SSet.Quasicategory.hornFilling (S := X) (by decide : (0 : Fin 4) < 2)
      (by decide) (SSet.horn₃₂.desc (SSet.yonedaEquiv.symm s₀) (SSet.yonedaEquiv.symm s₁)
        (SSet.yonedaEquiv.symm s₃)
        ((yonedaEquiv_symm_δ _ _).trans ((congrArg _ (h12.trans h31.symm)).trans
          (yonedaEquiv_symm_δ _ _).symm))
        ((yonedaEquiv_symm_δ _ _).trans ((congrArg _ (h02.trans h30.symm)).trans
          (yonedaEquiv_symm_δ _ _).symm))
        ((yonedaEquiv_symm_δ _ _).trans ((congrArg _ (h00.trans h10.symm)).trans
          (yonedaEquiv_symm_δ _ _).symm)))
    have face : ∀ (j : Fin 4) (hj : j ≠ 2),
        SSet.horn.ι (2 : Fin 4) j hj ≫ SSet.horn₃₂.desc _ _ _ _ _ _ = SSet.stdSimplex.δ j ≫ ψ :=
      fun j hj ↦ (congrArg (_ ≫ ·) hψ).trans (SSet.horn.ι_ι_assoc 2 j hj ψ)
    have e₀ : SSet.yonedaEquiv (SSet.stdSimplex.δ (0 : Fin 4) ≫ ψ) = s₀ := by
      rw [← face 0 (by decide), SSet.horn₃₂.ι₀_desc]; exact Equiv.apply_symm_apply _ _
    have e₁ : SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 4) ≫ ψ) = s₁ := by
      rw [← face 1 (by decide), SSet.horn₃₂.ι₁_desc]; exact Equiv.apply_symm_apply _ _
    have e₃ : SSet.yonedaEquiv (SSet.stdSimplex.δ (3 : Fin 4) ≫ ψ) = s₃ := by
      rw [← face 3 (by decide), SSet.horn₃₂.ι₃_desc]; exact Equiv.apply_symm_apply _ _
    refine ⟨⟨SSet.yonedaEquiv (SSet.stdSimplex.δ (2 : Fin 4) ≫ ψ), ?_, ?_, ?_⟩⟩
    · exact ((δ_δ_eq ψ (i := 2) (j := 2) le_rfl).trans
        (congrArg (fun t ↦ X.δ 2 t) e₃)).trans h32
    · exact ((δ_δ_eq ψ (i := 0) (j := 1) (by decide)).symm.trans
        (congrArg (fun t ↦ X.δ 1 t) e₀)).trans h01
    · exact ((δ_δ_eq ψ (i := 1) (j := 1) le_rfl).symm.trans
        (congrArg (fun t ↦ X.δ 1 t) e₁)).trans h11

/-- The path groupoid of a Kan complex: vertices, and edges up to homotopy relative to their
ends. -/
abbrev PathGroupoid (X : SSet.{u}) : Type u :=
  SSet.Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)

namespace PathGroupoid

open SSet.Truncated (HomotopyCategory₂)

/-- A vertex as an object of the path groupoid. -/
abbrev vertex (x : X _⦋0⦌) : PathGroupoid X := ⟨x⟩

variable [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z]

/-- The class of an edge. -/
def cls {x y : X _⦋0⦌} (e : SSet.Edge x y) : vertex x ⟶ vertex y :=
    HomotopyCategory₂.homMk e.toTruncated

theorem cls_surjective {x y : X _⦋0⦌} : Function.Surjective (cls (x := x) (y := y)) :=
  fun c ↦ let ⟨e, he⟩ := HomotopyCategory₂.homMk_surjective c
    ⟨SSet.Edge.ofTruncated e, he⟩

@[simp] theorem cls_id (x : X _⦋0⦌) : cls (SSet.Edge.id x) = 𝟙 (vertex x) := rfl

theorem cls_comp {x y z : X _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z} {c : SSet.Edge x z}
    (h : SSet.Edge.CompStruct a b c) : cls a ≫ cls b = cls c :=
  h.toTruncated.homotopyCategory₂_fac

/-- Classes multiplying to a third are the sides of a triangle. -/
theorem nonempty_compStruct {x y z : X _⦋0⦌} {a : SSet.Edge x y} {b : SSet.Edge y z}
    {c : SSet.Edge x z} (h : cls a ≫ cls b = cls c) :
    Nonempty (SSet.Edge.CompStruct a b c) :=
  ⟨SSet.Edge.CompStruct.ofTruncated (.ofHomotopyCategory₂Fac h)⟩

/-- Every edge has a right inverse up to homotopy. -/
theorem exists_right_inverse {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    ∃ g : SSet.Edge y x, cls e ≫ cls g = 𝟙 (vertex x) := by
  let f : ∀ (j : Fin 3) (_ : j ≠ 0), (Δ[1] : SSet.{u}) ⟶ X := fun j _ ↦
    if j = 2 then SSet.yonedaEquiv.symm e.edge
    else SSet.yonedaEquiv.symm (SSet.Edge.id x).edge
  obtain ⟨φ, hφ⟩ := SSet.horn.IsCompatible.exists_lift_of_kanComplex (n := 1) (i := 0) (f := f)
    (fun j k hj hk hjk ↦ by
      obtain ⟨rfl, rfl⟩ : j = 1 ∧ k = 2 := by fin_cases j <;> fin_cases k <;> simp_all
      refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (Eq.trans ?_
        (SSet.stdSimplex.δ_comp_yonedaEquiv_symm _ _).symm)
      exact congrArg SSet.yonedaEquiv.symm ((SSet.Edge.id x).src_eq.trans e.src_eq.symm))
  let s := SSet.yonedaEquiv φ
  have hs : ∀ (j : Fin 3) (hj : j ≠ 0), X.δ j s = SSet.yonedaEquiv (f j hj) := fun j hj ↦ by
    rw [← hφ j hj, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have h1 : X.δ 1 s = (SSet.Edge.id x).edge :=
    (hs 1 (by decide)).trans (Equiv.apply_symm_apply _ _)
  have h2 : X.δ 2 s = e.edge := (hs 2 (by decide)).trans (Equiv.apply_symm_apply _ _)
  let g : SSet.Edge y x := SSet.Edge.mk (X.δ 0 s)
    (by rw [← e.tgt_eq, ← h2]; exact (δ_δ_apply (i := (0 : Fin 2)) (j := 1) (by decide) s).symm)
    (by rw [← (SSet.Edge.id x).tgt_eq, ← h1]; exact (δ_δ_apply (i := (0 : Fin 2))
        (j := 0) le_rfl s).symm)
  exact ⟨g, cls_comp (SSet.Edge.CompStruct.mk (e₀₁ := e) (e₁₂ := g)
    (e₀₂ := SSet.Edge.id x) s h2 rfl h1)⟩

instance : IsGroupoid (PathGroupoid X) where
  all_isIso {a b} f := by
    have right : ∀ {a b : PathGroupoid X} (f : a ⟶ b), ∃ g, f ≫ g = 𝟙 a := by
      intro a b f
      obtain ⟨e, rfl⟩ := cls_surjective f
      exact ⟨_, (exists_right_inverse e).choose_spec⟩
    obtain ⟨g, hg⟩ := right f
    obtain ⟨h, hh⟩ := right g
    have hfh : f = h := by
      rw [← Category.comp_id f, ← hh, ← Category.assoc, hg, Category.id_comp]
    exact ⟨⟨g, hg, hfh ▸ hh⟩⟩

theorem cls_ofEq {x y x' y' : X _⦋0⦌} (e : SSet.Edge x y) (e' : SSet.Edge x' y')
    (hx : x = x') (hy : y = y') (he : e.edge = e'.edge) :
    cls e' = eqToHom (congrArg vertex hx.symm) ≫ cls e ≫ eqToHom (congrArg vertex hy) := by
  subst hx hy
  obtain rfl : e = e' := SSet.Edge.ext he
  simp

/-- The functor of path groupoids induced by a map of Kan complexes. -/
def map (f : X ⟶ Y) : PathGroupoid X ⥤ PathGroupoid Y where
  obj a := vertex (f.app _ a.pt)
  map {a b} := Quotient.lift
    (fun e : SSet.Truncated.Edge a.pt b.pt ↦ cls ((SSet.Edge.ofTruncated e).map f))
    (fun e e' h ↦ by
      obtain ⟨h⟩ := h
      have := cls_comp ((SSet.Edge.CompStruct.ofTruncated
        (e₀₁ := SSet.Edge.ofTruncated e) (e₁₂ := SSet.Edge.id b.pt)
        (e₀₂ := SSet.Edge.ofTruncated e') h).map f)
      erw [SSet.Edge.map_id, cls_id, Category.comp_id] at this
      exact this)
  map_id a := by
    refine Eq.trans ?_ (cls_id _)
    exact congrArg cls (SSet.Edge.map_id _ f)
  map_comp {a b c} g h := by
    obtain ⟨u, rfl⟩ := cls_surjective g
    obtain ⟨v, rfl⟩ := cls_surjective h
    obtain ⟨w, hw⟩ := cls_surjective (cls u ≫ cls v)
    obtain ⟨t⟩ := nonempty_compStruct hw.symm
    rw [← hw]
    exact (cls_comp (t.map f)).symm

@[simp] theorem map_cls (f : X ⟶ Y) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (map f).map (cls e) = cls (e.map f) := rfl

end PathGroupoid

end Canon
