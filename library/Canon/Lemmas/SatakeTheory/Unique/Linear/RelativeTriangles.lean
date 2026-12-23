import Canon.Lemmas.InfinityCat.CoCartesianFamiliesFibration
import Canon.Lemmas.SSet.KanHomotopy

/-!
# Families of triangles relative to a part of their parameters

A family of horns whose initial edges are coCartesian has a family of fillers, which may be
prescribed on a part of the parameters.  So a homotopy factors through a coCartesian one with the
same start, in a given way on a part of its source.

See more: Lurie, *Higher topos theory*, Proposition 3.1.2.3.

## Main results

* `SatakeTheory.exists_family_horn_filler_rel`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace SatakeTheory

variable {P X S : SSet.{u}} [Quasicategory S] {q : X ⟶ S}

/-- **A family of horns whose initial edges are coCartesian has a family of fillers**, relative to
a part of its parameters. -/
theorem exists_family_horn_filler_rel (hq : IsCoCartesianFibration q) (A : P.Subcomplex) {n : ℕ}
    (σ₀ : P ⊗ (Λ[n + 2, 0] : SSet.{u}) ⟶ X) (ρ : (A : SSet.{u}) ⊗ Δ[n + 2] ⟶ X)
    (τ : P ⊗ Δ[n + 2] ⟶ S) (hσ₀ : σ₀ ≫ q = P ◁ Λ[n + 2, 0].ι ≫ τ)
    (hρ : ρ ≫ q = A.ι ▷ Δ[n + 2] ≫ τ)
    (hσρ : A.ι ▷ (Λ[n + 2, 0] : SSet.{u}) ≫ σ₀ = (A : SSet.{u}) ◁ Λ[n + 2, 0].ι ≫ ρ)
    (hedge : ∀ k : P _⦋0⦌, IsCoCartesianEdge q (σ₀.app _ (P.σ 0 k, hornInitialEdge n))) :
    ∃ σ : P ⊗ Δ[n + 2] ⟶ X, P ◁ Λ[n + 2, 0].ι ≫ σ = σ₀ ∧ A.ι ▷ Δ[n + 2] ≫ σ = ρ ∧ σ ≫ q = τ := by
  have := hq.1
  let Λ := (Λ[n + 2, 0] : (Δ[n + 2] : SSet.{u}).Subcomplex)
  let D := A.unionProd Λ
  have sq := Subcomplex.unionProd.isPushout A Λ
  let f : (D : SSet.{u}) ⟶ X := sq.desc σ₀ ρ hσρ
  have hf₁ : Subcomplex.unionProd.ι₁ A Λ ≫ f = σ₀ := sq.inl_desc _ _ _
  have hf₂ : Subcomplex.unionProd.ι₂ A Λ ≫ f = ρ := sq.inr_desc _ _ _
  have hfq : f ≫ q = D.ι ≫ τ := by
    apply sq.hom_ext
    · rw [reassoc_of% hf₁, hσ₀, Subcomplex.unionProd.ι₁_ι_assoc]
    · rw [reassoc_of% hf₂, hρ, Subcomplex.unionProd.ι₂_ι_assoc]
  let z : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let m : Δ[1] ⊗ (P ⊗ Δ[n + 2]) ⟶ P ⊗ Δ[n + 2] :=
    lift (snd _ _ ≫ fst _ _) (lift (fst _ _) (snd _ _ ≫ snd _ _) ≫ initialRetraction n)
  let r₀ : P ⊗ Δ[n + 2] ⟶ (D : SSet.{u}) := Subcomplex.lift (lift (SSet.const z) (𝟙 _) ≫ m) (by
    rintro d _ ⟨y, rfl⟩
    exact (Subcomplex.mem_unionProd_iff A Λ _).2
      (Or.inl (initialRetraction_zero_mem_horn n _ (fun _ => rfl) y.2)))
  let R : Δ[1] ⊗ (D : SSet.{u}) ⟶ (D : SSet.{u}) := Subcomplex.lift (Δ[1] ◁ D.ι ≫ m) (by
    rintro d _ ⟨⟨t, y⟩, rfl⟩
    exact (Subcomplex.mem_unionProd_iff A Λ _).2 (((Subcomplex.mem_unionProd_iff A Λ _).1 y.2).imp
      (initialRetraction_mem_horn n t) id))
  have hR : R ≫ D.ι = Δ[1] ◁ D.ι ≫ m := Subcomplex.lift_ι _ _
  have hr₀ : r₀ ≫ D.ι = lift (SSet.const z) (𝟙 _) ≫ m := Subcomplex.lift_ι _ _
  obtain ⟨l, hlq, hli, -, -⟩ := hq.exists_transport_of_mono D.ι (r₀ ≫ f) (m ≫ τ) (R ≫ f)
    (by rw [Category.assoc, hfq, reassoc_of% hr₀])
    (by rw [Category.assoc, hfq, reassoc_of% hR])
    (by
      rw [← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ f) ((cancel_mono D.ι).1 ?_)
      rw [Category.assoc, hR, Category.assoc, hr₀, lift_whiskerLeft_assoc, Category.id_comp,
        comp_lift_assoc, comp_const, Category.comp_id])
    (fun a => by
      obtain ⟨⟨k, y⟩, hky⟩ := a
      have key : SSet.yonedaEquiv (lift (𝟙 Δ[1]) (SSet.const (Y := (D : SSet.{u}))
          ⟨(k, y), hky⟩) ≫ R ≫ f) = f.app _ (R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]),
            (D : SSet.{u}).σ 0 ⟨(k, y), hky⟩)) :=
        congrArg (fun w => f.app _ (R.app _ w)) (Prod.ext rfl
          (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (D : SSet.{u}).map r.op ⟨(k, y), hky⟩)
            (Subsingleton.elim _ _)))
      rw [key]
      by_cases h1 : stdSimplex.asOrderHom y 0 = 1
      · have e : R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (D : SSet.{u}).σ 0 ⟨(k, y), hky⟩) =
            (Subcomplex.unionProd.ι₁ A Λ).app _ (P.σ 0 k, hornInitialEdge n) := by
          refine Subtype.ext (Prod.ext rfl (CoCartesianCancel.edge_ext ?_ ?_)) <;>
            refine (asOrderHom_initialRetraction n _ _ _).trans ?_
          · exact if_pos ⟨rfl, h1⟩
          · exact (if_neg fun h => (show (1 : Fin 2) ≠ 0 by decide) h.1).trans h1
        rw [e]
        exact (congrArg (fun φ : P ⊗ (Λ : SSet.{u}) ⟶ X => φ.app (op ⦋1⦌)
          (P.σ 0 k, hornInitialEdge n)) hf₁).symm ▸ hedge k
      · have e : R.app _ (SSet.yonedaEquiv (𝟙 Δ[1]), (D : SSet.{u}).σ 0 ⟨(k, y), hky⟩) =
            (D : SSet.{u}).σ 0 ⟨(k, y), hky⟩ := by
          refine Subtype.ext (Prod.ext rfl (CoCartesianCancel.edge_ext ?_ ?_)) <;>
            refine (asOrderHom_initialRetraction n _ _ _).trans (if_neg fun h => h1 h.2)
        rw [e]
        exact (σ_naturality_apply f 0 (⟨(k, y), hky⟩ : (D : SSet.{u}) _⦋0⦌)).symm ▸
          isCoCartesianEdge_σ hq.1 _)
  let γ : (Δ[n + 2] : SSet.{u}) ⟶ Δ[1] := SSet.stdSimplex.map (SimplexCategory.Hom.mk
    ⟨fun j => if j = 0 then 0 else 1, fun a b h => by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.trans hb.le) (Fin.zero_le _)) ha
      · exact le_rfl⟩)
  have hs : ∀ d (y : (Δ[n + 2] : SSet.{u}).obj d),
      (initialRetraction n).app d (γ.app d y, y) = y := fun d y =>
    SSet.stdSimplex.ext _ _ fun m => by
      change stdSimplex.asOrderHom _ m = stdSimplex.asOrderHom y m
      refine (asOrderHom_initialRetraction n _ _ _).trans (if_neg fun ⟨h₁, h₂⟩ => ?_)
      have h : stdSimplex.asOrderHom (γ.app d y) m =
          if stdSimplex.asOrderHom y m = 0 then 0 else 1 := rfl
      rw [h, h₂, if_neg (by simp)] at h₁
      simp at h₁
  have hD : D.ι ≫ lift (snd _ _ ≫ γ) (𝟙 _) ≫ l = f := by
    ext d y
    refine (congrArg (fun φ : Δ[1] ⊗ (D : SSet.{u}) ⟶ X => φ.app d (γ.app d y.1.2, y)) hli).trans
      (congrArg (f.app d) (Subtype.ext (Prod.ext rfl (hs d y.1.2))))
  refine ⟨lift (snd _ _ ≫ γ) (𝟙 _) ≫ l, ?_, ?_, ?_⟩
  · rw [← hf₁, ← hD, Subcomplex.unionProd.ι₁_ι_assoc]
  · rw [← hf₂, ← hD, Subcomplex.unionProd.ι₂_ι_assoc]
  · rw [Category.assoc, hlq]
    ext d ⟨k, y⟩
    exact congrArg (fun w => τ.app d (k, w)) (hs d y)

/-- **Triangles with a coCartesian first side**: a family of arrows factors through a family of
coCartesian arrows with the same starts, over given triangles of the base and in a given way on a
part of the parameters. -/
theorem exists_factor_triangle (hq : IsCoCartesianFibration q) (A : P.Subcomplex)
    (a b : P ⊗ Δ[1] ⟶ X) (hab : ι₀ ≫ a = ι₀ ≫ b) (τ : P ⊗ Δ[2] ⟶ S)
    (ha : P ◁ stdSimplex.δ 2 ≫ τ = a ≫ q) (hb : P ◁ stdSimplex.δ 1 ≫ τ = b ≫ q)
    (ρ : (A : SSet.{u}) ⊗ Δ[2] ⟶ X) (hρ : ρ ≫ q = A.ι ▷ Δ[2] ≫ τ)
    (hρa : (A : SSet.{u}) ◁ stdSimplex.δ 2 ≫ ρ = A.ι ▷ Δ[1] ≫ a)
    (hρb : (A : SSet.{u}) ◁ stdSimplex.δ 1 ≫ ρ = A.ι ▷ Δ[1] ≫ b)
    (hc : ∀ k, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ a))) :
    ∃ σ : P ⊗ Δ[2] ⟶ X, A.ι ▷ Δ[2] ≫ σ = ρ ∧ P ◁ stdSimplex.δ 2 ≫ σ = a ∧
      P ◁ stdSimplex.δ 1 ≫ σ = b ∧ σ ≫ q = τ := by
  have hP := horn₂₀.isPushout.{u}.map (tensorLeft P)
  let σ₀ : P ⊗ (Λ[2, 0] : SSet.{u}) ⟶ X := hP.desc a b (by
    change (P ◁ _) ≫ _ = (P ◁ _) ≫ _
    rw [SSet.KanHomotopy.whiskerLeft_δ_one, Category.assoc, Category.assoc, hab])
  have h₀₁ : (P ◁ horn₂₀.ι₀₁) ≫ σ₀ = a := hP.inl_desc _ _ _
  have h₀₂ : (P ◁ horn₂₀.ι₀₂) ≫ σ₀ = b := hP.inr_desc _ _ _
  obtain ⟨σ, hσ, hσρ, hστ⟩ := exists_family_horn_filler_rel hq A (n := 0) σ₀ ρ τ
    (by
      refine hP.hom_ext ?_ ?_
      · change (P ◁ horn₂₀.ι₀₁) ≫ σ₀ ≫ q = (P ◁ horn₂₀.ι₀₁) ≫ P ◁ Λ[2, 0].ι ≫ τ
        rw [reassoc_of% h₀₁, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι 0 2 (by simp), ha]
      · change (P ◁ horn₂₀.ι₀₂) ≫ σ₀ ≫ q = (P ◁ horn₂₀.ι₀₂) ≫ P ◁ Λ[2, 0].ι ≫ τ
        rw [reassoc_of% h₀₂, ← MonoidalCategory.whiskerLeft_comp_assoc, horn.ι_ι 0 1 (by simp), hb])
    hρ
    (by
      refine (horn₂₀.isPushout.{u}.map (tensorLeft (A : SSet.{u}))).hom_ext ?_ ?_
      · change (_ ◁ horn₂₀.ι₀₁) ≫ _ = (_ ◁ horn₂₀.ι₀₁) ≫ _
        rw [whisker_exchange_assoc, h₀₁, ← MonoidalCategory.whiskerLeft_comp_assoc,
          horn.ι_ι 0 2 (by simp), hρa]
      · change (_ ◁ horn₂₀.ι₀₂) ≫ _ = (_ ◁ horn₂₀.ι₀₂) ≫ _
        rw [whisker_exchange_assoc, h₀₂, ← MonoidalCategory.whiskerLeft_comp_assoc,
          horn.ι_ι 0 1 (by simp), hρb])
    fun k => by
      have h : horn₂₀.ι₀₁.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) = hornInitialEdge.{u} 0 := by
        apply Subtype.ext
        ext l
        fin_cases l <;> rfl
      refine (congrArg (IsCoCartesianEdge q) ?_).mpr (hc k)
      rw [← h]
      refine (congrArg (fun f : P ⊗ Δ[1] ⟶ X => f.app _ (P.σ 0 k, SSet.yonedaEquiv (𝟙 Δ[1])))
        h₀₁).trans (congrArg (fun x => a.app _ (x, SSet.yonedaEquiv (𝟙 Δ[1]))) ?_)
      exact congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => P.map r.op k) (Subsingleton.elim _ _)
  refine ⟨σ, hσρ, ?_, ?_, hστ⟩
  · rw [← horn.ι_ι 0 2 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hσ]
    exact h₀₁
  · rw [← horn.ι_ι 0 1 (by simp), MonoidalCategory.whiskerLeft_comp_assoc, hσ]
    exact h₀₂

end SatakeTheory
