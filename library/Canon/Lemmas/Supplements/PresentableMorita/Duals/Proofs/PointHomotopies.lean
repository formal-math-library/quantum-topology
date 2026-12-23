import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.PointEnds

/-!
# Moving lifted algebras along homotopies of algebras

A family of lifted algebras is moved along a homotopy of the composite algebras under it.  Where the
homotopy is constant, and over parts of the shape where it is so, the lifted algebras stay.

## Main results

* `Supplements.IsMonoidalFibration.exists_lifted_homotopy`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open HigherCat HigherCat.Bridge InfinityCat
open SSet (ι₀ ι₁)

noncomputable section

namespace Supplements.IsMonoidalFibration

variable {n : ℕ} {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w)
  (hn : 1 ≤ n) {k : SegalGamma} {J I₁ I₂ : Fin n → SimplexCategory} (g₁ : I₁ ⟶ J) (g₂ : I₂ ⟶ J)
  {B : SSet.{u}} (A : B.Subcomplex) (l : B ⟶ h.lifted k J) (H : B ⊗ Δ[1] ⟶ composite q k J)
  (h₀ : ι₀ ≫ H = l ≫ h.forgetAlg k J)
  (hA : A.ι ▷ _ ≫ H = fst _ _ ≫ A.ι ≫ l ≫ h.forgetAlg k J)
  (h₁ : H ≫ h.restrComposite hn k g₁ = fst _ _ ≫ l ≫ h.forgetAlg k J ≫ h.restrComposite hn k g₁)
  (h₂ : H ≫ h.restrComposite hn k g₂ = fst _ _ ≫ l ≫ h.forgetAlg k J ≫ h.restrComposite hn k g₂)

include h₀ hA h₁ h₂

/-- **Families of lifted algebras move along homotopies** and stay where these are constant. -/
theorem exists_lifted_homotopy : ∃ l' : B ⟶ h.lifted k J, l' ≫ h.forgetAlg k J = ι₁ ≫ H ∧
    A.ι ≫ l' = A.ι ≫ l ∧ l' ≫ h.restrLifted hn k g₁ = l ≫ h.restrLifted hn k g₁ ∧
      l' ≫ h.restrLifted hn k g₂ = l ≫ h.restrLifted hn k g₂ := by
  have : SSet.Quasicategory V := h.quasicategory_base
  let K := gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} J
  let U := unionPart (partMap k g₁) (partMap k g₂)
  let v₀ : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  let D := (U.unionProd A).unionProd (SSet.Subcomplex.ofSimplex v₀)
  let C : (K ⊗ B) ⊗ Δ[1] ⟶ W := fst _ _ ≫ algFamily l
  let G : (K ⊗ B) ⊗ Δ[1] ⟶ V := (α_ K B Δ[1]).hom ≫ algFamily H
  have hpart : ∀ {I : Fin n → SimplexCategory} (g : I ⟶ J)
      (_ : H ≫ h.restrComposite hn k g = fst _ _ ≫ l ≫ h.forgetAlg k J ≫ h.restrComposite hn k g)
      (d : SimplexCategoryᵒᵖ) (z : (gammaUnder.{u}.obj (op k) ⊗ NDelta.over.{u} I).obj d)
      (b : B.obj d) (t : (Δ[1] : SSet.{u}).obj d),
      (algFamily (l ≫ h.forgetAlg k J)).app d ((partMap k g).app d z, b) =
        (algFamily H).app d ((partMap k g).app d z, (b, t)) := fun {I} g hg d z b t => by
    have e : partMap k g ▷ _ ≫ algFamily H =
        partMap k g ▷ _ ≫ _ ◁ fst B Δ[1] ≫ algFamily (l ≫ h.forgetAlg k J) := by
      refine (algFamily_comp_restrAlg
        ((exists_predStable_deltaPower h.base hn h.good).1 k) g H).symm.trans ?_
      rw [hg, ← algFamily_comp, ← Category.assoc l, ← Category.assoc]
      exact algFamily_comp_restrAlg ((exists_predStable_deltaPower h.base hn h.good).1 k) g _
    exact (congrArg (fun φ => φ.app d (z, (b, t))) e).symm
  have hD : (D.ι ≫ C) ≫ w = D.ι ≫ G := by
    have hl : algFamily l ≫ w = algFamily (l ≫ h.forgetAlg k J) :=
      (h.algFamily_comp_forgetAlg k J l).symm
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ ?_
    rintro ⟨⟨⟨z, b⟩, t⟩, hz⟩
    refine (congrArg (fun φ => φ.app d (z, b)) hl).trans ?_
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hz with ht | hzb
    · obtain ⟨r, rfl⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 ht
      rw [← h₀, algFamily_comp]
      refine congrArg (fun s => (algFamily H).app d (z, (b, s))) ?_
      refine SSet.stdSimplex.ext _ _ fun i => rfl
    rcases (SSet.Subcomplex.mem_unionProd_iff _ _ _).1 hzb with hb | hzU
    · have e : _ ◁ (A.ι ▷ _) ≫ algFamily H =
          _ ◁ (fst _ _ ≫ A.ι) ≫ algFamily (l ≫ h.forgetAlg k J) := by
        rw [← algFamily_comp, hA, ← algFamily_comp, Category.assoc]
      exact (congrArg (fun φ => φ.app d (z, (⟨b, hb⟩, t))) e).symm
    · rcases id hzU with ⟨z, rfl⟩ | ⟨z, rfl⟩
      exacts [hpart g₁ h₁ d z b t, hpart g₂ h₂ d z b t]
  obtain ⟨F, hF, hFw, hFM⟩ := exists_transport_from_vertex_zero h.fibration 1 (U.unionProd A)
    {e : (K ⊗ B : SSet.{u}) _⦋1⦌ | ∃ b, e.2 = B.σ 0 b} G (D.ι ≫ C) hD (by
      rintro ⟨⟨⟨z, b⟩, t⟩, hz⟩ (⟨⟨b, rfl⟩, -⟩ | ⟨-, x, hx⟩)
      · exact h.isCoCartesianEdge_algFamily k J l z b
      · exact (congrArg (fun y => IsCoCartesianEdge w ((algFamily l).app (op ⦋1⦌) y)) hx).mpr
          (isCoCartesianEdge_app_σ h.fibration.1 (algFamily l) x))
  let F' : K ⊗ (B ⊗ Δ[1]) ⟶ W := (α_ K B Δ[1]).inv ≫ F
  have hF'M : ∀ e (x : (B ⊗ Δ[1] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge w (F'.app (op ⦋1⦌) (e, (B ⊗ Δ[1] : SSet.{u}).σ 0 x)) := by
    rintro e ⟨b, s⟩
    exact hFM ((e, B.σ 0 b), (Δ[1] : SSet.{u}).σ 0 s) (Or.inl ⟨⟨b, rfl⟩, s, rfl⟩)
  have hF'w : F' ≫ w = algFamily H := by
    rw [Category.assoc, hFw, Iso.inv_hom_id_assoc]
  obtain ⟨L, hL, hLH⟩ := h.exists_hom_lifted k J H F' hF'w hF'M
  have hval : ∀ (d : SimplexCategoryᵒᵖ) (z : K.obj d) (b : B.obj d),
      (z, b) ∈ (U.unionProd A).obj d →
        (algFamily (ι₁ ≫ L)).app d (z, b) = (algFamily l).app d (z, b) := fun d z b hzb => by
    rw [algFamily_comp, hL]
    exact congrArg (fun φ => φ.app d ⟨((z, b), (ι₁.app d b).2),
      (SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr hzb)⟩) hF
  refine ⟨ι₁ ≫ L, by rw [Category.assoc, hLH], ?_, ?_, ?_⟩
  · refine predAlg_hom_ext ?_
    rw [algFamily_comp, algFamily_comp]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, b⟩ => ?_
    exact hval d z b.1 ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl b.2))
  · refine predAlg_hom_ext ?_
    rw [algFamily_comp_restrAlg, algFamily_comp_restrAlg]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, b⟩ => ?_
    exact hval d _ b ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inl ⟨z, rfl⟩)))
  · refine predAlg_hom_ext ?_
    rw [algFamily_comp_restrAlg, algFamily_comp_restrAlg]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun ⟨z, b⟩ => ?_
    exact hval d _ b ((SSet.Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr (Or.inr ⟨z, rfl⟩)))

end Supplements.IsMonoidalFibration

end
