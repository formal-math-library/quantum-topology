import Canon.DerivedGeometry.SurfaceTFT.Proofs.FoldCones.Lift
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.SliceLifting
import Canon.Lemmas.InfinityCat.Straightening.Homotopy

/-!
# Homotopies with given ends in the operad of presentable infinity-categories

A homotopy of diagrams of infinity-categories between two diagrams in the operad of presentable
infinity-categories lifts to a homotopy in the operad if its components are operators over
identities.  Where the homotopy is constant, so is its lift.

## Main results

* `InfinityCat.PrLTensor.exists_homotopy_lift_rel`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve
open InfinityCat.CatTransfer (intervalEdge)

noncomputable section

namespace InfinityCat.PrLTensor

open PresentableFamily Straightening

/-- **A homotopy whose components are operators over identities lifts to the operad**, with given
ends, and constant where it is constant. -/
theorem exists_homotopy_lift_rel {Z : SSet.{u + 1}} (S : Z.Subcomplex)
    {C₀ C₁ : Z ⟶ PrLTensor.{w, u}} (hν : C₁ ≫ proj = C₀ ≫ proj) (hS : S.ι ≫ C₀ = S.ι ≫ C₁)
    {G : Z ⊗ Δ[1] ⟶ CatInfty.{u}} (h₀ : ι₀ ≫ G = C₀ ≫ toCatInfty) (h₁ : ι₁ ≫ G = C₁ ≫ toCatInfty)
    (hGS : S.ι ▷ Δ[1] ≫ G = fst _ _ ≫ S.ι ≫ C₀ ≫ toCatInfty)
    (hcomp : ∀ v : Z _⦋0⦌,
      ∃ (g : CatFamily.productObj (toCatFamily (vertexFamily (C₀.app _ v))) ⟶
          CatFamily.productObj (toCatFamily (vertexFamily (C₁.app _ v))))
        (o : toCatFamily (vertexFamily (C₀.app _ v)) ⟶ toCatFamily (vertexFamily (C₁.app _ v))),
        IsMultilinear.{w} o ∧
          Straightening.arrowOfEdge (C := CatObj.{u})
            (G.app _ (Z.σ 0 v, intervalEdge 0 1 (Fin.zero_le _))) = Arrow.mk g ∧
          (ComposableArrows.mk₁ (show FinPtd.of.{u + 1} (vertexFamily (C₀.app _ v)).1 ⟶
              FinPtd.of (vertexFamily (C₁.app _ v)).1 from CatFamily.index o) :
            ComposableArrows FinPtd.{u + 1} 1) =
              NFin.{u + 1}.σ 0 (proj.app _ (C₀.app _ v)) ∧
          AreNaturallyEquivalent g (CatFamily.productHom o)) :
    ∃ H : Z ⊗ Δ[1] ⟶ PrLTensor.{w, u}, ι₀ ≫ H = C₀ ∧ ι₁ ≫ H = C₁ ∧
      S.ι ▷ Δ[1] ≫ H = fst _ _ ≫ S.ι ≫ C₀ ∧ H ≫ proj = fst _ _ ≫ C₀ ≫ proj ∧
        AreNaturallyEquivalent (H ≫ toCatInfty) G := by
  let A : (Z ⊗ Δ[1] : SSet.{u + 1}).Subcomplex :=
    S.unionProd (∂Δ[1] : (Δ[1] : SSet.{u + 1}).Subcomplex)
  obtain ⟨f, hf₀, hf₁, hfS⟩ := exists_glueEnds S (fst _ _ ≫ S.ι ≫ C₀) C₀ C₁
    (by rw [ι₀_fst_assoc]) (by rw [ι₁_fst_assoc, hS])
  have hcase {d} (y : (A : SSet.{u + 1}).obj d) :
      (y.1.2 = endSimplex d 0 ∨ y.1.2 = endSimplex d 1) ∨ y.1.1 ∈ S.obj d := by
    refine ((Subcomplex.mem_unionProd_iff _ _ y.1).1 y.2).imp_left fun h => ?_
    obtain ⟨i, hi⟩ := exists_eq_endSimplex_of_mem_boundary h
    fin_cases i
    · exact Or.inl hi
    · exact Or.inr hi
  have hA₀ {d} (z : Z.obj d) : (z, endSimplex d 0) ∈ A.obj d := range_ι₀_le_unionProd S d ⟨z, rfl⟩
  have hA₁ {d} (z : Z.obj d) : (z, endSimplex d 1) ∈ A.obj d := range_ι₁_le_unionProd S d ⟨z, rfl⟩
  have hA (k : (Z ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌) : k ∈ A.obj (op ⦋0⦌) := by
    refine (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl ?_)
    rcases Fin.exists_fin_two.1 ⟨SSet.stdSimplex.obj₀Equiv k.2, rfl⟩ with h | h
    · exact subsetCube.mem_boundary_one_iff.2 (Or.inl h)
    · exact subsetCube.mem_boundary_one_iff.2 (Or.inr h)
  -- the parts of a map on the subset
  have hext {Y : SSet.{u + 1}} {a b : (A : SSet.{u + 1}) ⟶ Y}
      (e₀ : ∀ d z, a.app d ⟨(z, endSimplex d 0), hA₀ z⟩ = b.app d ⟨(z, endSimplex d 0), hA₀ z⟩)
      (e₁ : ∀ d z, a.app d ⟨(z, endSimplex d 1), hA₁ z⟩ = b.app d ⟨(z, endSimplex d 1), hA₁ z⟩)
      (e₂ : ∀ d y, y.1.1 ∈ S.obj d → a.app d y = b.app d y) : a = b := by
    ext d y
    rcases hcase y with (h | h) | h
    · obtain ⟨⟨z, _⟩, hy⟩ := y
      subst h
      exact e₀ d z
    · obtain ⟨⟨z, _⟩, hy⟩ := y
      subst h
      exact e₁ d z
    · exact e₂ d y h
  have hG : A.ι ≫ G = f ≫ toCatInfty := by
    refine hext (fun d z => ?_) (fun d z => ?_) fun d y h => ?_
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ d) z).trans
        (congrArg (toCatInfty.app d) (hf₀ d ⟨(z, endSimplex d 0), hA₀ z⟩ rfl).symm)
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ d) z).trans
        (congrArg (toCatInfty.app d) (hf₁ d ⟨(z, endSimplex d 1), hA₁ z⟩ rfl).symm)
    · refine (ConcreteCategory.congr_hom (NatTrans.congr_app hGS d)
        ((⟨y.1.1, h⟩, y.1.2) : ((S : SSet.{u + 1}) ⊗ Δ[1] : SSet.{u + 1}).obj d)).trans ?_
      exact congrArg (toCatInfty.app d) (hfS d y h).symm
  have hν' : A.ι ≫ fst _ _ ≫ C₀ ≫ proj = f ≫ proj := by
    refine hext (fun d z => ?_) (fun d z => ?_) fun d y h => ?_
    · exact congrArg (proj.app d) (hf₀ d ⟨(z, endSimplex d 0), hA₀ z⟩ rfl).symm
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hν d) z).symm.trans
        (congrArg (proj.app d) (hf₁ d ⟨(z, endSimplex d 1), hA₁ z⟩ rfl).symm)
    · exact congrArg (proj.app d) (hfS d y h).symm
  refine Exists.elim (FieldTheoryResults.SurfaceTFT.exists_extension_areNaturallyEquivalent A hA f G
    (fst _ _ ≫ C₀ ≫ proj) hG hν' fun {k l} e => ?_)
    fun H ⟨hH, hHν, hHG⟩ => ⟨H, ?_, ?_, ?_, hHν, hHG⟩
  · by_cases he : e.edge ∈ A.obj (op ⦋1⦌)
    · have e₁ : (A : SSet.{u + 1}).δ 1 ⟨e.edge, he⟩ = ⟨k, hA k⟩ := Subtype.ext e.src_eq
      have e₀ : (A : SSet.{u + 1}).δ 0 ⟨e.edge, he⟩ = ⟨l, hA l⟩ := Subtype.ext e.tgt_eq
      obtain ⟨o, ho, hg, hi⟩ := exists_operatorArrow_toCatInfty (f.app _ ⟨e.edge, he⟩)
        (x := f.app _ ⟨k, hA k⟩) (y := f.app _ ⟨l, hA l⟩)
        ((SSet.δ_naturality_apply f 1 ⟨e.edge, he⟩).symm.trans (congrArg (f.app (op ⦋0⦌)) e₁))
        ((SSet.δ_naturality_apply f 0 ⟨e.edge, he⟩).symm.trans (congrArg (f.app (op ⦋0⦌)) e₀))
      have g₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋1⦌)) ⟨e.edge, he⟩
      have g₂ := ConcreteCategory.congr_hom (NatTrans.congr_app hν' (op ⦋1⦌)) ⟨e.edge, he⟩
      refine ⟨_, o, ho, ?_, ?_, areNaturallyEquivalent_refl _⟩
      · exact (congrArg Straightening.arrowOfEdge g₁).trans hg
      · exact g₂.trans hi
    · obtain ⟨⟨σ, a⟩, hk, hl⟩ := e
      have hne : stdSimplex.asOrderHom a 0 = 0 ∧ stdSimplex.asOrderHom a 1 = 1 :=
        ⟨(Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_right fun h => he
            ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
              (subsetCube.mem_boundary_one_iff.2 (Or.inr h)))),
          (Fin.exists_fin_two.1 ⟨_, rfl⟩).resolve_left fun h => he
            ((Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl
              (subsetCube.mem_boundary_one_iff.2 (Or.inl h))))⟩
      obtain rfl : a = intervalEdge 0 1 zero_le_one := SSet.stdSimplex.ext _ _ fun i => by
        fin_cases i
        · exact hne.1
        · exact hne.2
      have ek : f.app _ ⟨k, hA k⟩ = C₀.app _ k.1 := hf₀ _ ⟨k, hA k⟩ (by
        refine (congrArg Prod.snd hk).symm.trans (SSet.stdSimplex.ext _ _ fun i => ?_)
        fin_cases i
        rfl)
      have el : f.app _ ⟨l, hA l⟩ = C₁.app _ l.1 := hf₁ _ ⟨l, hA l⟩ (by
        refine (congrArg Prod.snd hl).symm.trans (SSet.stdSimplex.ext _ _ fun i => ?_)
        fin_cases i
        rfl)
      rw [ek, el]
      obtain ⟨o₁, ho₁, hg₁, hi₁⟩ := exists_operatorArrow_toCatInfty (C₀.app _ σ)
        (x := C₀.app _ k.1) (y := C₀.app _ l.1)
        ((SSet.δ_naturality_apply C₀ 1 σ).symm.trans (congrArg (C₀.app _) (congrArg Prod.fst hk)))
        ((SSet.δ_naturality_apply C₀ 0 σ).symm.trans (congrArg (C₀.app _) (congrArg Prod.fst hl)))
      obtain ⟨g₀, o₀, ho₀, hg₀, hi₀, hgo₀⟩ := hcomp l.1
      -- the edge is the composite of an edge of the start and a component
      obtain ⟨d₂, d₀, d₁⟩ := CatTransfer.δ_intervalTriangle.{u + 1} 0 0 1 le_rfl zero_le_one
      let T : (Z ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
        (Z.σ 1 σ, CatTransfer.intervalTriangle 0 0 1 le_rfl zero_le_one)
      have hT₁ : (Z ⊗ Δ[1] : SSet.{u + 1}).δ 1 T = (σ, intervalEdge 0 1 zero_le_one) :=
        Prod.ext (δ_comp_σ_self_apply (n := 1) 1 σ) d₁
      have hT₀ : (Z ⊗ Δ[1] : SSet.{u + 1}).δ 0 T = (Z.σ 0 l.1, intervalEdge 0 1 zero_le_one) :=
        Prod.ext ((δ_comp_σ_of_le_apply (n := 0) (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl
          σ).trans (congrArg (Z.σ 0) (congrArg Prod.fst hl))) d₀
      have hT₂ : (Z ⊗ Δ[1] : SSet.{u + 1}).δ 2 T = (σ, intervalEdge 0 0 le_rfl) :=
        Prod.ext (δ_comp_σ_succ_apply (n := 1) 1 σ) d₂
      have hv {v : (Z ⊗ Δ[1] : SSet.{u + 1}) _⦋0⦌} {x : PrLTensor.{w, u} _⦋0⦌}
          (hx : f.app _ ⟨v, hA v⟩ = x) : (EnrichedFunctor.obj (G.app _ v) ⟨⟨0⟩⟩ : CatObj.{u}) =
            CatFamily.productObj (toCatFamily (vertexFamily x)) := by
        subst hx
        exact congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
          (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋0⦌)) ⟨v, hA v⟩)
      obtain ⟨g, hg⟩ := exists_arrow (Edge.mk' (G.app (op ⦋1⦌) (σ, intervalEdge 0 1 zero_le_one)))
        (A := CatFamily.productObj (toCatFamily (vertexFamily (C₀.app _ k.1))))
        (B := CatFamily.productObj (toCatFamily (vertexFamily (C₁.app _ l.1))))
        ((congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
          ((SSet.δ_naturality_apply G 1 _).symm.trans (congrArg (G.app _) hk))).trans (hv ek))
        ((congrArg (fun v : CatInfty.{u} _⦋0⦌ => (EnrichedFunctor.obj v ⟨⟨0⟩⟩ : CatObj.{u}))
          ((SSet.δ_naturality_apply G 0 _).symm.trans (congrArg (G.app _) hl))).trans (hv el))
      have htri : AreNaturallyEquivalent
          (X := (CatFamily.productObj (toCatFamily (vertexFamily (C₀.app _ k.1)))).carrier)
          (Y := (CatFamily.productObj (toCatFamily (vertexFamily (C₁.app _ l.1)))).carrier) g
          (CatFamily.productHom o₁ ≫ g₀) := by
        refine areNaturallyEquivalent_of_triangle (G.app _ T) ?_ ?_ ?_
        · rw [← SSet.δ_naturality_apply, hT₂]
          have hσ : (σ, intervalEdge 0 0 le_rfl) = (ι₀ : Z ⟶ Z ⊗ Δ[1]).app (op ⦋1⦌) σ :=
            Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)
          exact (congrArg (Straightening.arrowOfEdge (C := CatObj.{u}))
            ((congrArg (G.app _) hσ).trans
              (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⦋1⦌)) σ))).trans hg₁
        · rw [← SSet.δ_naturality_apply, hT₀]
          exact hg₀
        · rw [← SSet.δ_naturality_apply, hT₁]
          exact hg
      refine ⟨g, o₁ ≫ o₀, isMultilinear_comp ho₁ ho₀, hg, hi₁.trans
        (mk₁_comp_of_degenerate _ _ _ hi₀).symm, htri.trans ?_⟩
      refine (hgo₀.comp_left (CatFamily.productHom o₁)).trans ?_
      exact (congrArg (AreNaturallyEquivalent _) (CatFamily.productHom_comp o₁ o₀).symm).mp
        (areNaturallyEquivalent_refl _)
  · ext d z
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨(z, endSimplex d 0), hA₀ z⟩).trans
      (hf₀ d _ rfl)
  · ext d z
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨(z, endSimplex d 1), hA₁ z⟩).trans
      (hf₁ d _ rfl)
  · ext d ⟨z, t⟩
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app hH d) ⟨(z.1, t),
      (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr z.2)⟩).trans (hfS d _ z.2)

end InfinityCat.PrLTensor
