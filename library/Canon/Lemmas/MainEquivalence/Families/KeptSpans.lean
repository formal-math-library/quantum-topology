import Canon.Lemmas.MainEquivalence.Families.KeptPoints

/-!
# Maps of families over spans that read kept colours

A map of families on correspondences over a span of operators reads some of the positions.  If these
are all kept by a restriction to some of the colours, and all points over the operations of kept
colours are points of these colours, the map depends only on the restricted sections.

## Main results

* `SatakeTheory.MainEquivalence.exists_span_eq_keep`
-/

universe w

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory InfinityCat

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {O O' O₂ D : Type w} [Category.{0} O] [Category.{0} O'] [Category.{0} O₂] [Category.{0} D]
  {C : O ⥤ O'} {π : O ⥤ FinPtd.{w}} {π' : O' ⥤ FinPtd.{w}} {π₂ : O₂ ⥤ FinPtd.{w}}

section Positions

variable {Φ₁ : D ⥤ O'} {Φ₂ : D ⥤ O₂} {δ : D ⥤ FinPtd.{w}} {ι₁ : PositionEmbedding Φ₁ δ π'}
  {ι₃ : PositionEmbedding Φ₂ δ π₂}

/-- Positions among the kept ones. -/
theorem exists_isCompositeEmbedding (h : ∀ X a, ∃ b, ι₁.toFun X b = ι₃.toFun X a) :
    ∃ ι₂ : PositionEmbedding Φ₂ (Φ₁ ⋙ π') π₂,
      IsCompositeEmbedding (G := 𝟭 D) (Φ₁ := Φ₁) (Φ₂ := Φ₂) ι₁ ι₂ ι₃ := by
  choose f hf using h
  refine ⟨⟨f, fun X a b hab => ?_, fun {X Y} g p b => ?_⟩, fun X a => (hf X a).symm⟩
  · exact (ι₁.strictMono X).lt_iff_lt.1 (by rw [hf, hf]; exact ι₃.strictMono X hab)
  · have h₁ := ι₁.map_eq_some g (ι₁.toFun X p) (f Y b)
    have h₃ := ι₃.map_eq_some g (ι₁.toFun X p) b
    rw [hf Y b] at h₁
    have h := h₁.symm.trans h₃
    constructor
    · intro hp
      obtain ⟨a, ha, hb⟩ := h.1 ⟨p, rfl, hp⟩
      exact ⟨a, (ι₁.strictMono X).injective ((hf X a).trans ha), hb⟩
    · rintro ⟨a, rfl, hb⟩
      obtain ⟨c, hc, hb'⟩ := h.2 ⟨a, (hf X a).symm, hb⟩
      obtain rfl := (ι₁.strictMono X).injective hc
      exact hb'

variable {ι₂ : PositionEmbedding Φ₂ (Φ₁ ⋙ π') π₂}
  (h : IsCompositeEmbedding (G := 𝟭 D) (Φ₁ := Φ₁) (Φ₂ := Φ₂) ι₁ ι₂ ι₃)

/-- The operations whose output is kept after the restriction are those whose output is kept
twice. -/
def _root_.SatakeTheory.IsCompositeEmbedding.ofSecond : KeptOperation ι₂ ⥤ KeptOperation ι₃ where
  obj τ := ⟨τ.src, τ.tgt, τ.hom, τ.root⟩
  map {τ τ'} f := (⟨f.pre, f.post, f.fac, by
    have e := (ι₁.map_eq_some f.post (ι₁.toFun _ (ι₂.toFun _ τ'.root)) (ι₂.toFun _ τ.root)).2
      ⟨_, rfl, f.map_root⟩
    have h₁ := h τ.tgt τ.root
    have h₂ := h τ'.tgt τ'.root
    exact h₁ ▸ h₂ ▸ e⟩ :
      Operation.Hom (π := δ) ⟨τ.src, τ.tgt, τ.hom, _⟩ ⟨τ'.src, τ'.tgt, τ'.hom, _⟩)
  map_id _ := rfl
  map_comp _ _ := rfl

end Positions

variable {κ : PositionEmbedding C π π'} {Ψ : D ⥤ O} {Φ : D ⥤ O₂}
  {ι : PositionEmbedding Φ (Ψ ⋙ π) π₂} {B E W W' W₂ : SSet.{w}} {ω : W ⟶ nerve (Operation π)}
  {β : W ⟶ B} {ω' : W' ⟶ nerve (Operation π')} {β' : W' ⟶ B} {ω₂ : W₂ ⟶ nerve (Operation π₂)}
  {β₂ : W₂ ⟶ B} (p : E ⟶ B ⊗ NFin.{w})
  {α : pullback (nerveMap (KeptOperation.toKept κ)) ω' ⟶ W}
  (hα : α ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole κ))
  (hα' : α ≫ β = pullback.snd _ _ ≫ β') [IsIso (toKeptPoints hα)]
  (A : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶ W)
  (hω : A ≫ ω = pullback.fst _ _ ≫ nerveMap (KeptOperation.toWhole ι ⋙ Operation.along Ψ π))
  (hβ : A ≫ β = pullback.snd _ _ ≫ β₂)

/-- **Maps of families that read kept colours** depend only on these colours. -/
theorem exists_span_eq_keep (hι : ∀ X s, ∃ a, (κ.comap Ψ).toFun X a = ι.toFun X s) :
    ∃ r : pullback (nerveMap (Ψ ⋙ C)) (correspondenceFamily.proj ω' β' p) ⟶
        correspondenceFamily ω₂ β₂ p,
      r ≫ correspondenceFamily.proj ω₂ β₂ p = pullback.fst _ _ ≫ nerveMap Φ ∧
      correspondenceFamily.span ι p A hω hβ =
        pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ correspondenceFamily.keep κ p α hα hα')
          (by
            rw [Category.assoc, correspondenceFamily.keep_proj, ← pullback.condition_assoc]
            rfl) ≫ r := by
  obtain ⟨ι₂, h⟩ := exists_isCompositeEmbedding hι
  let R : KeptOperation ι₂ ⥤ KeptOperation ι := h.ofSecond
  let F : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ ⟶
      pullback (nerveMap (KeptOperation.toKept ι)) ω₂ :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap R) (pullback.snd _ _)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hF₁ : F ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap R := pullback.lift_fst _ _ _
  have hF₂ : F ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  let q : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ ⟶
      pullback (nerveMap (KeptOperation.toWhole κ)) ω :=
    pullback.lift (pullback.fst _ _ ≫ nerveMap (R ⋙ h.first ⋙ comapOperation κ Ψ)) (F ≫ A) (by
      rw [Category.assoc, Category.assoc, hω, reassoc_of% hF₁]
      exact congrArg (fun G => pullback.fst _ _ ≫ nerveMap (R ⋙ G ⋙ Operation.along Ψ π))
        h.first_toWhole)
  have e₁ : inv (toKeptPoints hα) ≫ pullback.fst _ _ = pullback.fst _ _ :=
    (IsIso.inv_comp_eq _).2 (pullback.lift_fst _ _ _).symm
  have e₂ : inv (toKeptPoints hα) ≫ α = pullback.snd _ _ :=
    (IsIso.inv_comp_eq _).2 (pullback.lift_snd _ _ hα.symm).symm
  let α₂ : pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ ⟶ W' :=
    (q ≫ inv (toKeptPoints hα)) ≫ pullback.snd _ _
  have hq : (q ≫ inv (toKeptPoints hα)) ≫ pullback.fst _ _ =
      pullback.fst _ _ ≫ nerveMap (R ⋙ h.first ⋙ comapOperation κ Ψ) := by
    rw [Category.assoc, e₁, pullback.lift_fst]
  have hω₂ : α₂ ≫ ω' = pullback.fst _ _ ≫
      nerveMap (KeptOperation.toWhole ι₂ ⋙ Operation.along (Ψ ⋙ C) π') := by
    rw [Category.assoc, ← pullback.condition, ← Category.assoc, hq]
    rfl
  have hβ₂ : α₂ ≫ β' = pullback.snd _ _ ≫ β₂ := by
    rw [Category.assoc, ← hα', Category.assoc, reassoc_of% e₂, pullback.lift_snd_assoc,
      Category.assoc, hβ, reassoc_of% hF₂]
  refine ⟨correspondenceFamily.span ι₂ p α₂ hω₂ hβ₂,
    correspondenceFamily.span_proj ι₂ p α₂ hω₂ hβ₂, ?_⟩
  have hs := span_span h p (comapPoints α Ψ) (comapPoints_operation α hα Ψ)
    (comapPoints_base α hα' Ψ) α₂ hω₂ hβ₂
  refine Eq.trans ?_ (hs.symm.trans ?_)
  · refine correspondenceFamily.span_congr ι p _ _ _ ?_ _ _
    let S : pullback (nerveMap (KeptOperation.toKept ι)) ω₂ ⟶
        pullback (nerveMap (KeptOperation.toKept ι₂)) ω₂ :=
      pullback.lift (pullback.fst _ _ ≫ nerveMap h.second) (pullback.snd _ _)
        ((Category.assoc _ _ _).trans pullback.condition)
    have hS₁ : S ≫ pullback.fst _ _ = pullback.fst _ _ ≫ nerveMap h.second :=
      pullback.lift_fst _ _ _
    have hS₂ : S ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
    have hSF : S ≫ F = 𝟙 _ := pullback.hom_ext
      ((Category.assoc _ _ _).trans ((congrArg (S ≫ ·) hF₁).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap R) hS₁).trans
          ((Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm))))))
      ((Category.assoc _ _ _).trans ((congrArg (S ≫ ·) hF₂).trans
        (hS₂.trans (Category.id_comp _).symm)))
    have hE : A = (S ≫ q ≫ inv (toKeptPoints hα)) ≫ α := by
      rw [Category.assoc, Category.assoc, e₂, pullback.lift_snd, reassoc_of% hSF]
    refine hE.trans ?_
    rw [compositePoints, comapPoints, ← Category.assoc, ← Category.assoc]
    refine congrArg (· ≫ α) (pullback.hom_ext ?_ ?_)
    · rw [Category.assoc, Category.assoc, e₁, pullback.lift_fst, reassoc_of% hS₁, Category.assoc,
        pullback.lift_fst, pullback.lift_fst_assoc]
      rfl
    · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
        (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _))).symm
      exact (Category.assoc _ _ _).trans (congrArg (S ≫ ·) (Category.assoc _ _ _).symm)
  · refine congrArg (· ≫ correspondenceFamily.span ι₂ p α₂ hω₂ hβ₂) (pullback.hom_ext ?_ ?_)
    · exact (pullback.lift_fst _ _ _).trans (Eq.trans (Category.comp_id _)
        (pullback.lift_fst _ _ _).symm)
    · exact (pullback.lift_snd _ _ _).trans ((snd_keep p α hα hα' Ψ).symm.trans
        (pullback.lift_snd _ _ _).symm)

end SatakeTheory.MainEquivalence

end
