import Canon.Lemmas.StatementNotions.WebsterWilliamson.FiltrationSteps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedSteps

/-!
# The complex of the graded pieces of a finite filtration

The graded pieces of a finite filtration form a complex of graded pieces in the sense of
`WebsterWilliamson.IsGradedComplex`.

## Main results

* `WebsterWilliamson.SpectralObject.isGradedComplex_gradedComplex`
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated

namespace WebsterWilliamson.SpectralObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

theorem _root_.WebsterWilliamson.IsGradedComplex.of_iso {B B' : C} {K : CochainComplex C ℤ}
    (h : IsGradedComplex B K) (e : B ≅ B') : IsGradedComplex B' K := by
  obtain ⟨T, i, g, δ, h₁, h₂, a, b, ha, hb, ⟨e'⟩⟩ := h
  exact ⟨T, i, g, δ, h₁, h₂, a, b, ha, hb, ⟨e' ≪≫ e⟩⟩

/-- A shift of a distinguished triangle that begins with its second map. -/
theorem exists_distinguished_shift {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ X⟦(1 : ℤ)⟧}
    (hT : Triangle.mk f g h ∈ distTriang C) (p : ℤ) :
    ∃ c : X⟦p + 1⟧ ⟶ (Y⟦p⟧)⟦(1 : ℤ)⟧, Triangle.mk ((shiftFunctor C p).map g)
      (h⟦p⟧' ≫ (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app X) c ∈ distTriang C := by
  let σ := shiftFunctorAdd' C 1 p (p + 1) (by lia)
  let ε : Z⟦p⟧ ≅ Z⟦p⟧ :=
    ⟨p.negOnePow • 𝟙 _, p.negOnePow • 𝟙 _, by simp [smul_smul], by simp [smul_smul]⟩
  let T := (Triangle.shiftFunctor C p).obj (Triangle.mk f g h).rotate
  refine ⟨σ.hom.app X ≫ T.mor₃, isomorphic_distinguished _
    (Triangle.shift_distinguished _ (rot_of_distTriang _ hT) p) _
      (Triangle.isoMk _ _ (Iso.refl _) ε (σ.app X) ?_ ?_ ?_)⟩
  · change g⟦p⟧' ≫ ε.hom = 𝟙 _ ≫ (p.negOnePow • (shiftFunctor C p).map g)
    simp [ε]
  · change (h⟦p⟧' ≫ σ.inv.app X) ≫ σ.hom.app X =
      ε.hom ≫ (p.negOnePow • (shiftFunctor C p).map h)
    simp [ε, smul_smul]
  · change (σ.hom.app X ≫ T.mor₃) ≫ (𝟙 _)⟦(1 : ℤ)⟧' = σ.hom.app X ≫ T.mor₃
    simp

section

variable {ι : Type*} [Preorder ι] [BoundedOrder ι] (W : SpectralObject C ι) {a : ℤ → ι}
  (ha : Antitone a)

theorem isGradedComplex_gradedComplex_of_antitone {r s : ℤ}
    (hr : ∀ p ≤ r, IsZero (W.quotient (le_top : a p ≤ ⊤)))
    (hs : ∀ p ≥ s, IsZero (W.quotient (bot_le : ⊥ ≤ a p))) :
    IsGradedComplex (W.quotient (bot_le : (⊥ : ι) ≤ ⊤)) (gradedComplex W ha) := by
  let f (p : ℤ) : (⊥ : ι) ⟶ a p := homOfLE bot_le
  let g (p : ℤ) : a (p + 1) ⟶ a p := homOfLE (ha (Int.le.intro 1 rfl))
  have h₁ (p : ℤ) := exists_distinguished_shift (W.triangle_distinguished (f (p + 1)) (g p)) p
  choose c hc using h₁
  refine isGradedComplex_of_steps (fun p ↦ (W.quotient (bot_le : ⊥ ≤ a p))⟦p⟧) _ _ c hc
    (fun p ↦ ?_) r s (fun p hp ↦ ?_) (fun p hp ↦ (shiftFunctor C p).map_isZero (hs p hp)) ?_
  · let u : W.quotient (bot_le : ⊥ ≤ a (p + 1)) ⟶
        W.quotient (ha (Int.le.intro 1 rfl : p + 1 ≤ p + 1 + 1)) :=
      W.ω₁.map (twoδ₁Toδ₀ (f (p + 1 + 1)) (g (p + 1)) (f (p + 1)) rfl)
    have h : W.δ (f (p + 1)) (g p) ≫ u⟦(1 : ℤ)⟧' = gradedδ W ha p := by
      have := δ_naturality W (f (p + 1)) (g p) (g (p + 1)) (g p)
        (twoδ₁Toδ₀ (f (p + 1 + 1)) (g (p + 1)) (f (p + 1)) rfl) (𝟙 _)
      rw [CategoryTheory.Functor.map_id, Category.id_comp] at this
      exact this.symm
    have hd : (gradedComplex W ha).d p (p + 1) =
        (gradedδ W ha p)⟦p⟧' ≫ (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app _ :=
      CochainComplex.of_d _ (fun p ↦ (gradedδ W ha p)⟦p⟧' ≫
        (shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.app _) p
    exact (Category.assoc _ _ _).trans ((congrArg ((W.δ (f (p + 1)) (g p))⟦p⟧' ≫ ·)
      ((shiftFunctorAdd' C 1 p (p + 1) (by lia)).inv.naturality u).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _)
          (((shiftFunctor C p).map_comp _ _).symm.trans
            (congrArg (shiftFunctor C p).map h))).trans hd.symm)))
  · exact (shiftFunctor C p).map_isZero (Triangle.isZero₁_of_isZero₂₃ _
      (W.triangle_distinguished (g p) (homOfLE (le_top : a p ≤ ⊤))) (hr (p + 1) (by lia))
        (hr p (by lia)))
  · have := (Triangle.isZero₃_iff_isIso₁ _ (W.triangle_distinguished (f r)
      (homOfLE (le_top : a r ≤ ⊤)))).1 (hr r le_rfl)
    exact (shiftFunctor C r).mapIso (@asIso _ _ _ _ _ this)

end

variable (W : SpectralObject C EInt)

/-- The graded pieces of a finite filtration form a complex of graded pieces. -/
theorem isGradedComplex_gradedComplex {a b : ℤ}
    (ha : ∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt))))
    (hb : ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) :
    IsGradedComplex (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤)) (gradedComplex W antitone_coe_neg) :=
  isGradedComplex_gradedComplex_of_antitone W antitone_coe_neg (r := -b) (s := -a)
    (fun p hp ↦ hb (-p) (by lia)) fun p hp ↦ ha (-p) (by lia)

end WebsterWilliamson.SpectralObject
