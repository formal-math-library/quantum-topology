import Canon.Lemmas.StatementNotions.WebsterWilliamson.TowerSpectralObject
import Canon.StatementNotions.WebsterWilliamson.GradedComplex
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Spectral objects of filtrations

A finite filtration in the derived category of an abelian category, given by its steps and its
graded pieces, comes from a spectral object, that is from functorial quotients of all pairs of
steps. The same holds for the images of such filtrations under triangulated functors. The complex of
the graded pieces of the spectral object is that of the filtration.

## Main results

* `WebsterWilliamson.SpectralObject.HasFiltrations.exists_spectralObject`,
  `WebsterWilliamson.SpectralObject.HasFiltrations.exists_spectralObject_map`
-/

open CategoryTheory Limits Pretriangulated ComposableArrows Triangulated

noncomputable section

namespace WebsterWilliamson.SpectralObject

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The position of a step in a finite filtration. -/
def stepIndex (b : ℤ) (N : ℕ) (i : EInt) : ℕ :=
  WithBotTop.rec (motive := fun _ ↦ ℕ) 0 (fun i ↦ min (i + b).toNat N) N i

theorem monotone_stepIndex (b : ℤ) (N : ℕ) : Monotone (stepIndex b N) := by
  refine WithBot.monotone_iff.2 ⟨WithTop.monotone_iff.2 ⟨fun i j h ↦ ?_, fun i ↦ ?_⟩,
    fun _ ↦ Nat.zero_le _⟩
  · exact min_le_min_right _ (Int.toNat_le_toNat (by lia))
  · exact min_le_right _ _

theorem stepIndex_le (b : ℤ) (N : ℕ) (i : EInt) : stepIndex b N i ≤ N :=
  monotone_stepIndex b N le_top

/-- A tower is the tower of the steps of a filtration, with positions in `ℤ`. -/
theorem HasFiltrations.exists_steps_iso (h : HasFiltrations C) {G : ℕ ⥤ C} (hG : IsZero (G.obj 0))
    (b : ℤ) (N : ℕ) : ∃ W : SpectralObject C EInt,
      Nonempty (steps W ≅ (monotone_stepIndex b N).functor ⋙ G) := by
  let v : Fin (N + 1) ⥤ ℕ := Fin.val_strictMono.monotone.functor
  let u : EInt ⥤ Fin (N + 1) := Monotone.functor
    (f := fun i ↦ (⟨stepIndex b N i, Nat.lt_succ_of_le (stepIndex_le b N i)⟩ : Fin (N + 1)))
      (monotone_stepIndex b N)
  obtain ⟨W, ⟨e⟩⟩ := h N (v ⋙ G) hG
  refine ⟨W.precomp u, ⟨NatIso.ofComponents (fun i ↦
    W.ω₁.mapIso (u.mapComposableArrowsObjMk₁Iso (homOfLE bot_le)) ≪≫ e.app (u.obj i))
      fun {i j} f ↦ ?_⟩⟩
  let s (i : EInt) := u.mapComposableArrowsObjMk₁Iso (homOfLE (bot_le : ⊥ ≤ i))
  let g : mk₁ (homOfLE (bot_le : ⊥ ≤ u.obj i)) ⟶ mk₁ (homOfLE (bot_le : ⊥ ≤ u.obj j)) :=
    homMk₁ (𝟙 _) (u.map f)
  have h₁ : (steps (W.precomp u)).map f ≫ W.ω₁.map (s j).hom =
      W.ω₁.map (s i).hom ≫ (steps W).map (u.map f) :=
    (W.ω₁.map_comp _ _).symm.trans ((congrArg W.ω₁.map (hom_ext₁ (Subsingleton.elim _ _)
      (Subsingleton.elim _ _))).trans (W.ω₁.map_comp (s i).hom g))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.app (u.obj j)) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (W.ω₁.map (s i).hom ≫ ·)
      (e.hom.naturality (u.map f))).trans (Category.assoc _ _ _).symm)))

theorem isZero_quotient {ι : Type*} [Preorder ι] [OrderBot ι] (W : SpectralObject C ι) {i j : ι}
    (h : i ≤ j) (hW : IsIso ((steps W).map (homOfLE h))) : IsZero (W.quotient h) :=
  Triangle.isZero₃_of_isIso₁ _ (W.triangle_distinguished (homOfLE bot_le) (homOfLE h)) hW

/-- A filtration with a complex `M` of graded pieces is a spectral object, and `M` is the complex of
the graded pieces of this object. -/
theorem HasFiltrations.exists_spectralObject (h : HasFiltrations C) {F : C}
    {M : CochainComplex C ℤ} (hM : IsGradedComplex F M) : ∃ W : SpectralObject C EInt,
      Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ F) ∧
        (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
          ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
            Nonempty (gradedComplex W antitone_coe_neg ≅ M) := by
  obtain ⟨T, t, g, δ, hT, hd, a, b, ha, hb, ⟨e⟩⟩ := hM
  wlog hab : a ≤ b generalizing b
  · exact this a (fun p hp ↦ hb p (by lia)) le_rfl
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by lia⟩
  let f (m : ℕ) : T (a + N - m) ⟶ T (a + N - (m + 1 : ℕ)) :=
    eqToHom (congrArg T (by lia)) ≫ t (a + N - (m + 1 : ℕ))
  let G := Functor.ofSequence f
  obtain ⟨W, ⟨s⟩⟩ := h.exists_steps_iso (G := G) (hb _ (by simp)) (a + N) N
  have h₀ {i j : EInt} (h : i ≤ j) (h' : stepIndex (a + N) N i = stepIndex (a + N) N j) :
      IsZero (W.quotient h) := by
    refine isZero_quotient W h ((NatIso.isIso_map_iff s _).2 ?_)
    have : IsIso (homOfLE (monotone_stepIndex (a + N) N h)) :=
      ⟨homOfLE h'.ge, Subsingleton.elim _ _, Subsingleton.elim _ _⟩
    exact inferInstanceAs (IsIso (G.map (homOfLE (monotone_stepIndex (a + N) N h))))
  have hs (p : ℤ) (hp : a ≤ p ∧ p ≤ a + N) : a + N - stepIndex (a + N) N (-p : ℤ) = p := by
    change a + N - (min (-p + (a + N)).toNat N : ℕ) = p
    omega
  refine ⟨W, ⟨s.app ⊤ ≪≫ eqToIso (congrArg T (by simp [stepIndex])) ≪≫ e⟩,
    ⟨-(a + N), -a, fun i hi ↦ h₀ _ ?_, fun i hi ↦ h₀ _ ?_⟩,
    nonempty_gradedComplex_iso W antitone_coe_neg hT hd (I := fun p ↦ a ≤ p ∧ p ≤ a + N)
      (fun p hp ↦ s.app _ ≪≫ eqToIso (congrArg T (hs p hp))) (fun p hp hp' ↦ ?_) fun p ↦ ?_⟩
  · change 0 = min (i + (a + N)).toNat N
    omega
  · change min (i + (a + N)).toNat N = N
    omega
  · have key {x y : ℕ} (hxy : x ≤ y) (hy : y = x + 1) (h₁ : a + N - x = p + 1)
        (h₂ : a + N - y = p) : G.map (homOfLE hxy) ≫ eqToHom (congrArg T h₂) =
          eqToHom (congrArg T h₁) ≫ t p := by
      subst hy h₂
      exact (Category.comp_id _).trans (Functor.ofSequence_map_homOfLE_succ f x)
    let φ : ((-(p + 1) : ℤ) : EInt) ⟶ (-p : ℤ) := homOfLE (antitone_coe_neg (Int.le.intro 1 rfl))
    have h₁ := hs p hp
    have h₂ := hs _ hp'
    have h' := key (monotone_stepIndex (a + N) N φ.le) (by omega) h₂ h₁
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eqToHom _) (s.hom.naturality φ)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h').trans (Category.assoc _ _ _).symm)))
  · by_cases hp : a ≤ p ∧ p < a + N
    · exact .inl ⟨⟨hp.1, hp.2.le⟩, by lia⟩
    refine .inr ⟨(shiftFunctor C p).map_isZero (h₀ _ ?_), ?_⟩
    · change min (-(p + 1) + (a + N)).toNat N = min (-p + (a + N)).toNat N
      omega
    · obtain hp' | hp' := lt_or_ge p a
      · exact ha p hp'
      · exact ((shiftFunctor C p).map_isZero (Triangle.isZero₃_of_isZero₁₂ _ (hT p) (hb _ (by lia))
          (hb _ (by lia)))).of_iso ((shiftFunctorCompIsoId C (-p) p (by lia)).symm.app _)

/-- A filtration with a complex of graded pieces has an image under a triangulated functor, as a
spectral object. -/
theorem HasFiltrations.exists_spectralObject_map (h : HasFiltrations C) {F : C}
    {M : CochainComplex C ℤ} (hM : IsGradedComplex F M) {D : Type*} [Category* D] [HasZeroObject D]
    [HasShift D ℤ] [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    (G : C ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] : ∃ W : SpectralObject D EInt,
      Nonempty (W.quotient (bot_le : (⊥ : EInt) ≤ ⊤) ≅ G.obj F) ∧
        (∃ a b : ℤ, (∀ i ≤ a, IsZero (W.quotient (bot_le : ⊥ ≤ (i : EInt)))) ∧
          ∀ i ≥ b, IsZero (W.quotient (le_top : (i : EInt) ≤ ⊤))) ∧
            Nonempty (gradedComplex W antitone_coe_neg ≅ (G.mapHomologicalComplex _).obj M) := by
  obtain ⟨W, ⟨e⟩, ⟨a, b, ha, hb⟩, ⟨i⟩⟩ := h.exists_spectralObject hM
  exact ⟨W.mapTriangulatedFunctor G, ⟨G.mapIso e⟩,
    ⟨a, b, fun i hi ↦ G.map_isZero (ha i hi), fun i hi ↦ G.map_isZero (hb i hi)⟩,
    (nonempty_map_gradedComplex_iso W G antitone_coe_neg).map (· ≪≫ Functor.mapIso _ i)⟩

end WebsterWilliamson.SpectralObject
