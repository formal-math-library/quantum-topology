import Canon.StatementNotions.WebsterWilliamson.GradedComplex

/-!
# Filtrations with shifted steps

A complex `K` is the complex of graded pieces of a filtration of `F` if it is cut into distinguished
triangles `S p ⟶ K.X p ⟶ S (p + 1) ⟶ (S p)⟦1⟧`, where the composites
`K.X p ⟶ S (p + 1) ⟶ K.X (p + 1)` are the differentials, `S p` vanishes for large `p` and is
`F⟦p⟧` below the complex.
-/

open CategoryTheory Limits Pretriangulated

namespace WebsterWilliamson

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A complex that is cut into distinguished triangles is a complex of graded pieces. -/
theorem isGradedComplex_of_steps {F : C} {K : CochainComplex C ℤ} (S : ℤ → C)
    (a : ∀ p, S p ⟶ K.X p) (b : ∀ p, K.X p ⟶ S (p + 1)) (c : ∀ p, S (p + 1) ⟶ (S p)⟦(1 : ℤ)⟧)
    (h : ∀ p, Triangle.mk (a p) (b p) (c p) ∈ distTriang C)
    (hd : ∀ p, b p ≫ a (p + 1) = K.d p (p + 1)) (r s : ℤ) (hr : ∀ p < r, IsZero (K.X p))
    (hs : ∀ p ≥ s, IsZero (S p)) (e : S r ≅ F⟦r⟧) : IsGradedComplex F K := by
  let σ (p : ℤ) := shiftFunctorAdd' C (-(p + 1)) 1 (-p) (by lia)
  have hi (p : ℤ) : ∃ i : (S (p + 1))⟦-(p + 1)⟧ ⟶ (S p)⟦-p⟧,
      Triangle.mk i ((shiftFunctor C (-p)).map (a p))
        ((shiftFunctor C (-p)).map (b p) ≫ (σ p).hom.app _) ∈ distTriang C := by
    obtain ⟨i, hi⟩ := (shiftFunctor C (1 : ℤ)).map_surjective
      (-((-p).negOnePow • ((σ p).inv.app (S (p + 1)) ≫ (shiftFunctor C (-p)).map (c p) ≫
        (shiftFunctorComm C 1 (-p)).hom.app (S p))))
    refine ⟨i, (rotate_distinguished_triangle _).2 ?_⟩
    let ε : (K.X p)⟦-p⟧ ≅ (K.X p)⟦-p⟧ :=
      ⟨(-p).negOnePow • 𝟙 _, (-p).negOnePow • 𝟙 _, by simp [smul_smul], by simp [smul_smul]⟩
    refine isomorphic_distinguished _ (Triangle.shift_distinguished _ (h p) (-p)) _ ?_
    refine Triangle.isoMk _ _ (Iso.refl _) ε ((σ p).symm.app _) ?_ ?_ ?_
    · change (shiftFunctor C (-p)).map (a p) ≫ ε.hom =
        𝟙 _ ≫ ((-p).negOnePow • (shiftFunctor C (-p)).map (a p))
      simp [ε]
    · change ((shiftFunctor C (-p)).map (b p) ≫ (σ p).hom.app _) ≫ (σ p).inv.app _ =
        ε.hom ≫ ((-p).negOnePow • (shiftFunctor C (-p)).map (b p))
      rw [Category.assoc, Iso.hom_inv_id_app]
      simp [ε, smul_smul]
    · change (-(shiftFunctor C 1).map i) ≫ (shiftFunctor C 1).map (𝟙 _) =
        (σ p).inv.app _ ≫ ((-p).negOnePow • (shiftFunctor C (-p)).map (c p) ≫
          (shiftFunctorComm C 1 (-p)).hom.app (S p))
      simp [hi]
  choose i hi using hi
  refine ⟨fun p ↦ (S p)⟦-p⟧, i, fun p ↦ (shiftFunctor C (-p)).map (a p),
    fun p ↦ (shiftFunctor C (-p)).map (b p) ≫ (σ p).hom.app _, hi, fun p ↦ ?_, r, s, hr,
    fun p hp ↦ (shiftFunctor C (-p)).map_isZero (hs p hp),
    ⟨(shiftFunctor C (-r)).mapIso e ≪≫ (shiftFunctorCompIsoId C r (-r) (by lia)).app F⟩⟩
  have := (σ p).hom.naturality (a (p + 1))
  dsimp at this
  rw [← hd, Functor.map_comp, Category.assoc, Category.assoc, ← this]

end WebsterWilliamson
