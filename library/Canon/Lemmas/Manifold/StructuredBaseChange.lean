import Canon.Lemmas.Manifold.StructuredSquare

/-!
# Base changes of families

In a site of structured manifolds a pullback square has an open embedding into the base change, in
the sense of `StructuredManifoldSite.openEmbeddingSquare`. The product of a family with an object
`L` is a base change of the family, and a map of parameter spaces gives base changes of such
products.
-/

open CategoryTheory Limits

noncomputable section

namespace StructuredManifoldSite

variable {S : StructuredManifoldSite}

/-- A pullback square has an open embedding into the base change. -/
theorem openEmbeddingSquare_of_isPullback {A B : Arrow S.C} (φ : A ⟶ B)
    (h : IsPullback φ.left A.hom B.hom φ.right) : S.openEmbeddingSquare φ := by
  intro T t s e
  exact ⟨T, 𝟙 T, h.lift s t e, Sanity.isOpenEmbedding_of_isIso _,
    by rw [Category.id_comp, h.lift_snd], by rw [Category.id_comp, h.lift_fst],
    fun Z z w hzt hzs => ⟨z, Category.comp_id z, h.hom_ext
      (by rw [Category.assoc, h.lift_fst, hzs]) (by rw [Category.assoc, h.lift_snd, hzt])⟩⟩

/-- A square with an open embedding into the base change keeps this property when a map of the
bases to an object `L` is added. -/
theorem openEmbeddingSquare_lift {A B : Arrow S.C} {φ : A ⟶ B} (hφ : S.openEmbeddingSquare φ)
    {L : S.C} (c : A.right ⟶ L) {ψ : A ⟶ Arrow.mk (prod.map B.hom (𝟙 L))}
    (h₁ : ψ.left = prod.lift φ.left (A.hom ≫ c)) (h₂ : ψ.right = prod.lift φ.right c) :
    S.openEmbeddingSquare ψ := by
  suffices key : ∀ ⦃R : S.C⦄ (t : R ⟶ A.right) (s : R ⟶ B.left ⨯ L),
      s ≫ prod.map B.hom (𝟙 L) = t ≫ prod.lift φ.right c →
      ∃ (P : S.C) (a : P ⟶ R) (b : P ⟶ A.left), StructuredManifoldSite.IsOpenEmbedding a ∧
        a ≫ t = b ≫ A.hom ∧ a ≫ s = b ≫ prod.lift φ.left (A.hom ≫ c) ∧
        ∀ ⦃Z : S.C⦄ (z : Z ⟶ R) (w : Z ⟶ A.left), z ≫ t = w ≫ A.hom →
          z ≫ s = w ≫ prod.lift φ.left (A.hom ≫ c) → ∃ u : Z ⟶ P, u ≫ a = z ∧ u ≫ b = w by
    intro R t s hts
    rw [h₁]
    exact key t s (hts.trans (by rw [h₂]))
  intro R t s hts
  have h1 : (s ≫ prod.fst) ≫ B.hom = t ≫ φ.right := by
    simpa [prod.lift_fst] using congrArg (fun k => k ≫ (prod.fst : B.right ⨯ L ⟶ _)) hts
  have h2 : s ≫ prod.snd = t ≫ c := by
    simpa [prod.lift_snd] using congrArg (fun k => k ≫ (prod.snd : B.right ⨯ L ⟶ _)) hts
  obtain ⟨P, a, b, ha, hat, has, huniv⟩ := hφ t (s ≫ prod.fst) h1
  refine ⟨P, a, b, ha, hat, ?_, fun Z z w hzt hzs => huniv z w hzt ?_⟩
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.lift_fst, has]
    · rw [Category.assoc, Category.assoc, prod.lift_snd, h2, ← Category.assoc, hat, Category.assoc]
  · rw [← Category.assoc, hzs, Category.assoc, prod.lift_fst]

/-- The product of a family with an object of the site maps to the family by a base change. -/
theorem isPullback_prodFst {A B : S.C} (p : A ⟶ B) (L : S.C) :
    IsPullback (prod.fst : A ⨯ L ⟶ A) (prod.map p (𝟙 L)) p (prod.fst : B ⨯ L ⟶ B) := by
  refine IsPullback.mk' (prod.map_fst _ _).symm (fun Z φ φ' h₁ h₂ => prod.hom_ext h₁ ?_)
    fun Z s b e => ⟨prod.lift s (b ≫ prod.snd), prod.lift_fst _ _, ?_⟩
  · simpa using congrArg (fun k => k ≫ (prod.snd : B ⨯ L ⟶ L)) h₂
  · apply prod.hom_ext
    · rw [Category.assoc, prod.map_fst, prod.lift_fst_assoc, e]
    · rw [Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]

/-- A map of parameter spaces gives a base change of the products with a family. -/
theorem isPullback_prodMap {A B L L' : S.C} (p : A ⟶ B) (a : L' ⟶ L) :
    IsPullback (prod.map (𝟙 A) a) (prod.map p (𝟙 L')) (prod.map p (𝟙 L)) (prod.map (𝟙 B) a) :=
  IsPullback.of_right (by simpa using isPullback_prodFst p L') (by simp) (isPullback_prodFst p L)

end StructuredManifoldSite
