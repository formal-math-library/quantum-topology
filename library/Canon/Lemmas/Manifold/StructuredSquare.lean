import Canon.Lemmas.Manifold.StructuredTangentLift

/-!
# Squares with an open embedding into the base change

In a site of structured manifolds an open embedding has a base change along every morphism, and it
is again an open embedding. Hence, where the pullback of the target of a square exists, the
square has an open embedding into the base change, in the sense of
`StructuredManifoldSite.openEmbeddingSquare`, exactly when the induced morphism into the pullback
is an open embedding.
-/

open CategoryTheory Limits Topology TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace StructuredManifoldSite

open StructuredManifoldSite.Sanity SmallSmoothManifoldCat.Sanity

variable {S : StructuredManifoldSite}

/-- An open embedding has a base change along every morphism, which is an open embedding. -/
theorem IsOpenEmbedding.exists_isPullback {A X T : S.C} {l : A ⟶ X}
    (hl : StructuredManifoldSite.IsOpenEmbedding l) (m : T ⟶ X) :
    ∃ (P : S.C) (a : P ⟶ T) (b : P ⟶ A), StructuredManifoldSite.IsOpenEmbedding a ∧
      IsPullback b a l m := by
  let O : Opens (S.reduction.obj T) :=
    ⟨S.reduction.map m ⁻¹' Set.range (S.reduction.map l),
      hl.2.1.isOpen_range.preimage (S.reduction.map m).contMDiff.continuous⟩
  obtain ⟨P, a, ha, har⟩ := exists_isOpenEmbedding_lift (subIncl _ O) (subIncl_isOpenEmbedding _ O)
  obtain ⟨b, hb⟩ := hl.exists_lift (a ≫ m) fun w => by
    obtain ⟨u, hu⟩ : S.reduction.map a w ∈ Set.range (subIncl _ O) := har ▸ ⟨w, rfl⟩
    rw [Functor.map_comp]
    change S.reduction.map m (S.reduction.map a w) ∈ _
    rw [← hu]
    exact (subDiffeo _ O u).2
  have := ha.mono; have := hl.mono
  have hex : ∀ {Z : S.C} (x : Z ⟶ A) (y : Z ⟶ T), x ≫ l = y ≫ m → ∃ k : Z ⟶ P, k ≫ a = y := by
    intro Z x y hxy
    refine ha.exists_lift y fun w => ?_
    rw [har]
    refine mem_range_subIncl _ O ⟨S.reduction.map x w, ?_⟩
    have h := congrArg (fun k : Z ⟶ X => S.reduction.map k w) hxy
    simp only [Functor.map_comp] at h
    exact h
  refine ⟨P, a, b, ha, IsPullback.of_isLimit' ⟨hb⟩ (PullbackCone.IsLimit.mk _
    (fun s => (hex s.fst s.snd s.condition).choose) (fun s => ?_)
    (fun s => (hex s.fst s.snd s.condition).choose_spec) fun s k _ h2 => ?_)⟩
  · have hk := (hex s.fst s.snd s.condition).choose_spec
    generalize (hex s.fst s.snd s.condition).choose = k at hk
    rw [← cancel_mono l, Category.assoc, hb, s.condition, ← Category.assoc, hk]
  · rw [← cancel_mono a]
    exact h2.trans (hex s.fst s.snd s.condition).choose_spec.symm

/-- Where the pullback of the target of a square exists, the square has an open embedding into
the base change exactly when the induced morphism into the pullback is an open embedding. -/
theorem openEmbeddingSquare_iff_of_isPullback {X Y : Arrow S.C} (φ : X ⟶ Y) {P : S.C}
    {q : P ⟶ X.right} {g : P ⟶ Y.left} (h : IsPullback g q Y.hom φ.right) :
    S.openEmbeddingSquare φ ↔
      StructuredManifoldSite.IsOpenEmbedding (h.lift _ _ (Arrow.w φ)) := by
  have hg : h.lift _ _ (Arrow.w φ) ≫ g = φ.left := h.lift_fst _ _ _
  have hq : h.lift _ _ (Arrow.w φ) ≫ q = X.hom := h.lift_snd _ _ _
  generalize h.lift _ _ (Arrow.w φ) = l at hg hq ⊢
  refine ⟨fun hφ => ?_, fun hl T t s hts => ?_⟩
  · obtain ⟨Q, a, b, ha, hat, has, huniv⟩ := hφ q g h.w
    obtain ⟨u, hua, hub⟩ := huniv l (𝟙 X.left) (by rw [hq, Category.id_comp])
      (by rw [hg, Category.id_comp])
    have := ha.mono
    have hbl : b ≫ l = a := h.hom_ext (by rw [Category.assoc, hg, has])
      (by rw [Category.assoc, hq, hat])
    have : IsIso u := ⟨b, hub, by rw [← cancel_mono a, Category.assoc, hua, hbl, Category.id_comp]⟩
    rw [← hua]
    exact isOpenEmbedding_comp_of (isOpenEmbedding_of_isIso u) ha
  · obtain ⟨Q, a, b, ha, hQ⟩ := hl.exists_isPullback (h.lift s t hts)
    refine ⟨Q, a, b, ha, ?_, ?_, fun Z z w hzt hzs =>
      ⟨hQ.lift w z ?_, hQ.lift_snd _ _ _, hQ.lift_fst _ _ _⟩⟩
    · rw [← hq, ← Category.assoc, hQ.w, Category.assoc, h.lift_snd]
    · rw [← hg, ← Category.assoc, hQ.w, Category.assoc, h.lift_fst]
    · exact h.hom_ext (by rw [Category.assoc, Category.assoc, hg, h.lift_fst, hzs])
        (by rw [Category.assoc, Category.assoc, hq, h.lift_snd, hzt])

/-- A bundle map between submersions whose induced morphism into a pullback of the target is an
open embedding is fibrewise an open embedding. -/
theorem pullbackOpenEmbedding_of_isPullback {d : ℕ} {X Y : (S.fembObj d).FullSubcategory}
    {φ : X ⟶ Y} {P : S.C} {q : P ⟶ X.obj.right} {g : P ⟶ Y.obj.left}
    (h : IsPullback g q Y.obj.hom φ.hom.right)
    (hl : StructuredManifoldSite.IsOpenEmbedding (h.lift _ _ (Arrow.w φ.hom))) :
    S.pullbackOpenEmbedding d φ :=
  (openEmbeddingSquare_iff_of_isPullback φ.hom h).2 hl

/-- The product of a square with an open embedding into the base change and an identity is one. -/
theorem openEmbeddingSquare_prod {A B : Arrow S.C} {φ : A ⟶ B} (hφ : S.openEmbeddingSquare φ)
    (T : S.C) : S.openEmbeddingSquare ((prod.functor.flip.obj T).mapArrow.map φ) := by
  suffices key : ∀ ⦃R : S.C⦄ (t : R ⟶ A.right ⨯ T) (s : R ⟶ B.left ⨯ T),
      s ≫ prod.map B.hom (𝟙 T) = t ≫ prod.map φ.right (𝟙 T) →
      ∃ (P : S.C) (a : P ⟶ R) (b : P ⟶ A.left ⨯ T), StructuredManifoldSite.IsOpenEmbedding a ∧
        a ≫ t = b ≫ prod.map A.hom (𝟙 T) ∧ a ≫ s = b ≫ prod.map φ.left (𝟙 T) ∧
        ∀ ⦃Z : S.C⦄ (z : Z ⟶ R) (w : Z ⟶ A.left ⨯ T), z ≫ t = w ≫ prod.map A.hom (𝟙 T) →
          z ≫ s = w ≫ prod.map φ.left (𝟙 T) → ∃ u : Z ⟶ P, u ≫ a = z ∧ u ≫ b = w from key
  intro R t s hts
  have h1 : (s ≫ prod.fst) ≫ B.hom = (t ≫ prod.fst) ≫ φ.right := by
    simpa using congrArg (fun k => k ≫ (prod.fst : B.right ⨯ T ⟶ _)) hts
  have h2 : s ≫ prod.snd = t ≫ prod.snd := by
    simpa using congrArg (fun k => k ≫ (prod.snd : B.right ⨯ T ⟶ _)) hts
  obtain ⟨P, a, b, ha, hat, has, huniv⟩ := hφ (t ≫ prod.fst) (s ≫ prod.fst) h1
  refine ⟨P, a, prod.lift b (a ≫ t ≫ prod.snd), ha, ?_, ?_, fun Z z w hzt hzs => ?_⟩
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst_assoc, hat]
    · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd]
  · apply Limits.prod.hom_ext
    · rw [Category.assoc, Category.assoc, prod.map_fst, prod.lift_fst_assoc, has]
    · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, prod.lift_snd, h2]
  · obtain ⟨u, hua, hub⟩ := huniv z (w ≫ prod.fst)
      (by simpa using congrArg (fun k => k ≫ (prod.fst : A.right ⨯ T ⟶ _)) hzt)
      (by simpa using congrArg (fun k => k ≫ (prod.fst : B.left ⨯ T ⟶ _)) hzs)
    have k3 : z ≫ t ≫ prod.snd = w ≫ prod.snd := by
      simpa using congrArg (fun k => k ≫ (prod.snd : A.right ⨯ T ⟶ _)) hzt
    refine ⟨u, hua, ?_⟩
    apply Limits.prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, hub]
    · rw [Category.assoc, prod.lift_snd, ← Category.assoc, hua, k3]

end StructuredManifoldSite
