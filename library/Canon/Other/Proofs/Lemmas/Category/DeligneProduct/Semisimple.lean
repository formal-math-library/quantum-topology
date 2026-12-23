import Canon.Other.Proofs.Category.DeligneProduct
import Canon.Other.Proofs.Lemmas.Category.Split.Extension

/-!
# Deligne products of split semisimple categories

A bilinear bifunctor of categories split by families `s` and `t` is a Deligne product as soon as
the objects `s i ⊠ t j` split its semisimple target: linear functors and natural transformations
out of the target are then determined by their values on these objects.
-/

universe w v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂

namespace Canon

open CategoryTheory Limits

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v₁} C] [Abelian C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [Abelian D] [Linear k D]
  {P : Type u₃} [Category.{v₃} P] [Abelian P] [Linear k P] [IsSemisimpleCategory P]
  {ι : Type w₁} {ι' : Type w₂} {s : ι → C} {t : ι' → D}

omit [IsSemisimpleCategory P] in
/-- In each bilinear bifunctor the identities decompose through the pairs of members. -/
theorem IsRightExactBilinear.exists_decomposition {B : C ⥤ D ⥤ P} (hB : IsRightExactBilinear k B)
    {X : C} {Y : D} {m n : ℕ} {i : Fin m → ι} {j : Fin n → ι'} (p : ∀ a, X ⟶ s (i a))
    (q : ∀ a, s (i a) ⟶ X) (p' : ∀ a, Y ⟶ t (j a)) (q' : ∀ a, t (j a) ⟶ Y)
    (hX : ∑ a, p a ≫ q a = 𝟙 X) (hY : ∑ a, p' a ≫ q' a = 𝟙 Y) :
    ∑ a, ∑ b, ((B.map (p a)).app Y ≫ (B.obj (s (i a))).map (p' b)) ≫
      (B.map (q a)).app (t (j b)) ≫ (B.obj X).map (q' b) = 𝟙 ((B.obj X).obj Y) := by
  obtain ⟨_, _, -⟩ := hB.rightExactLinear_left X
  obtain ⟨_, _, -⟩ := hB.rightExactLinear_right Y
  calc _ = ∑ a, ∑ b, (B.flip.obj Y).map (p a ≫ q a) ≫ (B.obj X).map (p' b ≫ q' b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp
    _ = 𝟙 _ := by
        simp only [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, hX, hY]
        simp

/-- A bilinear bifunctor whose values on pairs of members of two splitting families split the
semisimple target is a Deligne product. -/
theorem isDeligneProduct_of_isSplittingFamily (B : C ⥤ D ⥤ P) (hB : IsRightExactBilinear k B)
    (hs : IsSplittingFamily k s) (ht : IsSplittingFamily k t)
    (hu : IsSplittingFamily k fun p : ι × ι' => (B.obj (s p.1)).obj (t p.2)) :
    IsDeligneProduct k B where
  isRightExactBilinear := hB
  exists_iso A _ _ _ F hF := by
    have := Abelian.hasFiniteBiproducts (C := A)
    obtain ⟨G, _, _, he⟩ := hu.exists_functor fun p => (F.obj (s p.1)).obj (t p.2)
    refine ⟨G, ⟨inferInstance, inferInstance,
      preservesFiniteColimits_of_isSemisimpleCategory G⟩, ?_⟩
    suffices h : Nonempty
        (Functor.uncurry.obj (B ⋙ (Functor.whiskeringRight D P A).obj G) ≅
          Functor.uncurry.obj F) from
      ⟨(Functor.currying.functor.preimageIso (by exact h.some) : _)⟩
    refine nonempty_iso_of_decomposition (J := ι × ι') (w := fun p => ((s p.1, t p.2) : C × D))
      (fun ⟨X, Y⟩ => ?_) (fun p => (he p).some) fun p p' f => ?_
    · obtain ⟨m, i, p, q, hX⟩ := hs.exists_sum_eq_id X
      obtain ⟨n, j, p', q', hY⟩ := ht.exists_sum_eq_id Y
      refine ⟨Fin m × Fin n, inferInstance, fun c => (i c.1, j c.2),
        fun c => (p c.1, p' c.2), fun c => (q c.1, q' c.2), ?_, ?_⟩
      · rw [Fintype.sum_prod_type]
        calc _ = G.map (∑ a, ∑ b, ((B.map (p a)).app Y ≫ (B.obj (s (i a))).map (p' b)) ≫
              (B.map (q a)).app (t (j b)) ≫ (B.obj X).map (q' b)) := by
                simp only [Functor.map_sum, Functor.map_comp, Category.assoc]
                exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                  Category.assoc _ _ _
          _ = _ := by
            rw [hB.exists_decomposition p q p' q' hX hY]
            exact G.map_id _
      · rw [Fintype.sum_prod_type]
        exact hF.exists_decomposition p q p' q' hX hY
    · obtain ⟨a, b⟩ := p
      obtain ⟨a', b'⟩ := p'
      obtain ⟨f, g⟩ := f
      change (G.map ((B.map f).app (t b)) ≫ G.map ((B.obj (s a')).map g)) ≫ _ =
        _ ≫ (F.map f).app (t b) ≫ (F.obj (s a')).map g
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_left (s a')
      obtain ⟨_, _, -⟩ := hF.rightExactLinear_left (s a')
      obtain ⟨_, _, -⟩ := hB.rightExactLinear_right (t b)
      obtain ⟨_, _, -⟩ := hF.rightExactLinear_right (t b)
      change (G.map ((B.flip.obj (t b)).map f) ≫ G.map ((B.obj (s a')).map g)) ≫ _ =
        _ ≫ (F.flip.obj (t b)).map f ≫ (F.obj (s a')).map g
      by_cases ha : a = a'
      · subst ha
        by_cases hb : b = b'
        · subst hb
          obtain ⟨c, rfl⟩ := hs.exists_smul a f
          obtain ⟨d, rfl⟩ := ht.exists_smul b g
          simp only [Functor.map_smul, Linear.smul_comp, Linear.comp_smul]
          erw [(B.flip.obj (t b)).map_id, (B.obj (s a)).map_id, (F.flip.obj (t b)).map_id,
            (F.obj (s a)).map_id, G.map_id, Category.id_comp, Category.id_comp, Category.comp_id,
            Category.comp_id]
        · simp only [ht.eq_zero b b' hb g, Functor.map_zero, zero_comp, comp_zero]
      · simp only [hs.eq_zero a a' ha f, Functor.map_zero, zero_comp, comp_zero]
  map_bijective A _ _ _ G G' hG hG' := by
    obtain ⟨_, _, -⟩ := hG
    obtain ⟨_, _, -⟩ := hG'
    have dec : ∀ Z : P, ∃ (K : Type) (_ : Fintype K) (idx : K → ι × ι')
        (p : ∀ a, Z ⟶ (B.obj (s (idx a).1)).obj (t (idx a).2))
        (q : ∀ a, (B.obj (s (idx a).1)).obj (t (idx a).2) ⟶ Z),
        ∑ a, G.map (p a) ≫ G.map (q a) = 𝟙 _ ∧ ∑ a, G'.map (p a) ≫ G'.map (q a) = 𝟙 _ := by
      intro Z
      obtain ⟨n, i, p, q, h⟩ := hu.exists_sum_eq_id Z
      exact ⟨Fin n, inferInstance, i, p, q, by simp [← Functor.map_comp, ← Functor.map_sum, h],
        by simp [← Functor.map_comp, ← Functor.map_sum, h]⟩
    refine ⟨fun η η' e => natTrans_ext_of_decomposition
      (fun Z => let ⟨K, hK, i, p, q, h, _⟩ := dec Z; ⟨K, hK, i, p, q, h⟩)
      fun (x : ι × ι') => congr_app (congr_app e (s x.1)) (t x.2), fun θ => ?_⟩
    obtain ⟨η, hη⟩ := exists_natTrans_of_decomposition dec
      (fun (x : ι × ι') => (θ.app (s x.1)).app (t x.2)) fun (x y : ι × ι') f => by
        by_cases hxy : x = y
        · subst hxy
          obtain ⟨c, rfl⟩ := hu.exists_smul x f
          simp [Functor.map_smul]
        · simp [hu.eq_zero x y hxy f]
    refine ⟨η, ?_⟩
    ext X Y
    obtain ⟨m, i, p, q, hX⟩ := hs.exists_sum_eq_id X
    obtain ⟨n, j, p', q', hY⟩ := ht.exists_sum_eq_id Y
    change η.app ((B.obj X).obj Y) = (θ.app X).app Y
    rw [← Category.id_comp (η.app _), ← Category.id_comp ((θ.app X).app Y)]
    change 𝟙 (G.obj _) ≫ _ = 𝟙 (G.obj _) ≫ _
    rw [← G.map_id, ← hB.exists_decomposition p q p' q' hX hY]
    simp only [Functor.map_sum, Functor.map_comp, Preadditive.sum_comp, Category.assoc]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 2
    rw [η.naturality, η.naturality_assoc, hη (i a, j b)]
    have h₁ := congr_app (θ.naturality (q a)) (t (j b))
    have h₂ := (θ.app X).naturality (q' b)
    dsimp at h₁ h₂
    rw [h₂, reassoc_of% h₁]

end Canon
