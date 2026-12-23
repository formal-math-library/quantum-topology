import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.PushSteps

/-!
# Steps from the fibre at a point and the complement

Objects for the bounds for the poles differ by the object of a point if they agree on the complement
of the point and have the right fibres there.

## Main results

* `SatakeTheory.CoarseFunctor.PoleVectors.hasSteps_of_isZero`
-/

noncomputable section

namespace SatakeTheory.CoarseFunctor

open CategoryTheory MonoidalCategory Limits Pretriangulated

variable {B C D : Type*} [Category* C] [MonoidalCategory C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Category* D]
  [MonoidalCategory D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [Category* B] [Preadditive B]
  [HasZeroObject B] [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B]
  {G : C ⥤ D} [G.LaxMonoidal] [G.CommShift ℤ] [G.IsTriangulated] {J : C ⥤ B} [J.CommShift ℤ]
  [J.IsTriangulated]

/-- **Steps from the fibre at a point and the restriction to its complement.** -/
theorem PoleVectors.hasSteps_of_isZero (P : PoleVectors G)
    (hP : ∀ n Q, Function.Bijective fun (g : G.obj (P.obj n) ⟶ Q) (i : ℕ) => P.coef n (i - n) ≫ g)
    (hJ : ∀ {n m : ℤ} (h : n ≤ m), IsIso (J.map (P.incl h)))
    (hK : ∀ K : C, IsZero (G.obj K) → IsZero (J.obj K) → IsZero K) {s : C} {u : 𝟙_ D ⟶ G.obj s}
    (hu : ∀ c, Function.Bijective fun φ : s ⟶ c => u ≫ G.map φ) [IsIso u] (hs : IsZero (J.obj s)) :
    P.HasSteps u := by
  intro n m h
  have hnm : n ≤ m := h ▸ Int.le_add_one le_rfl
  obtain ⟨f, hf⟩ := (hu (P.obj m)).2 (P.coef m (-m))
  replace hf : u ≫ G.map f = P.coef m (-m) := hf
  have h0 : P.coef n (-m) = 0 := P.coef_eq_zero (by omega)
  have hf0 : f ≫ P.incl hnm = 0 := by
    refine (hu _).1 ?_
    show u ≫ G.map (f ≫ P.incl hnm) = u ≫ G.map 0
    rw [G.map_comp, reassoc_of% hf, P.coef_incl, h0, G.map_zero, comp_zero]
  obtain ⟨K, p, r, hT⟩ := distinguished_cocone_triangle f
  obtain ⟨g, hg⟩ : ∃ g : K ⟶ P.obj n, P.incl hnm = p ≫ g := Triangle.yoneda_exact₂ _ hT _ hf0
  have hGT := G.map_distinguished _ hT
  -- The map `g` is an isomorphism in the fibre.
  have h1 : IsIso (G.map g) := by
    obtain ⟨ρ, hρ⟩ := (hP m (𝟙_ D)).2 fun i => if i = 0 then 𝟙 _ else 0
    have hρ0 : u ≫ G.map f ≫ ρ = 𝟙 _ := by
      have h2 := congrFun hρ 0
      simp only [Nat.cast_zero, zero_sub, if_true] at h2
      rw [reassoc_of% hf, h2]
    have h2 : Mono (G.map f) := SplitMono.mono ⟨ρ ≫ u, by
      rw [← cancel_epi u, reassoc_of% hρ0, Category.comp_id]⟩
    have h3 : Epi (G.map p) := Triangle.epi₂ _ hGT (Triangle.mor₃_eq_zero_of_mono₁ _ hGT h2)
    refine isIso_of_coyoneda_map_bijective _ fun Q => ⟨fun a b hab => (hP n Q).1 ?_, fun y => ?_⟩
    · funext i
      show P.coef n (i - n) ≫ a = P.coef n (i - n) ≫ b
      replace hab : G.map g ≫ a = G.map g ≫ b := hab
      rw [← P.coef_incl hnm, hg, G.map_comp, Category.assoc, Category.assoc, Category.assoc,
        Category.assoc, hab]
    · obtain ⟨a, ha⟩ := (hP n Q).2 fun i => P.coef m (i - n) ≫ G.map p ≫ y
      refine ⟨a, (cancel_epi (G.map p)).1 ((hP m Q).1 (funext fun j => ?_))⟩
      show P.coef m (j - m) ≫ G.map p ≫ G.map g ≫ a = P.coef m (j - m) ≫ G.map p ≫ y
      rw [← G.map_comp_assoc, ← hg, ← Category.assoc, P.coef_incl]
      rcases j with _ | i
      · have h4 : G.map f ≫ G.map p = 0 := comp_distTriang_mor_zero₁₂ _ hGT
        rw [Nat.cast_zero, zero_sub, h0, ← hf, Category.assoc, reassoc_of% h4]
        simp
      · rw [show ((i + 1 : ℕ) : ℤ) - m = i - n by push_cast; omega]
        exact congrFun ha i
  -- It is an isomorphism on the complement.
  have h2 : IsIso (J.map g) := by
    have h3 : IsIso (J.map p) := (Triangle.isZero₁_iff_isIso₂ _ (J.map_distinguished _ hT)).1 hs
    have h4 := hJ hnm
    rw [hg, J.map_comp] at h4
    exact IsIso.of_isIso_comp_left (J.map p) (J.map g)
  have h3 : IsIso g := by
    obtain ⟨Z, a, b, hZ⟩ := distinguished_cocone_triangle g
    exact (Triangle.isZero₃_iff_isIso₁ _ hZ).1 (hK Z
      ((Triangle.isZero₃_iff_isIso₁ _ (G.map_distinguished _ hZ)).2 h1)
        ((Triangle.isZero₃_iff_isIso₁ _ (J.map_distinguished _ hZ)).2 h2))
  refine ⟨f, inv g ≫ r, hf, isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _)
    (Iso.refl _) (asIso g).symm ?_ ?_ ?_)⟩
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (congrArg (· ≫ inv g) hg).trans ((Category.assoc _ _ _).trans ((congrArg (p ≫ ·)
      (IsIso.hom_inv_id g)).trans ((Category.comp_id _).trans (Category.id_comp _).symm)))
  · exact (congrArg (_ ≫ ·) ((shiftFunctor C (1 : ℤ)).map_id s)).trans (Category.comp_id _)

end SatakeTheory.CoarseFunctor

end
