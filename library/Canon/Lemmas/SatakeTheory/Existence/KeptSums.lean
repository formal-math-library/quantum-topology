import Canon.Lemmas.SatakeTheory.Existence.KeepsAt
import Canon.Lemmas.SatakeTheory.Existence.TupleSums

/-!
# Strongly cocartesian arrows out of sums

Over the operators of the factorisation operad a strongly cocartesian arrow to one colour carries
sums to sums.  So a functor over the operators that keeps sums keeps the strongly cocartesian arrows
out of a sum together with those out of its summands.

## Main results

* `SatakeTheory.IsSumOver.of_isStronglyCocartesian`
* `SatakeTheory.KeepsAt.of_isSumOver`
-/

universe w

open CategoryTheory Functor InfinityCat LanglandsStatement FactorisationOperad

namespace SatakeTheory

variable {𝒳 𝒴 : Type*} [Category* 𝒳] [Category* 𝒴] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {Q : 𝒴 ⥤ FactorisationOperad.{w}} {S : 𝒳 ⥤ 𝒴} {Λ : Type*} {X : FactorisationOperad.{w}}
  {c : FactorisationColour.{w}} {f : X ⟶ single c} {F : Λ → 𝒳} {x : 𝒳} {i : ∀ l, F l ⟶ x}

/-- Operators that use all their inputs compose. -/
theorem index_comp_ne_none {Y Z : FactorisationOperad.{w}} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : ∀ a, f.index a ≠ none) (hg : ∀ b, g.index b ≠ none) (a) : (f ≫ g).index a ≠ none := by
  obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.1 (hf a)
  obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 (hg b)
  exact ne_of_eq_of_ne (comp_eq_some hb hc) (Option.some_ne_none c)

/-- **Strongly cocartesian arrows carry sums to sums.** -/
theorem IsSumOver.of_isStronglyCocartesian (hi : IsSumOver P X i) (hf : ∀ a, f.index a ≠ none)
    {G : Λ → 𝒳} {y : 𝒳}
    {φ : ∀ l, F l ⟶ G l} (hφ : ∀ l, P.IsStronglyCocartesian f (φ l)) {ψ : x ⟶ y}
    (hψ : P.IsStronglyCocartesian f ψ) {j : ∀ l, G l ⟶ y}
    (hj : ∀ l, P.IsHomLift (𝟙 (single c)) (j l)) (h : ∀ l, φ l ≫ j l = i l ≫ ψ) :
    IsSumOver P (single c) j := by
  intro d D g hg hD χ hχ
  obtain ⟨θ, ⟨hθ, hθi⟩, hu⟩ := hi (f ≫ g) (index_comp_ne_none hf hg) hD (fun l => φ l ≫ χ l)
    fun l => inferInstance
  let θ' := IsStronglyCocartesian.map P f ψ (g := g) rfl θ
  have hθ' : ψ ≫ θ' = θ := IsStronglyCocartesian.fac P f ψ rfl θ
  have hjl : ∀ (l) (ξ : y ⟶ D) (_ : P.IsHomLift g ξ), P.IsHomLift g (j l ≫ ξ) := fun l ξ _ => by
    simpa using (inferInstance : P.IsHomLift (𝟙 (single c) ≫ g) (j l ≫ ξ))
  refine ⟨θ', ⟨inferInstance, fun l => ?_⟩, fun ξ ⟨hξ, hξj⟩ => ?_⟩
  · have := hjl l θ' inferInstance
    refine IsStronglyCocartesian.ext P f (φ l) g ?_
    rw [← Category.assoc, h, Category.assoc, hθ', hθi]
  · refine IsStronglyCocartesian.ext P f ψ g (hθ' ▸ hu (ψ ≫ ξ) ⟨inferInstance, fun l => ?_⟩)
    rw [← Category.assoc, ← h, Category.assoc, hξj]

/-- Sums of the same objects are isomorphic. -/
theorem IsSumOver.isIso {G : Λ → 𝒳} {y z : 𝒳} {j : ∀ l, G l ⟶ y} {k : ∀ l, G l ⟶ z}
    (hj : IsSumOver P (single c) j) (hk : IsSumOver P (single c) k)
    (hjl : ∀ l, P.IsHomLift (𝟙 (single c)) (j l)) (hkl : ∀ l, P.IsHomLift (𝟙 (single c)) (k l))
    (d : y ⟶ z) [hd : P.IsHomLift (𝟙 (single c)) d] (h : ∀ l, j l ≫ d = k l) : IsIso d := by
  have hy := IsHomLift.domain_eq P (𝟙 (single c)) d
  have hz := IsHomLift.codomain_eq P (𝟙 (single c)) d
  have h₁ : ∀ a, Hom.index (𝟙 (single c)) a ≠ none := fun _ => Option.some_ne_none _
  obtain ⟨e, ⟨he, hej⟩, -⟩ := hk (𝟙 _) h₁ hy j hjl
  have hid : ∀ {a b : 𝒳} (u : a ⟶ b) {b' : 𝒳} (v : b ⟶ b'), P.IsHomLift (𝟙 (single c)) u →
      P.IsHomLift (𝟙 (single c)) v → P.IsHomLift (𝟙 (single c)) (u ≫ v) := fun u _ v _ _ => by
    simpa using (inferInstance : P.IsHomLift (𝟙 (single c) ≫ 𝟙 _) (u ≫ v))
  refine ⟨e, (hj (𝟙 _) h₁ hy j hjl).unique ⟨hid _ _ hd he, fun l => ?_⟩
    ⟨IsHomLift.id hy, fun l => Category.comp_id _⟩,
    (hk (𝟙 _) h₁ hz k hkl).unique ⟨hid _ _ he hd, fun l => ?_⟩
      ⟨IsHomLift.id hz, fun l => Category.comp_id _⟩⟩
  · rw [← Category.assoc, h, hej]
  · rw [← Category.assoc, hej, h]

/-- **Strongly cocartesian arrows out of a sum are kept** when those out of its summands are, by a
functor that keeps the sum and its image. -/
theorem KeepsAt.of_isSumOver (hf : ∀ a, f.index a ≠ none) (hS : S ⋙ Q = P) (hP : HasLifts P)
    (hQ : HasLifts Q)
    (hil : ∀ l, P.IsHomLift (𝟙 X) (i l)) (hi : IsSumOver P X i)
    (hSi : IsSumOver Q X fun l => S.map (i l))
    (hSs : ∀ ⦃G : Λ → 𝒳⦄ ⦃y : 𝒳⦄ (j : ∀ l, G l ⟶ y), (∀ l, P.IsHomLift (𝟙 (single c)) (j l)) →
      IsSumOver P (single c) j → IsSumOver Q (single c) fun l => S.map (j l))
    (h : ∀ l, KeepsAt P Q S f (F l)) : KeepsAt P Q S f x := by
  intro y ψ hψ
  choose G φ hφ using fun l => hP f (IsHomLift.domain_eq P (𝟙 X) (i l))
  have hiψ : ∀ l, P.IsHomLift f (i l ≫ ψ) := fun l => by
    simpa using (inferInstance : P.IsHomLift (𝟙 X ≫ f) (i l ≫ ψ))
  let j : ∀ l, G l ⟶ y := fun l =>
    IsStronglyCocartesian.map P f (φ l) (g := 𝟙 _) (Category.comp_id f).symm (i l ≫ ψ)
  have hj : ∀ l, φ l ≫ j l = i l ≫ ψ := fun l => IsStronglyCocartesian.fac _ _ _ _ _
  have hsum := hSs j (fun l => inferInstance)
    (hi.of_isStronglyCocartesian hf hφ hψ (fun l => inferInstance) hj)
  subst hS
  have hψS := isHomLift_map_of_comp S Q f ψ
  obtain ⟨w, χ, hχ⟩ := hQ f (IsHomLift.domain_eq Q f (S.map ψ))
  let d := IsStronglyCocartesian.map Q f χ (g := 𝟙 _) (Category.comp_id f).symm (S.map ψ)
  have hd : χ ≫ d = S.map ψ := IsStronglyCocartesian.fac _ _ _ _ _
  have hφS := fun l => h l (φ l) (hφ l)
  have hiχ : ∀ l, Q.IsHomLift f (S.map (i l) ≫ χ) := fun l => by
    have := isHomLift_map_of_comp S Q (𝟙 X) (i l)
    simpa using (inferInstance : Q.IsHomLift (𝟙 X ≫ f) (S.map (i l) ≫ χ))
  let u : ∀ l, S.obj (G l) ⟶ w := fun l =>
    IsStronglyCocartesian.map Q f (S.map (φ l)) (g := 𝟙 _) (Category.comp_id f).symm
      (S.map (i l) ≫ χ)
  have hu : ∀ l, S.map (φ l) ≫ u l = S.map (i l) ≫ χ := fun l => IsStronglyCocartesian.fac _ _ _ _ _
  have hjS := fun l => isHomLift_map_of_comp S Q (𝟙 (single c)) (j l)
  have : IsIso d := (hSi.of_isStronglyCocartesian hf hφS hχ (fun l => inferInstance) hu).isIso hsum
    (fun l => inferInstance) hjS d fun l => by
      have : Q.IsHomLift (𝟙 (single c)) (u l ≫ d) := by
        simpa using (inferInstance : Q.IsHomLift (𝟙 (single c) ≫ 𝟙 _) (u l ≫ d))
      refine IsStronglyCocartesian.ext Q f (S.map (φ l)) (𝟙 (single c)) ?_
      rw [← Category.assoc, hu, Category.assoc, hd, ← S.map_comp, ← S.map_comp, hj]
  rw [← hd]
  simpa using (inferInstance : Q.IsStronglyCocartesian (f ≫ 𝟙 _) (χ ≫ d))

end SatakeTheory
