import Canon.Lemmas.SatakeTheory.Existence.Eigen.Generators
import Canon.Lemmas.SatakeTheory.Existence.FinalTuples
import Canon.Lemmas.SatakeTheory.Existence.KeptSums

/-!
# Generators are final

Let the values of a functor `T` at a monoidal functor `r` contain, as a sum, the values on the
diagonal of a monoidal functor `G` at the simple objects, and let all values of a functor `F` have
only one arrow to each summand of a simple object other than the unit.  Then a generator
`F a ⟶ T (r B)` is final: multiplication with it makes `T (r B)` a sum in which `F a` is the summand
of the unit.  So the products of two final generators are final.

## Main results

* `SatakeTheory.OneLabelFunctor.IsGenerator.isFinalFrom`: generators are final.
* `SatakeTheory.OneLabelFunctor.exists_isFinalFrom_mul`: products of final generators are final.
-/

universe w v₁ u₁ v₂ u₂ v₃ u₃ v u

open CategoryTheory Functor Opposite MonoidalCategory InfinityCat LanglandsStatement
  FactorisationOperad
open scoped CategoryTheory.Prod
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory.OneLabelFunctor

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}
  {𝒴 : Type u₃} [Category.{v₃} 𝒴] {Q : 𝒴 ⥤ FactorisationOperad.{w}}
  {ℳ : Type u} [Category.{v} ℳ] {M : ℳ ⥤ FactorisationOperad.{w}} {r : OneLabelFunctor C P}
  {T : 𝒳 ⥤ ℳ} (hT : T ⋙ M = P)
  (hk : ∀ {n : ℕ} (i : Fin n) (x : 𝒳), KeepsAt P M T (singleStep i) x)
  (hM : HasStepTuples M) {F : 𝒴 ⥤ ℳ} (hF : F ⋙ M = Q)
  {G : OneLabelFunctor (C × (Cᵒᵖ × C)) M} {Λ : Type*} {V : Λ → C} {l₀ : Λ} (e₀ : V l₀ ≅ 𝟙_ C)

attribute [local instance] isHomLift_map isStronglyCocartesian_fst isStronglyCocartesian_snd
  isStronglyCocartesian_mul

include hT hk hM hF e₀ in
/-- **Generators are final.** -/
theorem IsGenerator.isFinalFrom
    {κ : ∀ U, G.toFunctor.obj (𝟙_ C, (op U, U)) ⟶ T.obj (r.toFunctor.obj (𝟙_ C))}
    (hκ : ∀ U, M.IsHomLift (𝟙 (steps 1)) (κ U))
    (hκd : ∀ ⦃U W : C⦄ (f : U ⟶ W), G.toFunctor.map (𝟙 (𝟙_ C) ×ₘ (f.op ×ₘ 𝟙 U)) ≫ κ U =
      G.toFunctor.map (𝟙 (𝟙_ C) ×ₘ (𝟙 (op W) ×ₘ f)) ≫ κ W)
    (hκs : KeepsSums M fun l => κ (V l)) {a : 𝒴} {Y : C}
    (χ : F.obj a ≅ G.toFunctor.obj (𝟙_ C, (op (𝟙_ C), Y))) (hχ : M.IsHomLift (𝟙 (steps 1)) χ.hom)
    (hfull : ∀ ⦃b : 𝒴⦄ (d : F.obj b ⟶ F.obj a), M.IsHomLift (𝟙 (steps 1)) d →
      ∃! ψ : b ⟶ a, Q.IsHomLift (𝟙 (steps 1)) ψ ∧ F.map ψ = d)
    (hinv : ∀ l, l ≠ l₀ → ∀ (W : C) (b : 𝒴)
      (d d' : F.obj b ⟶ G.toFunctor.obj (𝟙_ C, (op (V l), W))), M.IsHomLift (𝟙 (steps 1)) d →
        M.IsHomLift (𝟙 (steps 1)) d' → d = d')
    (hsum : ∀ ⦃A : Λ → ℳ⦄ ⦃K : ℳ⦄ (i : ∀ l, A l ⟶ K), IsSumOver M (steps 1) i →
      (∀ l, M.IsHomLift (𝟙 (steps 1)) (i l)) → (∀ l, l ≠ l₀ → ∀ (b : 𝒴) (d d' : F.obj b ⟶ A l),
        M.IsHomLift (𝟙 (steps 1)) d → M.IsHomLift (𝟙 (steps 1)) d' → d = d') →
      ∀ (b : 𝒴) (d : F.obj b ⟶ K), M.IsHomLift (𝟙 (steps 1)) d →
        ∃! d₀ : F.obj b ⟶ A l₀, M.IsHomLift (𝟙 (steps 1)) d₀ ∧ d₀ ≫ i l₀ = d)
    {B : C} {c : F.obj a ⟶ T.obj (r.toFunctor.obj B)} (hc : r.IsGenerator M T (κ (𝟙_ C)) c) :
    IsFinalFrom Q M F (steps 1) c := by
  have hf := r.isStronglyCocartesian_map_fst hk (𝟙_ C) B
  have hs := r.isStronglyCocartesian_map_snd hk (𝟙_ C) B
  have hcl := hc.isHomLift
  have hκ₁ := hκ (𝟙_ C)
  -- the value at `B` as a product
  obtain ⟨Z, p, q, hp, hq⟩ := hM.exists_pair (IsHomLift.codomain_eq M (𝟙 (steps 1)) (κ (𝟙_ C)))
    (IsHomLift.domain_eq M (𝟙 (steps 1)) c)
  obtain ⟨h, ⟨hh, rfl, h₂⟩, -⟩ := hM.existsUnique_pair (T.map (r.fst (𝟙_ C) B))
    (T.map (r.snd (𝟙_ C) B)) (𝟙 (steps 2)) p (q ≫ c)
  have hu := hc.isStronglyCocartesian_mul (𝟙_ C) h q hh hp hq h₂
  have hrm : M.IsHomLift (𝟙 (steps 1)) (T.map (r.toFunctor.map (λ_ B).hom)) := by
    subst hT
    exact isHomLift_map_of_comp T M _ _
  have hu' : M.IsStronglyCocartesian (convolveSteps 1)
      (h ≫ T.map (r.mul (𝟙_ C) B) ≫ T.map (r.toFunctor.map (λ_ B).hom)) := by
    have : M.IsStronglyCocartesian (convolveSteps 1 ≫ 𝟙 (steps 1))
      ((h ≫ T.map (r.mul (𝟙_ C) B)) ≫ T.map (r.toFunctor.map (λ_ B).hom)) := inferInstance
    rwa [Category.comp_id, Category.assoc] at this
  -- the summands
  have hχ' : M.IsHomLift (𝟙 (steps 1)) χ.inv := inferInstance
  choose i hi i₁ i₂ using fun l => (hM.existsUnique_pair (h ≫ T.map (r.fst (𝟙_ C) B)) q
    (𝟙 (steps 2)) (G.fst (𝟙_ C, (op (V l), V l)) (𝟙_ C, (op (𝟙_ C), Y)) ≫ κ (V l))
    (G.snd _ _ ≫ χ.inv)).exists
  have hsi : IsSumOver M (steps 2) i := hκs 0 i (h ≫ T.map (r.fst (𝟙_ C) B)) (fun l => G.fst _ _) hi
    (firstSteps_one ▸ hp) (fun l => firstSteps_one ▸ G.isStronglyCocartesian_fst _ _) i₁
    fun b hb => by
      obtain rfl : b = 1 := by omega
      refine ⟨_, q, lastSteps_one ▸ hq, fun l => ?_⟩
      rw [i₂, ← lastSteps_one]
      exact isStronglyCocartesian_comp_isIso _ _ _
  -- their universal images
  let ω : ∀ l, ((𝟙_ C, (op (V l), V l)) ⊗ (𝟙_ C, (op (𝟙_ C), Y)) : C × (Cᵒᵖ × C)) ≅
    (𝟙_ C, (op (V l), V l ⊗ Y)) := fun l =>
      Iso.prod (λ_ (𝟙_ C)) (Iso.prod (ρ_ (op (V l))) (Iso.refl _))
  have hφ : ∀ l, M.IsStronglyCocartesian (convolveSteps 1) (G.mul (𝟙_ C, (op (V l), V l))
      (𝟙_ C, (op (𝟙_ C), Y)) ≫ G.toFunctor.map (ω l).hom) := fun l =>
    isStronglyCocartesian_comp_isIso _ _ _
  choose j hj hij using fun l => exists_fac (g := 𝟙 (steps 1)) (hφ l)
    (ψ := i l ≫ h ≫ T.map (r.mul (𝟙_ C) B) ≫ T.map (r.toFunctor.map (λ_ B).hom))
    inferInstance (Category.comp_id (convolveSteps 1)).symm
  have hsj : IsSumOver M (steps 1) j :=
    hsi.of_isStronglyCocartesian (fun _ => Option.some_ne_none _) hφ hu' hj hij
  -- the summand of the unit
  obtain ⟨Z', p', q', e, h', hp', hq', he, hh', e₁, e₂, e₃⟩ := hc.exists_unit
  let ε : G.toFunctor.obj (𝟙_ C, (op (V l₀), V l₀)) ≅ G.toFunctor.obj (𝟙_ C, (op (𝟙_ C), 𝟙_ C)) :=
    G.toFunctor.mapIso (Iso.prod (Iso.refl _) (Iso.prod e₀.symm.op e₀))
  have hε : M.IsHomLift (𝟙 (steps 1)) ε.hom := G.isHomLift_map _
  have hεκ : ε.hom ≫ κ (𝟙_ C) = κ (V l₀) := by
    have := congrArg (G.toFunctor.map (𝟙 (𝟙_ C) ×ₘ (e₀.inv.op ×ₘ 𝟙 (V l₀))) ≫ ·) (hκd e₀.hom)
    simp only [← Category.assoc, ← G.toFunctor.map_comp] at this
    refine Eq.trans ?_ ((congrArg (· ≫ κ (V l₀)) (G.toFunctor.map_id _)).trans (Category.id_comp _))
    simpa [ε, ← op_comp] using this.symm
  have : M.IsStronglyCocartesian (firstSteps 1)
      (G.fst (𝟙_ C, (op (V l₀), V l₀)) (𝟙_ C, (op (𝟙_ C), Y)) ≫ ε.hom) :=
    isStronglyCocartesian_comp_isIso _ _ _
  have : M.IsStronglyCocartesian (lastSteps 1)
      (G.snd (𝟙_ C, (op (V l₀), V l₀)) (𝟙_ C, (op (𝟙_ C), Y)) ≫ χ.inv) :=
    isStronglyCocartesian_comp_isIso _ _ _
  obtain ⟨t, ⟨ht, t₁, t₂⟩, -⟩ := hM.existsUnique_pair p' q' (𝟙 (steps 2))
    (G.fst (𝟙_ C, (op (V l₀), V l₀)) (𝟙_ C, (op (𝟙_ C), Y)) ≫ ε.hom) (G.snd _ _ ≫ χ.inv)
  have htu : M.IsStronglyCocartesian (𝟙 (steps 2)) t := by
    have : M.IsStronglyCocartesian (𝟙 (steps 2) ≫ firstSteps 1) (t ≫ p') := by
      rwa [Category.id_comp, t₁]
    have : M.IsStronglyCocartesian (𝟙 (steps 2) ≫ lastSteps 1) (t ≫ q') := by
      rwa [Category.id_comp, t₂]
    exact hM.isStronglyCocartesian_pair p' q' _ t
  have hte : M.IsStronglyCocartesian (convolveSteps 1) (t ≫ e) := by
    simpa using (inferInstance : M.IsStronglyCocartesian (𝟙 (steps 2) ≫ convolveSteps 1) (t ≫ e))
  obtain ⟨θ, hθ, hφθ⟩ := exists_fac (g := 𝟙 (steps 1)) (hφ l₀) hte.toIsHomLift
    (Category.comp_id (convolveSteps 1)).symm
  have hθi : IsIso θ := by
    have : M.IsStronglyCocartesian (𝟙 (steps 1)) θ := isStronglyCocartesian_of_fac (hφ l₀) hθ
      (hφθ ▸ hte) (Category.comp_id (convolveSteps 1)).symm
    exact IsStronglyCocartesian.isIso_of_base_isIso M (𝟙 (steps 1)) θ
  have hth : t ≫ h' = i l₀ ≫ h := hM.pair_ext (T.map (r.fst (𝟙_ C) B)) (T.map (r.snd (𝟙_ C) B))
    (𝟙 (steps 2)) (by rw [Category.assoc, e₁, reassoc_of% t₁, hεκ, Category.assoc, i₁])
    (by rw [Category.assoc, e₂, reassoc_of% t₂, Category.assoc, h₂, reassoc_of% i₂])
  have hθc : θ ≫ c = j l₀ := by
    refine eq_of_fac (g := 𝟙 (steps 1)) (hφ l₀) inferInstance (hj l₀) ?_
    rw [hij, ← Category.assoc, hφθ, Category.assoc, ← e₃, reassoc_of% hth]
  refine ⟨hcl, fun b d hd => ?_⟩
  obtain ⟨d₀, ⟨hd₀, hd₀j⟩, hu₀⟩ := hsum j hsj hj (fun l hl => hinv l hl _) b d hd
  obtain ⟨ψ, ⟨hψ, hψd⟩, huψ⟩ := hfull (d₀ ≫ θ) inferInstance
  refine ⟨ψ, ⟨hψ, by rw [hψd, Category.assoc, hθc, hd₀j]⟩, fun ψ' ⟨hψ', hψc⟩ => huψ ψ' ⟨hψ', ?_⟩⟩
  have : M.IsHomLift (𝟙 (steps 1)) (F.map ψ') := by
    subst hF
    exact isHomLift_map_of_comp F M _ _
  have : M.IsHomLift (𝟙 (steps 1)) (asIso θ).hom := hθ
  rw [← hu₀ (F.map ψ' ≫ (asIso θ).inv) ⟨inferInstance, ?_⟩]
  · simp
  · rw [← hθc]
    simpa using hψc

/-- An isomorphism followed by a generator generates. -/
theorem IsGenerator.of_iso {u : ℳ} {η : u ⟶ T.obj (r.toFunctor.obj (𝟙_ C))} {B : C} {x y : ℳ}
    {c : x ⟶ T.obj (r.toFunctor.obj B)} (hc : r.IsGenerator M T η c) (χ : y ≅ x)
    (hχ : M.IsHomLift (𝟙 (steps 1)) χ.hom) : r.IsGenerator M T η (χ.hom ≫ c) := by
  have hcl := hc.isHomLift
  obtain ⟨Z, p, q, e, h, hp, hq, he, hh, e₁, e₂, e₃⟩ := hc.exists_unit
  have hχ' : M.IsHomLift (𝟙 (steps 1)) χ.inv := inferInstance
  refine ⟨inferInstance, fun A Z h b hh hf hb hhs => ?_, Z, p, q ≫ χ.inv, e ≫ χ.inv, h, hp,
    isStronglyCocartesian_comp_isIso _ _ _, isStronglyCocartesian_comp_isIso _ _ _, hh, e₁,
    by simpa using e₂, by simpa using e₃⟩
  exact hc.isStronglyCocartesian_mul A h (b ≫ χ.hom) hh hf (isStronglyCocartesian_comp_isIso _ _ _)
    (by rw [hhs, Category.assoc])

include hT hk hF in
/-- **Products of final generators are final.** -/
theorem exists_isFinalFrom_mul (hP : HasTuples P) (hQ : HasTuples Q) (hM : HasTuples M)
    (hkF : ∀ ⦃X Y : FactorisationOperad.{w}⦄ (f : X ⟶ Y) a, KeepsAt Q M F f a)
    (S : OneLabelFunctor C Q) {u : ℳ} {η : u ⟶ T.obj (r.toFunctor.obj (𝟙_ C))}
    (hη : M.IsHomLift (𝟙 (steps 1)) η)
    (hg : ∀ U, ∃ c : F.obj (S.toFunctor.obj U) ⟶ T.obj (r.toFunctor.obj U), r.IsGenerator M T η c)
    (hf : ∀ {U B} {c : F.obj (S.toFunctor.obj U) ⟶ T.obj (r.toFunctor.obj B)},
      r.IsGenerator M T η c → IsFinalFrom Q M F (steps 1) c) (A B : C) :
    ∃ (c : F.obj (S.pair A B) ⟶ T.obj (r.pair A B))
      (c' : F.obj (S.toFunctor.obj (A ⊗ B)) ⟶ T.obj (r.toFunctor.obj (A ⊗ B))),
      IsFinalFrom Q M F (steps 2) c ∧ IsFinalFrom Q M F (steps 1) c' ∧
        F.map (S.mul A B) ≫ c' = c ≫ T.map (r.mul A B) := by
  obtain ⟨a, ha⟩ := hg A
  obtain ⟨b, hb⟩ := hg B
  have hal := ha.isHomLift
  have hbl := hb.isHomLift
  have h₁ := r.isStronglyCocartesian_map_fst hk A B
  have h₂ := r.isStronglyCocartesian_map_snd hk A B
  have k₁ := hkF _ _ _ (S.isStronglyCocartesian_fst A B)
  have k₂ := hkF _ _ _ (S.isStronglyCocartesian_snd A B)
  have k₃ := hkF _ _ _ (S.isStronglyCocartesian_mul A B)
  have hml : M.IsHomLift (convolveSteps 1) (T.map (r.mul A B)) := by
    subst hT
    exact isHomLift_map_of_comp T M _ _
  obtain ⟨c, ⟨hc, c₁, c₂⟩, -⟩ := hM.hasStepTuples.existsUnique_pair (T.map (r.fst A B))
    (T.map (r.snd A B)) (𝟙 (steps 2)) (F.map (S.fst A B) ≫ a) (F.map (S.snd A B) ≫ b)
  obtain ⟨c', hc', e⟩ := exists_fac (g := 𝟙 (steps 1)) k₃ (ψ := c ≫ T.map (r.mul A B)) inferInstance
    (Category.comp_id (convolveSteps 1)).symm
  refine ⟨c, c', ?_, hf (ha.mul hT hk hP.hasStepTuples hM.hasStepTuples hη hb _ _ _ k₁ k₂ k₃
    c hc c₁ c₂ c' hc' e), e⟩
  have e₀ : firstSteps.{w} 1 = positionMap (steps 2) (0 : Fin 2) := selectSteps_eq_positionMap _
  have e₁ : lastSteps.{w} 1 = positionMap (steps 2) (1 : Fin 2) := selectSteps_eq_positionMap _
  exact isFinalFrom_of_members (X := steps 2) hQ hM hF hkF hc
    (A := ![S.toFunctor.obj A, S.toFunctor.obj B])
    (Y := ![T.obj (r.toFunctor.obj A), T.obj (r.toFunctor.obj B)])
    (Fin.cons (S.fst A B) (Fin.cons (S.snd A B) finZeroElim))
    (Fin.cons (T.map (r.fst A B)) (Fin.cons (T.map (r.snd A B)) finZeroElim))
    (Fin.forall_fin_two.2 ⟨isStronglyCocartesian_fst' A B, isStronglyCocartesian_snd' A B⟩)
    (Fin.forall_fin_two.2 ⟨e₀ ▸ h₁, e₁ ▸ h₂⟩) (m := Fin.cons a (Fin.cons b finZeroElim))
    (Fin.forall_fin_two.2 ⟨hf ha, hf hb⟩) (Fin.forall_fin_two.2 ⟨c₁.symm, c₂.symm⟩)

end SatakeTheory.OneLabelFunctor
