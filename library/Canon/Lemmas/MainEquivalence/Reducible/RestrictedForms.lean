import Canon.Lemmas.CategoryTheory.EqToHomIdentification
import Canon.Lemmas.MainEquivalence.Reducible.CouniversalTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.ImageForms
import Canon.Lemmas.MainEquivalence.Reducible.VectorSteps
import Canon.Lemmas.SatakeTheory.Tori.Localisation.UniversalCounits

/-!
# Restrictions of functions on telescopes

Let `M` be the functions on a space over a base.  On a part of it the functions are often a
telescope of products `M ⊗ E (O n)` with values of sheaves `O n`.  Restricted to a smaller space,
the maps from the terms of the telescope become products of forms: one on `M`, and values of forms
on the `O n`.

## Main results

* `MainEquivalence.map_functions_comp`: multiples of a form, under a monoidal functor.
* `MainEquivalence.map_comp_imageForm_functions`: restrictions of functions.
* `MainEquivalence.exists_telescope_functions`: the telescope.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
  Pretriangulated Triangulated.CompactThick

namespace MainEquivalence

/-- Multiples of a form `α`, under a monoidal functor. -/
theorem map_functions_comp {𝒲 𝒱 ℛ : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] [Category* 𝒱]
    [MonoidalCategory 𝒱] [Category* ℛ] [MonoidalCategory ℛ] {G : 𝒲 ⥤ 𝒱} {P : 𝒱 ⥤ ℛ} {Q : 𝒲 ⥤ ℛ}
    [G.Monoidal] [P.Monoidal] [Q.Monoidal] (κ : Q ≅ G ⋙ P) [NatTrans.IsMonoidal κ.hom] {M A : 𝒲}
    (α : G.obj M ⟶ 𝟙_ _) {B : ℛ} (w : P.obj (G.obj A) ⟶ B) :
    κ.hom.app (M ⊗ A) ≫ P.map (δ G M A ≫ α ▷ _ ≫ (λ_ _).hom) ≫ w =
      δ Q M A ≫ (imageForm κ α ⊗ₘ (κ.hom.app A ≫ w)) ≫ (λ_ _).hom := by
  have h := NatTrans.IsMonoidal.tensor (τ := κ.hom) M A
  have h₁ : P.map (δ G M A ≫ α ▷ _ ≫ (λ_ _).hom) =
      P.map (δ G M A) ≫ δ P _ _ ≫ (P.map α ≫ η P) ▷ _ ≫ (λ_ _).hom := by
    simp
  rw [comp_μ] at h
  rw [← cancel_epi (μ Q M A), reassoc_of% h, h₁, Functor.Monoidal.μ_δ_assoc, imageForm,
    ← tensorHom_comp_tensorHom, tensorHom_def (P.map α ≫ η P)]
  simp only [Category.assoc, leftUnitor_naturality]
  rw [← P.map_comp_assoc, Functor.Monoidal.μ_δ, P.map_id, Category.id_comp,
    Functor.Monoidal.μ_δ_assoc]
  rfl

variable {𝒪 𝒵 𝒲 𝒱 𝒦 ℬ ℛ : Type*} [Category* 𝒪] [Category* 𝒵] [Category* 𝒲] [MonoidalCategory 𝒲]
  [Category* 𝒱] [MonoidalCategory 𝒱] [Category* 𝒦] [MonoidalCategory 𝒦] [Category* ℬ]
  [MonoidalCategory ℬ] [Category* ℛ] [MonoidalCategory ℛ] {f : 𝒪 ⥤ 𝒵} {E : 𝒪 ⥤ 𝒲} {A : 𝒵 ⥤ 𝒱}
  {G : 𝒲 ⥤ 𝒱} (e : f ⋙ A ≅ E ⋙ G) {P : 𝒱 ⥤ 𝒦} {Q : 𝒲 ⥤ 𝒦} (κ : Q ≅ G ⋙ P) {W : 𝒦 ⥤ ℛ} {I : 𝒲 ⥤ ℛ}
  (κI : I ≅ Q ⋙ W) {S : 𝒱 ⥤ ℛ} (κP : S ≅ P ⋙ W) (κG : I ≅ G ⋙ S) {B : 𝒵 ⥤ ℬ} {V : ℬ ⥤ ℛ}
  (b : B ⋙ V ≅ A ⋙ S) {J : 𝒪 ⥤ ℬ} (κf : J ≅ f ⋙ B) (j : J ⋙ V ≅ E ⋙ I) [G.Monoidal] [W.Monoidal]
  [I.Monoidal] [S.Monoidal] [V.Monoidal] [NatTrans.IsMonoidal κG.hom]

omit [MonoidalCategory 𝒲] [MonoidalCategory 𝒱] [MonoidalCategory 𝒦] [MonoidalCategory ℬ]
  [MonoidalCategory ℛ] [G.Monoidal] [W.Monoidal] [I.Monoidal] [S.Monoidal] [V.Monoidal]
  [NatTrans.IsMonoidal κG.hom] in
variable {κ κI κP κG} in
/-- Comparisons of composites that identify objects. -/
theorem comp_map_eq_comp_of_eqToHom (hκ : ∀ N, ∃ e, κ.hom.app N = eqToHom e)
    (hI : ∀ N, ∃ e, κI.hom.app N = eqToHom e) (hP : ∀ N, ∃ e, κP.hom.app N = eqToHom e)
    (hG : ∀ N, ∃ e, κG.hom.app N = eqToHom e) (N : 𝒲) :
    κI.hom.app N ≫ W.map (κ.hom.app N) = κG.hom.app N ≫ κP.hom.app (G.obj N) :=
  eq_of_exists_eqToHom (exists_eqToHom_comp (hI N) (exists_eqToHom_map W (hκ N)))
    (exists_eqToHom_comp (hG N) (hP _))

omit [MonoidalCategory 𝒲] [MonoidalCategory 𝒱] [MonoidalCategory ℬ]
  [MonoidalCategory ℛ] [G.Monoidal] [I.Monoidal] [S.Monoidal] [V.Monoidal]
  [NatTrans.IsMonoidal κG.hom] in
variable {e κG b κf j} in
/-- Comparisons of values that identify objects. -/
theorem comp_map_inv_eq_of_eqToHom (he : ∀ N, ∃ p, e.hom.app N = eqToHom p)
    (hG : ∀ N, ∃ e, κG.hom.app N = eqToHom e) (hb : ∀ N, ∃ e, b.hom.app N = eqToHom e)
    (hf : ∀ N, ∃ e, κf.hom.app N = eqToHom e) (hj : ∀ N, ∃ e, j.hom.app N = eqToHom e) (O : 𝒪) :
    κG.hom.app (E.obj O) ≫ S.map (e.inv.app O) ≫ b.inv.app (f.obj O) =
      j.inv.app O ≫ V.map (κf.hom.app O) :=
  eq_of_exists_eqToHom (exists_eqToHom_comp (hG _) (exists_eqToHom_comp
    (exists_eqToHom_map S (exists_eqToHom_inv (i := e.app O) (he O)))
      (exists_eqToHom_inv (i := b.app _) (hb _)))) (exists_eqToHom_comp
        (exists_eqToHom_inv (i := j.app O) (hj O)) (exists_eqToHom_map V (hf O)))

/-- Restrictions of functions are products of forms. -/
theorem map_comp_imageForm_functions
    (h₁ : ∀ N, κI.hom.app N ≫ W.map (κ.hom.app N) = κG.hom.app N ≫ κP.hom.app (G.obj N)) {O : 𝒪}
    (h₂ : κG.hom.app (E.obj O) ≫ S.map (e.inv.app O) ≫ b.inv.app (f.obj O) =
      j.inv.app O ≫ V.map (κf.hom.app O)) {T : 𝒵} {β : B.obj T ⟶ 𝟙_ ℬ}
    {ψ : P.obj (A.obj T) ⟶ 𝟙_ 𝒦} (hψ : imageForm κP ψ = b.inv.app T ≫ imageForm (.refl _) β)
    {M R : 𝒲} {α : G.obj M ⟶ 𝟙_ _} {γ : Q.obj R ⟶ 𝟙_ 𝒦} {φ : f.obj O ⟶ T} {c : M ⊗ E.obj O ⟶ R}
    (hc : Q.map c ≫ γ = κ.hom.app _ ≫ P.map (((δ G _ _ ≫ α ▷ _ ≫ (λ_ _).hom) ≫ e.inv.app O) ≫
      A.map φ) ≫ ψ) :
    I.map c ≫ imageForm κI γ = δ I _ _ ≫ (imageForm κG α ⊗ₘ
      j.inv.app O ≫ imageForm (.refl _) (κf.hom.app O ≫ B.map φ ≫ β)) ≫ (λ_ _).hom := by
  have h₃ := b.inv.naturality φ
  have h₄ := map_comp_imageForm κP (((δ G M _ ≫ α ▷ _ ≫ (λ_ _).hom) ≫ e.inv.app O) ≫ A.map φ) ψ
  have h₅ := map_functions_comp κG (A := E.obj O) α
    (S.map (e.inv.app O) ≫ b.inv.app (f.obj O) ≫ V.map (B.map φ) ≫ V.map β ≫ η V)
  have h₆ : j.inv.app O ≫ imageForm (.refl _) (κf.hom.app O ≫ B.map φ ≫ β) = κG.hom.app (E.obj O) ≫
      S.map (e.inv.app O) ≫ b.inv.app (f.obj O) ≫ V.map (B.map φ) ≫ V.map β ≫ η V := by
    rw [reassoc_of% h₂]
    simp [imageForm]
  dsimp only [Functor.comp_map] at h₃
  rw [map_comp_imageForm, hc, h₆, ← h₅, imageForm, W.map_comp, Category.assoc, reassoc_of% h₁]
  congr 1
  rw [hψ, S.map_comp, S.map_comp, Category.assoc, Category.assoc, reassoc_of% h₃] at h₄
  simpa [imageForm] using h₄.symm

variable [MonoidalCategory 𝒪] [MonoidalCategory 𝒵] [f.Monoidal] [E.Monoidal] [A.Monoidal]
  [NatTrans.IsMonoidal e.hom]
  [Preadditive 𝒲] [HasCoproducts.{u} 𝒲] [HasZeroObject 𝒲] [HasShift 𝒲 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒲 n).Additive] [Pretriangulated 𝒲] [Preadditive 𝒵] [HasCoproducts.{u} 𝒵]
  [HasZeroObject 𝒵] [HasShift 𝒵 ℤ] [∀ n : ℤ, (shiftFunctor 𝒵 n).Additive] [Pretriangulated 𝒵]
  [Preadditive 𝒱] [HasCoproducts.{u} 𝒱] [HasZeroObject 𝒱] [HasShift 𝒱 ℤ]
  [∀ n : ℤ, (shiftFunctor 𝒱 n).Additive] [Pretriangulated 𝒱] [A.CommShift ℤ] [A.IsTriangulated]
  [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) A]

/-- **Telescopes of functions**, with their restrictions to a smaller space. -/
theorem exists_telescope_functions {K : 𝒱 ⥤ 𝒲} (aK : G ⊣ K) [K.CommShift ℤ] [K.IsTriangulated]
    [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) K]
    (h₁ : ∀ N, κI.hom.app N ≫ W.map (κ.hom.app N) = κG.hom.app N ≫ κP.hom.app (G.obj N))
    (h₂ : ∀ O, κG.hom.app (E.obj O) ≫ S.map (e.inv.app O) ≫ b.inv.app (f.obj O) =
      j.inv.app O ≫ V.map (κf.hom.app O)) {T : 𝒵} {β : B.obj T ⟶ 𝟙_ ℬ}
    {ψ : P.obj (A.obj T) ⟶ 𝟙_ 𝒦}
    (hψ : ∀ N, Function.Bijective fun φ : N ⟶ A.obj T => P.map φ ≫ ψ)
    (hψ' : imageForm κP ψ = b.inv.app T ≫ imageForm (.refl _) β)
    -- the telescope
    {O₁ : 𝒪} {O : ℕ → 𝒪} {s : 𝟙_ _ ⟶ f.obj O₁} {p : ∀ n, O₁ ⊗ O n ⟶ O (n + 1)} {a : _ ⟶ T}
    {a' : T ⟶ _} (hT : Triangle.mk (telescopeMap.{u} (fun n => f.obj (O n)) fun n =>
      (λ_ _).inv ≫ s ▷ _ ≫ μ f _ _ ≫ f.map (p n)) a a' ∈ distTriang 𝒵)
    -- functions
    {M : 𝒲} {α : G.obj M ⟶ 𝟙_ _} (hα : ∀ B N, Function.Bijective fun φ : N ⟶ M ⊗ B =>
      G.map φ ≫ δ G M B ≫ α ▷ _ ≫ (λ_ _).hom) {u : M ⟶ M ⊗ E.obj O₁}
    (hu : G.map u ≫ δ G M (E.obj O₁) ≫ α ▷ _ ≫ (λ_ _).hom = α ≫ ε A ≫ A.map s ≫ e.hom.app O₁)
    {R : 𝒲} {γ : Q.obj R ⟶ 𝟙_ _} (hγ : ∀ N, Function.Bijective fun φ : N ⟶ R => Q.map φ ≫ γ) :
    ∃ (z : (∐ fun n : ULift.{u} ℕ => M ⊗ E.obj (O n.down)) ⟶ R) (z' : _),
      Triangle.mk (telescopeMap.{u} (fun n => M ⊗ E.obj (O n)) fun n =>
        u ▷ _ ≫ (α_ _ _ _).hom ≫ M ◁ (μ E _ _ ≫ E.map (p n))) z z' ∈ distTriang 𝒲 ∧
      ∀ n : ℕ, I.map (Sigma.ι (fun n : ULift.{u} ℕ => M ⊗ E.obj (O n.down)) ⟨n⟩ ≫ z) ≫
          imageForm κI γ = δ I _ _ ≫ (imageForm κG α ⊗ₘ j.inv.app (O n) ≫ imageForm (.refl _)
            (κf.hom.app (O n) ≫ B.map (Sigma.ι (fun n : ULift.{u} ℕ => f.obj (O n.down)) ⟨n⟩ ≫ a) ≫
              β)) ≫ (λ_ _).hom := by
  obtain ⟨b', h⟩ := exists_telescope_functor hT A (Iso.refl _)
  choose c hc using fun n => (hγ (M ⊗ E.obj (O n))).2 (κ.hom.app _ ≫ P.map
    (((δ G _ _ ≫ α ▷ _ ≫ (λ_ _).hom) ≫ e.inv.app (O n)) ≫
      A.map (Sigma.ι (fun n : ULift.{u} ℕ => f.obj (O n.down)) ⟨n⟩ ≫ a)) ≫ ψ)
  have h₃ (n : ℕ) := map_comp_whiskerRight_counit G hu (μ E _ _ ≫ E.map (p n))
  obtain ⟨z', h'⟩ := exists_telescope_of_bijective aK κ h hψ
    (fun n => SatakeTheory.bijective_map_comp_iso (hα (E.obj (O n))) (e.inv.app (O n)))
    (fun n => (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.inv.app (O (n + 1))) (h₃ n)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (vector_comp_evaluation e s (p n))).trans
        (Category.assoc _ _ _).symm)))) hγ (c := c)
    fun n => (hc n).trans (by rw [Sigma.ι_desc, Iso.refl_hom, Category.comp_id])
  refine ⟨_, z', h', fun n => ?_⟩
  rw [Sigma.ι_desc]
  exact map_comp_imageForm_functions e κ κI κP κG b κf j h₁ (h₂ _) hψ' (hc n)

end MainEquivalence
