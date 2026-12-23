import Canon.Lemmas.CategoryTheory.Monoidal.BaseChange
import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.ExteriorForms
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

/-!
# Sums of products of forms and sections

Let `q` be a monoidal functor, for example the pullback of sheaves of parameters.  A form, a map to
the unit, and a section of a sheaf of parameters `N` have a product, a map to the value of `q` at
`N`.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.formProducts`: the sums of such products.
* `SatakeTheory.CoarseFunctor.mem_formProducts_of_exchange`: base change.
* `SatakeTheory.CoarseFunctor.mem_formProducts_tensor`: tensor products.
* `SatakeTheory.CoarseFunctor.exists_exteriorProduct_iso_of_form`: exterior products.
* `SatakeTheory.CoarseFunctor.mem_formProducts_cons`: exterior products with one factor more.
-/

noncomputable section

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal Functor.Monoidal

namespace SatakeTheory.CoarseFunctor

section

variable {S A B B' : Type*} [Category* S] [Category* A] [Category* B] [Category* B']
  [MonoidalCategory S] [MonoidalCategory A] [MonoidalCategory B] [MonoidalCategory B']
  [Preadditive A] [Preadditive B]

/-- The sums of products of forms and sections. -/
def formProducts (q : S ⥤ A) [q.LaxMonoidal] {T : A} {κ : Type*} (f : κ → (T ⟶ 𝟙_ A)) (N : S) :
    AddSubmonoid (T ⟶ q.obj N) :=
  .closure (Set.range fun i : κ × (𝟙_ S ⟶ N) => f i.1 ≫ ε q ≫ q.map i.2)

variable {T : A} {κ : Type*} {f : κ → (T ⟶ 𝟙_ A)}

/-- The sums of products, as finite sums. -/
theorem exists_sum_of_mem_formProducts {q : S ⥤ A} [q.LaxMonoidal] {N : S} {φ : T ⟶ q.obj N}
    (h : φ ∈ formProducts q f N) :
    ∃ (n : ℕ) (i : Fin n → κ) (x : Fin n → (𝟙_ S ⟶ N)), φ = ∑ j, f (i j) ≫ ε q ≫ q.map (x j) := by
  obtain ⟨l, hl, rfl⟩ := AddSubmonoid.exists_list_of_mem_closure h
  choose i hi using fun j : Fin l.length => hl l[j.1] (l.getElem_mem j.2)
  exact ⟨l.length, fun j => (i j).1, fun j => (i j).2,
    (Fin.sum_univ_getElem l).symm.trans (Finset.sum_congr rfl fun j _ => (hi j).symm)⟩

/-- **Base change**: maps between pullbacks are sums of products if maps to the pullback of the
push-forward are. -/
theorem mem_formProducts_of_exchange {P : S ⥤ B'} {Q : S ⥤ A} {F : A ⥤ B} {F' : B' ⥤ B}
    [P.Monoidal] [Q.Monoidal] [F.Monoidal] [F'.Monoidal] [F.Additive] {R₀ : B' ⥤ S} {R : B ⥤ A}
    (adj₀ : P ⊣ R₀) (adj : F ⊣ R) (e : Q ⋙ F ⟶ P ⋙ F') [NatTrans.IsMonoidal e] {K : B'}
    [IsIso (adj₀.exchangeMap adj e K)]
    (h : ∀ t : T ⟶ Q.obj (R₀.obj K), t ∈ formProducts Q f (R₀.obj K)) (χ : F.obj T ⟶ F'.obj K) :
    χ ∈ formProducts F' (fun i => F.map (f i) ≫ η F) K := by
  let Λ : (T ⟶ Q.obj (R₀.obj K)) →+ (F.obj T ⟶ F'.obj K) :=
    .mk' (fun t => F.map t ≫ e.app _ ≫ F'.map (adj₀.counit.app K)) (by simp [F.map_add])
  obtain ⟨t, rfl⟩ : ∃ t, Λ t = χ := by
    refine ⟨adj.homEquiv _ _ χ ≫ inv (adj₀.exchangeMap adj e K),
      (adj.homEquiv _ _).injective ((adj.homEquiv_naturality_left _ _).trans ?_)⟩
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (IsIso.inv_hom_id _)).trans
      (Category.comp_id _))
  suffices h' : formProducts Q f (R₀.obj K) ≤
      (formProducts F' (fun i => F.map (f i) ≫ η F) K).comap Λ from h' (h t)
  refine AddSubmonoid.closure_le.2 ?_
  rintro _ ⟨i, rfl⟩
  refine AddSubmonoid.subset_closure ⟨(i.1, ε P ≫ P.map i.2 ≫ adj₀.counit.app K), ?_⟩
  have h₁ : (ε F ≫ F.map (ε Q)) ≫ e.app (𝟙_ S) = ε F' ≫ F'.map (ε P) := by
    simpa using NatTrans.IsMonoidal.unit (τ := e)
  have h₂ := e.naturality i.2
  dsimp at h₂
  simp [Λ, reassoc_of% h₂, ← reassoc_of% h₁]

end

section Tensor

variable {A B : Type*} [Category* A] [Category* B] [MonoidalCategory A] [MonoidalCategory B]
  {G : A ⥤ B} [G.Monoidal]

/-- The value of a product of forms. -/
theorem whiskerRight_map_form {C : B} {P K : A} (y : C ⟶ G.obj P) (x : P ⟶ 𝟙_ A) (z : K ⟶ 𝟙_ A) :
    (y ▷ G.obj K ≫ μ G P K) ≫ G.map ((x ⊗ₘ z) ≫ (λ_ _).hom) =
      (y ≫ G.map x ≫ η G) ▷ G.obj K ≫ (λ_ _).hom ≫ G.map z := by
  have h : μ G (𝟙_ A) (𝟙_ A) ≫ G.map (λ_ (𝟙_ A)).hom = (η G ▷ _) ≫ (λ_ _).hom := by
    rw [← cancel_epi (ε G ▷ _)]
    simp
  rw [G.map_comp, Category.assoc, ← μ_natural_assoc, h, tensorHom_def_assoc]
  simp

/-- Forms with values in scalars. -/
theorem whiskerRight_comp_form {C K : B} (y : C ⟶ 𝟙_ B) (a : 𝟙_ B ⟶ 𝟙_ B) (z : K ⟶ 𝟙_ B) :
    (y ≫ a) ▷ K ≫ (λ_ _).hom ≫ z = y ▷ K ≫ (λ_ _).hom ≫ z ≫ a := by
  have h : a ▷ 𝟙_ B ≫ (λ_ _).hom = (λ_ _).hom ≫ a := by
    rw [unitors_equal, rightUnitor_naturality]
  rw [comp_whiskerRight_assoc, ← leftUnitor_naturality, ← whisker_exchange_assoc, h,
    leftUnitor_naturality_assoc]

section

variable {F F' : A ⥤ B} [F.Monoidal] [F'.Monoidal] (τ : F ⟶ F') [NatTrans.IsMonoidal τ]

/-- Monoidal transformations keep forms. -/
theorem app_map_form {T : A} (g : T ⟶ 𝟙_ A) : τ.app T ≫ F'.map g ≫ η F' = F.map g ≫ η F := by
  have h : τ.app (𝟙_ A) ≫ η F' = η F := by
    rw [← cancel_epi (ε F), NatTrans.IsMonoidal.unit_assoc, ε_η, ε_η]
  rw [← h, ← τ.naturality_assoc]

/-- Monoidal transformations keep sections. -/
theorem map_section_app {N : A} (x : 𝟙_ A ⟶ N) : ε F ≫ F.map x ≫ τ.app N = ε F' ≫ F'.map x := by
  rw [τ.naturality, NatTrans.IsMonoidal.unit_assoc]

end

variable {S A₁ A₂ B₁ : Type*} [Category* S] [Category* A₁] [Category* A₂] [Category* B₁]
  [MonoidalCategory S] [MonoidalCategory A₁] [MonoidalCategory A₂] [MonoidalCategory B₁]
  [Preadditive A] [Preadditive B₁] [Preadditive B] [MonoidalPreadditive B] {q : S ⥤ A} {p : A₁ ⥤ A}
  {w : A₂ ⥤ A} {c : A₁ ⥤ B₁} {b : B₁ ⥤ B} {r : S ⥤ B₁} {v : A₂ ⥤ B} [q.Monoidal] [p.Monoidal]
  [w.Monoidal] [c.Monoidal] [b.Monoidal] [r.Monoidal] [v.Monoidal] [b.Additive] [G.Additive]

/-- **Tensor products**: let `T` have a universal arrow to it from an object with a dual basis.  If
maps from `T'` are sums of products of forms and sections, then so are maps from tensor products
with `T`. -/
theorem mem_formProducts_tensor (τ : c ⋙ b ⟶ p ⋙ G) [NatTrans.IsMonoidal τ]
    (σ : r ⋙ b ≅ q ⋙ G) [NatTrans.IsMonoidal σ.hom] (ρ : w ⋙ G ≅ v) [NatTrans.IsMonoidal ρ.hom]
    {T : A₁} {U : B₁} {u : U ⟶ c.obj T} (hu : c.IsUniversalArrowTo u) {T' : A₂}
    (hu' : G.IsUniversalArrowTo ((b.map u ≫ τ.app T) ▷ G.obj (w.obj T') ≫
      μ G (p.obj T) (w.obj T')))
    {n : ℕ} {ψ : Fin n → (U ⟶ 𝟙_ B₁)} {s : Fin n → (𝟙_ B₁ ⟶ U)} (hU : 𝟙 U = ∑ j, ψ j ≫ s j)
    {κ : Type*} {f : κ → (T' ⟶ 𝟙_ A₂)} {N : S}
    (hN : ∀ t : 𝟙_ B₁ ⟶ r.obj N, t ∈ formProducts r (fun a : End (𝟙_ B₁) => a) N)
    (h : ∀ χ : v.obj T' ⟶ b.obj (r.obj N),
      χ ∈ formProducts b (fun i => v.map (f i) ≫ η v) (r.obj N))
    (φ : p.obj T ⊗ w.obj T' ⟶ q.obj N) :
    φ ∈ formProducts q (fun i : (T ⟶ 𝟙_ A₁) × κ =>
      ((p.map i.1 ≫ η p) ⊗ₘ (w.map (f i.2) ≫ η w)) ≫ (λ_ _).hom) N := by
  obtain ⟨τ, hτ, hu'⟩ : ∃ τ : b.obj (c.obj T) ⟶ G.obj (p.obj T),
      (∀ g, τ ≫ G.map (p.map g ≫ η p) ≫ η G = b.map (c.map g ≫ η c) ≫ η b) ∧
      G.IsUniversalArrowTo ((b.map u ≫ τ) ▷ G.obj (w.obj T') ≫ μ G (p.obj T) (w.obj T')) := by
    exact ⟨τ.app T, fun g => by simpa using app_map_form τ g, hu'⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : b.obj (r.obj N) ≅ G.obj (q.obj N), ∀ x : 𝟙_ S ⟶ N,
      ε b ≫ b.map (ε r ≫ r.map x) ≫ σ.hom = ε G ≫ G.map (ε q ≫ q.map x) := by
    exact ⟨σ.app N, fun x => by simpa using map_section_app σ.hom x⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : G.obj (w.obj T') ≅ v.obj T', ∀ g, ρ.hom ≫ v.map g ≫ η v =
      G.map (w.map g ≫ η w) ≫ η G := by
    exact ⟨ρ.app T', fun g => by simpa using app_map_form ρ.hom g⟩
  let g (i : (T ⟶ 𝟙_ A₁) × κ) : p.obj T ⊗ w.obj T' ⟶ 𝟙_ A :=
    ((p.map i.1 ≫ η p) ⊗ₘ (w.map (f i.2) ≫ η w)) ≫ (λ_ _).hom
  let Θ : (p.obj T ⊗ w.obj T' ⟶ q.obj N) →+ (b.obj U ⊗ G.obj (w.obj T') ⟶ G.obj (q.obj N)) :=
    .mk' (fun φ => ((b.map u ≫ τ) ▷ G.obj (w.obj T') ≫ μ G _ _) ≫ G.map φ) (by simp [G.map_add])
  suffices h₀ : Θ φ ∈ (formProducts q g N).map Θ by
    obtain ⟨y, hy, e⟩ := h₀
    exact (hu' _).1 e ▸ hy
  have h₁ (j i) (t : 𝟙_ B₁ ⟶ r.obj N) : (b.map (ψ j) ≫ η b) ▷ G.obj (w.obj T') ≫ (λ_ _).hom ≫
      ρ.hom ≫ ((v.map (f i) ≫ η v) ≫ ε b ≫ b.map t) ≫ σ.hom ∈ (formProducts q g N).map Θ := by
    let M : (𝟙_ B₁ ⟶ r.obj N) →+ (b.obj U ⊗ G.obj (w.obj T') ⟶ G.obj (q.obj N)) :=
      .mk' (fun t => (b.map (ψ j) ≫ η b) ▷ G.obj (w.obj T') ≫ (λ_ _).hom ≫ ρ.hom ≫
        ((v.map (f i) ≫ η v) ≫ ε b ≫ b.map t) ≫ σ.hom) (by simp [b.map_add])
    suffices h₅ : formProducts r (fun a : End (𝟙_ B₁) => a) N ≤
        ((formProducts q g N).map Θ).comap M from h₅ (hN t)
    refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨⟨a, x⟩, rfl⟩
    obtain ⟨g₁, hg₁ : u ≫ c.map g₁ = ψ j ≫ a ≫ ε c⟩ := (hu (𝟙_ A₁)).2 _
    refine ⟨_, AddSubmonoid.subset_closure ⟨((g₁, i), x), rfl⟩, ?_⟩
    have k₁ : (b.map u ≫ τ) ≫ G.map (p.map g₁ ≫ η p) ≫ η G =
        (b.map (ψ j) ≫ η b) ≫ ε b ≫ b.map a ≫ η b := by
      rw [Category.assoc, hτ, ← b.map_comp_assoc, reassoc_of% hg₁, ε_η, Category.comp_id]
      simp
    change ((b.map u ≫ τ) ▷ _ ≫ μ G _ _) ≫ G.map
      ((((p.map g₁ ≫ η p) ⊗ₘ (w.map (f i) ≫ η w)) ≫ (λ_ _).hom) ≫ ε q ≫ q.map x) =
        (b.map (ψ j) ≫ η b) ▷ G.obj (w.obj T') ≫ (λ_ _).hom ≫ ρ.hom ≫
          ((v.map (f i) ≫ η v) ≫ ε b ≫ b.map (a ≫ ε r ≫ r.map x)) ≫ σ.hom
    have k₂ := whiskerRight_comp_form (b.map (ψ j) ≫ η b) (ε b ≫ b.map a ≫ η b)
      (ρ.hom ≫ v.map (f i) ≫ η v)
    have k₃ : G.map (w.map (f i) ≫ η w) = (ρ.hom ≫ v.map (f i) ≫ η v) ≫ ε G := by
      rw [hρ, Category.assoc, η_ε, Category.comp_id]
    rw [G.map_comp, ← Category.assoc, whiskerRight_map_form, k₁, k₃]
    simp only [Category.assoc] at k₂ ⊢
    rw [reassoc_of% k₂, ← hσ, η_ε_assoc]
    simp only [Functor.map_comp, Category.assoc]
  have h₂ (j) (χ : v.obj T' ⟶ b.obj (r.obj N)) : (b.map (ψ j) ≫ η b) ▷ G.obj (w.obj T') ≫
      (λ_ _).hom ≫ ρ.hom ≫ χ ≫ σ.hom ∈ (formProducts q g N).map Θ := by
    let L : (v.obj T' ⟶ b.obj (r.obj N)) →+ (b.obj U ⊗ G.obj (w.obj T') ⟶ G.obj (q.obj N)) :=
      .mk' (fun χ => (b.map (ψ j) ≫ η b) ▷ G.obj (w.obj T') ≫ (λ_ _).hom ≫ ρ.hom ≫ χ ≫ σ.hom)
        (by simp)
    suffices h₅ : formProducts b (fun i => v.map (f i) ≫ η v) (r.obj N) ≤
        ((formProducts q g N).map Θ).comap L from h₅ (h χ)
    refine AddSubmonoid.closure_le.2 ?_
    rintro _ ⟨⟨i, t⟩, rfl⟩
    exact h₁ j i t
  have h₃ : b.map (∑ j, ψ j ≫ s j) ▷ G.obj (w.obj T') ≫ Θ φ = Θ φ := by
    rw [← hU, b.map_id, id_whiskerRight, Category.id_comp]
  rw [← h₃, b.map_sum, sum_whiskerRight, Preadditive.sum_comp]
  refine sum_mem fun j _ => ?_
  convert h₂ j (ρ.inv ≫ (λ_ _).inv ≫ (ε b ≫ b.map (s j)) ▷ _ ≫ Θ φ ≫ σ.inv) using 1
  have h₄ : b.map (ψ j ≫ s j) = (b.map (ψ j) ≫ η b) ≫ ε b ≫ b.map (s j) := by simp
  rw [h₄, comp_whiskerRight, Category.assoc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id]

end Tensor

/-- **Monoidal functors** carry exterior products to exterior products, with their forms. -/
theorem exists_exteriorProduct_iso_of_form {I J D D' : Type*} {𝒜 : I → Type*}
    [∀ i, Category* (𝒜 i)] {ℬ : J → Type*} [∀ j, Category* (ℬ j)] [Category* D]
    [MonoidalCategory D] [Category* D'] [MonoidalCategory D'] {F : ∀ i, 𝒜 i ⥤ D} {C : ∀ i, 𝒜 i}
    {F' : ∀ j, ℬ j ⥤ D'} {C' : ∀ j, ℬ j} (G : D' ⥤ D) [G.Monoidal] {f : J → I}
    (e : ∀ j, G.obj ((F' j).obj (C' j)) ≅ (F (f j)).obj (C (f j))) (l : List J) :
    ∃ θ : G.obj ((exteriorProduct F' l).obj C') ≅ (exteriorProduct F (l.map f)).obj C,
      ∀ (s : ∀ i, (F i).obj (C i) ⟶ 𝟙_ D) (s' : ∀ j, (F' j).obj (C' j) ⟶ 𝟙_ D'),
        (∀ j, (e j).hom ≫ s (f j) = G.map (s' j) ≫ η G) →
          θ.hom ≫ exteriorForm s (l.map f) = G.map (exteriorForm s' l) ≫ η G := by
  induction l with
  | nil =>
    refine ⟨(εIso G).symm, fun s s' _ => ?_⟩
    change η G ≫ 𝟙 _ = G.map (𝟙 _) ≫ η G
    simp
  | cons j l ih =>
    obtain ⟨θ, hθ⟩ := ih
    refine ⟨(μIso G _ _).symm ≪≫ (e j ⊗ᵢ θ), fun s s' h => ?_⟩
    change (δ G _ _ ≫ ((e j).hom ⊗ₘ θ.hom)) ≫ (s (f j) ⊗ₘ exteriorForm s (l.map f)) ≫ (λ_ _).hom =
      G.map ((s' j ⊗ₘ exteriorForm s' l) ≫ (λ_ _).hom) ≫ η G
    rw [Category.assoc, tensorHom_comp_tensorHom_assoc, h, hθ s s' h,
      ← tensorHom_comp_tensorHom_assoc, δ_natural_assoc, tensorHom_def_assoc,
      leftUnitor_naturality, left_unitality_hom_assoc, G.map_comp, Category.assoc]

/-- A decomposition of the coevaluation of a dualisable object gives a dual basis. -/
theorem id_eq_sum_of_coevaluation {C : Type*} [Category* C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] {K K' : C} [ExactPairing K K'] {n : ℕ} {a : Fin n → (𝟙_ C ⟶ K)}
    {a' : Fin n → (𝟙_ C ⟶ K')} (h : η_ K K' = ∑ i, (λ_ (𝟙_ C)).inv ≫ (a i ⊗ₘ a' i)) :
    𝟙 K = ∑ i, ((λ_ K).inv ≫ a' i ▷ K ≫ ε_ K K') ≫ a i := by
  have h₁ : 𝟙 K = (λ_ K).inv ≫ η_ K K' ▷ K ≫ (α_ _ _ _).hom ≫ K ◁ ε_ K K' ≫ (ρ_ K).hom := by
    rw [ExactPairing.evaluation_coevaluation_assoc]
    simp
  rw [h₁, h, sum_whiskerRight, Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h₂ (f : 𝟙_ C ⊗ K ⟶ 𝟙_ C) : (a i ⊗ₘ f) ≫ (ρ_ K).hom = (λ_ _).hom ≫ f ≫ a i := by
    rw [tensorHom_def'_assoc, rightUnitor_naturality, ← unitors_equal, leftUnitor_naturality_assoc]
  have h₃ : (a i ⊗ₘ a' i) ▷ K ≫ (α_ _ _ _).hom ≫ K ◁ ε_ K K' =
      (α_ _ _ _).hom ≫ (a i ⊗ₘ (a' i ▷ K ≫ ε_ K K')) := by
    rw [← tensorHom_id, associator_naturality_assoc, ← id_tensorHom, tensorHom_comp_tensorHom,
      Category.comp_id, tensorHom_id]
  rw [comp_whiskerRight_assoc, reassoc_of% h₃, h₂]
  simp

/-- **One factor more**: forms on exterior products, the last factors of which are pulled back along
a monoidal functor. -/
theorem mem_formProducts_cons {I S D D' : Type*} {𝒜 : I → Type*} [∀ i, Category* (𝒜 i)] {i₀ : I}
    {ℬ : {i // i ≠ i₀} → Type*} [∀ j, Category* (ℬ j)] [Category* S] [MonoidalCategory S]
    [Category* D] [MonoidalCategory D] [Preadditive D] [Category* D'] [MonoidalCategory D']
    {F : ∀ i, 𝒜 i ⥤ D} {C : ∀ i, 𝒜 i} {F' : ∀ j, ℬ j ⥤ D'} {C' : ∀ j, ℬ j} {G : D' ⥤ D}
    [G.Monoidal] {K : I → Type*} {s : ∀ i, K i → ((F i).obj (C i) ⟶ 𝟙_ D)}
    {s' : ∀ j : {i // i ≠ i₀}, K j → ((F' j).obj (C' j) ⟶ 𝟙_ D')}
    (e : ∀ j : {i // i ≠ i₀}, ∃ e : G.obj ((F' j).obj (C' j)) ≅ (F j).obj (C j),
      ∀ g, e.hom ≫ s j g = G.map (s' j g) ≫ η G) {q : S ⥤ D} [q.LaxMonoidal] {N : S}
    {l : List {i // i ≠ i₀}}
    (h : ∀ φ : (F i₀).obj (C i₀) ⊗ G.obj ((exteriorProduct F' l).obj C') ⟶ q.obj N,
      φ ∈ formProducts q (fun g : K i₀ × ∀ j : {i // i ≠ i₀}, K j => (s i₀ g.1 ⊗ₘ
        (G.map (exteriorForm (fun j => s' j (g.2 j)) l) ≫ η G)) ≫ (λ_ _).hom) N)
    (φ : (exteriorProduct F (i₀ :: l.map Subtype.val)).obj C ⟶ q.obj N) :
    φ ∈ formProducts q (fun g : ∀ i, K i =>
      exteriorForm (fun i => s i (g i)) (i₀ :: l.map Subtype.val)) N := by
  classical
  choose e he using e
  obtain ⟨θ, hθ⟩ := exists_exteriorProduct_iso_of_form G e l
  let Λ : ((F i₀).obj (C i₀) ⊗ G.obj ((exteriorProduct F' l).obj C') ⟶ q.obj N) →+
      ((exteriorProduct F (i₀ :: l.map Subtype.val)).obj C ⟶ q.obj N) :=
    .mk' (fun φ => (F i₀).obj (C i₀) ◁ θ.inv ≫ φ) fun _ _ => Preadditive.comp_add ..
  obtain ⟨ψ, rfl⟩ : ∃ ψ, Λ ψ = φ :=
    ⟨(F i₀).obj (C i₀) ◁ θ.hom ≫ φ, whiskerLeft_inv_hom_assoc _ _ _⟩
  suffices h' : formProducts q (fun g : K i₀ × ∀ j : {i // i ≠ i₀}, K j => (s i₀ g.1 ⊗ₘ
      (G.map (exteriorForm (fun j => s' j (g.2 j)) l) ≫ η G)) ≫ (λ_ _).hom) N ≤
        (formProducts q (fun g : ∀ i, K i =>
          exteriorForm (fun i => s i (g i)) (i₀ :: l.map Subtype.val)) N).comap Λ from h' (h ψ)
  refine AddSubmonoid.closure_le.2 ?_
  rintro _ ⟨⟨⟨g₀, g'⟩, x⟩, rfl⟩
  obtain ⟨g, rfl, hg⟩ : ∃ g : ∀ i, K i, g i₀ = g₀ ∧ ∀ j : {i // i ≠ i₀}, g j = g' j :=
    ⟨fun i => if h : i = i₀ then h ▸ g₀ else g' ⟨i, h⟩, by simp, fun j => by simp [j.2]⟩
  obtain rfl : (fun j : {i // i ≠ i₀} => g j) = g' := funext hg
  refine AddSubmonoid.subset_closure ⟨(g, x), ?_⟩
  change ((s i₀ (g i₀) ⊗ₘ exteriorForm (fun i => s i (g i)) (l.map Subtype.val)) ≫ (λ_ _).hom) ≫
    ε q ≫ q.map x = (F i₀).obj (C i₀) ◁ θ.inv ≫ ((s i₀ (g i₀) ⊗ₘ
      (G.map (exteriorForm (fun j => s' j (g j)) l) ≫ η G)) ≫ (λ_ _).hom) ≫ ε q ≫ q.map x
  rw [← hθ (fun i => s i (g i)) _ fun j => he j _, Category.assoc, Category.assoc, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Iso.inv_hom_id_assoc]

end SatakeTheory.CoarseFunctor

end
