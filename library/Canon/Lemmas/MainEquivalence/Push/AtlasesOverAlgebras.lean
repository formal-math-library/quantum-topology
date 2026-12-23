import Canon.Lemmas.ClassicalLanglands.BunUnipotent.Geometry.FreeExtension
import Canon.Lemmas.MainEquivalence.Punctured.FreeVariables
import Canon.Lemmas.MainEquivalence.Push.PairAtlas

/-!
# Free atlases over an algebra

Let `z₀` be a free atlas, and let `z` have exactly one map over `R` to every object with a reduced
algebra of finite type.  An object `w` under `z₀` with exactly one map over `R` and under `z₀` to
every object is an affine space over `z`, because it is the coproduct of `z` and `z₀`.

## Main results

* `MainEquivalence.IsFreeAtlas.exists_isFreeExtension_over`
-/

noncomputable section

universe u

open CategoryTheory
open BunUnipotent (IsFreeExtension)

namespace MainEquivalence

/-- **A free atlas over an algebra** is an affine space over each object that has exactly one map
over the algebra to every object with a reduced algebra of finite type. -/
theorem IsFreeAtlas.exists_isFreeExtension_over {k : Type u} [Field k] {E : Type*} [Category* E]
    {p : E ⥤ CommAlgCat.{u} k} {z₀ z w : E} (hz₀ : IsFreeAtlas p z₀) {R : CommAlgCat.{u} k}
    {C : ∀ e, (R ⟶ p.obj e) → Prop}
    (hC : ∀ {e e' : E} (m : e ⟶ e') {τ : R ⟶ p.obj e}, C e τ → C e' (τ ≫ p.map m))
    {ρ : R ⟶ p.obj z} (hρ : C z ρ) {σ : R ⟶ p.obj w} (hσ : C w σ) {m : z₀ ⟶ w}
    [Algebra.FiniteType k (p.obj z)] [IsReduced (p.obj z)] [Algebra.FiniteType k (p.obj w)]
    [IsReduced (p.obj w)]
    (hz : ∀ e (τ : R ⟶ p.obj e), C e τ → Algebra.FiniteType k (p.obj e) → IsReduced (p.obj e) →
      ∃! l : z ⟶ e, ρ ≫ p.map l = τ)
    (hw : ∀ e (τ : R ⟶ p.obj e) (n : z₀ ⟶ e), C e τ → ∃! l : w ⟶ e, σ ≫ p.map l = τ ∧ m ≫ l = n) :
    ∃ (l : z ⟶ w) (d : ℕ) (x : Fin d → p.obj w), ρ ≫ p.map l = σ ∧ IsFreeExtension (p.map l) x := by
  obtain ⟨d, i, j, n, x, hx, h⟩ := isFreeAtlas_iff.1 hz₀ z
  obtain ⟨e, -⟩ := hx.exists_iso_mvPolynomial
  have hd : Algebra.FiniteType k (p.obj d) :=
    .equiv (.trans (S := p.obj z) ‹_› inferInstance) (CommAlgCat.algEquivOfIso e)
  have hd' : IsReduced (p.obj d) :=
    isReduced_of_injective _ (CommAlgCat.algEquivOfIso e).symm.injective
  obtain ⟨l, hl, -⟩ := hz w σ hσ ‹_› ‹_›
  obtain ⟨a, ⟨ha, ha'⟩, -⟩ := hw d _ j (hC i hρ)
  obtain ⟨s, ⟨hs, hs'⟩, -⟩ := h l m
  have hi : i ≫ s ≫ a = i := (hz d _ (hC i hρ) hd hd').unique
    (by rw [reassoc_of% hs, p.map_comp, reassoc_of% hl, ha]) rfl
  let t : d ≅ w := ⟨s, a, (h i j).unique ⟨hi, by rw [reassoc_of% hs', ha']⟩
    ⟨Category.comp_id i, Category.comp_id j⟩, (hw w σ m hσ).unique
      ⟨by rw [p.map_comp, reassoc_of% ha, ← p.map_comp, hs, hl], by rw [reassoc_of% ha', hs']⟩
      ⟨by simp, Category.comp_id m⟩⟩
  exact ⟨l, n, _, hl, hx.of_iso (.refl _) (p.mapIso t) (by
    rw [← hs, p.map_comp]
    exact Category.id_comp _)⟩

end MainEquivalence

end
