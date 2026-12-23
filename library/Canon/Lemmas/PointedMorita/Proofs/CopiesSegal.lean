import Canon.Lemmas.InfinityCat.Proofs.MapsOverFamilies
import Canon.Lemmas.PointedMorita.Proofs.CopiesTensor

/-!
# The infinity-category of algebras on a disjoint union is a product

Let the space `X` be the disjoint union of finitely many copies of `Z`.

## Main results

* `FactorizationHomology.IsCopies.isEquivalence_images`: the infinity-category of algebras on `X`
  is the product of those on the copies.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  TopologicalSpace InfinityCat

noncomputable section

namespace FactorizationHomology

variable {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] {r : ℕ} {K V : SSet.{u}}
  {q : V ⟶ nerve FinPtd.{u}}

/-- The maps from the families of open subsets that turn disjoint unions into tensor products. -/
def unionMaps (q : V ⟶ nerve FinPtd.{u}) : Set (nerve (OpenFam X) ⟶ V) :=
  {A | ∀ ⦃U W : OpenFam X⦄ (f : U ⟶ W), (∀ b, ∀ x ∈ W.mem b, ∃ a, f.1 a = some b ∧ x ∈ U.mem a) →
    IsCoCartesianEdge q (A.app (op ⦋1⦌) (ComposableArrows.mk₁ f))}

/-- A family keeps unions if its members do. -/
theorem keepsUnions_iff {A : nerve (OpenFam X) ⊗ K ⟶ V} : KeepsUnions q A ↔
    A ≫ q = fst _ K ≫ nerveMap (OpenFam.index X) ∧
      ∀ k, lift (𝟙 _) (SSet.const k) ≫ A ∈ unionMaps q := by
  have e {U W : OpenFam X} (f : U ⟶ W) (k : K _⦋0⦌) :
      (lift (𝟙 _) (SSet.const k) ≫ A).app (op ⦋1⦌) (ComposableArrows.mk₁ f) =
        A.app (op ⦋1⦌) (ComposableArrows.mk₁ f, K.σ 0 k) :=
    congrArg (fun x => A.app (op ⦋1⦌) (ComposableArrows.mk₁ f, x))
      (const_app_one (A := nerve (OpenFam X)) k (ComposableArrows.mk₁ f))
  constructor
  · exact fun h => ⟨h.comp_eq, fun k _ _ f hf => e f k ▸ h.isCoCartesianEdge f hf k⟩
  · exact fun h => ⟨h.1, fun f hf k => e f k ▸ h.2 k f hf⟩

/-- **The infinity-category of algebras on a disjoint union** is the product of those on the
copies. -/
theorem IsCopies.isEquivalence_images {e : Fin r → Z → X} {c : Fin r → Opens Z →o Opens X}
    {s : Fin r → Opens X →o Opens Z} (h : IsCopies e c s) [hq : IsSymmetricMonoidal q]
    {A : Set (nerve (OpenFam X) ⟶ V)} {A' : Fin r → Set (nerve (OpenFam Z) ⟶ V)}
    (hA : A ⊆ unionMaps q) (hA' : ∀ i, A' i ⊆ unionMaps q)
    (hR : ∀ i, ∀ a ∈ A, nerveMap (images h i) ≫ a ≫ 𝟙 V ∈ A' i)
    (ess : ∀ a' : Fin r → (nerve (OpenFam Z) ⟶ V), (∀ i, a' i ∈ A' i) →
      ∃ a ∈ A, a ≫ q = nerveMap (OpenFam.index X) ∧
        ∀ i, AreNaturallyEquivalentOver q (nerveMap (images h i) ≫ a) (a' i)) :
    IsEquivalence (Limits.Pi.lift fun i => mapsOverMap (p := nerveMap (OpenFam.index X))
      (p' := nerveMap (OpenFam.index Z)) (nerveMap (images h i)) (𝟙 V) rfl (Category.id_comp q)
        (hR i)) := by
  have hq' : IsCoCartesianFibration q := hq.isCoCartesianFibration
  have := hq'.1
  have : Quasicategory V := quasicategory_of_innerFibration q
  have hι (i : Fin r) (a : nerve (OpenFam X) ⟶ V) (ha : a ∈ unionMaps q) :
      nerveMap (images h i) ≫ a ≫ 𝟙 V ∈ unionMaps q := by
    rw [Category.comp_id]
    intro U W f hf
    refine cast (congrArg (fun e => IsCoCartesianEdge q (a.app (op ⦋1⦌) e))
      (nerveMap_app_mk₁ (images h i) f).symm) (ha ((images h i).map f) fun b x hx => ?_)
    obtain ⟨z, hz, rfl⟩ := h.mem_image.1 hx
    obtain ⟨j, hj, hzj⟩ := hf b z hz
    exact ⟨j, hj, h.mem_image.2 ⟨z, hzj, rfl⟩⟩
  refine isEquivalence_pi_lift_mapsOverMap_of_subset (A₁ := unionMaps q)
    (A₁' := fun _ => unionMaps q) (h₁ := hι)
    (isEquivalence_pi_lift_mapsOverMap (fun _ => rfl) hι (fun K B hB hB' => ?_)
      fun K G G' hG hG' hGu hGu' e => ?_) (fun a ha _ => hA ha) (fun i a ha _ => hA' i ha)
    fun a' ha' _ => ess a' ha'
  · obtain ⟨G, hG, e⟩ := h.exists_of_images fun i => keepsUnions_iff.2 ⟨hB i, hB' i⟩
    exact ⟨G, hG.comp_eq, (keepsUnions_iff.1 hG).2, e⟩
  · exact h.equivalent_of_images (keepsUnions_iff.2 ⟨hG, hGu⟩) (keepsUnions_iff.2 ⟨hG', hGu'⟩) e

end FactorizationHomology
