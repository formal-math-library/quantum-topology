/-
Extensions of families of algebras from horns.
-/
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.AlgHomFamilies
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Labelling.HornLifts

/-!
# Extensions of families of algebras from horns

A family of chains of maps between algebras, indexed by a horn, extends to the simplex, with given
families at the vertices of the chains and over a given family in a quasicategory to which the row
maps by an inner fibration.  The extension is constant wherever the given data are.

## Main results

* `Supplements.AlgFamilies.exists_extension`: the extension with given ends.
* `Supplements.AlgFamilies.exists_extension_of_const`: the extension with constant ends.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet hiding core coreMap kanComplex_core rlp_coreMap coreMap_id coreMap_comp
open InfinityCat HigherCat HigherCat.Bridge ComparisonTheorems.TCPresentation

namespace Supplements.AlgFamilies

variable {n m : ℕ} {𝒱 : (Fin m → SimplexCategory)ᵒᵖ ⥤ SSet.{u}}
  {π : 𝒱 ⟶ (Functor.const _).obj NFin.{u}} {Y : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1 + m)}
  {ι : Y ⟶ rowsAmbient 𝒱 n} {K : Fin (n + 1 + m) → SimplexCategory}
  (hπ : ∀ l, InfinityCat.IsSymmetricMonoidal (π.app l)) (hι : IsAlgRowsEmbedding π ι)
  {Q : SSet.{u}} [SSet.Quasicategory Q] {e : Q ⟶ NFin.{u}}
  {r : 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) ⟶ Q} [InnerFibration r] (hr : r ≫ e = π.app _)
  {N : ℕ} {i : Fin (N + 2)} {g : (Λ[N + 1, i] : SSet.{u}) ⟶ (Y.obj (1 : ℕ)).obj (op K)}
  {v : levelDomain.{u} n m (1 : ℕ) K ⊗ (Δ[N + 1] : SSet.{u}) ⟶ Q}
  (hg : algHom ι g ≫ r = _ ◁ Λ[N + 1, i].ι ≫ v) (hv : v ≫ e = fst _ _ ≫ algCells n m K)
  {W : (levelDomain.{u} n m (1 : ℕ) K).Subcomplex}
  (hgW : ∀ d, ∀ z ∈ W.obj d, ∀ l l', (algHom ι g).app d (z, l) = (algHom ι g).app d (z, l'))
  (hvW : ∀ d, ∀ z ∈ W.obj d, ∀ l l', v.app d (z, l) = v.app d (z, l'))

include hπ hι hr hg hv hgW hvW

/-- **Extension of families of algebras.** A family of chains of maps between algebras extends from
a horn to the simplex, with given families at the vertices of the chains, and it is constant
wherever the given data are. -/
theorem exists_extension
    {s : (SSet.stdSimplex.{u}.obj ((takeFunctor (n + 1) m).obj K (Fin.last n))) _⦋0⦌ →
      ((Δ[N + 1] : SSet.{u}) ⟶ (Y.obj (1 : ℕ)).obj (op K))}
    (hsg : ∀ j, inclAt _ j ▷ _ ≫ algHom ι g = inclAt _ j ▷ _ ≫ algHom ι (Λ[N + 1, i].ι ≫ s j))
    (hsv : ∀ j, inclAt _ j ▷ _ ≫ algHom ι (s j) ≫ r = inclAt _ j ▷ _ ≫ v)
    (hsW : ∀ j d, ∀ z ∈ W.obj d, ∀ l l',
      (algHom ι (s j)).app d (z, l) = (algHom ι (s j)).app d (z, l')) :
    ∃ G : (Δ[N + 1] : SSet.{u}) ⟶ (Y.obj (1 : ℕ)).obj (op K),
      Λ[N + 1, i].ι ≫ G = g ∧ algHom ι G ≫ r = v ∧
        (∀ j, inclAt _ j ▷ _ ≫ algHom ι G = inclAt _ j ▷ _ ≫ algHom ι (s j)) ∧
          ∀ d, ∀ z ∈ W.obj d, ∀ l l', (algHom ι G).app d (z, l) = (algHom ι G).app d (z, l') := by
  have : SSet.Quasicategory NFin.{u} := inferInstanceAs (SSet.Quasicategory (nerve FinPtd.{u}))
  let q : 𝒱.obj (op ((dropFunctor (n + 1) m).obj K)) ⟶ NFin.{u} := π.app _
  have : InnerFibration q := (hπ _).1.1
  have := quasicategory_of_innerFibration q
  obtain ⟨H, hHg, hHr, hHs, hHW⟩ := exists_lift_of_ends (W := W)
    (s := fun j => inclAt _ j ▷ _ ≫ algHom ι (s j))
    (fun j => by
      rw [hsg, algHom_comp]
      rfl) hgW (fun j d x hx l l' => hsW j d _ hx l l') hg
    (fun j => (Category.assoc _ _ _).trans (hsv j))
    (fun j x e => isEquivalenceEdge_of_edge_eq (e := Edge.mk' _)
      (congrArg (fun z => (algHom ι (s j)).app _ (z, e)) (inclAt_σ j x).symm)
      (isEquivalenceEdge_algHom hι hπ (s j) ((inclAt _ j).app _ x) e)) hvW
  obtain ⟨G, rfl⟩ := exists_algHom_eq hπ hι (H := H) (by rw [← hr, reassoc_of% hHr, hv])
    fun j => ⟨s j, (hHs j).symm⟩
  exact ⟨G, algHom_injective hι ((algHom_comp _ _).trans hHg), hHr, hHs, hHW⟩

/-- **Extension of families of algebras with constant ends.** If the given data are constant at the
vertices of the chains, then the ends need not be prescribed. -/
theorem exists_extension_of_const (hW : ∀ j, Subcomplex.range (inclAt _ j) ≤ W) :
    ∃ G : (Δ[N + 1] : SSet.{u}) ⟶ (Y.obj (1 : ℕ)).obj (op K),
      Λ[N + 1, i].ι ≫ G = g ∧ algHom ι G ≫ r = v ∧
        ∀ d, ∀ z ∈ W.obj d, ∀ l l', (algHom ι G).app d (z, l) = (algHom ι G).app d (z, l') := by
  obtain ⟨l₀⟩ := nonempty_horn.{u} i
  let c : (Δ[N + 1] : SSet.{u}) ⟶ (Λ[N + 1, i] : SSet.{u}) := SSet.const l₀
  have hg' {d z} (l : (Λ[N + 1, i] : SSet.{u}).obj d) :
      r.app d ((algHom ι g).app d (z, l)) = v.app d (z, l.1) :=
    congrArg (fun φ => φ.app d (z, l)) hg
  obtain ⟨G, h₁, h₂, -, h₃⟩ := exists_extension hπ hι hr hg hv hgW hvW (s := fun _ => c ≫ g)
    (fun j => by
      rw [← Category.assoc Λ[N + 1, i].ι, algHom_comp]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p =>
        hgW d _ (hW j d ⟨p.1, rfl⟩) _ _)
    (fun j => by
      rw [algHom_comp]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun p =>
        (hg' (c.app d p.2)).trans (hvW d _ (hW j d ⟨p.1, rfl⟩) _ _)) fun _ d z hz l l' => by
        rw [algHom_comp]
        exact hgW d z hz _ _
  exact ⟨G, h₁, h₂, h₃⟩

end Supplements.AlgFamilies
