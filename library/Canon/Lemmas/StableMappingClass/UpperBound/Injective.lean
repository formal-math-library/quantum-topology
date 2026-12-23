import Canon.Lemmas.StableMappingClass.GroupCompletion.HomologyIso
import Canon.Lemmas.StableMappingClass.HomSpaces.SequentialColimit

/-!
# Maps that are injective in homology of one degree

## Main definitions

* `StableMappingClass.IsHomologyInjectiveIn`: only boundaries map to boundaries.

## Main results

* `StableMappingClass.isHomologyInjectiveIn_ι_of_faces`: a subcomplex with every simplex that has
  a face in it is injective in homology.
* `StableMappingClass.isHomologyInjectiveIn_colimit`: into an exhausted union, from maps injective
  in homology at every later stage.
-/

universe u

open CategoryTheory Simplicial Opposite Limits

noncomputable section

namespace StableMappingClass

/-- Only boundaries map to boundaries in one degree. -/
def IsHomologyInjectiveIn (k : Type u) [CommRing k] (n : ℕ) {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ z : Chains k X n, IsCycle z → ∀ e, chainMap f n z = chainBoundary n e →
    ∃ e', z = chainBoundary n e'

variable {k : Type u} [CommRing k] {n : ℕ} {X Y Z : SSet.{u}}

/-- An isomorphism in homology is injective. -/
theorem IsHomologyIso.isHomologyInjectiveIn {f : X ⟶ Y} (hf : IsHomologyIso k f) :
    IsHomologyInjectiveIn k n f :=
  hf.2 n

/-- Composites of injective maps are injective. -/
theorem IsHomologyInjectiveIn.comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : IsHomologyInjectiveIn k n f)
    (hg : IsHomologyInjectiveIn k n g) : IsHomologyInjectiveIn k n (f ≫ g) := fun z hz e he => by
  rw [chainMap_comp] at he
  obtain ⟨e', he'⟩ := hg _ (isCycle_chainMap f hz) e he
  exact hf z hz e' he'

/-- The first of two maps with injective composite is injective. -/
theorem IsHomologyInjectiveIn.of_comp {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : IsHomologyInjectiveIn k n (f ≫ g)) : IsHomologyInjectiveIn k n f := fun z hz e he =>
  h z hz (chainMap g (n + 1) e) (by rw [chainMap_comp, he, chainMap_chainBoundary])

/-- A subcomplex that contains every simplex with a face in it is injective in homology. -/
theorem isHomologyInjectiveIn_ι_of_faces {A : X.Subcomplex}
    (hA : ∀ (i : Fin (n + 2)) (x : X _⦋n + 1⦌), X.δ i x ∈ A.obj (op ⦋n⦌) →
      x ∈ A.obj (op ⦋n + 1⦌)) :
    IsHomologyInjectiveIn k n A.ι := by
  classical
  intro z _ e he
  have hval : ∀ m, Function.Injective (A.ι.app (op ⦋m⦌)) := fun _ => Subtype.val_injective
  let P : ∀ m, Chains k X m →ₗ[k] Chains k (A : SSet.{u}) m := fun m =>
    Finsupp.lcomapDomain _ (hval m)
  have hP : ∀ m (w : Chains k (A : SSet.{u}) m), P m (chainMap A.ι m w) = w := fun m w =>
    Finsupp.comapDomain_mapDomain _ (hval m) w
  have hP₀ : ∀ m (x : X _⦋m⦌) (r : k), x ∉ A.obj (op ⦋m⦌) → P m (Finsupp.single x r) = 0 :=
    fun m x r hx => Finsupp.ext fun q => Finsupp.single_eq_of_ne fun h : q.1 = x => hx (h ▸ q.2)
  have key : ∀ d : Chains k X (n + 1), P n (chainBoundary n d) = chainBoundary n (P (n + 1) d) :=
    fun d => by
    induction d using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, ha, hb]
    | single x r =>
      by_cases hx : x ∈ A.obj (op ⦋n + 1⦌)
      · rw [show Finsupp.single x r = chainMap A.ι (n + 1) (Finsupp.single ⟨x, hx⟩ r) from
          (Finsupp.mapDomain_single (f := A.ι.app (op ⦋n + 1⦌)) (a := (⟨x, hx⟩ :
            A.obj (op ⦋n + 1⦌))) (b := r)).symm, ← chainMap_chainBoundary, hP, hP]
      · rw [hP₀ _ x r hx, map_zero]
        simp only [chainBoundary, LinearMap.sum_apply, LinearMap.smul_apply,
          Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, map_sum, map_zsmul]
        exact Finset.sum_eq_zero fun i _ => by rw [hP₀ _ _ r fun h => hx (hA i x h), smul_zero]
  exact ⟨P (n + 1) e, by rw [← key, ← he, hP]⟩

/-- **Into an exhausted union a map of a stage is injective in homology** when all the composites
to later stages are. -/
theorem isHomologyInjectiveIn_colimit {S : ℕ ⥤ SSet.{u}} {c : Cocone S}
    (hc : HomSpaces.IsExhausting c) {i : ℕ} {P : SSet.{u}} (f : P ⟶ S.obj i)
    (h : ∀ j (hij : i ≤ j), IsHomologyInjectiveIn k n (f ≫ S.map (homOfLE hij))) :
    IsHomologyInjectiveIn k n (f ≫ c.ι.app i) := fun z hz e he => by
  rw [chainMap_comp] at he
  obtain ⟨j, hij, w, hw⟩ := hc.exists_boundary _ he
  exact h j hij z hz w (by rw [chainMap_comp]; exact hw)

end StableMappingClass
