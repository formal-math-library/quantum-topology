/-
Morphisms from a decomposed object to a member of a split family; finiteness of split families.
-/
import Canon.Lemmas.Semisimple.MorphismFormula
import Canon.Lemmas.Semisimple.SplitDimension

/-!
# Morphisms into a member of a split family

Let `X : I → C` be a Hom-orthogonal family of nonzero objects with scalar endomorphisms in a
linear category over a field `k`, and let `D` be a finite direct sum decomposition of `Z` into
members of the family. `Canon.Lemmas.Semisimple.Split` gives a basis of the morphisms
`X i ⟶ Z`; this file does the same for the morphisms `Z ⟶ X i`
(their dimension is `Decomposition.finrank_hom_to` of `Canon.Lemmas.Semisimple.MorphismFormula`):

* `Decomposition.projEquiv`: the projections to the summands of type `i` form a basis of
  `Z ⟶ X i`;
* `Decomposition.cyclic_id_eq_sum_finrank_smul`, `cyclic_id_eq_sum_finrank_to_smul`: a cyclic
  additive function on endomorphisms takes the identity of `Z` to the sum of its values on the
  identities of the `X i`, weighted by either multiplicity.

## Finitely many split simple objects

Let `D` be a linear category in which

* a nonzero morphism between objects with scalar endomorphisms is an isomorphism (`hschur`);
* every object is a finite direct sum of nonzero objects with scalar endomorphisms (`hdec`);
* finitely many objects `G j` are given such that every nonzero object with scalar
  endomorphisms receives a nonzero morphism from one of them (`hG`).

Then there are, up to isomorphism, only finitely many nonzero objects with scalar endomorphisms
(`exists_finite_family_of_generators`: they are the summands of the `G j`), and choosing one
object in each class gives a finite Hom-orthogonal family over which every object of `D`
decomposes (`exists_split_family_of_generators`).
-/

namespace CategoryTheory.Semisimple

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
variable {I : Type w} {X : I → C} {Z : C}

namespace Decomposition

/-- The linear map from coefficient families to `Z ⟶ X i` taking the combination of the
projections to the summands of type `i`. -/
def projCombination [DecidableEq I] (D : Decomposition X Z) (i : I) :
    ({j : Fin D.n // D.idx j = i} → k) →ₗ[k] (Z ⟶ X i) where
  toFun c := ∑ t, c t • D.proj i t
  map_add' c c' := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' a c := by simp [mul_smul, Finset.smul_sum]

/-- Composing an inclusion with a combination of projections reads off a coefficient. -/
theorem incl_comp_projCombination [DecidableEq I] (D : Decomposition X Z) (i : I)
    (c : {j : Fin D.n // D.idx j = i} → k) (t : {j : Fin D.n // D.idx j = i}) :
    D.incl i t ≫ D.projCombination i c = c t • 𝟙 (X i) := by
  change D.incl i t ≫ (∑ s, c s • D.proj i s) = c t • 𝟙 (X i)
  rw [Preadditive.comp_sum, Finset.sum_eq_single t]
  · rw [Linear.comp_smul, D.incl_proj, if_pos rfl]
  · intro s _ hs
    rw [Linear.comp_smul, D.incl_proj, if_neg (Ne.symm hs), smul_zero]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The projections to the summands of type `i` form a basis of `Z ⟶ X i`: the combination map
is a linear equivalence. -/
noncomputable def projEquiv [DecidableEq I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0) (i : I) :
    ({j : Fin D.n // D.idx j = i} → k) ≃ₗ[k] (Z ⟶ X i) :=
  LinearEquiv.ofBijective (D.projCombination i) <| by
    constructor
    · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro c hc
      funext t
      have h := D.incl_comp_projCombination i c t
      rw [hc, Limits.comp_zero] at h
      exact (smul_eq_zero.mp h.symm).resolve_right (h0 i)
    · intro f
      obtain ⟨c, hc⟩ := D.exists_eq_sum_smul_proj o hs f
      exact ⟨c, hc.symm⟩

/-- A cyclic additive function on endomorphisms takes the identity of a decomposed object to
the sum over the family of the multiplicity `dim (X i ⟶ Z)` times its value on the identity
of `X i`. -/
theorem cyclic_id_eq_sum_finrank_smul [Fintype I] (D : Decomposition X Z) (o : HomOrthogonal X)
    (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i)) (h0 : ∀ i, 𝟙 (X i) ≠ 0)
    {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M) (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) :
    τ Z (𝟙 Z) = ∑ i, Module.finrank k (X i ⟶ Z) • τ (X i) (𝟙 (X i)) := by
  rw [D.cyclic_eq_sum τ hzero hadd hcyc, ← D.sum_idx o hs h0 fun i => τ (X i) (𝟙 (X i))]
  exact Finset.sum_congr rfl fun j _ => by rw [Category.id_comp, D.ι_π]

/-- A cyclic additive function on endomorphisms takes the identity of a decomposed object to
the sum over the family of the multiplicity `dim (Z ⟶ X i)` times its value on the identity
of `X i`. -/
theorem cyclic_id_eq_sum_finrank_to_smul [Fintype I] (D : Decomposition X Z)
    (o : HomOrthogonal X) (hs : ∀ i (f : X i ⟶ X i), ∃ c : k, f = c • 𝟙 (X i))
    (h0 : ∀ i, 𝟙 (X i) ≠ 0) {M : Type*} [AddCommMonoid M] (τ : ∀ A : C, (A ⟶ A) → M)
    (hzero : ∀ A : C, τ A 0 = 0)
    (hadd : ∀ (A : C) (f g : A ⟶ A), τ A (f + g) = τ A f + τ A g)
    (hcyc : ∀ (A B : C) (f : A ⟶ B) (g : B ⟶ A), τ A (f ≫ g) = τ B (g ≫ f)) :
    τ Z (𝟙 Z) = ∑ i, Module.finrank k (Z ⟶ X i) • τ (X i) (𝟙 (X i)) := by
  rw [D.cyclic_id_eq_sum_finrank_smul o hs h0 τ hzero hadd hcyc]
  exact Finset.sum_congr rfl fun i _ => by rw [D.finrank_hom_comm o hs h0 i]

end Decomposition

section SchurFinite

open CategoryTheory.Limits

variable {k : Type*} [Semiring k] {D : Type u} [Category.{v} D] [Preadditive D] [Linear k D]

/-- The summands of finitely many generators form a finite family of nonzero objects with scalar
endomorphisms containing, up to isomorphism, every such object. -/
theorem exists_finite_family_of_generators_ne_zero
    (hschur : ∀ S T : D, (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) →
      (∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ Z : D, ∃ (n : ℕ) (S : Fin n → D) (ι : ∀ s, S s ⟶ Z) (π : ∀ s, Z ⟶ S s),
      (∀ s, ∀ f : S s ⟶ S s, ∃ c : k, f = c • 𝟙 (S s)) ∧ (∀ s, 𝟙 (S s) ≠ 0) ∧
        (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → ι s ≫ π t = 0) ∧ ∑ s, π s ≫ ι s = 𝟙 Z)
    {J : Type*} [Finite J] (G : J → D)
    (hG : ∀ A : D, (∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) → 𝟙 A ≠ 0 →
      ∃ (j : J) (f : G j ⟶ A), f ≠ 0) :
    ∃ (m : ℕ) (R : Fin m → D), (∀ j, ∀ f : R j ⟶ R j, ∃ c : k, f = c • 𝟙 (R j)) ∧
      (∀ j, 𝟙 (R j) ≠ 0) ∧
      ∀ A : D, (∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) → 𝟙 A ≠ 0 → ∃ j, Nonempty (A ≅ R j) := by
  classical
  cases nonempty_fintype J
  choose n S ι π hP h0 _ _ htot using fun j => hdec (G j)
  let e := Fintype.equivFin (Σ j : J, Fin (n j))
  refine ⟨_, fun a => S (e.symm a).1 (e.symm a).2, fun a => hP _ _, fun a => h0 _ _, ?_⟩
  intro A hA hA0
  obtain ⟨j, f, hf⟩ := hG A hA hA0
  have hex : ∃ s, ι j s ≫ f ≠ 0 := by
    by_contra hcon
    apply hf
    rw [← Category.id_comp f, ← htot j, Preadditive.sum_comp]
    refine Finset.sum_eq_zero fun s _ => ?_
    have hs : ι j s ≫ f = 0 := not_not.mp fun hne => hcon ⟨s, hne⟩
    rw [Category.assoc, hs, comp_zero]
  obtain ⟨s, hs⟩ := hex
  have := hschur _ _ (hP j s) hA _ hs
  refine ⟨e ⟨j, s⟩, ⟨?_⟩⟩
  change A ≅ S (e.symm (e ⟨j, s⟩)).1 (e.symm (e ⟨j, s⟩)).2
  rw [e.symm_apply_apply]
  exact (asIso (ι j s ≫ f)).symm

/-- **Finiteness.** Up to isomorphism there are only finitely many nonzero objects with scalar
endomorphisms: each is isomorphic to a summand of one of the generators. -/
theorem exists_finite_family_of_generators
    (hschur : ∀ S T : D, (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) →
      (∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ Z : D, ∃ (n : ℕ) (S : Fin n → D) (ι : ∀ s, S s ⟶ Z) (π : ∀ s, Z ⟶ S s),
      (∀ s, ∀ f : S s ⟶ S s, ∃ c : k, f = c • 𝟙 (S s)) ∧ (∀ s, 𝟙 (S s) ≠ 0) ∧
        (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → ι s ≫ π t = 0) ∧ ∑ s, π s ≫ ι s = 𝟙 Z)
    {J : Type*} [Finite J] (G : J → D)
    (hG : ∀ A : D, (∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) → 𝟙 A ≠ 0 →
      ∃ (j : J) (f : G j ⟶ A), f ≠ 0) :
    ∃ (m : ℕ) (R : Fin m → D), (∀ j, ∀ f : R j ⟶ R j, ∃ c : k, f = c • 𝟙 (R j)) ∧
      ∀ A : D, (∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) → 𝟙 A ≠ 0 → ∃ j, Nonempty (A ≅ R j) := by
  obtain ⟨m, R, hRP, -, hR⟩ := exists_finite_family_of_generators_ne_zero hschur hdec G hG
  exact ⟨m, R, hRP, hR⟩

/-- **A finite split family.** Choosing one object in each isomorphism class of nonzero objects
with scalar endomorphisms gives a finite Hom-orthogonal family of such objects over which every
object decomposes. -/
theorem exists_split_family_of_generators
    (hschur : ∀ S T : D, (∀ f : S ⟶ S, ∃ c : k, f = c • 𝟙 S) →
      (∀ f : T ⟶ T, ∃ c : k, f = c • 𝟙 T) → ∀ t : S ⟶ T, t ≠ 0 → IsIso t)
    (hdec : ∀ Z : D, ∃ (n : ℕ) (S : Fin n → D) (ι : ∀ s, S s ⟶ Z) (π : ∀ s, Z ⟶ S s),
      (∀ s, ∀ f : S s ⟶ S s, ∃ c : k, f = c • 𝟙 (S s)) ∧ (∀ s, 𝟙 (S s) ≠ 0) ∧
        (∀ s, ι s ≫ π s = 𝟙 _) ∧ (∀ s t, s ≠ t → ι s ≫ π t = 0) ∧ ∑ s, π s ≫ ι s = 𝟙 Z)
    {J : Type*} [Finite J] (G : J → D)
    (hG : ∀ A : D, (∀ f : A ⟶ A, ∃ c : k, f = c • 𝟙 A) → 𝟙 A ≠ 0 →
      ∃ (j : J) (f : G j ⟶ A), f ≠ 0) :
    ∃ (m : ℕ) (Y : Fin m → D), HomOrthogonal Y ∧
      (∀ a, ∀ f : Y a ⟶ Y a, ∃ c : k, f = c • 𝟙 (Y a)) ∧ (∀ a, 𝟙 (Y a) ≠ 0) ∧
      ∀ Z : D, Nonempty (Decomposition Y Z) := by
  classical
  obtain ⟨m, R, hRP, hR0, hR⟩ := exists_finite_family_of_generators_ne_zero hschur hdec G hG
  -- the indices that are minimal in their isomorphism class
  let J' := {j : Fin m // ∀ j' : Fin m, j' < j → ¬ Nonempty (R j' ≅ R j)}
  have hrep : ∀ (N : ℕ) (j : Fin m), (j : ℕ) = N → ∃ j₀ : J', Nonempty (R j ≅ R j₀.1) := by
    intro N
    induction N using Nat.strong_induction_on with
    | _ N ih =>
      intro j hj
      by_cases hmin : ∀ j' : Fin m, j' < j → ¬ Nonempty (R j' ≅ R j)
      · exact ⟨⟨j, hmin⟩, ⟨Iso.refl _⟩⟩
      · have hex : ∃ j' : Fin m, j' < j ∧ Nonempty (R j' ≅ R j) := by
          by_contra hcon
          exact hmin fun j' hlt hiso => hcon ⟨j', hlt, hiso⟩
        obtain ⟨j', hlt, ⟨φ⟩⟩ := hex
        obtain ⟨j₀, ⟨ψ⟩⟩ := ih j' (hj ▸ hlt) j' rfl
        exact ⟨j₀, ⟨φ.symm ≪≫ ψ⟩⟩
  let e := Fintype.equivFin J'
  refine ⟨_, fun a => R (e.symm a).1, ?_, fun a => hRP _, fun a => hR0 _, ?_⟩
  · intro a b hab
    have hz : ∀ t : R (e.symm a).1 ⟶ R (e.symm b).1, t = 0 := by
      intro t
      by_contra ht
      have := hschur _ _ (hRP _) (hRP _) t ht
      have hne : (e.symm a).1 ≠ (e.symm b).1 := fun h =>
        hab (e.symm.injective (Subtype.ext h))
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact (e.symm b).2 _ hlt ⟨asIso t⟩
      · exact (e.symm a).2 _ hgt ⟨(asIso t).symm⟩
    exact ⟨fun f g => by rw [hz f, hz g]⟩
  · intro Z
    obtain ⟨n, S, ι, π, hP, h0, hιπ, hne, htot⟩ := hdec Z
    have hex : ∀ s, ∃ a, Nonempty (S s ≅ R (e.symm a).1) := by
      intro s
      obtain ⟨j, ⟨φ⟩⟩ := hR (S s) (hP s) (h0 s)
      obtain ⟨j₀, ⟨ψ⟩⟩ := hrep j j rfl
      refine ⟨e j₀, ⟨?_⟩⟩
      rw [e.symm_apply_apply]
      exact φ ≪≫ ψ
    choose a φ using hex
    exact ⟨{
      n := n
      idx := a
      ι := fun s => (φ s).some.inv ≫ ι s
      π := fun s => π s ≫ (φ s).some.hom
      ι_π := fun s => by
        rw [Category.assoc, ← Category.assoc (ι s), hιπ, Category.id_comp, Iso.inv_hom_id]
      ι_π_ne := fun s t hst => by
        rw [Category.assoc, ← Category.assoc (ι s), hne s t hst, zero_comp, comp_zero]
      total := by
        rw [← htot]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Category.assoc, Iso.hom_inv_id_assoc] }⟩

end SchurFinite

end CategoryTheory.Semisimple
