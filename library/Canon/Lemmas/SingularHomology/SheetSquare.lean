/-
Mayer–Vietoris squares with contractible sheets.
-/
import Canon.Lemmas.SingularHomology.ContractibleSheets
import Canon.Lemmas.SingularHomology.DoubleMayerVietoris

/-!
# Mayer–Vietoris squares with contractible sheets

Let a space be the union of a contractible piece and of contractible sheets, each of which meets
the contractible piece in two contractible parts.  So the space is a bouquet of circles, up to
homotopy, and there is one circle for every sheet.

## Main results

* `SingularHomology.IsMayerVietorisSquare.exists_of_isOpenEmbedding`: two open subsets of a space
  form a Mayer–Vietoris square with their union.
* `SingularHomology.IsMayerVietorisSquare.subsingleton_of_sheets`: the homology of the union of a
  contractible piece and of contractible sheets vanishes from the second degree on.
* `SingularHomology.IsMayerVietorisSquare.exists_injective_of_sheets`: its first homology embeds in
  the functions on the set of sheets.
* `SingularHomology.IsMayerVietorisSquare.injective_map`: a morphism of squares that is injective on
  the homology of the intersection is injective on the homology of the union one degree higher, if
  the connecting map is injective.
-/

universe w v t u

open CategoryTheory Limits AlgebraicTopology Function Topology

/-- A map between spaces cut into path-connected sheets that carries different sheets into different
sheets is injective on the zeroth homology. -/
theorem AlgebraicTopology.injective_map_of_pathConnectedSpace_fibres {R : Type v} [Ring R]
    (M : ModuleCat.{max w t} R) {S S' : Type w} [TopologicalSpace S] [TopologicalSpace S']
    {J J' : Type u} [TopologicalSpace J] [DiscreteTopology J] [TopologicalSpace J']
    [DiscreteTopology J'] {ℓ : S → J} (hℓ : Continuous ℓ)
    (hfib : ∀ j, PathConnectedSpace (ℓ ⁻¹' {j})) {ℓ' : S' → J'} (hℓ' : Continuous ℓ')
    (hfib' : ∀ j, PathConnectedSpace (ℓ' ⁻¹' {j})) {f : C(S, S')} {φ : J → J'} (hφ : Injective φ)
    (h : ∀ x, ℓ' (f x) = φ (ℓ x)) :
    Injective (((singularHomologyFunctor (ModuleCat.{max w t} R) 0).obj M).map
      (TopCat.ofHom f)).hom := by
  refine Injective.of_comp (f := sheetEquiv M ℓ' hℓ' hfib') fun x y hxy =>
    (sheetEquiv M ℓ hℓ hfib).injective (Finsupp.mapDomain_injective hφ ?_)
  have h1 := sheetEquiv_map M ℓ hℓ hfib ℓ' hℓ' hfib' f φ h
  exact (h1 x).symm.trans (hxy.trans (h1 y))

namespace SingularHomology.IsMayerVietorisSquare

/-- Two open subsets of a space, given by open embeddings, form a Mayer–Vietoris square with every
space that is embedded with the union of the two as its image. -/
theorem exists_of_isOpenEmbedding {P A B Y Z : Type w} [TopologicalSpace P] [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Y] [TopologicalSpace Z] {e : C(Y, Z)}
    (he : IsEmbedding e) {a : C(P, A)} {b : C(P, B)} {ja : C(A, Z)} {jb : C(B, Z)}
    (ha : IsEmbedding a) (hja : IsOpenEmbedding ja) (hjb : IsOpenEmbedding jb)
    (h : ∀ p, ja (a p) = jb (b p))
    (hex : ∀ x y, ja x = jb y → ∃ p, a p = x ∧ b p = y)
    (hr : Set.range ja ∪ Set.range jb = Set.range e) :
    ∃ (ja' : C(A, Y)) (jb' : C(B, Y)), e.comp ja' = ja ∧ e.comp jb' = jb ∧
      IsMayerVietorisSquare (TopCat.ofHom a) (TopCat.ofHom b) (TopCat.ofHom ja')
        (TopCat.ofHom jb') := by
  have lift {T : Type w} [TopologicalSpace T] (k : C(T, Z)) (hk : Set.range k ⊆ Set.range e) :
      ∃ g : C(T, Y), e.comp g = k := by
    choose g hg using fun x => hk ⟨x, rfl⟩
    have hc : e ∘ g = k := funext hg
    exact ⟨⟨g, he.continuous_iff.2 (hc ▸ k.continuous)⟩, ContinuousMap.ext hg⟩
  obtain ⟨ja', rfl⟩ := lift ja (hr ▸ Set.subset_union_left)
  obtain ⟨jb', rfl⟩ := lift jb (hr ▸ Set.subset_union_right)
  have hi {T : Type w} [TopologicalSpace T] {g : C(T, Y)} (hg : IsOpenEmbedding (e.comp g)) :
      interior (Set.range g) = Set.range g := by
    refine IsOpen.interior_eq ?_
    have h1 := hg.isOpen_range.preimage e.continuous
    rwa [ContinuousMap.coe_comp, Set.range_comp, he.injective.preimage_image] at h1
  refine ⟨ja', jb', rfl, rfl, ?_, ha, ?_, ?_, fun x y hxy => hex x y (congrArg e hxy), ?_⟩
  · ext p
    exact he.injective (h p)
  · exact .of_comp ja'.continuous e.continuous hja.isEmbedding
  · exact .of_comp jb'.continuous e.continuous hjb.isEmbedding
  · refine (congrArg₂ _ (hi hja) (hi hjb)).trans (Set.eq_univ_of_forall fun y => ?_)
    have h1 : e y ∈ Set.range (e.comp ja') ∪ Set.range (e.comp jb') := hr ▸ Set.mem_range_self y
    exact h1.imp (fun ⟨x, hx⟩ => ⟨x, he.injective hx⟩) fun ⟨x, hx⟩ => ⟨x, he.injective hx⟩

variable {P A B Y : TopCat.{w}} {a : P ⟶ A} {b : P ⟶ B} {ja : A ⟶ Y} {jb : B ⟶ Y}
  {R : Type v} [CommRing R] (M : ModuleCat.{max w t} R)

/-- The connecting map of a Mayer–Vietoris square is injective when the two pieces have no homology
in the degree above. -/
theorem δ_injective (h : IsMayerVietorisSquare a b ja jb) (n : ℕ)
    (hA : Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj A))
    (hB : Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).obj B)) :
    Injective (h.δ M n).hom := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨u, v, rfl⟩ := (h.δ_apply_eq_zero_iff M n x).1 hx
  rw [Subsingleton.elim u 0, Subsingleton.elim v 0, map_zero, map_zero, sub_zero]

variable {J K : Type w} [TopologicalSpace J] [DiscreteTopology J] [TopologicalSpace K]
  [DiscreteTopology K] {ℓB : B → J}

/-- The union of a contractible piece and of contractible sheets that meet it in contractible parts
has no homology from the second degree on. -/
theorem subsingleton_of_sheets (h : IsMayerVietorisSquare a b ja jb) [ContractibleSpace A]
    (hℓB : Continuous ℓB) (hB : ∀ j, ContractibleSpace (ℓB ⁻¹' {j})) {ℓ : P → K} (hℓ : Continuous ℓ)
    (hP : ∀ j, ContractibleSpace (ℓ ⁻¹' {j})) (n : ℕ) :
    Subsingleton (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 2)).obj M).obj Y) :=
  have := subsingleton_singularHomology_of_contractibleSpace_fibres M hℓ hP n.succ_ne_zero
  (h.δ_injective M (n + 1)
    (subsingleton_singularHomology_of_contractibleSpace M (n + 1).succ_ne_zero A)
    (subsingleton_singularHomology_of_contractibleSpace_fibres M hℓB hB
      (n + 1).succ_ne_zero)).subsingleton

/-- The first homology of the union of a contractible piece and of contractible sheets, each of
which meets it in two contractible parts, embeds in the functions on the set of sheets. -/
theorem exists_injective_of_sheets (h : IsMayerVietorisSquare a b ja jb) [ContractibleSpace A]
    (hℓB : Continuous ℓB) (hB : ∀ j, ContractibleSpace (ℓB ⁻¹' {j})) {ℓ : P → J × Bool}
    (hℓ : Continuous ℓ) (hP : ∀ j, ContractibleSpace (ℓ ⁻¹' {j})) (hb : ∀ p, ℓB (b p) = (ℓ p).1) :
    ∃ f : ((singularHomologyFunctor (ModuleCat.{max w t} R) 1).obj M).obj Y →ₗ[R] (J → M),
      Injective f := by
  let e := sheetEquiv M ℓ hℓ fun j => have := hP j; inferInstance
  refine ⟨LinearMap.pi fun j => Finsupp.lapply (j, false) ∘ₗ e.toLinearMap ∘ₗ (h.δ M 0).hom,
    (injective_iff_map_eq_zero _).2 fun x hx => ?_⟩
  have hf (j : J) : e ((h.δ M 0).hom x) (j, false) = 0 := congrFun hx j
  have hs : Finsupp.mapDomain Prod.fst (e ((h.δ M 0).hom x)) = 0 := by
    rw [← sheetEquiv_map M ℓ hℓ _ ℓB hℓB (fun j => have := hB j; inferInstance) b.hom Prod.fst hb]
    exact (congrArg _ (h.map_snd_δ M 0 x)).trans (map_zero _)
  refine h.δ_injective M 0 (subsingleton_singularHomology_of_contractibleSpace M one_ne_zero A)
    (subsingleton_singularHomology_of_contractibleSpace_fibres M hℓB hB one_ne_zero) ?_
  rw [map_zero, ← e.map_eq_zero_iff]
  have hadd (s : J × Bool →₀ M) (j : J) :
      Finsupp.mapDomain Prod.fst s j = s (j, false) + s (j, true) := by
    induction s using Finsupp.induction_linear with
    | zero => simp
    | add f g hf hg =>
      rw [Finsupp.mapDomain_add, Finsupp.add_apply, hf, hg, Finsupp.add_apply, Finsupp.add_apply]
      abel
    | single p m =>
      obtain ⟨i, c⟩ := p
      classical
      cases c <;> simp [Finsupp.mapDomain_single, Finsupp.single_apply]
  ext ⟨j, c⟩
  have h1 := (hadd _ j).symm.trans (DFunLike.congr_fun hs j)
  rw [hf, zero_add] at h1
  cases c
  · exact hf j
  · exact h1

variable {P' A' B' Y' : TopCat.{w}} {a' : P' ⟶ A'} {b' : P' ⟶ B'} {ja' : A' ⟶ Y'} {jb' : B' ⟶ Y'}

/-- A morphism of Mayer–Vietoris squares is injective on the homology of the union if it is
injective on the homology of the intersection one degree lower and the first connecting map is
injective. -/
theorem injective_map (h : IsMayerVietorisSquare a b ja jb)
    (h' : IsMayerVietorisSquare a' b' ja' jb') {n : ℕ} (hδ : Injective (h.δ M n).hom)
    (fP : P ⟶ P') (fA : A ⟶ A') (fB : B ⟶ B') (fY : Y ⟶ Y') (ha : a ≫ fA = fP ≫ a')
    (hb : b ≫ fB = fP ≫ b') (hja : ja ≫ fY = fA ≫ ja') (hjb : jb ≫ fY = fB ≫ jb')
    (hP : Injective (((singularHomologyFunctor (ModuleCat.{max w t} R) n).obj M).map fP).hom) :
    Injective (((singularHomologyFunctor (ModuleCat.{max w t} R) (n + 1)).obj M).map fY).hom := by
  refine Injective.of_comp (f := (h'.δ M n).hom) fun x y hxy => hδ (hP ?_)
  have h1 (z) := congrArg (fun f => f.hom z) (h.δ_naturality M h' fP fA fB fY ha hb hja hjb n)
  exact (h1 x).trans (hxy.trans (h1 y).symm)

end SingularHomology.IsMayerVietorisSquare
