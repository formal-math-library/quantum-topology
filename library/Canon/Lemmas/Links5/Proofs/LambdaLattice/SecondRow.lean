import Canon.Lemmas.Links5.Proofs.LambdaLattice.EvenModel
import Canon.Lemmas.Links5.Proofs.LambdaLattice.PartialTrace
import Canon.Lemmas.Links5.Proofs.LambdaLattice.PowerModel

/-!
# The second row of the λ-lattice of an object of a module category
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Functor.OplaxLeftLinear

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {rbar : 𝟭 C ⟶ actionRight C X ⋙ conj} {r : 𝟭 M ⟶ conj ⋙ actionRight C X}
  {p : ∀ m, m ⟶ conj.obj m ⊙ₗ X} {s : ∀ m, conj.obj m ⊙ₗ X ⟶ m}
  {ψ : ∀ n, End (evenObj C X conj n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄}

include rbar r in
/-- The algebra `A 1 2` consists of the values of the module endomorphisms of `conj`. -/
theorem IsRowModel.exists_natTrans (h : IsRowModel L (s X) ψ ψ') (hp : IsSplitPair X conj p s)
    {f : evenObj C X conj 1 ⟶ evenObj C X conj 1} (hf : ψ 1 f ∈ L.alg 1 2) :
    ∃ η : conj ⟶ conj, (∀ (c : C) (m : M),
      δₗ conj c m ≫ c ◁ η.app m = η.app (c ⊙ₗ m) ≫ δₗ conj c m) ∧ f = η.app (𝟙_ C ⊙ₗ X) := by
  have h1 := (evenEquiv_act rbar r (s X) 0 f).2 ((h.mem_alg_one 0 f).1 hf)
  have h2 : evenEquiv rbar r 1 f ∈ (firstTail C X conj 1).endSet := by
    rw [endSet_firstTail hp]
    exact h1
  obtain ⟨η, hη, hf'⟩ := h2
  obtain ⟨θ, hθ⟩ : ∃ θ : ∀ m, conj.obj m ⟶ conj.obj m, θ = η.app := ⟨η.app, rfl⟩
  have h3 : ∀ (c : C) (m : M), (conj.map (𝟙 (c ⊙ₗ m)) ≫ δₗ conj c m) ≫ c ◁ θ m =
      θ (c ⊙ₗ m) ≫ conj.map (𝟙 (c ⊙ₗ m)) ≫ δₗ conj c m := by
    rw [hθ]
    exact hη
  have h4 : f = conj.map (𝟙 (𝟙_ C ⊙ₗ X)) ≫ θ (𝟙_ C ⊙ₗ X) ≫ conj.map (𝟙 (𝟙_ C ⊙ₗ X)) := by
    rw [hθ]
    exact hf'
  refine ⟨{ app := θ, naturality := fun m m' g => ?_ }, fun c m => ?_, ?_⟩
  · rw [hθ]
    exact η.naturality g
  · have h5 := h3 c m
    rwa [conj.map_id, Category.id_comp] at h5
  · rwa [conj.map_id, Category.id_comp, Category.comp_id] at h4

omit [Preadditive C] [Linear ℂ C] [Preadditive M] [Linear ℂ M] in
/-- The projection of a split pair is a module endomorphism. -/
theorem IsSplitPair.comp_action (hp : IsSplitPair X conj p s) (c : C) (m : M) :
    ((δₗ conj c m) ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom) ≫ c ⊴ₗ (s m ≫ p m) =
      (s (c ⊙ₗ m) ≫ p (c ⊙ₗ m)) ≫ (δₗ conj c m) ⊵ₗ X ≫ (αₗ c (conj.obj m) X).hom := by
  rw [Category.assoc, Category.assoc, hp.comp_delta, hp.linear_right, actionHomRight_comp,
    Category.assoc, Category.assoc]

include rbar r in
/-- The projection of a split pair after the first factor lies in the second row. -/
theorem IsRowModel.map_mem_alg_one (h : IsRowModel L (s X) ψ ψ') (hp : IsSplitPair X conj p s) :
    ψ' 1 (s (𝟙_ C ⊙ₗ X) ≫ p (𝟙_ C ⊙ₗ X) : evenObj C X conj 1 ⊙ₗ X ⟶ evenObj C X conj 1 ⊙ₗ X) ∈
      L.alg 1 3 := by
  refine (mem_alg_iff_mem_alg_succ L ((h.mem_alg_zero' 1 _).2 ⟨_, rfl⟩)).2 ?_
  rw [← h.map_conj]
  refine (h.mem_alg_one 1 _).2 ((evenEquiv_act rbar r (s X) 1 _).1 ?_)
  have h1 : evenEquiv rbar r 2 (conj.map (s (𝟙_ C ⊙ₗ X) ≫ p (𝟙_ C ⊙ₗ X))) ∈
      (firstTail C X conj 3).endSet := by
    refine ⟨{ app := fun m => conj.map (s m ≫ p m), naturality := fun m m' g => ?_ },
      fun c m => ?_, ?_⟩
    · change conj.map (conj.map g ⊵ₗ X) ≫ conj.map (s m' ≫ p m') =
        conj.map (s m ≫ p m) ≫ conj.map (conj.map g ⊵ₗ X)
      rw [← conj.map_comp, ← conj.map_comp, reassoc_of% (hp.naturality_right g),
        hp.naturality_left, Category.assoc]
    · change (conj.map ((conj.map (𝟙 (c ⊙ₗ m)) ≫ δₗ conj c m) ⊵ₗ X ≫
          (αₗ c (conj.obj m) X).hom) ≫ δₗ conj c (conj.obj m ⊙ₗ X)) ≫ c ◁ conj.map (s m ≫ p m) =
        conj.map (s (c ⊙ₗ m) ≫ p (c ⊙ₗ m)) ≫ conj.map ((conj.map (𝟙 (c ⊙ₗ m)) ≫ δₗ conj c m) ⊵ₗ X ≫
          (αₗ c (conj.obj m) X).hom) ≫ δₗ conj c (conj.obj m ⊙ₗ X)
      have h2 : conj.map (c ⊴ₗ (s m ≫ p m)) ≫ δₗ conj c (conj.obj m ⊙ₗ X) =
          δₗ conj c (conj.obj m ⊙ₗ X) ≫ c ◁ conj.map (s m ≫ p m) :=
        δₗ_naturality_right conj c (s m ≫ p m)
      rw [conj.map_id, Category.id_comp, Category.assoc, ← h2,
        ← conj.map_comp_assoc, hp.comp_action, conj.map_comp_assoc]
    · change conj.map (s (𝟙_ C ⊙ₗ X) ≫ p (𝟙_ C ⊙ₗ X)) =
        conj.map (conj.map (𝟙 (𝟙_ C ⊙ₗ X)) ⊵ₗ X) ≫ conj.map (s (𝟙_ C ⊙ₗ X) ≫ p (𝟙_ C ⊙ₗ X)) ≫
          conj.map (conj.map (𝟙 (𝟙_ C ⊙ₗ X)) ⊵ₗ X)
      simp
  rw [endSet_firstTail hp] at h1
  exact h1

end Links5
