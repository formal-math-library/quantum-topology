import Canon.Lemmas.Links5.Proofs.LambdaLattice.Associated
import Canon.Lemmas.Links5.Proofs.LambdaLattice.OfTriple
import Canon.Lemmas.Links5.Proofs.LambdaLattice.Twist

/-!
# From tensor powers to alternating products
-/

universe v u

namespace Links5

open TensorCat CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory
open Canon (tensorPow tensorPowSuccIso)
open Canon.Subfactor.StandardLambdaLattice (evalLast insertLast mulFirst)

section Maps

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear ℂ C] [MonoidalCategory C] {M : Type u} [Category.{v} M] [MonoidalLeftAction C M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {A : C} (b : conj.obj X ≅ A)

/-- The maps on the endomorphisms of the products of `2 n` factors that come from maps on those of
the tensor powers of `A ≅ X ⊗ X̄`. -/
noncomputable def evenMap (ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄) (n : ℕ) :
    End (evenObj C X conj n) →ₐ[ℂ] 𝔄 :=
  (ψ n).comp (isoConj (evenPower b n)).symm.toAlgHom

variable {b} in
theorem evenMap_isoConj {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄} (n : ℕ) (f : End (tensorPow A n)) :
    evenMap b ψ n (isoConj (evenPower b n) f) = ψ n f :=
  congrArg (ψ n) ((isoConj (evenPower b n)).symm_apply_apply f)

end Maps

section OddMaps

variable {𝔄 : Type*} [Ring 𝔄] [Algebra ℂ 𝔄] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M] {X : M}
  {conj : M ⥤ C} [conj.LeftLinear C] {A : C} (b : conj.obj X ≅ A)

/-- The maps on the endomorphisms of the products of `2 n + 1` factors that come from maps on those
of the tensor powers of `A ≅ X ⊗ X̄`, followed by `X`. -/
noncomputable def oddMap (ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄) (n : ℕ) :
    End (evenObj C X conj n ⊙ₗ X) →ₐ[ℂ] 𝔄 :=
  (ψ' n).comp (isoConj ((actionRight C X).mapIso (evenPower b n))).symm.toAlgHom

variable {b} in
theorem oddMap_isoConj {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄} (n : ℕ)
    (f : End (tensorPow A n ⊙ₗ X)) :
    oddMap b ψ' n (isoConj ((actionRight C X).mapIso (evenPower b n)) f) = ψ' n f :=
  congrArg (ψ' n) ((isoConj ((actionRight C X).mapIso (evenPower b n))).symm_apply_apply f)

end OddMaps

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄} {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear ℂ M] [MonoidalLeftAction C M] [DaggerCategory M] {X : M} {conj : M ⥤ C}
  [conj.LeftLinear C] {U : Canon.UnitaryModuleStructure C M}
  {rbar : ∀ c : C, c ⟶ conj.obj (c ⊙ₗ X)} {r : ∀ m : M, m ⟶ conj.obj m ⊙ₗ X} {d : ℝ}
  {A : C} {e : ((actionRight C X).op ⋙ yoneda.obj X).RepresentableBy A} {b : conj.obj X ≅ A}
  {t c : ℂ} {ψ : ∀ n, End (tensorPow A n) →ₐ[ℂ] 𝔄} {ψ' : ∀ n, End (tensorPow A n ⊙ₗ X) →ₐ[ℂ] 𝔄}

/-- Morphisms to `conj m` with the same action on `X` are equal. -/
theorem IsSolution.hom_ext (h : IsSolution X conj rbar r d) {c : C} {m : M} {f g : c ⟶ conj.obj m}
    (hfg : f ⊵ₗ X ≫ dagger (r m) = g ⊵ₗ X ≫ dagger (r m)) : f = g := by
  rw [← h.rbar_comp_map f, hfg, h.rbar_comp_map]

/-- Maps that match a λ-lattice with the tensor powers of `A` match it with the alternating
products. -/
theorem IsPowerModel.isRowModel (h : IsPowerModel L U e t c ψ ψ') (hs : IsSolution X conj rbar r d)
    (hU : HasDaggers U) (hb : IsComparison e b r) :
    IsRowModel L (dagger (r X)) (evenMap b ψ) (oddMap b ψ') where
  injective n := (h.injective n).comp (isoConj _).symm.injective
  injective' n := (h.injective' n).comp (isoConj _).symm.injective
  map_action n f := by
    obtain ⟨f, rfl⟩ := (isoConj (evenPower b n)).surjective f
    rw [evenMap_isoConj, ← h.map_action, ← oddMap_isoConj (b := b)]
    refine congrArg (oddMap b ψ' n) ?_
    change ((evenPower b n).hom ≫ f ≫ (evenPower b n).inv) ⊵ₗ X =
      (evenPower b n).hom ⊵ₗ X ≫ f ⊵ₗ X ≫ (evenPower b n).inv ⊵ₗ X
    rw [comp_actionHomLeft, comp_actionHomLeft]
  map_conj n f := by
    obtain ⟨f, rfl⟩ : ∃ f₀ : tensorPow A n ⊙ₗ X ⟶ tensorPow A n ⊙ₗ X,
      isoConj ((actionRight C X).mapIso (evenPower b n)) f₀ = f := (isoConj _).surjective f
    obtain ⟨g, hg, hg'⟩ := h.exists_map n f
    refine Eq.trans ?_ (((evenMap_isoConj (b := b) (n + 1) g).trans hg).trans
      (oddMap_isoConj n f).symm)
    refine congrArg (evenMap b ψ (n + 1)) (hs.hom_ext (m := evenObj C X conj n ⊙ₗ X) ?_)
    have h1 := evenPower_comp_evalLast hs hU hb n
    have h2 : (evenPower b (n + 1)).inv ⊵ₗ X ≫ dagger (r (evenObj C X conj n ⊙ₗ X)) =
        evalLast e n ≫ (evenPower b n).inv ⊵ₗ X := by
      rw [← cancel_epi ((evenPower b (n + 1)).hom ⊵ₗ X), reassoc_of% h1,
        hom_inv_actionHomLeft_assoc, hom_inv_actionHomLeft, Category.comp_id]
    refine (hs.naturality_dagger_r hU ((evenPower b n).hom ⊵ₗ X ≫ f ≫
      (evenPower b n).inv ⊵ₗ X)).trans ?_
    change dagger (r _) ≫ (evenPower b n).hom ⊵ₗ X ≫ f ≫ (evenPower b n).inv ⊵ₗ X =
      ((evenPower b (n + 1)).hom ≫ g ≫ (evenPower b (n + 1)).inv) ⊵ₗ X ≫ dagger (r _)
    rw [comp_actionHomLeft, comp_actionHomLeft, Category.assoc, Category.assoc, h2,
      reassoc_of% hg', reassoc_of% h1]
  mem_alg_zero n x := by
    refine (h.mem_alg_zero n x).trans ⟨fun ⟨f, hf⟩ => ⟨_, (evenMap_isoConj n f).trans hf⟩, ?_⟩
    rintro ⟨f, hf⟩
    exact ⟨_, hf⟩
  mem_alg_zero' n x := by
    refine (h.mem_alg_zero' n x).trans ⟨fun ⟨f, hf⟩ => ⟨_, (oddMap_isoConj n f).trans hf⟩, ?_⟩
    rintro ⟨f, hf⟩
    exact ⟨_, hf⟩
  mem_alg_one n f := by
    obtain ⟨f, rfl⟩ := (isoConj (evenPower b (n + 1))).surjective f
    rw [evenMap_isoConj]
    exact (h.mem_alg_one n f).trans
      (isoConj_comm_iff b _ (evenPower_comp_mulFirst hs hU hb n) f).symm
  mem_alg_add_two i n x := by
    have key : ∀ f : tensorPow A n ⟶ tensorPow A n, evenMap b ψ (n + 1)
        ((evenLeft C X conj n).hom ≫ conj.obj X ◁ (isoConj (evenPower b n) f :
          evenObj C X conj n ⟶ _) ≫ (evenLeft C X conj n).inv) = ψ (n + 1) (A ◁ f) := fun f =>
      (congrArg (evenMap b ψ (n + 1)) (isoConj_whiskerLeft b n f)).symm.trans
        (evenMap_isoConj (n + 1) _)
    refine (h.mem_alg_add_two i n x).trans ⟨?_, ?_⟩
    · rintro ⟨f, hf, hx⟩
      exact ⟨isoConj (evenPower b n) f, by rwa [evenMap_isoConj], (key f).trans hx⟩
    · rintro ⟨f, hf, hx⟩
      obtain ⟨f, rfl⟩ := (isoConj (evenPower b n)).surjective f
      exact ⟨f, by rwa [evenMap_isoConj] at hf, (key f).symm.trans hx⟩

end Links5
