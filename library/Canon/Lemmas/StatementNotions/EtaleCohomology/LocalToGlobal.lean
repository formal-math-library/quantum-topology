/-
Exactness of complexes of flasque functors from strict localisations.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Flasque
import Canon.Lemmas.StatementNotions.EtaleCohomology.Products
import Canon.Lemmas.StatementNotions.EtaleCohomology.Staircase
import Mathlib.RingTheory.Etale.Basic

/-!
# From local to global exactness

A bounded below complex of flasque functors on algebras is exact at an algebra `R` if it is exact at
the strict localisations of the étale `R`-algebras.
-/

universe u v

open CategoryTheory MonoidalCategory TensorProduct

namespace StatementNotions.EtaleCohomology.FunctorComplex

variable {k : Type u} [CommRing k] (G : FunctorComplex.{v} (CommAlgCat.{u} k))

/-- A complex of functors on algebras after restriction of scalars. -/
def restrictScalars (R : Type u) [CommRing R] [Algebra k R] :
    FunctorComplex.{v} (CommAlgCat.{u} R) where
  X n := EtaleCohomology.restrictScalars k R ⋙ G.X n
  differential n := Functor.whiskerLeft _ (G.differential n)
  differential_comp n := by
    rw [← Functor.whiskerLeft_comp, G.differential_comp]
    rfl

variable {G} {R : Type u} [CommRing R] [Algebra k R]

lemma etale_power (S : CommAlgCat.{u} R) [Algebra.Etale R S] (q : ℕ) :
    Algebra.Etale R (power (tensorRight S) (.of R R) q : CommAlgCat.{u} R) := by
  induction q with
  | zero => exact inferInstanceAs (Algebra.Etale R R)
  | succ q ih =>
    let E : CommAlgCat.{u} R := power (tensorRight S) (.of R R) q
    have : Algebra.Etale R E := ih
    exact .comp R E (E ⊗[R] S)

/-- The natural map from an algebra to its extension of scalars. -/
def toTensorRight (S : CommAlgCat.{u} R) : 𝟭 (CommAlgCat.{u} R) ⟶ tensorRight S where
  app E := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  naturality E E' f := by
    ext x
    simp

/-- The natural retraction of an étale cover. -/
lemma exists_natTrans (hG : ∀ n, IsFlasque (G.X n)) (S : CommAlgCat.{u} R) [Algebra.Etale R S]
    [Module.FaithfullyFlat R S] (n : ℤ) :
    ∃ r : tensorRight S ⋙ (G.restrictScalars R).X n ⟶ (G.restrictScalars R).X n,
      mapToObj (toTensorRight S) ((G.restrictScalars R).X n) ≫ r = 𝟙 _ := by
  obtain ⟨ρ, h1, h2⟩ := ((hG n).restrictScalars R).exists_retraction R S
  exact ⟨{ app E := AddCommGrpCat.ofHom (ρ E)
           naturality E E' f := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
            (h2 E E' f.hom x).symm },
    NatTrans.ext <| funext fun E ↦ AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ h1 E x⟩

/-- Flasque functors take finite products to products. -/
lemma bijective_pi_of_isFlasque {F : CommAlgCat.{u} k ⥤ AddCommGrpCat.{v}} (hF : IsFlasque F)
    {ι : Type u} [Finite ι] (A : ι → Type u) [∀ i, CommRing (A i)] [∀ i, Algebra k (A i)] :
    Function.Bijective fun (y : F.obj (.of k (∀ i, A i))) i ↦
      F.map (CommAlgCat.ofHom (Pi.evalAlgHom k A i)) y :=
  FlasqueComplex.bijective_pi
    ⟨fun _ ↦ F, fun _ ↦ 0, fun _ ↦ Limits.zero_comp, fun _ ↦ hF⟩ 0 A

/-- A complex of flasque functors is exact at an algebra if it is exact at the strict localisations
of étale algebras over it. -/
theorem isExactAt_of_isStrictLocalization (hG : ∀ n, IsFlasque (G.X n)) {n₀ : ℤ}
    (h0 : ∀ n ≤ n₀, ∀ (E) (x : G.obj n E), x = 0) {n : ℤ}
    (h : ∀ (E C : Type u) [CommRing E] [CommRing C] [Algebra k E] [Algebra R E]
      [IsScalarTower k R E] [Algebra.Etale R E] [Algebra k C] [Algebra E C] [IsScalarTower k E C],
      IsStrictLocalization E C → ∀ m : Ideal E, m.IsMaximal →
      (∀ r, IsUnit (algebraMap E C r) ↔ r ∉ m) → ∀ j ≤ n, G.IsExactAt j (.of k C)) :
    G.IsExactAt n (.of k R) := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, n + 1 ≤ n₀ + N := ⟨(n + 1 - n₀).toNat, by omega⟩
  induction N generalizing n R with
  | zero => exact fun z _ ↦ ⟨0, by rw [map_zero, h0 _ (by simpa using hN) _ z]⟩
  | succ N ih =>
    refine IsExactAt.of_iso (E := (EtaleCohomology.restrictScalars k R).obj (.of R R)) ?_
      (restrictScalarsIso R R)
    intro z hz
    obtain hn | hn := le_or_gt (n + 1) n₀
    · exact ⟨0, by rw [map_zero, h0 _ hn _ z]⟩
    obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
    have := (hG (i + 1)).preservesFilteredColimits
    have := (hG (i + 1 + 1)).preservesFilteredColimits
    obtain ⟨S, _, _, _, _, _, _, y, hy⟩ := exists_etale_app_eq_of_forall_isStrictLocalization
      (G.differential (i + 1)) (fun A _ _ ↦ (bijective_pi_of_isFlasque (hG _) A).2)
      (fun A _ _ ↦ (bijective_pi_of_isFlasque (hG _) A).1) (G.map _ (restrictScalarsIso R R).hom z)
      fun C _ _ _ _ hC m hm hCm ↦ h R C hC m hm hCm _ le_rfl
        (G.map _ (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R C))
          (G.map _ (restrictScalarsIso R R).hom z)) (by rw [d_map, d_map, hz, map_zero, map_zero])
    choose r hr using exists_natTrans hG (.of R S)
    let f : .of k S ⟶ (EtaleCohomology.restrictScalars k R).obj (.of R (R ⊗[R] S)) :=
      CommAlgCat.ofHom (Algebra.TensorProduct.includeRight.restrictScalars k) ≫
        (restrictScalarsIso R (R ⊗[R] S)).inv
    have hf : (restrictScalarsIso R R).hom ≫ CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S) ≫ f =
        (EtaleCohomology.restrictScalars k R).map (toObj (toTensorRight (.of R S)) (.of R R)) := by
      refine CommAlgCat.hom_ext (AlgHom.ext fun (x : R) ↦ ?_)
      change (1 : R) ⊗ₜ[R] algebraMap R S x = x ⊗ₜ[R] (1 : S)
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, smul_eq_mul, mul_one]
    refine exists_d_eq_of_map (G := G.restrictScalars R) (η := toTensorRight (.of R S)) r hr
      (E := .of R R) (n₀ := n₀ - 1) (by omega) (fun E ↦ h0 _ (by omega) _) (fun j hj q ↦ ?_)
      (y := G.map _ f y) (z := z) ?_
    · let P : CommAlgCat.{u} R := power (tensorRight (.of R S)) (.of R R) (q + 2)
      have : Algebra.Etale R P := etale_power (.of R S) (q + 2)
      let := ((algebraMap R P).comp (algebraMap k R)).toAlgebra
      have : IsScalarTower k R P := .of_algebraMap_eq' rfl
      refine ih (R := P) (fun E C _ _ _ _ _ _ _ _ _ hC m hm hCm i hi ↦ ?_) (by omega)
      let := ((algebraMap P E).comp (algebraMap R P)).toAlgebra
      have : IsScalarTower R P E := .of_algebraMap_eq' rfl
      have : Algebra.Etale R E := .comp R P E
      have : IsScalarTower k R E := .of_algebraMap_eq fun c ↦
        IsScalarTower.algebraMap_apply k P E c
      exact h E C hC m hm hCm i (by omega)
    · refine (G.d_map _ f y).trans ((congr_arg _ hy).trans ?_)
      change G.map _ f (G.map _ (CommAlgCat.ofHom (IsScalarTower.toAlgHom k R S))
        (G.map _ (restrictScalarsIso R R).hom z)) = _
      rw [← map_comp, ← map_comp, hf]
      rfl

end StatementNotions.EtaleCohomology.FunctorComplex
