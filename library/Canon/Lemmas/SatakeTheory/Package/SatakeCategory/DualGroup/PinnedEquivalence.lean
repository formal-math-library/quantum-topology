import Canon.Lemmas.CategoryTheory.FibreFunctor.Rigid
import Canon.Lemmas.CategoryTheory.FibreFunctor.Symmetry
import Canon.Lemmas.SatakeTheory.Package.SatakeCategory.DualGroup.TannakianComparison

/-!
# The pinned equivalence from a graded fibre functor

For a semisimple monoidal category `C` with a monoidal functor `F` to vector spaces, graded by the
characters of the torus of a pinned group, the following suffice for an equivalence with the
representations of that group that respects weights and an operator `N` of degree two: exchanges
of factors lift to `C`, lines are invertible, the simple objects have highest weights, and for
each antidominant `y ≠ 0` some object has lowest weight `y`, weights stable under simple
reflections and a vector of weight `y` that `N` does not kill. Symmetry, duals and equivalence are
then all determined.

## Main results

* `SatakeCategory.gradingProj_ne_zero_of_lowest`: the component of `N` at one simple root.
* `SatakeCategory.exists_symmetric_pinned_equivalence`: the symmetry, the equivalence and its
  uniqueness.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits RootPairing HopfAlgebra

open CategoryTheory.FibreFunctor SatakePackage.CategoryTheory.FibreFunctor

open scoped TensorProduct

universe w v u t

namespace SatakePackage.SatakeCategory

open _root_.SatakeCategory

attribute [local instance 100] LieRing.ofAssociativeRing

section Lowest

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {X : Type*}
  [AddCommGroup X] [DecidableEq X] (W : X → Submodule k V) (hW : DirectSum.IsInternal W)
  {I : Type*} [Fintype I] {α : I → X} {c : I → Module.Dual ℤ X}

/-- Let the weights lie above `y` and be stable under the reflections, `y` being orthogonal to all
coroots but the `i`th. An operator of degree two that does not kill a vector of weight `y` then
has a non-zero component of weight `y + α i`. -/
theorem gradingProj_ne_zero_of_lowest (hα : LinearIndependent ℤ α) (hcα : ∀ j, c j (α j) = 2)
    (deg : X →+ ℤ) (hdeg : ∀ j, deg (α j) = 2) (N : V →ₗ[k] V) {y : X} {i : I}
    (hy : ∀ j, j ≠ i → c j y = 0)
    (habove : ∀ χ, W χ ≠ ⊥ → χ - y ∈ AddSubmonoid.closure (Set.range α))
    (hrefl : ∀ (χ : X) (j : I), W χ ≠ ⊥ → W (χ - c j χ • α j) ≠ ⊥) {v : V} (hne : N v ≠ 0)
    (hN : N v ∈ ⨆ (χ : X) (_ : deg χ = deg y + 2), W χ) :
    gradingProj W hW (y + α i) (N v) ≠ 0 := by
  classical
  have hsimple : ∀ χ, W χ ≠ ⊥ → deg χ = deg y + 2 → χ = y + α i := by
    intro χ hχ hd
    obtain ⟨n, hn⟩ := RootDatum.exists_nat_combination (habove χ hχ)
    have h2 := congrArg deg hn
    simp only [map_sub, hd, map_sum, map_zsmul, hdeg, smul_eq_mul, ← Finset.sum_mul] at h2
    have h1 : ∑ j, (n j : ℤ) = 1 := by omega
    obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ j, (n j : ℤ) ≠ 0)
    have hz : ∀ l ≠ j, n l = 0 := fun l hl => by
      have h3 := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ {l, j})
        fun x _ _ => Int.natCast_nonneg (n x)
      rw [Finset.sum_pair hl, h1] at h3
      omega
    rw [Finset.sum_eq_single j (fun l _ hl => by simp [hz l hl]) (by simp)] at h1 hn
    rw [h1, one_smul, sub_eq_iff_eq_add'] at hn
    obtain rfl : j = i := by
      by_contra hji
      have h := habove _ (hrefl χ j hχ)
      have hmem : α j ∈ AddSubmonoid.closure (Set.range α) :=
        AddSubmonoid.subset_closure (Set.mem_range_self j)
      rw [hn, map_add, hy j hji, hcα, zero_add, two_smul,
        show y + α j - (α j + α j) - y = -α j by abel] at h
      exact hα.ne_zero j (eq_zero_of_mem_closure_of_neg_mem hα hmem h)
    exact hn
  have hle : (⨆ (χ : X) (_ : deg χ = deg y + 2), W χ) ≤ W (y + α i) := iSup₂_le fun χ hχ => by
    rcases em (W χ = ⊥) with h | h
    · exact h ▸ bot_le
    · exact (hsimple χ h hχ ▸ le_rfl)
  rwa [gradingProj_of_mem W hW (hle hN), if_pos rfl]

end Lowest

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] 
  [Abelian C] [Linear k C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [∀ Y, Module.Finite k (F.obj Y)]
  {B : Type w} [CommRing B] [HopfAlgebra k B] [Algebra.FiniteType k B]
  [ConnectedSpace (PrimeSpectrum B)] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [DecidableEq X] {P : Pinning k B X} {ι : Type t} [Finite ι]
  {Y₀ : Type w} [AddCommGroup Y₀] {R : RootDatum ι X Y₀} {b : R.Base} [Fintype b.support]
  (hB : IsReductive k B) (hR : P.HasBasedRootDatum R b)
  (hsplit : ∀ {Y Z : C} (i : Y ⟶ Z) [Mono i], IsSplitMono i)
  (W : ∀ Y : C, X → Submodule k (F.obj Y)) (hW : ∀ Y, DirectSum.IsInternal (W Y))
  (hmap : ∀ (Y Z : C) (f : Y ⟶ Z) (a : X), ∀ v ∈ W Y a, (F.map f).hom v ∈ W Z a)
  (hμ : ∀ (Y Z : C) (a c : X), ∀ v ∈ W Y a, ∀ v' ∈ W Z c,
    tensorImage F Y Z v v' ∈ W (Y ⊗ Z) (a + c))
  (hone : unitVector F ∈ W (𝟙_ C) 0)
  (N : ∀ Y : C, F.obj Y →ₗ[k] F.obj Y)
  (hnat : ∀ (Y Z : C) (f : Y ⟶ Z) (v : F.obj Y), (F.map f).hom (N Y v) = N Z ((F.map f).hom v))
  (hN : ∀ (Y Z : C) (v : F.obj Y) (v' : F.obj Z), N (Y ⊗ Z) (tensorImage F Y Z v v') =
    tensorImage F Y Z (N Y v) v' + tensorImage F Y Z v (N Z v'))
  (deg : X →+ ℤ) (hdeg : ∀ i : b.support, deg (R.root i) = 2)
  (hNdeg : ∀ (Y : C) (a : X), ∀ v ∈ W Y a, N Y v ∈ ⨆ (c : X) (_ : deg c = deg a + 2), W Y c)
  (hlow : ∀ y : X, (∀ j : b.support, R.coroot' j y ≤ 0) → (∃ j : b.support, R.coroot' j y < 0) →
    ∃ (Y : C) (v : F.obj Y), v ∈ W Y y ∧ N Y v ≠ 0 ∧
      (∀ χ, W Y χ ≠ ⊥ → χ - y ∈ AddSubmonoid.closure (R.root '' b.support)) ∧
      ∀ (χ : X) (j : b.support), W Y χ ≠ ⊥ → W Y (χ - R.coroot' j χ • R.root j) ≠ ⊥)
  (hswap : ∀ A A' : C, ∃ s : A ⊗ A' ⟶ A' ⊗ A, Functor.LaxMonoidal.μ F A A' ≫ F.map s =
    (β_ (F.obj A) (F.obj A')).hom ≫ Functor.LaxMonoidal.μ F A' A)
  (hline : ∀ L : C, Module.finrank k (F.obj L) = 1 → ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))
  (IC : X → C) (hIC : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → Simple (IC μ))
  (hall : ∀ Z : C, Simple Z → ∃ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) ∧ Nonempty (Z ≅ IC μ))
  (htop : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → W (IC μ) μ ≠ ⊥)
  (hle : ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ χ, W (IC μ) χ ≠ ⊥ →
    μ - χ ∈ AddSubmonoid.closure (R.root '' b.support))

include hB hR hsplit hW hmap hμ hone hnat hN hdeg hNdeg hlow hIC hall htop hle hswap hline in
/-- The formal part of geometric Satake with its pinning: the symmetry, the equivalence with the
representations of the pinned group, and its uniqueness. -/
theorem exists_symmetric_pinned_equivalence :
    ∃ _ : SymmetricCategory C,
      (∀ A A' : C, Functor.LaxMonoidal.μ F A A' ≫ F.map (β_ A A').hom =
        (β_ (F.obj A) (F.obj A')).hom ≫ Functor.LaxMonoidal.μ F A' A) ∧
      (∃ (S : FDComod k B ⥤ C) (_ : S.Monoidal) (β : S ⋙ F ≅ FDComod.forgetModule),
        S.IsEquivalence ∧ (∃ _ : S.Additive, S.Linear k) ∧ β.hom.IsMonoidal ∧
        (∀ V V', Functor.LaxMonoidal.μ S V V' ≫ S.map (FDComod.flip V V') =
          (β_ (S.obj V) (S.obj V')).hom ≫ Functor.LaxMonoidal.μ S V' V) ∧
        (∀ (V : FDComod k B) (a : X) (x : F.obj (S.obj V)),
          x ∈ W (S.obj V) a ↔ overEquiv F β V x ∈ FDComod.weightSpace P.torus V a) ∧
        (∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V (N (S.obj V) x) =
          PointDerivation.differential V (∑ i : b.support, P.rootVector (R.root i))
            (overEquiv F β V x)) ∧
        ∀ μ, (∀ i : b.support, 0 ≤ R.coroot' i μ) → ∀ V : FDComod k B, Simple V →
          FDComod.weightSpace P.torus V μ ≠ ⊥ →
          (∀ χ, FDComod.weightSpace P.torus V χ ≠ ⊥ →
            μ - χ ∈ AddSubmonoid.closure (R.root '' b.support)) →
          Nonempty (S.obj V ≅ IC μ)) ∧
      ∀ (S S' : FDComod k B ⥤ C) [S.Monoidal] [S'.Monoidal] [S.IsEquivalence] [S'.IsEquivalence]
        (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal]
        (β' : S' ⋙ F ≅ FDComod.forgetModule) [β'.hom.IsMonoidal],
        (∀ (V : FDComod k B) (a : X), ∀ x ∈ W (S.obj V) a,
          overEquiv F β V x ∈ FDComod.weightSpace P.torus V a) →
        (∀ (V : FDComod k B) (a : X), ∀ x ∈ W (S'.obj V) a,
          overEquiv F β' V x ∈ FDComod.weightSpace P.torus V a) →
        (∀ (V : FDComod k B) (x : F.obj (S.obj V)), overEquiv F β V (N (S.obj V) x) =
          PointDerivation.differential V (∑ i : b.support, P.rootVector (R.root i))
            (overEquiv F β V x)) →
        (∀ (V : FDComod k B) (x : F.obj (S'.obj V)), overEquiv F β' V (N (S'.obj V) x) =
          PointDerivation.differential V (∑ i : b.support, P.rootVector (R.root i))
            (overEquiv F β' V x)) →
        ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧ Functor.whiskerRight θ.hom F ≫ β'.hom = β.hom := by
  classical
  obtain ⟨⟨hbr, hbrμ, -⟩, hsymm⟩ := existsUnique_symmetric_braiding F hswap
  let : SymmetricCategory C := { hbr with symmetry := hsymm hbr hbrμ }
  let : F.Braided := { braided := hbrμ }
  obtain ⟨hrig⟩ := nonempty_rightRigidCategory F hline
  let := hrig
  have hαl : LinearIndependent ℤ fun j : b.support => R.root j := b.linearIndepOn_root
  have hcl : LinearIndependent ℤ fun j : b.support => R.coroot' j :=
    b.linearIndepOn_coroot.linearIndependent.map' R.flip.toLinearMap
      (LinearMap.ker_eq_bot.2 R.flip.toPerfPair.injective)
  have hne : ∀ i : b.support, ∃ (Y : C) (a : X) (v : F.obj Y), v ∈ W Y a ∧
      gradingProj (W Y) (hW Y) (a + R.root i) (N Y v) ≠ 0 := fun i => by
    obtain ⟨x, hx, hx0⟩ := RootDatum.exists_pos_orthogonal _ hcl i
    have hy : ∀ j : b.support, j ≠ i → R.coroot' j (-x) = 0 := fun j hj => by
      rw [map_neg, neg_eq_zero]; exact hx0 j hj
    have hyi : R.coroot' i (-x) < 0 := by rw [map_neg]; exact neg_lt_zero.2 hx
    obtain ⟨Y, v, hv, hNv, habove, hrefl⟩ := hlow (-x) (fun j => by
      rcases eq_or_ne j i with rfl | hj
      · exact hyi.le
      · exact (hy j hj).le) ⟨i, hyi⟩
    rw [Set.image_eq_range] at habove
    exact ⟨Y, -x, v, hv, gradingProj_ne_zero_of_lowest (W Y) (hW Y) hαl
      (fun j => R.root_coroot_two j) deg hdeg (N Y) hy habove hrefl hNv
      (hNdeg Y (-x) v hv)⟩
  refine ⟨inferInstance, hbrμ, exists_representations_equivalence F hB hR hsplit W hW hmap hμ hone
    N hnat hN deg hdeg hNdeg hne IC hIC hall htop hle, ?_⟩
  intro S S' _ _ _ _ β _ β' _ hwt hwt' he he'
  exact existsUnique_representations_iso F hB hR W hW hmap hμ hone N hnat hN β β' hwt hwt' he he'

end SatakePackage.SatakeCategory
