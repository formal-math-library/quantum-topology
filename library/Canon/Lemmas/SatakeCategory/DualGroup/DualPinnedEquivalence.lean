/-
The equivalence with the representations of the dual group from the geometry of the orbits.
-/
import Canon.Lemmas.SatakeCategory.DualGroup.ClosureWeights
import Canon.Lemmas.SatakeCategory.DualGroup.PinnedEquivalence

/-!
# The dual pinned group from the weights of the intermediate extensions

Let `(Spec Hd, Pd)` be dual to the pinned group `(Spec H, P)`. For a semisimple monoidal category
with a functor to vector spaces graded by cocharacters it suffices to know: the objects `IC μ`,
one for each dominant `μ`, are the simple ones, the weights of `IC μ` are the translations in the
closure of the orbit of `t^μ`, and the operator of degree two does not kill every vector of an
antidominant weight of the orbit unless that weight is orthogonal to all roots. The category is
then that of the representations of the dual group, weights and operator matching the torus and
the sum of the pinning vectors.

## Main results

* `SatakeCategory.exists_dualPinned_equivalence`: the equivalence, the symmetry, the uniqueness.
-/

noncomputable section

open CategoryTheory MonoidalCategory Limits RootPairing HopfAlgebra AlgebraicGeometry
open CategoryTheory.FibreFunctor

universe w v u

namespace HopfAlgebra.BorelTorus

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {H : Type w} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type w} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) {ι : Type w}
  {R : RootDatum ι X (Module.Dual ℤ X)} {b : R.Base}

/-- Dominance, the order and the degree of cocharacters in a based root datum of the group. -/
theorem cocharacter_data (hH : IsReductive k H) (hev : ∀ x l, R.toLinearMap x l = l x)
    (hR : P.HasBasedRootDatum R b) :
    (∀ i : b.support, P.IsCoroot (R.root i) (R.coroot i).toAddMonoidHom ∧
      (R.coroot i).toAddMonoidHom P.twoRho = 2) ∧
    (∀ l : Module.Dual ℤ X,
      P.IsDominant l.toAddMonoidHom ↔ ∀ i : b.support, 0 ≤ l (R.root i)) ∧
    ∀ l m : Module.Dual ℤ X, P.DominanceLE l.toAddMonoidHom m.toAddMonoidHom →
      m - l ∈ AddSubmonoid.closure (R.coroot '' b.support) := by
  have := hH.1
  obtain ⟨ι₁, _, D, b₁, F, -, -, -, _, hev₁, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  have hco : ∀ i : ι, P.IsCoroot (R.root i) (R.coroot i).toAddMonoidHom := fun i => by
    have h := hR.isCoroot i
    rwa [show (R.toLinearMap.flip (R.coroot i)).toAddMonoidHom = (R.coroot i).toAddMonoidHom from
      AddMonoidHom.ext fun x => hev x _] at h
  have hsupp : R.root '' b.support = D.P.root '' b₁.support :=
    hR.image_support.trans hbrd.image_support.symm
  have hmatch : ∀ j ∈ b₁.support, ∃ i ∈ b.support,
      (R.coroot i).toAddMonoidHom = D.P.coroot j := fun j hj => by
    obtain ⟨i, hi, he⟩ := hsupp.ge (Set.mem_image_of_mem _ hj)
    exact ⟨i, hi, (hco i).unique P (he ▸ isCoroot_coroot hev₁ hbrd j)⟩
  refine ⟨fun i => ⟨hco i, ?_⟩, fun l => ?_, fun l m h => ?_⟩
  · obtain ⟨j, hj, he⟩ := hsupp.le (Set.mem_image_of_mem _ i.2)
    rw [(hco i).unique P (he ▸ isCoroot_coroot hev₁ hbrd j)]
    exact coroot_twoRho hev₁ hpos hj
  · rw [isDominant_iff hev₁ hpos]
    refine ⟨fun h i => ?_, fun h j hj => ?_⟩
    · obtain ⟨j, hj, he⟩ := hsupp.le (Set.mem_image_of_mem _ i.2)
      have hl := h j hj
      rw [RootPairing.root', hev₁, he] at hl
      exact hl
    · obtain ⟨i, hi, he⟩ := hsupp.ge (Set.mem_image_of_mem _ hj)
      rw [RootPairing.root', hev₁, ← he]
      exact h ⟨i, hi⟩
  · have h' := (dominanceLE_iff hev₁ hbrd hpos).1 h
    have hle : b₁.corootCone ≤ (AddSubmonoid.closure (R.coroot '' b.support)).map
        (addMonoidHomLequivInt ℤ).symm.toAddEquiv.toAddMonoidHom := by
      refine AddSubmonoid.closure_le.2 ?_
      rintro _ ⟨j, hj, rfl⟩
      obtain ⟨i, hi, he⟩ := hmatch j hj
      exact ⟨R.coroot i, AddSubmonoid.subset_closure (Set.mem_image_of_mem _ hi), he⟩
    obtain ⟨x, hx, he⟩ := hle h'
    have hx' : m - l = x := LinearMap.ext fun z => (DFunLike.congr_fun he z).symm
    exact hx' ▸ hx

end HopfAlgebra.BorelTorus

namespace SatakeCategory

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type w} [Field k] [CharZero k] [IsAlgClosed k]
  {H : Type w} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  {Hd : Type w} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {X : Type w} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {Pd : Pinning k Hd (Module.Dual ℤ X)}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Abelian C] [Linear k C]
  (F : C ⥤ ModuleCat.{w} k) [F.Monoidal] [F.Additive] [F.Linear k] [F.Faithful]
  [PreservesFiniteLimits F] [PreservesFiniteColimits F] [∀ Y, Module.Finite k (F.obj Y)]

/-- The formal part of geometric Satake with its pinning, for the dual pinned group: from the
translations in the orbit closures, the symmetry, an equivalence with the representations of the
dual group compatible with weights, operator and highest weights, and its uniqueness. -/
theorem exists_dualPinned_equivalence (hH : IsReductive k H) (hHd : IsReductive k Hd)
    (hdual : P.IsDual Pd)
    (hclosure : letI := zariskiTopologyPoints (loopQuotient k H)
      ∀ m, P.IsDominant m → closure (P.arcOrbit m) =
        ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n)
    (hsplit : ∀ {Y Z : C} (i : Y ⟶ Z) [Mono i], IsSplitMono i)
    (hswap : ∀ A A' : C, ∃ s : A ⊗ A' ⟶ A' ⊗ A, Functor.LaxMonoidal.μ F A A' ≫ F.map s =
      (β_ (F.obj A) (F.obj A')).hom ≫ Functor.LaxMonoidal.μ F A' A)
    (hline : ∀ L : C, Module.finrank k (F.obj L) = 1 → ∃ L' : C, Nonempty (L ⊗ L' ≅ 𝟙_ C))
    (W : ∀ Y : C, Module.Dual ℤ X → Submodule k (F.obj Y))
    (hW : letI := Classical.decEq (Module.Dual ℤ X); ∀ Y, DirectSum.IsInternal (W Y))
    (hmap : ∀ (Y Z : C) (f : Y ⟶ Z) (a : Module.Dual ℤ X), ∀ v ∈ W Y a, (F.map f).hom v ∈ W Z a)
    (hμ : ∀ (Y Z : C) (a c : Module.Dual ℤ X), ∀ v ∈ W Y a, ∀ v' ∈ W Z c,
      tensorImage F Y Z v v' ∈ W (Y ⊗ Z) (a + c))
    (hone : unitVector F ∈ W (𝟙_ C) 0)
    (N : ∀ Y : C, F.obj Y →ₗ[k] F.obj Y)
    (hnat : ∀ (Y Z : C) (f : Y ⟶ Z) (v : F.obj Y), (F.map f).hom (N Y v) = N Z ((F.map f).hom v))
    (hN : ∀ (Y Z : C) (v : F.obj Y) (v' : F.obj Z), N (Y ⊗ Z) (tensorImage F Y Z v v') =
      tensorImage F Y Z (N Y v) v' + tensorImage F Y Z v (N Z v'))
    (hNdeg : ∀ (Y : C) (a : Module.Dual ℤ X), ∀ v ∈ W Y a,
      N Y v ∈ ⨆ (c : Module.Dual ℤ X) (_ : c P.twoRho = a P.twoRho + 2), W Y c)
    (IC : Module.Dual ℤ X → C)
    (hIC : ∀ μ : Module.Dual ℤ X, P.IsDominant μ.toAddMonoidHom → Simple (IC μ))
    (hall : ∀ Z : C, Simple Z →
      ∃ μ : Module.Dual ℤ X, P.IsDominant μ.toAddMonoidHom ∧ Nonempty (Z ≅ IC μ))
    (hsupp : letI := zariskiTopologyPoints (loopQuotient k H)
      ∀ μ χ : Module.Dual ℤ X, P.IsDominant μ.toAddMonoidHom → (W (IC μ) χ ≠ ⊥ ↔
        P.grassmannianPoint χ.toAddMonoidHom ∈ closure (P.arcOrbit μ.toAddMonoidHom)))
    (hc : ∀ μ y : Module.Dual ℤ X, P.IsDominant μ.toAddMonoidHom →
      P.IsDominant (-y).toAddMonoidHom →
      P.grassmannianPoint y.toAddMonoidHom ∈ P.arcOrbit μ.toAddMonoidHom →
      (∃ α ∈ P.simpleRoots, y α < 0) → ∃ v ∈ W (IC μ) y, N (IC μ) v ≠ 0) :
    ∃ (ι : Type w) (R : RootDatum ι X (Module.Dual ℤ X)) (b : R.Base) (_ : Fintype b.support)
      (_ : SymmetricCategory C),
      P.HasBasedRootDatum R b ∧
      (∀ A A' : C, Functor.LaxMonoidal.μ F A A' ≫ F.map (β_ A A').hom =
        (β_ (F.obj A) (F.obj A')).hom ≫ Functor.LaxMonoidal.μ F A' A) ∧
      (∃ (S : FDComod k Hd ⥤ C) (_ : S.Monoidal) (β : S ⋙ F ≅ FDComod.forgetModule),
        S.IsEquivalence ∧ (∃ _ : S.Additive, S.Linear k) ∧ β.hom.IsMonoidal ∧
        (∀ V V', Functor.LaxMonoidal.μ S V V' ≫ S.map (FDComod.flip V V') =
          (β_ (S.obj V) (S.obj V')).hom ≫ Functor.LaxMonoidal.μ S V' V) ∧
        (∀ (V : FDComod k Hd) (a : Module.Dual ℤ X) (x : F.obj (S.obj V)),
          x ∈ W (S.obj V) a ↔ overEquiv F β V x ∈ FDComod.weightSpace Pd.torus V a) ∧
        (∀ (V : FDComod k Hd) (x : F.obj (S.obj V)), overEquiv F β V (N (S.obj V) x) =
          PointDerivation.differential V (∑ i : b.support, Pd.rootVector (R.coroot i))
            (overEquiv F β V x)) ∧
        ∀ μ : Module.Dual ℤ X, P.IsDominant μ.toAddMonoidHom → ∀ V : FDComod k Hd, Simple V →
          FDComod.weightSpace Pd.torus V μ ≠ ⊥ →
          (∀ χ, FDComod.weightSpace Pd.torus V χ ≠ ⊥ →
            μ - χ ∈ AddSubmonoid.closure (R.coroot '' b.support)) →
          Nonempty (S.obj V ≅ IC μ)) ∧
      ∀ (S S' : FDComod k Hd ⥤ C) [S.Monoidal] [S'.Monoidal] [S.IsEquivalence] [S'.IsEquivalence]
        (β : S ⋙ F ≅ FDComod.forgetModule) [β.hom.IsMonoidal]
        (β' : S' ⋙ F ≅ FDComod.forgetModule) [β'.hom.IsMonoidal],
        (∀ (V : FDComod k Hd) (a : Module.Dual ℤ X), ∀ x ∈ W (S.obj V) a,
          overEquiv F β V x ∈ FDComod.weightSpace Pd.torus V a) →
        (∀ (V : FDComod k Hd) (a : Module.Dual ℤ X), ∀ x ∈ W (S'.obj V) a,
          overEquiv F β' V x ∈ FDComod.weightSpace Pd.torus V a) →
        (∀ (V : FDComod k Hd) (x : F.obj (S.obj V)), overEquiv F β V (N (S.obj V) x) =
          PointDerivation.differential V (∑ i : b.support, Pd.rootVector (R.coroot i))
            (overEquiv F β V x)) →
        (∀ (V : FDComod k Hd) (x : F.obj (S'.obj V)), overEquiv F β' V (N (S'.obj V) x) =
          PointDerivation.differential V (∑ i : b.support, Pd.rootVector (R.coroot i))
            (overEquiv F β' V x)) →
        ∃! θ : S ≅ S', θ.hom.IsMonoidal ∧ Functor.whiskerRight θ.hom F ≫ β'.hom = β.hom := by
  classical
  let := zariskiTopologyPoints (loopQuotient k H)
  obtain ⟨ι, _, R, b, hev, hR, hRd⟩ := hdual
  obtain ⟨hco, hdom, hcone⟩ := P.toBorelTorus.cocharacter_data hH hev hR
  have hpair : ∀ (i : b.support) (χ : Module.Dual ℤ X), R.flip.coroot' i χ = χ (R.root i) :=
    fun i χ => hev (R.root i) χ
  have hdom' : ∀ μ : Module.Dual ℤ X, (∀ i : b.support, 0 ≤ R.flip.coroot' i μ) ↔
      P.IsDominant μ.toAddMonoidHom := fun μ => by
    rw [hdom]
    exact forall_congr' fun i => by rw [hpair]
  have hbelow : ∀ μ, P.IsDominant μ.toAddMonoidHom → ∀ χ, W (IC μ) χ ≠ ⊥ →
      μ - χ ∈ AddSubmonoid.closure (R.coroot '' b.support) := fun μ hμ' χ h =>
    hcone _ _ ((P.translations_of_closure hH hclosure hμ').2 _ ((hsupp μ χ hμ').1 h)).1
  obtain ⟨inst, hbr, hS, huniq⟩ := exists_symmetric_pinned_equivalence F hHd
    (show Pd.HasBasedRootDatum R.flip b.flip from hRd) hsplit W hW hmap hμ hone N hnat hN
    ((Module.Dual.eval ℤ X P.twoRho).toAddMonoidHom) (fun i => (hco i).2) hNdeg
    (fun y hy hyneg => by
      have hy' : P.IsDominant (-y).toAddMonoidHom :=
        (hdom' _).1 fun i => by rw [map_neg, Left.nonneg_neg_iff]; exact hy i
      obtain ⟨μ', hμ', hyμ, habove⟩ := P.exists_dominant_above hH hclosure
        (y := y.toAddMonoidHom) (show P.IsDominant (-y.toAddMonoidHom) from hy')
      let μ : Module.Dual ℤ X := μ'.toIntLinearMap
      have hμe : μ.toAddMonoidHom = μ' := AddMonoidHom.ext fun _ => rfl
      rw [← hμe] at hμ' hyμ habove
      obtain ⟨j, hj⟩ := hyneg
      obtain ⟨v, hv, hne⟩ := hc μ y hμ' hy' hyμ ⟨R.root j,
        hR.image_support ▸ Set.mem_image_of_mem _ j.2, lt_of_eq_of_lt (hpair j y).symm hj⟩
      refine ⟨IC μ, v, hv, hne,
        fun χ h => hcone _ _ (habove _ ((hsupp μ χ hμ').1 h)), fun χ i h => ?_⟩
      refine (hsupp μ _ hμ').2 ?_
      have hs := ((P.translations_of_closure hH hclosure hμ').2 _ ((hsupp μ χ hμ').1 h)).2
        (R.root i) (hR.image_support ▸ Set.mem_image_of_mem _ i.2) _ (hco i).1
      have hg : (χ - R.flip.coroot' i χ • R.flip.root i).toAddMonoidHom =
          χ.toAddMonoidHom - χ.toAddMonoidHom (R.root i) • (R.coroot i).toAddMonoidHom :=
        AddMonoidHom.ext fun x => congrArg (fun c : ℤ => χ x - c • R.coroot i x) (hpair i χ)
      exact hg ▸ hs)
    hswap hline IC (fun μ h => hIC μ ((hdom' μ).1 h))
    (fun Z hZ => (hall Z hZ).imp fun μ h => ⟨(hdom' μ).2 h.1, h.2⟩)
    (fun μ h => (hsupp μ μ ((hdom' μ).1 h)).2
      (P.translations_of_closure hH hclosure ((hdom' μ).1 h)).1)
    (fun μ h => hbelow μ ((hdom' μ).1 h))
  obtain ⟨S, hS₁, β, h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := hS
  exact ⟨ι, R, b, inferInstance, inst, hR, hbr, ⟨S, hS₁, β, h₁, h₂, h₃, h₄, h₅, h₆,
    fun μ hμ' => h₇ μ ((hdom' μ).2 hμ')⟩, huniq⟩

end SatakeCategory
