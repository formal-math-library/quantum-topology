/-
Relative singular homology of a totally disconnected space modulo the complement of a point.
-/
import Canon.AlgebraicTopology.Manifold.PoincareDuality
import Canon.Lemmas.SingularHomology.NormalizedChainValues
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The local homology of a totally disconnected space

Every singular simplex of a totally disconnected space `X` is constant, so that the normalized
singular chain complex `TopCat.normalizedSingularChains` of `X` vanishes in every degree
other than `0`, and in degree `0` it is free on the points of `X`.  The quotient by the chains
of the complement of a point `x₀` is the ring of coefficients in degree `0`: the relative
singular homology `H_n(X, X - x₀; R)` of `TopCat.relativeSingularHomologyFunctor` is `R` for
`n = 0` and zero otherwise.

## Main definitions

* `TopCat.pointChainHom`: the chain of a point, as a map from the ring of coefficients.
* `TopCat.pointCoefficientChainMap`: the coefficient of a point in a chain of a totally
  disconnected space, as a chain map.
* `TopCat.relativeSingularHomologyZeroIsoOfTotallyDisconnectedSpace`: `H_0(X, X - x₀; R) ≅ R`.

## Main results

* `TopCat.isZero_relativeSingularHomologyFunctor_obj_pair_compl_singleton`:
  `H_n(X, X - x₀; R) = 0` for `n ≠ 0`.
* `TopCat.nonempty_iso_and_forall_isZero_relativeSingularHomology_of_totallyDisconnectedSpace`:
  both facts for a totally disconnected subspace of a space.
-/

universe u

open CategoryTheory Limits

namespace TopCat

variable (R : Type u) [CommRing R] (X : TopCat.{u})

section Simplices

open Simplicial

/-- A singular simplex of a totally disconnected space is constant. -/
theorem toSSetObjEquiv_apply_eq_of_totallyDisconnectedSpace [TotallyDisconnectedSpace X] {n : ℕ}
    (x : (toSSet.obj X) _⦋n⦌) (z z' : stdSimplex ℝ (Fin (n + 1))) :
    X.toSSetObjEquiv _ x z = X.toSSetObjEquiv _ x z' := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  exact (isPreconnected_range (X.toSSetObjEquiv _ x).continuous).subsingleton ⟨z, rfl⟩ ⟨z', rfl⟩

/-- The normalized singular chains of a totally disconnected space vanish in every positive
degree: every simplex of positive dimension is constant, hence degenerate. -/
theorem isZero_normalizedSingularChainComplex_X_succ_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] (n : ℕ) :
    IsZero ((normalizedSingularChains R X).X ((n + 1 : ℕ) : ℤ)) := by
  refine IsZero.of_iso ?_ (((toSSet.obj X).normalizedChainComplex
    (ModuleCat.of R R)).extendXIso ComplexShape.embeddingDownNatToInt (i := n + 1) rfl)
  rw [IsZero.iff_id_eq_zero]
  refine SSet.normalizedChainComplex_hom_ext _ fun x hx ↦ ?_
  exfalso
  have hd := SSet.σ_mem_degenerate (X := toSSet.obj X) 0 ((toSSet.obj X).δ 0 x)
  have hx' : (toSSet.obj X).σ 0 ((toSSet.obj X).δ 0 x) = x := by
    refine (toSSetObjEquiv _ _).injective (ContinuousMap.ext fun z ↦ ?_)
    rw [toSSetObjEquiv_σ_apply, toSSetObjEquiv_δ_apply]
    exact toSSetObjEquiv_apply_eq_of_totallyDisconnectedSpace X x _ _
  rw [hx'] at hd
  exact (SSet.mem_degenerate_iff_notMem_nonDegenerate _ _).1 hd hx

/-- The normalized singular chains of a totally disconnected space vanish in every degree other
than `0`. -/
theorem isZero_normalizedSingularChainComplex_X_of_ne_zero_of_totallyDisconnectedSpace
    [TotallyDisconnectedSpace X] {i : ℤ} (hi : i ≠ 0) :
    IsZero ((normalizedSingularChains R X).X i) := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact isZero_normalizedSingularChainComplex_X_of_neg R X h
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le h.le
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    exact isZero_normalizedSingularChainComplex_X_succ_of_totallyDisconnectedSpace R X k

end Simplices

section Points

/-- The normalized singular `0`-chains of `X` are the `0`-chains of the normalized chain complex
of the singular simplicial set of `X`. -/
noncomputable def normalizedSingularChainComplexXZeroIsoX :
    (normalizedSingularChains R X).X 0 ≅
      ((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).X 0 :=
  ((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
    ComplexShape.embeddingDownNatToInt (i := 0) rfl

/-- The chain of a point `p` of `X`, as a map from the ring of coefficients to the normalized
singular `0`-chains of `X`. -/
noncomputable def pointChainHom (p : X) :
    ModuleCat.of R R ⟶ (normalizedSingularChains R X).X 0 :=
  (toSSet.obj X).ιNormalizedChainComplex (toSSetObj₀Equiv.symm p) ≫
    (normalizedSingularChainComplexXZeroIsoX R X).inv

variable {R X}

/-- Two maps out of the normalized singular `0`-chains agree when they agree on the chains of
the points. -/
theorem normalizedSingularChainComplex_X_zero_hom_ext {T : ModuleCat.{u} R}
    {f g : (normalizedSingularChains R X).X 0 ⟶ T}
    (h : ∀ p : X, pointChainHom R X p ≫ f = pointChainHom R X p ≫ g) : f = g := by
  rw [← cancel_epi (normalizedSingularChainComplexXZeroIsoX R X).inv]
  refine SSet.normalizedChainComplex_hom_ext _ fun x _ ↦ ?_
  have hp := h (toSSetObj₀Equiv x)
  rw [pointChainHom, Equiv.symm_apply_apply, Category.assoc, Category.assoc] at hp
  exact hp

/-- The map out of the normalized singular `0`-chains with prescribed values on the chains of
the points. -/
noncomputable def descPointChain {T : ModuleCat.{u} R} (c : X → (ModuleCat.of R R ⟶ T)) :
    (normalizedSingularChains R X).X 0 ⟶ T :=
  (normalizedSingularChainComplexXZeroIsoX R X).hom ≫
    Cofan.IsColimit.desc ((toSSet.obj X).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) 0)
      (fun x ↦ c (toSSetObj₀Equiv x.1))

/-- The map with prescribed values on the chains of the points has these values. -/
theorem pointChainHom_descPointChain {T : ModuleCat.{u} R} (c : X → (ModuleCat.of R R ⟶ T))
    (p : X) : pointChainHom R X p ≫ descPointChain c = c p := by
  rw [pointChainHom, descPointChain, Category.assoc, Iso.inv_hom_id_assoc]
  have h := Cofan.IsColimit.fac
    ((toSSet.obj X).isColimitCofanNormalizedChainComplex (ModuleCat.of R R) 0)
    (fun x ↦ c (toSSetObj₀Equiv x.1))
    ⟨toSSetObj₀Equiv.symm p, by rw [SSet.nondegenerate_zero]; trivial⟩
  rw [Equiv.apply_symm_apply] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- The chain map of a continuous map `f` sends the chain of a point `q` to the chain of
`f q`. -/
theorem pointChainHom_comp_map_f {Y : TopCat.{u}} (f : Y ⟶ X) (q : Y) :
    pointChainHom R Y q ≫ ((normalizedSingularChainFunctor R).map f).f 0 =
      pointChainHom R X (f q) := by
  have key : (toSSet.obj Y).ιNormalizedChainComplex (R := ModuleCat.of R R)
        (toSSetObj₀Equiv.symm q) ≫
      (((toSSet.obj Y).normalizedChainComplex (ModuleCat.of R R)).extendXIso
        ComplexShape.embeddingDownNatToInt (i := 0) rfl).inv ≫
      (HomologicalComplex.extendMap
        (SSet.normalizedChainComplexMap (toSSet.map f) (ModuleCat.of R R))
        ComplexShape.embeddingDownNatToInt).f 0 =
      (toSSet.obj X).ιNormalizedChainComplex ((toSSet.map f).app _ (toSSetObj₀Equiv.symm q)) ≫
        (((toSSet.obj X).normalizedChainComplex (ModuleCat.of R R)).extendXIso
          ComplexShape.embeddingDownNatToInt (i := 0) rfl).inv := by
    rw [HomologicalComplex.extendMap_f
      (SSet.normalizedChainComplexMap (toSSet.map f) (ModuleCat.of R R))
      ComplexShape.embeddingDownNatToInt (i := 0) (i' := (0 : ℤ)) rfl, Iso.inv_hom_id_assoc,
      SSet.ι_normalizedChainComplexMap_f_assoc]
  rw [pointChainHom, Category.assoc]
  exact key

variable (R X)

/-- The chain map `C_*(A; R) → C_*(X; R)` of the inclusion of a subspace `A` of `X`. -/
noncomputable def subspaceChainMap (A : Set X) :
    normalizedSingularChains R (of A) ⟶ normalizedSingularChains R X :=
  (normalizedSingularChainFunctor R).map (pair X A).hom

variable {R X} in
/-- The chain map of the inclusion of a subspace sends the chain of a point to the chain of the
same point. -/
theorem pointChainHom_comp_subspaceChainMap_f (A : Set X) (q : A) :
    pointChainHom R (of A) q ≫ (subspaceChainMap R X A).f 0 = pointChainHom R X q.1 :=
  pointChainHom_comp_map_f (pair X A).hom q

end Points

section Quotient

variable [TotallyDisconnectedSpace X] (x₀ : X)

open Classical in
/-- The coefficient of the point `x₀` in a normalized singular chain of a totally disconnected
space `X`, as a chain map to the ring of coefficients in degree `0`. -/
noncomputable def pointCoefficientChainMap :
    normalizedSingularChains R X ⟶
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R R) :=
  HomologicalComplex.mkHomToSingle
    (descPointChain fun p ↦ if p = x₀ then 𝟙 (ModuleCat.of R R) else 0)
    (fun i hi ↦ (isZero_normalizedSingularChainComplex_X_of_ne_zero_of_totallyDisconnectedSpace
      R X (i := i) (by
        have h : (0 : ℤ) + 1 = i := hi
        omega)).eq_of_src _ _)

/-- The chain of the point `x₀` has coefficient `1` at `x₀`. -/
theorem pointChainHom_comp_pointCoefficientChainMap_f_self :
    pointChainHom R X x₀ ≫ (pointCoefficientChainMap R X x₀).f 0 =
      (HomologicalComplex.singleObjXSelf (ComplexShape.down ℤ) 0 (ModuleCat.of R R)).inv := by
  rw [pointCoefficientChainMap, HomologicalComplex.mkHomToSingle_f, ← Category.assoc,
    pointChainHom_descPointChain, if_pos rfl, Category.id_comp]

/-- The chain of a point other than `x₀` has coefficient `0` at `x₀`. -/
theorem pointChainHom_comp_pointCoefficientChainMap_f_of_ne {p : X} (hp : p ≠ x₀) :
    pointChainHom R X p ≫ (pointCoefficientChainMap R X x₀).f 0 = 0 := by
  rw [pointCoefficientChainMap, HomologicalComplex.mkHomToSingle_f, ← Category.assoc,
    pointChainHom_descPointChain, if_neg hp, zero_comp]

/-- The chains of the complement of `x₀` have coefficient `0` at `x₀`. -/
theorem subspaceChainMap_comp_pointCoefficientChainMap :
    subspaceChainMap R X {x₀}ᶜ ≫ pointCoefficientChainMap R X x₀ = 0 := by
  refine HomologicalComplex.to_single_hom_ext ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.zero_f]
  refine normalizedSingularChainComplex_X_zero_hom_ext fun q ↦ ?_
  rw [← Category.assoc, pointChainHom_comp_subspaceChainMap_f, comp_zero]
  exact pointChainHom_comp_pointCoefficientChainMap_f_of_ne R X x₀ q.2

/-- The coefficient of `x₀` exhibits the ring of coefficients in degree `0` as the quotient of
the normalized singular chains of a totally disconnected space `X` by the chains of the
complement of `x₀`. -/
noncomputable def isColimitPointCoefficientChainMap :
    IsColimit (CokernelCofork.ofπ (pointCoefficientChainMap R X x₀)
      (subspaceChainMap_comp_pointCoefficientChainMap R X x₀)) :=
  CokernelCofork.IsColimit.ofπ _ _
    (fun {T} g _ ↦ HomologicalComplex.mkHomFromSingle (pointChainHom R X x₀ ≫ g.f 0)
      (fun k hk ↦ by
        have hd : (normalizedSingularChains R X).d 0 k = 0 :=
          (isZero_normalizedSingularChainComplex_X_of_ne_zero_of_totallyDisconnectedSpace
            R X (i := k) (by
              have h : k + 1 = (0 : ℤ) := hk
              omega)).eq_of_tgt _ _
        rw [Category.assoc, g.comm 0 k, hd, zero_comp, comp_zero]))
    (fun {T} g hg ↦ by
      ext i : 1
      by_cases hi : i = 0
      · subst hi
        rw [HomologicalComplex.comp_f, HomologicalComplex.mkHomFromSingle_f]
        refine normalizedSingularChainComplex_X_zero_hom_ext fun p ↦ ?_
        by_cases hp : p = x₀
        · subst hp
          rw [← Category.assoc, pointChainHom_comp_pointCoefficientChainMap_f_self,
            Iso.inv_hom_id_assoc]
        · rw [← Category.assoc, pointChainHom_comp_pointCoefficientChainMap_f_of_ne R X x₀ hp,
            zero_comp]
          have h := pointChainHom_comp_subspaceChainMap_f (R := R) ({x₀}ᶜ : Set X) ⟨p, hp⟩
          rw [← h, Category.assoc, ← HomologicalComplex.comp_f, hg, HomologicalComplex.zero_f,
            comp_zero]
      · exact (isZero_normalizedSingularChainComplex_X_of_ne_zero_of_totallyDisconnectedSpace
          R X hi).eq_of_src _ _)
    (fun {T} g _ m hm ↦ by
      refine HomologicalComplex.from_single_hom_ext ?_
      rw [HomologicalComplex.mkHomFromSingle_f, ← hm, HomologicalComplex.comp_f,
        ← Category.assoc (pointChainHom R X x₀),
        pointChainHom_comp_pointCoefficientChainMap_f_self, Iso.hom_inv_id_assoc])

/-- The normalized singular chains of a totally disconnected space `X` modulo the chains of the
complement of a point are the ring of coefficients in degree `0`. -/
noncomputable def cokernelSubspaceChainMapComplSingletonIso :
    cokernel (subspaceChainMap R X {x₀}ᶜ) ≅
      (HomologicalComplex.single (ModuleCat.{u} R) (ComplexShape.down ℤ) 0).obj
        (ModuleCat.of R R) :=
  (colimit.isColimit _).coconePointUniqueUpToIso (isColimitPointCoefficientChainMap R X x₀)

/-- The homology of a totally disconnected space `X` relative to the complement of a point
vanishes in every degree other than `0`. -/
theorem isZero_relativeSingularHomologyFunctor_obj_pair_compl_singleton {n : ℤ} (hn : n ≠ 0) :
    IsZero ((relativeSingularHomologyFunctor R n).obj (pair X {x₀}ᶜ)) := by
  have h : IsZero ((cokernel (subspaceChainMap R X {x₀}ᶜ)).homology n) :=
    (ShortComplex.isZero_homology_of_isZero_X₂ _
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.down ℤ) 0 (ModuleCat.of R R) n
        hn)).of_iso ((HomologicalComplex.homologyFunctor _ _ n).mapIso
          (cokernelSubspaceChainMapComplSingletonIso R X x₀))
  exact h

/-- The homology in degree `0` of a totally disconnected space `X` relative to the complement
of a point is the ring of coefficients. -/
noncomputable def relativeSingularHomologyZeroIsoOfTotallyDisconnectedSpace :
    (relativeSingularHomologyFunctor R 0).obj (pair X {x₀}ᶜ) ≅ ModuleCat.of R R :=
  (HomologicalComplex.homologyFunctor _ _ 0).mapIso
      (cokernelSubspaceChainMapComplSingletonIso R X x₀) ≪≫
    HomologicalComplex.singleObjHomologySelfIso (ComplexShape.down ℤ) 0 (ModuleCat.of R R)

end Quotient

section Subspace

/-- A totally disconnected subspace `s` of a space `E` has the local homology of a `0`-manifold at
each of its points `x`: `H_0(s, s - x; R) ≅ R` and `H_i(s, s - x; R) = 0` for `i ≠ 0`. -/
theorem nonempty_iso_and_forall_isZero_relativeSingularHomology_of_totallyDisconnectedSpace
    {E : Type u} [TopologicalSpace E] (s : Set E) [TotallyDisconnectedSpace s] {x : E}
    (hx : x ∈ s) :
    Nonempty ((relativeSingularHomologyFunctor R ((0 : ℕ) : ℤ)).obj
        (pair (of s) {p : s | (p : E) ≠ x}) ≅ ModuleCat.of R R) ∧
      ∀ i : ℕ, i ≠ 0 → IsZero ((relativeSingularHomologyFunctor R (i : ℤ)).obj
        (pair (of s) {p : s | (p : E) ≠ x})) := by
  have hA : {p : s | (p : E) ≠ x} = ({⟨x, hx⟩} : Set s)ᶜ := by
    ext p
    exact not_congr (Subtype.ext_iff (a1 := p) (a2 := ⟨x, hx⟩)).symm
  rw [hA]
  exact ⟨⟨relativeSingularHomologyZeroIsoOfTotallyDisconnectedSpace R (of s) _⟩, fun i hi =>
    isZero_relativeSingularHomologyFunctor_obj_pair_compl_singleton R (of s) _
      (Nat.cast_ne_zero.2 hi)⟩

end Subspace

end TopCat
