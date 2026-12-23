/-
Replacing one of the two sets of an open cover of a homology 3-sphere: if the first homology
stays zero, the new space is a homology 3-sphere again.
-/
import Canon.AlgebraicTopology.HomologySphere
import Canon.Lemmas.SingularHomology.SphereHomology
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Substituting one piece of a cover of a homology 3-sphere

Let `Y` be the union of the interiors of `U'` and `V'`, let `X` be the union of the interiors of
`U` and `V`, and let `f : U ≃ₜ U'` carry `U ∩ V` onto `U' ∩ V'`.  So `X` is `Y` with the piece
`V'` taken out and `V` put in.  Suppose that `U'` has no homology from degree three on, that `V`
and `V'` have none from degree two on and the same finitely generated first homology, and that
`Y` is a homology `3`-sphere.  Comparing the two Mayer–Vietoris sequences, `X` is a homology
`3`-sphere as soon as it is path-connected with `H₁(X) = 0`:

* in degree two, `H₁(U ∩ V) → H₁(U) ⊕ H₁(V)` is a surjection between isomorphic finitely
  generated modules, hence injective, and `H₂(U ∩ V) → H₂(U)` is surjective as for `Y`;
* in degree three, both top groups are the kernel of `H₂(U ∩ V) → H₂(U)`;
* above, `H_n(U ∩ V) = 0` for `n ≥ 3`.

This is the situation of a surgery on a link: `U` is the link complement and `V` consists of the
new solid tori.

## Main result

* `AlgebraicTopology.HasHomologyOfSphere.of_cover_substitution`.
-/

universe v

open CategoryTheory CategoryTheory.Limits Set SingularHomology

namespace AlgebraicTopology

variable (R : Type v) [CommRing R]

section OneSpace

variable {X : Type} [TopologicalSpace X]

/-- The map on singular homology with coefficients in `R` induced by an inclusion of subsets. -/
private noncomputable abbrev inclMap (n : ℕ) {P Q : Set X} (h : P ⊆ Q) :
    singularHomology R n P ⟶ singularHomology R n Q :=
  ((singularHomologyFunctor (ModuleCat.{v} R) n).obj (ModuleCat.of R (ULift.{0} R))).map
    (subspaceInclusion h)

/-- The map `H_n(U ∩ V) → H_n(U) ⊕ H_n(V)` of the Mayer–Vietoris sequence. -/
private noncomputable abbrev liftMap (n : ℕ) (U V : Set X) :
    singularHomology R n ↥(U ∩ V) ⟶ singularHomology R n U ⊞ singularHomology R n V :=
  biprod.lift (inclMap R n inter_subset_left) (inclMap R n inter_subset_right)

variable {U V : Set X}

/-- If `H_(n+1)(X) = 0`, then `H_n(U ∩ V)` embeds into `H_n(U) ⊕ H_n(V)`. -/
private theorem mono_liftMap {n : ℕ} (hUV : interior U ∪ interior V = univ)
    (hX : Subsingleton (singularHomology R (n + 1) X)) : Mono (liftMap R n U V) :=
  (mayerVietoris_exact₁ (ModuleCat.of R (ULift.{0} R)) U V hUV n).mono_g
    ((ModuleCat.isZero_of_subsingleton (singularHomology R (n + 1) X)).eq_of_src _ _)

/-- If `H_n(X) = 0`, then `H_n(U ∩ V)` maps onto `H_n(U) ⊕ H_n(V)`. -/
private theorem epi_liftMap {n : ℕ} (hUV : interior U ∪ interior V = univ)
    (hX : Subsingleton (singularHomology R n X)) : Epi (liftMap R n U V) :=
  (mayerVietoris_exact₂ (ModuleCat.of R (ULift.{0} R)) U V hUV n).epi_f
    ((ModuleCat.isZero_of_subsingleton (singularHomology R n X)).eq_of_tgt _ _)

/-- When `H_n(V) = 0`, the Mayer–Vietoris map out of `H_n(U ∩ V)` is injective, surjective,
exactly when the map to `H_n(U)` is, and the two have the same kernel. -/
private theorem liftMap_iff {n : ℕ} (hV : Subsingleton (singularHomology R n V)) :
    (Mono (liftMap R n U V) ↔
        Function.Injective (inclMap R n (inter_subset_left : U ∩ V ⊆ U)).hom) ∧
      (Epi (liftMap R n U V) ↔
        Function.Surjective (inclMap R n (inter_subset_left : U ∩ V ⊆ U)).hom) ∧
      LinearMap.ker (inclMap R n (inter_subset_left : U ∩ V ⊆ U)).hom =
        LinearMap.ker (liftMap R n U V).hom := by
  have hiso : IsIso
      (biprod.fst : singularHomology R n U ⊞ singularHomology R n V ⟶ singularHomology R n U) := by
    refine ⟨biprod.inl, biprod.hom_ext' _ _ ?_ ?_, biprod.inl_fst⟩
    · simp
    · exact (ModuleCat.isZero_of_subsingleton (singularHomology R n V)).eq_of_src _ _
  have hb := ((ConcreteCategory.isIso_iff_bijective
    (biprod.fst : singularHomology R n U ⊞ singularHomology R n V ⟶ _))).1 hiso
  have h : ⇑(inclMap R n (inter_subset_left : U ∩ V ⊆ U)).hom =
      ⇑(biprod.fst : singularHomology R n U ⊞ singularHomology R n V ⟶ _).hom ∘
        ⇑(liftMap R n U V).hom := by
    rw [← LinearMap.coe_comp, ← ModuleCat.hom_comp, biprod.lift_fst]
  refine ⟨?_, ?_, ?_⟩
  · rw [ModuleCat.mono_iff_injective, h]
    exact (hb.1.of_comp_iff _).symm
  · rw [ModuleCat.epi_iff_surjective, h]
    exact ⟨fun hs => hb.2.comp hs, fun hs y => by
      obtain ⟨x, hx⟩ := hs (biprod.fst (X := singularHomology R n U) y)
      exact ⟨x, hb.1 hx⟩⟩
  · ext w
    simp only [LinearMap.mem_ker, h, Function.comp_apply]
    exact ⟨fun hw => hb.1 (hw.trans (map_zero _).symm), fun hw => by rw [hw, map_zero]⟩

/-- When `U` and `V` have no homology in degree three and `V` none in degree two, the connecting
map identifies `H₃(X)` with the kernel of `H₂(U ∩ V) → H₂(U)`. -/
private theorem nonempty_linearEquiv_ker (hUV : interior U ∪ interior V = univ)
    (hU₃ : Subsingleton (singularHomology R 3 U)) (hV₃ : Subsingleton (singularHomology R 3 V))
    (hV₂ : Subsingleton (singularHomology R 2 V)) :
    Nonempty (singularHomology R 3 X ≃ₗ[R]
      LinearMap.ker (inclMap R 2 (inter_subset_left : U ∩ V ⊆ U)).hom) :=
  ⟨(LinearEquiv.ofInjective _ ((ModuleCat.mono_iff_injective _).1
      (mono_mayerVietorisδ (ModuleCat.of R (ULift.{0} R)) U V hUV 2
        (ModuleCat.isZero_of_subsingleton (singularHomology R 3 U))
        (ModuleCat.isZero_of_subsingleton (singularHomology R 3 V))))).trans
    (LinearEquiv.ofEq _ _
      ((mayerVietoris_exact₁ (ModuleCat.of R (ULift.{0} R)) U V hUV 2).moduleCat_range_eq_ker.trans
        (liftMap_iff R hV₂).2.2.symm))⟩

end OneSpace

variable {R}

/-- **Substituting a piece of a cover of a homology `3`-sphere.**  Let `Y` have the homology of
the `3`-sphere and let it be covered by the interiors of `U'` and `V'`; let `X` be path-connected
with trivial first homology, covered by the interiors of `U` and `V`, with a homeomorphism
`U ≃ₜ U'` carrying `U ∩ V` to `U' ∩ V'`.  If `U'` has no homology from degree three on, `V`
and `V'` none from degree two on and isomorphic first homology, and the first homology of `U'`
and `V'` is finitely generated, then `X` has the homology of the `3`-sphere. -/
theorem HasHomologyOfSphere.of_cover_substitution {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] {U V : Set X} {U' V' : Set Y}
    (hY : HasHomologyOfSphere R 3 Y) (hUV : interior U ∪ interior V = univ)
    (hUV' : interior U' ∪ interior V' = univ) (f : U ≃ₜ U')
    (hf : ∀ x : U, (x : X) ∈ V ↔ (f x : Y) ∈ V')
    (hU' : ∀ n, 3 ≤ n → Subsingleton (singularHomology R n U'))
    (hV : ∀ n, 2 ≤ n → Subsingleton (singularHomology R n V))
    (hV' : ∀ n, 2 ≤ n → Subsingleton (singularHomology R n V'))
    [Module.Finite R (singularHomology R 1 U')] [Module.Finite R (singularHomology R 1 V')]
    (hV₁ : Nonempty (singularHomology R 1 V ≃ₗ[R] singularHomology R 1 V'))
    (hX₁ : Subsingleton (singularHomology R 1 X)) : HasHomologyOfSphere R 3 X := by
  let A := ModuleCat.of R (ULift.{0} R)
  -- the vanishing groups of `Y`
  have hY₀ : ∀ n, n ≠ 0 → n ≠ 3 → Subsingleton (singularHomology R n Y) := fun n hn hn3 => by
    obtain ⟨e⟩ := hY n
    have : Subsingleton (singularHomology R n
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (3 + 1))) 1)) :=
      subsingleton_singularHomology_sphere hn hn3
    exact e.toEquiv.subsingleton
  -- the homeomorphism of the overlaps and the maps it induces
  let fW : ↥(U ∩ V) ≃ₜ ↥(U' ∩ V') :=
    { toFun := fun x => ⟨f ⟨x, x.2.1⟩, (f ⟨x, x.2.1⟩).2, (hf ⟨x, x.2.1⟩).1 x.2.2⟩
      invFun := fun y => ⟨f.symm ⟨y, y.2.1⟩, (f.symm ⟨y, y.2.1⟩).2, by
        have h := (hf (f.symm ⟨y, y.2.1⟩)).2
        rw [f.apply_symm_apply] at h
        exact h y.2.2⟩
      left_inv := fun x => Subtype.ext (by simp)
      right_inv := fun y => Subtype.ext (by simp)
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let gW : ∀ n, singularHomology R n ↥(U ∩ V) ≃ₗ[R] singularHomology R n ↥(U' ∩ V') := fun n =>
    singularHomologyLinearEquivOfHomeomorph A n fW
  let gU : ∀ n, singularHomology R n U ≃ₗ[R] singularHomology R n U' := fun n =>
    singularHomologyLinearEquivOfHomeomorph A n f
  have hcomm : ∀ n w, (inclMap R n (inter_subset_left : U' ∩ V' ⊆ U')).hom (gW n w) =
      gU n ((inclMap R n (inter_subset_left : U ∩ V ⊆ U)).hom w) := fun n w => by
    have h₀ : TopCat.ofHom (fW : C(_, _)) ≫
          subspaceInclusion (inter_subset_left : U' ∩ V' ⊆ U') =
        subspaceInclusion (inter_subset_left : U ∩ V ⊆ U) ≫ TopCat.ofHom (f : C(_, _)) := by
      ext x : 1
      rfl
    have h := ((singularHomologyFunctor (ModuleCat.{v} R) n).obj A).congr_map h₀
    rw [Functor.map_comp, Functor.map_comp] at h
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom h) w
  have hU : ∀ n, 3 ≤ n → Subsingleton (singularHomology R n U) := fun n hn =>
    have := hU' n hn
    (gU n).toEquiv.subsingleton
  -- degree three
  have h3 : Nonempty (singularHomology R 3 X ≃ₗ[R] singularHomology R 3 Y) := by
    obtain ⟨eX⟩ := nonempty_linearEquiv_ker R hUV (hU 3 le_rfl) (hV 3 (by omega)) (hV 2 le_rfl)
    obtain ⟨eY⟩ :=
      nonempty_linearEquiv_ker R hUV' (hU' 3 le_rfl) (hV' 3 (by omega)) (hV' 2 le_rfl)
    have hmap : (LinearMap.ker (inclMap R 2 (inter_subset_left : U ∩ V ⊆ U)).hom).map
        (gW 2 : _ →ₗ[R] _) =
        LinearMap.ker (inclMap R 2 (inter_subset_left : U' ∩ V' ⊆ U')).hom := by
      ext w
      simp only [Submodule.mem_map, LinearMap.mem_ker]
      constructor
      · rintro ⟨x, hx, rfl⟩
        rw [LinearEquiv.coe_coe, hcomm, hx, map_zero]
      · intro hw
        refine ⟨(gW 2).symm w, (gU 2).injective ?_, (gW 2).apply_symm_apply w⟩
        rw [← hcomm, LinearEquiv.apply_symm_apply, hw, map_zero]
    exact ⟨(eX.trans ((gW 2).ofSubmodules _ _ hmap)).trans eY.symm⟩
  -- degree two
  have h2 : Subsingleton (singularHomology R 2 X) := by
    -- `H₂(U ∩ V) → H₂(U) ⊕ H₂(V)` is onto
    have hepi : Epi (liftMap R 2 U V) := by
      rw [(liftMap_iff R (hV 2 le_rfl)).2.1]
      intro a
      obtain ⟨w', hw'⟩ := (liftMap_iff R (hV' 2 le_rfl)).2.1.1
        (epi_liftMap R hUV' (hY₀ 2 (by omega) (by omega))) (gU 2 a)
      refine ⟨(gW 2).symm w', (gU 2).injective ?_⟩
      rw [← hcomm, LinearEquiv.apply_symm_apply]
      exact hw'
    have hdesc : biprod.desc
        (((singularHomologyFunctor (ModuleCat.{v} R) 2).obj A).map (subspaceι U))
        (-((singularHomologyFunctor (ModuleCat.{v} R) 2).obj A).map (subspaceι V)) = 0 := by
      refine hepi.left_cancellation _ _ ?_
      exact (lift_comp_desc_subspaceι A U V 2).trans comp_zero.symm
    have hm : Mono (mayerVietorisδ A U V hUV 1) := (mayerVietoris_exact₃ A U V hUV 1).mono_g hdesc
    -- `H₁(U ∩ V) → H₁(U) ⊕ H₁(V)` is an isomorphism
    obtain ⟨eV⟩ := hV₁
    have := epi_liftMap R hUV' (hY₀ 1 one_ne_zero (by omega))
    have := mono_liftMap R (n := 1) hUV' (hY₀ 2 (by omega) (by omega))
    have := isIso_of_mono_of_epi (liftMap R 1 U' V')
    let b : ↑(singularHomology R 1 U ⊞ singularHomology R 1 V) ≃ₗ[R]
        singularHomology R 1 U' × singularHomology R 1 V' :=
      (ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans (LinearEquiv.prodCongr (gU 1) eV)
    let a : singularHomology R 1 ↥(U ∩ V) ≃ₗ[R]
        singularHomology R 1 U' × singularHomology R 1 V' :=
      (gW 1).trans ((asIso (liftMap R 1 U' V')).toLinearEquiv.trans
        (ModuleCat.biprodIsoProd _ _).toLinearEquiv)
    have hinj : Function.Injective
        (b.toLinearMap ∘ₗ (liftMap R 1 U V).hom ∘ₗ a.symm.toLinearMap) :=
      OrzechProperty.injective_of_surjective_endomorphism _
        (b.surjective.comp (((ModuleCat.epi_iff_surjective _).1
          (epi_liftMap R hUV hX₁)).comp a.symm.surjective))
    have hl : Mono (liftMap R 1 U V) := by
      rw [ModuleCat.mono_iff_injective]
      intro x y hxy
      apply a.injective
      apply hinj
      change b ((liftMap R 1 U V).hom (a.symm (a x))) = b ((liftMap R 1 U V).hom (a.symm (a y)))
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
      exact congrArg b hxy
    have hδ : mayerVietorisδ A U V hUV 1 = 0 :=
      hl.right_cancellation _ _ ((mayerVietorisδ_comp_lift A U V hUV 1).trans zero_comp.symm)
    exact ModuleCat.subsingleton_of_isZero (@IsZero.of_mono_eq_zero _ _ _ _ _ _ hm hδ)
  -- the other degrees
  intro n
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | rfl | hn
  · obtain ⟨e⟩ := nonempty_singularHomology_zero_sphere_linearEquiv
      (M := ModuleCat.of R (ULift.{0} R)) (by norm_num : 3 ≠ 0)
    exact ⟨(singularHomologyZeroLinearEquivOfPathConnected A X).trans e.symm⟩
  · have := hY₀ 1 one_ne_zero (by omega)
    exact ⟨(LinearEquiv.ofSubsingleton _ (singularHomology R 1 Y)).trans (hY 1).some⟩
  · have := hY₀ 2 (by omega) (by omega)
    exact ⟨(LinearEquiv.ofSubsingleton _ (singularHomology R 2 Y)).trans (hY 2).some⟩
  · exact ⟨h3.some.trans (hY 3).some⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have := hY₀ (m + 1) (by omega) (by omega)
    have := hU' m (by omega)
    have hW' : Subsingleton (singularHomology R m ↥(U' ∩ V')) :=
      ((liftMap_iff R (hV' m (by omega))).1.1 (mono_liftMap R hUV' inferInstance)).subsingleton
    have hW : Subsingleton (singularHomology R m ↥(U ∩ V)) := (gW m).toEquiv.subsingleton
    have hδ := (ModuleCat.mono_iff_injective _).1 (mono_mayerVietorisδ A U V hUV m
      (@ModuleCat.isZero_of_subsingleton _ _ (singularHomology R (m + 1) U) (hU _ (by omega)))
      (@ModuleCat.isZero_of_subsingleton _ _ (singularHomology R (m + 1) V) (hV _ (by omega))))
    have : Subsingleton (singularHomology R (m + 1) X) :=
      @Function.Injective.subsingleton _ _ _ hδ hW
    exact ⟨(LinearEquiv.ofSubsingleton _ (singularHomology R (m + 1) Y)).trans (hY _).some⟩

end AlgebraicTopology
