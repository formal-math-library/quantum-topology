/-
The twists of the category of a quantum group, for the ribbon structure of the R-matrix: the
twist of the class of the tilting module of a weight `x` of the alcove is `q ^ (x, x + 2ρ)`.
-/
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.Tilting.Linkage.TwistMaximal
import Canon.Lemmas.Tilting.LowRank.Modular
import Canon.Lemmas.Tilting.Modular.Transparent

/-!
# Twists in the category of a quantum group

Let `C` be the Cartan datum of a simple Lie algebra with index `D`, `s` a complex unit and
`q = s ^ D`.  On `Tilting.quantumGroupCategory C q` take any braiding and any automorphism `θ` of
the identity functor that are those of the R-matrix
(`Tilting.quantumGroupCategory.IsRMatrixRibbon`).

* `Tilting.IsIndecomposableTilting.exists_eq_smul_id_of_mem_alcove`: the endomorphisms of an
  indecomposable tilting module whose highest weight lies in the Weyl alcove are scalars.
* `Tilting.IsIndecomposableTilting.eq_smul_id_of_eq_twist`: on such a module of highest weight
  `x` the twist of the R-matrix is the multiplication by `s ^ (D (x, x) + 2 D (x, ρ))`.
* `Tilting.quantumGroupCategory.twistScalar_functor_obj`: hence the twist `θ` of the class of
  that module is the scalar `s ^ (D (x, x) + 2 D (x, ρ))`, that is `q ^ (x, x + 2ρ)`, when the
  class is not zero.
* `Tilting.quantumGroupCategory.exists_twistScalar_eq_of_eq_exp`: at `q = exp(πi/(dκ))` every simple
  object has the twist `s ^ (D (x, x) + 2 D (x, ρ))` of a weight `x` of the alcove at `dκ`.
-/

universe v

namespace Tilting

open QuantumGroup CategoryTheory MonoidalCategory

variable {I : Type v} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **Schur's lemma in the alcove.**  Let `C` be the Cartan datum of a simple Lie algebra and
`s` a complex unit.  The endomorphisms of an indecomposable tilting module at `q = s ^ D` whose
highest weight lies in the Weyl alcove at the order of `q ^ 2` are scalars. -/
theorem IsIndecomposableTilting.exists_eq_smul_id_of_mem_alcove (hC : C.IsSimple) (s : ℂˣ)
    {x : I → ℤ} (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) (f : T ⟶ T) :
    ∃ c : ℂ, f = c • 𝟙 T := by
  have hfin := hC.1
  have hxdom : C.IsDominant x := by
    unfold CartanDatum.alcove at hx
    split_ifs at hx
    · exact hx.2.2.1
    · exact hx.2.2.1
  have hWsimple := eq_bot_or_eq_top_of_mem_alcove C s hC hx
  have hW := isIndecomposableTilting_weylObj C s hfin hxdom hWsimple
  obtain ⟨φ⟩ := nonempty_iso_of_isIndecomposableTilting_of_isFiniteType C (s ^ C.index) hfin hT hW
  obtain ⟨c, hc⟩ := exists_eq_smul_id_weylObj C s hfin hxdom hWsimple (φ.inv ≫ f ≫ φ.hom)
  refine ⟨c, ?_⟩
  have h1 : f = φ.hom ≫ (φ.inv ≫ f ≫ φ.hom) ≫ φ.inv := by simp
  rw [h1, hc]
  simp

/-- **The twist on a tilting module of the alcove.**  Let `C` be the Cartan datum of a simple
Lie algebra, `s` a complex unit and `w` a reduced word of the longest element.  On an
indecomposable tilting module at `q = s ^ D` whose highest weight `x` lies in the Weyl alcove at
the order of `q ^ 2`, an endomorphism that acts as the twist of the R-matrix is the
multiplication by `s ^ (D (x, x) + 2 D (x, ρ))`. -/
theorem IsIndecomposableTilting.eq_smul_id_of_eq_twist (hC : C.IsSimple) (s : ℂˣ)
    {x : I → ℤ} (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2))) {w : List I}
    (hw : C.IsLongestWord w)
    {T : Hopf.FDRep ℂ (RestrictedUq (RootDatum.rootLattice C) ℂ (s ^ C.index))}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T) (t : T ⟶ T)
    (ht : t.1 = RestrictedUq.twist C s T.ρ w) :
    t = ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) • 𝟙 T := by
  obtain ⟨c, rfl⟩ := hT.exists_eq_smul_id_of_mem_alcove C hC s hx t
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp hT.2.2.1
  have hmax : ∀ y : I → ℤ, RestrictedUq.weightSpace T.ρ y ≠ ⊥ →
      y - x ∈ AddSubmonoid.closure (Set.range C.simpleRoot) → y = x := fun y hy hyx =>
    (hC.1.eq_of_sub_mem_closure (hT.2.2.2 y hy) hyx).symm
  have h1 := twist_apply_of_maximal C s hC.1 hw hT.1.1 hv hmax
  rw [← ht] at h1
  have h2 : (c • 𝟙 T : T ⟶ T).1 v = c • v := rfl
  rw [h2] at h1
  have hc : c = ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) := by
    by_contra hne
    exact hv0 (smul_left_injective ℂ hv0 |>.ne hne h1 |>.elim)
  rw [hc]

variable (s : ℂˣ) [br : BraidedCategory (quantumGroupCategory C (s ^ C.index))]
  {θ : 𝟭 (quantumGroupCategory C (s ^ C.index)) ≅ 𝟭 (quantumGroupCategory C (s ^ C.index))}

/-- **The twist of a class of the alcove.**  Let `C` be the Cartan datum of a simple Lie algebra
and `s` a complex unit.  For any braiding and automorphism `θ` of the identity functor of the
category of the quantum group at `q = s ^ D` that are those of the R-matrix, the component of
`θ` at the class of an indecomposable tilting module whose highest weight `x` lies in the Weyl
alcove at the order of `q ^ 2` is the multiplication by `s ^ (D (x, x) + 2 D (x, ρ))`. -/
theorem quantumGroupCategory.twist_app_functor_obj (hC : C.IsSimple)
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj) :
    θ.hom.app ((quantumGroupCategory.functor C (s ^ C.index)).obj T) =
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) •
        𝟙 ((quantumGroupCategory.functor C (s ^ C.index)).obj T) := by
  obtain ⟨w, hw⟩ := hθ.isFiniteType.exists_isLongestWord
  obtain ⟨-, t, ht, hθT⟩ := hθ.forall_isLongestWord w hw T T
  have h := hT.eq_smul_id_of_eq_twist C hC s hx hw t.hom ht
  have ht' : t = ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) •
      𝟙 T := ObjectProperty.hom_ext _ h
  rw [hθT, ht']
  exact ((quantumGroupCategory.negligible C (s ^ C.index)).quotientFunctor.map_smul _ _).trans
    (congrArg _ (CategoryTheory.Functor.map_id _ _))

/-- **The twist scalar of a class of the alcove is `q ^ (x, x + 2ρ)`.**  In the setting of
`Tilting.quantumGroupCategory.twist_app_functor_obj`, if the class of the indecomposable tilting
module of highest weight `x` is not a zero object, its twist is the scalar
`s ^ (D (x, x) + 2 D (x, ρ))`. -/
theorem quantumGroupCategory.twistScalar_functor_obj (hC : C.IsSimple)
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ) {x : I → ℤ}
    (hx : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)))
    {T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory}
    (hT : IsIndecomposableTilting C (s ^ C.index) x T.obj)
    (h0 : 𝟙 ((quantumGroupCategory.functor C (s ^ C.index)).obj T) ≠ 0) :
    TensorCat.twistScalar ℂ θ ((quantumGroupCategory.functor C (s ^ C.index)).obj T) =
      ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) := by
  rw [TensorCat.twistScalar, quantumGroupCategory.twist_app_functor_obj C s hC hθ hx hT,
    TensorCat.endScalar_smul_id ℂ h0]

variable {s}

/-- **The twists of the category of a quantum group at `q = exp(πi/(dκ))`.**  Let `C` be the
Cartan datum of a simple Lie algebra with lacing number `d` and index `D`, `κ` at least the dual
Coxeter number and `s = exp(πi/(dκD))`.  For the ribbon structure of the R-matrix, every simple
object of the category of the quantum group at `q = s ^ D` is isomorphic to the class of an
indecomposable tilting module whose highest weight `x` lies in the Weyl alcove at `dκ`, and its
twist is the scalar `s ^ (D (x, x) + 2 D (x, ρ))`. -/
theorem quantumGroupCategory.exists_twistScalar_eq_of_eq_exp (hC : C.IsSimple) {κ : ℕ}
    (hκ : C.dualCoxeterNumber ≤ κ)
    (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (C.lacingNumber * κ * C.index)))
    (hθ : quantumGroupCategory.IsRMatrixRibbon C s θ)
    (X : quantumGroupCategory C (s ^ C.index)) (hX : Simple X) :
    ∃ x ∈ C.alcove (C.lacingNumber * κ),
      ∃ T : (quantumGroupCategory.tilting C (s ^ C.index)).FullSubcategory,
        IsIndecomposableTilting C (s ^ C.index) x T.obj ∧
        Nonempty (X ≅ (quantumGroupCategory.functor C (s ^ C.index)).obj T) ∧
        TensorCat.twistScalar ℂ θ X =
          ((s ^ (C.scaledWeightForm x x + 2 * C.scaledWeightForm x C.rho) : ℂˣ) : ℂ) := by
  obtain ⟨-, -, -, hE⟩ := quantumGroupCategory.isFusion_of_eq_exp C hC hκ hs
  obtain ⟨x, hx, T, hT, ⟨e⟩⟩ := hE X hX
  refine ⟨x, hx, T, hT, ⟨e⟩, ?_⟩
  have hx' : x ∈ C.alcove (orderOf ((s ^ C.index) ^ 2)) := by
    rw [(orderOf_of_eq_exp C hC hκ hs).2]
    exact hx
  have h0 : 𝟙 ((quantumGroupCategory.functor C (s ^ C.index)).obj T) ≠ 0 := fun h =>
    id_nonzero X (by
      rw [← e.hom_inv_id, ← Category.comp_id e.hom, h, Limits.comp_zero, Limits.zero_comp])
  rw [TensorCat.twistScalar_eq_of_iso ℂ θ e,
    quantumGroupCategory.twistScalar_functor_obj C s hC hθ hx' hT h0]

end Tilting
