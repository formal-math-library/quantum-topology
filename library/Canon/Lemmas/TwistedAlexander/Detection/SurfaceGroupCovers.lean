/-
The groups of closed surfaces and of their regular finite coverings satisfy what the retraction
onto a surface group asks of them.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Fuchsian.Presentation
import Canon.Lemmas.Surface.CoveringHomology
import Canon.Lemmas.TwistedAlexander.Detection.SurfaceAugmentation

/-!
# Finite covers of closed surface groups

A normal subgroup of finite index of the group of a closed orientable surface is again such a
group, as the covering of a surface is a bordism.  So its augmentation quotients are torsion-free
and, its abelianisation being free, maps to `ℤ/2` lift to `ℤ`.

* `TwistedAlexanderB.Detection.exists_isOfType_mulEquiv`: normal subgroups of finite index.
* `TwistedAlexanderB.Detection.exists_lift_int_surface`, `mem_augIdeal_pow_of_zsmul_mem_isOfType`
* `TwistedAlexanderB.Detection.exists_dual_pair_of_isOfType`: rank at least two.
-/

open MonoidAlgebra Group.GroupAlgebraCompletion Surface BordismB

namespace TwistedAlexanderB.Detection

variable {S : Type} [TopologicalSpace S] {g : ℕ}

/-- A normal subgroup of finite index of the group of a closed surface is the group of one. -/
theorem exists_isOfType_mulEquiv (hS : IsOfType S g 0 0) (x : S)
    (K : Subgroup (FundamentalGroup S x)) [K.Normal] [K.FiniteIndex] :
    ∃ (E : Type) (_ : TopologicalSpace E) (h : ℕ) (e : E),
      IsOfType E h 0 0 ∧ Nonempty (FundamentalGroup E e ≃* K) := by
  obtain ⟨E, tE, aE, q, hq, e, -, φ, hE, -⟩ :=
    hS.exists_covering_mulEquiv_ker x (QuotientGroup.mk' K) (QuotientGroup.mk'_surjective K)
  obtain ⟨N, W, ⟨h⟩⟩ := hS.exists_bordism
  obtain ⟨M', N', W', ε, pM, pN, -, -, -, -⟩ :=
    exists_bordism_of_isQuotientCoveringMap W (hq.homeomorph_comp h.symm)
  have : ConnectedSpace E := inferInstance
  have : ConnectedSpace W'.carrier := ε.symm.surjective.connectedSpace ε.symm.continuous
  obtain ⟨w⟩ : Nonempty W'.carrier := inferInstance
  have : Unique (ConnectedComponents W'.carrier) :=
    ⟨⟨ConnectedComponents.mk w⟩, fun c => Subsingleton.elim _ _⟩
  have hE' : IsOfType E (genus W' default) (endCount W' default) 0 :=
    (isOfType_carrier_endCount W' default).of_homeomorph ε
  rw [(IsOfType.eq_zero_iff_of_isQuotientCoveringMap hq hE' hS).2 rfl] at hE'
  exact ⟨E, tE, _, e.1, hE', ⟨φ.trans (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' K))⟩⟩

/-- Maps of the group of a closed surface to `ℤ/2` lift to `ℤ`, as do those of groups isomorphic
to it. -/
theorem exists_lift_int_surface (hS : IsOfType S g 0 0) (x : S) {L : Type*} [Group L]
    (e : FundamentalGroup S x ≃* L) (χ : L →* Multiplicative (ZMod 2)) :
    ∃ Θ : L →* Multiplicative ℤ,
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2))).comp Θ = χ := by
  classical
  obtain ⟨r, ⟨ψ⟩, -⟩ := hS.exists_addEquiv_abelianization x
  let ab := (MulEquiv.toAdditive (MulEquiv.abelianizationCongr e.symm)).trans ψ
  let c : Additive (Abelianization L) →+ ZMod 2 :=
    MonoidHom.toAdditiveLeft (Abelianization.lift χ)
  choose z hz using fun i => ZMod.intCast_surjective (c (ab.symm (Pi.single i 1)))
  let T : Additive (Abelianization L) →+ ℤ :=
    (∑ i, z i • Pi.evalAddMonoidHom (fun _ => ℤ) i).comp ab.toAddMonoidHom
  have hT : (Int.castAddHom (ZMod 2)).comp T = c := by
    refine AddMonoidHom.ext fun v => ?_
    obtain ⟨v, rfl⟩ := ab.symm.surjective v
    refine DFunLike.congr_fun ((AddMonoidHom.functions_ext _ _ _
      fun i y => ?_) : ((Int.castAddHom (ZMod 2)).comp T).comp ab.symm.toAddMonoidHom =
        c.comp ab.symm.toAddMonoidHom) v
    rw [show (Pi.single i y : Fin r → ℤ) = y • Pi.single i 1 by
      rw [← Pi.single_smul, smul_eq_mul, mul_one], map_zsmul, map_zsmul]
    congr 1
    simp [T, ← hz, AddMonoidHom.finsetSum_apply, Pi.single_apply]
  refine ⟨(AddMonoidHom.toMultiplicativeRight T).comp Abelianization.of, MonoidHom.ext fun v => ?_⟩
  exact congrArg Multiplicative.ofAdd (DFunLike.congr_fun hT (Additive.ofMul (Abelianization.of v)))

/-- The augmentation quotients of the group of a closed surface are torsion-free, as are those of
groups isomorphic to it. -/
theorem mem_augIdeal_pow_of_zsmul_mem_isOfType (hS : IsOfType S g 0 0) (x : S) {L : Type*}
    [Group L] (e : FundamentalGroup S x ≃* L) (n : ℕ) (m : ℤ) (v : MonoidAlgebra ℤ L)
    (hm : m ≠ 0) (hv : m • v ∈ augIdeal ℤ L ^ n) : v ∈ augIdeal ℤ L ^ n := by
  obtain ⟨e₀⟩ := GarsideBaxter.HigherTeichmuller.nonempty_fundamentalGroup_mulEquiv_surfaceGroup
    hS x
  let u := (e.symm.trans e₀)
  cases g with
  | zero =>
    -- the trivial group is a retract of the torus group
    have : Subsingleton (surfaceGroup 0) := subsingleton_of_forall_eq 1 fun w =>
      Subgroup.mem_bot.1 (PresentedGroup.generated_by _ ⊥ (fun i => isEmptyElim i) w)
    exact mem_augIdeal_pow_of_zsmul_mem_of_leftInverse (G := surfaceGroup (0 + 1))
      1 1 (fun w => u.injective (Subsingleton.elim _ _))
      (mem_augIdeal_pow_of_zsmul_mem_surface 0 n) m v hm hv
  | succ k =>
    exact mem_augIdeal_pow_of_zsmul_mem_of_leftInverse u.toMonoidHom u.symm.toMonoidHom
      u.symm_apply_apply (mem_augIdeal_pow_of_zsmul_mem_surface k n) m v hm hv

/-- A normal subgroup of finite index of a group isomorphic to that of a closed surface is
isomorphic to one. -/
theorem exists_isOfType_mulEquiv_subgroup (hS : IsOfType S g 0 0) (x : S) {A : Type} [Group A]
    (φ : FundamentalGroup S x ≃* A) (L : Subgroup A) [L.Normal] [L.FiniteIndex] :
    ∃ (E : Type) (_ : TopologicalSpace E) (h : ℕ) (e : E),
      IsOfType E h 0 0 ∧ Nonempty (FundamentalGroup E e ≃* L) := by
  let L' := L.comap φ.toMonoidHom
  have : L'.FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ φ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨E, tE, h, e, hE, ⟨ψ⟩⟩ := exists_isOfType_mulEquiv hS x L'
  exact ⟨E, tE, h, e, hE, ⟨ψ.trans ((φ.subgroupMap L').trans (MulEquiv.subgroupCongr
    (Subgroup.map_comap_eq_self_of_surjective φ.surjective L)))⟩⟩

/-- A normal subgroup of finite index of the group of a closed surface of positive genus has two
elements with dual maps to `ℤ`, as its abelianisation has rank at least two. -/
theorem exists_dual_pair_of_isOfType (hS : IsOfType S g 0 0) (hg : 0 < g) (x : S) {A : Type}
    [Group A] (φ : FundamentalGroup S x ≃* A) (L : Subgroup A) [L.Normal] [L.FiniteIndex] :
    ∃ (e₀ e₁ : L) (η₀ η₁ : L →* Multiplicative ℤ), η₀ e₀ = Multiplicative.ofAdd 1 ∧
      η₀ e₁ = 1 ∧ η₁ e₀ = 1 ∧ η₁ e₁ = Multiplicative.ofAdd 1 := by
  let L' := L.comap φ.toMonoidHom
  have : L'.FiniteIndex := ⟨by
    rw [Subgroup.index_comap_of_surjective _ φ.surjective]
    exact Subgroup.FiniteIndex.index_ne_zero⟩
  obtain ⟨r, ⟨a⟩, -, hr⟩ := hS.exists_addEquiv_abelianization_ker x (QuotientGroup.mk' L')
    (QuotientGroup.mk'_surjective L')
  have h2 : 2 ≤ r := by
    have := hr rfl
    have hQ : 0 < Nat.card (FundamentalGroup S x ⧸ L') := Nat.card_pos
    nlinarith
  let ψ : (QuotientGroup.mk' L').ker ≃* L :=
    (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' L')).trans
    ((φ.subgroupMap L').trans (MulEquiv.subgroupCongr
      (Subgroup.map_comap_eq_self_of_surjective φ.surjective L)))
  let ab : Additive (Abelianization L) ≃+ (Fin r → ℤ) :=
    (MulEquiv.toAdditive (MulEquiv.abelianizationCongr ψ.symm)).trans a
  let i : Fin 2 → Fin r := Fin.castLE h2
  choose y hy using fun k : Fin 2 =>
    QuotientGroup.mk_surjective (Additive.toMul (ab.symm (Pi.single (i k) 1)))
  let η : Fin 2 → L →* Multiplicative ℤ := fun k =>
    (AddMonoidHom.toMultiplicativeRight
      ((Pi.evalAddMonoidHom (fun _ => ℤ) (i k)).comp ab.toAddMonoidHom)).comp Abelianization.of
  have key : ∀ k k', η k (y k') = Multiplicative.ofAdd ((Pi.single (i k') 1 : Fin r → ℤ) (i k)) :=
    fun k k' => by
      show Multiplicative.ofAdd (ab (Additive.ofMul (Abelianization.of (y k'))) (i k)) = _
      rw [show Abelianization.of (y k') = Additive.toMul (ab.symm (Pi.single (i k') 1)) from hy k']
      simp
  refine ⟨y 0, y 1, η 0, η 1, ?_, ?_, ?_, ?_⟩ <;> simp [key, i, Fin.ext_iff]

end TwistedAlexanderB.Detection
