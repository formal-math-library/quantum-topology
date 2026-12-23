/-
The field theory of `SL₂` with values in holomorphic symplectic varieties with scaling.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Assembly.SlTwoTheory
import Canon.Lemmas.Supplements.MooreTachikawa.CapVariety
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.SlTwo.Trinion

/-!
# The field theory of `SL₂` in varieties with scaling

The morphisms of Moore and Tachikawa carry an action of `ℂ^×` that scales the symplectic form.  The
values of the field theory of a trinion are contractions of products of its pants and caps, so they
have such an action when these two do.  For `SL₂` the disc goes to the group times the slice and the
three-holed sphere to `ℂ² ⊗ ℂ² ⊗ ℂ²`, each with its own scaling.

## Main definitions

* `Supplements.MooreTachikawa.HasScaling X`: the Hamiltonian algebra `X` has a scaling.

## Main results

* `Supplements.MooreTachikawa.hasScaling_surfaceValue`: all values have scalings.
* `Supplements.MooreTachikawa.exists_scaled_theory_specialLinear_two`: the theory of `SL₂`.
-/

noncomputable section

open CategoryTheory BordismB ComplexAlgebraicGroup GarsideBaxter.MooreTachikawa
open FurtherTheorems.MooreTachikawa
open HamiltonianAlgebra (isomorphic_iff)

namespace Supplements.MooreTachikawa

variable {G : ComplexAlgebraicGroup} {α β V : Type}

/-- The Hamiltonian algebra `X` has a scaling that is compatible with the groups. -/
def HasScaling {ι : Type} {K : ι → ComplexAlgebraicGroup} (X : HamiltonianAlgebra K) : Prop :=
  ∃ s, IsScaling X s

/-- An algebra isomorphic to one with a scaling has one. -/
theorem HasScaling.of_isomorphic {ι : Type} {K : ι → ComplexAlgebraicGroup}
    {X Y : HamiltonianAlgebra K} (hX : HasScaling X) (h : X.Isomorphic Y) : HasScaling Y := by
  obtain ⟨s, hs⟩ := hX
  obtain ⟨e, he, hact, hmom⟩ := isomorphic_iff.1 h
  obtain ⟨t, ht, -⟩ := hs.exists_of_algEquiv e he hact hmom
  exact ⟨t, ht⟩

/-- A twisted contraction has the induced scaling. -/
theorem HasScaling.twistedContraction {θ : GroupInvolution G} {κ : Type}
    {X : HamiltonianAlgebra fun _ : α ↦ G} (hX : HasScaling X) {i j : κ → α} {e : β → α}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} (h : IsTwistedContraction θ X i j e Z) : HasScaling Z :=
  let ⟨_, hs⟩ := hX
  (hs.twist θ _).contraction h

/-- A product has the diagonal scaling. -/
theorem HasScaling.prod {X : HamiltonianAlgebra fun _ : α ↦ G}
    {Y : HamiltonianAlgebra fun _ : β ↦ G} (hX : HasScaling X) (hY : HasScaling Y) :
    HasScaling (GarsideBaxter.MooreTachikawa.prod X Y) :=
  let ⟨_, hs⟩ := hX
  let ⟨_, ht⟩ := hY
  ⟨_, hs.prod ht⟩

/-- A relabelled algebra has the same scaling. -/
theorem HasScaling.reindex {X : HamiltonianAlgebra fun _ : α ↦ G} (hX : HasScaling X) (σ : β ≃ α) :
    HasScaling (X.reindex σ) :=
  let ⟨_, hs⟩ := hX
  ⟨_, hs.reindex σ⟩

/-- The chains of a trinion with scalings have scalings. -/
theorem hasScaling_chain [Algebra.Smooth ℂ G.functions] {D : Trinion G} (hP : HasScaling D.pants)
    (hC : HasScaling D.cap) : ∀ n, HasScaling (D.chain n)
  | 0 => (hC.prod hC).twistedContraction D.isJoin_chain_zero
  | 1 => by rw [Trinion.chain]; exact hC.reindex _
  | 2 => (hP.prod hC).twistedContraction D.isJoin_chain_two
  | 3 => by rw [Trinion.chain]; exact hP
  | n + 4 => ((hasScaling_chain hP hC (n + 3)).prod hP).twistedContraction (D.isJoin_chain_succ n)

/-- The members of the gluing family of a trinion with scalings have scalings. -/
theorem hasScaling_family [Algebra.Smooth ℂ G.functions] {D : Trinion G} (hP : HasScaling D.pants)
    (hC : HasScaling D.cap) {μ : G.functions →ₗ[ℂ] ℂ} (hμ : RightComodule.IsNormalizedIntegral μ)
    (α : Type) [Finite α] (g : ℕ) : HasScaling ((D.family hμ).value α g) := by
  obtain ⟨δ, κ, hδ, hκ, P, i, j, e, ⟨σ, hσ⟩, -, -, hc⟩ := Trinion.isHandled_family (D := D) hμ α g
  exact (((hasScaling_chain hP hC _).reindex σ).of_isomorphic
    (isomorphic_symm hσ)).twistedContraction hc

/-- The surface values of a gluing family with scalings have scalings. -/
theorem hasScaling_surfaceValue {F : GluingFamily G}
    (hF : ∀ (α : Type) [Finite α] (g : ℕ), HasScaling (F.value α g)) [Finite V] [Finite α]
    {v : α → V} {g : V → ℕ} {T : HamiltonianAlgebra fun _ : α ↦ G} (hT : F.IsSurfaceValue v g T) :
    HasScaling T := by
  classical
  suffices h : ∃ T, F.IsSurfaceValue v g T ∧ HasScaling T by
    obtain ⟨T', hT', hs⟩ := h
    exact hs.of_isomorphic (hT'.isomorphic hT)
  clear hT T
  revert α
  induction V using Finite.induction_empty_option with
  | of_equiv e ih =>
    intro α _ v
    obtain ⟨T, hT, hs⟩ := ih (g := g ∘ e) (v := e.symm ∘ v)
    exact ⟨_, hT.reindex (Equiv.refl α) e.symm (fun _ ↦ rfl)
      (fun c ↦ congrArg g (e.apply_symm_apply c).symm), hs.reindex (Equiv.refl α)⟩
  | h_empty =>
    intro α _ v
    have := Function.isEmpty v
    obtain ⟨s, -⟩ := Scaling.exists_of_point (P := (point G α).poisson)
      (RightComodule.isAlgebraCoaction_trivialAlgebra (k := ℂ) (H := LaurentPolynomial ℂ))
      fun _ _ _ ↦ (congrArg _ (map_zero _)).trans (smul_zero _)
    exact ⟨point G α, GluingFamily.isSurfaceValue_point v g, s, fun i ↦ isEmptyElim i,
      fun i ↦ isEmptyElim i⟩
  | @h_option W _ ih =>
    intro α _ v
    let v₀ : {a // ¬v a = none} → W := fun a ↦ (v a.1).get (Option.isSome_iff_ne_none.2 a.2)
    obtain ⟨T, hT, hs⟩ := ih (g := g ∘ some) (v := v₀)
    have hX : F.IsSurfaceValue (fun _ ↦ ()) (fun _ : Unit ↦ g none)
        (F.value {a // v a = none} (g none)) :=
      GluingFamily.isSurfaceValue_value (fun _ ↦ ()) fun _ ↦ g none
    let τ : Option W ≃ Unit ⊕ W :=
      { toFun := fun o ↦ o.elim (Sum.inl ()) Sum.inr
        invFun := Sum.elim (fun _ ↦ none) some
        left_inv := by rintro (_ | c) <;> rfl
        right_inv := by rintro (⟨⟩ | c) <;> rfl }
    refine ⟨_, (hX.prod hT).reindex (Equiv.sumCompl fun a ↦ v a = none).symm τ (fun a ↦ ?_)
      (fun c ↦ by cases c <;> rfl), ((hF _ _).prod hs).reindex _⟩
    by_cases h : v a = none
    · rw [Equiv.sumCompl_symm_apply_of_pos (p := fun a ↦ v a = none) h]
      simp [τ, h]
    · rw [Equiv.sumCompl_symm_apply_of_neg (p := fun a ↦ v a = none) h]
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 h
      simp [τ, v₀, hc]

/-- An algebra isomorphic to a symmetric variety with scaling has a scaling that makes it isomorphic
to that variety, however the factors are matched. -/
theorem exists_isScaling_along {D : HamiltonianAlgebra (fun _ : α ↦ G) True}
    (hD : ∀ σ : Equiv.Perm α, D.Isomorphic (D.reindex σ)) {X : HamiltonianAlgebra fun _ : β ↦ G}
    (hX : X.poisson.IsHolomorphicSymplecticVariety) {c : α ≃ β}
    (h : D.underlying.IsIsomorphicAlong X c) :
    ∃ (s : Scaling X.poisson) (hs : IsScaling X s), ∀ c' : α ≃ β,
      D.IsIsomorphicAlong (scaled X hX hs) c' := by
  obtain ⟨e, he, hact, hmom⟩ := isomorphic_iff.1 h
  obtain ⟨t, ht, het⟩ := IsScaling.exists_of_algEquiv (X := D.underlying) (Y := X.reindex c)
    (s := D.scaling ⟨⟩) ⟨D.scale_act ⟨⟩, D.scale_comoment ⟨⟩⟩ e he hact hmom
  have hc : ∀ b, c (c.symm b) = b := c.apply_symm_apply
  refine ⟨t, ⟨fun b ↦ hc b ▸ ht.1 (c.symm b), fun b ↦ hc b ▸ ht.2 (c.symm b)⟩, fun c' ↦ ?_⟩
  obtain ⟨f, hf, hfact, hfmom, hft⟩ := hD (c'.trans c.symm)
  refine ⟨f.trans e, fun a b ↦ (congrArg e (hf a b)).trans (he _ _),
    fun i g a ↦ (congrArg e (hfact i g a)).trans ((hact (c.symm (c' i)) g (f a)).trans ?_),
    fun i ξ ↦ (congrArg e (hfmom i ξ)).trans ((hmom (c.symm (c' i)) ξ).trans ?_),
    fun _ z a ↦ (congrArg e (hft ⟨⟩ z a)).trans (het z (f a))⟩
  · show (X.action (c (c.symm (c' i)))).act g _ = (X.action (c' i)).act g _
    rw [hc]
    rfl
  · show (X.action (c (c.symm (c' i)))).comoment ξ = (X.action (c' i)).comoment ξ
    rw [hc]

/-- A symplectic variety with some scaling has one that agrees with those of a given variety of one
factor and of a given symmetric variety of three factors, if it is isomorphic to either. -/
theorem exists_isScaling_models {D : HamiltonianAlgebra (fun _ : Unit ↦ G) True}
    {W : HamiltonianAlgebra (fun _ : Fin 3 ↦ G) True}
    (hW : ∀ σ : Equiv.Perm (Fin 3), W.Isomorphic (W.reindex σ))
    {X : HamiltonianAlgebra fun _ : β ↦ G} (hX : X.poisson.IsHolomorphicSymplecticVariety)
    (hs : HasScaling X) :
    ∃ (s : Scaling X.poisson) (hs : IsScaling X s),
      (∀ c : Unit ≃ β, D.underlying.IsIsomorphicAlong X c →
        D.IsIsomorphicAlong (scaled X hX hs) c) ∧
      ∀ c : Fin 3 ≃ β, W.underlying.IsIsomorphicAlong X c →
        W.IsIsomorphicAlong (scaled X hX hs) c := by
  by_cases h₁ : ∃ c : Unit ≃ β, D.underlying.IsIsomorphicAlong X c
  · obtain ⟨c, hc⟩ := h₁
    obtain ⟨s, hs, h⟩ := exists_isScaling_along (D := D) (fun σ ↦ ⟨AlgEquiv.refl, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩) hX hc
    exact ⟨s, hs, fun c' _ ↦ h c', fun c' ↦ absurd (Nat.card_congr (c'.trans c.symm)) (by simp)⟩
  by_cases h₂ : ∃ c : Fin 3 ≃ β, W.underlying.IsIsomorphicAlong X c
  · obtain ⟨c, hc⟩ := h₂
    obtain ⟨s, hs, h⟩ := exists_isScaling_along hW hX hc
    exact ⟨s, hs, fun c' h' ↦ absurd ⟨c', h'⟩ h₁, fun c' _ ↦ h c'⟩
  obtain ⟨s, hs⟩ := hs
  exact ⟨s, hs, fun c' h' ↦ absurd ⟨c', h'⟩ h₁, fun c' h' ↦ absurd ⟨c', h'⟩ h₂⟩

/-- The variety `ℂ² ⊗ ℂ² ⊗ ℂ²` is symmetric. -/
theorem trinionVariety_symm (σ : Equiv.Perm (Fin 3)) :
    trinionVariety.Isomorphic (trinionVariety.reindex σ) := by
  obtain ⟨h₁, h₂, h₃⟩ := pantsPerm_intertwines σ
  refine ⟨pantsPerm σ, h₁, h₂, h₃, fun _ t a ↦ ?_⟩
  refine DFunLike.congr_fun (MvPolynomial.algHom_ext
    (f := (pantsPerm σ).toAlgHom.comp (SlTwoTrinion.scaling.act t))
    (g := (SlTwoTrinion.scaling.act t).comp (pantsPerm σ).toAlgHom) fun u ↦ ?_) a
  have h : pantsPerm σ (.X u) = .X (u ∘ σ.symm) := MvPolynomial.rename_X _ u
  show pantsPerm σ (SlTwoTrinion.scaling.act t (.X u)) =
    SlTwoTrinion.scaling.act t (pantsPerm σ (.X u))
  rw [SlTwoTrinion.scaling_act t (SlTwoTrinion.var_mem u), map_smul, h,
    SlTwoTrinion.scaling_act t (SlTwoTrinion.var_mem _)]

/-- **The field theory of `SL₂` has values in holomorphic symplectic varieties with scaling.**  Each
value has a scaling of its own that commutes with the groups; those of the two discs and of the
three-holed sphere are the scalings of `SL₂` times the slice and of `ℂ² ⊗ ℂ² ⊗ ℂ²`. -/
theorem exists_scaled_theory_specialLinear_two :
    ∃ Z : ∀ {M N : ClosedOrientedManifold 1}, (M ⟶ N) → HamiltonianAlgebra
        (fun _ : ConnectedComponents M.carrier ⊕ ConnectedComponents N.carrier ↦ specialLinear 2)
        True,
      HamiltonianAlgebra.IsReducedFieldTheory (fun {_ _} f ↦ (Z f).underlying) ∧
      HamiltonianAlgebra.IsCapValue Z capVariety ∧
      capVariety.IsIsomorphicAlong (Z (Hom.mk disc)) discBoundary ∧
      HamiltonianAlgebra.IsPantsValue Z trinionVariety := by
  have := _root_.SlTwo.smooth_functions
  obtain ⟨μ, hμ⟩ := exists_isNormalizedIntegral_specialLinearGroup 2
  obtain ⟨D, hθ, hC, hP⟩ :=
    exists_trinion_of_isCapCoordinates SlTwoCap.isSliceBundle SlTwoCap.isCapCoordinates
  obtain ⟨Z, hZ, hS, hval, hcap, hdisc, hpants⟩ := D.exists_theory_values hθ hμ
  have hs : ∀ {M N : ClosedOrientedManifold 1} (f : M ⟶ N), HasScaling (Z f) := fun {M N} f ↦ by
    obtain ⟨V, rfl⟩ := Hom.exists_rep f
    obtain ⟨s, hs⟩ := hasScaling_surfaceValue (F := D.family hμ) (hasScaling_family
      (hP ▸ ⟨SlTwoTrinion.scaling, trinionVariety.scale_act ⟨⟩, trinionVariety.scale_comoment ⟨⟩⟩)
      (hC ▸ ⟨_, isScaling_cap⟩) hμ) (hval V)
    have h : HasScaling (twist (D.family hμ).involution
        (twist (D.family hμ).involution (Z (Hom.mk V)) Sum.isRight) Sum.isRight) :=
      ⟨s, hs.twist _ _⟩
    exact h.of_isomorphic (twist_twist_self _ _ _)
  choose s hs h₁ h₂ using fun {M N : ClosedOrientedManifold 1} (f : M ⟶ N) ↦
    exists_isScaling_models (D := capVariety) trinionVariety_symm (hS f) (hs f)
  have hcap' : capVariety.underlying = D.cap := hC ▸ underlying_scaled _ _ isScaling_cap
  have hpants' : trinionVariety.underlying = D.pants := hP.symm
  refine ⟨fun {M N} f ↦ scaled (Z f) (hS f) (hs f), ?_,
    h₁ _ _ (hcap' ▸ hcap), h₁ _ _ (hcap' ▸ hdisc), h₂ _ _ (hpants' ▸ hpants)⟩
  simpa only [underlying_scaled] using hZ

end Supplements.MooreTachikawa
