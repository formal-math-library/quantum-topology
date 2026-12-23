/-
Scalings of products and contractions of Hamiltonian algebras.
-/
import Canon.Lemmas.AffineGroup.Smooth
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Contraction.Twisted
import Canon.Lemmas.InvariantTheory.Comodule.Residual
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.Existence
import Canon.FurtherTheorems.MooreTachikawa.ScalingProduct

/-!
# Scalings of Hamiltonian algebras

An action of `ℂ^×` on a Hamiltonian algebra that scales the bracket, commutes with the groups and
gives the comoment maps the weight of the symplectic form passes to isomorphic algebras, products,
twists and contractions.

## Main definitions

* `Supplements.MooreTachikawa.IsScaling X s`: the scaling `s` of the bracket of `X` is compatible
  with the groups.

## Main results

* `Supplements.MooreTachikawa.IsScaling.contraction`: a contraction has a scaling.
-/

noncomputable section

open TensorProduct HopfAlgebra RightComodule GarsideBaxter.MooreTachikawa
open LaurentPolynomial (T)
open FurtherTheorems.MooreTachikawa (Scaling map_map_comm)
open HamiltonianAlgebra (isomorphic_iff)

namespace Supplements.MooreTachikawa

/-- A scaling passes to an algebra that is the image of a stable subalgebra, with the induced
bracket. -/
theorem exists_scaling_of_surjective {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B]
    [Algebra ℂ B] {P : PoissonAlgebra ℂ A} {Q : PoissonAlgebra ℂ B} (s : Scaling P)
    {S : Subalgebra ℂ A} {π : S →ₐ[ℂ] B} (hπ : Function.Surjective π)
    (hS : ∀ t, ∀ x ∈ S, s.act t x ∈ S)
    (h0 : ∀ t (x : S), π x = 0 → π ⟨s.act t x, hS t x x.2⟩ = 0)
    (hbr : ∀ x y : S, ∃ r : S, (r : A) = P.bracket x y ∧ π r = Q.bracket (π x) (π y)) :
    ∃ c : Scaling Q, ∀ t (x : S), c.act t (π x) = π ⟨s.act t x, hS t x x.2⟩ := by
  have := smooth_of_finiteType_of_charZero ℂ (LaurentPolynomial ℂ)
  have hst : s.coaction.IsStable (Subalgebra.toSubmodule S) :=
    isStable_of_forall_point fun t x hx ↦ hS t x hx
  let R := s.isAlgebraCoaction.restrict S hst
  have hR := s.isAlgebraCoaction.isAlgebraCoaction_restrict S hst
  have hRact : ∀ t x, R.reynolds (AlgHom.toLinearMap t) x = ⟨s.act t x, hS t x x.2⟩ := fun t x ↦
    Subtype.ext ((s.isAlgebraCoaction.isEquivariant_val S hst).reynolds_apply _ x)
  have hK : R.IsStable ((RingHom.ker π).restrictScalars ℂ) :=
    isStable_of_forall_point fun t x hx ↦ by rw [hRact]; exact h0 t x hx
  let e := Ideal.quotientKerAlgEquivOfSurjective hπ
  let ρ : B →ₐ[ℂ] B ⊗[ℂ] LaurentPolynomial ℂ :=
    (Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℂ _)).comp
      ((hR.quotientAlgHom _ hK).comp e.symm.toAlgHom)
  have hρ : π.toLinearMap.rTensor (LaurentPolynomial ℂ) ∘ₗ R.coact =
      ρ.toLinearMap ∘ₗ π.toLinearMap := LinearMap.ext fun x ↦ by
    have he : e.symm (π x) = Ideal.Quotient.mkₐ ℂ (RingHom.ker π) x :=
      e.symm_apply_eq.2 (Ideal.quotientKerAlgEquivOfSurjective_mk hπ x).symm
    show _ = Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℂ _)
      (hR.quotientAlgHom _ hK (e.symm (π x)))
    rw [he]
    show π.toLinearMap.rTensor _ (R.coact x) = Algebra.TensorProduct.map e.toAlgHom (AlgHom.id ℂ _)
      (Algebra.TensorProduct.map (Ideal.Quotient.mkₐ ℂ _) (AlgHom.id ℂ _) (R.coact x))
    induction R.coact x using TensorProduct.induction_on with
    | zero => simp
    | add u v hu hv => simp only [map_add, hu, hv]
    | tmul u v => rfl
  have hlaws := laws_apply_of_intertwine R π.toLinearMap ρ.toLinearMap hρ
  let C : RightComodule ℂ (LaurentPolynomial ℂ) B := .ofAlgHom ρ
    (LinearMap.ext fun b ↦ by obtain ⟨x, rfl⟩ := hπ b; exact (hlaws x).1)
    (LinearMap.ext fun b ↦ by obtain ⟨x, rfl⟩ := hπ b; exact (hlaws x).2)
  have hC : C.IsAlgebraCoaction := isAlgebraCoaction_ofAlgHom _ _
  have hE : R.IsEquivariant C π.toLinearMap := hρ
  have hact : ∀ t (x : S), hC.point t (π x) = π ⟨s.act t x, hS t x x.2⟩ := fun t x ↦
    (hC.point_apply t _).trans ((hE.reynolds_apply _ x).symm.trans (congrArg π (hRact t x)))
  obtain ⟨c, hc⟩ := Scaling.exists_of_point (P := Q) hC fun t a b ↦ by
    obtain ⟨x, rfl⟩ := hπ a
    obtain ⟨y, rfl⟩ := hπ b
    obtain ⟨r, hr, hr'⟩ := hbr x y
    obtain ⟨r', hs, hs'⟩ := hbr ⟨s.act t x, hS t x x.2⟩ ⟨s.act t y, hS t y y.2⟩
    rw [← hr', hact, hact, hact, ← hs', ← map_smul]
    refine congrArg π (Subtype.ext ?_)
    rw [hs, ← s.act_bracket, ← hr]
    rfl
  exact ⟨c, fun t x ↦ by rw [hc, hact]⟩

/-- The scaling `s` of the bracket of `X` commutes with the groups and gives the comoment maps the
weight of the symplectic form. -/
structure IsScaling {ι : Type} {K : ι → ComplexAlgebraicGroup} (X : HamiltonianAlgebra K)
    (s : Scaling X.poisson) : Prop where
  /-- The scaling commutes with the groups. -/
  act_act : ∀ i t g x, s.act t ((X.action i).act g x) = (X.action i).act g (s.act t x)
  /-- The comoment maps have weight two. -/
  act_comoment : ∀ i t ξ, s.act t ((X.action i).comoment ξ) = t (T 2) • (X.action i).comoment ξ

namespace IsScaling

/-- A scaling passes along an isomorphism. -/
theorem exists_of_algEquiv {ι : Type} {K : ι → ComplexAlgebraicGroup} {X Y : HamiltonianAlgebra K}
    {s : Scaling X.poisson} (hs : IsScaling X s) (e : X.carrier ≃ₐ[ℂ] Y.carrier)
    (he : ∀ a b, e (X.poisson.bracket a b) = Y.poisson.bracket (e a) (e b))
    (hact : ∀ i g a, e ((X.action i).act g a) = (Y.action i).act g (e a))
    (hmom : ∀ i ξ, e ((X.action i).comoment ξ) = (Y.action i).comoment ξ) :
    ∃ t : Scaling Y.poisson, IsScaling Y t ∧ ∀ z x, e (s.act z x) = t.act z (e x) := by
  obtain ⟨t, ht⟩ := exists_scaling_of_surjective (Q := Y.poisson) s
    (π := e.toAlgHom.comp (⊤ : Subalgebra ℂ X.carrier).val)
    (fun y ↦ ⟨⟨e.symm y, Algebra.mem_top⟩, e.apply_symm_apply y⟩) (fun _ _ _ ↦ Algebra.mem_top)
    (fun z x hx ↦ by
      have hx : (x : X.carrier) = 0 := (map_eq_zero_iff e e.injective).1 hx
      show e (s.act z x) = 0
      rw [hx, map_zero, map_zero])
    fun x y ↦ ⟨⟨_, Algebra.mem_top⟩, rfl, he x y⟩
  have ht : ∀ z x, e (s.act z x) = t.act z (e x) := fun z x ↦ (ht z ⟨x, Algebra.mem_top⟩).symm
  refine ⟨t, ⟨fun i z g y ↦ ?_, fun i z ξ ↦ ?_⟩, ht⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    rw [← hact, ← ht, hs.act_act, hact, ht]
  · rw [← hmom, ← ht, hs.act_comoment, map_smul]

variable {G : ComplexAlgebraicGroup} {α β κ : Type} {X : HamiltonianAlgebra fun _ : α ↦ G}
  {s : Scaling X.poisson}

/-- A scaling of a relabelled algebra. -/
theorem reindex (hs : IsScaling X s) (σ : β ≃ α) : IsScaling (X.reindex σ) s :=
  ⟨fun i ↦ hs.1 (σ i), fun i ↦ hs.2 (σ i)⟩

/-- A scaling of a twisted algebra. -/
theorem twist (hs : IsScaling X s) (θ : GroupInvolution G) (t : α → Bool) :
    IsScaling (GarsideBaxter.MooreTachikawa.twist θ X t) s := by
  refine ⟨fun i z g x ↦ ?_, fun i z ξ ↦ ?_⟩
  · simp only [twistIf_act]
    exact hs.1 i z _ x
  · simp only [twistIf_comoment]
    exact hs.2 i z _

/-- The diagonal scaling of a product. -/
theorem prod (hs : IsScaling X s) {Y : HamiltonianAlgebra fun _ : β ↦ G} {t : Scaling Y.poisson}
    (ht : IsScaling Y t) : IsScaling (GarsideBaxter.MooreTachikawa.prod X Y) (s.prod t) := by
  let σ : Scaling (X.poisson.tensorProduct Y.poisson) := s.prod t
  have hσ : ∀ z u, σ.act z u = Algebra.TensorProduct.map (s.act z) (t.act z) u := fun z u ↦
    DFunLike.congr_fun (s.prod_act t z) u
  have hl : ∀ a g (u : X.carrier ⊗[ℂ] Y.carrier),
      ((GarsideBaxter.MooreTachikawa.prod X Y).action (.inl a)).act g u =
        Algebra.TensorProduct.map ((X.action a).act g) (AlgHom.id ℂ Y.carrier) u := fun a g u ↦
    DFunLike.congr_fun (prod_act_inl a g) u
  have hr : ∀ b g (u : X.carrier ⊗[ℂ] Y.carrier),
      ((GarsideBaxter.MooreTachikawa.prod X Y).action (.inr b)).act g u =
        Algebra.TensorProduct.map (AlgHom.id ℂ X.carrier) ((Y.action b).act g) u := fun b g u ↦
    DFunLike.congr_fun (prod_act_inr b g) u
  refine ⟨?_, ?_⟩
  · rintro (a | b) z g (u : X.carrier ⊗[ℂ] Y.carrier)
    · refine (congrArg (σ.act z) (hl a g u)).trans (Eq.trans ?_ (hl a g (σ.act z u)).symm)
      rw [hσ, hσ]
      exact map_map_comm (hs.act_act a z g) (fun _ ↦ by rfl) u
    · refine (congrArg (σ.act z) (hr b g u)).trans (Eq.trans ?_ (hr b g (σ.act z u)).symm)
      rw [hσ, hσ]
      exact map_map_comm (fun _ ↦ by rfl) (ht.act_act b z g) u
  · rintro (a | b) z ξ
    · refine (congrArg (σ.act z) (prod_comoment_inl a ξ)).trans (Eq.trans ?_
        (congrArg (z (T 2) • ·) (prod_comoment_inl a ξ)).symm)
      rw [hσ, Algebra.TensorProduct.map_tmul, map_one, hs.act_comoment]
      exact smul_tmul' _ _ _
    · refine (congrArg (σ.act z) (prod_comoment_inr b ξ)).trans (Eq.trans ?_
        (congrArg (z (T 2) • ·) (prod_comoment_inr b ξ)).symm)
      rw [hσ, Algebra.TensorProduct.map_tmul, map_one, ht.act_comoment]
      exact tmul_smul _ _ _

/-- A contraction has the induced scaling. -/
theorem contraction (hs : IsScaling X s) {i j : κ → α} {e : β → α}
    {Z : HamiltonianAlgebra fun _ : β ↦ G} (h : IsContraction X i j e Z) :
    ∃ t : Scaling Z.poisson, IsScaling Z t := by
  obtain ⟨π, hπ⟩ := h
  have hS : ∀ z, ∀ x ∈ pairInvariants X i j, s.act z x ∈ pairInvariants X i j := fun z x hx ↦
    mem_pairInvariants.2 fun k g ↦ by
      rw [pairAct, AlgHom.comp_apply, ← hs.act_act, ← hs.act_act]
      exact congrArg _ (mem_pairInvariants.1 hx k g)
  have hI : ∀ z, ∀ x ∈ pairIdeal X i j, s.act z x ∈ pairIdeal X i j := fun z x hx ↦
    have : pairIdeal X i j ≤ (pairIdeal X i j).comap (s.act z) := Ideal.span_le.2 (by
      rintro _ ⟨p, rfl⟩
      show s.act z _ ∈ pairIdeal X i j
      rw [map_add, hs.act_comoment, hs.act_comoment, ← smul_add, Algebra.smul_def]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨p, rfl⟩))
    this hx
  obtain ⟨t, ht⟩ := exists_scaling_of_surjective (Q := Z.poisson) s hπ.isInvariantQuotient.1 hS
    (fun z x hx ↦ (hπ.isInvariantQuotient.2 _).2
      (map_mem_radical (I := pairIdeal X i j) (s.act z) (hI z)
        ((hπ.isInvariantQuotient.2 x).1 hx))) hπ.bracket
  refine ⟨t, ⟨fun b z g a ↦ ?_, fun b z ξ ↦ ?_⟩⟩
  · obtain ⟨x, rfl⟩ := hπ.isInvariantQuotient.1 a
    obtain ⟨r, hr, hr'⟩ := hπ.act b g x
    obtain ⟨q, hq, hq'⟩ := hπ.act b g ⟨s.act z x, hS z x x.2⟩
    rw [← hr', ht, ht, ← hq']
    exact congrArg π (Subtype.ext ((congrArg _ hr).trans ((hs.act_act _ z g _).trans hq.symm)))
  · obtain ⟨r, hr, hr'⟩ := hπ.comoment b ξ
    rw [← hr', ht, ← map_smul]
    exact congrArg π (Subtype.ext ((congrArg _ hr).trans ((hs.act_comoment _ z ξ).trans
      (congrArg _ hr.symm))))

end IsScaling

end Supplements.MooreTachikawa
