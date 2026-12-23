/-
The transparent objects of `Rep_q(G)` when the small quantum group is factorizable.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.Monodromy
import Canon.QuantumGroup.FrobeniusAdjunction
import Canon.Lemmas.TensorCat.Centralizer

/-!
# The Müger centre of `Rep_q(G)`

If the small quantum group with the R-matrix of the data `D` is factorizable then the objects of
`Rep_q(G)` with trivial double braiding with every object are those on which the small quantum
group acts by its counit, the pull-backs along the quantum Frobenius homomorphism.

## Main results

* `Supplements.SmallHopf.essImage_frobeniusPullback_iff`: the pull-backs are the objects that the
  small quantum group fixes.
* `Supplements.SmallHopf.mugerCenter_iff_essImage`: the Müger centre consists of the pull-backs.
-/

open CategoryTheory MonoidalCategory TensorProduct QuantumGroup ChainFactorization
open StatementNotions StatementNotions.SmallHopf

noncomputable section

namespace Supplements.SmallHopf

/-- **The pull-backs along the quantum Frobenius homomorphism** are the objects on which the small
quantum group acts by its counit. -/
theorem essImage_frobeniusPullback_iff {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}
    (hq : G.IsFrobeniusOrder q) (X : LocallyFiniteLusztigRep G ℂ q) :
    (ReductiveDatum.frobeniusPullback hq).essImage X ↔ X.obj.smallInvariants = ⊤ := by
  constructor
  · rintro ⟨V, ⟨i⟩⟩
    refine Submodule.eq_top_iff'.2 fun x a ha => ?_
    have h1 (y : X.obj.V) : i.hom.hom.1 (i.inv.hom.1 y) = y :=
      LinearMap.congr_fun (congrArg (fun f => f.hom.1) i.inv_hom_id) y
    have h2 := ReductiveDatum.mem_smallInvariants_pullback hq V (i.inv.hom.1 x) a ha
    have h3 := LinearMap.congr_fun (i.hom.hom.2.1 a) (i.inv.hom.1 x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, h1, h2, map_smul, h1] at h3
    exact h3.symm
  · intro h
    let f := (ReductiveDatum.pullbackPushforwardAdjunction hq).counit.app X
    have hf : Function.Bijective f.hom.1 :=
      ⟨Subtype.val_injective, fun x => ⟨⟨x, h.ge Submodule.mem_top⟩, rfl⟩⟩
    refine ⟨_, ⟨ObjectProperty.isoMk _ (LusztigRep.isoOfLinearEquiv (.ofBijective f.hom.1 hf)
      f.hom.2.1 f.hom.2.2 fun x w hw => ?_)⟩⟩
    obtain ⟨v, hv, rfl⟩ := Submodule.le_of_le_of_iSupIndep
      (A := fun x => Submodule.map f.hom.1 (LusztigRep.weight _ x))
      (fun x => Submodule.map_le_iff_le_comap.2 (f.hom.2.2 x))
      (by rw [← Submodule.map_iSup, LusztigRep.iSup_weight, Submodule.map_top,
        LinearMap.range_eq_top.2 hf.2]) X.obj.iSupIndep_weight x hw
    exact ((LinearEquiv.ofBijective f.hom.1 hf).symm_apply_apply v).symm ▸ hv

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}
  {R : SmallHopf G q ⊗[ℂ] SmallHopf G q}

/-- A vector with trivial monodromy with a faithful object is fixed by a factorizable small quantum
group. -/
theorem mem_smallInvariants_of_monodromy (hF : Hopf.IsFactorizable ℂ R)
    {P : FreeLusztigRep G ℂ q} (hP : Function.Injective (rep P)) (A : FreeLusztigRep G ℂ q)
    {a : A.obj.V} (h : ∀ w : P.obj.V,
      pairRep (rep P) (rep A) (TensorProduct.comm ℂ _ _ R * R) (w ⊗ₜ[ℂ] a) = w ⊗ₜ[ℂ] a) :
    a ∈ A.obj.smallInvariants := by
  have hg (f : Module.Dual ℂ A.obj.V) :
      f ∘ₗ LinearMap.applyₗ a ∘ₗ (rep A).toLinearMap = f a • Coalgebra.counit := by
    refine hF.bijective.1 (Eq.trans (hP (LinearMap.ext fun w => ?_))
      ((map_smul (Hopf.contractSnd ℂ (TensorProduct.comm ℂ _ _ R * R)) (f a) _).trans
        (congrArg (f a • ·) hF.contractSnd_monodromy_counit)).symm)
    refine (apply_contractSnd (rep P) (rep A) f w a _).trans ?_
    rw [h, map_smul, map_one, LinearMap.smul_apply, Module.End.one_apply, LinearMap.lTensor_tmul,
      TensorProduct.rid_tmul]
  intro b hb
  refine sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun f => ?_)
  have h1 := LinearMap.congr_fun (hg f) (Ideal.Quotient.mk (kernel G q) ⟨b, hb⟩)
  rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul, mul_comm, counit_coe G q ⟨b, hb⟩]
  exact h1

/-- The action of a tensor with its legs exchanged. -/
theorem pairRep_comm_apply {k H V W : Type*} [Field k] [Ring H] [Algebra k H] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (ρ : H →ₐ[k] Module.End k V)
    (σ : H →ₐ[k] Module.End k W) (X : H ⊗[k] H) (t : V ⊗[k] W) :
    pairRep ρ σ (TensorProduct.comm k H H X) t =
      TensorProduct.comm k W V (pairRep σ ρ X (TensorProduct.comm k V W t)) := by
  induction t with
  | zero => simp
  | add t t' h h' => simp only [map_add, h, h']
  | tmul v w =>
    induction X with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | tmul x y => rfl

variable [hq : Fact (G.IsFrobeniusOrder q)]

/-- A factorizable small quantum group fixes the objects of the Müger centre. -/
theorem smallInvariants_eq_top_of_mugerCenter
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    (hF : Hopf.IsFactorizable ℂ R) {X : LocallyFiniteLusztigRep G ℂ q}
    (hX : letI := FurtherNotions.ModuliAlgebra.braided D
      TensorCat.mugerCenter (LocallyFiniteLusztigRep G ℂ q) X) : X.obj.smallInvariants = ⊤ := by
  let _ := FurtherNotions.ModuliAlgebra.braided D
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  let Y : LocallyFiniteLusztigRep G ℂ q :=
    ⟨P.obj, FurtherNotions.ModuliAlgebra.isLocallyFiniteDim_free P⟩
  have h1 : (β_ Y X).hom ≫ (β_ X Y).hom = 𝟙 (Y ⊗ X) := (hX Y trivial).symm
  obtain ⟨A, g, hg, h2⟩ := FurtherNotions.ModuliAlgebra.exists_free_hom X {x}
  obtain ⟨a, rfl⟩ := h2 _ (Finset.mem_singleton_self _)
  have h3 : a ∈ A.obj.smallInvariants := by
    refine mem_smallInvariants_of_monodromy hF hP A fun w => ?_
    refine Module.Flat.lTensor_preserves_injective_linearMap (M := P.obj.V) g.1 hg ?_
    have h4 := congrArg (fun f => f.hom.1 (w ⊗ₜ[ℂ] g.1 a)) h1
    have h5 := FurtherNotions.ModuliAlgebra.braiding_map D (X := Y) (Y := X) (𝟙 P.obj) g (w ⊗ₜ[ℂ] a)
    have h6 := FurtherNotions.ModuliAlgebra.braiding_map D (X := X) (Y := Y) g (𝟙 P.obj)
      (TensorProduct.comm ℂ _ _ (rMatrix D P A (w ⊗ₜ[ℂ] a)))
    have h7 : pairRep (rep P) (rep A) (TensorProduct.comm ℂ _ _ R * R) (w ⊗ₜ[ℂ] a) =
        TensorProduct.comm ℂ _ _ (rMatrix D A P
          (TensorProduct.comm ℂ _ _ (rMatrix D P A (w ⊗ₜ[ℂ] a)))) := by
      rw [map_mul, Module.End.mul_apply, pairRep_comm_apply]
      rw [show pairRep (rep P) (rep A) R = rMatrix D P A from hR P A,
        show pairRep (rep A) (rep P) R = rMatrix D A P from hR A P]
    rw [h7]
    refine Eq.trans ?_ h4
    exact (h6.symm.trans (congrArg (β_ X Y).hom.hom.1 h5.symm))
  intro b hb
  refine (LinearMap.congr_fun (g.2.1 b) a).symm.trans ?_
  rw [LinearMap.comp_apply, h3 b hb, map_smul]

/-- An object that the small quantum group fixes is in the Müger centre. -/
theorem mugerCenter_of_smallInvariants_eq_top (hr : D.qRoot ^ orderOf q = 1)
    {X : LocallyFiniteLusztigRep G ℂ q} (hX : X.obj.smallInvariants = ⊤) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    TensorCat.mugerCenter (LocallyFiniteLusztigRep G ℂ q) X := by
  let _ := FurtherNotions.ModuliAlgebra.braided D
  intro Y _
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (TensorProduct.ext' fun v w => ?_))
  have h1 := ReductiveDatum.braiding_tmul_left hq.1 hr X Y (hX.ge (Submodule.mem_top (x := v))) w
  have h2 := ReductiveDatum.braiding_tmul_right hq.1 hr Y X w (hX.ge (Submodule.mem_top (x := v)))
  exact (congrArg (β_ Y X).hom.hom.1 h1).trans h2

/-- **The Müger centre of `Rep_q(G)`** consists of the pull-backs along the quantum Frobenius
homomorphism when the small quantum group is factorizable. -/
theorem mugerCenter_iff_essImage (hr : D.qRoot ^ orderOf q = 1)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W)
    (hF : Hopf.IsFactorizable ℂ R) (X : LocallyFiniteLusztigRep G ℂ q) :
    letI := FurtherNotions.ModuliAlgebra.braided D
    TensorCat.mugerCenter (LocallyFiniteLusztigRep G ℂ q) X ↔
      (ReductiveDatum.frobeniusPullback hq.1).essImage X :=
  Iff.trans ⟨smallInvariants_eq_top_of_mugerCenter hR hF, mugerCenter_of_smallInvariants_eq_top hr⟩
    (essImage_frobeniusPullback_iff hq.1 X).symm

end Supplements.SmallHopf
