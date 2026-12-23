/-
The cohomology ring of a power of an even sphere.
-/
import Canon.AlgebraicTopology.CohomologyRing
import Canon.Lemmas.Khovanov.ArcAlgebra.MergeAlong
import Canon.Lemmas.SingularCohomology.SphereTorusStep
import Mathlib.Algebra.DualNumber

/-!
# The cohomology ring of a power of an even sphere

If `x` is a sphere class of positive even degree of `S`, then for a finite `Q` the cohomology
ring of `Q → S` is the tensor power `⨂ q, R[ε]`, the `q`-th `ε` going to the pullback of `x` along
the `q`-th projection, and pulling back along composition with a map of index sets is merging of
tensor factors.

## Main definitions and results

* `AlgebraicTopology.IsSphereClass.torusHom`: the homomorphism.
* `AlgebraicTopology.IsSphereClass.torusHom_mergeHom`: naturality.
* `AlgebraicTopology.IsSphereClass.torusHom_bijective`: it is bijective.
-/

universe w

open DirectSum
open scoped DualNumber TensorProduct

noncomputable section

namespace AlgebraicTopology

variable {R : Type w} [CommRing R] {S : Type} [TopologicalSpace S] {d : ℕ}
  {x : singularCohomologyB R S R d} {e : S}

/-- The projection of a power to a factor. -/
abbrev evalMap (S : Type) [TopologicalSpace S] {Q : Type} (q : Q) : C(Q → S, S) :=
  ⟨fun g => g q, continuous_apply q⟩

/-- Composition with a map of index sets. -/
abbrev precompMap (S : Type) [TopologicalSpace S] {P Q : Type} (f : P → Q) :
    C(Q → S, P → S) :=
  ⟨fun g => g ∘ f, by fun_prop⟩

/-- The cohomology ring of a one-point space is the ring of coefficients. -/
theorem bijective_algebraMap_singularCohomology {X : Type} [TopologicalSpace X] [Subsingleton X]
    [Nonempty X] :
    Function.Bijective (algebraMap R (⨁ n, singularCohomologyB R X R n)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have : PathConnectedSpace X := ⟨⟨x₀⟩, fun x y => Subsingleton.elim x y ▸ Joined.refl x⟩
  have halg : ∀ r : R, algebraMap R (⨁ n, singularCohomologyB R X R n) r =
      DirectSum.of (fun n => singularCohomologyB R X R n) 0
        (Submodule.Quotient.mk (constantCocycle R X r)) := fun r => by
    rw [Algebra.algebraMap_eq_smul_one]
    refine (DirectSum.of_smul (M := fun n => singularCohomologyB R X R n) R 0 r _).symm.trans
      (congrArg _ ?_)
    refine (Submodule.Quotient.mk_smul _ r _).symm.trans (congrArg _ ?_)
    exact Subtype.ext (funext fun v => mul_one r)
  refine ⟨fun r r' h => mk_constantCocycle_injective
    (DirectSum.of_injective (β := fun n => singularCohomologyB R X R n) 0
      ((halg r).symm.trans (h.trans (halg r')))), fun c => ?_⟩
  induction c using DirectSum.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of n a =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨r, hr⟩ : ∃ r, Submodule.Quotient.mk (constantCocycle R X r) = a := by
        obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
        refine ⟨(φ : singularCochain X R 0) (SingularSimplex.vertexAt x₀), ?_⟩
        refine (singularCohomologyZeroEquivOfPathConnected R X R).injective ?_
        rw [singularCohomologyZeroEquivOfPathConnected_mk _ x₀,
          singularCohomologyZeroEquivOfPathConnected_mk _ x₀]
        rfl
      exact ⟨r, (halg r).trans (congrArg _ hr)⟩
    · have := subsingleton_singularCohomology_of_subsingleton R X R hn.ne'
      exact ⟨0, by rw [map_zero, Subsingleton.elim a 0, map_zero]⟩
  | add c₁ c₂ h₁ h₂ =>
    obtain ⟨r₁, rfl⟩ := h₁
    obtain ⟨r₂, rfl⟩ := h₂
    exact ⟨r₁ + r₂, map_add _ _ _⟩

namespace IsSphereClass

/-- The class of a factor, in the centre of the cohomology ring of the power. -/
def centralClass (_hx : IsSphereClass R d x e) (heven : Even d) {Q : Type} (q : Q) :
    Subalgebra.center R (⨁ n, singularCohomologyB R (Q → S) R n) :=
  ⟨DirectSum.of (fun n => singularCohomologyB R (Q → S) R n) d
      (singularCohomologyB.map R R d (evalMap S q) x),
    Subalgebra.mem_center_iff.2 fun b => (commute_of_even R heven _ b).eq.symm⟩

/-- The class of a factor is the pullback of the class. -/
theorem coe_centralClass (hx : IsSphereClass R d x e) (heven : Even d) {Q : Type} (q : Q) :
    (hx.centralClass heven q : ⨁ n, singularCohomologyB R (Q → S) R n) =
      singularCohomologyRingMap R (evalMap S q)
        (DirectSum.of (fun n => singularCohomologyB R S R n) d x) :=
  (singularCohomologyRingMap_of R _ d x).symm

/-- The homomorphism from the dual numbers given by the class of a factor. -/
def factorHom (hx : IsSphereClass R d x e) (heven : Even d) (hd : d ≠ 0) {Q : Type} (q : Q) :
    R[ε] →ₐ[R] Subalgebra.center R (⨁ n, singularCohomologyB R (Q → S) R n) :=
  DualNumber.lift ⟨(Algebra.ofId R _, hx.centralClass heven q), Subtype.ext (by
      rw [MulMemClass.coe_mul, coe_centralClass, ← map_mul, hx.of_mul_of_self hd, map_zero]
      rfl), fun _ => Commute.all _ _⟩

/-- The homomorphism from the tensor power of the dual numbers to the cohomology of the power. -/
def torusHom (hx : IsSphereClass R d x e) (heven : Even d) (hd : d ≠ 0) (Q : Type) [Fintype Q] :
    (⨂[R] _ : Q, R[ε]) →ₐ[R] ⨁ n, singularCohomologyB R (Q → S) R n :=
  (Subalgebra.center R (⨁ n, singularCohomologyB R (Q → S) R n)).val.comp <|
    PiTensorProduct.liftAlgHom
      ((MultilinearMap.mkPiAlgebra R Q
        (Subalgebra.center R (⨁ n, singularCohomologyB R (Q → S) R n))).compLinearMap
          fun q => (hx.factorHom heven hd q).toLinearMap)
      (by simp)
      (fun a b => by simp [Finset.prod_mul_distrib])

/-- The value on a pure tensor. -/
theorem torusHom_tprod (hx : IsSphereClass R d x e) (heven : Even d) (hd : d ≠ 0) {Q : Type}
    [Fintype Q] (y : Q → R[ε]) :
    hx.torusHom heven hd Q (PiTensorProduct.tprod R y) =
      ((∏ q, hx.factorHom heven hd q (y q) :
        Subalgebra.center R (⨁ n, singularCohomologyB R (Q → S) R n)) :
          ⨁ n, singularCohomologyB R (Q → S) R n) :=
  (congrArg Subtype.val (PiTensorProduct.lift.tprod
    (φ := (MultilinearMap.mkPiAlgebra R Q
      (Subalgebra.center R (⨁ n, singularCohomologyB R (Q → S) R n))).compLinearMap
        fun q => (hx.factorHom heven hd q).toLinearMap) y) :)

/-- The value on the `ε` of a factor. -/
theorem torusHom_single (hx : IsSphereClass R d x e) (heven : Even d) (hd : d ≠ 0) {Q : Type}
    [Fintype Q] [DecidableEq Q] (q : Q) :
    hx.torusHom heven hd Q
        (PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Q => R[ε]) q ε) =
      singularCohomologyRingMap R (evalMap S q)
        (DirectSum.of (fun n => singularCohomologyB R S R n) d x) := by
  rw [← hx.coe_centralClass heven q, PiTensorProduct.singleAlgHom_apply, torusHom_tprod,
    Finset.prod_eq_single q]
  · simp [factorHom]
  · intro p _ hp
    simp [Pi.mulSingle_eq_of_ne hp]
  · simp

/-- Pulling back along composition is merging of tensor factors. -/
theorem torusHom_mergeHom (hx : IsSphereClass R d x e) (heven : Even d) (hd : d ≠ 0) {P Q : Type}
    [Fintype P] [Fintype Q] [DecidableEq Q] (f : P → Q) (t : ⨂[R] _ : P, R[ε]) :
    hx.torusHom heven hd Q (ArcAlgebra.mergeHom R R[ε] f t) =
      singularCohomologyRingMap R (precompMap S f) (hx.torusHom heven hd P t) := by
  classical
  refine DFunLike.congr_fun (f := (hx.torusHom heven hd Q).comp (ArcAlgebra.mergeHom R R[ε] f))
    (g := (singularCohomologyRingMap R (precompMap S f)).comp (hx.torusHom heven hd P))
    (PiTensorProduct.algHom_ext fun p => DualNumber.algHom_ext ?_) t
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply,
    torusHom_single, singularCohomologyRingMap_map, ArcAlgebra.mergeHom_apply,
    PiTensorProduct.singleAlgHom_apply, ArcAlgebra.mergeAlong_apply_tprod, Finset.prod_eq_single p,
    MonoidHom.mulSingle_apply, Pi.mulSingle_eq_same, torusHom_single]
  · rfl
  · intro i _ hi
    rw [MonoidHom.mulSingle_apply, Pi.mulSingle_eq_of_ne hi, map_one]
  · simp

/-- Merging along a bijection is bijective. -/
theorem mergeHom_equiv_bijective {P Q : Type} [Fintype P] [Fintype Q] [DecidableEq P]
    [DecidableEq Q] (f : P ≃ Q) : Function.Bijective (ArcAlgebra.mergeHom R R[ε] f) := by
  refine ⟨Function.LeftInverse.injective (g := ArcAlgebra.mergeHom R R[ε] f.symm) fun t => ?_,
    Function.RightInverse.surjective (g := ArcAlgebra.mergeHom R R[ε] f.symm) fun t => ?_⟩
  · rw [ArcAlgebra.mergeHom_apply, ArcAlgebra.mergeHom_apply, ArcAlgebra.mergeAlong_mergeAlong,
      ArcAlgebra.mergeAlong_eq_self R R[ε] (f := f.symm ∘ f) f.symm_apply_apply]
  · rw [ArcAlgebra.mergeHom_apply, ArcAlgebra.mergeHom_apply, ArcAlgebra.mergeAlong_mergeAlong,
      ArcAlgebra.mergeAlong_eq_self R R[ε] (f := f ∘ f.symm) f.apply_symm_apply]

/-- Every tensor over `Option Q` is a combination of two tensors over `Q`. -/
theorem exists_option_eq {Q : Type} [Fintype Q] [DecidableEq Q] (t : ⨂[R] _ : Option Q, R[ε]) :
    ∃ a b : ⨂[R] _ : Q, R[ε],
      ArcAlgebra.mergeHom R R[ε] some a +
        ArcAlgebra.mergeHom R R[ε] some b *
          PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Option Q => R[ε]) none ε = t := by
  induction t using PiTensorProduct.induction_on with
  | smul_tprod r y =>
    set z := PiTensorProduct.tprod R (fun q => y (some q))
    obtain ⟨c₀, c₁, hn⟩ : ∃ c₀ c₁ : R, y none = c₀ • 1 + c₁ • ε :=
      ⟨(y none).fst, (y none).snd, by ext <;> simp⟩
    refine ⟨(r * c₀) • z, (r * c₁) • z, ?_⟩
    have hy : PiTensorProduct.tprod R y =
        PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Option Q => R[ε]) none (y none) *
          ArcAlgebra.mergeHom R R[ε] some z := by
      rw [ArcAlgebra.mergeHom_apply, ArcAlgebra.mergeAlong_apply_tprod]
      refine Eq.trans ?_ (Fintype.prod_option fun i => PiTensorProduct.singleAlgHom (R := R)
        (A := fun _ : Option Q => R[ε]) i (y i))
      have h : ∀ i, PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Option Q => R[ε]) i (y i) =
          PiTensorProduct.tprod R (Pi.mulSingle i (y i)) := fun i => rfl
      simp only [h]
      rw [← PiTensorProduct.tprod_prod, Finset.univ_prod_mulSingle]
    rw [hy, hn]
    simp only [map_add, map_smul, map_one, add_mul, smul_mul_assoc, one_mul, smul_add, smul_smul]
    rw [mul_comm (ArcAlgebra.mergeHom R R[ε] some z)]
  | add t₁ t₂ h₁ h₂ =>
    obtain ⟨a₁, b₁, rfl⟩ := h₁
    obtain ⟨a₂, b₂, rfl⟩ := h₂
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    rw [map_add, map_add, add_mul, add_add_add_comm]

/-- The homomorphism to the cohomology of a power of an even sphere is bijective. -/
theorem torusHom_bijective (hx : IsSphereClass R d x e) (heven : Even d) (hd : d ≠ 0) (Q : Type)
    [Fintype Q] : Function.Bijective (hx.torusHom heven hd Q) := by
  classical
  refine Fintype.induction_empty_option (P := fun Q _ =>
    Function.Bijective (hx.torusHom heven hd Q)) ?_ ?_ ?_ Q
  · intro P Q _ f ih
    let i : Fintype P := Fintype.ofEquiv Q f.symm
    have hP := ih
    have h := (singularCohomologyRingMap_bijective R
      (Homeomorph.piCongrLeft (Y := fun _ : Q => S) f).symm.toHomotopyEquiv).comp hP
    have e' : ((Homeomorph.piCongrLeft (Y := fun _ : Q => S) f).symm.toHomotopyEquiv.toFun :
        C(Q → S, P → S)) = precompMap S f := rfl
    rw [e'] at h
    have hcomp : hx.torusHom heven hd Q ∘ ArcAlgebra.mergeHom R R[ε] f =
        singularCohomologyRingMap R (precompMap S f) ∘ hx.torusHom heven hd P :=
      funext fun t => hx.torusHom_mergeHom heven hd f t
    rw [← hcomp] at h
    exact (Function.Bijective.of_comp_iff _ (mergeHom_equiv_bijective f)).1 h
  · have h1 : Function.Bijective (algebraMap R (⨁ n, singularCohomologyB R (PEmpty → S) R n)) :=
      bijective_algebraMap_singularCohomology
    have h2 : Function.Bijective
        (Algebra.linearMap R (⨂[R] _ : (PEmpty : Type), DualNumber R)) := by
      refine (Function.Bijective.of_comp_iff'
        (PiTensorProduct.isEmptyEquiv (PEmpty : Type)).bijective _).1 ?_
      convert Function.bijective_id using 1
      funext r
      simp [Algebra.algebraMap_eq_smul_one, PiTensorProduct.one_def]
    refine (Function.Bijective.of_comp_iff _ h2).1 ?_
    convert h1 using 1
    exact funext fun r => AlgHom.commutes _ r
  · intro Q _ ih
    let h : C(Option Q → S, (Q → S) × S) := ⟨fun g => (fun q => g (some q), g none), by fun_prop⟩
    let k : C((Q → S) × S, Option Q → S) := ⟨fun p o => o.elim p.2 p.1, by
      refine continuous_pi fun o => ?_
      cases o <;> simp only [Option.elim] <;> fun_prop⟩
    have hhk : k.comp h = ContinuousMap.id _ := by
      ext g o
      cases o <;> rfl
    have hkh : h.comp k = ContinuousMap.id _ := rfl
    have hbij : Function.Bijective (singularCohomologyRingMap R h) :=
      singularCohomologyRingMap_bijective R
        ⟨h, k, hhk ▸ ContinuousMap.Homotopic.refl _, hkh ▸ ContinuousMap.Homotopic.refl _⟩
    have key : ∀ a b : ⨂[R] _ : Q, R[ε],
        hx.torusHom heven hd (Option Q) (ArcAlgebra.mergeHom R R[ε] some a +
          ArcAlgebra.mergeHom R R[ε] some b *
            PiTensorProduct.singleAlgHom (R := R) (A := fun _ : Option Q => R[ε]) none ε) =
        singularCohomologyRingMap R h
          (singularCohomologyRingMap R (prodProjFst (Q → S) S) (hx.torusHom heven hd Q a) +
            singularCohomologyRingMap R (prodProjFst (Q → S) S) (hx.torusHom heven hd Q b) *
              singularCohomologyRingMap R (prodProjSnd (Q → S) S)
                (DirectSum.of (fun n => singularCohomologyB R S R n) d x)) := by
      intro a b
      rw [map_add, map_mul, torusHom_mergeHom, torusHom_mergeHom, torusHom_single, map_add,
        map_mul, singularCohomologyRingMap_map, singularCohomologyRingMap_map,
        singularCohomologyRingMap_map]
      rfl
    constructor
    · refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
      obtain ⟨a, b, rfl⟩ := exists_option_eq t
      rw [key] at ht
      obtain ⟨ha, hb⟩ := hx.ring_eq_zero (Q → S)
        ((injective_iff_map_eq_zero _).1 hbij.1 _ ht)
      rw [(injective_iff_map_eq_zero _).1 ih.1 _ ha, (injective_iff_map_eq_zero _).1 ih.1 _ hb,
        map_zero, zero_mul, add_zero]
    · intro γ
      obtain ⟨δ, rfl⟩ := hbij.2 γ
      obtain ⟨a, b, rfl⟩ := hx.exists_ring_eq (Q → S) δ
      obtain ⟨a, rfl⟩ := ih.2 a
      obtain ⟨b, rfl⟩ := ih.2 b
      exact ⟨_, key a b⟩


end IsSphereClass

end AlgebraicTopology
