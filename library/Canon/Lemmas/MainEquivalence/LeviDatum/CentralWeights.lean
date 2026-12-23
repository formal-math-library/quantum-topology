import Canon.Lemmas.MainEquivalence.DeepBundles.LeviCentre
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.Lemmas.MainEquivalence.ParabolicComodules.Weights
import Canon.MainEquivalence.ParabolicLevel

/-!
# Weights of the centre of a Levi subgroup

Let `l` be a one-parameter group of a torus in an affine group, `P` its attractor and `M` the
subgroup of its fixed points.  In `M` the one-parameter group is central, so it acts on a simple
representation of `M` with one weight.  Hence the representations of `P` with weights at most `w`
are built by extensions from simple representations of `M` with one weight at most `w`.

## Main results

* `MainEquivalence.IsLeviDatum.commute`: the one-parameter group is central.
* `MainEquivalence.IsLeviDatum.exists_hasWeight`: simple representations have one weight.
* `MainEquivalence.IsLeviDatum.prop_of_hasWeightsLE`: representations with bounded weights.
-/

noncomputable section

universe u

open CategoryTheory Limits HopfAlgebra PositiveGradedBialgebra SatakeTheory.Parabolic DerivedGeometry
  LanglandsSpectral
open scoped TensorProduct

namespace MainEquivalence

/-- The weights of a quotient representation are weights of the representation. -/
theorem HasWeightsLE.of_surjective {k A : Type u} [Field k] [CommRing A] [Bialgebra k A]
    {ψ : A →ₐc[k] AddMonoidAlgebra k ℤ} {w : ℤ} {M N : Comod.{u, u, u} k A}
    (hM : HasWeightsLE ψ w M) {f : M ⟶ N} (hf : Function.Surjective (Comod.Hom.toLinearMap f)) :
    HasWeightsLE ψ w N := fun n hn v => by
  obtain ⟨m, rfl⟩ := hf v
  rw [Comod.Hom.comm_apply, ← DerivedGeometry.ComoduleComplex.lTensor_rTensor, hM n hn, map_zero]

variable {k H Λ A B : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ} {π : H →ₐc[k] A} {ι : A →ₐc[k] B}
  {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} (hD : IsLeviDatum φ l π ι ρ ζ)

include hD

/-- The one-parameter group of a Levi datum is central in the Levi subgroup. -/
theorem IsLeviDatum.commute {S : Type u} [CommRing S] [Algebra k S]
    (t : Points k B S) (z : AddMonoidAlgebra k ℤ →ₐ[k] S) :
    Commute t (Points.ofAlgHom k B (z.comp (ζ : B →ₐ[k] AddMonoidAlgebra k ℤ))) := by
  obtain ⟨-, e, -, he, -⟩ := hD.exists_bialgEquiv
  let L := H ⧸ fixedIdeal (innerAction φ) l
  let e₁ : L →ₐc[k] B := e
  let e₂ : B →ₐc[k] L := e.symm
  let χ : Multiplicative Λ →* S :=
    ((AddMonoidAlgebra.lift k S ℤ).symm z).comp (AddMonoidHom.toMultiplicative l)
  have hχ (x : Λ) (hx : l x = 0) : χ (Multiplicative.ofAdd x) = 1 := by
    refine (congrArg (fun n : ℤ => z (AddMonoidAlgebra.single n 1)) hx).trans ?_
    rw [← AddMonoidAlgebra.one_def, map_one]
  have h := (isCentralPoint_torusPoint_of_forall φ l hχ S (AlgHom.id k S)
    (pointsPrecomp e₁ (.of k S) t)).map (pointsPrecomp e₂ (.of k S))
  have h₁ : pointsPrecomp e₂ (.of k S) (pointsPrecomp e₁ (.of k S) t) = t :=
    Units.ext (WithConv.ext (AlgHom.ext fun b => congrArg (pointHom t) (e.apply_symm_apply b)))
  rw [h₁] at h
  refine (congrArg (Commute t) (Units.ext (WithConv.ext (AlgHom.ext fun b => ?_)))).mp h
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e.symm b)
  have hb : ζ b = AddMonoidAlgebra.mapDomainBialgHom k l (φ a) := by
    rw [← e.apply_symm_apply b, ← ha, he]
    exact DFunLike.congr_fun hD.comp_comp_eq a
  change AddMonoidAlgebra.lift k S Λ χ (leviTorus φ l (e.symm b)) = z (ζ b)
  rw [hb, ← ha]
  have h₂ : AddMonoidAlgebra.lift k S Λ χ =
      z.comp (AddMonoidAlgebra.mapDomainBialgHom k l : AddMonoidAlgebra k Λ →ₐ[k] _) :=
    algHom_ext_single fun x => by
      simp [χ]
  exact DFunLike.congr_fun h₂ (φ a)

/-- The one-parameter group of a Levi datum acts on the representations of the Levi subgroup by
endomorphisms. -/
theorem IsLeviDatum.act_comp_act_weightFunctional (V : FDComod k B) (ξ : B →ₗ[k] k) (n : ℤ) :
    FDComod.act ξ V ∘ₗ FDComod.act (FDComod.weightFunctional ζ n) V =
      FDComod.act (FDComod.weightFunctional ζ n) V ∘ₗ FDComod.act ξ V := by
  rw [FDComod.act_comp_act, FDComod.act_comp_act]
  refine congrArg (FDComod.act · V) (LinearMap.ext fun b => ?_)
  let K := AddMonoidAlgebra k ℤ
  let x : Points k B (B ⊗[k] K) := Points.ofAlgHom k B Algebra.TensorProduct.includeLeft
  let z : Points k B (B ⊗[k] K) := Points.ofAlgHom k B
    ((Algebra.TensorProduct.includeRight : K →ₐ[k] B ⊗[k] K).comp (ζ : B →ₐ[k] K))
  let c : K →ₗ[k] k := Finsupp.lapply n ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv k).toLinearMap
  let F : B ⊗[k] K →ₗ[k] k := LinearMap.mul' k k ∘ₗ TensorProduct.map ξ c
  have h₁ (y : B ⊗[k] B) : F (Algebra.TensorProduct.lift (pointHom x) (pointHom z)
      (fun _ _ => Commute.all _ _) y) =
        LinearMap.mul' k k (TensorProduct.map ξ (FDComod.weightFunctional ζ n) y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      change F ((a ⊗ₜ 1) * (1 ⊗ₜ ζ b)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rfl
  have h₂ (y : B ⊗[k] B) : F (Algebra.TensorProduct.lift (pointHom z) (pointHom x)
      (fun _ _ => Commute.all _ _) y) =
        LinearMap.mul' k k (TensorProduct.map (FDComod.weightFunctional ζ n) ξ y) := by
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, hy, hy']
    | tmul a b =>
      rw [Algebra.TensorProduct.lift_tmul]
      change F ((1 ⊗ₜ ζ a) * (b ⊗ₜ 1)) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      exact mul_comm _ _
  have h := congrArg (fun p => F (pointHom p b)) (hD.commute x
    (Algebra.TensorProduct.includeRight : K →ₐ[k] B ⊗[k] K)).eq
  simp only [pointHom_mul] at h
  exact (h₁ _).symm.trans (h.trans (h₂ _))

/-- The one-parameter group of a Levi datum acts on a simple representation of the Levi subgroup
with one weight. -/
theorem IsLeviDatum.exists_hasWeight (U : FDComod.{u, u} k B) [Simple U] :
    ∃ d, HasWeight ζ d U := by
  have hU : Nontrivial U := Module.nontrivial_of_finrank_pos
    (Nat.pos_of_ne_zero (FDComod.finrank_ne_zero_of_simple U))
  obtain ⟨d, hd⟩ : ∃ d, FDComod.weightSpace ζ U d ≠ ⊥ := by
    by_contra! h
    have := FDComod.iSup_weightSpace ζ U
    simp only [h, iSup_bot] at this
    exact bot_ne_top this
  have h := (FDComod.eq_bot_or_eq_top_of_simple U (FDComod.weightSpace ζ U d)
    fun ξ w hw => by
      have h₁ := FDComod.act_weightFunctional_eq ζ U hw d
      rw [if_pos rfl] at h₁
      rw [← h₁, ← LinearMap.comp_apply, hD.act_comp_act_weightFunctional]
      exact FDComod.act_weightFunctional_mem ζ U d _).resolve_left hd
  exact ⟨d, fun v => FDComod.mem_weightSpace.1 (h ▸ Submodule.mem_top)⟩

omit hD in
/-- The weight of a representation is one of its weights. -/
theorem HasWeight.le {k B : Type u} [Field k] [CommRing B] [HopfAlgebra k B]
    {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ} {d w : ℤ} {U : FDComod.{u, u} k B} [Nontrivial U]
    (hd : HasWeight ζ d U) (hw : HasWeightsLE ζ w U.toComod) : d ≤ w := by
  by_contra! h
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  have h₁ := FDComod.act_weightFunctional_eq ζ U (FDComod.mem_weightSpace.2 (hd u)) d
  rw [if_pos rfl, FDComod.act_apply] at h₁
  exact hu (h₁.symm.trans ((congrArg (TensorProduct.rid k U) (hw d h u)).trans (map_zero _)))

/-- Representations of a parabolic subgroup with bounded weights are built by extensions from simple
representations of the Levi subgroup with weights below the bound. -/
theorem IsLeviDatum.prop_of_hasWeightsLE {w : ℤ} (Q : ObjectProperty (Comod.{u, u, u} k A))
    [Q.IsClosedUnderExtensions] [Q.IsClosedUnderIsomorphisms] [Q.ContainsZero]
    (hQ : ∀ (U : FDComod.{u, u} k B) (d : ℤ), Simple U → HasWeight ζ d U → d ≤ w →
      Q (restrictRep ρ U).toComod) {V : FDComod.{u, u} k A}
    (hV : HasWeightsLE (ζ.comp ι) w V.toComod) : Q V.toComod := by
  induction hn : Module.finrank k V using Nat.strong_induction_on generalizing V with
  | _ n ih =>
    subst hn
    by_cases h₀ : Module.finrank k V = 0
    · have hV₀ : Subsingleton V := Module.finrank_zero_iff.1 h₀
      exact Q.prop_of_isZero ((IsZero.iff_id_eq_zero _).2
        (Comod.hom_ext (LinearMap.ext fun v => hV₀.elim _ _)))
    obtain ⟨Z, p, hZ, hp⟩ := FDComod.exists_simple_quotient V h₀
    have hr : Module.finrank k V = Module.finrank k (FDComod.kernel p) + Module.finrank k Z :=
      FDComod.finrank_of_shortExact (FDComod.shortExact_kernelι p hp)
    have hZ₀ := FDComod.finrank_ne_zero_of_simple Z
    have hS : (ShortComplex.mk (X₁ := (FDComod.kernel p).toComod) (X₂ := V.toComod)
        (X₃ := Z.toComod) (FDComod.kernelι p) p (FDComod.kernelι_comp p)).ShortExact :=
      { exact := (ShortComplex.exact_map_iff_of_faithful _ (Comod.forget k A)).1
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).2
            (LinearMap.exact_iff.2 (FDComod.range_kernelι p).symm))
        mono_f := Comod.mono_of_injective' _ (FDComod.kernelι_injective p)
        epi_g := (Comod.forget k A).epi_of_epi_map ((ModuleCat.epi_iff_surjective _).2 hp) }
    refine Q.prop_X₂_of_shortExact hS (ih _ (by omega)
      (hV.of_injective (f := FDComod.kernelι p) (FDComod.kernelι_injective p)) rfl) ?_
    have hZw := hV.of_surjective (f := p) hp
    obtain ⟨U, i, hi, hU⟩ := hD.exists_restrictRep Z
      (Module.nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hZ₀))
    have : Mono i := FDComod.mono_of_injective hi
    have : IsIso i := (Simple.mono_isIso_iff_nonzero i).2 fun h => by
      obtain ⟨u, hu⟩ := exists_ne (0 : U)
      exact hu (hi ((LinearMap.congr_fun (congrArg FDComod.Hom.toLinearMap h) u).trans
        (map_zero (FDComod.Hom.toLinearMap i)).symm))
    let e := asIso i
    have : Simple (restrictRep ρ U) := .of_iso e
    have hU₁ : Simple U := FDComod.simple_of_forall_act_stable U fun W hW =>
      FDComod.eq_bot_or_eq_top_of_simple (restrictRep ρ U) W fun ξ u hu => by
        have h : FDComod.act ξ (restrictRep ρ U) u =
            FDComod.act (ξ ∘ₗ ρ.toCoalgHom.toLinearMap) U u := congrArg (TensorProduct.rid k U)
          (LinearMap.lTensor_comp_apply U ξ ρ.toCoalgHom.toLinearMap (U.coact u)).symm
        exact h ▸ hW _ u hu
    obtain ⟨d, hd⟩ := hD.exists_hasWeight U
    have hUw : HasWeightsLE ζ w U.toComod := fun n hn u => by
      have h : (FDComod.weightFunctional (ζ.comp ι) n).lTensor U
          (ρ.toCoalgHom.toLinearMap.lTensor U (U.coact u)) = 0 :=
        hZw.of_injective (f := i) hi n hn u
      have h₁ : FDComod.weightFunctional (ζ.comp ι) n ∘ₗ ρ.toCoalgHom.toLinearMap =
          FDComod.weightFunctional ζ n := LinearMap.ext fun b =>
        congrArg (fun b => (ζ b).coeff n) (DFunLike.congr_fun hD.comp_eq b)
      rwa [← LinearMap.lTensor_comp_apply, h₁] at h
    exact Q.prop_of_iso (X := (restrictRep ρ U).toComod) ⟨e.hom, e.inv, e.hom_inv_id,
      e.inv_hom_id⟩ (hQ U d hU₁ hd (hd.le hUw))

end MainEquivalence
