import Canon.Lemmas.Soergel.Yified.Structure

/-!
# Setting the variables of the y-ified Hochschild complex to zero

The constant part in `y` maps the y-ified Hochschild complex of a twisted action onto Hochschild
cohomology, with kernel the sum of the images of the variables, and carries each tridegree onto
that tridegree. A tridegree of Hochschild cohomology is the Hochschild cohomology group of that
degree, and so the homology in one tridegree is the triply graded homology.

## Main results

* `Soergel.TwistedAction.exists_yifiedReduction`.
* `Soergel.BimoduleComplex.hochschildCohomologyEquivPiece`.
* `Soergel.BimoduleComplex.nonempty_HHH_equiv_piece`.
-/

open TensorProduct

noncomputable section

namespace Soergel

section ConstantPart

variable {k : Type} [CommRing k] {ι : Type} {V : Type} [AddCommGroup V] [Module k V]

theorem constantPart_one_tmul (v : V) :
    constantPart ι V ((1 : MvPolynomial ι k) ⊗ₜ[k] v) = v := by
  rw [constantPart_tmul, map_one, one_smul]

theorem constantPart_surjective : Function.Surjective (constantPart (k := k) ι V) := fun v =>
  ⟨_, constantPart_one_tmul v⟩

/-- The elements with constant part zero are the sums of multiples of the variables. -/
theorem ker_constantPart :
    LinearMap.ker (constantPart (k := k) ι V) = ⨆ c, LinearMap.range (coeffMulX V c) := by
  refine le_antisymm (fun t ht => ?_) (iSup_le fun c => ?_)
  · have key : ∀ s : MvPolynomial ι k ⊗[k] V,
        s - 1 ⊗ₜ[k] constantPart ι V s ∈ ⨆ c, LinearMap.range (coeffMulX V c) := by
      intro s
      induction s using TensorProduct.induction_on with
      | zero => simp
      | tmul p v =>
        induction p using MvPolynomial.induction_on generalizing v with
        | C a =>
          rw [constantPart_tmul, MvPolynomial.aeval_C, Algebra.algebraMap_self, RingHom.id_apply,
            ← smul_tmul, MvPolynomial.smul_eq_C_mul, mul_one, sub_self]
          exact zero_mem _
        | add p q hp hq =>
          rw [add_tmul, map_add, tmul_add, add_sub_add_comm]
          exact add_mem (hp v) (hq v)
        | mul_X p c _ =>
          rw [constantPart_tmul, map_mul, MvPolynomial.aeval_X, mul_zero, zero_smul, tmul_zero,
            sub_zero]
          refine Submodule.mem_iSup_of_mem c ⟨p ⊗ₜ[k] v, ?_⟩
          rw [coeffMulX, coeffEnd_tmul, LinearMap.mulLeft_apply, mul_comm]
      | add x y hx hy =>
        rw [map_add, tmul_add, add_sub_add_comm]
        exact add_mem hx hy
    simpa [LinearMap.mem_ker.mp ht] using key t
  · rintro _ ⟨s, rfl⟩
    exact LinearMap.mem_ker.mpr (constantPart_coeffMulX c s)

/-- The constant part carries a tridegree of the coefficients onto that tridegree. -/
theorem map_constantPart_extensionPiece (P : ℤ → ℤ → Submodule k V) (a b : ℤ) :
    (extensionPiece (ι := ι) P a b).map (constantPart ι V) = P a b := by
  classical
  refine le_antisymm ?_ fun v hv => ⟨MvPolynomial.monomial 0 1 ⊗ₜ[k] v,
    monomial_tmul_mem_extensionPiece 0 (by simpa using hv), by simp [constantPart_tmul]⟩
  rw [extensionPiece, Submodule.map_span, Submodule.span_le]
  rintro _ ⟨_, ⟨m, v, hv, rfl⟩, rfl⟩
  rw [constantPart_tmul, MvPolynomial.aeval_zero', MvPolynomial.constantCoeff_monomial,
    Algebra.algebraMap_self, RingHom.id_apply]
  by_cases h : m = 0
  · subst h
    simpa using hv
  · rw [if_neg h, zero_smul]
    exact zero_mem _

variable {κ : Type} [Fintype κ]

theorem constantPart_comp_extensionDifferential (c : κ → ι) (d : Module.End k V)
    (ξ : κ → Module.End k V) :
    constantPart ι V ∘ₗ extensionDifferential c d ξ = d ∘ₗ constantPart ι V := by
  refine LinearMap.ext fun t => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, extensionDifferential, LinearMap.add_apply,
    map_add, constantPart_scalarEnd, LinearMap.sum_apply, map_sum,
    Finset.sum_eq_zero fun i _ => by rw [Module.End.mul_apply, constantPart_coeffMulX], add_zero]

end ConstantPart

section Subquotient

variable {k : Type} [CommRing k] {V W : Type} [AddCommGroup V] [Module k V] [AddCommGroup W]
  [Module k W]

/-- An injective linear map carries a subquotient isomorphically onto its image. -/
def subquotientEquivOfInjective (f : V →ₗ[k] W) (hf : Function.Injective f)
    (p q : Submodule k V) (p' q' : Submodule k W) (hp : p.map f = p') (hq : q.map f = q') :
    (↥p ⧸ q.submoduleOf p) ≃ₗ[k] (↥p' ⧸ q'.submoduleOf p') :=
  Submodule.Quotient.equiv _ _
    ((Submodule.equivMapOfInjective f hf p).trans (LinearEquiv.ofEq _ _ hp)) (by
      subst hp hq
      ext ⟨w, hw⟩
      constructor
      · rintro ⟨v, hv, h⟩
        exact ⟨v.1, hv, congrArg Subtype.val h⟩
      · rintro ⟨v, hv, h⟩
        obtain ⟨v', hv', h'⟩ := hw
        obtain rfl : v = v' := hf (h.trans h'.symm)
        exact ⟨⟨v, hv'⟩, hv, Subtype.ext h⟩)

end Subquotient

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} (M : BimoduleComplex k n)

/-- A family on all sets of variables, as a cochain for all the variables. -/
abbrev univCochain : (Finset (Fin n) → M.carrier) →ₗ[k] M.KoszulCochains Finset.univ :=
  LinearMap.funLeft k M.carrier Subtype.val

theorem univCochain_injective : Function.Injective M.univCochain := fun _ _ h =>
  funext fun I => congrFun h ⟨I, I.subset_univ⟩

theorem univCochain_koszulD (φ : Finset (Fin n) → M.carrier) :
    M.univCochain (M.koszulD φ) = M.koszulOn Finset.univ (M.univCochain φ) := by
  classical
  funext I
  rw [LinearMap.funLeft_apply, koszulD_apply, koszulOn, LinearMap.sum_apply, Finset.sum_apply]
  simp only [Module.End.mul_apply, componentwise_apply, exteriorMul_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i => i ∈ I.1),
    Finset.sum_eq_zero (s := Finset.univ.filter fun i => i ∉ I.1) fun i hi => by
      rw [if_neg (Finset.mem_filter.mp hi).2, map_zero], add_zero, Finset.filter_univ_mem]
  exact Finset.sum_congr rfl fun i hi => by
    rw [if_pos hi, map_zsmul, LinearMap.funLeft_apply]

/-- The class of a cocycle of one tridegree in Hochschild cohomology as one module. -/
def cocycleClass (a j b : ℤ) :
    ↥(M.hochschildCocycle a j b) →ₗ[k] M.HochschildTotal Finset.univ :=
  ((M.koszulBoundaries Finset.univ).submoduleOf (LinearMap.ker (M.koszulOn Finset.univ))).mkQ ∘ₗ
    (M.univCochain ∘ₗ (M.hochschildCocycle a j b).subtype).codRestrict _ fun φ => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, ← univCochain_koszulD, Submodule.subtype_apply,
        LinearMap.mem_ker.mp φ.2.2, map_zero]

theorem range_cocycleClass (a j b : ℤ) :
    LinearMap.range (M.cocycleClass a j b) = M.hochschildPiece Finset.univ a j b := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨φ, rfl⟩
    exact ⟨_, ⟨φ.1, φ.2.1, rfl⟩, rfl⟩
  · rintro _ ⟨v, ⟨φ, hφ, hv⟩, rfl⟩
    have h0 : φ ∈ LinearMap.ker M.koszulD := LinearMap.mem_ker.mpr (M.univCochain_injective (by
      rw [map_zero, univCochain_koszulD, show M.univCochain φ = v.1 from hv]
      exact v.2))
    exact ⟨⟨φ, hφ, h0⟩, congrArg Submodule.Quotient.mk (Subtype.ext hv)⟩

theorem ker_cocycleClass (a j b : ℤ) : LinearMap.ker (M.cocycleClass a j b) =
    (M.hochschildCoboundary a j b).submoduleOf (M.hochschildCocycle a j b) := by
  refine le_antisymm (fun φ hφ => ?_) fun φ hφ => ?_
  · obtain ⟨ψ, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.mem_ker.mp hφ)
    have h := M.isInternal_koszulPiece Finset.univ
    obtain ⟨χ, hχ, hχ'⟩ := Internal.proj_mem _ h (a, j - 1, b) ψ
    refine ⟨χ, hχ, M.univCochain_injective ?_⟩
    rw [univCochain_koszulD, hχ', ← Internal.proj_apply_of_mapsTo _ h
        (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.addRight (1 : ℤ)) (Equiv.refl ℤ)))
        (fun _ _ hv => M.koszulOn_mem_koszulPiece Finset.univ hv), hψ,
      show (Equiv.prodCongr (Equiv.refl ℤ) (Equiv.prodCongr (Equiv.addRight (1 : ℤ))
        (Equiv.refl ℤ))) (a, j - 1, b) = (a, j, b) by simp]
    exact Internal.proj_of_mem _ h (i := (a, j, b)) ⟨φ.1, φ.2.1, rfl⟩
  · obtain ⟨ψ, -, hψ⟩ := hφ
    refine LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero _).mpr ⟨M.univCochain ψ, ?_⟩)
    rw [← univCochain_koszulD, hψ]
    rfl

/-- Hochschild cohomology in one tridegree inside Hochschild cohomology as one module. -/
def hochschildCohomologyIncl (a j b : ℤ) :
    M.hochschildCohomology a j b →ₗ[k] M.HochschildTotal Finset.univ :=
  Submodule.liftQ _ (M.cocycleClass a j b) (M.ker_cocycleClass a j b).ge

theorem hochschildCohomologyIncl_injective (a j b : ℤ) :
    Function.Injective (M.hochschildCohomologyIncl a j b) :=
  LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (M.ker_cocycleClass a j b).le)

theorem range_hochschildCohomologyIncl (a j b : ℤ) :
    LinearMap.range (M.hochschildCohomologyIncl a j b) = M.hochschildPiece Finset.univ a j b := by
  rw [hochschildCohomologyIncl, ← range_cocycleClass]
  exact Submodule.range_liftQ _ _ _

/-- A tridegree of Hochschild cohomology as one module is the Hochschild cohomology of that
tridegree. -/
def hochschildCohomologyEquivPiece (a j b : ℤ) :
    M.hochschildCohomology a j b ≃ₗ[k] ↥(M.hochschildPiece Finset.univ a j b) :=
  (LinearEquiv.ofInjective _ (M.hochschildCohomologyIncl_injective a j b)).trans
    (LinearEquiv.ofEq _ _ (M.range_hochschildCohomologyIncl a j b))

theorem hochschildDifferential_incl (a j b b' : ℤ) (h : b + 1 = b')
    (z : M.hochschildCohomology a j b) :
    M.hochschildDifferential Finset.univ (M.hochschildCohomologyIncl a j b z) =
      M.hochschildCohomologyIncl a j b' (M.hochschildMap a j b b' h z) := by
  obtain ⟨φ, rfl⟩ := M.hochschildClass_surjective a j b z
  rfl

/-- The homology of the Hochschild complex in one tridegree is the triply graded homology. -/
theorem nonempty_HHH_equiv_piece (a j b : ℤ) :
    Nonempty (HHH M a j b ≃ₗ[k]
      (↥(LinearMap.ker (M.hochschildDifferential Finset.univ) ⊓
          M.hochschildPiece Finset.univ a j b) ⧸
        ((M.hochschildPiece Finset.univ a j (b - 1)).map
            (M.hochschildDifferential Finset.univ)).submoduleOf
          (LinearMap.ker (M.hochschildDifferential Finset.univ) ⊓
            M.hochschildPiece Finset.univ a j b))) := by
  refine ⟨subquotientEquivOfInjective _ (M.hochschildCohomologyIncl_injective a j b) _ _ _ _
    ?_ ?_⟩
  · refine le_antisymm ?_ ?_
    · rintro _ ⟨z, hz, rfl⟩
      refine ⟨?_, M.range_hochschildCohomologyIncl a j b ▸ ⟨z, rfl⟩⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, hochschildDifferential_incl M a j b (b + 1) rfl,
        LinearMap.mem_ker.mp hz, map_zero]
    · rintro w ⟨hd, hw⟩
      rw [← range_hochschildCohomologyIncl] at hw
      obtain ⟨z, rfl⟩ := hw
      refine ⟨z, LinearMap.mem_ker.mpr (M.hochschildCohomologyIncl_injective a j (b + 1) ?_), rfl⟩
      rw [← hochschildDifferential_incl, map_zero]
      exact hd
  · rw [← range_hochschildCohomologyIncl, ← LinearMap.range_comp, ← LinearMap.range_comp]
    congr 1
    exact LinearMap.ext fun z =>
      (M.hochschildDifferential_incl a j (b - 1) b (sub_add_cancel b 1) z).symm

end BimoduleComplex

namespace TwistedAction

open BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ} {M : BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- The y-ified Hochschild complex modulo all the variables `y` is the Hochschild complex, with the
same action of the variables `x` and the exterior generators. -/
theorem exists_yifiedReduction (T : TwistedAction M σ) :
    ∃ π : T.YifiedComplex →ₗ[k] M.HochschildTotal Finset.univ,
      Function.Surjective π ∧
      π ∘ₗ T.yifiedDifferential = M.hochschildDifferential Finset.univ ∘ₗ π ∧
      LinearMap.ker π = (⨆ c, LinearMap.range
        ((LinearMap.rTensor (M.HochschildTotal Finset.univ)
          (LinearMap.mulLeft k (MvPolynomial.X c :
            MvPolynomial (Quotient (Equiv.Perm.SameCycle.setoid σ)) k))) :
            Module.End k T.YifiedComplex)) ∧
      (∀ i, π ∘ₗ LinearMap.lTensor _ (hochschildX M Finset.univ i) =
          hochschildX M Finset.univ i ∘ₗ π ∧
        π ∘ₗ LinearMap.lTensor _ (M.hochschildWedge Finset.univ i) =
          M.hochschildWedge Finset.univ i ∘ₗ π) ∧
      ∀ a j b : ℤ, (T.yifiedComplexPiece a j b).map π = M.hochschildPiece Finset.univ a j b :=
  ⟨constantPart _ _, constantPart_surjective, constantPart_comp_extensionDifferential _ _ _,
    ker_constantPart, fun _ => ⟨LinearMap.ext (constantPart_scalarEnd _),
      LinearMap.ext (constantPart_scalarEnd _)⟩, fun a j b =>
      map_constantPart_extensionPiece (fun a b => M.hochschildPiece Finset.univ a j b) a b⟩

end TwistedAction

end Soergel
