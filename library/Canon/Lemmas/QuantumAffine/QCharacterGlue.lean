import Canon.Lemmas.QuantumAffine.Subquotient
import Canon.Lemmas.QuantumAffine.ModuleMonomial
import Canon.Lemmas.QuantumAffine.LWeightSpace
import Canon.QuantumGroup.QuantumAffineQCharacter
import Canon.QuantumGroup.QuantumAffineRepGroup

/-!
# q-characters through loop actions

The ℓ-weight spaces of a type 1 module are the joint generalised eigenspaces of its loop action,
the coefficients of the q-character are their dimensions, and these are additive in short exact
sequences, so the q-character extends to the Grothendieck group.

## Main statements

* `QuantumGroup.QuantumAffine.coeff_qCharacter`.
* `QuantumGroup.QuantumAffine.exists_addMonoidHom_qCharacter`.
-/

open Module

namespace QuantumAffine.LoopAction

variable {K I U V W : Type*} [Field K] [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {C : I → I → ℤ} {d : I → ℕ} {q : Kˣ}

/-- An intertwining map maps joint generalised eigenspaces to those of the same eigenvalues. -/
theorem map_lSpace_le_of_intertwine {A : LoopAction C d q V} {B : LoopAction C d q W}
    (g : V →ₗ[K] W) (hg : ∀ x v, g (A.cartan x v) = B.cartan x (g v)) (p : CartanIndex I → K) :
    (A.lSpace p).map g ≤ B.lSpace p := by
  rintro _ ⟨v, hv, rfl⟩
  simp only [SetLike.mem_coe, lSpace, Submodule.mem_iInf, End.mem_maxGenEigenspace] at hv ⊢
  intro x
  obtain ⟨l, hl⟩ := hv x
  refine ⟨l, ?_⟩
  have hpow : ∀ (l : ℕ) v, g (((A.cartan x - p x • 1) ^ l) v) =
      ((B.cartan x - p x • 1) ^ l) (g v) := by
    intro l
    induction l with
    | zero => exact fun v => rfl
    | succ l ih =>
      intro v
      rw [pow_succ, End.mul_apply, pow_succ, End.mul_apply, ih]
      simp [hg]
  rw [← hpow, hl, map_zero]

/-- An injective intertwining map reflects the joint generalised eigenspaces. -/
theorem comap_lSpace_of_intertwine {A : LoopAction C d q V} {B : LoopAction C d q W}
    (g : V →ₗ[K] W) (hinj : Function.Injective g)
    (hg : ∀ x v, g (A.cartan x v) = B.cartan x (g v)) (p : CartanIndex I → K) :
    (B.lSpace p).comap g = A.lSpace p := by
  refine le_antisymm (fun v hv => ?_) (Submodule.map_le_iff_le_comap.1
    (map_lSpace_le_of_intertwine g hg p))
  simp only [Submodule.mem_comap, lSpace, Submodule.mem_iInf, End.mem_maxGenEigenspace] at hv ⊢
  intro x
  obtain ⟨l, hl⟩ := hv x
  refine ⟨l, hinj ?_⟩
  have hpow : ∀ (l : ℕ) v, g (((A.cartan x - p x • 1) ^ l) v) =
      ((B.cartan x - p x • 1) ^ l) (g v) := by
    intro l
    induction l with
    | zero => exact fun v => rfl
    | succ l ih =>
      intro v
      rw [pow_succ, End.mul_apply, pow_succ, End.mul_apply, ih]
      simp [hg]
  rw [hpow, hl, map_zero]

/-- Dimensions of eigenspaces are additive in short exact sequences of actions. -/
theorem finrank_lSpace_of_exact [IsAlgClosed K] [FiniteDimensional K V] {A : LoopAction C d q U}
    {B : LoopAction C d q V} {B' : LoopAction C d q W} (f : U →ₗ[K] V) (g : V →ₗ[K] W)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g)
    (hfA : ∀ x u, f (A.cartan x u) = B.cartan x (f u))
    (hgB : ∀ x v, g (B.cartan x v) = B'.cartan x (g v)) (p : CartanIndex I → K) :
    finrank K (B.lSpace p) = finrank K (A.lSpace p) + finrank K (B'.lSpace p) := by
  have hmap : (B.lSpace p).map g = B'.lSpace p := by
    refine le_antisymm (map_lSpace_le_of_intertwine g hgB p) fun w hw => ?_
    obtain ⟨v, rfl⟩ := hg w
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp
      ((B.lSpace_sup_otherSpaces p).symm ▸ Submodule.mem_top : v ∈ B.lSpace p ⊔ B.otherSpaces p)
    have ha' := map_lSpace_le_of_intertwine g hgB p ⟨a, ha, rfl⟩
    have hb' : g b ∈ B'.otherSpaces p :=
      (iSup₂_le fun r hr => Submodule.map_le_iff_le_comap.1
        ((map_lSpace_le_of_intertwine g hgB r).trans (le_biSup B'.lSpace hr)) :
          B.otherSpaces p ≤ (B'.otherSpaces p).comap g) hb
    rw [map_add] at hw ⊢
    rw [Submodule.disjoint_def.mp (B'.iSupIndep_lSpace p) (g b)
      ((Submodule.add_mem_iff_right _ ha').mp hw) hb', add_zero]
    exact ⟨a, ha, rfl⟩
  have hker : (LinearMap.ker (g ∘ₗ (B.lSpace p).subtype)).map (B.lSpace p).subtype =
      (A.lSpace p).map f := by
    ext v
    simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype]
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨u, hu⟩ := (hex (w : V)).mp hw
      exact ⟨u, by rw [← comap_lSpace_of_intertwine f hf hfA p, Submodule.mem_comap, hu]; exact w.2,
        hu⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨f u, map_lSpace_le_of_intertwine f hfA p ⟨u, hu, rfl⟩⟩, hex.apply_apply_eq_zero u,
        rfl⟩
  rw [← LinearMap.finrank_range_add_finrank_ker (g ∘ₗ (B.lSpace p).subtype), LinearMap.range_comp,
    Submodule.range_subtype, hmap, ← Submodule.finrank_map_subtype_eq, hker,
    (Submodule.equivMapOfInjective f hf (A.lSpace p)).finrank_eq, add_comm]

end QuantumAffine.LoopAction

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} {C : CartanDatum I} {q : ℂˣ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (QuantumAffine C q) V] [IsScalarTower ℂ (QuantumAffine C q) V]

/-- The ℓ-weight space of a monomial is the eigenspace of the action with its eigenvalues. -/
theorem lWeightSpace_eq_lSpace [FiniteDimensional ℂ V] (hc : ∀ v : V, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (m : I × ℂˣ →₀ ℤ) :
    lWeightSpace C q V m = (loopAction C q V hc hq).lSpace (monomialEigen C.d q m) := by
  have h1 : ∀ i n, lWeightEigenvalue C q m 1 i n = monomialEigen C.d q m (.inl (i, n)) :=
    fun i n => by rw [lWeightEigenvalue, if_pos rfl]; rfl
  have h2 : ∀ i n, lWeightEigenvalue C q m (-1) i n = monomialEigen C.d q m (.inr (i, n)) :=
    fun i n => by rw [lWeightEigenvalue, if_neg (by decide)]; rfl
  rw [lWeightSpace_eq_iInf_maxGenEigenspace]
  refine le_antisymm (le_iInf fun x => ?_) (le_iInf fun s => le_iInf fun i => le_iInf fun n => ?_)
  · rcases x with ⟨i, n⟩ | ⟨i, n⟩
    · refine iInf_le_of_le 1 (iInf_le_of_le i (iInf_le_of_le n ?_))
      rw [h1]
      rfl
    · refine iInf_le_of_le (-1) (iInf_le_of_le i (iInf_le_of_le n ?_))
      rw [h2]
      rfl
  · rcases Int.units_eq_one_or s with rfl | rfl
    · refine iInf_le_of_le (.inl (i, n)) ?_
      rw [h1]
      rfl
    · refine iInf_le_of_le (.inr (i, n)) ?_
      rw [h2]
      rfl

/-- **The coefficients of the q-character** of a type 1 module are the dimensions of the
eigenspaces. -/
theorem coeff_qCharacter [FiniteDimensional ℂ V] (h1 : IsTypeOne C q V) (hq : ¬ IsOfFinOrder q)
    (m : I × ℂˣ →₀ ℤ) :
    (qCharacter C q V).coeff m = finrank ℂ
      ((loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)).lSpace (monomialEigen C.d q m)) := by
  classical
  let A := loopAction C q V h1.1 (qPow_sub_inv_ne_zero hq)
  rw [qCharacter]
  rw [finsum_congr fun r => congrArg
    (fun S : Submodule ℂ V => AddMonoidAlgebra.single r (finrank ℂ S : ℤ))
    (lWeightSpace_eq_lSpace h1.1 (qPow_sub_inv_ne_zero hq) r)]
  have hfin : {m : I × ℂˣ →₀ ℤ | A.lSpace (monomialEigen C.d q m) ≠ ⊥}.Finite :=
    Set.Finite.preimage ((monomialEigen_injective C.d_pos hq).injOn)
      (WellFoundedGT.finite_ne_bot_of_iSupIndep A.iSupIndep_lSpace)
  rw [finsum_eq_sum_of_support_subset _ (s := insert m hfin.toFinset) fun r hr => ?_]
  · rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single m]
    · simp
    · intro r _ hr
      simp [Ne.symm hr]
    · simp
  · refine Finset.mem_insert_of_mem (hfin.mem_toFinset.mpr fun h => hr ?_)
    change AddMonoidAlgebra.single r (finrank ℂ (A.lSpace _) : ℤ) = 0
    rw [h, finrank_bot, Nat.cast_zero, AddMonoidAlgebra.single_zero]

/-- An intertwining map of modules intertwines their Cartan modes. -/
theorem cartan_intertwine {W : Type*} [AddCommGroup W] [Module ℂ W]
    [Module (QuantumAffine C q) W] [IsScalarTower ℂ (QuantumAffine C q) W]
    (f : V →ₗ[QuantumAffine C q] W) (hV : ∀ v : V, cHalf C q 1 • v = v)
    (hW : ∀ v : W, cHalf C q 1 • v = v)
    (hq : ∀ i, (qPow C q i : ℂ) - (qPow C q i : ℂ)⁻¹ ≠ 0) (x : CartanIndex I) (v : V) :
    f ((loopAction C q V hV hq).cartan x v) = (loopAction C q W hW hq).cartan x (f v) := by
  rcases x with x | x <;> exact map_smul f _ v

/-- The q-character is additive in short exact sequences of type 1 modules. -/
theorem qCharacter_add_of_exact (hq : ¬ IsOfFinOrder q) {N M P : TypeOneModule C q}
    (f : N →ₗ[QuantumAffine C q] M) (g : M →ₗ[QuantumAffine C q] P) (hf : Function.Injective f)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    qCharacter C q M = qCharacter C q N + qCharacter C q P := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_qCharacter M.typeOne hq,
    coeff_qCharacter N.typeOne hq, coeff_qCharacter P.typeOne hq,
    LoopAction.finrank_lSpace_of_exact (f.restrictScalars ℂ) (g.restrictScalars ℂ) hf hg hex
      (cartan_intertwine f N.typeOne.1 M.typeOne.1 (qPow_sub_inv_ne_zero hq))
      (cartan_intertwine g M.typeOne.1 P.typeOne.1 (qPow_sub_inv_ne_zero hq)),
    Nat.cast_add]

/-- **The q-character on the Grothendieck group.** It extends to an additive map, whose range is
spanned by the q-characters of modules. -/
theorem exists_addMonoidHom_qCharacter (hq : ¬ IsOfFinOrder q) :
    ∃ φ : RepGroup C q →+ QCharacterRing I,
      (∀ V : TypeOneModule C q, φ (RepGroup.of C q V) = qCharacter C q V) ∧
      φ.range = AddSubgroup.closure (Set.range fun V : TypeOneModule C q => qCharacter C q V) := by
  let L : FreeAbelianGroup (TypeOneModule C q) →+ QCharacterRing I :=
    FreeAbelianGroup.lift fun V => qCharacter C q V
  have hL : repRelations C q ≤ L.ker := (AddSubgroup.closure_le _).2 fun x hx => by
    obtain ⟨N, M, P, f, g, hf, hg, hex, rfl⟩ := hx
    simp [L, qCharacter_add_of_exact hq f g hf hg hex]
  refine ⟨QuotientAddGroup.lift (repRelations C q) L hL,
    fun V => FreeAbelianGroup.lift_apply_of _ V, le_antisymm ?_ ?_⟩
  · rintro _ ⟨x, rfl⟩
    induction x using QuotientAddGroup.induction_on with
    | H x =>
      change L x ∈ _
      induction x using FreeAbelianGroup.induction_on with
      | zero => exact L.map_zero ▸ zero_mem _
      | of V =>
        exact AddSubgroup.subset_closure
          ⟨V, (FreeAbelianGroup.lift_apply_of (fun V : TypeOneModule C q => qCharacter C q V) V).symm⟩
      | neg V h => exact L.map_neg _ ▸ neg_mem h
      | add x y hx hy => exact L.map_add x y ▸ add_mem hx hy
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨V, rfl⟩
    exact ⟨RepGroup.of C q V, FreeAbelianGroup.lift_apply_of _ V⟩

end QuantumGroup.QuantumAffine
