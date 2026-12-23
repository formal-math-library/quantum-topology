import Canon.Lemmas.MainEquivalence.Doubled.BlockCentre
import Canon.Lemmas.MainEquivalence.Groups.DoubledLevi
import Canon.Lemmas.MainEquivalence.Groups.GeneralLinearOrbit
import Canon.Lemmas.MainEquivalence.Groups.IsogenyKernel
import Canon.Lemmas.MainEquivalence.Groups.Lifts
import Canon.Lemmas.MainEquivalence.Groups.SpecialLinear
import Canon.Lemmas.MainEquivalence.Groups.TypeALattice
import Canon.Lemmas.MainEquivalence.Parabolic.ReductiveLevi

/-!
# The factors of pairs of matrices

The Levi subgroup with two equal blocks of an adjoint group of type `A` is covered by pairs of
matrices.  Its second factor is covered by the second matrix, and its diagonal consists of the pairs
of equal matrices.

## Main results

* `MainEquivalence.map_eq_zero_of_closure_positiveCoroots`: simply connected groups have no
  characters.
* `MainEquivalence.DoubledGroup.bialgHom_ext`: homomorphisms of a simply connected group to the dual
  group of a doubled group.
* `MainEquivalence.DoubledGroup.IsBlockLevi.exists_factorHoms`: the second factor and the diagonal.
-/

noncomputable section

open HopfAlgebra SatakeTheory.Parabolic Module
open HopfAlgebra.SpecialLinearFunctions (entry)
open scoped TensorProduct

universe u

namespace MainEquivalence

/-- A tangent vector of the general linear group is determined by its matrix. -/
theorem IsGeneralLinear.pointDerivation_ext {k C : Type u} [Field k] [CommRing C] [HopfAlgebra k C]
    {n : ℕ} {u : Fin n → Fin n → C} (hu : IsGeneralLinear (k := k) u) {ξ η : PointDerivation k C}
    (h : ∀ i j, PointDerivation.toForm k C ξ (u i j) = PointDerivation.toForm k C η (u i j)) :
    ξ = η := by
  let p (ξ : PointDerivation k C) : C →ₐ[k] TrivSqZeroExt k k :=
    .ofLinearMap ((TrivSqZeroExt.inlAlgHom k k k).toLinearMap ∘ₗ Coalgebra.counit +
      TrivSqZeroExt.inrHom k k ∘ₗ PointDerivation.toForm k C ξ) (by
        simp [PointDerivation.toForm_one]) fun a b => by
        refine TrivSqZeroExt.ext ?_ ?_
        · simp
        · simp [PointDerivation.toForm_mul, mul_comm]
  have hp (ξ a) : (p ξ a).snd = PointDerivation.toForm k C ξ a := by simp [p]
  have h' : p ξ = p η := hu.algHom_ext fun i j =>
    TrivSqZeroExt.ext (by simp [p]) (by rw [hp, hp, h])
  exact PointDerivation.ext fun a => by rw [← hp, ← hp, h']

section SimplyConnected

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {S Y W : Type u} [CommRing S]
  [HopfAlgebra k S] [ConnectedSpace (PrimeSpectrum S)] [AddCommGroup Y] [Module.Free ℤ Y]
  [Module.Finite ℤ Y] {PS : Pinning k S Y} [AddCommGroup W]

/-- **A simply connected group has no characters**: homomorphisms to tori have no derivative. -/
theorem map_eq_zero_of_closure_positiveCoroots (hS : IsReductive k S)
    (hsc : AddSubgroup.closure PS.positiveCoroots = ⊤) (χ : AddMonoidAlgebra k W →ₐc[k] S)
    (ξ : PointDerivation k S) : PointDerivation.map χ ξ = 0 := by
  classical
  have : Algebra.Smooth k S := hS.1
  obtain ⟨ι, _, R, b, _, hb, T, -, -⟩ := exists_triangularFrame hS PS
  let one := BialgHom.id k (AddMonoidAlgebra k W)
  have hl (ξ η : PointDerivation k S) : PointDerivation.map χ ⁅ξ, η⁆ = 0 := by
    have h (ξ : PointDerivation k (AddMonoidAlgebra k W)) : ∃ l, torusLie one l = ξ := by
      obtain ⟨l, hl⟩ : ξ ∈ LinearMap.range (torusLieHom one) :=
        range_torusLieHom one ▸ ⟨ξ, PointDerivation.ext fun a => PointDerivation.toForm_map one _ a⟩
      exact ⟨l, hl⟩
    obtain ⟨l, hl⟩ := h (PointDerivation.map χ ξ)
    obtain ⟨l', hl'⟩ := h (PointDerivation.map χ η)
    rw [LieHom.map_lie, ← hl, ← hl', lie_torusLie_torusLie]
  have hw {ξ : PointDerivation k S} {l : Y →+ k} {c : k} (hc : c ≠ 0)
      (hξ : ⁅torusLie PS.torus l, ξ⁆ = c • ξ) : PointDerivation.map χ ξ = 0 :=
    (smul_eq_zero.1 ((map_smul _ c ξ).symm.trans (hξ ▸ hl _ _))).resolve_left hc
  have h2 (i : b.support) : corootMap k R i (R.root i) = 2 := by simp [corootMap_apply]
  have ht (d : Y →+ ℤ) :
      PointDerivation.map χ (torusLieHom PS.torus ((Int.castAddHom k).comp d)) = 0 := by
    induction hsc.ge (AddSubgroup.mem_top d) using AddSubgroup.closure_induction with
    | mem d hd =>
      obtain ⟨α, -, -, -, hd⟩ := hd
      rw [← PS.cocharacterDerivation_eq_torusLie]
      refine Submodule.span_induction (fun ξ hξ => ?_) (map_zero _) (fun ξ η _ _ h h' => ?_)
        (fun c ξ _ h => ?_) hd
      · obtain ⟨ξ, -, η, -, rfl⟩ := hξ
        exact hl ξ η
      · rw [map_add, h, h', add_zero]
      · rw [map_smul, h, smul_zero]
    | zero => rw [AddMonoidHom.comp_zero, map_zero, map_zero]
    | add d d' _ _ h h' => rw [AddMonoidHom.comp_add, map_add, map_add, h, h', add_zero]
    | neg d _ h => rw [AddMonoidHom.comp_neg, map_neg, map_neg, h, neg_zero]
  have ht' (l : Y →+ k) : PointDerivation.map χ (torusLie PS.torus l) = 0 := by
    let y := Module.finBasis ℤ Y
    have h : l = ∑ i, l (y i) • (Int.castAddHom k).comp (y.coord i).toAddMonoidHom := by
      refine AddMonoidHom.toIntLinearMap_injective (y.ext fun j => ?_)
      simp [Finsupp.single_apply]
    rw [h, ← torusLieHom_apply, map_sum, map_sum]
    exact Finset.sum_eq_zero fun i _ => by rw [map_smul, map_smul, ht, smul_zero]
  have h : LieSubalgebra.lieSpan k _ (Set.range (Sum.elim (torusLie PS.torus)
      (Sum.elim T.e T.f))) ≤ (PointDerivation.map χ).ker.toLieSubalgebra := by
    refine LieSubalgebra.lieSpan_le.2 ?_
    rintro _ ⟨l | i | i, rfl⟩
    · exact ht' l
    · exact hw (by simp [h2]) (T.lie_torus_e (corootMap k R i) i)
    · exact hw (by simp [h2]) (T.lie_torus_f (corootMap k R i) i)
  exact h (T.lieSpan_generators ▸ LieSubalgebra.mem_top ξ)

end SimplyConnected

section Doubled

variable {k : Type u} [Field k] [IsAlgClosed k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ' : Type u} [AddCommGroup Λ'] [Module.Free ℤ Λ']
  [Module.Finite ℤ Λ'] {Hd' : Type u} [CommRing Hd'] [HopfAlgebra k Hd']
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P' : Pinning k H' Λ'}
  {Pd' : Pinning k Hd' (Module.Dual ℤ Λ')} (M : DoubledGroup Z P Pd P' Pd')

/-- The diagonal is a section of the first projection. -/
theorem DoubledGroup.diagonal_fst (a : Hd) : M.diagonal (M.fst a) = a := by
  rw [M.fst_apply, M.diagonal_apply, Bialgebra.counit_one, one_smul, mul_one]

/-- The diagonal is a section of the second projection. -/
theorem DoubledGroup.diagonal_snd (a : Hd) : M.diagonal (M.snd a) = a := by
  rw [M.snd_apply, M.diagonal_apply, Bialgebra.counit_one, one_smul, one_mul]

/-- The pinning vectors of the dual group of a doubled group that come from the first factor. -/
theorem DoubledGroup.map_rootVector_first {α : Module.Dual ℤ Λ} {γ : Module.Dual ℤ Λ'}
    (h : ∀ x, γ x = α (M.characters x).1.1) :
    PointDerivation.map M.fst (Pd'.rootVector γ) = Pd.rootVector α ∧
      PointDerivation.map M.snd (Pd'.rootVector γ) = 0 := by
  obtain ⟨PP, T, Q, h₁, -, h₂, h₃⟩ := M.exists_isIsogeny_dual
  have hγ : γ = M.characters.toIntLinearMap.dualMap.toAddMonoidHom
      ((LinearMap.fst ℤ (Λ × Λ) Z).dualMap.toAddMonoidHom
        ((LinearMap.fst ℤ Λ Λ).dualMap.toAddMonoidHom α)) := LinearMap.ext h
  have key (a b) : PointDerivation.toForm k _ (Pd'.rootVector γ) (M.dualHom ((a ⊗ₜ b) ⊗ₜ 1)) =
      PointDerivation.toForm k _ (Pd.rootVector α) a * Coalgebra.counit (R := k) b := by
    rw [hγ, h₃.rootVector_apply, h₂.rootVector_left, h₁.rootVector_left, Bialgebra.counit_one,
      mul_one]
  constructor <;> refine PointDerivation.ext fun a => ?_
  · rw [PointDerivation.toForm_map, M.fst_apply, key, Bialgebra.counit_one, mul_one]
  · rw [PointDerivation.toForm_map, M.snd_apply, key, PointDerivation.toForm_one, zero_mul,
      map_zero, LinearMap.zero_apply]

/-- The pinning vectors of the dual group of a doubled group that come from the second factor. -/
theorem DoubledGroup.map_rootVector_second {α : Module.Dual ℤ Λ} {γ : Module.Dual ℤ Λ'}
    (h : ∀ x, γ x = α (M.characters x).1.2) :
    PointDerivation.map M.fst (Pd'.rootVector γ) = 0 ∧
      PointDerivation.map M.snd (Pd'.rootVector γ) = Pd.rootVector α := by
  obtain ⟨PP, T, Q, h₁, -, h₂, h₃⟩ := M.exists_isIsogeny_dual
  have hγ : γ = M.characters.toIntLinearMap.dualMap.toAddMonoidHom
      ((LinearMap.fst ℤ (Λ × Λ) Z).dualMap.toAddMonoidHom
        ((LinearMap.snd ℤ Λ Λ).dualMap.toAddMonoidHom α)) := LinearMap.ext h
  have key (a b) : PointDerivation.toForm k _ (Pd'.rootVector γ) (M.dualHom ((a ⊗ₜ b) ⊗ₜ 1)) =
      Coalgebra.counit (R := k) a * PointDerivation.toForm k _ (Pd.rootVector α) b := by
    rw [hγ, h₃.rootVector_apply, h₂.rootVector_left, h₁.rootVector_right, Bialgebra.counit_one,
      mul_one]
  constructor <;> refine PointDerivation.ext fun a => ?_
  · rw [PointDerivation.toForm_map, M.fst_apply, key, PointDerivation.toForm_one, mul_zero,
      map_zero, LinearMap.zero_apply]
  · rw [PointDerivation.toForm_map, M.snd_apply, key, Bialgebra.counit_one, one_mul]

/-- The tangent vectors of the torus of the dual group of a doubled group in the two factors. -/
theorem DoubledGroup.map_torusLie (l : Module.Dual ℤ Λ' →+ k) :
    PointDerivation.map M.fst (torusLie Pd'.torus l) = torusLie Pd.torus (l.comp
      (LinearMap.dualMap (LinearMap.fst ℤ Λ Λ ∘ₗ LinearMap.fst ℤ _ Z ∘ₗ
        M.characters.toIntLinearMap)).toAddMonoidHom) ∧
    PointDerivation.map M.snd (torusLie Pd'.torus l) = torusLie Pd.torus (l.comp
      (LinearMap.dualMap (LinearMap.snd ℤ Λ Λ ∘ₗ LinearMap.fst ℤ _ Z ∘ₗ
        M.characters.toIntLinearMap)).toAddMonoidHom) := by
  constructor <;> refine PointDerivation.ext fun a => ?_
  · rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, (M.torus_apply a).1,
      characterForm_mapDomainBialgHom]
  · rw [PointDerivation.toForm_map, toForm_torusLie, toForm_torusLie, (M.torus_apply a).2,
      characterForm_mapDomainBialgHom]

/-- **A homomorphism from a simply connected group to the dual group of a doubled group** is
determined by its two components. -/
theorem DoubledGroup.bialgHom_ext [CharZero k] [ConnectedSpace (PrimeSpectrum Hd')]
    (hHd' : IsReductive k Hd') {S Y : Type u} [CommRing S] [HopfAlgebra k S]
    [ConnectedSpace (PrimeSpectrum S)] [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {PS : Pinning k S Y} (hS : IsReductive k S)
    (hsc : AddSubgroup.closure PS.positiveCoroots = ⊤) {Φ Ψ : Hd' →ₐc[k] S}
    (h₁ : ∀ a, Φ (M.fst a) = Ψ (M.fst a)) (h₂ : ∀ a, Φ (M.snd a) = Ψ (M.snd a)) : Φ = Ψ := by
  have : Algebra.Smooth k Hd' := hHd'.1
  have key (ξ) : PointDerivation.map Φ ξ = PointDerivation.map Ψ ξ := by
    obtain ⟨_, _, _, -, -, -, h₃⟩ := M.exists_isIsogeny_dual
    refine h₃.injective_map hHd' (eq_of_map_include_eq (eq_of_map_include_eq ?_ ?_) ?_)
    · refine PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ ξ) ?_
      have h := h₁ a
      rwa [M.fst_apply] at h
    · refine PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ ξ) ?_
      have h := h₂ a
      rwa [M.snd_apply] at h
    · let i := M.dualHom.comp (FDComod.includeRightBialgHom k _ _)
      exact (map_eq_zero_of_closure_positiveCoroots hS hsc (Φ.comp i) ξ).trans
        (map_eq_zero_of_closure_positiveCoroots hS hsc (Ψ.comp i) ξ).symm
  exact bialgHom_ext_pinning (P := PS) hS (fun _ => key _) fun _ _ => key _

end Doubled

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] [Algebra.FiniteType k Hd]
  [ConnectedSpace (PrimeSpectrum Hd)] {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] {Λ₂ : Type u} [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P' : Pinning k H' Λ₂}
  {Hd₂ : Type u} [CommRing Hd₂] [HopfAlgebra k Hd₂] [Algebra.FiniteType k Hd₂]
  [ConnectedSpace (PrimeSpectrum Hd₂)] {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z]
  [Module.Finite ℤ Z] {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)} {m : Module.Dual ℤ Λ₂ →+ ℤ}
  {hGd₂ : IsReductive k Hd₂} {hm : Pd₂.IsDominant m}
  {M : DoubledGroup Z P Pd P' (leviPinning hGd₂ Pd₂ hm)} {n : ℕ} {β : Fin n → Module.Dual ℤ Λ}
  {β' : Fin (2 * n + 1) → Module.Dual ℤ Λ₂}
  {C : Type u} [CommRing C] [HopfAlgebra k C] [ConnectedSpace (PrimeSpectrum C)]
  {u : Fin (n + 1) → Fin (n + 1) → C} {X Y : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y] {PC : Pinning k C X}
  {PS : Pinning k (SpecialLinearFunctions k (n + 1)) Y} {e : Basis (Fin (n + 1)) ℤ X}
  {c : Fin (n + 1) → Y} {Q : Pinning k (C ⊗[k] SpecialLinearFunctions k (n + 1)) (X × Y)}
  {Ψ : Hd₂ ⧸ fixedIdeal (innerAction Pd₂.torus) m →ₐc[k] C ⊗[k] SpecialLinearFunctions k (n + 1)}
  {f : Module.Dual ℤ Λ₂ →+ X × Y}

/-- **The second factor and the diagonal of pairs of matrices.**  If pairs of matrices cover the
Levi subgroup with two equal blocks, by `Ψ`, the second matrix covers the second factor, and the
pairs of equal matrices the diagonal. -/
theorem DoubledGroup.IsBlockLevi.exists_factorHoms (hM : M.IsBlockLevi Pd₂ m β β')
    (hGd : IsReductive k Hd) (hC : IsReductive k C) (hu : IsGeneralLinear (k := k) u)
    (hS : IsTypeA PS fun i : Fin n => c i.castSucc - c i.succ)
    (hSc : AddSubgroup.closure PS.positiveCoroots = ⊤)
    (hCt : ∀ i j, PC.torus (u i j) =
      Matrix.diagonal (fun i => AddMonoidAlgebra.single (e i) (1 : k)) i j)
    (hSt : ∀ i j, PS.torus (entry k (n + 1) i j) =
      Matrix.diagonal (fun i => AddMonoidAlgebra.single (c i) (1 : k)) i j)
    (hCv : ∀ (i : Fin n) a b, PointDerivation.toForm k C (PC.rootVector (e i.castSucc - e i.succ))
      (u a b) = Matrix.single i.castSucc i.succ (1 : k) a b)
    (hSv : ∀ (i : Fin n) a b, PointDerivation.toForm k _ (PS.rootVector (c i.castSucc - c i.succ))
      (entry k (n + 1) a b) = Matrix.single i.castSucc i.succ (1 : k) a b)
    (hQ : IsProduct PC PS Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hΨ : IsIsogeny Q (leviPinning hGd₂ Pd₂ hm) Ψ f)
    (hf₁ : ∀ i : Fin n, f (β' ⟨i, by omega⟩) = (e i.castSucc - e i.succ, 0))
    (hf₂ : ∀ i : Fin n, f (β' ⟨n + 1 + i, by omega⟩) = (0, c i.castSucc - c i.succ)) :
    ∃ (ψ : Hd →ₐc[k] SpecialLinearFunctions k (n + 1))
      (ρ : C →ₐc[k] SpecialLinearFunctions k (n + 1)),
      Function.Injective ψ ∧ (∀ i j, ρ (u i j) = entry k (n + 1) i j) ∧
      (∀ a, Ψ (M.snd a) = 1 ⊗ₜ ψ a) ∧
      ∀ x, ψ (M.diagonal x) = Algebra.TensorProduct.productMap
        (ρ : C →ₐ[k] SpecialLinearFunctions k (n + 1)) (AlgHom.id k _) (Ψ x) := by
  obtain ⟨hSr, _, -⟩ := exists_isTypeA_specialLinear k n
  have : Algebra.Smooth k (SpecialLinearFunctions k (n + 1)) := hSr.1
  obtain ⟨hCS, _⟩ := isReductive_tensorProduct hC hSr
  obtain ⟨ψ, g, hψ, hg⟩ := hS.exists_isIsogeny hSr hSc hM.isTypeA hGd hM.closure_range
  obtain ⟨ρ, hρ⟩ := hu.exists_bialgHom (v := entry k (n + 1))
    ⟨SpecialLinearFunctions.comulAlg_entry k _, SpecialLinearFunctions.counitAlg_entry k _⟩
  have h₁ (i : Fin n) := M.map_rootVector_first (hM.apply_first i)
  have h₂ (i : Fin n) := M.map_rootVector_second (hM.apply_last i)
  have hq₁ (x) : Q.rootVector (x, 0) =
      PointDerivation.map (leftFactor k C _) (PC.rootVector x) := hQ.rootVector_left_eq x
  have hq₂ (y) : Q.rootVector (0, y) =
      PointDerivation.map (rightFactor k C _) (PS.rootVector y) := hQ.rootVector_right_eq y
  have hψv (i : Fin n) : PointDerivation.map ψ (PS.rootVector (c i.castSucc - c i.succ)) =
      Pd.rootVector (β i) := hg i ▸ hψ.map_rootVector (β i)
  -- the second factor
  have hsnd : Ψ.comp M.snd = (FDComod.includeRightBialgHom k C _).comp ψ := by
    refine bialgHom_ext_pinning (P := Q) hCS (fun l => ?_) fun α hα => ?_
    · refine (congrArg (PointDerivation.map M.snd) (hΨ.map_torusLie l)).trans
        ((M.map_torusLie _).2.trans (Eq.symm ?_))
      refine (congrArg (PointDerivation.map ψ) (hQ.map_includeRight_torusLie l)).trans
        ((hψ.map_torusLie _).trans (congrArg _ (AddMonoidHom.eq_of_eqOn_dense hM.closure_range ?_)))
      rintro _ ⟨i, rfl⟩
      exact congrArg l ((congrArg (Prod.mk 0) (hg i)).trans ((hf₂ i).symm.trans
        (congrArg f (LinearMap.ext (hM.apply_last i)))))
    · obtain ⟨α, h, rfl⟩ := (hΨ.image_simpleRoots hCS).ge hα
      obtain ⟨h, h'⟩ := (simpleRoots_leviBorelTorus hGd₂ _ hm).le h
      obtain ⟨i, rfl⟩ := hM.isTypeA'.range_eq.ge h
      refine (congrArg (PointDerivation.map M.snd) (hΨ.map_rootVector _)).trans ?_
      rcases exists_index ((hM.apply_eq_zero_iff i).1 h') with ⟨j, rfl | rfl⟩
      · rw [(h₁ j).2, hf₁, hq₁]
        exact ((congrArg (PointDerivation.map ψ) (map_includeRight_map_leftFactor _)).trans
          (map_zero _)).symm
      · rw [(h₂ j).2, hf₂, hq₂, ← hψv]
        exact (congrArg (PointDerivation.map ψ) (map_includeRight_map_rightFactor _)).symm
  -- pairs of equal matrices
  let μ : C ⊗[k] SpecialLinearFunctions k (n + 1) →ₐc[k] SpecialLinearFunctions k (n + 1) :=
    (Bialgebra.mulBialgHom k _).comp (Bialgebra.TensorProduct.map ρ (.id k _))
  have hμ : (μ : C ⊗[k] SpecialLinearFunctions k (n + 1) →ₐ[k] _) =
      Algebra.TensorProduct.productMap (ρ : C →ₐ[k] _) (AlgHom.id k _) :=
    Algebra.TensorProduct.ext' fun a b => by simp [μ]
  have hμr (a) : μ (1 ⊗ₜ a) = a := (DFunLike.congr_fun hμ (1 ⊗ₜ a)).trans (by simp)
  have hμ₁ (ξ) : PointDerivation.map (FDComod.includeLeftBialgHom k C _)
      (PointDerivation.map μ ξ) = PointDerivation.map ρ ξ :=
    PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ ξ)
      ((DFunLike.congr_fun hμ (a ⊗ₜ 1)).trans (mul_one (ρ a)))
  have hμ₂ (ξ) : PointDerivation.map (FDComod.includeRightBialgHom k C _)
      (PointDerivation.map μ ξ) = ξ :=
    PointDerivation.ext fun a => congrArg (PointDerivation.toForm k _ ξ) (hμr a)
  let r := (e.constr ℤ c).toAddMonoidHom
  have hr (i) : r (e i) = c i := e.constr_basis ℤ c i
  have hρt (l) : PointDerivation.map ρ (torusLie PS.torus l) = torusLie PC.torus (l.comp r) :=
    hu.pointDerivation_ext fun a b => by
      rw [PointDerivation.toForm_map, hρ, toForm_torusLie, toForm_torusLie, hSt, hCt]
      by_cases h : a = b
      · simp [h, characterForm_single, hr]
      · simp [h]
  have hρv (i : Fin n) : PointDerivation.map ρ (PS.rootVector (c i.castSucc - c i.succ)) =
      PC.rootVector (e i.castSucc - e i.succ) :=
    hu.pointDerivation_ext fun a b => by rw [PointDerivation.toForm_map, hρ, hSv, hCv]
  have hfst : μ.comp (Ψ.comp M.fst) = ψ := by
    refine bialgHom_ext_pinning (P := PS) hSr (fun l => ?_) fun α hα => ?_
    · have h : PointDerivation.map μ (torusLie PS.torus l) =
          torusLie Q.torus (l.comp (r.coprod (.id Y))) := by
        refine eq_of_map_include_eq ?_ ?_
        · rw [hμ₁, hρt, hQ.map_includeLeft_torusLie, AddMonoidHom.comp_assoc,
            AddMonoidHom.coprod_comp_inl]
        · rw [hμ₂, hQ.map_includeRight_torusLie, AddMonoidHom.comp_assoc,
            AddMonoidHom.coprod_comp_inr, AddMonoidHom.comp_id]
      refine (congrArg (fun ξ => PointDerivation.map M.fst (PointDerivation.map Ψ ξ)) h).trans ?_
      rw [hΨ.map_torusLie, (M.map_torusLie _).1, hψ.map_torusLie]
      refine congrArg _ (AddMonoidHom.eq_of_eqOn_dense hM.closure_range ?_)
      rintro _ ⟨i, rfl⟩
      refine congrArg l ((congrArg (fun γ => r.coprod (.id Y) (f γ)) (LinearMap.ext fun x =>
        (hM.apply_first i x).symm)).trans ((congrArg (r.coprod (.id Y)) (hf₁ i)).trans ?_))
      simp [hr, hg]
    · obtain ⟨i, rfl⟩ := hS.range_eq.ge hα
      have h : PointDerivation.map μ (PS.rootVector (c i.castSucc - c i.succ)) =
          Q.rootVector (f (β' ⟨i, by omega⟩)) + Q.rootVector (f (β' ⟨n + 1 + i, by omega⟩)) := by
        rw [hf₁, hf₂, hq₁, hq₂]
        refine eq_of_map_include_eq ?_ ?_
        · rw [hμ₁, hρv, map_add, map_includeLeft_map_leftFactor, map_includeLeft_map_rightFactor,
            add_zero]
        · rw [hμ₂, map_add, map_includeRight_map_leftFactor, map_includeRight_map_rightFactor,
            zero_add]
      refine (congrArg (fun ξ => PointDerivation.map M.fst (PointDerivation.map Ψ ξ)) h).trans ?_
      rw [map_add, map_add, hΨ.map_rootVector, hΨ.map_rootVector, (h₁ i).1, (h₂ i).1, add_zero]
      exact (hψv i).symm
  refine ⟨ψ, ρ, hψ.injective_hom hSr hGd, hρ, DFunLike.congr_fun hsnd, fun x => ?_⟩
  have h : ψ.comp M.diagonal = μ.comp Ψ :=
    M.bialgHom_ext (isReductive_levi hGd₂ Pd₂.toBorelTorus m) hSr hSc
      (fun a => (congrArg ψ (M.diagonal_fst a)).trans (DFunLike.congr_fun hfst a).symm) fun a =>
        (congrArg ψ (M.diagonal_snd a)).trans
          ((congrArg μ (DFunLike.congr_fun hsnd a)).trans (hμr _)).symm
  exact (DFunLike.congr_fun h x).trans (DFunLike.congr_fun hμ (Ψ x))

end MainEquivalence

end
