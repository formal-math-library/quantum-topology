import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.AntiparallelBigon.BothWideTables
import Mathlib.RingTheory.FiniteType

/-!
# Two wide edges as copies and the strands pulled apart

Where both crossings of an antiparallel bigon are wide, `n - 2` copies of the arcs at the
crossings and one pair of arcs of the strands pulled apart fill the model. Thus the resolution is
their sum up to homotopy.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon

open MatrixFactorization

variable {ρ : Bool} {l : ℕ}

variable {y₁ y₂ e : BothRoot ρ l} (hy : IsApartTriple ρ l y₁ y₂ e)

/-- A vector at one set of rows. -/
abbrev atSet (T : Finset (Fin 2)) : BothRoot ρ l →ₗ[MvPolynomial (Fin 4) ℚ]
    (Finset (Fin 2) → BothRoot ρ l) :=
  LinearMap.single _ (fun _ => BothRoot ρ l) T

include hy in
/-- The copies and the strands pulled apart span the model. -/
theorem surjective_coprod :
    Function.Surjective ((loopValues ρ l l).coprod (tableMap ρ l (apartTable ρ l y₁ y₂ e))) := by
  classical
  set E := elimBoth (ρ := ρ) (l + 1)
  set Φ := (loopValues ρ l l).coprod (tableMap ρ l (apartTable ρ l y₁ y₂ e))
  set N := LinearMap.range Φ
  set r := AdjoinRoot.root (bothModulus ρ l)
  set c := algebraMap _ (BothRoot ρ l) (endCoeff ρ 0) - r with hc
  rw [← LinearMap.range_eq_top, eq_top_iff]
  have hA : ∀ S, (fun T => apartTable ρ l y₁ y₂ e T S) ∈ N := fun S =>
    ⟨(0, Pi.single S 1), by simp [Φ, tableMap_single]⟩
  have hL : ∀ (j : ℕ) (S), j < l → (fun T => r ^ j * loopTable ρ l T S) ∈ N := fun j S hj =>
    ⟨(Pi.single ⟨j, hj⟩ (Pi.single S 1), 0), by
      rw [LinearMap.coprod_apply, map_zero, add_zero, loopValues_apply,
        Finset.sum_eq_single (⟨j, hj⟩ : Fin l) (fun i _ hi => by simp [Pi.single_eq_of_ne hi])
          (by simp)]
      simp [tableMap_single, r]⟩
  have hsign : ∀ {v : Finset (Fin 2) → BothRoot ρ l},
      (fun T => E.evaluation (stepSign ρ) * v T) ∈ N → v ∈ N := by
    intro v hv
    cases ρ
    · simpa [stepSign] using hv
    · have := N.neg_mem hv
      simpa [stepSign, Pi.neg_def] using this
  have hL' : ∀ (j : ℕ), j < l →
      (c * r ^ j) • (Pi.single ∅ 1 : Finset (Fin 2) → BothRoot ρ l) +
          atSet Finset.univ (crossValue ρ (l + 1) * r ^ j) ∈ N ∧
        atSet {0} (r ^ j) ∈ N ∧ -atSet {0} (r ^ j) - atSet {1} (c * r ^ j) ∈ N ∧
        -atSet Finset.univ (r ^ j) ∈ N := by
    intro j hj
    refine ⟨hsign ?_, hsign ?_, hsign ?_, hsign ?_⟩
    · convert hL j ∅ hj using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [loopTable, atSet, hc, r, E] <;> ring
    · convert hL j {0} hj using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [loopTable, atSet, r, E]
      ring
    · convert hL j {1} hj using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [loopTable, atSet, hc, r, E] <;> ring
    · convert hL j Finset.univ hj using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [loopTable, atSet, r, E]
      ring
  have hA' : atSet {0} (y₁ + y₂) + atSet {1} e ∈ N ∧
      atSet ∅ 1 + atSet Finset.univ y₁ ∈ N ∧
      -atSet ∅ 1 + atSet Finset.univ y₂ ∈ N ∧ atSet {1} (1 : BothRoot ρ l) ∈ N := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · convert hA ∅ using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [apartTable, atSet]
    · convert hA {0} using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [apartTable, atSet]
    · convert hA {1} using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [apartTable, atSet]
    · convert hA Finset.univ using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;>
        simp (decide := true) [apartTable, atSet]
  have hfill : ∀ T, (∀ j ≤ l, atSet T (r ^ j) ∈ N) → ∀ x, atSet T x ∈ N := by
    intro T h x
    rw [eq_rootCombination x, rootCombination, map_sum]
    refine N.sum_mem fun i hi => ?_
    rw [← Algebra.smul_def, map_smul]
    exact N.smul_mem _ (h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)))
  have hstep : ∀ T, atSet T 1 ∈ N → (∀ j < l, atSet T (c * r ^ j) ∈ N) →
      ∀ j ≤ l, atSet T (r ^ j) ∈ N := by
    intro T h1 h j hj
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      have he : r ^ (j + 1) = endCoeff ρ 0 • r ^ j - c * r ^ j := by
        rw [hc, Algebra.smul_def, pow_succ']
        ring
      rw [he, map_sub, map_smul]
      exact N.sub_mem (N.smul_mem _ (ih (by omega))) (h j (by omega))
  have hlead : ∀ T, (∀ j < l, atSet T (r ^ j) ∈ N) → atSet T (y₁ + y₂) ∈ N →
      ∀ j ≤ l, atSet T (r ^ j) ∈ N := by
    intro T h hsum j hj
    rcases hj.lt_or_eq with hj' | rfl
    · exact h j hj'
    obtain ⟨g, q, hq, hg, he⟩ := hy.leading
    rw [he, rootCombination, Finset.sum_range_succ, map_add, map_sum, hg] at hsum
    have hlow : ∑ i ∈ Finset.range j, atSet T
        (algebraMap _ (BothRoot ρ j) (g i) * r ^ i) ∈ N :=
      N.sum_mem fun i hi => by
        rw [← Algebra.smul_def, map_smul]
        exact N.smul_mem _ (h i (Finset.mem_range.1 hi))
    have htop := N.smul_mem (C q⁻¹ : MvPolynomial (Fin 4) ℚ) ((N.add_mem_iff_right hlow).1 hsum)
    rwa [← Algebra.smul_def, map_smul, smul_smul, ← map_mul, inv_mul_cancel₀ hq, map_one,
      one_smul] at htop
  have h1 : ∀ x, atSet {1} x ∈ N := hfill _ (hstep _ hA'.2.2.2 fun j hj => by
    obtain ⟨-, ha, hb, -⟩ := hL' j hj
    have := N.neg_mem (N.add_mem hb ha)
    simpa using this)
  have h0 : ∀ x, atSet {0} x ∈ N := hfill _ (hlead _ (fun j hj => (hL' j hj).2.1)
    (by simpa using N.sub_mem hA'.1 (h1 e)))
  have hU : ∀ x, atSet Finset.univ x ∈ N := hfill _ (hlead _
    (fun j hj => by simpa using N.neg_mem (hL' j hj).2.2.2)
    (by
      have h := N.add_mem hA'.2.1 hA'.2.2.1
      rwa [add_add_add_comm, add_neg_cancel, zero_add, ← map_add] at h))
  have he : ∀ x, atSet ∅ x ∈ N := hfill _ (hstep _
    (by simpa using N.sub_mem hA'.2.1 (hU y₁)) fun j hj => by
      have h := N.sub_mem (hL' j hj).1 (hU (crossValue ρ (l + 1) * r ^ j))
      rw [add_sub_cancel_right] at h
      convert h using 1
      funext T
      rcases finset_two T with rfl | rfl | rfl | rfl <;> simp (decide := true) [atSet])
  intro v _
  have hv : v = atSet ∅ (v ∅) + atSet {0} (v {0}) + atSet {1} (v {1}) +
      atSet Finset.univ (v Finset.univ) := by
    funext T
    rcases finset_two T with rfl | rfl | rfl | rfl <;> simp (decide := true) [atSet]
  rw [hv]
  exact N.add_mem (N.add_mem (N.add_mem (he _) (h0 _)) (h1 _)) (hU _)

include hy in
/-- They fill the model freely. -/
theorem bijective_coprod :
    Function.Bijective ((loopValues ρ l l).coprod (tableMap ρ l (apartTable ρ l y₁ y₂ e))) := by
  classical
  set Φ := (loopValues ρ l l).coprod (tableMap ρ l (apartTable ρ l y₁ y₂ e))
  have hsurj : Function.Surjective Φ := surjective_coprod hy
  refine ⟨?_, hsurj⟩
  have : Module.Finite (MvPolynomial (Fin 4) ℚ) EndRing :=
    Module.Finite.equiv endValue.symm.toLinearEquiv
  let split : (Fin (l + 1) → Finset (Fin 2) → EndRing) →ₗ[MvPolynomial (Fin 4) ℚ]
      (Fin l → Finset (Fin 2) → EndRing) × (Finset (Fin 2) → EndRing) :=
    (LinearMap.pi fun j => LinearMap.proj j.castSucc).prod (LinearMap.proj (Fin.last l))
  have hsplit : Function.Surjective split := fun x =>
    ⟨Fin.snoc x.1 x.2, Prod.ext (funext fun j => by simp [split]) (by simp [split])⟩
  let R := LinearEquiv.ofBijective ((elimBoth (ρ := ρ) (l + 1)).rootValues (fun _ => 1) (l + 1))
    ((elimBoth (ρ := ρ) (l + 1)).rootValues_bijective (fun _ => Or.inl rfl)
      (natDegree_bothModulus ρ l))
  let f := R.symm.toLinearMap ∘ₗ Φ ∘ₗ split
  have hf : Function.Injective f := OrzechProperty.injective_of_surjective_endomorphism f
    (R.symm.surjective.comp (hsurj.comp hsplit))
  intro x y hxy
  obtain ⟨a, rfl⟩ := hsplit x
  obtain ⟨b, rfl⟩ := hsplit y
  exact congrArg split (hf (congrArg R.symm hxy))

/-- Two wide edges are the copies and the strands pulled apart, up to homotopy. -/
theorem exists_both_splitting :
    ∃ (pa : (classFunctor ρ (l + 1 + 1)).obj (state ρ (l + 1 + 1) Finset.univ) ⟶
        (classFunctor ρ (l + 1 + 1)).obj (copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l))
      (ps : (classFunctor ρ (l + 1 + 1)).obj (arcs ρ (l + 1 + 1) true) ⟶
        (classFunctor ρ (l + 1 + 1)).obj (state ρ (l + 1 + 1) Finset.univ))
      (pp : (classFunctor ρ (l + 1 + 1)).obj (state ρ (l + 1 + 1) Finset.univ) ⟶
        (classFunctor ρ (l + 1 + 1)).obj (arcs ρ (l + 1 + 1) true)),
      (classFunctor ρ (l + 1 + 1)).map (bothHom ρ (l + 1) l) ≫ pa = 𝟙 _ ∧
      (classFunctor ρ (l + 1 + 1)).map (bothHom ρ (l + 1) l) ≫ pp = 0 ∧ ps ≫ pp = 𝟙 _ ∧
      pa ≫ (classFunctor ρ (l + 1 + 1)).map (bothHom ρ (l + 1) l) + pp ≫ ps = 𝟙 _ := by
  obtain ⟨y₁, y₂, e, hy⟩ := exists_isApartTriple ρ l
  let F := classFunctor ρ (l + 1 + 1)
  set E := elimBoth (ρ := ρ) (l + 1)
  have hHiso : IsIso (F.map E.hom) := isIso_map_of_isHomotopyEquiv E.isHomotopyEquiv_hom
  let f₁ := loopValues ρ l l
  let f₂ := tableMap ρ l (apartTable ρ l y₁ y₂ e)
  let Φ := LinearEquiv.ofBijective (f₁.coprod f₂) (bijective_coprod hy)
  let ι₁ : copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l ⟶ E.model :=
    bothHom ρ (l + 1) l ≫ E.hom
  let ι₂ : arcs ρ (l + 1 + 1) true ⟶ E.model :=
    ⟨f₂, apartTable_isHomogeneousMap hy, apartTable_comm hy⟩
  have hι₁ : ι₁.1 = f₁ := by
    refine (degreeZeroPart_comp _ E.hom).trans
      ((congrArg (fun f => GradedFreeModule.shiftPart f 0 0) ?_).trans
        (loopTable_isHomogeneousMap l).shiftPart_eq)
    exact LinearMap.ext fun u => hom_generators_both ρ l u
  let g₁ : E.model.Carrier →ₗ[MvPolynomial (Fin 4) ℚ]
      (copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l).Carrier :=
    LinearMap.fst _ _ _ ∘ₗ Φ.symm.toLinearMap
  let g₂ : E.model.Carrier →ₗ[MvPolynomial (Fin 4) ℚ] (arcs ρ (l + 1 + 1) true).Carrier :=
    LinearMap.snd _ _ _ ∘ₗ Φ.symm.toLinearMap
  have hd : ∀ a b, E.model.differential (f₁ a + f₂ b) =
      f₁ ((copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l).differential a) +
        f₂ ((arcs ρ (l + 1 + 1) true).differential b) := fun a b =>
    (map_add E.model.differential _ _).trans (congrArg₂ (· + ·)
      (by rw [← hι₁]; exact LinearMap.congr_fun ι₁.2.2 a)
      (LinearMap.congr_fun (apartTable_comm hy) b))
  have hdinv : ∀ v, Φ.symm (E.model.differential v) =
      ((copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l).differential (g₁ v),
        (arcs ρ (l + 1 + 1) true).differential (g₂ v)) := fun v => by
    refine Φ.injective ((Φ.apply_symm_apply _).trans ?_)
    exact (congrArg E.model.differential (Φ.apply_symm_apply v).symm).trans (hd _ _)
  have hc₁ : (copies ρ (l + 1 + 1) (2 - ((l + 1 : ℕ) : ℤ)) l).differential ∘ₗ g₁ =
      g₁ ∘ₗ E.model.differential :=
    LinearMap.ext fun v => (congrArg Prod.fst (hdinv v)).symm
  have hc₂ : (arcs ρ (l + 1 + 1) true).differential ∘ₗ g₂ = g₂ ∘ₗ E.model.differential :=
    LinearMap.ext fun v => (congrArg Prod.snd (hdinv v)).symm
  let π₁ := degreeZeroPart g₁ hc₁
  let π₂ := degreeZeroPart g₂ hc₂
  have hzero : ∀ {M N : MatrixFactorization (l + 1 + 1) (boundaryPotential (l + 1 + 1) (inward ρ))},
      GradedFreeModule.shiftPart (M := M.toGradedFreeModule) (N := N.toGradedFreeModule) 0 0 0 =
        0 := fun {M N} => by
    have h := GradedFreeModule.shiftPart_sub (M := M.toGradedFreeModule)
      (N := N.toGradedFreeModule) 0 0 0 0
    rwa [sub_self, sub_self] at h
  have hright : ∀ {M N P : MatrixFactorization (l + 1 + 1)
      (boundaryPotential (l + 1 + 1) (inward ρ))} (f : M ⟶ N)
      (g : N.Carrier →ₗ[MvPolynomial (Fin 4) ℚ] P.Carrier)
      (hg : P.differential ∘ₗ g = g ∘ₗ N.differential),
      (f ≫ degreeZeroPart g hg).1 = GradedFreeModule.shiftPart (g ∘ₗ f.1) 0 0 :=
    fun f g _ => by
      have h := GradedFreeModule.shiftPart_comp_right f.2.1 g 0 0
      rw [add_zero, add_zero] at h
      exact h.symm
  have hs₁ : ∀ u, Φ.symm (f₁ u) = (u, 0) := fun u => Φ.injective <| by
    rw [Φ.apply_symm_apply]
    show f₁ u = f₁ u + f₂ 0
    rw [map_zero, add_zero]
  have hs₂ : ∀ h, Φ.symm (f₂ h) = (0, h) := fun h => Φ.injective <| by
    rw [Φ.apply_symm_apply]
    show f₂ h = f₁ 0 + f₂ h
    rw [map_zero, zero_add]
  have e₁ : ι₁ ≫ π₁ = 𝟙 _ := hom_ext <| (hright ι₁ g₁ hc₁).trans <| by
    rw [show g₁ ∘ₗ ι₁.1 = LinearMap.id from hι₁ ▸ LinearMap.ext fun u => congrArg Prod.fst (hs₁ u)]
    exact GradedFreeModule.isHomogeneousMap_id.shiftPart_eq
  have e₂ : ι₁ ≫ π₂ = 0 := hom_ext <| (hright ι₁ g₂ hc₂).trans <| by
    rw [show g₂ ∘ₗ ι₁.1 = 0 from hι₁ ▸ LinearMap.ext fun u => congrArg Prod.snd (hs₁ u)]
    exact hzero
  have e₃ : ι₂ ≫ π₂ = 𝟙 _ := hom_ext <| (hright ι₂ g₂ hc₂).trans <| by
    rw [show g₂ ∘ₗ ι₂.1 = LinearMap.id from LinearMap.ext fun u => congrArg Prod.snd (hs₂ u)]
    exact GradedFreeModule.isHomogeneousMap_id.shiftPart_eq
  have e₄ : π₁ ≫ ι₁ + π₂ ≫ ι₂ = 𝟙 _ := hom_ext <| by
    show (π₁ ≫ ι₁).1 + (π₂ ≫ ι₂).1 = _
    rw [degreeZeroPart_comp, degreeZeroPart_comp, ← GradedFreeModule.shiftPart_add,
      show ι₁.1 ∘ₗ g₁ + ι₂.1 ∘ₗ g₂ = LinearMap.id from hι₁ ▸
        LinearMap.ext fun v => Φ.apply_symm_apply v]
    exact GradedFreeModule.isHomogeneousMap_id.shiftPart_eq
  have hι : F.map (bothHom ρ (l + 1) l) ≫ F.map E.hom = F.map ι₁ := (F.map_comp _ _).symm
  refine ⟨F.map E.hom ≫ F.map π₁, F.map ι₂ ≫ inv (F.map E.hom),
    F.map E.hom ≫ F.map π₂, ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, hι, ← F.map_comp, e₁, F.map_id]
  · rw [← Category.assoc, hι, ← F.map_comp, e₂, F.map_zero]
  · rw [Category.assoc, IsIso.inv_hom_id_assoc, ← F.map_comp, e₃, F.map_id]
  · have hb : F.map (bothHom ρ (l + 1) l) = F.map ι₁ ≫ inv (F.map E.hom) := by
      rw [← hι, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    rw [hb, Category.assoc, Category.assoc, ← Category.assoc (F.map π₁),
      ← Category.assoc (F.map π₂), ← Preadditive.comp_add, ← Preadditive.add_comp, ← F.map_comp,
      ← F.map_comp, ← F.map_add, e₄, F.map_id, Category.id_comp, IsIso.hom_inv_id]

end Canon.LinkHomology.KhovanovRozansky.AntiparallelBigon
