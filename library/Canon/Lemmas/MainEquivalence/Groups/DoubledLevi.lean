import Canon.Lemmas.LanglandsStatement.Whittaker.TorusGroup
import Canon.Lemmas.MainEquivalence.Groups.FiniteIndex
import Canon.Lemmas.MainEquivalence.Groups.FundamentalWeights
import Canon.Lemmas.MainEquivalence.Groups.Product
import Canon.Lemmas.MainEquivalence.Parabolic.DualLevi
import Canon.Lemmas.MainEquivalence.Torus.Reductive
import Canon.MainEquivalence.TypeA

/-!
# The Levi subgroup of a doubled special linear group

The simply connected group of type `A` and rank `2 m + 1` has a Levi subgroup that leaves out the
middle node.  The product of two groups of rank `m` and a torus of rank one maps onto it.

## Main results

* `MainEquivalence.exists_isIsogeny_levi`
-/

noncomputable section

open HopfAlgebra Module TensorProduct SatakeTheory.Parabolic

universe u

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] {P : Pinning k H X} {m : ℕ} {α : Fin m → X}
  {H' : Type u} [CommRing H'] [HopfAlgebra k H'] [Algebra.FiniteType k H']
  [ConnectedSpace (PrimeSpectrum H')] {X' : Type u} [AddCommGroup X'] [Module.Free ℤ X']
  [Module.Finite ℤ X'] {P' : Pinning k H' X'} {α' : Fin (2 * m + 1) → X'}
  {Z : Type u} [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {PP : Pinning k (H ⊗[k] H) (X × X)}
  {Q : Pinning k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k Z) ((X × X) × Z)}

/-- The coefficients of the cocharacter `(1, .., 1, -1, .., -1)` in the simple coroots. -/
theorem sum_min_mul_A {i : Fin (2 * m + 1)} (hi : (i : ℕ) ≠ m) :
    ∑ j : Fin (2 * m + 1), min ((j : ℤ) + 1) (2 * m + 1 - j) * CartanMatrix.A (2 * m + 1) i j =
      0 := by
  have hi' := i.2
  have h (t : ℕ) : ∑ j ∈ Finset.range t, min ((j : ℤ) + 1) (2 * m + 1 - j) *
        (if (i : ℕ) = j then 2 else if (i : ℕ) + 1 = j ∨ j + 1 = i then -1 else 0) =
      if t < i then 0 else if t = i then -min (i : ℤ) (2 * m + 2 - i) else
        if t = i + 1 then 2 * min ((i : ℤ) + 1) (2 * m + 1 - i) - min (i : ℤ) (2 * m + 2 - i) else
        0 := by
    induction t with
    | zero => simp; omega
    | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      split_ifs <;> omega
  have h₁ := h (2 * m + 1)
  rw [← Fin.sum_univ_eq_sum_range (fun j => min ((j : ℤ) + 1) (2 * m + 1 - j) *
        (if (i : ℕ) = j then 2 else if (i : ℕ) + 1 = j ∨ j + 1 = i then -1 else 0))] at h₁
  refine (Finset.sum_congr rfl fun j _ => ?_).trans (h₁.trans ?_)
  · simp [CartanMatrix.A, Fin.ext_iff]
  · split_ifs <;> omega

/-- A free group of rank one has an element of infinite order. -/
theorem exists_generator (hZ : Module.finrank ℤ Z = 1) : ∃ t : Z, ∀ n : ℤ, n • t = 0 → n = 0 := by
  let b := Module.finBasisOfFinrankEq ℤ Z hZ
  exact ⟨b 0, fun n hn => (smul_eq_zero.1 hn).resolve_right (b.ne_zero 0)⟩

/-- A node other than the middle one lies in the first half or in the second half. -/
theorem exists_index {i : Fin (2 * m + 1)} (hi : (i : ℕ) ≠ m) :
    ∃ j : Fin m, ⟨j, by omega⟩ = i ∨ ⟨m + 1 + j, by omega⟩ = i := by
  rcases lt_or_gt_of_ne hi with h | h
  · exact ⟨⟨i, h⟩, .inl rfl⟩
  · exact ⟨⟨i - (m + 1), by omega⟩, .inr (Fin.ext (by simp only; omega))⟩

/-- The coroot of a root of a Levi subgroup is its coroot in the whole group. -/
theorem isCoroot_leviPinning (hH : IsReductive k H) {l : X →+ ℤ} (hl : P.IsDominant l) {β : X}
    (hβ : l β = 0) {c : X →+ ℤ} (hc : P.IsCoroot β c) : (leviPinning hH P hl).IsCoroot β c := by
  obtain ⟨ι, _, R, b, _, hb, -⟩ := exists_triangularFrame hH P
  have : Algebra.Smooth k H := hH.1
  obtain ⟨c', hc', -⟩ := hasBasedRootDatum_leviPinning hH hb hl
  obtain ⟨j, rfl⟩ := hb.range_root.ge hc.1
  exact (hb.isCoroot j).unique P.toBorelTorus hc ▸ hc'.isCoroot ⟨j, hβ⟩

/-- Simply connected groups of type `A`: two copies of the one of rank `m` and a torus of rank one
map by an isogeny onto the Levi subgroup of the one of rank `2 m + 1` that leaves out the middle
node, and the simple roots of the copies are those of the first half and of the second half. -/
theorem exists_isIsogeny_levi (hH : IsReductive k H) (hH' : IsReductive k H') (hα : IsTypeA P α)
    (hsc : AddSubgroup.closure P.positiveCoroots = ⊤) (hα' : IsTypeA P' α')
    (hsc' : AddSubgroup.closure P'.positiveCoroots = ⊤) {l : X' →+ ℤ} (hl : P'.IsDominant l)
    (hlα : ∀ i, l (α' i) = 0 ↔ (i : ℕ) ≠ m) (hZ : Module.finrank ℤ Z = 1)
    (hT : Function.Injective T.torus)
    (hPP : IsProduct P P PP (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))
    (hQ : IsProduct PP T Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _)) :
    ∃ φ f, IsIsogeny Q (leviPinning hH' P' hl) φ f ∧
      ∀ i : Fin m, f (α' ⟨i, by omega⟩) = ((α i, 0), 0) ∧
        f (α' ⟨m + 1 + i, by omega⟩) = ((0, α i), 0) := by
  obtain ⟨ω, hω⟩ := exists_basis_isCoroot hH hsc hα.injective hα.range_eq
  obtain ⟨ω', hω'⟩ := exists_basis_isCoroot hH' hsc' hα'.injective hα'.range_eq
  obtain ⟨t, ht⟩ := exists_generator hZ
  let L (i : Fin m) : Fin (2 * m + 1) := ⟨i, by omega⟩
  let R (i : Fin m) : Fin (2 * m + 1) := ⟨m + 1 + i, by omega⟩
  let M : Fin (2 * m + 1) := ⟨m, by omega⟩
  let κ : X' →ₗ[ℤ] ℤ := ∑ j : Fin (2 * m + 1), min ((j : ℤ) + 1) (2 * m + 1 - j) • ω'.coord j
  let f : X' →ₗ[ℤ] (X × X) × Z :=
    ((ω.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun i => ω'.coord (L i)).prod
      (ω.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun i => ω'.coord (R i))).prod
      (κ.smulRight t)
  have hfL (i : Fin m) (x : X') : ω.coord i (f x).1.1 = ω'.coord (L i) x :=
    congrFun (ω.equivFun.apply_symm_apply _) i
  have hfR (i : Fin m) (x : X') : ω.coord i (f x).1.2 = ω'.coord (R i) x :=
    congrFun (ω.equivFun.apply_symm_apply _) i
  have hκ (i : Fin (2 * m + 1)) (hi : (i : ℕ) ≠ m) : κ (α' i) = 0 := by
    rw [LinearMap.sum_apply, ← sum_min_mul_A hi]
    exact Finset.sum_congr rfl fun j _ => congrArg (_ * ·) (hα'.coroot_apply i j _ (hω' j))
  have hf : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    have hL (i : Fin m) : ω'.coord (L i) x = 0 := by rw [← hfL, hx]; exact map_zero _
    have hR (i : Fin m) : ω'.coord (R i) x = 0 := by rw [← hfR, hx]; exact map_zero _
    have h (j : Fin (2 * m + 1)) (hj : (j : ℕ) ≠ m) : ω'.coord j x = 0 := by
      rcases exists_index hj with ⟨i, rfl | rfl⟩
      exacts [hL i, hR i]
    have hκx : κ x = 0 := ht _ (congrArg Prod.snd hx)
    rw [LinearMap.sum_apply, Finset.sum_eq_single M
      (fun j _ hj => by
        rw [LinearMap.smul_apply, h j fun h => hj (Fin.ext h), smul_zero]) (by simp)] at hκx
    refine ω'.ext_elem fun j => ?_
    rw [map_zero]
    rcases eq_or_ne (j : ℕ) m with hj | hj
    · obtain rfl : j = M := Fin.ext hj
      rw [LinearMap.smul_apply] at hκx
      exact (smul_eq_zero.1 hκx).resolve_left (by omega)
    · exact h j hj
  have hA (i j : Fin (2 * m + 1)) : ω'.coord j (α' i) = CartanMatrix.A (2 * m + 1) i j :=
    hα'.coroot_apply i j _ (hω' j)
  have hA' (i j : Fin m) : ω.repr (α i) j = CartanMatrix.A m i j :=
    hα.coroot_apply i j _ (hω j)
  have hαL (i : Fin m) : f (α' (L i)) = ((α i, 0), 0) := by
    refine Prod.ext (Prod.ext (ω.ext_elem fun j => ?_) (ω.ext_elem fun j => ?_)) ?_
    · refine (hfL j _).trans ?_
      rw [hA, hA']
      simp [CartanMatrix.A, L, Fin.ext_iff]
    · refine (hfR j _).trans ?_
      rw [hA]
      simp [CartanMatrix.A, L, R, Fin.ext_iff]
      omega
    · exact (congrArg (· • t) (hκ (L i) (by simp [L]; omega))).trans (zero_smul _ _)
  have hαR (i : Fin m) : f (α' (R i)) = ((0, α i), 0) := by
    refine Prod.ext (Prod.ext (ω.ext_elem fun j => ?_) (ω.ext_elem fun j => ?_)) ?_
    · refine (hfL j _).trans ?_
      rw [hA]
      simp [CartanMatrix.A, L, R, Fin.ext_iff]
      omega
    · refine (hfR j _).trans ?_
      rw [hA, hA']
      simp [CartanMatrix.A, R, Fin.ext_iff]
      omega
    · exact (congrArg (· • t) (hκ (R i) (by simp [R]; omega))).trans (zero_smul _ _)
  -- the groups
  obtain ⟨hHH, _⟩ := isReductive_tensorProduct hH hH
  have : Algebra.Smooth k (H ⊗[k] H) := hHH.1
  have := connectedSpace_addMonoidAlgebra k Z
  have : Algebra.Smooth k (AddMonoidAlgebra k Z) := (isReductive_addMonoidAlgebra k Z).1
  obtain ⟨hG, _⟩ := isReductive_tensorProduct hHH (isReductive_addMonoidAlgebra k Z)
  have : Algebra.Smooth k ((H ⊗[k] H) ⊗[k] AddMonoidAlgebra k Z) := hG.1
  have hL : IsReductive k (H' ⧸ fixedIdeal (innerAction P'.torus) l) := by
    obtain ⟨ι, _, R, -, _, ⟨F⟩⟩ := hH'.exists_rootDecomposition P'.torus_surjective fun ξ hξ =>
      IsReductive.mem_range_torusLieHom_of_forall_lie_eq_zero P'.torus_surjective
        P'.isMaximalTorus hH' hξ
    exact isReductive_fixed F l
  have hfin : Finite (((X × X) × Z) ⧸ f.toAddMonoidHom.range) := by
    rw [finite_quotient_range_iff hf, Module.finrank_eq_card_basis ω', Module.finrank_prod,
      Module.finrank_prod, Module.finrank_eq_card_basis ω, hZ, Fintype.card_fin, Fintype.card_fin]
    omega
  have hroot : f.toAddMonoidHom '' (leviPinning hH' P' hl).simpleRoots = Q.simpleRoots := by
    have hT' : T.simpleRoots = ∅ :=
      Set.subset_eq_empty (T.simpleRoots_subset.trans T.positiveRoots_subset)
        (BorelTorus.roots_eq_empty_of_injective hT)
    rw [hQ.simpleRoots_eq, hPP.simpleRoots_eq, hT',
      Set.image_empty, Set.union_empty, ← hα.range_eq]
    refine (congrArg _ (simpleRoots_leviBorelTorus hH' _ hl)).trans ?_
    rw [← hα'.range_eq]
    refine Set.Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨⟨i, rfl⟩, hi⟩, rfl⟩
      rcases exists_index ((hlα i).1 hi) with ⟨j, rfl | rfl⟩
      · exact ⟨_, .inl ⟨_, ⟨j, rfl⟩, rfl⟩, (hαL j).symm⟩
      · exact ⟨_, .inr ⟨_, ⟨j, rfl⟩, rfl⟩, (hαR j).symm⟩
    · rintro _ ⟨_, ⟨_, ⟨j, rfl⟩, rfl⟩ | ⟨_, ⟨j, rfl⟩, rfl⟩, rfl⟩
      · exact ⟨_, ⟨⟨L j, rfl⟩, (hlα _).2 (by simp only [L]; omega)⟩, hαL j⟩
      · exact ⟨_, ⟨⟨R j, rfl⟩, (hlα _).2 (by simp only [R]; omega)⟩, hαR j⟩
  obtain ⟨φ, hφ⟩ := exists_isIsogeny (P₁ := Q) (P₂ := leviPinning hH' P' hl)
    (f := f.toAddMonoidHom) hG hL hf hfin hroot fun β hβ c hc => by
      obtain ⟨hβ, hβl⟩ := (simpleRoots_leviBorelTorus hH' _ hl).le hβ
      rw [← hα'.range_eq] at hβ
      obtain ⟨i, rfl⟩ := hβ
      refine isCoroot_leviPinning hH' hl hβl ?_
      rcases exists_index ((hlα i).1 hβl) with ⟨j, rfl | rfl⟩
      · have h := hQ.isCoroot_left (hPP.isCoroot_left (hω j)
            (c' := (ω.coord j).toAddMonoidHom.comp (AddMonoidHom.fst X X)) rfl
            (AddMonoidHom.ext fun x => map_zero (ω.coord j)))
          (c' := ((ω.coord j).toAddMonoidHom.comp (AddMonoidHom.fst X X)).comp
            (AddMonoidHom.fst (X × X) Z)) rfl (AddMonoidHom.ext fun x => map_zero (ω.coord j))
        rw [show f.toAddMonoidHom (α' ⟨j, _⟩) = _ from hαL j] at hc
        rw [← h.unique Q.toBorelTorus hc]
        convert! hω' (L j) using 1
        exact AddMonoidHom.ext (hfL j)
      · have h := hQ.isCoroot_left (hPP.isCoroot_right (hω j)
            (c' := (ω.coord j).toAddMonoidHom.comp (AddMonoidHom.snd X X))
            (AddMonoidHom.ext fun x => map_zero (ω.coord j)) rfl)
          (c' := ((ω.coord j).toAddMonoidHom.comp (AddMonoidHom.snd X X)).comp
            (AddMonoidHom.fst (X × X) Z)) rfl (AddMonoidHom.ext fun x => map_zero (ω.coord j))
        rw [show f.toAddMonoidHom (α' ⟨m + 1 + j, _⟩) = _ from hαR j] at hc
        rw [← h.unique Q.toBorelTorus hc]
        convert! hω' (R j) using 1
        exact AddMonoidHom.ext (hfR j)
  exact ⟨φ, f.toAddMonoidHom, hφ, fun i => ⟨hαL i, hαR i⟩⟩

end MainEquivalence
