import Canon.Lemmas.Supplements.WebsterWilliamson.AdicQuotients
import Canon.Lemmas.Supplements.WebsterWilliamson.AdicSequences
import Canon.Lemmas.Supplements.WebsterWilliamson.NoetherianSheaves

/-!
# Quotients without torsion

The torsion of a constructible `ℓ`-adic sheaf is bounded: a power of `ℓ` kills the kernel of a map
onto a constructible `ℓ`-adic sheaf without torsion.

## Main results

* `Supplements.WebsterWilliamson.exists_comp_smul_eq`: the bound for the members.
* `Supplements.WebsterWilliamson.exists_epi_isTorsionFree`: the quotient without torsion.
-/

open CategoryTheory Limits Opposite WebsterWilliamson FurtherNotions.WebsterWilliamson QuotientStack

noncomputable section

namespace Supplements.WebsterWilliamson

section

variable {A : Type*} [Category* A] [Abelian A] {ℓ : ℕ} {H : ℕᵒᵖ ⥤ A} (h : IsAdicSystem ℓ H)

include h

theorem exact_map_of_le {i n : ℕ} (hi : i ≤ n) :
    ∃ w : (ℓ ^ i • 𝟙 (H.obj (op n))) ≫ H.map (homOfLE hi).op = 0,
      (ShortComplex.mk _ _ w).Exact := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact exact_map_of_isAdicSystem h i r

theorem epi_map_of_le {i n : ℕ} (hi : i ≤ n) : Epi (H.map (homOfLE hi).op) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hi
  exact (epi_map_and_smul_eq_zero h i r).1

/-- In an adic system, there is a map to a later object that is the multiplication by a power of `ℓ`
after the transition map. -/
theorem exists_map_comp_eq_smul {i n : ℕ} (hi : i ≤ n) : ∃ ν : H.obj (op i) ⟶ H.obj (op n),
    H.map (homOfLE hi).op ≫ ν = ℓ ^ (n - i) • 𝟙 _ := by
  obtain ⟨w, hw⟩ := exact_map_of_le h hi
  obtain ⟨w', hw'⟩ := exact_map_of_le h n.le_refl
  have := epi_map_of_le h hi
  have h₀ : ℓ ^ n • 𝟙 (H.obj (op n)) = 0 := by
    have e : H.map (homOfLE n.le_refl).op = 𝟙 _ := H.map_id _
    rwa [e, Category.comp_id] at w'
  have : Epi (ShortComplex.mk _ _ w).g := this
  exact ⟨hw.desc (ℓ ^ (n - i) • 𝟙 _) (by
    simp only [Preadditive.nsmul_comp, Category.id_comp, smul_smul, ← pow_add,
      Nat.add_sub_cancel' hi, h₀]), hw.g_desc _ _⟩

/-- The maps from the first object. -/
theorem exists_forall_map_comp_eq_smul : ∃ μ : ∀ j : ℕ, H.obj (op 1) ⟶ H.obj (op (j + 1)),
    (∀ j, H.map (homOfLE j.succ_pos).op ≫ μ j = ℓ ^ j • 𝟙 _) ∧
      ∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j := by
  choose μ hμ using fun j : ℕ ↦ exists_map_comp_eq_smul h j.succ_pos
  refine ⟨μ, hμ, fun i j hij ↦ ?_⟩
  obtain ⟨ν, hν⟩ := exists_map_comp_eq_smul h (Nat.succ_le_succ hij)
  refine ⟨ν, ?_⟩
  have := epi_map_of_le h j.succ_pos
  have e : H.map (homOfLE j.succ_pos).op =
    H.map (homOfLE (Nat.succ_le_succ hij)).op ≫ H.map (homOfLE i.succ_pos).op := H.map_comp _ _
  rw [← cancel_epi (H.map (homOfLE j.succ_pos).op), hμ, e, Category.assoc, reassoc_of% hμ i,
    Preadditive.nsmul_comp, Category.id_comp, Preadditive.comp_nsmul, hν, smul_smul, ← pow_add]
  congr 2
  lia

/-- Let `μ j` be the multiplications by `ℓ ^ j` from the first object of an adic system. If their
kernels do not grow from `N` on, then a multiple by `ℓ ^ N` that `ℓ` kills is a multiple of all
higher powers that are not zero. -/
theorem exists_comp_smul_eq {μ : ∀ j : ℕ, H.obj (op 1) ⟶ H.obj (op (j + 1))}
    (hμ : ∀ j, H.map (homOfLE j.succ_pos).op ≫ μ j = ℓ ^ j • 𝟙 _)
    (hμ' : ∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j) {N : ℕ}
    (hN : ∀ j ≥ N, ∀ {X : A} (x : X ⟶ H.obj (op 1)), x ≫ μ j = 0 → x ≫ μ N = 0) {n j : ℕ}
    (hj : N ≤ j) (hn : j < n) {X : A} (a : X ⟶ H.obj (op n)) (ha : ℓ ^ (N + 1) • a = 0) :
    ∃ (Y : A) (q : Y ⟶ X) (_ : Epi q) (y : Y ⟶ H.obj (op n)), q ≫ (ℓ ^ N • a) = ℓ ^ j • y := by
  induction j, hj using Nat.le_induction with
  | base => exact ⟨X, 𝟙 X, inferInstance, a, Category.id_comp _⟩
  | succ j hj ih =>
    obtain ⟨Y, q, hq, y, hy⟩ := ih (by lia)
    have hy' : ℓ ^ (j + 1) • y = 0 := by
      rw [pow_succ', mul_smul, ← hy, ← Preadditive.comp_nsmul, smul_smul, ← pow_succ', ha,
        comp_zero]
    let π (i : ℕ) (hi : i ≤ n) : H.obj (op n) ⟶ H.obj (op i) := H.map (homOfLE hi).op
    have hπ (i : ℕ) (hi : i < n) : y ≫ π 1 (by lia) ≫ μ i = (ℓ ^ i • y) ≫ π (i + 1) hi := by
      have e : π 1 (by lia) = π (i + 1) hi ≫ H.map (homOfLE i.succ_pos).op := H.map_comp _ _
      rw [e, Category.assoc, hμ, Preadditive.comp_nsmul, Category.comp_id, Preadditive.comp_nsmul,
        Preadditive.nsmul_comp]
    have h₁ : (y ≫ π 1 (by lia)) ≫ μ (j + 1) = 0 := by
      rw [Category.assoc, hπ _ hn, hy', zero_comp]
    obtain ⟨ν, hν⟩ := hμ' N j hj
    have h₂ : (ℓ ^ j • y) ≫ π (j + 1) (by lia) = 0 := by
      rw [← hπ _ (by lia), ← hν, ← Category.assoc, ← Category.assoc, hN (j + 1) (by lia) _ h₁,
        zero_comp]
    obtain ⟨w, hw⟩ := exact_map_of_le h (i := j + 1) (n := n) (by lia)
    obtain ⟨Z, p, hp, z, hz⟩ := hw.exact_up_to_refinements _ h₂
    refine ⟨Z, p ≫ q, inferInstance, z, ?_⟩
    rw [Category.assoc, hy, hz]
    simp

section

variable {N : ℕ} {Q : ℕᵒᵖ ⥤ A} {e : H ⟶ Q} [∀ m, Epi (e.app m)]
  {ι : ∀ m : ℕ, Q.obj (op m) ⟶ H.obj (op (m + N))} [∀ m, Mono (ι m)]
  (hι : ∀ m : ℕ, H.map (homOfLE (m.le_add_right N)).op ≫ e.app (op m) ≫ ι m = ℓ ^ N • 𝟙 _)

include hι

omit h [∀ m, Epi (e.app m)] in
theorem exists_eq_smul_of_comp {m j : ℕ} {X : A} {x : X ⟶ Q.obj (op m)}
    {y : X ⟶ H.obj (op (m + N))} (h : x ≫ ι m = ℓ ^ (j + N) • y) : ∃ z, x = ℓ ^ j • z := by
  refine ⟨y ≫ H.map (homOfLE (m.le_add_right N)).op ≫ e.app (op m), ?_⟩
  rw [← cancel_mono (ι m), h, Preadditive.nsmul_comp, Category.assoc, Category.assoc, hι,
    Preadditive.comp_nsmul, Category.comp_id, smul_smul, pow_add]

/-- The multiples of a power of `ℓ` in an adic system form an adic system. -/
theorem isAdicSystem_of_mono (hι' : ∀ m, Q.map (homOfLE m.le_succ).op ≫ ι m =
      ι (m + 1) ≫ H.map (homOfLE (Nat.add_le_add_right m.le_succ N)).op) :
    IsAdicSystem ℓ Q := fun m ↦ by
  have hQ : ℓ ^ m • 𝟙 (Q.obj (op m)) = 0 := by
    obtain ⟨w, -⟩ := exact_map_of_le h m.le_refl
    have h₀ : H.map (homOfLE m.le_refl).op = 𝟙 _ := H.map_id _
    rw [h₀, Category.comp_id] at w
    rw [← cancel_epi (e.app (op m)), Preadditive.comp_nsmul, Category.comp_id,
      ← Category.id_comp (e.app _), ← Preadditive.nsmul_comp, w, zero_comp, comp_zero]
  have w : (ℓ ^ m • 𝟙 (Q.obj (op (m + 1)))) ≫ Q.map (homOfLE m.le_succ).op = 0 := by
    rw [Preadditive.nsmul_comp, Category.id_comp, ← Category.comp_id (Q.map _),
      ← Preadditive.comp_nsmul, hQ, comp_zero]
  have : Epi (H.map (homOfLE m.le_succ).op) := epi_map_of_le h _
  have : Epi (Q.map (homOfLE m.le_succ).op) :=
    epi_of_epi_fac (f := e.app (op (m + 1))) (e.naturality (homOfLE m.le_succ).op).symm
  have : Epi (ShortComplex.mk _ _ w).g := ‹Epi (Q.map _)›
  suffices hS : (ShortComplex.mk _ _ w).Exact from ⟨w, ⟨hS.gIsCokernel⟩⟩
  refine (ShortComplex.exact_iff_exact_up_to_refinements _).2 fun X x hx ↦ ?_
  obtain ⟨w', hw'⟩ := exact_map_of_le h (Nat.add_le_add_right m.le_succ N)
  obtain ⟨Y, q, hq, y, hy⟩ := hw'.exact_up_to_refinements (x ≫ ι (m + 1)) (by
    change x ≫ Q.map (homOfLE m.le_succ).op = 0 at hx
    change (x ≫ ι (m + 1)) ≫ H.map (homOfLE (Nat.add_le_add_right m.le_succ N)).op = 0
    rw [Category.assoc, ← hι', reassoc_of% hx, zero_comp])
  obtain ⟨z, hz⟩ := exists_eq_smul_of_comp hι (x := q ≫ x) (y := y) (j := m) (by
    rw [Category.assoc, hy]
    simp)
  exact ⟨Y, q, hq, z, by simp [hz]⟩

/-- If the kernels of the multiplications do not grow from `N` on, then the multiples of `ℓ ^ N`
have no torsion. -/
theorem hasRoots_of_mono {μ : ∀ j : ℕ, H.obj (op 1) ⟶ H.obj (op (j + 1))}
    (hμ : ∀ j, H.map (homOfLE j.succ_pos).op ≫ μ j = ℓ ^ j • 𝟙 _)
    (hμ' : ∀ i j, i ≤ j → ∃ ν, μ i ≫ ν = μ j)
    (hN : ∀ j ≥ N, ∀ {X : A} (x : X ⟶ H.obj (op 1)), x ≫ μ j = 0 → x ≫ μ N = 0) (m : ℕ) :
    HasRoots ℓ 1 m (Q.obj (op (m + 1))) := by
  intro X x hx
  have : Epi (H.map (homOfLE ((m + 1).le_add_right N)).op) := epi_map_of_le h _
  obtain ⟨Y, q, hq, a, ha⟩ := surjective_up_to_refinements_of_epi
    (H.map (homOfLE ((m + 1).le_add_right N)).op ≫ e.app (op (m + 1))) x
  have ha' : q ≫ x ≫ ι (m + 1) = ℓ ^ N • a := by
    rw [reassoc_of% ha, hι, Preadditive.comp_nsmul, Category.comp_id]
  obtain ⟨Z, p, hp, y, hy⟩ := exists_comp_smul_eq h hμ hμ' hN (n := m + 1 + N) (j := m + N)
    (by lia) (by lia) a (by
      rw [pow_succ', mul_smul, ← ha', ← Preadditive.comp_nsmul, ← Preadditive.nsmul_comp,
        ← pow_one ℓ, hx, zero_comp, comp_zero])
  obtain ⟨z, hz⟩ := exists_eq_smul_of_comp hι (x := p ≫ q ≫ x) (y := y) (j := m) (by
    rw [Category.assoc, Category.assoc, ha', hy])
  exact ⟨Z, p ≫ q, inferInstance, z, by rw [Category.assoc, hz]⟩

end

end

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [IsAlgClosure k F]

section

variable {R : Type} [CommRing R] {ℓ : ℕ} {V : WeilSystem S F R}

/-- The multiplication by `ℓ ^ r` on the later members of a constructible `ℓ`-adic sheaf factors
through the sheaf. -/
theorem exists_transitionMap_comp_eq_smul (hV : Weil.IsConstructible ℓ V.obj.a) (r : ℕ) :
    ∃ s : V ⟶ (laterMembers S F R r).obj V, (transitionMap S F R r).app V ≫ s = ℓ ^ r • 𝟙 _ := by
  let τ := (transitionMap S F R r).app V
  have : Epi τ := epi_transitionMap hV r
  have h : kernel.ι τ ≫ (ℓ ^ r • 𝟙 _) = 0 := by
    rw [Preadditive.comp_nsmul, Category.comp_id]
    exact (forgetSystem S F R).map_injective (NatTrans.ext (funext fun m ↦
      (epi_map_and_smul_eq_zero (fun m ↦ (hV m).2.2) m.unop r).2 _
        congr(((forgetSystem S F R).map $(kernel.condition τ)).app m)))
  exact ⟨(ShortComplex.exact_kernel τ).desc _ h, (ShortComplex.exact_kernel τ).g_desc _ h⟩

end

variable {ℓ : ℕ} [Fact ℓ.Prime] {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])}
  [FiniteDimensional ℚ_[ℓ] E] {V : Adic.ModuleSystem S F E}

/-- A constructible `ℓ`-adic sheaf has a quotient without torsion, such that a power of `ℓ` kills
the kernel. -/
theorem exists_epi_isTorsionFree [S.IsAlgebraic] (hV : Weil.IsConstructible ℓ V.obj.obj.a) :
    ∃ (N : ℕ) (Q : Adic.ModuleSystem S F E) (e : V ⟶ Q), Epi e.hom ∧
      (∀ {X : WeilSystem S F (IntegerRing E)} (x : X ⟶ V.obj), x ≫ e.hom = 0 → ℓ ^ N • x = 0) ∧
        Weil.IsConstructible ℓ Q.obj.obj.a ∧ Adic.IsTorsionFree Q := by
  obtain ⟨hV₁, hV₂⟩ := isConstructible_iff.1 hV
  obtain ⟨μ, hμ, hμ'⟩ := exists_forall_map_comp_eq_smul hV₂
  obtain ⟨N, hN⟩ := exists_forall_comp_eq_zero (hV₁ _) (fun j ↦ (hV₁ _).1) hμ'
  obtain ⟨s, hs⟩ := exists_transitionMap_comp_eq_smul hV N
  let e : V.obj ⟶ Abelian.image s := Abelian.factorThruImage s
  let i : Abelian.image s ⟶ (laterMembers S F _ N).obj V.obj := Abelian.image.ι s
  have hQ : constructibleMembers S F _ (Abelian.image s) := prop_image s hV₁ fun m ↦ hV₁ _
  have he (m : ℕᵒᵖ) : Epi (((forgetSystem S F _).map e).app m) := (member m).map_epi e
  have hi (m : ℕ) : Mono ((member (op m)).map i) := (member (op m)).map_mono i
  have hei : e ≫ i = s := Abelian.image.fac s
  have hι (m : ℕ) : V.obj.obj.a.map (homOfLE (m.le_add_right N)).op ≫
      ((forgetSystem S F _).map e).app (op m) ≫ (member (op m)).map i = ℓ ^ N • 𝟙 _ :=
    let M := member (op m)
    (congrArg (_ ≫ ·) ((M.map_comp e i).symm.trans congr(M.map $hei))).trans
      ((M.map_comp _ s).symm.trans ((congrArg M.map hs).trans
        ((M.map_nsmul ..).trans (congrArg _ (M.map_id _)))))
  have h₁ := @isAdicSystem_of_mono _ _ _ _ _ hV₂ N _ ((forgetSystem S F _).map e) he
    (fun m ↦ (member (op m)).map i) hi hι fun m ↦ i.hom.f.naturality (homOfLE m.le_succ).op
  have h₂ := @hasRoots_of_mono _ _ _ _ _ hV₂ N _ ((forgetSystem S F _).map e) he
    (fun m ↦ (member (op m)).map i) hi hι _ hμ hμ' hN
  refine ⟨N, ⟨Abelian.image s, (Adic.IsModule ℓ).prop_of_epi e V.property⟩, ObjectProperty.homMk e,
    inferInstanceAs (Epi e), fun x hx ↦ ?_, isConstructible_iff.2 ⟨hQ, h₁⟩,
      isTorsionFree_of_flatModule h₂⟩
  have hτ : Epi ((transitionMap S F _ N).app V.obj) := epi_transitionMap hV N
  have hs' : s ≫ (transitionMap S F _ N).app V.obj = ℓ ^ N • 𝟙 V.obj := by
    rw [← cancel_epi ((transitionMap S F _ N).app V.obj), reassoc_of% hs, Preadditive.nsmul_comp,
      Category.id_comp]
    exact ((Preadditive.comp_nsmul ..).trans (congrArg _ (Category.comp_id _))).symm
  have hx' : x ≫ e = 0 := hx
  rw [← Category.comp_id x, ← Preadditive.comp_nsmul, ← hs', ← hei, Category.assoc,
    reassoc_of% hx', zero_comp]

end Supplements.WebsterWilliamson
