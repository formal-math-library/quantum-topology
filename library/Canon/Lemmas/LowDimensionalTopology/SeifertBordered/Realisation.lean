/-
The invariants of bordered Seifert groups are complete.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.BaseMoves
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Invariants

/-!
# Marked isomorphisms with given invariants

Two bordered Seifert groups with one base, with cones that agree up to the signs `s` and `d` and
with twists along the boundary that balance the Euler numbers, have a marked isomorphism with
these data: a move of the base is lifted, and a twist along the cones and the boundary follows.

## Main results

* `LowDimensionalTopology.SeifertBordered.exists_isMarked_of_invariants`: the isomorphism.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurfaces.SeifertClass Finset

namespace LowDimensionalTopology.SeifertBordered

variable {ε : Bool} {g r n : ℕ} {α α' : Fin r → ℕ} {β β' : Fin r → ℤ}

/-- The character of a word without fibre. -/
theorem sign_mk_liftWord (W : FreeGroup (Gen ε g (r + n))) :
    sign (PresentedGroup.mk (borderedRels ε g n α β) (liftWord W)) = wordSign ε g (r + n) W :=
  DFunLike.congr_fun (FreeGroup.ext_hom
    ((sign.comp (PresentedGroup.mk (borderedRels ε g n α β))).comp liftWord) (wordSign ε g (r + n))
    fun a => by
      simp only [MonoidHom.comp_apply, liftWord, FreeGroup.map.of, wordSign_of]
      exact sign_of a) W

/-- The relator of a cone. -/
theorem cone_pow_eq (i : Fin r) :
    PresentedGroup.mk (borderedRels ε g n α β) (liftWord (coneGen ε g (Fin.castAdd n i))) ^ α i =
      (fibre : BorderedGroup ε g n α β) ^ (-β i) := by
  have h : PresentedGroup.mk (borderedRels ε g n α β) _ = 1 :=
    PresentedGroup.one_of_mem (Or.inr (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  rw [map_mul, map_pow, map_zpow, mul_eq_one_iff_eq_inv, ← zpow_neg] at h
  simpa [liftWord, coneGen, fibre, PresentedGroup.of, fibreGen] using h

/-- The relator of the base. -/
theorem mk_liftWord_baseWord :
    PresentedGroup.mk (borderedRels ε g n α β) (liftWord (baseWord ε g (r + n))) = 1 :=
  PresentedGroup.one_of_mem (Or.inr (Set.mem_insert _ _))

/-- A map of the free groups of the bases that keeps the character, the relator of the base and
the cones gives a map of the bordered groups that turns the fibre by `s`. -/
theorem exists_liftHom (Θ : FreeGroup (Gen ε g (r + n)) →* FreeGroup (Gen ε g (r + n)))
    (s d : ℤˣ) (τ : Fin r → Fin r) (hsign : ∀ W, wordSign ε g (r + n) (Θ W) = wordSign ε g _ W)
    (hbase : ∃ v, Θ (baseWord ε g (r + n)) = v * baseWord ε g (r + n) ^ (d : ℤ) * v⁻¹)
    (hcone : ∀ i, ∃ y, Θ (coneGen ε g (Fin.castAdd n i)) = y *
      coneGen ε g (Fin.castAdd n (τ i)) ^ ((d * wordSign ε g (r + n) y : ℤˣ) : ℤ) * y⁻¹)
    (hα : ∀ i, α' (τ i) = α i) (hβ : ∀ i, β' (τ i) = (d : ℤ) * s * β i) :
    ∃ F : BorderedGroup ε g n α β →* BorderedGroup ε g n α' β',
      F fibre = fibre ^ (s : ℤ) ∧ ∀ W, F (PresentedGroup.mk _ (liftWord W)) =
        PresentedGroup.mk _ (liftWord (Θ W)) := by
  set π := PresentedGroup.mk (borderedRels ε g n α' β') with hπ
  set f : Option (Gen ε g (r + n)) → BorderedGroup ε g n α' β' := fun a =>
    a.elim (fibre ^ (s : ℤ)) fun a => π (liftWord (Θ (FreeGroup.of a))) with hf
  have hlift : ∀ W, FreeGroup.lift f (liftWord W) = π (liftWord (Θ W)) := fun W =>
    DFunLike.congr_fun (FreeGroup.ext_hom ((FreeGroup.lift f).comp liftWord)
      ((π.comp liftWord).comp Θ) fun a => by simp [liftWord, hf]) W
  have hh : FreeGroup.lift f fibreGen = fibre ^ (s : ℤ) := by simp [fibreGen, hf]
  have hrels : ∀ W ∈ borderedRels ε g n α β, FreeGroup.lift f W = 1 := fun W hW => by
    rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
    · have h := conj_fibre_bordered (π (liftWord (Θ (FreeGroup.of a))))
      rw [sign_mk_liftWord, hsign, wordSign_of] at h
      rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of,
        show f (some a) = π (liftWord (Θ (FreeGroup.of a))) from rfl, ← conj_zpow, h, ← zpow_mul,
        ← zpow_mul, mul_neg, zpow_neg, mul_comm (s : ℤ), mul_inv_cancel]
    · obtain ⟨v, hv⟩ := hbase
      rw [hlift, hv]
      simp only [hπ, map_mul, map_zpow, map_inv, mk_liftWord_baseWord]
      group
    · obtain ⟨y, hy⟩ := hcone i
      set u := wordSign ε g (r + n) y
      set Y := π (liftWord y)
      set c := π (liftWord (coneGen ε g (Fin.castAdd n (τ i))))
      have hY : (fibre : BorderedGroup ε g n α' β') ^ ((s : ℤ) * β i) =
          Y * fibre ^ ((u : ℤ) * (s * β i)) * Y⁻¹ := by
        rw [← conj_zpow, conj_fibre_bordered, sign_mk_liftWord, ← zpow_mul, ← mul_assoc,
          ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]
      have hc : (c ^ ((d * u : ℤˣ) : ℤ)) ^ α i = fibre ^ (-((u : ℤ) * (s * β i))) := by
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, ← hα i, cone_pow_eq,
          ← zpow_mul, hβ, Units.val_mul]
        congr 1
        have hd : (d : ℤ) * d = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
        linear_combination (-(u : ℤ) * s * β i) * hd
      rw [map_mul, map_zpow, hh, ← zpow_mul, hY, map_pow,
        show FreeGroup.of (some (cone (Fin.castAdd n i))) =
          liftWord (coneGen ε g (Fin.castAdd n i)) by simp [liftWord, coneGen],
        hlift, hy]
      simp only [map_mul, map_zpow, map_inv]
      rw [conj_pow, hc]
      show Y * _ * Y⁻¹ * _ = 1
      group
  refine ⟨PresentedGroup.toGroup hrels, PresentedGroup.toGroup.of _, fun W => ?_⟩
  refine DFunLike.congr_fun (FreeGroup.ext_hom ((PresentedGroup.toGroup hrels).comp
    ((PresentedGroup.mk _).comp liftWord)) ((π.comp liftWord).comp Θ) fun a => ?_) W
  simp only [MonoidHom.comp_apply, liftWord, FreeGroup.map.of]
  exact PresentedGroup.toGroup.of _

/-- **A move of the base lifts to a marked isomorphism.** -/
theorem IsBaseMove.exists_isMarked {Θ : FreeGroup (Gen ε g (r + n)) ≃* FreeGroup (Gen ε g (r + n))}
    {π : Equiv.Perm (Fin (r + n))} {u : Fin (r + n) → ℤˣ} {d : ℤˣ} (h : IsBaseMove Θ π u d)
    (s : ℤˣ) (τ : Equiv.Perm (Fin r)) (σ : Equiv.Perm (Fin n))
    (hτ : ∀ i, π (Fin.castAdd n i) = Fin.castAdd n (τ i))
    (hσ : ∀ j, π (Fin.natAdd r j) = Fin.natAdd r (σ j))
    (hα : ∀ i, α' (τ i) = α i) (hβ : ∀ i, β' (τ i) = (d : ℤ) * s * β i) :
    ∃ (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n α' β')
      (y : Fin n → BorderedGroup ε g n α' β'),
      IsMarked φ σ (fun j => d * u (Fin.natAdd r j)) 0 y s ∧
        ∀ j, sign (y j) = u (Fin.natAdd r j) := by
  obtain ⟨v, hv⟩ := h.map_base
  choose y hy hcone using h.map_cone
  obtain ⟨F, hF, hFW⟩ := exists_liftHom (α := α) (β := β) (α' := α') (β' := β') Θ.toMonoidHom s d τ
    h.map_sign h.map_base
    (fun i => ⟨y (Fin.castAdd n i), by rw [hy]; simpa [hτ] using hcone (Fin.castAdd n i)⟩) hα hβ
  have hd : (d : ℤ) * d = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hs : (s : ℤ) * s = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  obtain ⟨F', hF', hFW'⟩ := exists_liftHom (α := α') (β := β') (α' := α) (β' := β)
    Θ.symm.toMonoidHom s d τ.symm
    (fun W => by rw [MulEquiv.coe_toMonoidHom, ← h.map_sign, Θ.apply_symm_apply])
    ⟨(Θ.symm v)⁻¹, by
      refine Θ.injective ?_
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_zpow, map_inv, inv_inv,
        Θ.apply_symm_apply, hv, conj_zpow, ← zpow_mul, hd, zpow_one]
      group⟩
    (fun l => ⟨(Θ.symm (y (Fin.castAdd n (τ.symm l))))⁻¹, by
      refine Θ.injective ?_
      rw [map_inv, ← h.map_sign, Θ.apply_symm_apply, hy, Int.units_inv_eq_self]
      simp only [MulEquiv.coe_toMonoidHom, map_mul, map_zpow, map_inv, inv_inv,
        Θ.apply_symm_apply, hcone, hτ, τ.apply_symm_apply, conj_zpow, ← zpow_mul,
        ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
      group⟩)
    (fun l => by rw [← hα, τ.apply_symm_apply])
    (fun l => by
      conv_rhs => rw [← τ.apply_symm_apply l, hβ]
      linear_combination (-(β (τ.symm l))) * hd - (d : ℤ) * d * β (τ.symm l) * hs)
  have hcomp : ∀ {γ δ : Fin r → ℕ} {κ ν : Fin r → ℤ}
      (A : BorderedGroup ε g n γ κ →* BorderedGroup ε g n δ ν)
      (B : BorderedGroup ε g n δ ν →* BorderedGroup ε g n γ κ) (Φ Ψ : FreeGroup _ ≃* FreeGroup _),
      A fibre = fibre ^ (s : ℤ) → B fibre = fibre ^ (s : ℤ) → (∀ W, Ψ (Φ W) = W) →
      (∀ W, A (PresentedGroup.mk _ (liftWord W)) = PresentedGroup.mk _ (liftWord (Φ W))) →
      (∀ W, B (PresentedGroup.mk _ (liftWord W)) = PresentedGroup.mk _ (liftWord (Ψ W))) →
      B.comp A = MonoidHom.id _ := by
    intro γ δ κ ν A B Φ Ψ hA hB hΦ hAW hBW
    refine PresentedGroup.ext fun a => ?_
    cases a with
    | none =>
      show B (A fibre) = fibre
      rw [hA, map_zpow, hB, ← zpow_mul, hs, zpow_one]
    | some a =>
      rw [show (PresentedGroup.of (some a) : BorderedGroup ε g n γ κ) =
          PresentedGroup.mk _ (liftWord (FreeGroup.of a)) by simp [liftWord, PresentedGroup.of],
        MonoidHom.comp_apply, MonoidHom.id_apply, hAW, hBW, hΦ]
  refine ⟨F.toMulEquiv F' (hcomp F F' Θ Θ.symm hF hF' Θ.symm_apply_apply hFW hFW')
    (hcomp F' F Θ.symm Θ hF' hF Θ.apply_symm_apply hFW' hFW),
    fun j => PresentedGroup.mk _ (liftWord (y (Fin.natAdd r j))), ⟨hF, fun j => ?_⟩, fun j => ?_⟩
  · have hp : ∀ {γ : Fin r → ℕ} {κ : Fin r → ℤ} (l : Fin n), (periph l : BorderedGroup ε g n γ κ) =
        PresentedGroup.mk _ (liftWord (coneGen ε g (Fin.natAdd r l))) := fun l => by
      simp [periph, liftWord, coneGen, PresentedGroup.of]
    show F (periph j) = _
    rw [hp, hFW, MulEquiv.coe_toMonoidHom, hcone, hσ, hp]
    simp only [Pi.zero_apply, zpow_zero, mul_one, map_mul, map_zpow, map_inv]
  · rw [sign_mk_liftWord, hy]

/-- A product of factors times powers of an element that commutes with them. -/
theorem prod_ofFn_mul_zpow {G : Type*} [Group G] (t : G) {m : ℕ} (x : Fin m → G) (z : Fin m → ℤ)
    (hx : ∀ i, Commute (x i) t) :
    (List.ofFn fun i => x i * t ^ z i).prod = (List.ofFn x).prod * t ^ ∑ i, z i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, List.ofFn_succ (f := x), List.prod_cons,
      ih (fun i => x i.succ) (fun i => z i.succ) fun i => hx _, Fin.sum_univ_succ, zpow_add]
    refine Commute.mul_mul_mul_comm ?_ _ _
    exact Commute.zpow_left (Commute.list_prod_right _ _ fun a ha => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 ha
      exact (hx _).symm) _

/-- The twist along the cones and the boundary, as a map. -/
theorem exists_twistHom (q : Fin r → ℤ) (m : Fin n → ℤ)
    (hq : ∀ i, β' i = β i + α i * q i) (hsum : (∑ i, q i) + ∑ j, m j = 0) :
    ∃ F : BorderedGroup ε g n α β →* BorderedGroup ε g n α β',
      ∀ a : Option (Gen ε g (r + n)), F (PresentedGroup.of a) = PresentedGroup.of a *
        fibre ^ a.elim (0 : ℤ) (Sum.elim (Fin.append q m) fun _ => 0) := by
  set π := PresentedGroup.mk (borderedRels ε g n α β')
  set z : Option (Gen ε g (r + n)) → ℤ :=
    fun a => a.elim 0 (Sum.elim (Fin.append q m) fun _ => 0)
  set f : Option (Gen ε g (r + n)) → BorderedGroup ε g n α β' :=
    fun a => PresentedGroup.of a * fibre ^ z a
  refine ⟨PresentedGroup.toGroup (f := f) (rels := borderedRels ε g n α β) fun W hW => ?_,
    fun a => PresentedGroup.toGroup.of _⟩
  have hh : FreeGroup.lift f fibreGen = fibre := by simp [fibreGen, f, z, fibre]
  rcases hW with ⟨a, rfl⟩ | rfl | ⟨i, rfl⟩
  · have h := conj_fibre_bordered (f (some a))
    rw [map_mul, map_zpow, sign_fibre, one_zpow, mul_one, sign_of] at h
    rw [map_mul, map_mul, map_mul, map_inv, map_zpow, hh, FreeGroup.lift_apply_of,
      h, ← zpow_add, add_neg_cancel, zpow_zero]
  · have hcone : ∀ l : Fin (r + n), Commute (π (liftWord (coneGen ε g l))) fibre := fun l => by
      have h := conj_fibre_bordered (π (liftWord (coneGen ε g l)))
      rw [sign_mk_liftWord, coneGen, wordSign_of, show baseSign (cone (ε := ε) (g := g) l) = 1
        from rfl, Units.val_one, zpow_one] at h
      exact mul_inv_eq_iff_eq_mul.1 h
    have hsurf : FreeGroup.lift f (liftWord (surfaceWord ε g (r + n))) =
        π (liftWord (surfaceWord ε g (r + n))) := by
      rw [surfaceWord_eq, map_list_prod, map_list_prod, map_list_prod, List.map_ofFn,
        List.map_ofFn, List.map_ofFn]
      refine congrArg List.prod (congrArg List.ofFn (funext fun j => ?_))
      cases ε <;> simp [handleWord, liftWord, f, z, π, PresentedGroup.of]
    have e := (mk_liftWord_baseWord : π (liftWord (baseWord ε g (r + n))) = 1)
    rw [baseWord_eq, map_mul, map_mul, map_list_prod, map_list_prod, List.map_ofFn,
      List.map_ofFn] at e
    rw [baseWord_eq, map_mul, map_mul, hsurf, map_list_prod, map_list_prod, List.map_ofFn,
      List.map_ofFn, show (FreeGroup.lift f : _ → _) ∘ liftWord ∘ coneGen ε g =
        fun l => π (liftWord (coneGen ε g l)) * fibre ^ Fin.append q m l from
          funext fun l => by simp [liftWord, coneGen, f, z, π, PresentedGroup.of],
      prod_ofFn_mul_zpow fibre _ _ hcone, Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hsum, zpow_zero, mul_one]
    exact e
  · have hc := cone_pow_eq (ε := ε) (g := g) (n := n) (α := α) (β := β') i
    have hcomm : Commute (PresentedGroup.of (some (cone (Fin.castAdd n i))) :
        BorderedGroup ε g n α β') fibre := by
      have h := conj_fibre_bordered (PresentedGroup.of (some (cone (Fin.castAdd n i))) :
        BorderedGroup ε g n α β')
      rw [sign_of, show baseSign (cone (ε := ε) (g := g) (Fin.castAdd n i)) = 1 from rfl,
        Units.val_one, zpow_one] at h
      exact mul_inv_eq_iff_eq_mul.1 h
    rw [map_mul, map_pow, map_zpow, hh, FreeGroup.lift_apply_of,
      (hcomm.zpow_right _).mul_pow]
    rw [show π (liftWord (coneGen ε g (Fin.castAdd n i))) =
      PresentedGroup.of (some (cone (Fin.castAdd n i))) by simp [π, liftWord, coneGen,
        PresentedGroup.of]] at hc
    rw [hc, ← zpow_natCast, ← zpow_mul, ← zpow_add, ← zpow_add]
    convert zpow_zero (fibre : BorderedGroup ε g n α β')
    simp [z, hq]
    ring

/-- **The twist along the cones and the boundary.** -/
theorem exists_twistEquiv (q : Fin r → ℤ) (m : Fin n → ℤ)
    (hq : ∀ i, β' i = β i + α i * q i) (hsum : (∑ i, q i) + ∑ j, m j = 0) :
    ∃ φ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n α β',
      φ fibre = fibre ∧ (∀ j, φ (periph j) = periph j * fibre ^ m j) ∧
        ∀ x, sign (φ x) = sign x := by
  obtain ⟨F, hF⟩ := exists_twistHom (ε := ε) (g := g) q m hq hsum
  obtain ⟨G, hG⟩ := exists_twistHom (ε := ε) (g := g) (α := α) (β := β') (β' := β) (-q) (-m)
    (fun i => by simp [hq i]) (by simp only [Pi.neg_apply, Finset.sum_neg_distrib]; linarith)
  have hfib : F fibre = fibre := by simpa [fibre] using hF none
  have hfib' : G fibre = fibre := by simpa [fibre] using hG none
  have hz : ∀ a : Option (Gen ε g (r + n)),
      a.elim (0 : ℤ) (Sum.elim (Fin.append (-q) (-m)) fun _ => 0) =
        -a.elim (0 : ℤ) (Sum.elim (Fin.append q m) fun _ => 0) := by
    rintro (_ | l | x)
    · simp
    · refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp
    · simp
  refine ⟨F.toMulEquiv G (PresentedGroup.ext fun a => ?_) (PresentedGroup.ext fun a => ?_), hfib,
    fun j => ?_, fun x => ?_⟩
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply, hF, map_mul, map_zpow, hfib', hG, mul_assoc,
      ← zpow_add, hz, neg_add_cancel, zpow_zero, mul_one]
  · rw [MonoidHom.comp_apply, MonoidHom.id_apply, hG, map_mul, map_zpow, hfib, hF, mul_assoc,
      ← zpow_add, hz, add_neg_cancel, zpow_zero, mul_one]
  · simpa [periph] using hF (some (cone (Fin.natAdd r j)))
  · refine DFunLike.congr_fun (PresentedGroup.ext (φ := sign.comp F) (ψ := sign) fun a => ?_) x
    rw [MonoidHom.comp_apply, hF, map_mul, map_zpow, sign_fibre, one_zpow, mul_one]
    cases a with
    | none => exact sign_fibre.trans sign_fibre.symm
    | some a => rw [sign_of, sign_of]

/-- **The invariants suffice.** -/
theorem exists_isMarked_of_invariants {r' n' : ℕ} {A : Fin r' → ℕ} {B : Fin r' → ℤ}
    (hε : ε = false → 0 < g) (hα : ∀ i, α i ≠ 0) (σ : Fin n ≃ Fin n') (τ : Fin r ≃ Fin r')
    (s d : ℤˣ) (u : Fin n → ℤˣ) (hu : ε = true → ∀ j, u j = 1) (k : Fin n → ℤ)
    (hA : ∀ i, A (τ i) = α i) (hB : ∀ i, (α i : ℤ) ∣ (d : ℤ) * B (τ i) - (s : ℤ) * β i)
    (heuler : ((s : ℤ) : ℚ) * (∑ i, (β i : ℚ) / α i) = ((d : ℤ) : ℚ) * (∑ i, (B i : ℚ) / A i) +
      ∑ j, (((u j : ℤ) * k j : ℤ) : ℚ)) :
    ∃ (φ : BorderedGroup ε g n α β ≃* BorderedGroup ε g n' A B)
      (y : Fin n → BorderedGroup ε g n' A B),
      IsMarked φ σ (fun j => d * u j) k y s ∧ ∀ j, sign (y j) = u j := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨σ⟩
  obtain rfl := Fin.equiv_iff_eq.1 ⟨τ⟩
  set π : Equiv.Perm (Fin (r + n)) := finSumFinEquiv.permCongr (Equiv.sumCongr τ σ)
  obtain ⟨Θ, hΘ⟩ := exists_isBaseMove hε π
    (Fin.addCases (fun _ => 1) u : Fin (r + n) → ℤˣ)
    (fun he l => by refine Fin.addCases (fun i => ?_) (fun j => ?_) l <;> simp [hu he]) d
  obtain ⟨φ, y, hφ, hy⟩ := hΘ.exists_isMarked (α := α) (β := β) (α' := A)
    (β' := fun l => (d : ℤ) * s * β (τ.symm l)) s τ σ (fun i => by simp [π])
    (fun j => by simp [π]) hA fun i => by simp
  have hd : (d : ℤ) * d = 1 := by rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
  have hq : ∀ l, ∃ q : ℤ, B l = (d : ℤ) * s * β (τ.symm l) + A l * q := fun l => by
    obtain ⟨i, rfl⟩ := τ.surjective l
    obtain ⟨e, he⟩ := hB i
    exact ⟨(d : ℤ) * e, by
      rw [τ.symm_apply_apply, hA]
      linear_combination (d : ℤ) * he - B (τ i) * hd⟩
  choose q hq using hq
  set m : Fin n → ℤ := fun l => ((d * u (σ.symm l) : ℤˣ) : ℤ) * k (σ.symm l)
  have hsum : (∑ i, q i) + ∑ j, m j = 0 := by
    have e₁ : ∑ j, m j = (d : ℤ) * ∑ j, (u j : ℤ) * k j := by
      rw [Finset.mul_sum, ← σ.sum_comp]
      exact Finset.sum_congr rfl fun j _ => by simp [m, mul_assoc]
    have e₂ : ((∑ i, q i : ℤ) : ℚ) = (∑ i, (B i : ℚ) / A i) -
        ((d : ℤ) : ℚ) * s * ∑ i, (β i : ℚ) / α i := by
      rw [Finset.mul_sum, ← τ.sum_comp (fun i => (B i : ℚ) / A i), ← Finset.sum_sub_distrib,
        Int.cast_sum, ← τ.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h0 : ((α i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hα i
      rw [hq (τ i), τ.symm_apply_apply, hA]
      push_cast
      field_simp
      ring
    have hdq : ((d : ℤ) : ℚ) * (d : ℤ) = 1 := by exact_mod_cast hd
    have e₃ : (((∑ i, q i) + ∑ j, m j : ℤ) : ℚ) = 0 := by
      rw [Int.cast_add, e₂, e₁, Int.cast_mul, Int.cast_sum]
      linear_combination (-((d : ℤ) : ℚ)) * heuler - (∑ i, (B i : ℚ) / A i) * hdq
    exact_mod_cast e₃
  obtain ⟨ψ, hψ, hψp, hψs⟩ := exists_twistEquiv (ε := ε) (g := g) q m hq hsum
  refine ⟨φ.trans ψ, fun j => ψ (y j), ⟨?_, fun j => ?_⟩, fun j => by rw [hψs, hy]; simp⟩
  · rw [MulEquiv.trans_apply, hφ.map_fibre, map_zpow, hψ]
  · rw [MulEquiv.trans_apply, hφ.map_periph, Pi.zero_apply, zpow_zero, mul_one, map_mul, map_mul,
      map_zpow, map_inv, hψp, (commute_periph_fibre _).zpow_right _ |>.mul_zpow, ← zpow_mul]
    simp only [Fin.addCases_right, m, Equiv.symm_apply_apply]
    congr 3
    rw [mul_comm, ← mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_mul]

end LowDimensionalTopology.SeifertBordered
