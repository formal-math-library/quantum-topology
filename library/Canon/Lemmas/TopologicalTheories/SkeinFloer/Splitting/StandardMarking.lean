/-
Standard generators adapted to the first handlebody of a splitting of genus one.
-/
import Canon.TopologicalTheories.SkeinFloer.SplittingMarking
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.CliffordLoop

/-!
# Standard markings of genus one

The surface group of genus one is commutative, and two coprime exponents extend to an
automorphism of it.  So the standard generators of a marking of genus one can be changed so that
`a` dies in the first handlebody and `b` generates its group, and, given a loop which generates the
group of the first and dies in the second, so that also `b` dies in the second and `a` generates
its group.

## Main results

* `FarTopology.SkeinFloer.Splitting.mul_comm_surfaceGroup_one`
* `FarTopology.SkeinFloer.Splitting.exists_standard_marking_one`
* `FarTopology.SkeinFloer.Splitting.exists_dual_marking_one`
-/

open Set

noncomputable section

namespace FarTopology.SkeinFloer.Splitting

/-- The surface group of genus one. -/
abbrev SurfaceGroupOne : Type :=
  PresentedGroup ({Surface.surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1)))

/-- The relator of genus one is the commutator of the two generators. -/
theorem surfaceRelator_one : Surface.surfaceRelator 1 =
    FreeGroup.of (Sum.inl 0) * FreeGroup.of (Sum.inr 0) * (FreeGroup.of (Sum.inl 0))⁻¹ *
      (FreeGroup.of (Sum.inr 0))⁻¹ := by
  simp [Surface.surfaceRelator]

/-- The two generators of the surface group of genus one commute. -/
theorem commute_generators_one :
    Commute (PresentedGroup.of (Sum.inl 0) : SurfaceGroupOne) (PresentedGroup.of (Sum.inr 0)) := by
  have h := (congrArg (PresentedGroup.mk _) surfaceRelator_one).symm.trans
    (PresentedGroup.one_of_mem
    (rels := ({Surface.surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1))))
    (mem_singleton (Surface.surfaceRelator 1)))
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- The surface group of genus one is commutative. -/
theorem mul_comm_surfaceGroup_one (x y : SurfaceGroupOne) : Commute x y := by
  have key : ∀ s, Commute (PresentedGroup.of s : SurfaceGroupOne) y := fun s => by
    refine PresentedGroup.generated_by _
      (Subgroup.centralizer {(PresentedGroup.of s : SurfaceGroupOne)}) (fun t => ?_) y |> fun hy =>
        (Subgroup.mem_centralizer_singleton_iff.1 hy).symm
    refine Subgroup.mem_centralizer_singleton_iff.2 ?_
    obtain i | i := s <;> obtain j | j := t <;>
      obtain rfl := Subsingleton.elim i 0 <;> obtain rfl := Subsingleton.elim j 0
    exacts [rfl, commute_generators_one.symm, commute_generators_one, rfl]
  exact ((PresentedGroup.generated_by _ (Subgroup.centralizer {y})
    (fun s => Subgroup.mem_centralizer_singleton_iff.2 (key s)) x) |>
      Subgroup.mem_centralizer_singleton_iff.1)

/-- The endomorphism of the surface group of genus one with given images of the generators. -/
def endOne (u v : SurfaceGroupOne) : SurfaceGroupOne →* SurfaceGroupOne :=
  PresentedGroup.toGroup (f := Sum.elim (fun _ => u) fun _ => v) (by
    intro r hr
    refine (congrArg (FreeGroup.lift _)
      ((mem_singleton_iff.1 hr).trans surfaceRelator_one)).trans ?_
    rw [map_mul, map_mul, map_mul, map_inv, map_inv,
      FreeGroup.lift_apply_of, FreeGroup.lift_apply_of, Sum.elim_inl, Sum.elim_inr,
      (mul_comm_surfaceGroup_one u v).eq, mul_inv_cancel_right, mul_inv_cancel])

/-- The first generator goes to the first image. -/
theorem endOne_inl (u v : SurfaceGroupOne) : endOne u v (PresentedGroup.of (Sum.inl 0)) = u :=
  PresentedGroup.toGroup.of _

/-- The second generator goes to the second image. -/
theorem endOne_inr (u v : SurfaceGroupOne) : endOne u v (PresentedGroup.of (Sum.inr 0)) = v :=
  PresentedGroup.toGroup.of _

/-- Every element of the surface group of genus one is `a ^ p * b ^ q`. -/
theorem exists_zpow_mul_zpow (z : SurfaceGroupOne) :
    ∃ p q : ℤ, (PresentedGroup.of (Sum.inl 0) : SurfaceGroupOne) ^ p *
      (PresentedGroup.of (Sum.inr 0) : SurfaceGroupOne) ^ q = z := by
  let a : SurfaceGroupOne := PresentedGroup.of (Sum.inl 0)
  let b : SurfaceGroupOne := PresentedGroup.of (Sum.inr 0)
  induction z using PresentedGroup.induction_on with
  | H w =>
    induction w using FreeGroup.induction_on with
    | C1 => exact ⟨0, 0, by simp⟩
    | of s =>
      obtain i | i := s <;> obtain rfl := Subsingleton.elim i 0
      exacts [⟨1, 0, by simp; rfl⟩, ⟨0, 1, by simp; rfl⟩]
    | inv_of s ih =>
      obtain ⟨p, q, hw⟩ := ih
      exact ⟨-p, -q, by
        rw [map_inv, ← hw, mul_inv_rev, zpow_neg, zpow_neg]
        exact (mul_comm_surfaceGroup_one _ _).eq⟩
    | mul u v hu hv =>
      obtain ⟨p, q, hu⟩ := hu
      obtain ⟨p', q', hv⟩ := hv
      exact ⟨p + p', q + q', by
        rw [map_mul, ← hu, ← hv, zpow_add, zpow_add]
        exact ((mul_comm_surfaceGroup_one (a ^ p') (b ^ q)).mul_mul_mul_comm (a ^ p) (b ^ q'))⟩

/-- A homomorphism of the surface group of genus one onto an infinite cyclic group becomes, after
an automorphism, the one which kills `a` and takes `b` to the generator. -/
theorem exists_mulEquiv_kills_inl (h : SurfaceGroupOne →* Multiplicative ℤ)
    (hh : Function.Surjective h) :
    ∃ φ : SurfaceGroupOne ≃* SurfaceGroupOne, h (φ (PresentedGroup.of (Sum.inl 0))) = 1 ∧
      h (φ (PresentedGroup.of (Sum.inr 0))) = Multiplicative.ofAdd 1 := by
  let a : SurfaceGroupOne := PresentedGroup.of (Sum.inl 0)
  let b : SurfaceGroupOne := PresentedGroup.of (Sum.inr 0)
  have hab : Commute a b := commute_generators_one
  obtain ⟨z, hz⟩ := hh (Multiplicative.ofAdd 1)
  obtain ⟨p, q, hpq⟩ : ∃ p q : ℤ, a ^ p * b ^ q = z := exists_zpow_mul_zpow z
  obtain ⟨m, hm⟩ : ∃ m : ℤ, h a = Multiplicative.ofAdd m := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n : ℤ, h b = Multiplicative.ofAdd n := ⟨_, rfl⟩
  have hdet : p * m + q * n = 1 := by
    have e := congrArg (fun x => Multiplicative.toAdd (h x)) hpq
    simp only [map_mul, map_zpow, hm, hn, toAdd_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul,
      hz] at e
    exact e
  let f := endOne (a ^ n * b ^ (-m)) (a ^ p * b ^ q)
  let f' := endOne (a ^ q * b ^ m) (a ^ (-p) * b ^ n)
  have comp : ∀ u v w x : ℤ, endOne (a ^ u * b ^ v) (a ^ w * b ^ x) a = a ^ u * b ^ v ∧
      endOne (a ^ u * b ^ v) (a ^ w * b ^ x) b = a ^ w * b ^ x :=
    fun u v w x => ⟨endOne_inl _ _, endOne_inr _ _⟩
  have prod : ∀ (F : SurfaceGroupOne →* SurfaceGroupOne) (u v w x s t : ℤ),
      F a = a ^ u * b ^ v → F b = a ^ w * b ^ x →
      F (a ^ s * b ^ t) = a ^ (u * s + w * t) * b ^ (v * s + x * t) := by
    intro F u v w x s t hFa hFb
    rw [map_mul, map_zpow, map_zpow, hFa, hFb, (hab.zpow_zpow _ _).mul_zpow,
      (hab.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, ← zpow_mul,
      zpow_add, zpow_add]
    exact ((mul_comm_surfaceGroup_one (b ^ (v * s)) (a ^ (w * t))).mul_mul_mul_comm _ _)
  have ha : a = a ^ (1 : ℤ) * b ^ (0 : ℤ) := by simp
  have hb : b = a ^ (0 : ℤ) * b ^ (1 : ℤ) := by simp
  have inv₁ : f'.comp f = MonoidHom.id _ := by
    refine PresentedGroup.ext fun s => ?_
    obtain i | i := s <;> obtain rfl := Subsingleton.elim i 0
    · show f' (f a) = a
      rw [(comp _ _ _ _).1, prod f' _ _ _ _ _ _ (comp _ _ _ _).1 (comp _ _ _ _).2]
      conv_rhs => rw [ha]
      congr 2 <;> linarith
    · show f' (f b) = b
      rw [(comp _ _ _ _).2, prod f' _ _ _ _ _ _ (comp _ _ _ _).1 (comp _ _ _ _).2]
      conv_rhs => rw [hb]
      congr 2 <;> linarith
  have inv₂ : f.comp f' = MonoidHom.id _ := by
    refine PresentedGroup.ext fun s => ?_
    obtain i | i := s <;> obtain rfl := Subsingleton.elim i 0
    · show f (f' a) = a
      rw [(comp _ _ _ _).1, prod f _ _ _ _ _ _ (comp _ _ _ _).1 (comp _ _ _ _).2]
      conv_rhs => rw [ha]
      congr 2 <;> linarith
    · show f (f' b) = b
      rw [(comp _ _ _ _).2, prod f _ _ _ _ _ _ (comp _ _ _ _).1 (comp _ _ _ _).2]
      conv_rhs => rw [hb]
      congr 2 <;> linarith
  refine ⟨MonoidHom.toMulEquiv f f' inv₁ inv₂, ?_, ?_⟩
  · show h (f a) = 1
    rw [(comp _ _ _ _).1, map_mul, map_zpow, map_zpow, hm, hn, ← ofAdd_zsmul, ← ofAdd_zsmul,
      ← ofAdd_add, ofAdd_eq_one, smul_eq_mul, smul_eq_mul]
    ring
  · show h (f b) = _
    rw [(comp _ _ _ _).2, hpq, hz]

universe u

variable {Y : Type u} [TopologicalSpace Y] {U₀ U₁ : Set Y}

/-- A marking of genus one can be changed, at the same base point, to one whose `a` dies in the
first handlebody and whose first word is `b`. -/
theorem exists_standard_marking_one (μ : SplittingMarking 1 U₀ U₁) :
    ∃ ν : SplittingMarking 1 U₀ U₁, ν.base = μ.base ∧
      (∀ i, inclusionMap inter_subset_left ν.base
        (ν.surfaceGroup (PresentedGroup.of (Sum.inl i))) = 1) ∧
      ∀ i, ν.fstWord i = FreeGroup.of (Sum.inr i) := by
  let c := inclusionMap (inter_subset_left : U₀ ∩ U₁ ⊆ U₀) μ.base
  let E := MulEquiv.ofBijective _ μ.fst_basis
  let F : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hF : Function.Injective F := (injective_iff_map_eq_one _).2 fun z hz => by
    obtain ⟨k, rfl⟩ := freeGroup_fin_one_eq_zpow z
    rw [map_zpow, FreeGroup.lift_apply_of, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul,
      mul_one] at hz
    rw [hz, zpow_zero]
  let h : SurfaceGroupOne →* Multiplicative ℤ :=
    F.comp (E.symm.toMonoidHom.comp (c.comp μ.surfaceGroup.toMonoidHom))
  have hh : Function.Surjective h := fun y => ⟨surfaceClass 1 (μ.fstWord 0) ^ y.toAdd, by
    show F (E.symm (c (μ.surfaceGroup _))) = y
    rw [map_zpow, map_zpow, map_zpow, show E.symm (c (μ.surfaceGroup
        (surfaceClass 1 (μ.fstWord 0)))) = FreeGroup.of 0 from
      E.symm_apply_eq.2 (FreeGroup.lift_apply_of ..).symm, map_zpow, FreeGroup.lift_apply_of,
      ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]⟩
  obtain ⟨φ, ha, hb⟩ := exists_mulEquiv_kills_inl h hh
  choose w hw using fun j => PresentedGroup.mk_surjective
    ({Surface.surfaceRelator 1} : Set (FreeGroup (Fin 1 ⊕ Fin 1)))
    (φ.symm (surfaceClass 1 (μ.sndWord j)))
  have back : ∀ {x : SurfaceGroupOne} {k : FreeGroup (Fin 1)},
      h x = F k → c (μ.surfaceGroup x) = E k :=
    fun hx => E.symm_apply_eq.1 (hF hx)
  refine ⟨⟨μ.base, φ.trans μ.surfaceGroup, fun j => FreeGroup.of (Sum.inr j), w, ?_, ?_⟩,
    rfl, fun i => ?_, fun i => rfl⟩
  · have e : (fun j : Fin 1 => inclusionMap inter_subset_left μ.base ((φ.trans μ.surfaceGroup)
        (surfaceClass 1 (FreeGroup.of (Sum.inr j))))) = fun j => E (FreeGroup.of j) :=
      funext fun j => by
        obtain rfl := Subsingleton.elim j 0
        exact back (hb.trans (FreeGroup.lift_apply_of ..).symm)
    rw [e, show FreeGroup.lift (fun j => E (FreeGroup.of j)) = E.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of ..]
    exact E.bijective
  · have e : ∀ j, (φ.trans μ.surfaceGroup) (surfaceClass 1 (w j)) =
        μ.surfaceGroup (surfaceClass 1 (μ.sndWord j)) := fun j => by
      show μ.surfaceGroup (φ _) = _
      rw [show surfaceClass 1 (w j) = _ from hw j, φ.apply_symm_apply]
    simp only [e]
    exact μ.snd_basis
  · obtain rfl := Subsingleton.elim i 0
    exact (back (k := 1) (ha.trans (map_one F).symm)).trans (map_one E)

/-- When a loop of the surface generates the group of the first piece and dies in the second, the
generators of a marking of genus one can be changed to a pair `a`, `b` with `a` dying in the first
piece and giving the second word, `b` dying in the second and giving the first. -/
theorem exists_dual_marking_one (μ : SplittingMarking 1 U₀ U₁)
    (γ : FundamentalGroup ↥(U₀ ∩ U₁) μ.base)
    (hγ : Function.Bijective (FreeGroup.lift fun _ : Fin 1 =>
      inclusionMap inter_subset_left μ.base γ))
    (hγ' : inclusionMap inter_subset_right μ.base γ = 1) :
    ∃ ν : SplittingMarking 1 U₀ U₁,
      (∀ i, inclusionMap inter_subset_left ν.base
        (ν.surfaceGroup (PresentedGroup.of (Sum.inl i))) = 1) ∧
      (∀ i, inclusionMap inter_subset_right ν.base
        (ν.surfaceGroup (PresentedGroup.of (Sum.inr i))) = 1) ∧
      (∀ i, ν.fstWord i = FreeGroup.of (Sum.inr i)) ∧
      ∀ i, ν.sndWord i = FreeGroup.of (Sum.inl i) := by
  obtain ⟨⟨x, σ, v, w, hv, hw⟩, hx, hka, hvb⟩ := exists_standard_marking_one μ
  dsimp only at hx hka hvb
  subst hx
  obtain rfl : v = fun i => FreeGroup.of (Sum.inr i) := funext hvb
  let c₀ := inclusionMap (inter_subset_left : U₀ ∩ U₁ ⊆ U₀) μ.base
  let c₁ := inclusionMap (inter_subset_right : U₀ ∩ U₁ ⊆ U₁) μ.base
  let a : SurfaceGroupOne := PresentedGroup.of (Sum.inl 0)
  let b : SurfaceGroupOne := PresentedGroup.of (Sum.inr 0)
  have hab : Commute a b := commute_generators_one
  let E₀ := MulEquiv.ofBijective _ hv
  let E₁ := MulEquiv.ofBijective _ hw
  have hb₀ : c₀ (σ b) = E₀ (FreeGroup.of 0) :=
    (FreeGroup.lift_apply_of (f := fun j : Fin 1 => inclusionMap inter_subset_left μ.base
      (σ (surfaceClass 1 (FreeGroup.of (Sum.inr j))))) (x := 0)).symm
  let F : FreeGroup (Fin 1) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd 1
  have hF0 : F (FreeGroup.of 0) = Multiplicative.ofAdd 1 := FreeGroup.lift_apply_of ..
  have hF : Function.Injective F := (injective_iff_map_eq_one _).2 fun z hz => by
    obtain ⟨k, rfl⟩ := freeGroup_fin_one_eq_zpow z
    rw [map_zpow, hF0, ← ofAdd_zsmul, ofAdd_eq_one, smul_eq_mul, mul_one] at hz
    rw [hz, zpow_zero]
  -- a power of the loop is `a ^ P * b`
  obtain ⟨p, q, hpq⟩ := exists_zpow_mul_zpow (σ.symm γ)
  have hγq : c₀ γ = E₀ (FreeGroup.of 0) ^ q := by
    rw [← σ.apply_symm_apply γ, ← hpq, map_mul, map_mul, map_zpow, map_zpow, map_zpow, map_zpow,
      show c₀ (σ (PresentedGroup.of (Sum.inl 0))) = 1 from hka 0, one_zpow, one_mul,
      show c₀ (σ (PresentedGroup.of (Sum.inr 0))) = _ from hb₀]
  obtain ⟨z, hz⟩ := hγ.surjective (E₀ (FreeGroup.of 0))
  obtain ⟨k, rfl⟩ := freeGroup_fin_one_eq_zpow z
  rw [map_zpow, FreeGroup.lift_apply_of, show inclusionMap inter_subset_left μ.base γ = _ from hγq,
    ← zpow_mul] at hz
  have hqk : q * k = 1 := by
    have h := congrArg (fun y => Multiplicative.toAdd (F (E₀.symm y))) hz
    simpa [map_zpow, hF0] using h
  have hc₁ : c₁ (σ (a ^ (p * k) * b)) = 1 := by
    have : σ (a ^ (p * k) * b) = γ ^ k := by
      rw [← σ.apply_symm_apply γ, ← map_zpow, ← hpq, ((hab.zpow_zpow p q)).mul_zpow, ← zpow_mul,
        ← zpow_mul, hqk, zpow_one]
    rw [this, map_zpow, show c₁ γ = 1 from hγ', one_zpow]
  -- the image of `a` generates the group of the second piece
  let G : SurfaceGroupOne →* Multiplicative ℤ :=
    F.comp (E₁.symm.toMonoidHom.comp (c₁.comp σ.toMonoidHom))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, G a = Multiplicative.ofAdd m := ⟨_, rfl⟩
  have hGb : G b = Multiplicative.ofAdd (-(p * k * m)) := by
    have h : G (a ^ (p * k) * b) = 1 := by
      show F (E₁.symm (c₁ (σ _))) = 1
      rw [hc₁, map_one, map_one]
    rw [map_mul, map_zpow, hm, ← ofAdd_zsmul, smul_eq_mul] at h
    rw [eq_inv_of_mul_eq_one_right h, ← ofAdd_neg]
  obtain ⟨r, s, hrs⟩ := exists_zpow_mul_zpow (surfaceClass 1 (w 0))
  have hGw : G (surfaceClass 1 (w 0)) = Multiplicative.ofAdd 1 := by
    show F (E₁.symm (c₁ (σ _))) = _
    rw [show E₁.symm (c₁ (σ (surfaceClass 1 (w 0)))) = FreeGroup.of 0 from
      E₁.symm_apply_eq.2 (FreeGroup.lift_apply_of ..).symm, hF0]
  have hm2 : m * m = 1 := by
    rw [← hrs, map_mul, map_zpow, map_zpow, hm, hGb, ← ofAdd_zsmul, ← ofAdd_zsmul, ← ofAdd_add,
      Multiplicative.ofAdd.apply_eq_iff_eq, smul_eq_mul, smul_eq_mul] at hGw
    have h1 : m * (r - s * (p * k)) = 1 := by linear_combination hGw
    rcases Int.eq_one_or_neg_one_of_mul_eq_one h1 with rfl | rfl <;> norm_num
  -- change the generators
  let f := endOne (a ^ m) (a ^ (p * k) * b)
  let f' := endOne (a ^ m) (a ^ (-(m * (p * k))) * b)
  have hmm : (a ^ m) ^ m = a := by rw [← zpow_mul, hm2, zpow_one]
  have inv₁ : f'.comp f = MonoidHom.id _ := by
    refine PresentedGroup.ext fun t => ?_
    obtain i | i := t <;> obtain rfl := Subsingleton.elim i 0
    · show f' (f a) = a
      simp only [f, f', a, endOne_inl, map_zpow]
      exact hmm
    · show f' (f b) = b
      simp only [f, f', a, b, endOne_inl, endOne_inr, map_mul, map_zpow]
      rw [← zpow_mul, ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul]
  have inv₂ : f.comp f' = MonoidHom.id _ := by
    refine PresentedGroup.ext fun t => ?_
    obtain i | i := t <;> obtain rfl := Subsingleton.elim i 0
    · show f (f' a) = a
      simp only [f, f', a, endOne_inl, map_zpow]
      exact hmm
    · show f (f' b) = b
      simp only [f, f', a, b, endOne_inl, endOne_inr, map_mul, map_zpow]
      rw [← zpow_mul, ← mul_assoc, ← zpow_add,
        show m * -(m * (p * k)) + p * k = 0 by linear_combination -(p * k) * hm2, zpow_zero,
        one_mul]
  let φ := MonoidHom.toMulEquiv f f' inv₁ inv₂
  have hA : c₀ (σ (φ a)) = 1 := by
    show c₀ (σ (f a)) = 1
    simp only [f, a, endOne_inl, map_zpow]
    rw [show c₀ (σ (PresentedGroup.of (Sum.inl 0))) = 1 from hka 0, one_zpow]
  have hB : φ b = a ^ (p * k) * b := by
    show f b = _
    exact endOne_inr _ _
  have hB₀ : c₀ (σ (φ b)) = E₀ (FreeGroup.of 0) := by
    rw [hB, map_mul, map_mul, map_zpow, map_zpow,
      show c₀ (σ a) = 1 from hka 0, one_zpow, one_mul, hb₀]
  have hA₁ : c₁ (σ (φ a)) = E₁ (FreeGroup.of 0) := by
    refine E₁.symm_apply_eq.1 (hF ?_)
    show G (f a) = _
    simp only [f, a, endOne_inl, map_zpow]
    rw [show G (PresentedGroup.of (Sum.inl 0)) = _ from hm, ← ofAdd_zsmul, smul_eq_mul, hm2, hF0]
  refine ⟨⟨μ.base, φ.trans σ, fun j => FreeGroup.of (Sum.inr j),
    fun j => FreeGroup.of (Sum.inl j), ?_, ?_⟩, fun i => ?_, fun i => ?_, fun _ => rfl,
    fun _ => rfl⟩
  · have e : (fun j : Fin 1 => inclusionMap inter_subset_left μ.base ((φ.trans σ)
        (surfaceClass 1 (FreeGroup.of (Sum.inr j))))) = fun j => E₀ (FreeGroup.of j) :=
      funext fun j => by
        obtain rfl := Subsingleton.elim j 0
        exact hB₀
    rw [e, show FreeGroup.lift (fun j => E₀ (FreeGroup.of j)) = E₀.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of ..]
    exact E₀.bijective
  · have e : (fun j : Fin 1 => inclusionMap inter_subset_right μ.base ((φ.trans σ)
        (surfaceClass 1 (FreeGroup.of (Sum.inl j))))) = fun j => E₁ (FreeGroup.of j) :=
      funext fun j => by
        obtain rfl := Subsingleton.elim j 0
        exact hA₁
    rw [e, show FreeGroup.lift (fun j => E₁ (FreeGroup.of j)) = E₁.toMonoidHom from
      FreeGroup.ext_hom _ _ fun j => FreeGroup.lift_apply_of ..]
    exact E₁.bijective
  · obtain rfl := Subsingleton.elim i 0
    exact hA
  · obtain rfl := Subsingleton.elim i 0
    show c₁ (σ (φ b)) = 1
    rw [hB]
    exact hc₁

end FarTopology.SkeinFloer.Splitting
