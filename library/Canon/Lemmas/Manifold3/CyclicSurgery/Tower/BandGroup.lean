/-
The group of the band side: free kernels and sections.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Sections
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Data.Int.Interval
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PresentedGroup
import Mathlib.GroupTheory.SemidirectProduct

/-!
# The group of the band side

The band side of a split manifold has the group `⟨a, b, S | b a b⁻¹ = R a⟩` with `R` a word in
`S`, up to free letters.  The exponent of `b` has free kernel, as the group is a free group with
an automorphism.  If `R` begins with a commutator `[x, y]` and the rest avoids `y`, the group has
sections over every map that keeps `x` of infinite order: the lift of `y` absorbs the defect of
the relation.

## Main results

* `Monoid.Coprod.isFreeGroup_ker_lift_id_one`: a free product with a free group retracts with free
  kernel, inside the normal closure of the free letters.
* `Manifold3.CyclicSurgery.Tower.isFreeGroup_ker_band`: the exponent of `b` has free kernel.
* `Manifold3.CyclicSurgery.Tower.hasSections_band`: sections of the band group.
* `Manifold3.CyclicSurgery.Tower.bandCoprodEquiv`: free letters join the presentation.

This file contains lemmas and auxiliary definitions only.
-/

universe u

namespace Monoid.Coprod

variable (B : Type*) [Group B] (U : Type*)

/-- The retraction of a free product with a free group has free kernel. -/
theorem isFreeGroup_ker_lift_id_one :
    IsFreeGroup (lift (MonoidHom.id B) (1 : FreeGroup U →* B)).ker := by
  let φ : B →* MulAut (FreeGroup (B × U)) :=
    { toFun := fun b => FreeGroup.freeGroupCongr ((Equiv.mulLeft b).prodCongr (Equiv.refl U))
      map_one' := by
        refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
        simp
      map_mul' := fun b b' => by
        refine MulEquiv.toMonoidHom_injective (FreeGroup.ext_hom _ _ fun x => ?_)
        simp [MulAut.mul_apply, mul_assoc, Prod.map] }
  let f : Coprod B (FreeGroup U) →* FreeGroup (B × U) ⋊[φ] B :=
    lift SemidirectProduct.inr
      (FreeGroup.lift fun u => SemidirectProduct.inl (FreeGroup.of ((1 : B), u)))
  let ψ : FreeGroup (B × U) →* Coprod B (FreeGroup U) :=
    FreeGroup.lift fun z => inl z.1 * inr (FreeGroup.of z.2) * (inl z.1)⁻¹
  let g : FreeGroup (B × U) ⋊[φ] B →* Coprod B (FreeGroup U) :=
    SemidirectProduct.lift ψ inl fun b => FreeGroup.ext_hom _ _ fun z => by
      simp [φ, ψ, mul_assoc]
  have hgf : g.comp f = MonoidHom.id _ := by
    refine hom_ext (MonoidHom.ext fun b => by simp [f, g]) (FreeGroup.ext_hom _ _ fun u => ?_)
    simp [f, g, ψ]
  have hfg : f.comp g = MonoidHom.id _ := by
    refine SemidirectProduct.hom_ext (FreeGroup.ext_hom _ _ fun z => ?_)
      (MonoidHom.ext fun b => by simp [f, g])
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, g, SemidirectProduct.lift_inl, ψ,
      FreeGroup.lift_apply_of, map_mul, map_inv, f, lift_apply_inl, lift_apply_inr]
    rw [← map_inv, ← SemidirectProduct.inl_aut]
    refine congrArg SemidirectProduct.inl ?_
    show FreeGroup.freeGroupCongr ((Equiv.mulLeft z.1).prodCongr (Equiv.refl U))
      (FreeGroup.of ((1 : B), z.2)) = FreeGroup.of z
    simp
  have hr : SemidirectProduct.rightHom.comp f = lift (MonoidHom.id B) (1 : FreeGroup U →* B) :=
    hom_ext (MonoidHom.ext fun b => by simp [f])
      (FreeGroup.ext_hom _ _ fun u => by simp [f])
  have hinj : Function.Injective (g.comp SemidirectProduct.inl : FreeGroup (B × U) →* _) :=
    fun x y h => SemidirectProduct.inl_injective ((DFunLike.congr_fun hfg _).symm.trans
      ((congrArg f h).trans (DFunLike.congr_fun hfg _)))
  refine IsFreeGroup.ofMulEquiv ((MonoidHom.ofInjective hinj).trans (MulEquiv.subgroupCongr ?_))
  ext x
  refine ⟨?_, fun hx => ?_⟩
  · rintro ⟨n, rfl⟩
    rw [← hr, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.comp_apply f,
      ← MonoidHom.comp_assoc, hfg]
    simp
  · rw [← hr, MonoidHom.mem_ker, MonoidHom.comp_apply, ← MonoidHom.mem_ker,
      ← SemidirectProduct.range_inl_eq_ker_rightHom] at hx
    obtain ⟨n, hn⟩ := hx
    exact ⟨n, by rw [MonoidHom.comp_apply, hn]; exact DFunLike.congr_fun hgf x⟩

/-- The kernel of the retraction is inside the normal closure of the free letters. -/
theorem ker_lift_id_one_le :
    (lift (MonoidHom.id B) (1 : FreeGroup U →* B)).ker ≤
      Subgroup.normalClosure
        (Set.range fun u => (inr (FreeGroup.of u) : Coprod B (FreeGroup U))) := by
  intro x hx
  set N := Subgroup.normalClosure
    (Set.range fun u => (inr (FreeGroup.of u) : Coprod B (FreeGroup U)))
  have h : (QuotientGroup.mk' N).comp (inl.comp (lift (MonoidHom.id B) 1)) =
      QuotientGroup.mk' N :=
    hom_ext (MonoidHom.ext fun b => by simp) (FreeGroup.ext_hom _ _ fun u => by
      simpa using ((QuotientGroup.eq_one_iff _).2
        (Subgroup.subset_normalClosure (Set.mem_range_self u))).symm)
  have h' := DFunLike.congr_fun h x
  simp only [MonoidHom.comp_apply, MonoidHom.mem_ker.1 hx, map_one] at h'
  exact (QuotientGroup.eq_one_iff x).1 h'.symm

end Monoid.Coprod

namespace Manifold3.CyclicSurgery.Tower

open scoped commutatorElement

variable {S : Type u}

/-- The relator `b a b⁻¹ a⁻¹ R⁻¹`, with `a` and `b` the letters `false` and `true`. -/
def bandRelator (R : FreeGroup S) : FreeGroup (Bool ⊕ S) :=
  FreeGroup.of (.inl true) * FreeGroup.of (.inl false) * (FreeGroup.of (.inl true))⁻¹ *
    (FreeGroup.of (.inl false))⁻¹ * (FreeGroup.map Sum.inr R)⁻¹

/-- The group `⟨a, b, S | b a b⁻¹ a⁻¹ = R⟩`. -/
abbrev BandGroup (R : FreeGroup S) : Type u :=
  PresentedGroup ({bandRelator R} : Set (FreeGroup (Bool ⊕ S)))

/-- The relator is natural in the letters. -/
theorem map_bandRelator {T : Type u} (g : S → T) (R : FreeGroup S) :
    FreeGroup.map (Sum.map id g) (bandRelator R) = bandRelator (FreeGroup.map g R) := by
  simp [bandRelator, FreeGroup.map.comp, Function.comp_def]

/-- The exponent of `b` has free kernel. -/
theorem isFreeGroup_ker_band (R : FreeGroup S) (χ : BandGroup R →* Multiplicative ℤ)
    (hb : χ (PresentedGroup.of (.inl true)) = .ofAdd 1)
    (ha : χ (PresentedGroup.of (.inl false)) = 1) (hs : ∀ s, χ (PresentedGroup.of (.inr s)) = 1) :
    IsFreeGroup χ.ker := by
  let X : Type u := Option (S × ℤ)
  let R₀ : ℤ → FreeGroup X := fun i => FreeGroup.map (fun s => (some (s, i) : X)) R
  let fwd : FreeGroup X →* FreeGroup X := FreeGroup.lift fun z =>
    z.elim (R₀ 0 * FreeGroup.of none) fun z => FreeGroup.of (some (z.1, z.2 + 1))
  let bwd : FreeGroup X →* FreeGroup X := FreeGroup.lift fun z =>
    z.elim ((R₀ (-1))⁻¹ * FreeGroup.of none) fun z => FreeGroup.of (some (z.1, z.2 - 1))
  have hfwd : ∀ i, fwd (R₀ i) = R₀ (i + 1) := fun i =>
    DFunLike.congr_fun (show fwd.comp (FreeGroup.map fun s => (some (s, i) : X)) =
      FreeGroup.map fun s => (some (s, i + 1) : X) from
      FreeGroup.ext_hom _ _ fun s => by simp [fwd]) R
  have hbwd : ∀ i, bwd (R₀ i) = R₀ (i - 1) := fun i =>
    DFunLike.congr_fun (show bwd.comp (FreeGroup.map fun s => (some (s, i) : X)) =
      FreeGroup.map fun s => (some (s, i - 1) : X) from
      FreeGroup.ext_hom _ _ fun s => by simp [bwd]) R
  let σ : MulAut (FreeGroup X) := MonoidHom.toMulEquiv fwd bwd
    (FreeGroup.ext_hom _ _ fun z => by
      cases z with
      | none =>
        show bwd (fwd (FreeGroup.of none)) = FreeGroup.of none
        rw [show fwd (FreeGroup.of none) = R₀ 0 * FreeGroup.of none by simp [fwd], map_mul, hbwd,
          show bwd (FreeGroup.of none) = (R₀ (-1))⁻¹ * FreeGroup.of none by simp [bwd]]
        simp
      | some z => simp [fwd, bwd])
    (FreeGroup.ext_hom _ _ fun z => by
      cases z with
      | none =>
        show fwd (bwd (FreeGroup.of none)) = FreeGroup.of none
        rw [show bwd (FreeGroup.of none) = (R₀ (-1))⁻¹ * FreeGroup.of none by simp [bwd], map_mul,
          map_inv, hfwd, show fwd (FreeGroup.of none) = R₀ 0 * FreeGroup.of none by simp [fwd]]
        simp
      | some z => simp [fwd, bwd])
  let φ : Multiplicative ℤ →* MulAut (FreeGroup X) := zpowersHom _ σ
  have hφ : φ (.ofAdd 1) = σ := by simp [φ]
  let G := FreeGroup X ⋊[φ] Multiplicative ℤ
  let fS : Bool ⊕ S → G := Sum.elim
    (fun c => bif c then SemidirectProduct.inr (.ofAdd 1)
      else SemidirectProduct.inl (FreeGroup.of none))
    fun s => SemidirectProduct.inl (FreeGroup.of (some (s, 0)))
  have hR : FreeGroup.lift fS (FreeGroup.map Sum.inr R) = SemidirectProduct.inl (R₀ 0) :=
    DFunLike.congr_fun (show (FreeGroup.lift fS).comp (FreeGroup.map Sum.inr) =
      SemidirectProduct.inl.comp (FreeGroup.map fun s => (some (s, 0) : X)) from
      FreeGroup.ext_hom _ _ fun s => by simp [fS]) R
  let f : BandGroup R →* G := PresentedGroup.toGroup (f := fS) <| by
    rintro _ rfl
    simp only [bandRelator, map_mul, map_inv, hR, FreeGroup.lift_apply_of, fS, Sum.elim_inl,
      cond_true, cond_false]
    rw [← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut, hφ, ← map_inv, ← map_inv,
      ← map_mul, ← map_mul]
    simp [σ, fwd, MonoidHom.toMulEquiv_apply]
  let b : BandGroup R := PresentedGroup.of (.inl true)
  let ψ : FreeGroup X →* BandGroup R := FreeGroup.lift fun z =>
    z.elim (PresentedGroup.of (.inl false))
      fun z => b ^ z.2 * PresentedGroup.of (.inr z.1) * (b ^ z.2)⁻¹
  have hψR : ψ (R₀ 0) = PresentedGroup.mk _ (FreeGroup.map Sum.inr R) :=
    DFunLike.congr_fun (show ψ.comp (FreeGroup.map fun s => (some (s, 0) : X)) =
      (PresentedGroup.mk _).comp (FreeGroup.map Sum.inr) from
      FreeGroup.ext_hom _ _ fun s => by simp [ψ, PresentedGroup.of]) R
  have hσψ : ∀ x, ψ (σ x) = b * ψ x * b⁻¹ := fun x => by
    refine DFunLike.congr_fun (show ψ.comp fwd = (MulAut.conj b).toMonoidHom.comp ψ from
      FreeGroup.ext_hom _ _ fun z => ?_) x
    cases z with
    | none =>
      have hrel := PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := {bandRelator R})
        (x := FreeGroup.of (.inl true) * FreeGroup.of (.inl false) *
          (FreeGroup.of (.inl true))⁻¹ * (FreeGroup.of (.inl false))⁻¹)
        (y := FreeGroup.map Sum.inr R) (Set.mem_singleton _)
      simp only [map_mul, map_inv] at hrel
      show ψ (fwd (FreeGroup.of none)) = b * ψ (FreeGroup.of none) * b⁻¹
      rw [show fwd (FreeGroup.of none) = R₀ 0 * FreeGroup.of none by simp [fwd], map_mul, hψR,
        show ψ (FreeGroup.of none) = PresentedGroup.of (.inl false) by simp [ψ]]
      rw [← hrel]
      simp [PresentedGroup.of, b, mul_assoc]
    | some z => simp [ψ, fwd, add_comm z.2, zpow_one_add, mul_assoc]
  have hφψ : ∀ (n : ℤ) x, ψ (φ (.ofAdd n) x) = b ^ n * ψ x * (b ^ n)⁻¹ := by
    intro n
    induction n using Int.induction_on with
    | zero => simp
    | succ i ih =>
      intro x
      rw [add_comm, ofAdd_add, map_mul, hφ, MulAut.mul_apply, hσψ, ih, zpow_one_add]
      simp [mul_assoc]
    | pred i ih =>
      intro x
      have h := hσψ (φ (.ofAdd (-(i : ℤ) - 1)) x)
      rw [← MulAut.mul_apply, ← hφ, ← map_mul, ← ofAdd_add, add_sub_cancel, ih] at h
      rw [show ψ (φ (.ofAdd (-(i : ℤ) - 1)) x) =
        b⁻¹ * (b * ψ (φ (.ofAdd (-(i : ℤ) - 1)) x) * b⁻¹) * b by simp [mul_assoc], ← h,
        sub_eq_neg_add, zpow_add, zpow_neg_one]
      simp [mul_assoc]
  let g : G →* BandGroup R := SemidirectProduct.lift ψ (zpowersHom _ b) fun m =>
    MonoidHom.ext fun x => by simpa [← map_zpow] using hφψ m.toAdd x
  have hgl : ∀ n, g (SemidirectProduct.inl n) = ψ n := fun n => SemidirectProduct.lift_inl ..
  have hgr : ∀ m, g (SemidirectProduct.inr m) = b ^ Multiplicative.toAdd m := fun m =>
    (SemidirectProduct.lift_inr ..).trans (zpowersHom_apply ..)
  have hfz : ∀ z, f (PresentedGroup.of z) = fS z := fun z => PresentedGroup.toGroup.of _
  have hgf : g.comp f = MonoidHom.id _ := PresentedGroup.ext fun z => by
    rcases z with (_ | _) | s <;> simp [hfz, hgl, hgr, fS, ψ, b]
  have hfg : f.comp g = MonoidHom.id _ := by
    refine SemidirectProduct.hom_ext (FreeGroup.ext_hom _ _ fun z => ?_) (MonoidHom.ext fun m => ?_)
    · cases z with
      | none => simp [hfz, hgl, fS, ψ]
      | some z =>
        simp only [MonoidHom.comp_apply, hgl, ψ,
          FreeGroup.lift_apply_of, Option.elim_some, map_mul, map_inv, map_zpow, b,
          hfz, fS, Sum.elim_inl, Sum.elim_inr, cond_true]
        rw [← map_zpow, ← map_inv SemidirectProduct.inr, ← SemidirectProduct.inl_aut,
          ← ofAdd_zsmul, smul_eq_mul, mul_one]
        have : ∀ n : ℤ, φ (.ofAdd n) (FreeGroup.of (some (z.1, 0))) =
            FreeGroup.of (some (z.1, n)) := fun n => by
          induction n using Int.induction_on with
          | zero => simp
          | succ i ih =>
            rw [add_comm, ofAdd_add, map_mul, hφ, MulAut.mul_apply, ih]
            simp [σ, fwd, MonoidHom.toMulEquiv_apply, add_comm]
          | pred i ih =>
            refine σ.injective ?_
            rw [← MulAut.mul_apply, ← hφ, ← map_mul, ← ofAdd_add, add_sub_cancel, ih, hφ]
            simp [σ, fwd, MonoidHom.toMulEquiv_apply]
        rw [this]
        rfl
    · simp only [MonoidHom.comp_apply, hgr, map_zpow, b, hfz, fS, Sum.elim_inl, cond_true]
      rw [← map_zpow, ← ofAdd_zsmul]
      simp
      rfl
  have hχ : SemidirectProduct.rightHom.comp f = χ := PresentedGroup.ext fun z => by
    rcases z with (_ | _) | s <;> simp [hfz, fS, hb, ha, hs]
  let e : BandGroup R ≃* G := f.toMulEquiv g hgf hfg
  have hker : χ.ker.map e.toMonoidHom = SemidirectProduct.inl.range := by
    rw [SemidirectProduct.range_inl_eq_ker_rightHom, ← hχ,
      show (SemidirectProduct.rightHom.comp f).ker =
        SemidirectProduct.rightHom.ker.comap e.toMonoidHom
        from rfl, Subgroup.map_comap_eq_self_of_surjective (f := e.toMonoidHom) e.surjective]
  exact IsFreeGroup.ofMulEquiv (((e.subgroupMap χ.ker).trans (MulEquiv.subgroupCongr hker)).trans
    (MonoidHom.ofInjective SemidirectProduct.inl_injective).symm).symm

variable {P V : Type*} [Group P] [AddCommGroup V]

/-- A translation of infinite order moves functions onto all functions. -/
theorem exists_translate_sub_eq {x : P} (hx : ¬ IsOfFinOrder x) (f : P → V) :
    ∃ g : P → V, ∀ t, g (x⁻¹ * t) - g t = f t := by
  let rep : P → P := fun t => (Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers x)) t).out
  have hrep : ∀ t, ∃ n : ℤ, x ^ n * rep t = t := fun t => by
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.rightRel_apply.1
      (Quotient.exact (Quotient.out_eq _) :
        (QuotientGroup.rightRel (Subgroup.zpowers x)) (rep t) t))
    exact ⟨n, by rw [hn, inv_mul_cancel_right]⟩
  choose num hnum using hrep
  have hshift : ∀ t, rep (x⁻¹ * t) = rep t ∧ num (x⁻¹ * t) = num t - 1 := fun t => by
    have h : rep (x⁻¹ * t) = rep t := congrArg Quotient.out (Quotient.sound
      (s := QuotientGroup.rightRel (Subgroup.zpowers x))
      (QuotientGroup.rightRel_apply.2 (by simp)))
    refine ⟨h, injective_zpow_iff_not_isOfFinOrder.2 hx (mul_right_cancel (b := rep t) ?_)⟩
    beta_reduce
    rw [zpow_sub_one, (Commute.inv_right (Commute.zpow_self x (num t))).eq, mul_assoc x⁻¹, hnum t,
      ← h, hnum]
  let G : P → ℤ → V := fun r n => ∑ k ∈ Finset.Ioc n 0, f (x ^ k * r) -
    ∑ k ∈ Finset.Ioc 0 n, f (x ^ k * r)
  have hG : ∀ r n, G r (n - 1) - G r n = f (x ^ n * r) := fun r n => by
    rcases le_or_gt n 0 with hn | hn
    · have h₁ : Finset.Ioc (n - 1) 0 = insert n (Finset.Ioc n 0) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      simp [G, Finset.Ioc_eq_empty (show ¬ (0 : ℤ) < n by omega),
        Finset.Ioc_eq_empty (show ¬ (0 : ℤ) < n - 1 by omega), h₁]
    · have h₁ : Finset.Ioc 0 n = insert n (Finset.Ioc 0 (n - 1)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      simp [G, Finset.Ioc_eq_empty (show ¬ n < (0 : ℤ) by omega),
        Finset.Ioc_eq_empty (show ¬ n - 1 < (0 : ℤ) by omega), h₁]
  refine ⟨fun t => G (rep t) (num t), fun t => ?_⟩
  show G (rep (x⁻¹ * t)) (num (x⁻¹ * t)) - G (rep t) (num t) = f t
  rw [(hshift t).1, (hshift t).2, hG, hnum]

/-- **A commutator moves by any function** when its second letter moves by one, if the first has
infinite order over `P`. -/
theorem exists_commutator_eq {E G P V : Type*} [Group E] [Group G] [Group P] [AddCommGroup V]
    {π : E →* G} {p : G →* P} {ι : Multiplicative (P → V) →* E}
    (hconj : ∀ x f, x * ι (.ofAdd f) * x⁻¹ = ι (.ofAdd fun t => f ((p (π x))⁻¹ * t))) (X Y : E)
    (hX : ¬ IsOfFinOrder (p (π X))) (f : Multiplicative (P → V)) :
    ∃ g, ⁅X, Y * ι (.ofAdd g)⁆ = ι f * ⁅X, Y⁆ := by
  set m := p (π (X * Y * X⁻¹))
  obtain ⟨g, hg⟩ := exists_translate_sub_eq hX fun t => f.toAdd (m * t)
  refine ⟨g, ?_⟩
  have h₁ : X * ι (.ofAdd g) * X⁻¹ * (ι (.ofAdd g))⁻¹ =
      ι (.ofAdd fun t => f.toAdd (m * t)) := by
    rw [hconj, ← map_inv ι, ← map_mul ι, ← ofAdd_neg, ← ofAdd_add]
    refine congrArg (fun h : P → V => ι (.ofAdd h)) (funext fun t => ?_)
    simpa [sub_eq_add_neg] using hg t
  have h₂ : X * Y * X⁻¹ * ι (.ofAdd fun t => f.toAdd (m * t)) * (X * Y * X⁻¹)⁻¹ = ι f := by
    rw [hconj]
    refine congrArg ι (Multiplicative.toAdd.injective (funext fun t => ?_))
    simp only [toAdd_ofAdd]
    exact congrArg f.toAdd (mul_inv_cancel_left m t)
  rw [← h₂, ← h₁, commutatorElement_def, commutatorElement_def]
  group

/-- **Sections of the band group.**  If `R = [x, y] R'` with `R'` free of `y` and `x` of infinite
order over `P`, sections take any values on the letters other than `y`. -/
theorem hasSections_band {P : Type u} [Group P] {R' : FreeGroup S} {x y : S} (hxy : x ≠ y)
    (hR' : R' ∈ Subgroup.closure (FreeGroup.of '' {y}ᶜ))
    (p : BandGroup (⁅FreeGroup.of x, FreeGroup.of y⁆ * R') →* P)
    (hx : ¬ IsOfFinOrder (p (PresentedGroup.of (.inr x)))) {J : Type*} (i : J → Bool ⊕ S)
    (hi : Function.Injective i) (hiy : ∀ j, i j ≠ .inr y) :
    HasSections p fun j => PresentedGroup.of (i j) := by
  classical
  intro E V _ _ π ι hπ _ hker hconj r hr
  choose σ hσ using hπ
  let l : Bool ⊕ S → E := Function.extend i r fun z => σ (PresentedGroup.of z)
  have hl : ∀ z, π (l z) = PresentedGroup.of z := fun z => by
    simp only [l]
    rcases em (∃ j, i j = z) with ⟨j, rfl⟩ | hz
    · rw [hi.extend_apply, hr]
    · rw [Function.extend_apply' _ _ _ hz, hσ]
  have hπl : ∀ w, π (FreeGroup.lift l w) = PresentedGroup.mk _ w :=
    DFunLike.congr_fun (show π.comp (FreeGroup.lift l) = PresentedGroup.mk _ from
      FreeGroup.ext_hom _ _ fun z => by simp [hl, PresentedGroup.of])
  obtain ⟨f, hf⟩ : FreeGroup.lift l (bandRelator (⁅FreeGroup.of x, FreeGroup.of y⁆ * R')) ∈
      ι.range := hker ▸ MonoidHom.mem_ker.2
    ((hπl _).trans (PresentedGroup.one_of_mem (Set.mem_singleton _)))
  set X := l (.inr x)
  set Y := l (.inr y)
  obtain ⟨g, hcomm⟩ := exists_commutator_eq hconj X Y (by rwa [hl]) f
  let l' : Bool ⊕ S → E := Function.update l (.inr y) (Y * ι (.ofAdd g))
  have hl' : ∀ z, π (l' z) = PresentedGroup.of z := fun z => by
    rcases eq_or_ne z (.inr y) with rfl | hz
    · simp [l', Y, hl, MonoidHom.mem_ker.1 (hker ▸ ⟨_, rfl⟩ : ι (.ofAdd g) ∈ π.ker)]
    · simp [l', hz, hl]
  have heq : ∀ w ∈ Subgroup.closure (FreeGroup.of '' ({.inr y}ᶜ : Set (Bool ⊕ S))),
      FreeGroup.lift l' w = FreeGroup.lift l w := fun w hw => by
    induction hw using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨z, hz, rfl⟩ := h
      simp [l', Set.mem_compl_singleton_iff.1 hz]
    | one => simp
    | mul _ _ _ _ h₁ h₂ => rw [map_mul, map_mul, h₁, h₂]
    | inv _ _ h => rw [map_inv, map_inv, h]
  have hR'' : FreeGroup.lift l' (FreeGroup.map Sum.inr R') =
      FreeGroup.lift l (FreeGroup.map Sum.inr R') := by
    refine heq _ (?_ : _ ∈ Subgroup.closure _)
    have h := Subgroup.mem_map_of_mem (FreeGroup.map (Sum.inr : S → Bool ⊕ S)) hR'
    rw [MonoidHom.map_closure] at h
    refine Subgroup.closure_mono ?_ h
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact ⟨.inr z, by simpa using hz, by simp⟩
  have hrel : ∀ w ∈ ({bandRelator (⁅FreeGroup.of x, FreeGroup.of y⁆ * R')} : Set _),
      FreeGroup.lift l' w = 1 := by
    rintro _ rfl
    have h' : FreeGroup.lift l (bandRelator (⁅FreeGroup.of x, FreeGroup.of y⁆ * R')) *
        (ι f)⁻¹ = 1 := by rw [← hf, mul_inv_cancel]
    rw [← h']
    simp only [bandRelator, map_mul, map_inv, map_commutatorElement, FreeGroup.map.of,
      FreeGroup.lift_apply_of, hR'']
    rw [show l' (.inr y) = Y * ι (.ofAdd g) from Function.update_self ..,
      show l' (.inr x) = X from Function.update_of_ne (by simpa using hxy) _ _,
      show l' (.inl true) = l (.inl true) from Function.update_of_ne (by simp) _ _,
      show l' (.inl false) = l (.inl false) from Function.update_of_ne (by simp) _ _, hcomm]
    simp only [X, Y]
    group
  refine ⟨PresentedGroup.toGroup hrel, PresentedGroup.ext fun z => by simp [hl'], fun j => ?_⟩
  rw [PresentedGroup.toGroup.of, show l' (i j) = l (i j) from Function.update_of_ne (hiy j) _ _]
  exact hi.extend_apply ..

/-- Free letters join the presentation. -/
def bandCoprodEquiv (R : FreeGroup S) (U : Type u) :
    Monoid.Coprod (BandGroup R) (FreeGroup U) ≃*
      BandGroup (FreeGroup.map Sum.inl R : FreeGroup (S ⊕ U)) :=
  MonoidHom.toMulEquiv
    (Monoid.Coprod.lift
      (PresentedGroup.toGroup
        (f := fun z => PresentedGroup.of (Sum.map id Sum.inl z))
        (by
          rintro _ rfl
          refine Eq.trans (DFunLike.congr_fun (show FreeGroup.lift
            (fun z => PresentedGroup.of (Sum.map id Sum.inl z)) =
              (PresentedGroup.mk _).comp (FreeGroup.map (Sum.map id Sum.inl)) from
            FreeGroup.ext_hom _ _ fun z => by simp [PresentedGroup.of]) _) ?_
          refine Eq.trans (congrArg (PresentedGroup.mk _) ?_)
            (PresentedGroup.one_of_mem (Set.mem_singleton _))
          exact map_bandRelator Sum.inl R))
      (FreeGroup.lift fun u => PresentedGroup.of (.inr (.inr u))))
    (PresentedGroup.toGroup
      (f := Sum.elim (fun c => Monoid.Coprod.inl (PresentedGroup.of (.inl c))) (Sum.elim
        (fun s => Monoid.Coprod.inl (PresentedGroup.of (.inr s)))
        fun u => Monoid.Coprod.inr (FreeGroup.of u)))
      (by
        rintro _ rfl
        rw [← map_bandRelator]
        refine Eq.trans (DFunLike.congr_fun (show (FreeGroup.lift _).comp
          (FreeGroup.map (Sum.map id Sum.inl)) =
            Monoid.Coprod.inl.comp (PresentedGroup.mk ({bandRelator R} : Set _)) from
          FreeGroup.ext_hom _ _ fun z => by rcases z with c | s <;> simp [PresentedGroup.of])
          (bandRelator R)) ?_
        rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (Set.mem_singleton _), map_one]))
    (Monoid.Coprod.hom_ext (PresentedGroup.ext fun z => by rcases z with _ | _ <;> simp)
      (FreeGroup.ext_hom _ _ fun u => by simp))
    (PresentedGroup.ext fun z => by rcases z with _ | _ | _ <;> simp)

end Manifold3.CyclicSurgery.Tower
