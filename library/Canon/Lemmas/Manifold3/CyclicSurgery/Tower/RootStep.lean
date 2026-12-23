/-
The tower over a frame in which the product of the strands is trivial.
-/
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.Induction
import Canon.Lemmas.Manifold3.CyclicSurgery.Tower.RootValues
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The tower for a proper power

If the product of the strands is a proper power `rᵏ` the tower is built over a group in which it
is trivial and `r` has order `k`.  The lines are then the points, several over each coset of `r`,
and the gauge only absorbs defects that are invariant under `r`.  The rest of the defect is
absorbed by the values of the first circle: changing them by `X` changes the defect by
`q X + n S X`, where `S` comes from cocycles with integral values and is, up to invariant
functions, the multiplication by an element of the group ring.  So the values may be prescribed on
a family of combinations of points that is independent modulo the image of the combinations with
vanishing sums over the cosets, and this detects a subgroup whose circle has such values.

## Main results

* `Manifold3.CyclicSurgery.Tower.Frame.exists_left_multiplier`.
* `Manifold3.CyclicSurgery.Tower.Frame.exists_step_root`.
* `Manifold3.CyclicSurgery.Tower.Frame.exists_injective_root`.

This file contains lemmas and auxiliary definitions only.
-/

namespace Manifold3.CyclicSurgery.Tower

open Finset MonoidAlgebra

universe u

/-- An additive map that agrees on points with one image vanishes on the combinations that vanish
in the image. -/
theorem map_eq_zero_of_mapDomain {α β M : Type*} [AddCommGroup M] (f : α → β)
    (φ : (α →₀ ℤ) →+ M)
    (hφ : ∀ x y, f x = f y → φ (Finsupp.single x 1) = φ (Finsupp.single y 1)) {c : α →₀ ℤ}
    (hc : Finsupp.mapDomain f c = 0) : φ c = 0 := by
  classical
  let h : β → M := fun b => if hb : ∃ x, f x = b then φ (Finsupp.single hb.choose 1) else 0
  have hh : ∀ x, h (f x) = φ (Finsupp.single x 1) := fun x => by
    have hb : ∃ y, f y = f x := ⟨x, rfl⟩
    rw [show h (f x) = φ (Finsupp.single hb.choose 1) from dif_pos hb]
    exact hφ _ _ hb.choose_spec
  have key : ∀ c, φ c = Finsupp.linearCombination ℤ h (Finsupp.mapDomain f c) := fun c => by
    rw [Finsupp.linearCombination_mapDomain, show h ∘ f = fun x => φ (Finsupp.single x 1) from
      funext hh]
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single a b =>
      rw [Finsupp.linearCombination_single, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [key, hc, map_zero]

/-- Coefficients after a right translation. -/
theorem coeff_mul_single_one {P : Type*} [Group P] (z : MonoidAlgebra ℤ P) (y : P) :
    (z * single y 1).coeff = Finsupp.mapDomain (· * y) z.coeff := by
  induction z using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_mul, Finsupp.mapDomain_add, ha, hb]
  | single a b => simp [single_mul_single, Finsupp.mapDomain_single]

namespace Frame

section Step

variable {D Ip Im N N₀ : Type*} {P V : Type u} [Group D] [Group Ip] [Group Im] [Group P] [Group N]
  [Group N₀] [AddCommGroup V] (F : Frame D Ip Im P)

/-- Cocycles with integral values agree on the surface and take the values of the points on the
first circle. -/
theorem exists_integral_pair (hw : F.word = 1)
    (hZp : ∀ f : ℕ → P → P →₀ ℤ, ∃ d : Ip → P → P →₀ ℤ, IsCocycle F.pp d ∧
      ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
    (hZm : ∀ f : ℕ → P → P →₀ ℤ, ∃ d : Im → P → P →₀ ℤ, IsCocycle F.pm d ∧
      ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j) :
    ∃ (dp : Ip → P → P →₀ ℤ) (dm : Im → P → P →₀ ℤ), IsCocycle F.pp dp ∧ IsCocycle F.pm dm ∧
      (∀ d x, dp (F.ip d) x = dm (F.im d) x) ∧ ∀ x, dp (F.ip (F.e 0)) x = Finsupp.single x 1 := by
  obtain ⟨dp, dm, hdp, hdm, h0, hmid, hend⟩ :=
    F.exists_cocycles hZp hZm (fun _ _ => 0) fun x => Finsupp.single x 1
  have hc : ∀ l ≤ 2 * F.num, ∀ x, dp (F.ip (F.e l)) x = dm (F.im (F.e l)) x := by
    have hlast : ∀ x, dp (F.ip (F.e 0)) x = dm (F.im (F.e (2 * F.num))) x := fun x => by
      rw [hend (fun _ _ _ => rfl) x, h0, hw, inv_one, one_mul]
    intro l hl x
    rcases Nat.eq_zero_or_pos l with rfl | hl0
    · rw [hlast, F.e_num]
    rcases eq_or_lt_of_le hl with rfl | hl'
    · rw [F.e_num, hlast, F.e_num]
    · simpa using hmid l hl0 hl' x
  have hκ : ∀ (v : Multiplicative (P →₀ ℤ)) (n : Multiplicative (P →₀ ℤ)),
      Commute (MonoidHom.id _ v) n := fun v n => Commute.all v n
  set φp := twist hκ (RegularWreathProduct.inl.comp F.pp) (fun _ => rfl) hdp
  set φm := twist hκ (RegularWreathProduct.inl.comp F.pm) (fun _ => rfl) hdm
  obtain ⟨χ, ψ, hχ, hψ, -, -, hag, he⟩ := F.exists_agree
    (κ := MonoidHom.id (Multiplicative (P →₀ ℤ)))
    (q := (1 : Multiplicative (P →₀ ℤ) →* Unit)) hκ (fun n => iff_of_true rfl ⟨n, rfl⟩)
    Function.injective_id (φp := φp) (φm := φm) (twist_right hκ _ _ hdp) (twist_right hκ _ _ hdm)
    (fun d => by
      ext x
      exact (twist_right hκ (RegularWreathProduct.inl.comp F.pp) (fun _ => rfl) hdp _).trans
        ((F.comm d).trans
          (twist_right hκ (RegularWreathProduct.inl.comp F.pm) (fun _ => rfl) hdm _).symm))
    (fun l hl => congrArg₂ (· * ·) 
      (congrArg (fibre (MonoidHom.id (Multiplicative (P →₀ ℤ)))) (funext (hc l hl)))
      (congrArg RegularWreathProduct.inl (F.comm (F.e l))))
  refine ⟨fun g x => ((χ g).left x).toAdd, fun g x => ((ψ g).left x).toAdd,
    fun g h x => by simp [hχ], fun g h x => by simp [hψ],
    fun d x => congrArg Multiplicative.toAdd
      (congrFun (congrArg RegularWreathProduct.left (hag d)) x), fun x => ?_⟩
  refine Eq.trans (congrArg Multiplicative.toAdd
    (congrFun (congrArg RegularWreathProduct.left (he 0 (Nat.zero_le _))) x)) ?_
  change Multiplicative.toAdd
    (((fibre (MonoidHom.id (Multiplicative (P →₀ ℤ))) (dp (F.ip (F.e 0)))) *
      RegularWreathProduct.inl (F.pp (F.ip (F.e 0)))).left x) = _
  simp [congrFun h0 x]

/-- **The defect is a product.**  If the strand sums of cocycles that agree on the surface and
vanish on the first circle are invariant under `r`, those of the pair with the values of the
points are, on combinations with vanishing sums over the cosets of `r`, the multiplication by one
element of the group ring. -/
theorem exists_left_multiplier {r : P} {kr : ℕ} (hkr : 0 < kr) (hr : r ^ kr = 1)
    (hinv : ∀ (dp : Ip → P → P →₀ ℤ) (dm : Im → P → P →₀ ℤ), IsCocycle F.pp dp →
      IsCocycle F.pm dm → (∀ d x, dp (F.ip d) x = dm (F.im d) x) →
      (∀ x, dp (F.ip (F.e 0)) x = 0) → ∀ x,
        strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
            (fun j => dm (F.b j)) F.num (r * x) =
          strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
            (fun j => dm (F.b j)) F.num x)
    {dp : Ip → P → P →₀ ℤ} {dm : Im → P → P →₀ ℤ} (hdp : IsCocycle F.pp dp)
    (hdm : IsCocycle F.pm dm) (hag : ∀ d x, dp (F.ip d) x = dm (F.im d) x)
    (he : ∀ x, dp (F.ip (F.e 0)) x = Finsupp.single x 1) :
    ∃ T₀ : MonoidAlgebra ℤ P, ∀ c : MonoidAlgebra ℤ P,
      Finsupp.mapDomain (fun x => Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers r)) x)
          c.coeff = 0 →
        Finsupp.linearCombination ℤ (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j))
          (fun j => dp (F.a j)) (fun j => dm (F.b j)) F.num) c.coeff = (T₀ * c).coeff := by
  set pa := fun j => F.pp (F.a j)
  set pb := fun j => F.pm (F.b j)
  set s := strandSum pa pb (fun j => dp (F.a j)) (fun j => dm (F.b j)) F.num
  let D : P → MonoidAlgebra ℤ P := fun x => ofCoeff (s x - s (r * x))
  -- Translated pairs differ by one with invariant sums.
  have hD : ∀ y, D y = D 1 * single y 1 := fun y => by
    let ρ : (P →₀ ℤ) →+ (P →₀ ℤ) := Finsupp.mapDomain.addMonoidHom (· * y⁻¹)
    let dp' : Ip → P → P →₀ ℤ := fun g x => ρ (dp g (x * y)) - dp g x
    let dm' : Im → P → P →₀ ℤ := fun g x => ρ (dm g (x * y)) - dm g x
    have hdp' : IsCocycle F.pp dp' := fun g h x => by
      simp only [dp', hdp g h, map_add, mul_assoc]
      abel
    have hdm' : IsCocycle F.pm dm' := fun g h x => by
      simp only [dm', hdm g h, map_add, mul_assoc]
      abel
    have hsum : ∀ n x, strandSum pa pb (fun j => dp' (F.a j)) (fun j => dm' (F.b j)) n x =
        ρ (strandSum pa pb (fun j => dp (F.a j)) (fun j => dm (F.b j)) n (x * y)) -
          strandSum pa pb (fun j => dp (F.a j)) (fun j => dm (F.b j)) n x := fun n => by
      induction n with
      | zero => intro x; simp [strandSum]
      | succ n ih =>
        intro x
        simp only [strandSum, ih, dp', dm', pa, pb, map_add, mul_assoc]
        abel
    have h := hinv dp' dm' hdp' hdm' (fun d x => by simp [dp', dm', hag]) (fun x => by
      simp [dp', ρ, he, Finsupp.mapDomain_single]) 1
    rw [hsum, hsum] at h
    refine coeff_injective ?_
    rw [coeff_mul_single_one]
    show s y - s (r * y) = Finsupp.mapDomain (· * y) (s 1 - s (r * 1))
    have h' : ρ (s y - s (r * y)) = s 1 - s (r * 1) := by
      rw [map_sub, sub_eq_sub_iff_sub_eq_sub]
      simpa only [mul_one, one_mul] using h.symm
    rw [← h']
    show _ = Finsupp.mapDomain (· * y) (Finsupp.mapDomain (· * y⁻¹) _)
    rw [← Finsupp.mapDomain_comp, show ((· * y) ∘ (· * y⁻¹) : P → P) = id from
      funext fun x => inv_mul_cancel_right x y, Finsupp.mapDomain_id]
  -- So the first difference vanishes in the left cosets of `r`.
  have hπ : Finsupp.mapDomain (QuotientGroup.mk : P → P ⧸ Subgroup.zpowers r) (D 1).coeff = 0 := by
    have htel : ∑ i ∈ range kr, D (r ^ i) = 0 := by
      refine coeff_injective ?_
      rw [coeff_sum, coeff_zero]
      simp only [D, ← pow_succ']
      rw [sum_range_sub' (fun i => s (r ^ i)), hr, pow_zero, sub_self]
    have h := congrArg
      (fun z => Finsupp.mapDomain (QuotientGroup.mk : P → P ⧸ Subgroup.zpowers r) z.coeff) htel
    simp only [coeff_sum, coeff_zero, Finsupp.mapDomain_zero] at h
    rw [Finsupp.mapDomain_finsetSum, sum_congr rfl fun i _ => ?_, sum_const, card_range] at h
    · exact (smul_eq_zero.1 h).resolve_left hkr.ne'
    rw [hD, coeff_mul_single_one, ← Finsupp.mapDomain_comp]
    refine Finsupp.mapDomain_congr fun x _ => ?_
    refine (QuotientGroup.eq.2 ?_).symm
    rw [inv_mul_cancel_left]
    exact pow_mem (Subgroup.mem_zpowers r) i
  obtain ⟨T₀, hT₀⟩ : ∃ T₀ : MonoidAlgebra ℤ P, T₀ * (1 - single r 1) = D 1 := by
    let I : AddSubgroup (MonoidAlgebra ℤ P) := (AddMonoidHom.mulRight (1 - single r 1)).range
    have hI : ∀ x (n : ℤ), single x 1 - single (x * r ^ n) 1 ∈ I := fun x n => by
      have hstep : ∀ x, single x 1 - single (x * r) 1 ∈ I := fun x =>
        ⟨single x 1, by simp [mul_sub, single_mul_single]⟩
      induction n using Int.induction_on with
      | zero => simp
      | succ n ih =>
        have h := add_mem ih (hstep (x * r ^ (n : ℤ)))
        rwa [sub_add_sub_cancel, mul_assoc, ← zpow_add_one] at h
      | pred n ih =>
        have h := sub_mem ih (hstep (x * r ^ (-(n : ℤ) - 1)))
        rwa [mul_assoc, ← zpow_add_one, sub_add_cancel, sub_sub_sub_cancel_right] at h
    have hmem : D 1 ∈ I := (QuotientAddGroup.eq_zero_iff _).1
      (map_eq_zero_of_mapDomain (QuotientGroup.mk : P → P ⧸ Subgroup.zpowers r)
        ((QuotientAddGroup.mk' I).comp
          (coeffAddEquiv (R := ℤ) (M := P)).symm.toAddMonoidHom) (fun x y hxy => by
        obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (QuotientGroup.eq.1 hxy)
        obtain rfl : x * r ^ n = y := by rw [hn, mul_inv_cancel_left]
        refine ((QuotientAddGroup.eq_iff_sub_mem (N := I)).2 ?_)
        exact hI x n) hπ)
    obtain ⟨T₀, hT₀⟩ := hmem
    exact ⟨T₀, hT₀⟩
  refine ⟨T₀, fun c hc => sub_eq_zero.1 ?_⟩
  refine map_eq_zero_of_mapDomain _ ((Finsupp.linearCombination ℤ s).toAddMonoidHom -
    coeffAddEquiv.toAddMonoidHom.comp
      ((AddMonoidHom.mulLeft T₀).comp coeffAddEquiv.symm.toAddMonoidHom)) (fun x y hxy => ?_) hc
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1
    (QuotientGroup.rightRel_apply.1 (Quotient.exact hxy))
  obtain rfl : r ^ n * x = y := by rw [hn, inv_mul_cancel_right]
  clear hxy hn
  simp only [AddMonoidHom.sub_apply, LinearMap.toAddMonoidHom_coe,
    Finsupp.linearCombination_single, one_smul, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_mulLeft]
  show s x - (T₀ * single x 1).coeff = s (r ^ n * x) - (T₀ * single (r ^ n * x) 1).coeff
  have hstep : ∀ x, s x - (T₀ * single x 1).coeff =
      s (r * x) - (T₀ * single (r * x) 1).coeff := fun x => by
    have h := congrArg coeff (hD x)
    rw [← hT₀, mul_assoc, sub_mul, one_mul, single_mul_single, mul_one, mul_sub, coeff_sub] at h
    rw [sub_eq_sub_iff_sub_eq_sub]
    exact h
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [ih, hstep, ← mul_assoc, ← zpow_one_add, add_comm]
  | pred n ih =>
    rw [ih, hstep (r ^ (-(n : ℤ) - 1) * x), ← mul_assoc, ← zpow_one_add,
      add_sub_cancel]

variable {κ : Multiplicative V →* N} (hκ : ∀ v n, Commute (κ v) n) {q : N →* N₀}
  (hker : ∀ n, q n = 1 ↔ n ∈ κ.range)

include hκ hker in
/-- **One step over a root.** -/
theorem exists_step_root [Module ℚ V] (hκinj : Function.Injective κ) (hw : F.word = 1) (r : P)
    (hZp : ∀ f : ℕ → P → P →₀ ℤ, ∃ d : Ip → P → P →₀ ℤ, IsCocycle F.pp d ∧
      ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
    (hZm : ∀ f : ℕ → P → P →₀ ℤ, ∃ d : Im → P → P →₀ ℤ, IsCocycle F.pm d ∧
      ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j)
    (hLp : ∀ f : ℕ → P → V, ∃ d : Ip → P → V, IsCocycle F.pp d ∧
      ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j)
    (hLm : ∀ f : ℕ → P → V, ∃ d : Im → P → V, IsCocycle F.pm d ∧
      ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j)
    (hgauge : ∀ σ : P → V, (∀ x, σ (r⁻¹ * x) = σ x) →
      ∃ δ : Ip → P → V, IsCocycle F.pp δ ∧ (∀ d x, δ (F.ip d) x = 0) ∧ ∀ x, F.orbitSum
        (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
          (fun _ _ => 0) F.num) x = σ x)
    {kr : ℕ} (hkr : 0 < kr) (hr : r ^ kr = 1)
    (hinv : ∀ (dp : Ip → P → P →₀ ℤ) (dm : Im → P → P →₀ ℤ), IsCocycle F.pp dp →
      IsCocycle F.pm dm → (∀ d x, dp (F.ip d) x = dm (F.im d) x) →
      (∀ x, dp (F.ip (F.e 0)) x = 0) → ∀ x,
        strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
            (fun j => dm (F.b j)) F.num (r * x) =
          strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
            (fun j => dm (F.b j)) F.num x)
    {k : ℤ} {J : Type*} (g : J → MonoidAlgebra ℤ P)
    (hindep : ∀ (T₀ : MonoidAlgebra ℤ P) (a : J →₀ ℤ) (c : MonoidAlgebra ℤ P),
      Finsupp.mapDomain (fun x => Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers r)) x)
          c.coeff = 0 →
        k • c + F.dist • (T₀ * c) = Finsupp.linearCombination ℤ g a → a = 0 ∧ c = 0)
    {φp : Ip →* N ≀ᵣ P} {φm : Im →* N ≀ᵣ P} (hφp : ∀ g, (φp g).right = F.pp g)
    (hφm : ∀ g, (φm g).right = F.pm g)
    (hmod : ∀ d, mapBase q (φp (F.ip d)) = mapBase q (φm (F.im d)))
    (hrel : mapBase q (F.relator φp φm k) = 1) (t : J → V) :
    ∃ (ψp : Ip →* N ≀ᵣ P) (ψm : Im →* N ≀ᵣ P), (∀ g, (ψp g).right = F.pp g) ∧
      (∀ g, (ψm g).right = F.pm g) ∧ (mapBase q).comp ψp = (mapBase q).comp φp ∧
      (mapBase q).comp ψm = (mapBase q).comp φm ∧
      (∀ d, ψp (F.ip d) = ψm (F.im d)) ∧ F.relator ψp ψm k = 1 ∧
      ((∀ l ≤ 2 * F.num, φp (F.ip (F.e l)) = φm (F.im (F.e l))) →
        ∃ X : P → V, (∀ i, Finsupp.linearCombination ℤ X (g i).coeff = t i) ∧
          ψp (F.ip (F.e 0)) = fibre κ X * φp (F.ip (F.e 0))) := by
  obtain ⟨φp₀, φm₁, hp₀, hm₁, hep₀, hem₁, hc₁, hv₀⟩ :=
    F.exists_agree_circles hκ hker hκinj hLp hLm hφp hφm hmod hrel (v := fun _ => 0) fun _ => rfl
  obtain ⟨φp₁, φm₂, hp₁, hm₂, hep, hem₂, hag, he₁⟩ :=
    F.exists_agree hκ hker hκinj hp₀ hm₁ (fun d => by
      rw [← MonoidHom.comp_apply, hep₀, ← MonoidHom.comp_apply (mapBase q) φm₁, hem₁]
      exact hmod d) hc₁
  have hep₁ := hep.trans hep₀
  have hv₁ := fun hall => (he₁ 0 (Nat.zero_le _)).trans (hv₀ hall)
  obtain ⟨σ, hσ⟩ : ∃ σ, F.relator φp₁ φm₂ k = fibre κ σ := by
    obtain ⟨σ, hσ⟩ := exists_fibre_mul hker (x := F.relator φp₁ φm₂ k) (y := 1) (by
      rw [← F.relator_comp, hep₁, hem₂, hem₁, F.relator_comp, hrel, map_one])
    exact ⟨σ, by rwa [mul_one] at hσ⟩
  -- The change of the defect by the values of the first circle.
  obtain ⟨dp, dm, hdp, hdm, hd, hd0⟩ := F.exists_integral_pair hw hZp hZm
  set s := strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
    (fun j => dm (F.b j)) F.num
  obtain ⟨T₀, hT₀⟩ := F.exists_left_multiplier hkr hr hinv hdp hdm hd hd0
  obtain ⟨X, hXS, hX⟩ := exists_values_root
    (fun x => Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers r)) x) (q := k)
    (fun x => F.dist • s x) (fun i => (g i).coeff) (fun a c hc hrel' => by
      have hlc : ∀ c : P →₀ ℤ, Finsupp.linearCombination ℤ (fun x => F.dist • s x) c =
          F.dist • Finsupp.linearCombination ℤ s c := fun c => by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, smul_sum]
        exact sum_congr rfl fun x _ => smul_comm _ _ _
      have hga : (Finsupp.linearCombination ℤ g a).coeff =
          Finsupp.linearCombination ℤ (fun i => (g i).coeff) a := by
        simp only [Finsupp.linearCombination_apply, Finsupp.sum, coeff_sum, coeff_smul]
      obtain ⟨ha, hc0⟩ := hindep T₀ a (ofCoeff c) hc (coeff_injective (by
        rw [coeff_add, coeff_smul, coeff_smul, hga, ← hT₀ (ofCoeff c) hc, ← hrel', hlc]))
      exact ⟨ha, congrArg coeff hc0⟩) t σ
  set L := Finsupp.linearCombination ℤ X
  have hdp' : IsCocycle F.pp fun g x => L (dp g x) := fun g h x => by simp [hdp g h x]
  have hdm' : IsCocycle F.pm fun g x => L (dm g x) := fun g h x => by simp [hdm g h x]
  set φp₂ := twist hκ φp₁ hp₁ hdp'
  set φm₃ := twist hκ φm₂ hm₂ hdm'
  have hp₂ : ∀ g, (φp₂ g).right = F.pp g := twist_right hκ _ _ hdp'
  have hm₃ : ∀ g, (φm₃ g).right = F.pm g := twist_right hκ _ _ hdm'
  have hLs : ∀ n x, strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j))
      (fun j x => L (dp (F.a j) x)) (fun j x => L (dm (F.b j) x)) n x =
      L (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
        (fun j => dm (F.b j)) n x) := fun n => by
    induction n with
    | zero => intro x; simp [strandSum]
    | succ n ih => intro x; simp [strandSum, ih]
  have hE : ∀ (f : P → V) (φ : Ip →* N ≀ᵣ P), (∀ g, (φ g).right = F.pp g) →
      (fibre κ f * φ (F.ip (F.e 0))) ^ k =
        fibre κ (fun x => k • f x) * φ (F.ip (F.e 0)) ^ k := fun f φ hφ => by
    rw [(commute_fibre hκ ((hφ _).trans (F.map_e 0 (Nat.zero_le _))) f).mul_zpow]
    congr 1
    let Fh : Multiplicative (P → V) →* N ≀ᵣ P :=
      MonoidHom.mk' (fun g => fibre κ g.toAdd) fun g h => fibre_add κ g.toAdd h.toAdd
    show Fh (Multiplicative.ofAdd f) ^ k = _
    rw [← map_zpow, ← ofAdd_zsmul]
    rfl
  obtain ⟨δ, hδ, hδ0, hδσ⟩ := hgauge
    (fun x => -(k • X x + L (F.dist • s x) + σ x)) fun x => by
      rw [neg_inj]
      exact hX _ _ (Quotient.sound (QuotientGroup.rightRel_apply.2
        (by simp)))
  refine ⟨twist hκ φp₂ hp₂ hδ, φm₃, twist_right hκ _ _ _, hm₃, ?_, ?_, fun d => ?_, ?_,
    fun hall => ⟨X, hXS, ?_⟩⟩
  · rw [mapBase_twist hκ hker, mapBase_twist hκ hker, hep₁]
  · rw [mapBase_twist hκ hker, hem₂, hem₁]
  · rw [twist_apply, show δ (F.ip d) = fun _ => 0 from funext (hδ0 d), fibre_zero, one_mul]
    simp only [φp₂, φm₃, twist_apply, hag d, hd d]
  · set B₀ := strandWord (fun j => φp₁ (F.a j)) (fun j => φm₂ (F.b j)) F.num
    set E₀ := φp₁ (F.ip (F.e 0))
    have hB₀ : B₀.right = 1 := (F.right_relator hp₁ hm₂ k).1.trans hw
    have hpow : ∀ (f : P → V) (Y : N ≀ᵣ P), Y.right = 1 →
        (fibre κ f * Y) ^ F.dist = fibre κ (fun x => F.dist • f x) * Y ^ F.dist := fun f Y hY => by
      rw [fibre_mul_pow hκ f]
      congr 2
      funext x
      simp [hY]
    have h₂ : strandWord (fun j => φp₂ (F.a j)) (fun j => φm₃ (F.b j)) F.num =
        fibre κ (fun x => L (s x)) * B₀ := by
      simp only [φp₂, φm₃, twist_apply, strandWord_fibre_mul hκ, hp₁, hm₂]
      congr 2
      exact funext (hLs _)
    have h₃ : strandWord (fun j => twist hκ φp₂ hp₂ hδ (F.a j)) (fun j => φm₃ (F.b j)) F.num =
        fibre κ (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
          (fun _ _ => 0) F.num) * (fibre κ (fun x => L (s x)) * B₀) := by
      have hword := strandWord_fibre_mul hκ (fun j => φp₂ (F.a j)) (fun j => φm₃ (F.b j))
        (fun j => δ (F.a j)) (fun _ _ => 0) F.num
      simp only [fibre_zero, one_mul, hp₂, hm₃] at hword
      simp only [twist_apply]
      rw [hword, h₂]
    have h₄ : twist hκ φp₂ hp₂ hδ (F.ip (F.e 0)) = fibre κ X * E₀ := by
      rw [twist_apply, show δ (F.ip (F.e 0)) = fun _ => 0 from funext (hδ0 _), fibre_zero,
        one_mul]
      show fibre κ _ * E₀ = _
      congr 2
      funext x
      simp [L, hd0]
    rw [relator, h₃, h₄, ← mul_assoc, ← fibre_add, hpow _ _ hB₀, hE X φp₁ hp₁, mul_assoc,
      ← mul_assoc (B₀ ^ F.dist), (commute_fibre hκ (by
        rw [← RegularWreathProduct.rightHom_eq_right, map_pow,
          RegularWreathProduct.rightHom_eq_right, hB₀, one_pow]) _).symm.eq, mul_assoc,
      ← mul_assoc, ← fibre_add, show B₀ ^ F.dist * E₀ ^ k = fibre κ σ from hσ, ← fibre_add,
      ← fibre_zero κ]
    congr 1
    funext x
    have h := hδσ x
    rw [orbitSum, hw] at h
    simp only [one_pow, inv_one, one_mul, sum_const, card_range] at h
    rw [nsmul_add, h, map_nsmul]
    abel
  · simp only [twist_apply, φp₂, show δ (F.ip (F.e 0)) = fun _ => 0 from funext (hδ0 _),
      fibre_zero, one_mul, hv₁ hall]
    congr 2
    funext x
    simp [L, hd0]

end Step

variable {D : Type*} {Ip Im P : Type u} [Group D] [Group Ip] [Group Im] [Group P]
  (F : Frame D Ip Im P)

/-- **A side injects over a root.**  When the product of the strands is trivial in `P` and the
gauge absorbs the defects invariant under `r`, homomorphisms into the tower are injective on a
group of the first side with free kernel, normally generated by one circle, whose values are
independent combinations of the points. -/
theorem exists_injective_root (hw : F.word = 1) (r : P)
    (hp : HasSections F.pp fun j : Fin F.num => F.ip (F.e (2 * j)))
    (hm : HasSections F.pm fun j : Fin F.num => F.im (F.e (2 * j + 1)))
    (hgauge : ∀ (V : Type u) [AddCommGroup V] [Module ℚ V] (σ : P → V),
      (∀ x, σ (r⁻¹ * x) = σ x) → ∃ δ : Ip → P → V, IsCocycle F.pp δ ∧
        (∀ d x, δ (F.ip d) x = 0) ∧ ∀ x, F.orbitSum
          (strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => δ (F.a j))
            (fun _ _ => 0) F.num) x = σ x)
    {kr : ℕ} (hkr : 0 < kr) (hr : r ^ kr = 1)
    (hinv : ∀ (dp : Ip → P → P →₀ ℤ) (dm : Im → P → P →₀ ℤ), IsCocycle F.pp dp →
      IsCocycle F.pm dm → (∀ d x, dp (F.ip d) x = dm (F.im d) x) →
      (∀ x, dp (F.ip (F.e 0)) x = 0) → ∀ x,
        strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
            (fun j => dm (F.b j)) F.num (r * x) =
          strandSum (fun j => F.pp (F.a j)) (fun j => F.pm (F.b j)) (fun j => dp (F.a j))
            (fun j => dm (F.b j)) F.num x)
    {k : ℤ} {R : Type*} [Group R] (ι : R →* P) {B : Type*} [Group B] (h : B →* Ip) (c : B)
    (g : MonoidAlgebra ℤ P)
    (hval : ∀ ψ : Ip →* Level P 1 ≀ᵣ P, (∀ y, (ψ y).right = F.pp y) →
      ∀ X : P → FreeAlgebra.gradedPart ℚ P 1, (∀ j < F.num, ψ (F.ip (F.e (2 * j))) =
          fibre (levelKappa 0) fun x => X ((F.prod j)⁻¹ * x)) →
        ψ (h c) = fibre (levelKappa 0) fun x =>
          Finsupp.linearCombination ℤ X (g * single x 1).coeff)
    (hmem : ∀ b, F.pp (h b) ∈ ι.range) (hfree : IsFreeGroup (F.pp.comp h).ker)
    (hker : (F.pp.comp h).ker ≤ Subgroup.normalClosure {c})
    (hindep : ∀ (T₀ : MonoidAlgebra ℤ P) (a : MonoidAlgebra ℤ R) (c : MonoidAlgebra ℤ P),
      Finsupp.mapDomain (fun x => Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers r)) x)
          c.coeff = 0 →
        k • c + F.dist • (T₀ * c) = g * mapDomainRingHom ℤ ι a → a = 0 ∧ c = 0) :
    ∃ (W : Type u) (_ : Group W) (ψp : Ip →* W) (ψm : Im →* W),
      (∀ d, ψp (F.ip d) = ψm (F.im d)) ∧ F.relator ψp ψm k = 1 ∧
      Function.Injective (ψp.comp h) := by
  have hfam : ∀ (T₀ : MonoidAlgebra ℤ P) (a : R →₀ ℤ) (c : MonoidAlgebra ℤ P),
      Finsupp.mapDomain (fun x => Quotient.mk (QuotientGroup.rightRel (Subgroup.zpowers r)) x)
          c.coeff = 0 →
        k • c + F.dist • (T₀ * c) =
          Finsupp.linearCombination ℤ (fun i => g * single (ι i) 1) a → a = 0 ∧ c = 0 :=
    fun T₀ a c hc hrel => by
    have key : ∀ a : R →₀ ℤ, Finsupp.linearCombination ℤ (fun i => g * single (ι i) 1) a =
        g * mapDomainRingHom ℤ ι (ofCoeff a) := fun a => by
      induction a using Finsupp.induction_linear with
      | zero => simp
      | add a b ha hb => rw [map_add, ha, hb, ← mul_add, ← map_add, ← ofCoeff_add]
      | single a b =>
        simp [← mul_smul_comm, smul_single]
    obtain ⟨ha, hc0⟩ := hindep T₀ (ofCoeff a) c hc (hrel.trans (key a))
    exact ⟨congrArg coeff ha, hc0⟩
  have hLp : ∀ (V : Type u) [AddCommGroup V] (f : ℕ → P → V), ∃ d : Ip → P → V,
      IsCocycle F.pp d ∧ ∀ j < F.num, d (F.ip (F.e (2 * j))) = f j := fun V _ f => by
    obtain ⟨d, hd, hde⟩ := hp.exists_cocycle
      (fun j => F.map_e _ (by have := j.2; omega)) fun j => f j
    exact ⟨d, hd, fun j hj => hde ⟨j, hj⟩⟩
  have hLm : ∀ (V : Type u) [AddCommGroup V] (f : ℕ → P → V), ∃ d : Im → P → V,
      IsCocycle F.pm d ∧ ∀ j < F.num, d (F.im (F.e (2 * j + 1))) = f j := fun V _ f => by
    obtain ⟨d, hd, hde⟩ := hm.exists_cocycle
      (fun j => F.map_e_minus (by have := j.2; omega)) fun j => f j
    exact ⟨d, hd, fun j hj => hde ⟨j, hj⟩⟩
  let Glued (n : ℕ) : Type u := {ψ : (Ip →* Level P n ≀ᵣ P) × (Im →* Level P n ≀ᵣ P) //
    (∀ g, (ψ.1 g).right = F.pp g) ∧ (∀ g, (ψ.2 g).right = F.pm g) ∧
      (∀ d, ψ.1 (F.ip d) = ψ.2 (F.im d)) ∧ F.relator ψ.1 ψ.2 k = 1}
  -- The first level: the combinations of the family are the variables.
  obtain ⟨ψp, ψm, h1, h2, -, -, h5, h6, h7⟩ := F.exists_step_root (levelKappa_commute (Λ := P) 0)
    (levelMap_eq_one_iff 0) (levelKappa_injective 0) hw r (hLp _) (hLm _) (hLp _) (hLm _) (hgauge _)
    hkr hr hinv _ hfam (φp := RegularWreathProduct.inl.comp F.pp)
    (φm := RegularWreathProduct.inl.comp F.pm) (fun _ => rfl) (fun _ => rfl)
    (fun d => by simp [F.comm])
    (by
      rw [F.relator_comp, relator, F.map_e 0 (Nat.zero_le _), one_zpow, mul_one, F.word_pow,
        map_one, map_one])
    (fun i => variableOne P (ι i))
  obtain ⟨X, hX, hX0⟩ := h7 fun l hl => by simp [F.comm]
  have hvalp : ∀ j < F.num, ψp (F.ip (F.e (2 * j))) =
      fibre (levelKappa 0) fun x => X ((F.prod j)⁻¹ * x) := fun j => by
    induction j with
    | zero =>
      intro _
      rw [Nat.mul_zero, hX0]
      simp [F.map_e 0 (Nat.zero_le _), prod, strandWord]
    | succ j ih =>
      intro hj
      have e1 := map_conj_eq_fibre (levelKappa_commute 0) ψp h1 (F.a j) (ih (by omega))
      rw [F.conj_plus j (by omega), h5] at e1
      have e2 := map_conj_eq_fibre (levelKappa_commute 0) ψm h2 (F.b j) e1
      rw [F.conj_minus j (by omega), ← h5] at e2
      rw [show 2 * (j + 1) = 2 * j + 2 from rfl, e2]
      simp [prod_succ, mul_assoc]
  obtain ⟨seq, hzero, hsucc⟩ := exists_seq (α := fun n => Glued (n + 1))
    ⟨(ψp, ψm), h1, h2, h5, h6⟩
    (R := fun n x y => (mapBase (levelMap (n + 1).le_succ)).comp y.1.1 = x.1.1 ∧
      (mapBase (levelMap (n + 1).le_succ)).comp y.1.2 = x.1.2) fun n x => by
      obtain ⟨χp, hχp⟩ := hp.exists_lift_level x.1.1 x.2.1
      obtain ⟨χm, hχm⟩ := hm.exists_lift_level x.1.2 x.2.2.1
      obtain ⟨θp, θm, g1, g2, g3, g4, g5, g6, -⟩ := F.exists_step_root
        (levelKappa_commute (Λ := P) (n + 1)) (levelMap_eq_one_iff _) (levelKappa_injective _) hw
        r (hLp _) (hLm _) (hLp _) (hLm _) (hgauge _) hkr hr hinv _ hfam (φp := χp) (φm := χm)
        (fun g => by rw [← x.2.1 g, ← hχp, MonoidHom.comp_apply, mapBase_right])
        (fun g => by rw [← x.2.2.1 g, ← hχm, MonoidHom.comp_apply, mapBase_right])
        (fun d => by
          rw [← MonoidHom.comp_apply, hχp, ← MonoidHom.comp_apply _ χm, hχm, x.2.2.2.1])
        (by rw [← F.relator_comp, hχp, hχm, x.2.2.2.2]) (fun _ => 0)
      exact ⟨⟨(θp, θm), g1, g2, g5, g6⟩, g3.trans hχp, g4.trans hχm⟩
  have hcompat : ∀ n, (mapBase (levelMap (Nat.succ_pos n))).comp (seq n).1.1 = (seq 0).1.1 ∧
      (mapBase (levelMap (Nat.succ_pos n))).comp (seq n).1.2 = (seq 0).1.2 := fun n => by
    induction n with
    | zero => constructor <;> ext g : 1 <;> ext x <;> simp [levelMap_self]
    | succ n ih =>
      exact ⟨(mapBase_levelMap_comp (Nat.succ_pos n) (n + 1).le_succ (seq (n + 1)).1.1).symm.trans
          ((congrArg _ (hsucc n).1).trans ih.1),
        (mapBase_levelMap_comp (Nat.succ_pos n) (n + 1).le_succ (seq (n + 1)).1.2).symm.trans
          ((congrArg _ (hsucc n).2).trans ih.2)⟩
  refine ⟨∀ n, Level P (n + 1) ≀ᵣ P, inferInstance, MonoidHom.pi fun n => (seq n).1.1,
    MonoidHom.pi fun n => (seq n).1.2, fun d => funext fun n => (seq n).2.2.2.1 d,
    funext fun n => ?_, ?_⟩
  · exact (F.relator_comp (Pi.evalMonoidHom (fun n => Level P (n + 1) ≀ᵣ P) n)
      (MonoidHom.pi fun n => (seq n).1.1) (MonoidHom.pi fun n => (seq n).1.2) k).symm.trans
      (seq n).2.2.2.2
  · have hc : ψp (h c) = _ := hval ψp h1 X hvalp
    have hc1 : F.pp (h c) = 1 := by rw [← h1, hc]; rfl
    refine (injective_iff_map_eq_one _).2 fun b hb => ?_
    refine injective_of_levels (F.pp.comp h) (fun _ : Unit => c) (by simpa using hker)
      (fun _ => hc1) (fun n => (seq n).1.1.comp h) (fun n y => (seq n).2.1 _)
      (fun n => by rw [← MonoidHom.comp_assoc, (hcompat n).1])
      (fun x _ => x⁻¹) (fun y _ => ?_)
      (fun y y' _ _ he => ⟨inv_injective he, rfl⟩) fun n => congrFun hb n
    obtain ⟨i, hi⟩ := hmem y⁻¹
    rw [map_inv, map_inv] at hi
    show ((seq 0).1.1 _).left 1 = _
    rw [hzero, map_mul h, map_mul h, map_inv h,
      map_conj_eq_fibre (levelKappa_commute 0) ψp h1 (h y) hc]
    simp only [fibre_left, mul_one, ← hi, hX i]
    rw [hi]
    rfl

end Frame

end Manifold3.CyclicSurgery.Tower
