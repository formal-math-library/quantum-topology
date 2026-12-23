import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreSimplyConnected
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspLattice
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndLoop

/-!
# Cochains of the ends

An enlarged horoball is moved only by its lattice to one within `2 r` of it, so cells that meet in
a strip see one translate of one strip, and cochains of the strips that the lattices preserve
extend by zero to equivariant cochains. A function on indices with prescribed increments along
the lattice exists when the increments commute.

## Main results

* `Canon.IsCoreCover.exists_eq_lattice_mul_of_frameHeight`
* `Canon.IsCoreCover.exists_extendEnd`
* `Canon.IsCuspData.exists_latticePrimitive`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3 CoreCover

variable {ι V : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h : ι → ℝ} {c : V → UpperHalfSpace3} {r : ℝ} {m l : ι → Γ} {τ : ι → ℂ}

namespace CoreCover

/-- The cells of the indices have a common point in the strip below the horoball `i`. -/
def EndMeets (g : ι → SL(2, ℂ)) (h : ι → ℝ) (c : V → UpperHalfSpace3) (r : ℝ) (i : ι) {n : ℕ}
    (s : Fin (n + 1) → Γ × V) : Prop :=
  ((⋂ j, cell g h c r (s j)) ∩ endStrip g h r i).Nonempty

/-- Tuples that meet in a strip meet. -/
theorem EndMeets.meets {i : ι} {n : ℕ} {s : Fin (n + 1) → Γ × V} (hs : EndMeets g h c r i s) :
    Meets g h c r s :=
  hs.mono inter_subset_left

/-- A tuple obtained by leaving out entries of a tuple that meets in a strip meets there. -/
theorem EndMeets.comp {i : ι} {n k : ℕ} {s : Fin (n + 1) → Γ × V} (hs : EndMeets g h c r i s)
    (f : Fin (k + 1) → Fin (n + 1)) : EndMeets g h c r i (s ∘ f) :=
  hs.mono (inter_subset_inter_left _ fun _ hp => mem_iInter.2 fun j => mem_iInter.1 hp (f j))

end CoreCover

/-- An enlarged horoball has a point of the horoball within `r` of each of its points. -/
theorem CoreCover.exists_dist_le_of_frameHeight (hr : 0 ≤ r) {i : ι} (hi : 0 < h i) {γ : Γ}
    {p : UpperHalfSpace3} (hp : h i * Real.exp (-r) ≤ ((g i)⁻¹ • γ • p).height) :
    ∃ p', dist p p' ≤ r ∧ h i ≤ ((g i)⁻¹ • γ • p').height := by
  rcases le_or_gt (h i) ((g i)⁻¹ • γ • p).height with hle | hlt
  · exact ⟨p, by simpa using hr, hle⟩
  · refine ⟨γ⁻¹ • g i • atHeight ((g i)⁻¹ • γ • p) (h i) hi, ?_, ?_⟩
    · rw [← dist_isometry_smul γ, smul_inv_smul, ← dist_smul (g i)⁻¹, inv_smul_smul]
      exact dist_atHeight_le_of_mem hi hp hlt.le
    · rw [smul_inv_smul, inv_smul_smul]
      exact le_rfl

namespace IsCuspData

variable (hD : IsCuspData Γ g h m l τ)
include hD

/-- The lattice of a cusp is free of rank two. -/
theorem lattice_injective (i : ι) {a b a' b' : ℤ} (hab : m i ^ a * l i ^ b = m i ^ a' * l i ^ b') :
    a = a' ∧ b = b' := by
  have h' := congrArg (fun γ : Γ => ((g i)⁻¹ • γ • g i • (default : UpperHalfSpace3)).base) hab
  simp only [hD.lattice_smul, inv_smul_smul, translationMatrix_smul_base, add_right_inj] at h'
  have him := congrArg Complex.im h'
  simp [Complex.add_im, Complex.mul_im] at him
  have hb : b = b' := by
    rcases him with him | him
    · exact him
    · exact absurd him (hD.tau_im_ne_zero i)
  subst hb
  refine ⟨?_, rfl⟩
  simpa using h'

/-- A tuple meeting in the strip is carried to one by the lattice. -/
theorem endMeets_translate_iff (i : ι) (a b : ℤ) {n : ℕ} (s : Fin (n + 1) → Γ × V) :
    EndMeets g h c r i (translate (m i ^ a * l i ^ b) s) ↔ EndMeets g h c r i s := by
  refine ⟨fun ⟨p, hp, hps⟩ => ⟨(m i ^ a * l i ^ b)⁻¹ • p, mem_iInter.2 fun j => ?_, ?_⟩,
    fun ⟨p, hp, hps⟩ => ⟨(m i ^ a * l i ^ b) • p, mem_iInter.2 fun j => ?_, ?_⟩⟩
  · refine (CoreCover.smul_mem_cell_iff (m i ^ a * l i ^ b) (s j)).1 ?_
    rw [smul_inv_smul]
    exact mem_iInter.1 hp j
  · refine (hD.lattice_smul_mem_endStrip_iff i a b).1 ?_
    rwa [smul_inv_smul]
  · exact (CoreCover.smul_mem_cell_iff _ _).2 (mem_iInter.1 hp j)
  · exact (hD.lattice_smul_mem_endStrip_iff i a b).2 hps

/-- Increments along the meridian and the longitude that commute are those of a function on the
indices. -/
theorem exists_latticePrimitive (i : ι) (φ ψ : Γ × V → Sl2)
    (hφψ : ∀ x : Γ × V, φ (l i * x.1, x.2) + Sl2.adjoint (m i).1 (ψ x) =
      ψ (m i * x.1, x.2) + Sl2.adjoint (l i).1 (φ x)) :
    ∃ f : Γ × V → Sl2, ∀ x : Γ × V,
      f (m i * x.1, x.2) = Sl2.adjoint (m i).1 (f x) + φ x ∧
      f (l i * x.1, x.2) = Sl2.adjoint (l i).1 (f x) + ψ x := by
  classical
  let act : Γ → (Γ × V → Sl2) → Equiv.Perm ((Γ × V) × Sl2) := fun γ a =>
    { toFun := fun z => ((γ * z.1.1, z.1.2), Sl2.adjoint γ.1 z.2 + a z.1)
      invFun := fun z =>
        ((γ⁻¹ * z.1.1, z.1.2), Sl2.adjoint γ.1⁻¹ (z.2 - a (γ⁻¹ * z.1.1, z.1.2)))
      left_inv := fun z => Prod.ext (Prod.ext (inv_mul_cancel_left _ _) rfl) (by
        simp [← Sl2.adjoint_mul, Sl2.adjoint_one])
      right_inv := fun z => Prod.ext (Prod.ext (mul_inv_cancel_left _ _) rfl) (by
        simp [← Sl2.adjoint_mul, Sl2.adjoint_one]) }
  set A := act (m i) φ
  set B := act (l i) ψ
  have hcomm : Commute A B := by
    refine Equiv.ext fun z => Prod.ext (Prod.ext ?_ rfl) ?_
    · show m i * (l i * z.1.1) = l i * (m i * z.1.1)
      rw [← mul_assoc, ← mul_assoc, hD.meridian_mul_longitude i]
    · show Sl2.adjoint (m i).1 (Sl2.adjoint (l i).1 z.2 + ψ z.1) + φ (l i * z.1.1, z.1.2) =
        Sl2.adjoint (l i).1 (Sl2.adjoint (m i).1 z.2 + φ z.1) + ψ (m i * z.1.1, z.1.2)
      rw [map_add, map_add, ← Sl2.adjoint_mul, ← Sl2.adjoint_mul, ← Subgroup.coe_mul,
        ← Subgroup.coe_mul, hD.meridian_mul_longitude i, add_assoc,
        add_comm (Sl2.adjoint (m i).1 (ψ z.1)), hφψ z.1, add_comm (ψ (m i * z.1.1, z.1.2)),
        add_assoc]
  have hfst : ∀ (a b : ℤ) (z : (Γ × V) × Sl2),
      ((A ^ a * B ^ b) z).1 = (m i ^ a * l i ^ b * z.1.1, z.1.2) := by
    have hz : ∀ (γ : Γ) (e : Γ × V → Sl2) (a : ℤ) (z : (Γ × V) × Sl2),
        ((act γ e ^ a) z).1 = (γ ^ a * z.1.1, z.1.2) := by
      intro γ e a
      induction a using Int.induction_on with
      | zero => simp
      | succ n ih =>
        intro z
        rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one, mul_assoc]
        rfl
      | pred n ih =>
        intro z
        rw [zpow_sub_one, Equiv.Perm.mul_apply, ih, zpow_sub_one, mul_assoc]
        rfl
    intro a b z
    rw [Equiv.Perm.mul_apply, hz, hz, mul_assoc]
  have hlat : ∀ a b a' b' : ℤ, m i ^ a * l i ^ b * (m i ^ a' * l i ^ b') =
      m i ^ (a + a') * l i ^ (b + b') := fun a b a' b' => by
    rw [mul_assoc, ← mul_assoc (l i ^ b),
      ((show Commute (l i) (m i) from (hD.meridian_mul_longitude i).symm).zpow_zpow b a').eq,
      mul_assoc, ← zpow_add, ← mul_assoc, ← zpow_add]
  -- a representative in each orbit of the lattice
  let R : Setoid (Γ × V) :=
    { r := fun x y => x.2 = y.2 ∧ ∃ a b : ℤ, y.1 = m i ^ a * l i ^ b * x.1
      iseqv :=
        { refl := fun x => ⟨rfl, 0, 0, by simp⟩
          symm := fun {x y} ⟨h2, a, b, hab⟩ => ⟨h2.symm, -a, -b, by
            rw [hab, ← mul_assoc, hlat]
            simp⟩
          trans := fun {x y z} ⟨h2, a, b, hab⟩ ⟨h2', a', b', hab'⟩ =>
            ⟨h2.trans h2', a' + a, b' + b, by rw [hab', hab, ← mul_assoc, hlat]⟩ } }
  let rep : Γ × V → Γ × V := fun x => (Quotient.mk R x).out
  have hrep : ∀ x, R.r (rep x) x := fun x => Quotient.mk_out (s := R) x
  choose h2 a b hab using hrep
  have hkey : ∀ (x : Γ × V) (a' b' : ℤ),
      ((A ^ (a' + a x) * B ^ (b' + b x)) (rep x, 0)) =
        ((A ^ a (m i ^ a' * l i ^ b' * x.1, x.2) * B ^ b (m i ^ a' * l i ^ b' * x.1, x.2))
          (rep (m i ^ a' * l i ^ b' * x.1, x.2), 0)) := by
    intro x a' b'
    have hr : rep (m i ^ a' * l i ^ b' * x.1, x.2) = rep x :=
      congrArg Quotient.out (Quotient.sound (s := R) ⟨rfl, -a', -b', by
        show x.1 = _
        rw [← mul_assoc, hlat]
        simp⟩)
    have h1 := hab (m i ^ a' * l i ^ b' * x.1, x.2)
    conv_lhs at h1 => rw [hab x, ← mul_assoc, hlat]
    rw [hr] at h1 ⊢
    obtain ⟨ha, hb⟩ := hD.lattice_injective i (mul_right_cancel h1)
    rw [ha, hb]
  refine ⟨fun x => ((A ^ a x * B ^ b x) (rep x, 0)).2, fun x => ?_⟩
  have hx : (m i ^ a x * l i ^ b x * (rep x).1, (rep x).2) = x :=
    Prod.ext (hab x).symm (h2 x)
  constructor
  · have h := hkey x 1 0
    simp only [zpow_one, zpow_zero, mul_one, zero_add] at h
    simp only
    rw [← h, zpow_add, zpow_one, mul_assoc, Equiv.Perm.mul_apply]
    show Sl2.adjoint (m i).1 _ + φ _ = _
    rw [hfst, hx]
  · have h := hkey x 0 1
    simp only [zpow_one, zpow_zero, one_mul, zero_add] at h
    simp only
    rw [← h, zpow_add, zpow_one, ← mul_assoc, (hcomm.zpow_left (a x)).eq, mul_assoc,
      Equiv.Perm.mul_apply]
    show Sl2.adjoint (l i).1 _ + ψ _ = _
    rw [hfst, hx]

end IsCuspData

namespace IsCoreCover

variable (hC : IsCoreCover Γ g h c r) (hD : IsCuspData Γ g h m l τ)
include hC hD

/-- Enlarged horoballs with points within `2 r` of one another differ by the lattice. -/
theorem exists_eq_lattice_mul_of_frameHeight {i j : ι} {γ δ : Γ} {p q : UpperHalfSpace3}
    (hp : h i * Real.exp (-r) ≤ ((g i)⁻¹ • γ • p).height)
    (hq : h j * Real.exp (-r) ≤ ((g j)⁻¹ • δ • q).height) (hpq : dist p q ≤ 2 * r) :
    i = j ∧ ∃ a b : ℤ, δ = m i ^ a * l i ^ b * γ := by
  obtain ⟨p', hp', hph⟩ := exists_dist_le_of_frameHeight hC.radius_pos.le (hD.height_pos i) hp
  obtain ⟨q', hq', hqh⟩ := exists_dist_le_of_frameHeight hC.radius_pos.le (hD.height_pos j) hq
  obtain ⟨rfl, hw⟩ := hC.eq_of_dist_le i j γ δ p' q' hph hqh (by
    linarith [dist_triangle p' p q', dist_triangle p q q', dist_comm p p'])
  refine ⟨rfl, ?_⟩
  rw [hw p'] at hph
  obtain ⟨-, a, b, hab⟩ := hD.eq_of_height_le i i (γ * δ⁻¹) (δ • p') hph (by
    rw [mul_smul, inv_smul_smul, hw p']
    exact hph)
  refine ⟨-a, -b, ?_⟩
  have hcomm : Commute (m i) (l i) := hD.meridian_mul_longitude i
  rw [zpow_neg, zpow_neg, (hcomm.zpow_zpow a b).inv_inv.eq, ← mul_inv_rev, ← hab]
  group

/-- Tuples that share an index meet at most one translate of a strip. -/
theorem exists_eq_lattice_mul_of_endMeets {i j : ι} {γ δ : Γ} {n : ℕ}
    {s : Fin (n + 1) → Γ × V} (hs : EndMeets g h c r i (translate γ s))
    (ht : EndMeets g h c r j (translate δ s)) :
    i = j ∧ ∃ a b : ℤ, δ = m i ^ a * l i ^ b * γ := by
  obtain ⟨p, hp, hps⟩ := hs
  obtain ⟨q, hq, hqs⟩ := ht
  rw [mem_iInter] at hp hq
  refine hC.exists_eq_lattice_mul_of_frameHeight hD (p := γ⁻¹ • p) (q := δ⁻¹ • q)
    (by rw [smul_inv_smul]; exact hps.1.le) (by rw [smul_inv_smul]; exact hqs.1.le) ?_
  have h1 : dist (γ⁻¹ • p) ((s 0).1 • c (s 0).2) < r := by
    rw [← dist_isometry_smul γ, smul_inv_smul, ← mul_smul]
    exact (hp 0).1
  have h2 : dist (δ⁻¹ • q) ((s 0).1 • c (s 0).2) < r := by
    rw [← dist_isometry_smul δ, smul_inv_smul, ← mul_smul]
    exact (hq 0).1
  linarith [dist_triangle_right (γ⁻¹ • p) (δ⁻¹ • q) ((s 0).1 • c (s 0).2)]

/-- Lattice-equivariant cochains of the strips extend by zero to an equivariant cochain. -/
theorem exists_extendEnd {n : ℕ} (e : ι → (Fin (n + 1) → Γ × V) → Sl2)
    (hm : ∀ i s, EndMeets g h c r i s → e i (translate (m i) s) = Sl2.adjoint (m i).1 (e i s))
    (hl : ∀ i s, EndMeets g h c r i s → e i (translate (l i) s) = Sl2.adjoint (l i).1 (e i s)) :
    ∃ E ∈ cochains g h c r n,
      ∀ (i : ι) (s : Fin (n + 1) → Γ × V), EndMeets g h c r i s → E s = e i s := by
  classical
  have htt : ∀ (γ δ : Γ) (s : Fin (n + 1) → Γ × V),
      translate γ (translate δ s) = translate (γ * δ) s := fun γ δ s => translate_translate γ δ s
  -- powers of the generators
  have hpow : ∀ (i : ι) (γ : Γ),
      (∀ s : Fin (n + 1) → Γ × V, EndMeets g h c r i (translate γ s) ↔ EndMeets g h c r i s) →
      (∀ s, EndMeets g h c r i s → e i (translate γ s) = Sl2.adjoint γ.1 (e i s)) →
      ∀ (a : ℤ) (s : Fin (n + 1) → Γ × V), EndMeets g h c r i s →
        EndMeets g h c r i (translate (γ ^ a) s) ∧
          e i (translate (γ ^ a) s) = Sl2.adjoint (γ ^ a).1 (e i s) := by
    intro i γ hinv he a
    induction a using Int.induction_on with
    | zero =>
      intro s hs
      rw [zpow_zero, translate_one, OneMemClass.coe_one, Sl2.adjoint_one]
      exact ⟨hs, rfl⟩
    | succ k ih =>
      intro s hs
      obtain ⟨h1, h2⟩ := ih (translate γ s) ((hinv s).2 hs)
      rw [htt, ← zpow_add_one] at h1 h2
      rw [h2, he s hs, ← Sl2.adjoint_mul, ← Subgroup.coe_mul, ← zpow_add_one]
      exact ⟨h1, rfl⟩
    | pred k ih =>
      intro s hs
      have hs' : EndMeets g h c r i (translate γ⁻¹ s) :=
        (hinv _).1 (by rwa [htt, mul_inv_cancel, translate_one])
      obtain ⟨h1, h2⟩ := ih _ hs'
      rw [htt, ← zpow_sub_one] at h1 h2
      refine ⟨h1, ?_⟩
      rw [h2]
      conv_rhs => rw [← translate_one s, ← mul_inv_cancel γ, ← htt, he _ hs', ← Sl2.adjoint_mul,
        ← Subgroup.coe_mul, zpow_sub_one, inv_mul_cancel_right]
  have hlat : ∀ (i : ι) (a b : ℤ) (s : Fin (n + 1) → Γ × V), EndMeets g h c r i s →
      e i (translate (m i ^ a * l i ^ b) s) = Sl2.adjoint (m i ^ a * l i ^ b).1 (e i s) := by
    intro i a b s hs
    obtain ⟨h1, h2⟩ := hpow i (l i) (fun t => by simpa using hD.endMeets_translate_iff i 0 1 t)
      (hl i) b s hs
    rw [← htt, (hpow i (m i) (fun t => by simpa using hD.endMeets_translate_iff i 1 0 t) (hm i) a
      _ h1).2, h2, ← Sl2.adjoint_mul, Subgroup.coe_mul]
  let E : (Fin (n + 1) → Γ × V) → Sl2 := fun s =>
    if hs : ∃ (i : ι) (γ : Γ), EndMeets g h c r i (translate γ s) then
      Sl2.adjoint hs.choose_spec.choose⁻¹.1 (e hs.choose (translate hs.choose_spec.choose s))
    else 0
  have hwd : ∀ (i : ι) (γ : Γ) s, EndMeets g h c r i (translate γ s) →
      E s = Sl2.adjoint γ⁻¹.1 (e i (translate γ s)) := by
    intro i γ s hs
    have hex : ∃ (i : ι) (γ : Γ), EndMeets g h c r i (translate γ s) := ⟨i, γ, hs⟩
    simp only [E, dif_pos hex]
    obtain ⟨hi, a, b, hab⟩ :=
      hC.exists_eq_lattice_mul_of_endMeets hD hs hex.choose_spec.choose_spec
    generalize hex.choose_spec.choose = δ at hab ⊢
    generalize hex.choose = j at hi ⊢
    subst hi
    rw [hab, ← htt, hlat i a b _ hs, ← Sl2.adjoint_mul, ← Subgroup.coe_mul, mul_inv_rev,
      inv_mul_cancel_right]
  refine ⟨E, ⟨fun s hs => ?_, fun γ s => ?_⟩, fun i s hs => ?_⟩
  · exact dif_neg fun ⟨i, γ, h'⟩ => hs ((meets_translate_iff γ s).1 h'.meets)
  · by_cases hs : ∃ (i : ι) (δ : Γ), EndMeets g h c r i (translate δ s)
    · obtain ⟨i, δ, hδ⟩ := hs
      rw [hwd i (δ * γ⁻¹) (translate γ s) (by rwa [htt, inv_mul_cancel_right]),
        hwd i δ s hδ, htt, inv_mul_cancel_right, ← Sl2.adjoint_mul, ← Subgroup.coe_mul,
        mul_inv_rev, inv_inv]
    · simp only [E, dif_neg hs]
      rw [map_zero, dif_neg]
      rintro ⟨i, δ, hδ⟩
      exact hs ⟨i, δ * γ, by rwa [← htt]⟩
  · rw [hwd i 1 s (by rwa [translate_one]), translate_one, inv_one, OneMemClass.coe_one,
      Sl2.adjoint_one]

end IsCoreCover

end Canon

end
