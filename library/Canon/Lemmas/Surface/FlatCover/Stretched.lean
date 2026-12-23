/-
Deck transformations whose conjugacy class a stretch map preserves.
-/
import Canon.Lemmas.Surface.FlatCover.Anchor.FixedCusp
import Canon.Lemmas.Surface.FlatCover.Crossing.Assembly
import Canon.Lemmas.Surface.FlatCover.Entire
import Canon.Lemmas.Surface.FlatCover.Growth

/-!
# Stretched deck transformations

Let a stretch map by `c > 1` carry a deck transformation to a conjugate of it or of its inverse.
It is then neither long nor anchored, as iterating the map makes it long by every length in one
of the two structures, so it fixes a cusp unless it is the identity.  Without special points the
cover is the plane, the map is linear and the transformation is a translation it fixes up to sign.

* `Surface.FlatCover.IsStretch.comp`, `Surface.FlatCover.IsStretch.pow`: composed stretch maps.
* `Surface.FlatCover.eq_one_of_conj`: the conclusion.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {Φ Ψ : X ≃ₜ X} {θ η : G ≃* G} {c d H : ℝ} {γ : G}

/-- Stretch maps compose. -/
theorem IsStretch.comp (h : D.IsStretch Φ θ c) (h' : D.IsStretch Ψ η d) :
    D.IsStretch (Φ.trans Ψ) (θ.trans η) (c * d) := by
  refine ⟨fun γ x => by simp [h.1, h'.1], fun f U hf => ?_⟩
  have := h'.2 _ _ (h.2 f U hf)
  rw [image_image] at this
  convert this using 1
  · refine funext fun z => congrArg (fun w => Ψ (Φ (f w))) (Complex.ext ?_ ?_)
    · simp only [div_div, mul_comm c d]
    · simp only [mul_assoc, mul_comm c d]
  · refine image_congr fun z _ => Complex.ext ?_ ?_
    · simp only [← mul_assoc, mul_comm d c]
    · simp only [div_div]

/-- The powers of a stretch map stretch. -/
theorem IsStretch.pow (h : D.IsStretch Φ θ c) (k : ℕ) :
    D.IsStretch (Φ ^ k) (θ ^ k : MulAut G) (c ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun γ x => by simp, fun f U hf => ?_⟩
    convert hf using 1
    · exact funext fun z => by simp
    · simp
  | succ k ih =>
    have := h.comp ih
    convert this using 1
    · exact (pow_succ Φ k).trans rfl
    · exact (pow_succ (θ : MulAut G) k).trans rfl
    · exact pow_succ' c k

variable [ContinuousConstSMul G X]

/-- A transformation kept up to conjugacy and inversion is long by every length if by one. -/
theorem hLong_of_conj (h : D.IsStretch Φ θ c) (hc : 1 < c) (a : G)
    (hθ : θ γ = a * γ * a⁻¹ ∨ θ γ = a * γ⁻¹ * a⁻¹) (hH : 0 < H) (hl : D.HLong γ H) (L : ℝ) :
    D.HLong γ L := by
  have key : ∀ k : ℕ, D.HLong γ (c ^ k * H) := fun k => by
    induction k with
    | zero => simpa using hl
    | succ k ih =>
      have h1 := (ih.stretch h (one_pos.trans hc)).conj a⁻¹
      rw [inv_inv, ← mul_assoc c, ← pow_succ'] at h1
      rcases hθ with e | e <;> simp only [e, ← mul_assoc, inv_mul_cancel, one_mul,
        inv_mul_cancel_right] at h1
      · exact h1
      · simpa using h1.inv
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (L / H) hc
  exact (key k).mono ((div_lt_iff₀ hH).1 hk).le

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X]

/-- **Only the identity is kept.** Other deck transformations which a stretch map keeps up to
conjugacy and inversion fix a cusp. -/
theorem eq_one_of_conj (P : D.IsIrreducible) (htf : ∀ γ : G, γ ≠ 1 → ¬ IsOfFinOrder γ)
    (hΦ : D.IsStretch Φ θ c) (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (hc : 1 < c)
    (hfix : ∀ q, D.point q = none → ¬ D.Fixes γ q) (a : G)
    (hθ : θ γ = a * γ * a⁻¹ ∨ θ γ = a * γ⁻¹ * a⁻¹) : γ = 1 := by
  by_contra hγ
  rcases isEmpty_or_nonempty D.Special with hE | hne
  · have : Nonempty X := PathConnectedSpace.nonempty
    obtain ⟨E, hE, hsurj, htrans⟩ := D.exists_entire_surjective
    -- the plane is mapped injectively, as leaves meet once
    have hhor : ∀ y : ℝ, D.IsHSeg (fun s => E ((s : ℂ) + y * I)) univ := fun y =>
      isHSeg_line hE _ fun _ _ => mem_univ _
    have hinj : Function.Injective E := fun v w e => by
      have hver : D.IsVSeg (fun u => E ((u : ℂ) * I + (w.re : ℂ))) univ := by
        simpa using isVSeg_comp hE 1 (w.re : ℂ) (s := univ) fun _ _ => mem_univ _
      obtain ⟨h1, h2⟩ := meet_unique P ordConnected_univ ordConnected_univ (hhor v.im) hver
        (mem_univ v.re) (mem_univ w.re) (mem_univ w.im) (mem_univ v.im)
        (by simp only [re_add_im]; rw [e, add_comm, re_add_im]) (by rw [add_comm])
      exact Complex.ext h1 h2.symm
    obtain ⟨t, ht⟩ := htrans γ
    -- the stretch map is linear
    set lin : ℂ → ℂ := fun z => ⟨z.re / c, z.im * c⟩ with hlin
    have himg : ((fun z : ℂ => (⟨c * z.re, z.im / c⟩ : ℂ)) '' univ) = univ :=
      image_univ.trans (range_eq_univ.2 fun z => ⟨lin z, Complex.ext
        (by simp only [hlin]; field_simp) (by simp only [hlin]; field_simp)⟩)
    have hnat := hΦ.2 E univ hE
    rw [himg] at hnat
    obtain ⟨w, hw⟩ := hsurj (Φ (E (lin 0)))
    obtain ⟨σ, hσ⟩ := exists_eqOn_comp_affine hE hnat (mem_univ w) (mem_univ 0) hw
    have hlinΦ : ∀ z, Φ (E (lin z)) = E (((σ : ℤ) : ℂ) * z + w) := fun z => by
      have := hσ univ subset_rfl isPreconnected_univ (mem_univ 0) (mapsTo_univ _ _) (mem_univ z)
      simpa using this
    set t' : ℂ := ⟨c * t.re, t.im / c⟩ with ht'
    have hadd : lin 0 + t = lin t' := Complex.ext
      (by simp only [hlin, ht', add_re, Complex.zero_re, zero_div, zero_add]; field_simp)
      (by simp only [hlin, ht', add_im, Complex.zero_im, zero_mul, zero_add]; field_simp)
    have hθE : θ γ • E w = E (w + ((σ : ℤ) : ℂ) * t') := by
      have := hΦ.1 γ (E (lin 0))
      rw [ht, hadd, hlinΦ, hlinΦ, mul_zero, zero_add] at this
      rw [← this, add_comm]
    -- so it multiplies the translation by `c` and its inverse
    have hsign : ((σ : ℤ) : ℂ) * t' = t ∨ ((σ : ℤ) : ℂ) * t' = -t := by
      rcases hθ with e | e <;>
        rw [e, D.commute_of_isEmpty_special a, mul_inv_cancel_right] at hθE
      · exact Or.inl (add_left_cancel (hinj (hθE.symm.trans (ht w))))
      · refine Or.inr (add_left_cancel (hinj (hθE.symm.trans (inv_smul_eq_iff.2 ?_))))
        rw [ht, neg_add_cancel_right]
    have hc0 : c ≠ 0 := (one_pos.trans hc).ne'
    have ht0 : t = 0 := by
      have hre : c * |t.re| = |t.re| ∧ |t.im| / c = |t.im| := by
        constructor <;> rcases hsign with e | e <;>
          rcases Int.units_eq_one_or σ with rfl | rfl <;>
          first
            | simpa [ht', abs_mul, abs_of_pos (one_pos.trans hc)] using congrArg (|·.re|) e
            | simpa [ht', abs_div, abs_of_pos (one_pos.trans hc)] using congrArg (|·.im|) e
      refine Complex.ext (abs_eq_zero.1 ?_) (abs_eq_zero.1 ?_)
      · nlinarith [hre.1, abs_nonneg t.re]
      · have := (div_eq_iff hc0).1 hre.2
        nlinarith [abs_nonneg t.im]
    exact hγ (D.eq_one_of_smul_eq (x := E 0) (by rw [ht, ht0, add_zero]))
  · have P' := P.rotate
    have : Nonempty D.rotate.Special := hne
    obtain ⟨ε₀, hε₀, h⟩ := exists_anchor_threshold P' htf
    have hstretch' : D.rotate.IsStretch Φ.symm θ.symm c := inv_inv c ▸ hΦ'.rotate
    have hθ' : θ.symm γ = θ.symm a⁻¹ * γ * (θ.symm a⁻¹)⁻¹ ∨
        θ.symm γ = θ.symm a⁻¹ * γ⁻¹ * (θ.symm a⁻¹)⁻¹ := by
      rcases hθ with e | e <;> [left; right] <;>
        · apply θ.injective
          simp only [map_mul, map_inv, MulEquiv.apply_symm_apply, inv_inv, e]
          group
    rcases h ε₀ ⟨hε₀, le_rfl⟩ γ hγ with hl | han | ⟨q, hq, hf⟩
    · obtain ⟨H, hH⟩ := exists_not_hLong P' γ
      exact hH (hLong_of_conj hstretch' hc _ hθ' hε₀ hl H)
    · obtain ⟨H, hH⟩ := exists_not_hLong P γ
      exact hH (hLong_of_conj hΦ hc a hθ (half_pos hε₀) (hLong_of_rotate_vAnchor hε₀ han) H)
    · exact hfix q hq (fixes_rotate.1 hf)

end Surface.FlatCover
