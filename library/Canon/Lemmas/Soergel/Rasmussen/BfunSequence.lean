import Canon.Lemmas.Soergel.Rasmussen.Tower

/-!
# The exact sequence of a wide edge

For a complex `E` of bimodules and two strands `a ≠ b`, the model `Bfun a b E` of
`B ⊗ E = (R ⊗_{R^s} R) ⊗ E` carries the operator `θ_b`, the difference of the left and the
right multiplication by `x_b`. When `x_b` acts alike on both sides of `E`, the sequence
`0 → E → B ⊗ E → B ⊗ E → E → 0` of bimodule maps, with `θ_b` in the middle, the map
`x ↦ (x_a ⊗ 1 - 1 ⊗ x_b) ⊗ x` on the left and the multiplication on the right, is exact.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Seq

variable (a b : Fin n) (E : BimoduleComplex k n)

/-- The map `E → B ⊗ E`, `x ↦ (x_a ⊗ 1 - 1 ⊗ x_b) ⊗ x`, in the basis `1 ⊗ 1`, `x_a ⊗ 1`. -/
def bfunKer : E.carrier →ₗ[k] (Bfun a b E).carrier :=
  LinearMap.prod (-E.xl b) LinearMap.id

/-- The multiplication map `B ⊗ E → E`, in the basis `1 ⊗ 1`, `x_a ⊗ 1`. -/
def bfunMul : (Bfun a b E).carrier →ₗ[k] E.carrier :=
  LinearMap.coprod LinearMap.id (E.xl a)

variable {a b E}

/-- The coefficient of `1 ⊗ 1` of the image of `x` in `B ⊗ E` is `-x_b x`. -/
theorem fst_bfunKer (x : E.carrier) : Bfun.fst (bfunKer a b E x) = -E.xl b x := rfl

/-- The coefficient of `x_a ⊗ 1` of the image of `x` in `B ⊗ E` is `x`. -/
theorem snd_bfunKer (x : E.carrier) : Bfun.snd (bfunKer a b E x) = x := rfl

/-- The multiplication map in coordinates. -/
theorem bfunMul_apply (u : (Bfun a b E).carrier) :
    bfunMul a b E u = Bfun.fst u + E.xl a (Bfun.snd u) := rfl

/-- The map `E → B ⊗ E` commutes with the left multiplications. -/
theorem bfunKer_xl (hab : a ≠ b) (p : Fin n) (x : E.carrier) :
    bfunKer a b E (E.xl p x) = (Bfun a b E).xl p (bfunKer a b E x) := by
  have _ := hab
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_xl, fst_bfunKer, fst_bfunKer, snd_bfunKer]
    simp only [map_neg, neg_neg, sub_self, smul_zero, add_zero, E.xl_comm_apply p b]
  · rw [Bfun.snd_xl, fst_bfunKer, snd_bfunKer, snd_bfunKer, neg_add_cancel, smul_zero, add_zero]

/-- The map `E → B ⊗ E` commutes with the right multiplications. -/
theorem bfunKer_xr (p : Fin n) (x : E.carrier) :
    bfunKer a b E (E.xr p x) = (Bfun a b E).xr p (bfunKer a b E x) := by
  refine Bfun.ext ?_ ?_
  · rw [Bfun.fst_xr, fst_bfunKer, fst_bfunKer, map_neg, E.xl_xr_comm_apply b p]
  · rw [Bfun.snd_xr, snd_bfunKer, snd_bfunKer]

/-- The multiplication map commutes with the left multiplications. -/
theorem bfunMul_xl (hab : a ≠ b) (p : Fin n) (u : (Bfun a b E).carrier) :
    bfunMul a b E ((Bfun a b E).xl p u) = E.xl p (bfunMul a b E u) := by
  have _ := hab
  rw [bfunMul_apply, bfunMul_apply, Bfun.fst_xl, Bfun.snd_xl, map_add, map_add, map_smul,
    map_add, E.xl_comm_apply a p, add_add_add_comm, ← smul_add]
  have h : -E.xl a (Bfun.fst u) - E.xl a (E.xl b (Bfun.snd u)) +
      (E.xl a (Bfun.fst u) + E.xl a (E.xl b (Bfun.snd u))) = 0 := by abel
  rw [h, smul_zero, add_zero]

/-- The multiplication map commutes with the right multiplications. -/
theorem bfunMul_xr (p : Fin n) (u : (Bfun a b E).carrier) :
    bfunMul a b E ((Bfun a b E).xr p u) = E.xr p (bfunMul a b E u) := by
  rw [bfunMul_apply, bfunMul_apply, Bfun.fst_xr, Bfun.snd_xr, map_add, E.xl_xr_comm_apply a p]

/-- The map `E → B ⊗ E` is injective. -/
theorem bfunKer_injective : Function.Injective (bfunKer a b E) := fun x y h => by
  have h2 := congrArg Bfun.snd h
  rwa [snd_bfunKer, snd_bfunKer] at h2

/-- The multiplication map is surjective. -/
theorem bfunMul_surjective : Function.Surjective (bfunMul a b E) := fun x =>
  ⟨Bfun.inl x, by rw [bfunMul_apply, Bfun.fst_inl, Bfun.snd_inl, map_zero, add_zero]⟩

/-- The coefficient of `1 ⊗ 1` of `θ_b`, when `x_b` acts alike on both sides of `E`. -/
theorem fst_theta_bfun (hab : a ≠ b) (hE : E.xl b = E.xr b) (u : (Bfun a b E).carrier) :
    Bfun.fst ((Bfun a b E).theta b u) = E.xl a (Bfun.fst u + E.xl b (Bfun.snd u)) := by
  rw [theta_apply, map_sub, Bfun.fst_xl, Bfun.fst_xr, eps_right hab, ← hE, map_add]
  simp only [neg_smul, one_smul]
  abel

/-- The coefficient of `x_a ⊗ 1` of `θ_b`, when `x_b` acts alike on both sides of `E`. -/
theorem snd_theta_bfun (hab : a ≠ b) (hE : E.xl b = E.xr b) (u : (Bfun a b E).carrier) :
    Bfun.snd ((Bfun a b E).theta b u) = -(Bfun.fst u + E.xl b (Bfun.snd u)) := by
  rw [theta_apply, map_sub, Bfun.snd_xl, Bfun.snd_xr, eps_right hab, ← hE]
  simp only [neg_smul, one_smul]
  abel

/-- The kernel of `θ_b` on `B ⊗ E` is the image of `E`. -/
theorem range_bfunKer (hab : a ≠ b) (hE : E.xl b = E.xr b) :
    LinearMap.range (bfunKer a b E) = LinearMap.ker ((Bfun a b E).theta b) := by
  ext u
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨x, rfl⟩
    refine Bfun.ext ?_ ?_
    · rw [fst_theta_bfun hab hE, fst_bfunKer, snd_bfunKer, neg_add_cancel, map_zero]
      rfl
    · rw [snd_theta_bfun hab hE, fst_bfunKer, snd_bfunKer, neg_add_cancel, neg_zero]
      rfl
  · intro h
    have h2 := congrArg Bfun.snd h
    rw [snd_theta_bfun hab hE] at h2
    have h3 : Bfun.fst u + E.xl b (Bfun.snd u) = 0 := neg_eq_zero.mp h2
    refine ⟨Bfun.snd u, Bfun.ext ?_ ?_⟩
    · rw [fst_bfunKer]
      exact (eq_neg_of_add_eq_zero_left h3).symm
    · rw [snd_bfunKer]

/-- The kernel of the multiplication map is the image of `θ_b` on `B ⊗ E`. -/
theorem ker_bfunMul (hab : a ≠ b) (hE : E.xl b = E.xr b) :
    LinearMap.ker (bfunMul a b E) = LinearMap.range ((Bfun a b E).theta b) := by
  ext u
  rw [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · intro h
    rw [bfunMul_apply] at h
    refine ⟨Bfun.inl (-Bfun.snd u), Bfun.ext ?_ ?_⟩
    · rw [fst_theta_bfun hab hE, Bfun.fst_inl, Bfun.snd_inl, map_zero, add_zero, map_neg]
      exact (eq_neg_of_add_eq_zero_left h).symm
    · rw [snd_theta_bfun hab hE, Bfun.fst_inl, Bfun.snd_inl, map_zero, add_zero, neg_neg]
  · rintro ⟨v, rfl⟩
    rw [bfunMul_apply, fst_theta_bfun hab hE, snd_theta_bfun hab hE, map_neg, add_neg_cancel]

end Seq

end BimoduleComplex

end Soergel
