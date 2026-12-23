import Canon.Braid.Perm
import Canon.Lemmas.Soergel.DotSliding

/-!
# Dot-sliding relations for cones and tensor products of complexes of bimodules

The operators that make a two-term complex with a map back, and the tensor product of two
complexes with such operators, satisfy the relations `Soergel.IsTwistedAction`.

## Main definitions

* `Soergel.BimoduleComplex.tensorHomotopy`, `tensorHigher`: the homotopies on a tensor product.
-/

open TensorProduct

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

section Lifts

variable (M : BimoduleComplex k n)

theorem xl_mem_rightCentralizer (i : Fin n) : M.xl i ∈ M.rightCentralizer :=
  mem_rightCentralizer.mpr fun j => M.xl_xr_comm i j

theorem xr_mem_rightCentralizer (i : Fin n) : M.xr i ∈ M.rightCentralizer :=
  mem_rightCentralizer.mpr fun j => M.xr_comm i j

theorem xl_mem_leftCentralizer (i : Fin n) : M.xl i ∈ M.leftCentralizer :=
  mem_leftCentralizer.mpr fun j => M.xl_comm i j

theorem xr_mem_leftCentralizer (i : Fin n) : M.xr i ∈ M.leftCentralizer :=
  mem_leftCentralizer.mpr fun j => (M.xl_xr_comm j i).symm

theorem d_mem_rightCentralizer : M.d ∈ M.rightCentralizer :=
  mem_rightCentralizer.mpr M.d_xr

theorem d_mem_leftCentralizer : M.d ∈ M.leftCentralizer :=
  mem_leftCentralizer.mpr M.d_xl

theorem sign_mem_rightCentralizer : M.sign ∈ M.rightCentralizer :=
  mem_rightCentralizer.mpr M.sign_comp_xr

end Lifts

variable {M N : BimoduleComplex k n} {σ τ : Equiv.Perm (Fin n)}
  {ξ : Fin n → Module.End k M.carrier} {u : ℕ → Module.End k M.carrier}
  {η : Fin n → Module.End k N.carrier} {v : ℕ → Module.End k N.carrier}

theorem xi_mem_rightCentralizer {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u
    (fun _ => ⊤) p) (i : Fin n) :
    ξ i ∈ M.rightCentralizer :=
  mem_rightCentralizer.mpr fun j => (hM.y_ξ j i).symm

theorem u_mem_rightCentralizer {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u
    (fun _ => ⊤) p) (l : ℕ) :
    u l ∈ M.rightCentralizer :=
  mem_rightCentralizer.mpr fun j => (hM.y_u j l).symm

theorem xi_mem_leftCentralizer {p : ℕ∞} (hN : IsTwistedAction τ N.xl N.xr N.d η v
    (fun _ => ⊤) p) (i : Fin n) :
    η i ∈ N.leftCentralizer :=
  mem_leftCentralizer.mpr fun j => (hN.x_ξ j i).symm

theorem u_mem_leftCentralizer {p : ℕ∞} (hN : IsTwistedAction τ N.xl N.xr N.d η v
    (fun _ => ⊤) p) (l : ℕ) :
    v l ∈ N.leftCentralizer :=
  mem_leftCentralizer.mpr fun j => (hN.x_u j l).symm

/-- The sign of the first factor, acting on the tensor product. -/
def tensorSign (M N : BimoduleComplex k n) : Module.End k (M.tensor N).carrier :=
  tensorLeftEnd M N ⟨M.sign, M.sign_mem_rightCentralizer⟩

/-- The homotopies `ξ i ⊗ 1 + 1 ⊗ η (σ i)` on a tensor product, with the sign of the graded tensor
product in the second term. -/
def tensorHomotopy {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) p)
    (hN : IsTwistedAction τ N.xl N.xr N.d η v (fun _ => ⊤) p) (i : Fin n) :
    Module.End k (M.tensor N).carrier :=
  tensorLeftEnd M N ⟨ξ i, xi_mem_rightCentralizer hM i⟩ +
    tensorSign M N * tensorRightEnd M N ⟨η (σ i), xi_mem_leftCentralizer hN (σ i)⟩

/-- The higher homotopies
`u l ⊗ 1 + 1 ⊗ v l + ∑ i, hThree l (x i) (x' (σ i)) (x'' (τ (σ i))) * (ξ i ⊗ η (σ i))` on a tensor
product; `x'` are the middle variables and `x''` the right ones. -/
def tensorHigher {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) p)
    (hN : IsTwistedAction τ N.xl N.xr N.d η v (fun _ => ⊤) p) (l : ℕ) :
    Module.End k (M.tensor N).carrier :=
  tensorLeftEnd M N ⟨u l, u_mem_rightCentralizer hM l⟩ +
      tensorRightEnd M N ⟨v l, u_mem_leftCentralizer hN l⟩ +
    ∑ i, hThree l (tensorLeftEnd M N ⟨M.xl i, M.xl_mem_rightCentralizer i⟩)
        (tensorLeftEnd M N ⟨M.xr (σ i), M.xr_mem_rightCentralizer (σ i)⟩)
        (tensorRightEnd M N ⟨N.xr (τ (σ i)), N.xr_mem_leftCentralizer (τ (σ i))⟩) *
      (tensorLeftEnd M N ⟨ξ i, xi_mem_rightCentralizer hM i⟩ *
        (tensorSign M N * tensorRightEnd M N ⟨η (σ i), xi_mem_leftCentralizer hN (σ i)⟩))

/-- The operators on a tensor product, the higher ones cut off at the bound of the factors,
satisfy the relations for the composite permutation. -/
theorem isTwistedAction_tensor {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) p)
    (hN : IsTwistedAction τ N.xl N.xr N.d η v (fun _ => ⊤) p) (hξ : ∀ i, M.HasBidegree (ξ i) 2 (-1))
    (hu : ∀ l : ℕ, M.HasBidegree (u l) (2 * l) (-2)) :
    IsTwistedAction (τ * σ) (M.tensor N).xl (M.tensor N).xr (M.tensor N).d
      (tensorHomotopy hM hN)
      (fun l => if (l : ℕ∞) ≤ p then tensorHigher hM hN l else 0) (fun _ => ⊤) p := by
  set L := tensorLeftEnd M N
  set R := tensorRightEnd M N
  set sM : M.rightCentralizer := ⟨M.sign, M.sign_mem_rightCentralizer⟩
  let a : Fin n → M.rightCentralizer := fun i => ⟨M.xl i, M.xl_mem_rightCentralizer i⟩
  let b : Fin n → M.rightCentralizer := fun i => ⟨M.xr i, M.xr_mem_rightCentralizer i⟩
  let e : Fin n → M.rightCentralizer := fun i => ⟨ξ i, xi_mem_rightCentralizer hM i⟩
  let u' : ℕ → M.rightCentralizer := fun l => ⟨u l, u_mem_rightCentralizer hM l⟩
  let c : Fin n → N.leftCentralizer := fun i => ⟨N.xr i, N.xr_mem_leftCentralizer i⟩
  let b' : Fin n → N.leftCentralizer := fun i => ⟨N.xl i, N.xl_mem_leftCentralizer i⟩
  let f : Fin n → N.leftCentralizer := fun i => ⟨η i, xi_mem_leftCentralizer hN i⟩
  let v' : ℕ → N.leftCentralizer := fun l => ⟨v l, u_mem_leftCentralizer hN l⟩
  let dM : M.rightCentralizer := ⟨M.d, M.d_mem_rightCentralizer⟩
  let dN : N.leftCentralizer := ⟨N.d, N.d_mem_leftCentralizer⟩
  have h1 : IsTwistedAction σ (fun i => L (a i)) (fun i => L (b i)) (L dM) (fun i => L (e i))
      (fun l => L (u' l)) (fun _ => ⊤) p :=
    (IsTwistedAction.of_map (x := a) (y := b) (d := dM) (ξ := e) (u := u')
      M.rightCentralizer.val Subtype.val_injective hM).map L.toRingHom
  have h2 : IsTwistedAction τ (fun i => R (b' i)) (fun i => R (c i)) (R dN) (fun i => R (f i))
      (fun l => R (v' l)) (fun _ => ⊤) p :=
    (IsTwistedAction.of_map (x := b') (y := c) (d := dN) (ξ := f) (u := v')
      N.leftCentralizer.val Subtype.val_injective hN).map R.toRingHom
  have hS : L sM * L sM = 1 := by
    rw [← map_mul, show sM * sM = 1 from Subtype.ext M.sign_mul_sign, map_one]
  have hSR : ∀ g : N.leftCentralizer, Commute (L sM) (R g) :=
    fun g => commute_tensorLeftEnd_tensorRightEnd M N sM g
  have h2' := h2.mulSign hS (fun i => hSR _) (fun i => hSR _) (hSR _) (fun i => hSR _)
    (fun l => hSR _)
  have hmid : (fun i => L (b i)) = fun i => R (b' i) :=
    funext fun i => tensor_ext M N fun m m' => xr_tmul M N i m m'
  rw [hmid] at h1
  have hsame : ∀ (p : M.rightCentralizer) (g : N.leftCentralizer) {s : ℤ} {t : ℤ},
      M.HasBidegree (p : Module.End k M.carrier) s t → Even t → Commute (L p) (L sM * R g) :=
    fun p g s t hp ht =>
      (((show Commute sM p from Subtype.ext (hp.commute_sign ht).eq).map L).symm).mul_right
        (commute_tensorLeftEnd_tensorRightEnd M N p g)
  have hodd : ∀ (p : M.rightCentralizer) (g : N.leftCentralizer) {s : ℤ} {t : ℤ},
      M.HasBidegree (p : Module.End k M.carrier) s t → Odd t →
        L p * (L sM * R g) = -(L sM * R g * L p) := by
    intro p g s t hp ht
    have h : sM * p = -(p * sM) := Subtype.ext (hp.sign_anticomm ht)
    rw [mul_assoc, ← (commute_tensorLeftEnd_tensorRightEnd M N p g).eq, ← mul_assoc, ← mul_assoc,
      ← map_mul, ← map_mul, h, map_neg, neg_mul, neg_neg]
  have hev : ∀ {t : ℤ}, t = 0 ∨ t = -2 → Even t := by
    rintro t (rfl | rfl) <;> decide
  have hLR := commute_tensorLeftEnd_tensorRightEnd M N
  have := h1.mul h2' (fun i j => hLR _ _)
    (fun i => hsame (a i) dN (hasBidegree_xl i) (hev (Or.inl rfl)))
    (fun i => (hLR dM (c i)).symm)
    (fun i j => hsame (a i) (f j) (hasBidegree_xl i) (hev (Or.inl rfl)))
    (fun i j => (hLR (e j) (c i)).symm)
    (fun i l => hLR _ _) (fun i l => (hLR (u' l) (c i)).symm)
    (fun l m => hLR _ _) (fun l => hLR _ _)
    (fun l => hsame (u' l) dN (hu l) (hev (Or.inr rfl)))
    (fun i l => hLR _ _)
    (fun l i => hsame (u' l) (f i) (hu l) (hev (Or.inr rfl)))
    (hodd dM dN hasBidegree_d odd_one)
    (fun j => hodd dM (f j) hasBidegree_d odd_one)
    (fun i => hodd (e i) dN (hξ i) (by decide))
    (fun i j => hodd (e i) (f j) (hξ i) (by decide))
  have hl : (fun i => L (a i)) = (M.tensor N).xl :=
    funext fun i => tensor_ext M N fun _ _ => rfl
  have hr : (fun i => R (c i)) = (M.tensor N).xr :=
    funext fun i => tensor_ext M N fun _ _ => rfl
  have hd : L dM + L sM * R dN = (M.tensor N).d := tensor_ext M N fun _ _ => rfl
  have hmid' : ∀ i, R (b' i) = L (b i) := fun i => (congrFun hmid i).symm
  simp only [hl, hr, hd, hmid'] at this
  exact this

theorem hasBidegree_tensorSign (M N : BimoduleComplex k n) :
    (M.tensor N).HasBidegree (tensorSign M N) 0 0 :=
  hasBidegree_tensorLeftEnd hasBidegree_sign

theorem hasBidegree_tensorHomotopy {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) p)
    (hN : IsTwistedAction τ N.xl N.xr N.d η v (fun _ => ⊤) p) (hξ : ∀ i, M.HasBidegree (ξ i) 2 (-1))
    (hη : ∀ i, N.HasBidegree (η i) 2 (-1)) (i : Fin n) :
    (M.tensor N).HasBidegree (tensorHomotopy hM hN i) 2 (-1) :=
  (hasBidegree_tensorLeftEnd (hξ i)).add
    (((hasBidegree_tensorSign M N).mul (hasBidegree_tensorRightEnd (hη (σ i)))).of_eq (by ring)
      (by ring))

theorem hasBidegree_tensorHigher {p : ℕ∞} (hM : IsTwistedAction σ M.xl M.xr M.d ξ u (fun _ => ⊤) p)
    (hN : IsTwistedAction τ N.xl N.xr N.d η v (fun _ => ⊤) p) (hξ : ∀ i, M.HasBidegree (ξ i) 2 (-1))
    (hu : ∀ l : ℕ, M.HasBidegree (u l) (2 * l) (-2)) (hη : ∀ i, N.HasBidegree (η i) 2 (-1))
    (hv : ∀ l : ℕ, N.HasBidegree (v l) (2 * l) (-2)) (l : ℕ) :
    (M.tensor N).HasBidegree (tensorHigher hM hN l) (2 * l) (-2) := by
  refine ((hasBidegree_tensorLeftEnd (hu l)).add (hasBidegree_tensorRightEnd (hv l))).add
    (hasBidegree_sum fun i _ => ?_)
  exact ((hasBidegree_hThree (hasBidegree_tensorLeftEnd (hasBidegree_xl i))
    (hasBidegree_tensorLeftEnd (hasBidegree_xr (σ i)))
    (hasBidegree_tensorRightEnd (hasBidegree_xr (τ (σ i)))) l).mul
    ((hasBidegree_tensorLeftEnd (hξ i)).mul
      ((hasBidegree_tensorSign M N).mul (hasBidegree_tensorRightEnd (hη (σ i)))))).of_eq
    (by ring) (by ring)

section Cone

variable {A B : BimoduleComplex k n} {φ : A.carrier →ₗ[k] B.carrier} {hφ : A.IsHom B 1 φ}
  {hd : B.d ∘ₗ φ + φ ∘ₗ A.d = 0}

theorem mul_pow_congr {R : Type*} [Ring R] {g y y' : R} (h : g * y = g * y')
    (hy' : Commute g y') (hyy : Commute y y') : ∀ l : ℕ, g * y ^ l = g * y' ^ l
  | 0 => by simp
  | l + 1 => by
    rw [pow_succ, ← mul_assoc, mul_pow_congr h hy' hyy l, mul_assoc, ← (hyy.pow_right l).eq,
      ← mul_assoc, h, mul_assoc, ← pow_succ']

theorem mul_hTwo_congr {R : Type*} [Ring R] {g x y y' : R} (h : g * y = g * y')
    (hx : Commute g x) (hy' : Commute g y') (hyy : Commute y y') (l : ℕ) :
    g * hTwo l x y = g * hTwo l x y' := by
  rw [hTwo, hTwo, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← mul_assoc, (hx.pow_right p).eq, mul_assoc, mul_pow_congr h hy' hyy, ← mul_assoc,
    ← (hx.pow_right p).eq, mul_assoc]

/-- The coefficient with which the map back of the crossing `i` acts in `ξ j`: `1` for the lower
strand, `-1` for the upper one and `0` for the others. -/
def crossingCoeff (i : Fin (n - 1)) (j : Fin n) : ℤ :=
  if j = Soergel.lo n i then 1 else if j = Soergel.hi n i then -1 else 0

/-- On a two-term complex with zero internal differentials, a map back whose two composites with
the differential are `x lo - x' hi` gives the relations of the transposition of `lo` and `hi`. -/
theorem isTwistedAction_coneBack (i : Fin (n - 1)) (ψ : B.carrier →ₗ[k] A.carrier)
    (hA : A.d = 0) (hB : B.d = 0)
    (hl : ∀ j, ψ ∘ₗ B.xl j = A.xl j ∘ₗ ψ) (hr : ∀ j, ψ ∘ₗ B.xr j = A.xr j ∘ₗ ψ)
    (hlr : ∀ j, ψ ∘ₗ B.xl j = ψ ∘ₗ B.xr j)
    (hψφ : ψ ∘ₗ φ = A.xl (Soergel.lo n i) - A.xr (Soergel.hi n i))
    (hφψ : φ ∘ₗ ψ = B.xl (Soergel.lo n i) - B.xr (Soergel.hi n i))
    (hAo : ∀ j, j ≠ Soergel.lo n i → j ≠ Soergel.hi n i → A.xl j = A.xr j)
    (hBo : ∀ j, j ≠ Soergel.lo n i → j ≠ Soergel.hi n i → B.xl j = B.xr j)
    (hAs : A.xl (Soergel.lo n i) + A.xl (Soergel.hi n i) =
      A.xr (Soergel.lo n i) + A.xr (Soergel.hi n i))
    (hBs : B.xl (Soergel.lo n i) + B.xl (Soergel.hi n i) =
      B.xr (Soergel.lo n i) + B.xr (Soergel.hi n i)) :
    IsTwistedAction (Braid.BraidGroup.adjSwap n i) (cone A B φ hφ hd).xl (cone A B φ hφ hd).xr
      (cone A B φ hφ hd).d (fun j => crossingCoeff i j • coneBack A B φ hφ hd ψ)
      (fun _ => 0) (fun _ => ⊤) ⊤ := by
  set K := cone A B φ hφ hd
  set G : Module.End k K.carrier := coneBack A B φ hφ hd ψ with hG
  have cl : ∀ j, Commute (K.xl j : Module.End k K.carrier) G := fun j =>
    LinearMap.ext fun m => Prod.ext (LinearMap.congr_fun (hl j) m.2).symm (map_zero (B.xl j))
  have cr : ∀ j, Commute (K.xr j : Module.End k K.carrier) G := fun j =>
    LinearMap.ext fun m => Prod.ext (LinearMap.congr_fun (hr j) m.2).symm (map_zero (B.xr j))
  have hGG : G * G = 0 :=
    LinearMap.ext fun m => Prod.ext (map_zero ψ) rfl
  have hGlr : ∀ j, G * (K.xl j : Module.End k K.carrier) = G * K.xr j := fun j =>
    LinearMap.ext fun m => Prod.ext (LinearMap.congr_fun (hlr j) m.2) rfl
  have hdG : (K.d : Module.End k K.carrier) * G + G * K.d =
      K.xl (Soergel.lo n i) - K.xr (Soergel.hi n i) := by
    refine LinearMap.ext fun m => Prod.ext ?_ ?_
    · change A.d (ψ m.2) + ψ (φ m.1 + B.d m.2) =
        A.xl (Soergel.lo n i) m.1 - A.xr (Soergel.hi n i) m.1
      rw [hA, hB, LinearMap.zero_apply, LinearMap.zero_apply, add_zero, zero_add]
      exact LinearMap.congr_fun hψφ m.1
    · change φ (ψ m.2) + B.d 0 + 0 = B.xl (Soergel.lo n i) m.2 - B.xr (Soergel.hi n i) m.2
      rw [map_zero, add_zero, add_zero]
      exact LinearMap.congr_fun hφψ m.2
  have hne : Soergel.lo n i ≠ Soergel.hi n i := by
    simp [Soergel.lo, Soergel.hi, Fin.ext_iff]
  have hswap : Braid.BraidGroup.adjSwap n i = Equiv.swap (Soergel.lo n i) (Soergel.hi n i) := rfl
  have hxx : ∀ {f g : Module.End k K.carrier}, f ∘ₗ g = g ∘ₗ f → Commute f g := id
  have hdξ : ∀ a, (K.d : Module.End k K.carrier) * (crossingCoeff i a • G) +
      (crossingCoeff i a • G) * K.d = K.xl a - K.xr (Braid.BraidGroup.adjSwap n i a) := fun a => by
    rw [mul_smul_comm, smul_mul_assoc, ← smul_add, hdG, hswap, crossingCoeff]
    by_cases h1 : a = Soergel.lo n i
    · rw [if_pos h1, one_smul, h1, Equiv.swap_apply_left]
    by_cases h2 : a = Soergel.hi n i
    · rw [if_neg h1, if_pos h2, h2, Equiv.swap_apply_right, neg_smul, one_smul, neg_sub,
        sub_eq_sub_iff_add_eq_add]
      refine LinearMap.ext fun m => Prod.ext ?_ ?_
      · exact ((add_comm _ _).trans (LinearMap.congr_fun hAs m.1).symm).trans (add_comm _ _)
      · exact ((add_comm _ _).trans (LinearMap.congr_fun hBs m.2).symm).trans (add_comm _ _)
    · rw [if_neg h1, if_neg h2, zero_smul, Equiv.swap_apply_of_ne_of_ne h1 h2, eq_comm,
        sub_eq_zero]
      exact LinearMap.ext fun m => Prod.ext (LinearMap.congr_fun (hAo a h1 h2) m.1)
        (LinearMap.congr_fun (hBo a h1 h2) m.2)
  have hdu : ∀ l : ℕ, (K.d : Module.End k K.carrier) * (0 : Module.End k K.carrier) - 0 * K.d =
      ∑ a, hTwo l (K.xl a) (K.xr (Braid.BraidGroup.adjSwap n i a)) * (crossingCoeff i a • G) :=
    fun l => by
    rw [mul_zero, zero_mul, sub_zero, eq_comm]
    have hc : ∀ p q, Commute G (hTwo l (K.xl p : Module.End k K.carrier) (K.xr q)) := fun p q =>
      commute_hTwo (cl p).symm (cr q).symm l
    rw [Finset.sum_eq_add (Soergel.lo n i) (Soergel.hi n i) hne
      (fun c _ hc' => by simp [crossingCoeff, hc'.1, hc'.2]) (by simp) (by simp), hswap,
      Equiv.swap_apply_left, Equiv.swap_apply_right]
    simp only [crossingCoeff, if_neg hne.symm, if_true, one_smul, neg_smul, mul_neg,
      ← sub_eq_add_neg]
    change hTwo l (K.xl (Soergel.lo n i) : Module.End k K.carrier) (K.xr (Soergel.hi n i)) * G -
      hTwo l (K.xl (Soergel.hi n i) : Module.End k K.carrier) (K.xr (Soergel.lo n i)) * G = 0
    rw [← (hc (Soergel.lo n i) (Soergel.hi n i)).eq, ← (hc (Soergel.hi n i) (Soergel.lo n i)).eq]
    rw [mul_hTwo_congr (hGlr _).symm (cl _).symm (cl _).symm (hxx (K.xl_xr_comm _ _)).symm,
      mul_hTwo_congr (hGlr (Soergel.lo n i)).symm (cl _).symm (cl _).symm
        (hxx (K.xl_xr_comm _ _)).symm,
      hTwo_comm (hxx (K.xl_comm _ _)), sub_self]
  refine
    { x_x := fun a b => hxx (K.xl_comm a b)
      y_y := fun a b => hxx (K.xr_comm a b)
      x_y := fun a b => hxx (K.xl_xr_comm a b)
      map_symmetric := by
        have hs : (K.xl (Soergel.lo n i) : Module.End k K.carrier) + K.xl (Soergel.hi n i) =
            K.xr (Soergel.lo n i) + K.xr (Soergel.hi n i) := LinearMap.ext fun m =>
          Prod.ext (LinearMap.congr_fun hAs m.1) (LinearMap.congr_fun hBs m.2)
        exact map_symmetric_of_swap hne
          (fun a h1 h2 => LinearMap.ext fun m => Prod.ext (LinearMap.congr_fun (hAo a h1 h2) m.1)
            (LinearMap.congr_fun (hBo a h1 h2) m.2)) hs
          (mul_eq_mul_of_homotopy (hxx (K.xl_comm _ _)) (hxx (K.xr_comm _ _))
            (hxx (K.xl_xr_comm _ _)) (hxx (K.d_xl _)).symm (hxx (K.d_xr _)).symm (cl _) (cr _)
            (hGlr _) hdG hs)
      x_d := fun a => (hxx (K.d_xl a)).symm
      y_d := fun a => (hxx (K.d_xr a)).symm
      x_ξ := fun a b => (cl a).smul_right _
      y_ξ := fun a b => (cr a).smul_right _
      x_u := fun a b => Commute.zero_right _
      y_u := fun a b => Commute.zero_right _
      u_u := fun a b => Commute.zero_right _
      u_ξ := fun a b => Commute.zero_left _
      d_d := K.d_comp_d
      ξ_sq := fun a => ?_
      ξ_ξ := fun a b => ?_
      d_ξ := hdξ
      u_zero := rfl
      u_eq_zero := fun _ _ => rfl
      x_deg := fun _ => trivial
      y_deg := fun _ => trivial
      d_deg := trivial
      ξ_deg := fun _ => trivial
      u_deg := fun _ => trivial
      d_u := fun l _ => hdu l }
  · rw [smul_mul_smul_comm, hGG, smul_zero]
  · rw [smul_mul_smul_comm, smul_mul_smul_comm, hGG, smul_zero, smul_zero, neg_zero]

end Cone

/-- When the symmetric polynomials with integer coefficients take the same value on the two
families of variables, all symmetric polynomials act alike from the two sides. -/
theorem lact_eq_ract_of_map_symmetric {M : BimoduleComplex k n}
    (h : ∀ φ ψ : MvPolynomial (Fin n) ℤ →+* Module.End k M.carrier, (∀ i, φ (.X i) = M.xl i) →
      (∀ i, ψ (.X i) = M.xr i) → ∀ p : MvPolynomial (Fin n) ℤ, p.IsSymmetric → φ p = ψ p)
    (f : MvPolynomial (Fin n) k) (hf : f.IsSymmetric) : lact M f = ract M f := by
  obtain ⟨g, hg⟩ := MvPolynomial.esymmAlgHom_surjective (σ := Fin n) (n := n) k
    (le_of_eq (Fintype.card_fin _)) ⟨f, hf⟩
  have hfg : MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm _ k (i + 1)) g = f :=
    (MvPolynomial.esymmAlgHom_apply _).symm.trans (congrArg Subtype.val hg)
  have key : (lact M).comp (MvPolynomial.aeval fun i : Fin n =>
      MvPolynomial.esymm (Fin n) k (i + 1)) =
      (ract M).comp (MvPolynomial.aeval fun i : Fin n =>
        MvPolynomial.esymm (Fin n) k (i + 1)) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp only [AlgHom.comp_apply, MvPolynomial.aeval_X]
    rw [← MvPolynomial.map_esymm (Fin n) ℤ _ (Int.castRingHom k)]
    exact h ((lact M).toRingHom.comp (MvPolynomial.map _))
      ((ract M).toRingHom.comp (MvPolynomial.map _)) (fun j => by simp [lact])
      (fun j => by simp [ract]) _ (MvPolynomial.esymm_isSymmetric _ _ _)
  rw [← hfg]
  exact DFunLike.congr_fun key g

end BimoduleComplex

end Soergel
