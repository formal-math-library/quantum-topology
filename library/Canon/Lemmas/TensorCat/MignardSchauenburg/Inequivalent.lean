import Canon.Lemmas.TensorCat.MignardSchauenburg.BraidedInvariant
import Canon.Lemmas.TensorCat.MignardSchauenburg.ModularData
import Canon.TensorCat.Functor

/-!
# The centres for different inflated cocycles are not braided equivalent

For a frame of a group of order `pq`, `p` odd, the two families of simple objects of the centre
are character lines, rack sectors and orbit sectors, so the centres for `u` and `v` different
modulo `p` are not braided equivalent as soon as those families exhaust the simple objects of
the centre for `v` (`Frame.not_isBraidedEquivalent_of_exists_iso`); for `v` a square prime to
`p` they do (`Frame.not_isBraidedEquivalent`).
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace MignardSchauenburg

open groupCohomology DrinfeldCenter VecG

namespace Frame

variable {G : Type} [Group G] {p q : ℕ} [NeZero p] [NeZero q] (F : Frame G p q) (u : ℕ)

omit [NeZero q] in
/-- The function `orbitMul` of the unit of a frame is its action. -/
theorem orbitMul_n (d : ZMod p) : orbitMul F.n d = (F.act d : ZMod q) := by
  rw [orbitMul, act_apply, Units.val_pow_eq_pow_val]

/-- The matrices at lines of an object of the first family. -/
theorem centerLineMat_pObj (k m : ZMod p) (g : G) (i j : F.PIdx k) :
    centerLineMat (F.pObj u k m) g i j = (Sector.phase u k g F.proj : ℂ) *
      (if F.pMove k g i = j then (rootChar p (m * (F.coord g).2) : ℂ) else 0) :=
  Sector.centerLineMat_obj (F.pSector k m) u g i j

/-- The degrees of an object of the first family. -/
theorem centerDeg_pObj (k m : ZMod p) (i : F.PIdx k) :
    centerDeg (F.pObj u k m) i = F.elem i.1 k :=
  rfl

/-- The matrices at lines of an object of the second family. -/
theorem centerLineMat_jObj (x y : ZMod q) (g : G) (i j : ZMod p) :
    centerLineMat (F.jObj u x y) g i j = if i - (F.coord g).2 = j then
      (rootChar q ((F.act (-i) : ZMod q) * y * (F.coord g).1) : ℂ) else 0 :=
  (Sector.centerLineMat_obj (F.jSector x y) u g i j).trans
    ((congrArg (· * _) (congrArg Units.val (Sector.phase_zero u g (π := F.proj)))).trans
      ((congrArg (· * _) Units.val_one).trans (one_mul _)))

/-- The degrees of an object of the second family. -/
theorem centerDeg_jObj (x y : ZMod q) (i : ZMod p) :
    centerDeg (F.jObj u x y) i = F.elem ((F.act i : ZMod q) * x) 0 :=
  rfl

/-- The objects of the first family in the sector `0` are character lines. -/
theorem isCharLine_pObj (c : ZMod p) : IsCharLine F.proj (F.pObj u 0 c) c where
  nonempty := ⟨(⟨0, fun _ => rfl⟩ : F.PIdx 0)⟩
  subsingleton := fun (i : F.PIdx 0) (j : F.PIdx 0) => Subsingleton.elim i j
  deg := fun (i : F.PIdx 0) => (F.centerDeg_pObj u 0 c i).trans (F.coord.injective (by
    rw [coord_elem, coord_one, i.2 rfl]))
  lineMat := fun g (i : F.PIdx 0) => (F.centerLineMat_pObj u 0 c g i i).trans (by
    rw [Sector.phase_zero, Units.val_one, one_mul, if_pos (Subsingleton.elim _ _), toAdd_proj])

/-- The scalar of the self-braiding of an object of the first family. -/
def rackScalar (k m : ZMod p) : ℂ :=
  (Sector.phase u k (F.elem 0 k) F.proj : ℂ) * (rootChar p (m * k) : ℂ)

omit [NeZero q] in
/-- The `2p`-th power of the scalar of the self-braiding only sees the cocycle. -/
theorem rackScalar_pow (k m : ZMod p) :
    F.rackScalar u k m ^ (2 * p) = (rootChar p (2 * (u : ZMod p) * k ^ 2) : ℂ) := by
  have h1 : Sector.phase u k (F.elem 0 k) F.proj ^ (2 * p) =
      rootChar p (2 * (u : ZMod p) * k ^ 2) := by
    rw [Sector.phase, ← AddChar.map_nsmul_eq_pow, toAdd_proj, coord_elem, nsmul_eq_mul]
    have h := rootChar_sq_mul (p := p) (2 * (u * (k.val * k.val)))
    rw [show ((2 * p : ℕ) : ZMod (p ^ 2)) * ((u * (k.val * k.val) : ℕ) : ZMod (p ^ 2)) =
      ((p * (2 * (u * (k.val * k.val))) : ℕ) : ZMod (p ^ 2)) by push_cast; ring, h]
    push_cast [ZMod.natCast_zmod_val]
    ring_nf
  have h2 : rootChar p (m * k) ^ (2 * p) = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, Nat.cast_mul, ZMod.natCast_self, mul_zero,
      zero_mul, AddChar.map_zero_eq_one]
  rw [rackScalar, mul_pow, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, h1, h2,
    Units.val_one, mul_one]

/-- The self-braiding of an object of the first family outside the sector `0`. -/
theorem centerLineMat_pObj_self (k m : ZMod p) (i y j : F.PIdx k) :
    centerLineMat (F.pObj u k m) (F.elem y.1 k) i j =
      if j.1 = y.1 + (F.act (-k) : ZMod q) * (i.1 - y.1) then F.rackScalar u k m else 0 := by
  have hphase : Sector.phase u k (F.elem y.1 k) F.proj =
      Sector.phase u k (F.elem 0 k) F.proj := by
    simp [Sector.phase]
  have hmove : (F.pMove k (F.elem y.1 k) i).1 =
      y.1 + (F.act (-k) : ZMod q) * (i.1 - y.1) := by
    simp only [pMove, coord_elem]
    linear_combination y.1 * F.act_neg_mul k
  refine (F.centerLineMat_pObj u k m _ i j).trans ?_
  rw [hphase, coord_elem]
  by_cases h : j.1 = y.1 + (F.act (-k) : ZMod q) * (i.1 - y.1)
  · rw [if_pos (Subtype.ext (hmove.trans h.symm)), if_pos h, rackScalar]
  · rw [if_neg fun h' => h ((congrArg Subtype.val h').symm.trans hmove), mul_zero, if_neg h]

/-- The objects of the first family outside the sector `0` are rack sectors. -/
theorem isRackSector_pObj {k : ZMod p} (hk : k ≠ 0) (m : ZMod p) :
    IsRackSector F.proj (F.pObj u k m) k (F.act (-k) : ZMod q) (F.rackScalar u k m) where
  deg := fun i => (F.pSector k m).map_deg i
  exists_basis :=
    ⟨Equiv.subtypeUnivEquiv fun _ h => absurd h hk, fun (i y j : F.PIdx k) =>
      F.centerLineMat_pObj_self u k m i y j⟩

omit [NeZero p] [NeZero q] in
/-- The prime `q` of a frame is odd: the units modulo `2` are trivial. -/
theorem two_ne_zero_of_frame [hq : Fact q.Prime] (F : Frame G p q) : (2 : ZMod q) ≠ 0 := by
  intro h
  have hq2 : q = 2 := (Nat.prime_dvd_prime_iff_eq hq.out Nat.prime_two).1
    ((ZMod.natCast_eq_zero_iff 2 q).1 (by exact_mod_cast h))
  subst hq2
  exact F.ne_one (Subsingleton.elim _ _)

variable [hp : Fact p.Prime] [hq : Fact q.Prime]

omit [NeZero q] in
/-- The exponents of the self-braiding of a rack sector. -/
theorem act_neg_conditions (hp2 : p ≠ 2) (k : ZMod p) :
    (F.act k : ZMod q) ^ p = 1 ∧ -(F.act k : ZMod q) ≠ 1 := by
  have h1 : (F.act k : ZMod q) ^ p = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, ZMod.natCast_self,
      zero_mul, act_zero]
  refine ⟨h1, fun h => F.two_ne_zero_of_frame ?_⟩
  rw [neg_eq_iff_eq_neg] at h
  rw [h, (hp.out.odd_of_ne_two hp2).neg_one_pow] at h1
  linear_combination -h1

/-- The degrees and the kernel of the projection separate the basis of an object of the second
family away from `(0, 0)`. -/
theorem jObj_separated {x y : ZMod q} (hxy : (x, y) ≠ 0) {i j : ZMod p} (hne : i ≠ j) :
    centerDeg (F.jObj u x y) i ≠ centerDeg (F.jObj u x y) j ∨ ∃ g, F.proj g = 1 ∧
      centerLineMat (F.jObj u x y) g i i ≠ centerLineMat (F.jObj u x y) g j j := by
  by_cases hx : x = 0
  · refine Or.inr ⟨F.elem 1 0, ?_, fun h => ?_⟩
    · refine Multiplicative.toAdd.injective ?_
      rw [toAdd_proj, coord_elem, toAdd_one]
    have hy : y ≠ 0 := fun hy => hxy (by rw [hx, hy]; rfl)
    rw [centerLineMat_jObj, centerLineMat_jObj, coord_elem] at h
    simp only [sub_zero, if_true, mul_one] at h
    exact hne (neg_injective (F.act_injective
      (Units.ext (mul_right_cancel₀ hy (rootChar_injective (Units.ext h))))))
  · refine Or.inl fun h => hne (F.act_injective (Units.ext (mul_right_cancel₀ hx ?_)))
    rw [centerDeg_jObj, centerDeg_jObj] at h
    have h' := congrArg F.coord h
    rw [coord_elem, coord_elem] at h'
    exact congrArg Prod.fst h'

/-- The objects of the second family away from `(0, 0)` are orbit sectors. -/
theorem isOrbitSector_jObj {x y : ZMod q} (hxy : (x, y) ≠ 0) :
    IsOrbitSector F.proj F.n (F.jObj u x y) x y where
  deg := fun (i : ZMod p) =>
    Multiplicative.toAdd.injective (((F.jSector x y).map_deg i).trans toAdd_one.symm)
  exists_basis := by
    refine ⟨Equiv.refl (ZMod p), fun (i j : ZMod p) => ?_, fun g (i j : ZMod p) h => ?_,
      fun g (i j : ZMod p) h => ?_, fun (i j : ZMod p) hne => ?_⟩
    · refine (F.centerLineMat_jObj u x y _ i i).trans ?_
      have hc : F.coord (centerDeg (F.jObj u x y) j) = ((F.act j : ZMod q) * x, 0) :=
        (congrArg F.coord (F.centerDeg_jObj u x y j)).trans (F.coord_elem _ _)
      rw [hc, sub_zero, if_pos rfl]
      refine congrArg (fun t => ((rootChar q t : ℂˣ) : ℂ)) ?_
      change _ = x * y * orbitMul F.n (j - i)
      rw [orbitMul_n, sub_eq_add_neg, act_add]
      ring
    · by_contra hne
      refine h ((F.centerLineMat_jObj u x y g i j).trans (if_neg fun h' => hne ?_))
      exact h'.symm
    · refine ne_of_eq_of_ne ((F.centerLineMat_jObj u x y g i j).trans (if_pos ?_))
        (Units.ne_zero _)
      exact h.symm
    · exact F.jObj_separated u hxy hne

/-- The centres for cocycles different modulo `p` are not braided equivalent when the two
families exhaust the simple objects. -/
theorem not_isBraidedEquivalent_of_exists_iso [Finite G] (hp2 : p ≠ 2) {u v : ℕ}
    (hclass : ∀ Z : DrinfeldCenter (VecG ℂ (inflCocycle F.proj v)), Simple Z →
      (∃ k m, Nonempty (Z ≅ F.pObj v k m)) ∨
        ∃ x y, (x, y) ≠ 0 ∧ Nonempty (Z ≅ F.jObj v x y))
    (huv : (u : ZMod p) ≠ v) :
    ¬IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ (inflCocycle F.proj u)))
      (DrinfeldCenter (VecG ℂ (inflCocycle F.proj v))) := by
  rintro ⟨Φ, hΦ, hT, hE⟩
  have := hT.1
  have := hT.2.1
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hq2 := F.two_ne_zero_of_frame
  have hxy : ((1 : ZMod q), (1 : ZMod q)) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have := F.simple_pObj u 0 1
  have := F.simple_pObj u 1 0
  have := F.simple_jObj u hxy
  refine huv (natCast_eq_of_braidedEquivalence
    (fun a => ⟨F.elem 0 a.toAdd, Multiplicative.toAdd.injective (by simp)⟩)
    (orderOf_eq_prime F.pow_eq_one F.ne_one) ?_ hq2 (F.isCharLine_pObj u 1)
    (F.isRackSector_pObj u one_ne_zero 0) (F.act_neg_conditions hp2 _).1
    (F.act_neg_conditions hp2 _).2 (by rw [rackScalar_pow, one_pow, mul_one]) (one_mul 1)
    (F.isOrbitSector_jObj u hxy) (fun Z hZ => ?_) Φ)
  · refine isUnit_iff_ne_zero.2 fun h => hp2 ?_
    exact (Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).1
      ((ZMod.natCast_eq_zero_iff 2 p).1 (by exact_mod_cast h))
  rcases hclass Z hZ with ⟨k, m, e⟩ | ⟨x, y, hne, e⟩
  · by_cases hk : k = 0
    · subst hk
      exact ⟨_, e, Or.inl ⟨m, F.isCharLine_pObj v m⟩⟩
    · exact ⟨_, e, Or.inr (Or.inl ⟨k, _, _, hk, F.isRackSector_pObj v hk m,
        (F.act_neg_conditions hp2 _).1, (F.act_neg_conditions hp2 _).2, F.rackScalar_pow v k m⟩)⟩
  · exact ⟨_, e, Or.inr (Or.inr ⟨x, y, F.isOrbitSector_jObj v hne⟩)⟩

/-- The centres for two squares different and non-zero modulo `p` are not braided equivalent. -/
theorem not_isBraidedEquivalent [Finite G] (hp2 : p ≠ 2) {u s : ℕ} (hs : (s : ZMod p) ≠ 0)
    (hus : (u : ZMod p) ≠ ((s ^ 2 : ℕ) : ZMod p)) :
    ¬IsBraidedEquivalent ℂ (DrinfeldCenter (VecG ℂ (inflCocycle F.proj u)))
      (DrinfeldCenter (VecG ℂ (inflCocycle F.proj (s ^ 2)))) :=
  F.not_isBraidedEquivalent_of_exists_iso hp2
    (fun Z _ => F.exists_iso_pObj_or_jObj hp2 hs Z) hus

end Frame

end MignardSchauenburg

end TensorCat
