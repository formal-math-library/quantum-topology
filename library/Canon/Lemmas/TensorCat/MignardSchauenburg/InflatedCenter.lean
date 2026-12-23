/-
Central objects of graded vector spaces twisted by an inflated cocycle of a cyclic group.
-/
import Canon.Lemmas.AbelianCocycle.Cyclic
import Canon.Lemmas.TensorCat.GroupTheoretical.CenterOfRep
import Canon.Lemmas.TensorCat.VecG.Comap

/-!
# The centre of `Vec_G^ω` for a cocycle inflated from a cyclic group

For a homomorphism `π` from `G` to the cyclic group of order `n` and `ζ` with `ζ ^ (n * n) = 1`,
`inflatedCocycle π ζ hζ` is the 3-cocycle `(x, y, z) ↦ ζ ^ (n * [x] * ⌊([y] + [z]) / n⌋)`.
A degree map `deg : ι → G` and a representation `N` of `G` by matrices on `ι` that moves degrees
by conjugation give the central object `inflatedObj`, whose half-braiding at the line of degree
`g` is `N g` with the row of `i` multiplied by `ζ ^ ([deg i] * [g])`. Neither these data nor the
morphisms between the objects depend on `ζ`.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

open DrinfeldCenter ToricCenter

variable {k : Type u} [CommRing k] {G : Type v} [Group G] {n : ℕ} [NeZero n]

section Scalars

/-- The associator scalars of the cyclic group satisfy the cocycle equation as soon as
`ξ ^ (n * n) = 1`. -/
theorem isMulCocycle₃_cyclicAssoc {A : Type*} [CommGroup A] (ξ : A) (h : ξ ^ (n * n) = 1) :
    IsMulCocycle₃B (cyclicAssoc (n := n) ξ) := by
  intro a b c d
  simp only [cyclicAssoc, ← pow_add]
  have hab := val_toAdd_mul a b
  have hcarry := carry_add_carry b c d
  refine (pow_eq_pow_of_eq_add h
    (((a.toAdd.val + b.toAdd.val) / n) * ((c.toAdd.val + d.toAdd.val) / n)) ?_).symm
  linear_combination (n * a.toAdd.val) * hcarry +
    (n * ((c.toAdd.val + d.toAdd.val) / n)) * hab.symm

variable (π : G →* Multiplicative (ZMod n)) (ζ : kˣ) (hζ : ζ ^ (n * n) = 1)

/-- The inflation along `π` of the 3-cocycle of `ζ` on the cyclic group. -/
def inflatedCocycle : mulCocycles₃ G kˣ :=
  mulCocycles₃.comap π ⟨cyclicAssoc ζ, mem_mulCocycles₃.2 (isMulCocycle₃_cyclicAssoc ζ hζ)⟩

/-- The scalar of the half-braiding of a line of degree `d` at the line of degree `g`. -/
def inflatedScalar (d g : G) : kˣ :=
  cyclicBraid ζ (π d) (π g)

/-- The value of the inflated cocycle. -/
theorem inflatedCocycle_apply (x y z : G) :
    (inflatedCocycle π ζ hζ).1 x y z = cyclicAssoc ζ (π x) (π y) (π z) := rfl

/-- The inflated cocycle is symmetric in its last two arguments. -/
theorem inflatedCocycle_swap (x y z : G) :
    (inflatedCocycle π ζ hζ).1 x y z = (inflatedCocycle π ζ hζ).1 x z y := by
  simp only [inflatedCocycle_apply, cyclicAssoc]
  rw [Nat.add_comm]

/-- The inflated cocycle depends only on the image of its arguments. -/
theorem inflatedCocycle_congr {x y z x' y' z' : G} (hx : π x = π x') (hy : π y = π y')
    (hz : π z = π z') :
    (inflatedCocycle π ζ hζ).1 x y z = (inflatedCocycle π ζ hζ).1 x' y' z' := by
  simp only [inflatedCocycle_apply, hx, hy, hz]

/-- The inflated cocycle is `1` when its first argument is in the kernel. -/
theorem inflatedCocycle_of_map_eq_one_left {x : G} (hx : π x = 1) (y z : G) :
    (inflatedCocycle π ζ hζ).1 x y z = 1 := by
  simp [inflatedCocycle_apply, cyclicAssoc, hx]

/-- The inflated cocycle is `1` when its middle argument is in the kernel. -/
theorem inflatedCocycle_of_map_eq_one_mid {y : G} (hy : π y = 1) (x z : G) :
    (inflatedCocycle π ζ hζ).1 x y z = 1 := by
  simp [inflatedCocycle_apply, cyclicAssoc, hy, Nat.div_eq_of_lt (ZMod.val_lt _)]

/-- The normalisation of the inflated cocycle is trivial. -/
theorem lineNorm_inflatedCocycle (g : G) : lineNorm (inflatedCocycle π ζ hζ) g = 1 := by
  rw [lineNorm, inflatedCocycle_of_map_eq_one_left π ζ hζ (map_one π),
    inflatedCocycle_of_map_eq_one_mid π ζ hζ (map_one π), one_mul]

omit [NeZero n] in
/-- The scalar depends only on the image of its arguments. -/
theorem inflatedScalar_congr {d d' g g' : G} (hd : π d = π d') (hg : π g = π g') :
    inflatedScalar π ζ d g = inflatedScalar π ζ d' g' := by
  simp only [inflatedScalar, hd, hg]

/-- The failure of the scalar to be multiplicative is the value of the cocycle. -/
theorem inflatedScalar_mul (d g h : G) :
    inflatedScalar π ζ d (g * h) * (inflatedCocycle π ζ hζ).1 d g h =
      inflatedScalar π ζ d g * inflatedScalar π ζ d h := by
  simp only [inflatedScalar, inflatedCocycle_apply, map_mul, cyclicAssoc, cyclicBraid, ← pow_add]
  congr 1
  linear_combination (π d).toAdd.val * val_toAdd_mul (π g) (π h)

end Scalars

variable (π : G →* Multiplicative (ZMod n)) (ζ : kˣ) (hζ : ζ ^ (n * n) = 1)
  {ι : Type} [Fintype ι] [DecidableEq ι] (deg : ι → G) (N : G →* Matrix ι ι k)
  (hN : ∀ g i j, deg i * g ≠ g * deg j → N g i j = 0)

omit [NeZero n] in
include hN in
/-- A non-zero entry joins degrees with the same image in the cyclic group. -/
theorem map_deg_eq_of_apply_ne_zero {g : G} {i j : ι} (h : N g i j ≠ 0) :
    π (deg i) = π (deg j) := by
  have h' := congrArg π (not_imp_comm.1 (hN g i j) h)
  rw [map_mul, map_mul, mul_comm] at h'
  exact mul_left_cancel h'

/-- The underlying object of an inflated central object. -/
abbrev inflatedUnderlying : VecG k (inflatedCocycle π ζ hζ) :=
  Obj.of k (inflatedCocycle π ζ hζ) ι deg

/-- The entries of the exchange of an inflated central object with `U`. -/
noncomputable def inflatedExchange (U : VecG k (inflatedCocycle π ζ hζ)) :
    Matrix (ι × U.ι) (U.ι × ι) k :=
  Matrix.of fun p q => if p.2 = q.1 then
    (inflatedScalar π ζ (deg p.1) (U.deg p.2) : k) * N (U.deg p.2) p.1 q.2 else 0

/-- The entries of the inverse exchange. -/
noncomputable def inflatedExchangeInv (U : VecG k (inflatedCocycle π ζ hζ)) :
    Matrix (U.ι × ι) (ι × U.ι) k :=
  Matrix.of fun q p => if q.1 = p.2 then
    (((inflatedScalar π ζ (deg p.1) (U.deg q.1))⁻¹ : kˣ) : k) * N (U.deg q.1)⁻¹ q.2 p.1 else 0

/-- The exchange of an inflated central object with `U`. -/
noncomputable def inflatedExchangeIso (U : VecG k (inflatedCocycle π ζ hζ)) :
    inflatedUnderlying π ζ hζ deg ⊗ U ≅ U ⊗ inflatedUnderlying π ζ hζ deg where
  hom := ofMat (inflatedExchange π ζ hζ deg N U) (by
    rintro ⟨i, u⟩ ⟨u', j⟩ h
    simp only [inflatedExchange, Matrix.of_apply]
    split_ifs with hu
    · subst hu
      rw [hN _ _ _ h, mul_zero]
    · rfl)
  inv := ofMat (inflatedExchangeInv π ζ hζ deg N U) (by
    rintro ⟨u, a⟩ ⟨i, u'⟩ h
    simp only [inflatedExchangeInv, Matrix.of_apply]
    split_ifs with hu
    · subst hu
      rw [hN _ _ _ fun e => h ?_, mul_zero]
      change U.deg u * deg a = deg i * U.deg u
      rw [mul_inv_eq_iff_eq_mul] at e
      rw [e]
      group
    · rfl)
  hom_inv_id := hom_ext fun p q => by
    obtain ⟨i, u⟩ := p
    obtain ⟨j, w⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_id_apply _ _ _).symm
    simp only [mat_ofMat, inflatedExchange, inflatedExchangeInv, Matrix.of_apply, ite_mul, zero_mul,
      Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    by_cases huw : u = w
    · subst huw
      simp only [if_true]
      calc _ = ((inflatedScalar π ζ (deg i) (U.deg u) *
              (inflatedScalar π ζ (deg j) (U.deg u))⁻¹ : kˣ) : k) *
            (N (U.deg u) * N (U.deg u)⁻¹) i j := by
            rw [Matrix.mul_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            push_cast
            ring
        _ = _ := by
            rw [← map_mul, mul_inv_cancel, map_one, Matrix.one_apply]
            by_cases hij : i = j
            · subst hij
              simp
            · rw [if_neg hij, mul_zero]
              exact (if_neg fun h => hij (congrArg Prod.fst h)).symm
    · refine Eq.trans ?_ (if_neg fun h => huw (congrArg Prod.snd h)).symm
      simp [huw]
  inv_hom_id := hom_ext fun q p => by
    obtain ⟨w, j⟩ := q
    obtain ⟨u, i⟩ := p
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_id_apply _ _ _).symm
    simp only [mat_ofMat, inflatedExchange, inflatedExchangeInv, Matrix.of_apply]
    by_cases huw : w = u
    · subst huw
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      calc _ = (N (U.deg w)⁻¹ * N (U.deg w)) j i := by
            rw [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun a _ => ?_
            calc _ = (((inflatedScalar π ζ (deg a) (U.deg w))⁻¹ *
                    inflatedScalar π ζ (deg a) (U.deg w) : kˣ) : k) *
                  (N (U.deg w)⁻¹ j a * N (U.deg w) a i) := by push_cast; ring
              _ = _ := by rw [inv_mul_cancel, Units.val_one, one_mul]
        _ = _ := by
            rw [← map_mul, inv_mul_cancel, map_one, Matrix.one_apply]
            by_cases hij : j = i
            · rw [if_pos hij]
              exact (if_pos (congrArg (Prod.mk w) hij)).symm
            · rw [if_neg hij]
              exact (if_neg fun h => hij (congrArg Prod.snd h)).symm
    · refine Eq.trans ?_ (if_neg fun h => huw (congrArg Prod.fst h)).symm
      simp [huw]

/-- The entries of the exchange. -/
theorem mat_inflatedExchangeIso (U : VecG k (inflatedCocycle π ζ hζ)) (i : ι) (u u' : U.ι)
    (j : ι) :
    mat (inflatedExchangeIso π ζ hζ deg N hN U).hom (i, u) (u', j) =
      if u = u' then (inflatedScalar π ζ (deg i) (U.deg u) : k) * N (U.deg u) i j else 0 := rfl

/-- The half-braiding of an inflated central object. -/
noncomputable def inflatedHalfBraiding : HalfBraiding (inflatedUnderlying π ζ hζ deg) where
  β := inflatedExchangeIso π ζ hζ deg N hN
  monoidal U U' := hom_ext fun p q => by
    obtain ⟨i, u, u'⟩ := p
    obtain ⟨⟨w, w'⟩, j⟩ := q
    refine (mat_inflatedExchangeIso π ζ hζ deg N hN (U ⊗ U') i (u, u') (w, w') j).trans ?_
    refine Eq.trans ?_ (mat_associator_inv_comp _ _ _ _ _ _).symm
    refine Eq.trans ?_ (congrArg (_ * ·) (mat_comp_tensor₃_apply U
      (inflatedUnderlying π ζ hζ deg) U' _ _ _ _).symm)
    have h1 : ∀ (a : U.ι) (b : ι) (c : U'.ι),
        mat ((inflatedExchangeIso π ζ hζ deg N hN U).hom ▷ U') ((i, u), u') ((a, b), c) *
          mat ((α_ U (inflatedUnderlying π ζ hζ deg) U').hom ≫
            U ◁ (inflatedExchangeIso π ζ hζ deg N hN U').hom ≫
            (α_ U U' (inflatedUnderlying π ζ hζ deg)).inv) ((a, b), c) ((w, w'), j) =
        (if u' = c then 1 else 0) *
          (if u = a then (inflatedScalar π ζ (deg i) (U.deg u) : k) * N (U.deg u) i b else 0) *
          (((inflatedCocycle π ζ hζ).1 (U.deg a) (deg b) (U'.deg c) : k) *
            ((if a = w then 1 else 0) * (if c = w' then
              (inflatedScalar π ζ (deg b) (U'.deg c) : k) * N (U'.deg c) b j else 0) *
            ((((inflatedCocycle π ζ hζ).1 (U.deg w) (U'.deg w') (deg j))⁻¹ : kˣ) : k))) := by
      intro a b c
      refine congrArg₂ (· * ·) ?_ ?_
      · exact ((mat_whiskerRight_apply (inflatedExchangeIso π ζ hζ deg N hN U).hom U' (i, u)
          (a, b) u' c).trans (congrArg (· * _)
            (mat_inflatedExchangeIso π ζ hζ deg N hN U i u a b))).trans (mul_comm _ _)
      · refine (mat_associator_hom_comp _ _ _ _ _ _).trans (congrArg (_ * ·) ?_)
        refine (mat_comp_associator_inv _ _ _ _ _ _).trans (congrArg (· * _) ?_)
        exact (mat_whiskerLeft_apply U (inflatedExchangeIso π ζ hζ deg N hN U').hom a w (b, c)
          (w', j)).trans (congrArg (_ * ·) (mat_inflatedExchangeIso π ζ hζ deg N hN U' b c w' j))
    simp only [h1]
    by_cases hw : u = w
    swap
    · refine (if_neg fun h => hw (congrArg Prod.fst h)).trans ?_
      simp [hw]
    subst hw
    by_cases hw' : u' = w'
    swap
    · refine (if_neg fun h => hw' (congrArg Prod.snd h)).trans ?_
      simp [hw']
    subst hw'
    refine (if_pos rfl).trans ?_
    change (inflatedScalar π ζ (deg i) (U.deg u * U'.deg u') : k) *
      N (U.deg u * U'.deg u') i j = _
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, Finset.mul_sum]
    rw [map_mul N, Matrix.mul_apply, Finset.mul_sum, Finset.sum_comm (γ := U.ι)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_eq_single u (fun a ha => by simp [ha]),
      Fintype.sum_eq_single u' (fun c hc => by simp [hc])]
    simp only [if_true]
    change _ = ((((inflatedCocycle π ζ hζ).1 (deg i) (U.deg u) (U'.deg u'))⁻¹ : kˣ) : k) * _
    by_cases hb : N (U.deg u) i b = 0
    · simp [hb]
    by_cases hj : N (U'.deg u') b j = 0
    · simp [hj]
    have hib := map_deg_eq_of_apply_ne_zero π deg N hN hb
    have hbj := map_deg_eq_of_apply_ne_zero π deg N hN hj
    rw [inflatedScalar_congr π ζ (d := deg b) hib.symm rfl,
      inflatedCocycle_congr π ζ hζ (x := U.deg u) (y := deg b) (z := U'.deg u') rfl
        (hib.symm) rfl,
      inflatedCocycle_congr π ζ hζ (x := U.deg u) (y := U'.deg u') (z := deg j) rfl rfl
        (hib.trans hbj).symm,
      inflatedCocycle_swap π ζ hζ (U.deg u) (U'.deg u') (deg i),
      eq_mul_inv_of_mul_eq (inflatedScalar_mul π ζ hζ (deg i) (U.deg u) (U'.deg u'))]
    calc _ = ((inflatedScalar π ζ (deg i) (U.deg u) * inflatedScalar π ζ (deg i) (U'.deg u') *
            ((inflatedCocycle π ζ hζ).1 (deg i) (U.deg u) (U'.deg u'))⁻¹ *
            ((inflatedCocycle π ζ hζ).1 (U.deg u) (deg i) (U'.deg u') *
              ((inflatedCocycle π ζ hζ).1 (U.deg u) (deg i) (U'.deg u'))⁻¹) : kˣ) : k) *
          (N (U.deg u) i b * N (U'.deg u') b j) := by rw [mul_inv_cancel, mul_one]
      _ = _ := by push_cast; ring
  naturality {U U'} f := hom_ext fun p q => by
    obtain ⟨i, u⟩ := p
    obtain ⟨u', j⟩ := q
    refine (mat_comp_tensor_apply _ _ _ _ _ _).trans ?_
    refine Eq.trans ?_ (mat_comp_tensor_apply _ _ _ _ _ _).symm
    simp only [mat_whiskerLeft_apply, mat_whiskerRight_apply, mat_inflatedExchangeIso]
    simp only [ite_mul, mul_ite, zero_mul, mul_zero, one_mul, mul_one, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    by_cases hd : U.deg u = U'.deg u'
    · rw [hd, mul_comm]
    · rw [mat_eq_zero f hd, zero_mul, mul_zero]

/-- The central object of a degree map and a representation moving degrees by conjugation. -/
noncomputable def inflatedObj : DrinfeldCenter (VecG k (inflatedCocycle π ζ hζ)) :=
  DrinfeldCenter.mk (inflatedUnderlying π ζ hζ deg) (inflatedHalfBraiding π ζ hζ deg N hN)

/-- The matrices at lines of an inflated central object. -/
theorem centerLineMat_inflatedObj (g : G) (i j : ι) :
    centerLineMat (inflatedObj π ζ hζ deg N hN) g i j =
      (inflatedScalar π ζ (deg i) g : k) * N g i j :=
  (mat_inflatedExchangeIso π ζ hζ deg N hN (single k _ g) i PUnit.unit PUnit.unit j).trans
    (if_pos rfl)

end VecG

end TensorCat
