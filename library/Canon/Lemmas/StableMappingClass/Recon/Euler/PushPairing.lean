/-
Classes over a point push detected on tori.
-/
import Canon.Lemmas.StableMappingClass.Recon.Euler.PushClass

/-!
# Classes over a point push, detected on tori

The bundle over a point push `θ` along `a` is the product of the fibre with the powers of the
central element `ζ = (a⁻¹, θ)`.  So a class of degree two on it is pulled back from the fibre as
soon as its pairing with the torus of each loop `v` and `ζ` vanishes.  The pairing of commuting
elements is unchanged by conjugation and changes sign with either element inverted.

## Main definitions

* `StableMappingClass.Recon.torusValue`: the pairing of a two-cochain with two elements.

## Main results

* `StableMappingClass.Recon.map_pushBundle_eq_of_torusValue`: the criterion.
-/

open CategoryTheory groupCohomology
open Surface (surfaceGroup)
open Surface.Johnson (wordStabilizer)
open StableMappingClass.Kappa

noncomputable section

namespace StableMappingClass.Recon

variable {R : Type} [CommRing R] {G : Type} [Group G]

/-- The value of a two-cochain on the torus of two elements. -/
def torusValue (f : (Fin 2 → G) → R) (p q : G) : R :=
  f ![p, q] - f ![q, p]

/-- The equation of a two-cocycle. -/
theorem cocycle_eq {f : (Fin 2 → G) → R}
    (hf : inhomogeneousCochains.d (Rep.trivial R G R) 2 f = 0) (x y z : G) :
    f ![y, z] + f ![x, y * z] = f ![x * y, z] + f ![x, y] := by
  have h := congrFun hf ![x, y, z]
  rw [d_two_apply] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h
  change _ = (0 : R) at h
  linear_combination h

/-- The value is additive among the elements commuting with the other one. -/
theorem torusValue_mul {f : (Fin 2 → G) → R}
    (hf : inhomogeneousCochains.d (Rep.trivial R G R) 2 f = 0) {p q q' : G} (h : Commute p q)
    (h' : Commute p q') : torusValue f p (q * q') = torusValue f p q + torusValue f p q' := by
  have e1 := cocycle_eq hf p q q'
  have e2 := cocycle_eq hf q p q'
  have e3 := cocycle_eq hf q q' p
  rw [h.eq] at e1
  rw [h'.eq] at e2
  simp only [torusValue]
  linear_combination e1 - e2 + e3

/-- The value changes sign with the second element inverted. -/
theorem torusValue_inv {f : (Fin 2 → G) → R}
    (hf : inhomogeneousCochains.d (Rep.trivial R G R) 2 f = 0) {p q : G} (h : Commute p q) :
    torusValue f p q⁻¹ = -torusValue f p q := by
  have h0 : torusValue f p 1 = 0 := by
    have := torusValue_mul hf (Commute.one_right p) (Commute.one_right p)
    rw [mul_one] at this
    linear_combination -this
  have := torusValue_mul hf h h.inv_right
  rw [mul_inv_cancel, h0] at this
  linear_combination -this

omit [Group G] in
/-- The value changes sign with the elements exchanged. -/
theorem torusValue_swap (f : (Fin 2 → G) → R) (p q : G) :
    torusValue f q p = -torusValue f p q :=
  (neg_sub _ _).symm

/-- The value is unchanged by conjugation. -/
theorem torusValue_conj {f : (Fin 2 → G) → R}
    (hf : inhomogeneousCochains.d (Rep.trivial R G R) 2 f = 0) (c : G) {p q : G}
    (h : Commute p q) :
    torusValue f (c * p * c⁻¹) (c * q * c⁻¹) = torusValue f p q := by
  have e1 := cocycle_eq hf c p q
  have e2 := cocycle_eq hf c q p
  have e3 := cocycle_eq hf (c * p * c⁻¹) (c * q * c⁻¹) c
  have e4 := cocycle_eq hf (c * q * c⁻¹) (c * p * c⁻¹) c
  have e5 := cocycle_eq hf (c * p * c⁻¹) c q
  have e6 := cocycle_eq hf (c * q * c⁻¹) c p
  simp only [inv_mul_cancel_right] at e3 e4 e5 e6
  have h1 : c * p * c⁻¹ * (c * q * c⁻¹) = c * (p * q) * c⁻¹ := by group
  have h2 : c * q * c⁻¹ * (c * p * c⁻¹) = c * (p * q) * c⁻¹ := by rw [h.eq]; group
  rw [h1] at e3
  rw [h2] at e4
  rw [← h.eq] at e2
  simp only [torusValue]
  linear_combination -e1 + e2 - e3 + e4 + e5 - e6

/-- Some function on the integers has prescribed differences. -/
theorem exists_sub_eq (d : ℤ → R) : ∃ c : ℤ → R, ∀ n, c (n + 1) - c n = d n := by
  refine ⟨fun n => match n with
    | Int.ofNat m => ∑ k ∈ Finset.range m, d k
    | Int.negSucc m => -∑ k ∈ Finset.range (m + 1), d (Int.negSucc k), fun n => ?_⟩
  rcases n with m | m
  · show (∑ k ∈ Finset.range (m + 1), d k) - _ = _
    simp [Finset.sum_range_succ]
  · rcases m with _ | m
    · show (∑ k ∈ Finset.range 0, d k) - _ = _
      simp
    · show (-∑ k ∈ Finset.range (m + 1), d (Int.negSucc k)) - _ = _
      simp [Finset.sum_range_succ _ (m + 1)]

/-- A two-cocycle of a group which is the product of a subgroup with a central infinite cyclic
one, zero on the subgroup and on its tori with the generator, is a coboundary. -/
theorem exists_primitive_of_torusValue {N : Type} [Group N] (i : N →* G) (r : G →* N)
    (ε : G →* Multiplicative ℤ) (ζ : G) (hri : ∀ u, r (i u) = u) (hεi : ∀ u, ε (i u) = 1)
    (hrζ : r ζ = 1) (hεζ : ε ζ = Multiplicative.ofAdd 1) (hc : ∀ u, Commute (i u) ζ)
    (hdec : ∀ y, y = i (r y) * ζ ^ (ε y).toAdd) {f : (Fin 2 → G) → R}
    (hf : inhomogeneousCochains.d (Rep.trivial R G R) 2 f = 0)
    (hN : ∀ u u', f ![i u, i u'] = 0) (hT : ∀ u, torusValue f (i u) ζ = 0) :
    ∃ h : (Fin 1 → G) → R, inhomogeneousCochains.d (Rep.trivial R G R) 1 h = f := by
  have h11 : f ![1, 1] = 0 := by simpa using hN 1 1
  have hl : ∀ y, f ![1, y] = 0 := fun y => by
    have := cocycle_eq hf 1 1 y
    rw [one_mul, one_mul] at this
    linear_combination this + h11
  have hr : ∀ y, f ![y, 1] = 0 := fun y => by
    have := cocycle_eq hf y 1 1
    rw [one_mul, mul_one] at this
    linear_combination -this + h11
  have hT' : ∀ u (n : ℤ), f ![ζ ^ n, i u] = f ![i u, ζ ^ n] := fun u n => by
    suffices torusValue f (i u) (ζ ^ n) = 0 by
      simp only [torusValue] at this
      linear_combination -this
    induction n with
    | zero => simp [torusValue, hl, hr]
    | succ m ih =>
      rw [zpow_add_one, torusValue_mul hf ((hc u).zpow_right _) (hc u), ih, hT u, add_zero]
    | pred m ih =>
      rw [zpow_sub_one, torusValue_mul hf ((hc u).zpow_right _) (hc u).inv_right, ih,
        torusValue_inv hf (hc u), hT u, neg_zero, add_zero]
  obtain ⟨c₀, hc₀⟩ := exists_sub_eq fun n => -f ![ζ ^ n, ζ]
  let c : ℤ → R := fun n => c₀ n - c₀ 0 - n * (c₀ 1 - c₀ 0)
  have hc1 : c 1 = 0 := by simp [c]
  have hcs : ∀ n, c (n + 1) = c n - f ![ζ ^ n, ζ] := fun n => by
    have e1 := hc₀ n
    have e0 := hc₀ 0
    rw [zero_add, zpow_zero, hl, neg_zero, sub_eq_zero] at e0
    simp only [c, e0, sub_self, mul_zero, sub_zero]
    linear_combination e1
  have hc0 : c 0 = 0 := by simp [c]
  have hcadd : ∀ n m, c m - c (n + m) + c n = f ![ζ ^ n, ζ ^ m] := fun n m => by
    induction m with
    | zero => simp [hc0, hr]
    | succ m ih =>
      have e := cocycle_eq hf (ζ ^ n) (ζ ^ (m : ℤ)) ζ
      rw [← zpow_add, ← zpow_add_one] at e
      rw [show n + ((m : ℤ) + 1) = n + m + 1 by ring, hcs, hcs]
      linear_combination ih - e
    | pred m ih =>
      have e := cocycle_eq hf (ζ ^ n) (ζ ^ (-(m : ℤ) - 1)) ζ
      rw [← zpow_add, ← zpow_add_one, sub_add_cancel] at e
      have s1 := hcs (-(m : ℤ) - 1)
      have s2 := hcs (n + (-(m : ℤ) - 1))
      rw [sub_add_cancel] at s1
      rw [show n + (-(m : ℤ) - 1) + 1 = n + -(m : ℤ) by ring] at s2
      linear_combination ih - s1 + s2 + e
  refine ⟨fun y => -f ![i (r (y 0)), ζ ^ (ε (y 0)).toAdd] + c (ε (y 0)).toAdd, ?_⟩
  funext x
  rw [d_one_apply fun y => -f ![i (r y), ζ ^ (ε y).toAdd] + c (ε y).toAdd]
  obtain ⟨u, n, hx0⟩ : ∃ u n, x 0 = i u * ζ ^ n := ⟨_, _, hdec _⟩
  obtain ⟨u', m, hx1⟩ : ∃ u' m, x 1 = i u' * ζ ^ m := ⟨_, _, hdec _⟩
  have hr' : ∀ v (k : ℤ), r (i v * ζ ^ k) = v := fun v k => by
    rw [map_mul, map_zpow, hri, hrζ, one_zpow, mul_one]
  have hε' : ∀ v (k : ℤ), (ε (i v * ζ ^ k)).toAdd = k := fun v k => by
    rw [map_mul, map_zpow, hεi, hεζ, one_mul, toAdd_zpow, toAdd_ofAdd, smul_eq_mul, mul_one]
  have hprod : x 0 * x 1 = i (u * u') * ζ ^ (n + m) := by
    rw [hx0, hx1, mul_assoc, ← mul_assoc (ζ ^ n), ((hc u').zpow_right n).symm.eq, map_mul,
      zpow_add]
    group
  have hx : x = ![x 0, x 1] := funext fun j => by fin_cases j <;> rfl
  conv_rhs => rw [hx]
  rw [hprod, hx0, hx1]
  simp only [hr', hε']
  have hm : ζ ^ n * (i u' * ζ ^ m) = i u' * ζ ^ (n + m) := by
    rw [← mul_assoc, ((hc u').zpow_right n).symm.eq, mul_assoc, ← zpow_add]
  have C1 := cocycle_eq hf (i u) (ζ ^ n) (i u' * ζ ^ m)
  rw [hm] at C1
  have C2 := cocycle_eq hf (i u) (i u') (ζ ^ (n + m))
  rw [hN, ← map_mul] at C2
  have C3 := cocycle_eq hf (ζ ^ n) (i u') (ζ ^ m)
  rw [← ((hc u').zpow_right n).eq] at C3
  have C4 := cocycle_eq hf (i u') (ζ ^ n) (ζ ^ m)
  rw [← zpow_add] at C4
  linear_combination C1 - C2 + C4 - C3 - hT' u' n + hcadd n m

/-- On a product of a subgroup with a central infinite cyclic one, a class pulled back from a
larger group comes from the subgroup when its values on the tori with the generator vanish. -/
theorem map_eq_map_of_torusValue {N E : Type} [Group N] [Group E] (i : N →* G) (r : G →* N)
    (ε : G →* Multiplicative ℤ) (ζ : G) (hri : ∀ u, r (i u) = u) (hεi : ∀ u, ε (i u) = 1)
    (hrζ : r ζ = 1) (hεζ : ε ζ = Multiplicative.ofAdd 1) (hc : ∀ u, Commute (i u) ζ)
    (hdec : ∀ y, y = i (r y) * ζ ^ (ε y).toAdd) (P : G →* E) (j : N →* E)
    (hPi : ∀ u, P (i u) = j u) (z : cocycles (Rep.trivial R E R) 2)
    (hz : ∀ u, torusValue (iCocycles (Rep.trivial R E R) 2 z) (j u) (P ζ) = 0) :
    groupCohomology.map (A := Rep.trivial R E R) (B := Rep.trivial R G R) P (𝟙 _) 2 (π _ 2 z) =
      groupCohomology.map (A := Rep.trivial R N R) (B := Rep.trivial R G R) r (𝟙 _) 2
        (groupCohomology.map (A := Rep.trivial R E R) (B := Rep.trivial R N R) j (𝟙 _) 2
          (π _ 2 z)) := by
  obtain ⟨z₀, hz₀, hz₀x⟩ := map_π P z
  obtain ⟨zf, hzf, hzfx⟩ := map_π j z
  obtain ⟨z₁, hz₁, hz₁x⟩ := map_π r zf
  refine hz₀.trans (Eq.trans ?_ ((congrArg _ hzf).trans hz₁).symm)
  have hl : ∀ p q, iCocycles (Rep.trivial R G R) 2 z₀ ![p, q] =
      iCocycles (Rep.trivial R E R) 2 z ![P p, P q] := fun p q =>
    (hz₀x _).trans (congrArg _ (funext fun t => by fin_cases t <;> rfl))
  have hlf : ∀ p q, iCocycles (Rep.trivial R N R) 2 zf ![p, q] =
      iCocycles (Rep.trivial R E R) 2 z ![j p, j q] := fun p q =>
    (hzfx _).trans (congrArg _ (funext fun t => by fin_cases t <;> rfl))
  have hl' : ∀ p q, iCocycles (Rep.trivial R G R) 2 z₁ ![p, q] =
      iCocycles (Rep.trivial R E R) 2 z ![j (r p), j (r q)] := fun p q => by
    rw [← hlf]
    exact (hz₁x _).trans (congrArg _ (funext fun t => by fin_cases t <;> rfl))
  obtain ⟨h, hh⟩ := exists_primitive_of_torusValue i r ε ζ hri hεi hrζ hεζ hc hdec
    (f := iCocycles (Rep.trivial R G R) 2 z₀ - iCocycles (Rep.trivial R G R) 2 z₁)
    (by rw [map_sub, TrivialCup.d_iCocycles, TrivialCup.d_iCocycles, sub_zero])
    (fun u u' => by rw [Pi.sub_apply, hl, hl', hPi, hPi, hri, hri, sub_self])
    (fun u => by
      have e0 := hz u
      simp only [torusValue] at e0 ⊢
      have c1 := cocycle_eq (TrivialCup.d_iCocycles z) (j u) 1 1
      have c2 := cocycle_eq (TrivialCup.d_iCocycles z) 1 1 (j u)
      rw [one_mul, mul_one] at c1
      rw [one_mul, one_mul] at c2
      simp only [Pi.sub_apply, hl, hl', hPi, hri, hrζ, map_one]
      linear_combination e0 + c1 + c2)
  exact π_eq_of_sub_eq_d h hh.symm

variable {g : ℕ}

/-- **A class over a point push is pulled back from the fibre when its values on the tori of a
loop and the push vanish.** -/
theorem map_pushBundle_eq_of_torusValue {θ : wordStabilizer g} {a : surfaceGroup g}
    (hθ : pointedAct g θ = MulAut.conj a)
    (z : cocycles (Rep.trivial R (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) R)
      2)
    (hz : ∀ v, torusValue (iCocycles (Rep.trivial R _ R) 2 z) (SemidirectProduct.inl v)
      ⟨a⁻¹, θ⟩ = 0) :
    groupCohomology.map
        (A := Rep.trivial R (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) R)
        (B := Rep.trivial R (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) R)
        (pushBundle θ) (𝟙 _) 2 (π _ 2 z) =
      groupCohomology.map (A := Rep.trivial R (surfaceGroup g) R)
        (B := Rep.trivial R (SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ))) R)
        (pushRetraction hθ) (𝟙 _) 2
        (groupCohomology.map
          (A := Rep.trivial R (SurfaceBundle (closedAction (MonoidHom.id (wordStabilizer g)))) R)
          (B := Rep.trivial R (surfaceGroup g) R) SemidirectProduct.inl (𝟙 _) 2 (π _ 2 z)) := by
  let ι : surfaceGroup g →* SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ)) :=
    SemidirectProduct.inl
  let ζ : SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ)) :=
    ⟨a⁻¹, Multiplicative.ofAdd 1⟩
  have hθ1 : zpowersHom (wordStabilizer g) θ (Multiplicative.ofAdd 1) = θ := by simp
  have hrι : ∀ u, pushRetraction hθ (ι u) = u := fun u => by simp [pushRetraction, ι]
  have hrζ : pushRetraction hθ ζ = 1 := by
    show a⁻¹ * zpowersHom (surfaceGroup g) a (Multiplicative.ofAdd 1) = 1
    simp
  have hcomm : ∀ u, Commute (ι u) ζ := fun u => by
    refine SemidirectProduct.ext ?_ (mul_comm _ _)
    show u * pointedAct g (zpowersHom (wordStabilizer g) θ 1) a⁻¹ =
      a⁻¹ * pointedAct g (zpowersHom (wordStabilizer g) θ (Multiplicative.ofAdd 1)) u
    rw [map_one, map_one, MulAut.one_apply, hθ1, hθ, MulAut.conj_apply]
    group
  have hdec : ∀ y : SurfaceBundle (closedAction (zpowersHom (wordStabilizer g) θ)),
      y = ι (pushRetraction hθ y) * ζ ^ (SemidirectProduct.rightHom y).toAdd := fun y => by
    have h2 : SemidirectProduct.rightHom (ζ ^ (SemidirectProduct.rightHom y).toAdd) =
        SemidirectProduct.rightHom y := by
      rw [map_zpow]
      exact Multiplicative.toAdd.injective (by simp [ζ])
    have h1 : pushRetraction hθ (ι (pushRetraction hθ y) *
        ζ ^ (SemidirectProduct.rightHom y).toAdd) = pushRetraction hθ y := by
      rw [map_mul, map_zpow, hrι, hrζ, one_zpow, mul_one]
    have h3 : SemidirectProduct.rightHom (ι (pushRetraction hθ y) *
        ζ ^ (SemidirectProduct.rightHom y).toAdd) = SemidirectProduct.rightHom y := by
      rw [map_mul, h2, SemidirectProduct.rightHom_inl, one_mul]
    refine SemidirectProduct.ext ?_ h3.symm
    have h4 : ∀ w, pushRetraction hθ w = w.left *
        zpowersHom (surfaceGroup g) a (SemidirectProduct.rightHom w) := fun _ => rfl
    replace h1 := (h4 _).symm.trans (h1.trans (h4 y))
    rw [h3] at h1
    exact (mul_right_cancel h1).symm
  have hb : ∀ u, pushBundle θ (ι u) = SemidirectProduct.inl u := fun u =>
    SemidirectProduct.ext rfl (map_one _)
  have hbζ : pushBundle θ ζ = ⟨a⁻¹, θ⟩ := SemidirectProduct.ext rfl hθ1
  refine map_eq_map_of_torusValue ι (pushRetraction hθ) SemidirectProduct.rightHom ζ hrι
    (fun u => SemidirectProduct.rightHom_inl u) hrζ rfl hcomm hdec (pushBundle θ)
    SemidirectProduct.inl hb z fun u => ?_
  rw [hbζ]
  exact hz u

end StableMappingClass.Recon
