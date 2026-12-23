import Canon.Lemmas.OblomkovRozansky.ExteriorDerivation
import Canon.Lemmas.Supergeometry.DomainMaps

/-!
# Derivatives and the antibracket on superdomains

## Main definitions

* `Supermanifold.evenDeriv i`, `Supermanifold.oddDeriv j`: the derivatives of functions on a
  superdomain along its coordinates.
* `Supermanifold.antibracket a b`: the bracket for which the coordinates are Darboux coordinates.
* `Supermanifold.eulerField d a`: the derivative along the Euler field of coordinates of given
  degrees.

## Main results

* `Supermanifold.evenDeriv_map`, `Supermanifold.oddDeriv_map`: the chain rule for linear maps.
-/

open TensorProduct TopologicalSpace

noncomputable section

namespace Supermanifold

section

variable {p q : ℕ} {V V' : Opens (EuclideanSpace ℝ (Fin p))}

theorem grassmann_neg_mul (a b : grassmannFunctions p q V) : -a * b = -(a * b) :=
  neg_mul a b

/-- A function on a superdomain is a sum of products of smooth functions and exterior forms. -/
theorem grassmann_induction {P : grassmannFunctions p q V → Prop} (a : grassmannFunctions p q V)
    (h : ∀ f w, P (ofSmooth q f * ofGrassmann V w)) (hadd : ∀ a b, P a → P b → P (a + b)) :
    P a := by
  obtain ⟨t, rfl⟩ := (tensorEquiv q V).surjective a
  induction t with
  | zero => simpa using h 0 0
  | tmul f w => exact (tensorEquiv_tmul f w).symm ▸ h f w
  | add s t hs ht => exact (map_add (tensorEquiv q V) s t).symm ▸ hadd _ _ hs ht

/-- The parity of functions on a superdomain. -/
def gradeInvolution : grassmannFunctions p q V →ₐ[ℝ] grassmannFunctions p q V :=
  (domainAlgebra p q V).parity.toAlgHom

/-- The derivative of a function on a superdomain along an even coordinate. -/
def evenDeriv (i : Fin p) : grassmannFunctions p q V →ₗ[ℝ] grassmannFunctions p q V :=
  (tensorEquiv q V).toLinearMap ∘ₗ (partialDeriv i).rTensor _ ∘ₗ (tensorEquiv q V).symm.toLinearMap

/-- The left derivative of a function on a superdomain along an odd coordinate. -/
def oddDeriv (j : Fin q) : grassmannFunctions p q V →ₗ[ℝ] grassmannFunctions p q V :=
  (tensorEquiv q V).toLinearMap ∘ₗ (CliffordAlgebra.contractLeft (LinearMap.proj j)).lTensor _ ∘ₗ
    (tensorEquiv q V).symm.toLinearMap

theorem gradeInvolution_mul_ofGrassmann (f : smoothFunctions V)
    (w : ExteriorAlgebra ℝ (Fin q → ℝ)) : gradeInvolution (ofSmooth q f * ofGrassmann V w) =
      ofSmooth q f * ofGrassmann V (CliffordAlgebra.involute w) := by
  refine (map_mul gradeInvolution _ _).trans (congrArg₂ _ (Subtype.ext (funext fun x => ?_)) rfl)
  exact AlgHom.commutes CliffordAlgebra.involute _

theorem evenDeriv_mul_ofGrassmann (i : Fin p) (f : smoothFunctions V)
    (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    evenDeriv i (ofSmooth q f * ofGrassmann V w) =
      ofSmooth q (partialDeriv i f) * ofGrassmann V w := by
  rw [← tensorEquiv_tmul, ← tensorEquiv_tmul]
  simp [evenDeriv]

theorem oddDeriv_mul_ofGrassmann (j : Fin q) (f : smoothFunctions V)
    (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    oddDeriv j (ofSmooth q f * ofGrassmann V w) =
      ofSmooth q f * ofGrassmann V (CliffordAlgebra.contractLeft (LinearMap.proj j) w) := by
  rw [← tensorEquiv_tmul, ← tensorEquiv_tmul]
  simp [oddDeriv]

theorem ofSmooth_mul_mul (f g : smoothFunctions V) (v w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    ofSmooth q f * ofGrassmann V v * (ofSmooth q g * ofGrassmann V w) =
      ofSmooth q (f * g) * ofGrassmann V (v * w) := by
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (ofGrassmann V v),
    ← (commute_ofSmooth_ofGrassmann g v).eq, mul_assoc, mul_assoc]

/-- **The Leibniz rule** for the derivative along an even coordinate. -/
theorem evenDeriv_mul (i : Fin p) (a b : grassmannFunctions p q V) :
    evenDeriv i (a * b) = evenDeriv i a * b + a * evenDeriv i b := by
  induction a using grassmann_induction with
  | hadd a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | h f v =>
    induction b using grassmann_induction with
    | hadd b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
    | h g w =>
      simp only [ofSmooth_mul_mul, evenDeriv_mul_ofGrassmann, partialDeriv_mul, map_add, add_mul]

/-- **The Leibniz rule** for the derivative along an odd coordinate. -/
theorem oddDeriv_mul (j : Fin q) (a b : grassmannFunctions p q V) :
    oddDeriv j (a * b) = oddDeriv j a * b + gradeInvolution a * oddDeriv j b := by
  induction a using grassmann_induction with
  | hadd a a' ha ha' => simp only [add_mul, map_add, ha, ha']; abel
  | h f v =>
    induction b using grassmann_induction with
    | hadd b b' hb hb' => simp only [mul_add, map_add, hb, hb']; abel
    | h g w =>
      simp only [ofSmooth_mul_mul, oddDeriv_mul_ofGrassmann, gradeInvolution_mul_ofGrassmann,
        OblomkovRozansky.ExteriorDerivation.contractLeft_mul, map_add, mul_add]

theorem evenDeriv_ofSmooth_coordinate (i j : Fin p) :
    evenDeriv i (ofSmooth q (coordinate j) : grassmannFunctions p q V) =
      if i = j then 1 else 0 := by
  have := evenDeriv_mul_ofGrassmann (q := q) (V := V) i (coordinate j) 1
  rw [map_one, mul_one, mul_one, partialDeriv_coordinate] at this
  rw [this]
  split_ifs <;> simp

theorem evenDeriv_ofGrassmann (i : Fin p) (w : ExteriorAlgebra ℝ (Fin q → ℝ)) :
    evenDeriv i (ofGrassmann V w) = 0 := by
  have := evenDeriv_mul_ofGrassmann (q := q) (V := V) i 1 w
  rwa [map_one, one_mul, partialDeriv_one, map_zero, zero_mul] at this

theorem oddDeriv_ofSmooth (j : Fin q) (f : smoothFunctions V) : oddDeriv j (ofSmooth q f) = 0 := by
  have := oddDeriv_mul_ofGrassmann (q := q) (V := V) j f 1
  rwa [map_one, mul_one, CliffordAlgebra.contractLeft_one, map_zero, mul_zero] at this

theorem oddDeriv_ofGrassmann_single (j k : Fin q) :
    oddDeriv j (ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single k 1))) = if j = k then 1 else 0 := by
  have := oddDeriv_mul_ofGrassmann (q := q) (V := V) j 1 (ExteriorAlgebra.ι ℝ (Pi.single k 1))
  rw [map_one, one_mul, one_mul] at this
  rw [this]
  refine (congrArg (ofGrassmann V) (CliffordAlgebra.contractLeft_ι _ _ _)).trans ?_
  rw [LinearMap.proj_apply, Pi.single_apply]
  split_ifs
  · exact map_one _
  · rw [map_zero, map_zero]

/-- The restriction of smooth functions. -/
def smoothRestrict (h : V ≤ V') : smoothFunctions V' →ₐ[ℝ] smoothFunctions V :=
  compSmooth (Opens.inclusion h) contMDiff_subtype_val

theorem partialDeriv_smoothRestrict (h : V ≤ V') (i : Fin p) (f : smoothFunctions V') :
    partialDeriv i (smoothRestrict h f) = smoothRestrict h (partialDeriv i f) :=
  Subtype.ext (funext fun x => by
    change fderiv ℝ (extendByZero fun y : V => f.1 (Opens.inclusion h y)) x _ =
      fderiv ℝ (extendByZero f.1) x _
    rw [show (fun y : V => f.1 (Opens.inclusion h y)) = fun y : V => extendByZero f.1 y from
      funext fun y => (extendByZero_apply f.1 (Opens.inclusion h y)).symm,
      (extendByZero_eventuallyEq (extendByZero f.1) x).fderiv_eq])

/-- The restriction of functions on a superdomain. -/
def grassmannRestrict (h : V ≤ V') : grassmannFunctions p q V' →ₐ[ℝ] grassmannFunctions p q V :=
  (domainRestrict h).toAlgHom

theorem grassmannRestrict_mul_ofGrassmann (h : V ≤ V') (f : smoothFunctions V')
    (w : ExteriorAlgebra ℝ (Fin q → ℝ)) : grassmannRestrict h (ofSmooth q f * ofGrassmann V' w) =
      ofSmooth q (smoothRestrict h f) * ofGrassmann V w :=
  rfl

theorem evenDeriv_grassmannRestrict (h : V ≤ V') (i : Fin p) (a : grassmannFunctions p q V') :
    evenDeriv i (grassmannRestrict h a) = grassmannRestrict h (evenDeriv i a) := by
  induction a using grassmann_induction with
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | h f v => simp only [grassmannRestrict_mul_ofGrassmann, evenDeriv_mul_ofGrassmann,
      partialDeriv_smoothRestrict]

theorem oddDeriv_grassmannRestrict (h : V ≤ V') (j : Fin q) (a : grassmannFunctions p q V') :
    oddDeriv j (grassmannRestrict h a) = grassmannRestrict h (oddDeriv j a) := by
  induction a using grassmann_induction with
  | hadd a b ha hb => simp only [map_add, ha, hb]
  | h f v => simp only [grassmannRestrict_mul_ofGrassmann, oddDeriv_mul_ofGrassmann]

end

section

variable {p q m n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}
  {V' : Opens (EuclideanSpace ℝ (Fin m))}
  {g : grassmannFunctions p q V →ₐ[ℝ] grassmannFunctions m n V'} {c : V' → V}
  (hc : ∀ i y, ExteriorAlgebra.algebraMapInv ((g (ofSmooth q (coordinate i))).1 y) = (c y).1 i)

include hc

/-- **Derivations that vanish on the coordinates vanish.** They may be even, `e = 1`, or odd,
`e = -1`. -/
theorem eq_zero_of_leibniz (e : ℝ) {D : grassmannFunctions p q V →ₗ[ℝ] grassmannFunctions m n V'}
    (he : ∀ a b, gradeInvolution a = a → D (a * b) = D a * g b + g a * D b)
    (ho : ∀ a b, gradeInvolution a = -a → D (a * b) = D a * g b + e • (g a * D b))
    (h : ∀ i, D (ofSmooth q (coordinate i)) = 0)
    (h' : ∀ j, D (ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single j 1))) = 0)
    (a : grassmannFunctions p q V) : D a = 0 := by
  have heven : ∀ f : smoothFunctions V, gradeInvolution (ofSmooth q f) = ofSmooth q f := fun f => by
    have := gradeInvolution_mul_ofGrassmann (q := q) f 1
    rwa [map_one, map_one, map_one, mul_one] at this
  have h1 : D 1 = 0 := by
    have := he 1 1 (map_one _)
    rwa [mul_one, map_one g, mul_one, one_mul, left_eq_add] at this
  have h1' : ∀ r : ℝ, D (algebraMap ℝ _ r) = 0 := fun r => by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_zero]
  have hf : ∀ f, D (ofSmooth q f) = 0 := by
    intro f
    refine Subtype.ext (funext fun y => ?_)
    suffices key : ∀ (k : ℕ) (f : smoothFunctions V), (D (ofSmooth q f)).1 y ∈
        LinearMap.ker (ExteriorAlgebra.algebraMapInv (R := ℝ) (M := Fin n → ℝ)).toLinearMap ^ k *
          ⊤ by
      have := key (Module.finrank ℝ (Fin n → ℝ) + 1) f
      rwa [ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot, Submodule.bot_mul, Submodule.mem_bot]
        at this
    intro k
    induction k with
    | zero => exact fun f => by rw [pow_zero, one_mul]; trivial
    | succ k ih =>
      intro f
      obtain ⟨u, hu⟩ := exists_eq_add_sum f (c y)
      have e₁ : D (ofSmooth q f) = ∑ i, (g (ofSmooth q (coordinate i)) -
          algebraMap ℝ _ ((c y).1 i)) * D (ofSmooth q (u i)) := by
        conv_lhs => rw [hu]
        rw [map_add, map_add, AlgHom.commutes, h1', zero_add, map_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, he _ _ (heven _), map_sub, map_sub, AlgHom.commutes, h1', h, sub_zero,
          zero_mul, zero_add, map_sub, AlgHom.commutes]
      have e₂ : (D (ofSmooth q f)).1 y = ∑ i, ((g (ofSmooth q (coordinate i))).1 y -
          algebraMap ℝ _ ((c y).1 i)) * (D (ofSmooth q (u i))).1 y := by
        rw [e₁, AddSubmonoidClass.coe_finsetSum, Finset.sum_apply]
        rfl
      rw [e₂, pow_succ', mul_assoc]
      exact Submodule.sum_mem _ fun i _ => Submodule.mul_mem_mul (by simp [hc]) (ih (u i))
  have hw : ∀ w, D (ofGrassmann V w) = 0 := by
    intro w
    induction w using CliffordAlgebra.left_induction with
    | algebraMap r => exact (congrArg D (AlgHom.commutes (ofGrassmann V) r)).trans (h1' r)
    | add v w hv hw => rw [map_add, map_add, hv, hw, add_zero]
    | ι_mul w v hw =>
      have hv : D (ofGrassmann V (ExteriorAlgebra.ι ℝ v)) = 0 :=
        LinearMap.congr_fun (f := D ∘ₗ (ofGrassmann V).toLinearMap ∘ₗ ExteriorAlgebra.ι ℝ) (g := 0)
          (LinearMap.pi_ext' fun j => LinearMap.ext_ring (h' j)) v
      have := ho (ofGrassmann V (ExteriorAlgebra.ι ℝ v)) (ofGrassmann V w)
        (Subtype.ext (funext fun _ => CliffordAlgebra.involute_ι v))
      rw [hv, hw, zero_mul, mul_zero, smul_zero, add_zero, ← map_mul] at this
      exact this
  induction a using grassmann_induction with
  | hadd a b ha hb => rw [map_add, ha, hb, add_zero]
  | h f w => rw [he _ _ (heven f), hf, hw, zero_mul, mul_zero, add_zero]

variable {A : Fin p → Fin m → ℝ} {B : Fin q → Fin n → ℝ}
  (hA : ∀ j, g (ofSmooth q (coordinate j)) = ∑ i, A j i • ofSmooth n (coordinate i))
  (hB : ∀ j, g (ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single j 1))) =
    ∑ i, B j i • ofGrassmann V' (ExteriorAlgebra.ι ℝ (Pi.single i 1)))

include hA hB

/-- **The chain rule** for a linear map and the derivative along an even coordinate. -/
theorem evenDeriv_map (i : Fin m) (a : grassmannFunctions p q V) :
    evenDeriv i (g a) = ∑ j, A j i • g (evenDeriv j a) := by
  let D : grassmannFunctions p q V →ₗ[ℝ] grassmannFunctions m n V' :=
    evenDeriv i ∘ₗ g.toLinearMap - ∑ j, A j i • g.toLinearMap ∘ₗ evenDeriv j
  have hD : ∀ a, D a = evenDeriv i (g a) - ∑ j, A j i • g (evenDeriv j a) := fun a => by
    simp [D]
  have hm : ∀ a b, D (a * b) = D a * g b + g a * D b := fun a b => by
    simp only [hD, map_mul, evenDeriv_mul, map_add, smul_add, Finset.sum_add_distrib, sub_mul,
      mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm]
    abel
  refine sub_eq_zero.1 ((hD a).symm.trans (eq_zero_of_leibniz hc 1 (fun a b _ => hm a b)
    (fun a b _ => by rw [hm, one_smul]) (fun j => ?_) (fun j => ?_) a))
  · rw [hD, hA, map_sum]
    simp only [map_smul, evenDeriv_ofSmooth_coordinate]
    simp
  · rw [hD, hB, map_sum]
    simp [evenDeriv_ofGrassmann]

/-- **The chain rule** for a linear map and the derivative along an odd coordinate. -/
theorem oddDeriv_map (hg : ∀ a, gradeInvolution (g a) = g (gradeInvolution a)) (i : Fin n)
    (a : grassmannFunctions p q V) : oddDeriv i (g a) = ∑ j, B j i • g (oddDeriv j a) := by
  let D : grassmannFunctions p q V →ₗ[ℝ] grassmannFunctions m n V' :=
    oddDeriv i ∘ₗ g.toLinearMap - ∑ j, B j i • g.toLinearMap ∘ₗ oddDeriv j
  have hD : ∀ a, D a = oddDeriv i (g a) - ∑ j, B j i • g (oddDeriv j a) := fun a => by
    simp [D]
  have hm : ∀ a b, D (a * b) = D a * g b + g (gradeInvolution a) * D b := fun a b => by
    simp only [hD, map_mul, oddDeriv_mul, map_add, smul_add, Finset.sum_add_distrib, sub_mul,
      mul_sub, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, hg]
    abel
  refine sub_eq_zero.1 ((hD a).symm.trans (eq_zero_of_leibniz hc (-1) (fun a b ha => by rw [hm, ha])
    (fun a b ha => by rw [hm, ha, map_neg, neg_smul, one_smul, grassmann_neg_mul]) (fun j => ?_)
    (fun j => ?_) a))
  · rw [hD, hA, map_sum]
    simp [oddDeriv_ofSmooth]
  · rw [hD, hB, map_sum]
    simp only [map_smul, oddDeriv_ofGrassmann_single]
    simp

end

variable {m : ℕ} {V V' : Opens (EuclideanSpace ℝ (Fin m))}

/-- The antibracket of functions on a superdomain with Darboux coordinates. -/
def antibracket (a b : grassmannFunctions m m V) : grassmannFunctions m m V :=
  ∑ i, (evenDeriv i a * oddDeriv i b + oddDeriv i (gradeInvolution a) * evenDeriv i b)

/-- The derivative along the Euler field, which multiplies the `i`-th even coordinate by `d i` and
the `i`-th odd coordinate by `-1 - d i`. -/
def eulerField (d : Fin m → ℤ) (a : grassmannFunctions m m V) : grassmannFunctions m m V :=
  ∑ i, ((d i : ℝ) • (ofSmooth m (coordinate i) * evenDeriv i a) +
    (-1 - d i : ℝ) • (ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single i 1)) * oddDeriv i a))

theorem antibracket_grassmannRestrict (h : V ≤ V') (a b : grassmannFunctions m m V') :
    antibracket (grassmannRestrict h a) (grassmannRestrict h b) =
      grassmannRestrict h (antibracket a b) := by
  have hg : gradeInvolution (grassmannRestrict h a) = grassmannRestrict h (gradeInvolution a) := rfl
  simp only [antibracket, hg, evenDeriv_grassmannRestrict, oddDeriv_grassmannRestrict, map_sum,
    map_add, map_mul]

theorem eulerField_grassmannRestrict (h : V ≤ V') (d : Fin m → ℤ) (a : grassmannFunctions m m V') :
    eulerField d (grassmannRestrict h a) = grassmannRestrict h (eulerField d a) := by
  simp only [eulerField, evenDeriv_grassmannRestrict, oddDeriv_grassmannRestrict, map_sum,
    map_add, map_smul, map_mul]
  rfl

/-- The bracket of an even and an odd linear function. -/
theorem antibracket_sum_smul (a b : Fin m → ℝ) :
    antibracket (∑ i, a i • ofSmooth m (coordinate i))
      (∑ i, b i • ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single i 1))) = (∑ i, a i * b i) • 1 := by
  simp only [antibracket, map_sum, map_smul, evenDeriv_ofSmooth_coordinate, evenDeriv_ofGrassmann,
    oddDeriv_ofGrassmann_single]
  simp [Finset.sum_smul, smul_smul, mul_comm]

section

variable {p q n : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))} {V' : Opens (EuclideanSpace ℝ (Fin q))}
  {V'' : Opens (EuclideanSpace ℝ (Fin n))}
  {g : grassmannFunctions p p V →ₐ[ℝ] grassmannFunctions n n V''} {c : V'' → V}
  (hc : ∀ i y, ExteriorAlgebra.algebraMapInv ((g (ofSmooth p (coordinate i))).1 y) = (c y).1 i)
  {A B : Fin p → Fin n → ℝ}
  (hA : ∀ j, g (ofSmooth p (coordinate j)) = ∑ i, A j i • ofSmooth n (coordinate i))
  (hB : ∀ j, g (ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single j 1))) =
    ∑ i, B j i • ofGrassmann V'' (ExteriorAlgebra.ι ℝ (Pi.single i 1)))
  (hg : ∀ a, gradeInvolution (g a) = g (gradeInvolution a))
  {g' : grassmannFunctions q q V' →ₐ[ℝ] grassmannFunctions n n V''} {c' : V'' → V'}
  (hc' : ∀ i y, ExteriorAlgebra.algebraMapInv ((g' (ofSmooth q (coordinate i))).1 y) = (c' y).1 i)
  {A' B' : Fin q → Fin n → ℝ}
  (hA' : ∀ j, g' (ofSmooth q (coordinate j)) = ∑ i, A' j i • ofSmooth n (coordinate i))
  (hB' : ∀ j, g' (ofGrassmann V' (ExteriorAlgebra.ι ℝ (Pi.single j 1))) =
    ∑ i, B' j i • ofGrassmann V'' (ExteriorAlgebra.ι ℝ (Pi.single i 1)))
  (hg' : ∀ a, gradeInvolution (g' a) = g' (gradeInvolution a))

include hc hA hB hg hc' hA' hB' hg'

/-- The bracket of the pullbacks of two functions under linear maps. -/
theorem antibracket_map (a : grassmannFunctions p p V) (b : grassmannFunctions q q V') :
    antibracket (g a) (g' b) = ∑ j, ∑ k,
      ((∑ i, A j i * B' k i) • (g (evenDeriv j a) * g' (oddDeriv k b)) +
        (∑ i, B j i * A' k i) • (g (oddDeriv j (gradeInvolution a)) * g' (evenDeriv k b))) := by
  simp only [antibracket, hg, evenDeriv_map hc hA hB, oddDeriv_map hc hA hB hg,
    evenDeriv_map hc' hA' hB', oddDeriv_map hc' hA' hB' hg', Finset.sum_mul_sum, smul_mul_smul_comm,
    Finset.sum_smul, ← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

omit hc' hA' hB' hg' in
/-- A linear map that preserves the brackets of the coordinates preserves the brackets. -/
theorem map_antibracket (h : ∀ j k, ∑ i, A j i * B k i = if j = k then 1 else 0)
    (a b : grassmannFunctions p p V) : antibracket (g a) (g b) = g (antibracket a b) := by
  have h' : ∀ j k, ∑ i, B j i * A k i = if j = k then 1 else 0 := fun j k => by
    simp only [mul_comm (B j _), h, eq_comm]
  rw [antibracket_map hc hA hB hg hc hA hB hg]
  simp only [h, h', ite_smul, one_smul, zero_smul, Finset.sum_add_distrib, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, antibracket, map_add, map_sum, map_mul]

omit hc hg hc' hA' hB' hg' in
/-- A linear map that preserves the brackets preserves those of the coordinates. -/
theorem sum_mul_of_map_antibracket (h : ∀ a b, antibracket (g a) (g b) = g (antibracket a b))
    (y : V'') (j k : Fin p) : ∑ i, A j i * B k i = if j = k then 1 else 0 := by
  have h1 := h (ofSmooth p (coordinate j)) (ofGrassmann V (ExteriorAlgebra.ι ℝ (Pi.single k 1)))
  have h2 := antibracket_sum_smul (V := V) (Pi.single j 1) (Pi.single k 1)
  simp only [Pi.single_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, ite_mul, one_mul, zero_mul] at h2
  rw [hA, hB, antibracket_sum_smul, h2] at h1
  have h3 := congrArg (fun a => ExteriorAlgebra.algebraMapInv (a.1 y)) h1
  have h4 : ∀ r : ℝ,
      ExteriorAlgebra.algebraMapInv ((r • (1 : grassmannFunctions n n V'')).1 y) = r := fun r => by
    refine (map_smul ExteriorAlgebra.algebraMapInv r (1 : ExteriorAlgebra ℝ (Fin n → ℝ))).trans ?_
    rw [map_one, smul_eq_mul, mul_one]
  refine (h4 _).symm.trans (h3.trans ?_)
  split_ifs
  · rw [map_one]
    exact map_one _
  · rw [map_zero]
    exact map_zero _

omit hc' hA' hB' hg' in
/-- A linear map that preserves the degrees of the coordinates preserves degrees. -/
theorem map_eulerField {d : Fin n → ℤ} {d' : Fin p → ℤ} (h : ∀ j i, A j i ≠ 0 → d i = d' j)
    (h' : ∀ j i, B j i ≠ 0 → d i = d' j) (a : grassmannFunctions p p V) :
    eulerField d (g a) = g (eulerField d' a) := by
  have e : ∀ (j : Fin p) i, (d i : ℝ) * A j i = d' j * A j i := fun j i => by
    by_cases hi : A j i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [h j i hi]
  have e' : ∀ (j : Fin p) i, (-1 - d i : ℝ) * B j i = (-1 - d' j) * B j i := fun j i => by
    by_cases hi : B j i = 0
    · rw [hi, mul_zero, mul_zero]
    · rw [h' j i hi]
  simp only [eulerField, evenDeriv_map hc hA hB, oddDeriv_map hc hA hB hg, map_sum, map_add,
    map_smul, map_mul, hA, hB, Finset.mul_sum, Finset.sum_mul, Finset.smul_sum, mul_smul_comm,
    smul_mul_assoc, smul_smul, Finset.sum_add_distrib, e, e']
  exact congrArg₂ _ Finset.sum_comm Finset.sum_comm

end

end Supermanifold
