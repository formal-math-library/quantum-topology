import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionCoordinates

/-!
# The differential of a word map on tuples in `SU(2)`

Evaluation of words is differentiable along curves, with a linear differential that is the matrix
`Canon.CassonHeegaard.differentialMatrix`. It commutes with conjugation and with composition.

## Main results

* `Canon.CassonHeegaard.velocity_wordMap`
* `Canon.CassonHeegaard.differentialMatrix_mul_orbitMatrix`
* `Canon.CassonHeegaard.differentialMatrix_conjugate`, `Canon.CassonHeegaard.orbitMatrix_conjugate`
-/

noncomputable section

open Matrix

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords ofCoords_add ofCoords_smul
  isSUTwoMatrix_ofCoords star_mul_self_suTwo self_mul_star_suTwo suTwo_apply)

variable {ι κ μ : Type*}

/-- The map of tuples given by a family of words. -/
def wordMap (w : ι → FreeGroup κ) (u : SUTwoTuple κ) : SUTwoTuple ι :=
  fun i => FreeGroup.lift u (w i)

theorem restriction_eq_wordMap {g : ℕ} (w : Fin g × Fin 2 → FreeGroup (Fin g)) :
    restriction w = wordMap w :=
  rfl

/-- A curve of tuples is differentiable at time `0`. -/
def HasTangents (c : ℝ → SUTwoTuple ι) : Prop :=
  ∀ i, ∃ D, HasTangent (fun t => c t i) D

/-- Conjugation of tangent vectors, in coordinates. -/
def adCoords (k : SUTwoGroup) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) where
  toFun a := toCoords ((k : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords a * star
      (k : Matrix (Fin 2) (Fin 2) ℂ))
  map_add' a b := by rw [ofCoords_add, mul_add, add_mul, map_add]
  map_smul' t a := by
    rw [ofCoords_smul, Matrix.mul_smul, Matrix.smul_mul, map_smul, RingHom.id_apply]

/-- The velocity of a curve conjugated by a fixed element is the conjugated velocity. -/
theorem HasTangent.conj {c : ℝ → SUTwoGroup} {D : Matrix (Fin 2) (Fin 2) ℂ} (h : HasTangent c D)
    (k : SUTwoGroup) :
    ∃ E, HasTangent (fun t => k * c t * k⁻¹) E ∧
      toCoords (star ((k * c 0 * k⁻¹ : SUTwoGroup) : Matrix (Fin 2) (Fin 2) ℂ) * E) =
        adCoords k (toCoords (star (c 0 : Matrix (Fin 2) (Fin 2) ℂ) * D)) := by
  refine ⟨_, ((hasTangent_const k).mul h).mul (hasTangent_const k⁻¹), ?_⟩
  simp only [adCoords, LinearMap.coe_mk, AddHom.coe_mk, h.ofCoords_toCoords, coe_mul, coe_inv,
    star_mul, star_star, zero_mul, zero_add, mul_zero, add_zero, mul_assoc]
  rw [← mul_assoc (star (k : Matrix (Fin 2) (Fin 2) ℂ)) (k : Matrix (Fin 2) (Fin 2) ℂ),
    star_mul_self_suTwo, one_mul]

/-- Each word has a linear differential along curves through a tuple. -/
theorem exists_differential (w : FreeGroup κ) (u : SUTwoTuple κ) :
    ∃ L : (κ × Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ), ∀ c : ℝ → SUTwoTuple κ, c 0 = u → HasTangents c →
      ∃ E, HasTangent (fun t => FreeGroup.lift (c t) w) E ∧
        toCoords (star (FreeGroup.lift u w : Matrix (Fin 2) (Fin 2) ℂ) * E) = L (velocity c) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, fun c _ _ => ⟨0, by simpa using hasTangent_const (1 : SUTwoGroup),
      by simp [map_zero]⟩⟩
  | of k =>
    refine ⟨LinearMap.funLeft ℝ ℝ fun l => (k, l), fun c hu hc => ?_⟩
    choose D hD using hc
    refine ⟨D k, by simpa using hD k, funext fun l => ?_⟩
    simp [velocity_eq hD, hu]
  | inv_of k hk =>
    obtain ⟨L, hL⟩ := hk
    refine ⟨-(adCoords (FreeGroup.lift u (FreeGroup.of k)) ∘ₗ L), fun c hu hc => ?_⟩
    obtain ⟨E, hE, hEL⟩ := hL c hu hc
    refine ⟨star E, by simpa only [map_inv] using hE.inv, ?_⟩
    have hskew := congrArg star hE.ofCoords_toCoords
    rw [(isSUTwoMatrix_ofCoords _).1, hE.ofCoords_toCoords, star_mul, star_star, hu] at hskew
    rw [LinearMap.neg_apply, LinearMap.comp_apply, ← hEL]
    have hq : ofCoords (toCoords (star (FreeGroup.lift u (FreeGroup.of k) :
        Matrix (Fin 2) (Fin 2) ℂ) * E)) =
        star (FreeGroup.lift u (FreeGroup.of k) : Matrix (Fin 2) (Fin 2) ℂ) * E := by
      have := hE.ofCoords_toCoords
      rwa [hu] at this
    simp only [adCoords, LinearMap.coe_mk, AddHom.coe_mk, hq, ← map_neg]
    congr 1
    rw [map_inv, coe_inv, star_star]
    calc _ = (FreeGroup.lift u (FreeGroup.of k) : Matrix (Fin 2) (Fin 2) ℂ) *
          (star E * (FreeGroup.lift u (FreeGroup.of k) : Matrix (Fin 2) (Fin 2) ℂ)) *
          star (FreeGroup.lift u (FreeGroup.of k) : Matrix (Fin 2) (Fin 2) ℂ) := by
          simp only [mul_assoc, self_mul_star_suTwo, mul_one]
      _ = _ := by rw [← hskew]; simp only [neg_mul, mul_neg, mul_assoc]
  | mul a b ha hb =>
    obtain ⟨La, hLa⟩ := ha
    obtain ⟨Lb, hLb⟩ := hb
    refine ⟨adCoords (FreeGroup.lift u b)⁻¹ ∘ₗ La + Lb, fun c hu hc => ?_⟩
    obtain ⟨A, hA, hAL⟩ := hLa c hu hc
    obtain ⟨B, hB, hBL⟩ := hLb c hu hc
    refine ⟨_, by simpa only [map_mul] using hA.mul hB, ?_⟩
    have hq := hA.ofCoords_toCoords
    rw [hu] at hq
    rw [LinearMap.add_apply, LinearMap.comp_apply, ← hAL, ← hBL]
    simp only [adCoords, LinearMap.coe_mk, AddHom.coe_mk, hq, ← map_add]
    congr 1
    simp only [map_mul, coe_mul, coe_inv, hu, star_mul, star_star, mul_add, mul_assoc]
    rw [← mul_assoc (star (FreeGroup.lift u a : Matrix (Fin 2) (Fin 2) ℂ))
      (FreeGroup.lift u a : Matrix (Fin 2) (Fin 2) ℂ), star_mul_self_suTwo, one_mul]

variable [DecidableEq κ]

/-- The curve through `u` along the `l`th unit in the `k`th member. -/
theorem hasTangents_update (u : SUTwoTuple κ) (k : κ) (l : Fin 3) :
    HasTangents (fun t => Function.update u k (u k * oneParameter l t)) := fun i => by
  by_cases h : i = k
  · subst h
    exact ⟨_, by simpa using (hasTangent_const (u i)).mul (hasTangent_oneParameter l)⟩
  · exact ⟨0, by simpa [h] using hasTangent_const (u i)⟩

/-- Its velocity is a coordinate vector. -/
theorem velocity_update (u : SUTwoTuple κ) (k : κ) (l : Fin 3) :
    velocity (fun t => Function.update u k (u k * oneParameter l t)) = Pi.single (k, l) 1 := by
  have hD : ∀ i, HasTangent (fun t => Function.update u k (u k * oneParameter l t) i)
      (if i = k then (u k : Matrix (Fin 2) (Fin 2) ℂ) * suTwoUnit l else 0) := fun i => by
    by_cases h : i = k
    · subst h
      simpa using (hasTangent_const (u i)).mul (hasTangent_oneParameter l)
    · simpa [h] using hasTangent_const (u i)
  refine funext fun ⟨i, m⟩ => ?_
  rw [velocity_eq hD]
  by_cases h : i = k
  · subst h
    rw [if_pos rfl, Function.update_self, oneParameter_zero, mul_one, ← mul_assoc,
      star_mul_self_suTwo,
      one_mul, suTwoUnit_eq_ofCoords, toCoords_ofCoords]
    simp [Pi.single_apply]
  · rw [if_neg h, mul_zero, map_zero, Pi.single_eq_of_ne (fun e => h (congrArg Prod.fst e))]
    rfl

variable [Fintype κ]

/-- A map whose velocities along curves through a tuple depend linearly on those of the curves
has them given by its differential matrix. -/
theorem velocity_comp_eq_mulVec {f : SUTwoTuple κ → SUTwoTuple ι} {u : SUTwoTuple κ}
    (L : (κ × Fin 3 → ℝ) →ₗ[ℝ] (ι × Fin 3 → ℝ))
    (hL : ∀ d, d 0 = u → HasTangents d → velocity (fun t => f (d t)) = L (velocity d))
    {c : ℝ → SUTwoTuple κ} (hu : c 0 = u) (hc : HasTangents c) :
    velocity (fun t => f (c t)) = differentialMatrix f u *ᵥ velocity c := by
  have h : differentialMatrix f u = LinearMap.toMatrix' L := by
    ext r p
    rw [LinearMap.toMatrix'_apply, differentialMatrix, Matrix.of_apply,
      hL _ (by simp [oneParameter_zero]) (hasTangents_update _ _ _), velocity_update]
  rw [h, LinearMap.toMatrix'_mulVec, hL c hu hc]

omit [DecidableEq κ] [Fintype κ] in
/-- A word map takes differentiable curves to such curves. -/
theorem hasTangents_wordMap (w : ι → FreeGroup κ) {c : ℝ → SUTwoTuple κ} (hc : HasTangents c) :
    HasTangents fun t => wordMap w (c t) := fun i => by
  obtain ⟨L, hL⟩ := exists_differential (w i) (c 0)
  obtain ⟨E, hE, -⟩ := hL c rfl hc
  exact ⟨E, hE⟩

/-- The differential matrix of a word map sends velocities to velocities. -/
theorem velocity_wordMap (w : ι → FreeGroup κ) {u : SUTwoTuple κ} {c : ℝ → SUTwoTuple κ}
    (hu : c 0 = u) (hc : HasTangents c) :
    velocity (fun t => wordMap w (c t)) = differentialMatrix (wordMap w) u *ᵥ velocity c := by
  choose L hL using fun i => exists_differential (w i) u
  refine velocity_comp_eq_mulVec (LinearMap.pi fun p => (LinearMap.proj p.2).comp (L p.1))
    (fun d hd0 hd => funext fun ⟨i, l⟩ => ?_) hu hc
  choose E hE hEL using fun i => hL i d hd0 hd
  refine (velocity_eq (c := fun t => wordMap w (d t)) hE i l).trans ?_
  rw [LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply, ← hEL]
  simp [wordMap, hd0]

omit [Fintype κ] in
/-- The chain rule for word maps. -/
theorem differentialMatrix_comp [DecidableEq ι] [Fintype ι] (v : μ → FreeGroup ι)
    (w : ι → FreeGroup κ) (u : SUTwoTuple κ) :
    differentialMatrix (fun x => wordMap v (wordMap w x)) u =
      differentialMatrix (wordMap v) (wordMap w u) * differentialMatrix (wordMap w) u := by
  ext r p
  obtain ⟨k, l⟩ := p
  have h0 : Function.update u k (u k * oneParameter l 0) = u := by simp [oneParameter_zero]
  simp only [differentialMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [velocity_wordMap v (u := wordMap w u) (by rw [h0]) (hasTangents_wordMap w
    (hasTangents_update u k l))]
  rfl

omit [DecidableEq κ] [Fintype κ] in
/-- Evaluation of words commutes with conjugation. -/
theorem wordMap_conjugate (w : ι → FreeGroup κ) (k : SUTwoGroup) (u : SUTwoTuple κ) :
    wordMap w (conjugate k u) = conjugate k (wordMap w u) := by
  refine funext fun i => ?_
  exact DFunLike.congr_fun (FreeGroup.ext_hom (f := FreeGroup.lift (conjugate k u))
    (g := (MulAut.conj k).toMonoidHom.comp (FreeGroup.lift u)) fun j => by simp [conjugate]) (w i)

omit [DecidableEq κ] [Fintype κ] in
/-- Conjugation by a one-parameter group is differentiable. -/
theorem hasTangents_orbit (u : SUTwoTuple κ) (l : Fin 3) :
    HasTangents fun t => conjugate (oneParameter l t) u := fun i =>
  ⟨_, ((hasTangent_oneParameter l).mul (hasTangent_const (u i))).mul
    (hasTangent_oneParameter l).inv⟩

/-- The differential of a word map carries the orbit of a tuple to that of its value. -/
theorem differentialMatrix_mul_orbitMatrix (w : ι → FreeGroup κ) (u : SUTwoTuple κ) :
    differentialMatrix (wordMap w) u * orbitMatrix u = orbitMatrix (wordMap w u) := by
  ext r l
  have h := velocity_wordMap w (u := u) (c := fun t => conjugate (oneParameter l t) u)
    (by funext i; simp [conjugate, oneParameter_zero]) (hasTangents_orbit u l)
  simp only [wordMap_conjugate] at h
  simp only [orbitMatrix, Matrix.of_apply, Matrix.mul_apply, h]
  rfl

omit [DecidableEq κ] [Fintype κ] in
/-- The value of `orbitMatrix`: the difference of the conjugate of the unit and the unit. -/
theorem orbitMatrix_apply (u : SUTwoTuple κ) (i : κ) (m l : Fin 3) :
    orbitMatrix u (i, m) l = toCoords (star (u i : Matrix (Fin 2) (Fin 2) ℂ) * suTwoUnit l *
      (u i : Matrix (Fin 2) (Fin 2) ℂ) - suTwoUnit l) m := by
  have hD : ∀ i, HasTangent (fun t => conjugate (oneParameter l t) u i)
      (suTwoUnit l * (u i : Matrix (Fin 2) (Fin 2) ℂ) +
        (u i : Matrix (Fin 2) (Fin 2) ℂ) * star (suTwoUnit l)) := fun i => by
    simpa [conjugate, oneParameter_zero] using
      ((hasTangent_oneParameter l).mul (hasTangent_const (u i))).mul
        (hasTangent_oneParameter l).inv
  simp only [orbitMatrix, Matrix.of_apply]
  rw [velocity_eq hD]
  have hs : star (suTwoUnit l) = -suTwoUnit l := by
    rw [suTwoUnit_eq_ofCoords, (isSUTwoMatrix_ofCoords _).1]
  simp only [conjugate, oneParameter_zero, one_mul, inv_one, mul_one, hs, mul_add, mul_neg,
    ← mul_assoc, star_mul_self_suTwo, one_mul, sub_eq_add_neg]

/-- Conjugation keeps combinations of the units. -/
theorem ofCoords_adCoords (k : SUTwoGroup) (a : Fin 3 → ℝ) :
    ofCoords (adCoords k a) =
      (k : Matrix (Fin 2) (Fin 2) ℂ) * ofCoords a * star (k : Matrix (Fin 2) (Fin 2) ℂ) := by
  exact ((isSUTwoMatrix_ofCoords a).conj k).ofCoords_toCoords

/-- The conjugation of a product is the product of the conjugations. -/
theorem adCoords_mul (a b : SUTwoGroup) : adCoords (a * b) = adCoords a ∘ₗ adCoords b := by
  refine LinearMap.ext fun v => ?_
  rw [LinearMap.comp_apply]
  conv_rhs => rw [adCoords, LinearMap.coe_mk, AddHom.coe_mk]
  rw [ofCoords_adCoords]
  simp [adCoords, star_mul, mul_assoc]

theorem adCoords_one : adCoords 1 = LinearMap.id := by
  refine LinearMap.ext fun v => ?_
  simp [adCoords, toCoords_ofCoords]

/-- The matrix of conjugation on tangent vectors. -/
def adMatrix (k : SUTwoGroup) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix' (adCoords k)

theorem adMatrix_mul (a b : SUTwoGroup) : adMatrix (a * b) = adMatrix a * adMatrix b := by
  rw [adMatrix, adCoords_mul, LinearMap.toMatrix'_comp]
  rfl

theorem adMatrix_one : adMatrix 1 = 1 := by
  rw [adMatrix, adCoords_one, LinearMap.toMatrix'_id]

/-- Conjugation in each slot of a tuple, on tangent vectors. -/
def adBlock (k : SUTwoGroup) : Matrix (κ × Fin 3) (κ × Fin 3) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then adMatrix k p.2 q.2 else 0

theorem adBlock_mulVec (k : SUTwoGroup) (v : κ × Fin 3 → ℝ)
    (i : κ) (l : Fin 3) :
    (adBlock k *ᵥ v) (i, l) = adCoords k (fun m => v (i, m)) l := by
  rw [← LinearMap.toMatrix'_mulVec, ← adMatrix]
  simp only [Matrix.mulVec, dotProduct, adBlock, Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
    zero_mul]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
  simp

theorem adBlock_mul (a b : SUTwoGroup) :
    adBlock a * adBlock b = adBlock (κ := κ) (a * b) := by
  ext ⟨i, l⟩ ⟨j, m⟩
  simp only [Matrix.mul_apply, adBlock, Matrix.of_apply, Fintype.sum_prod_type, adMatrix_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun n _ hn => by simp [hn.symm]) (by simp)]
  by_cases h : i = j <;> simp [h]

omit [Fintype κ] in
theorem adBlock_one : adBlock (κ := κ) 1 = 1 := by
  ext ⟨i, l⟩ ⟨j, m⟩
  by_cases h : i = j <;> simp [adBlock, adMatrix_one, Matrix.one_apply, h]

/-- The velocity of a conjugated curve is the conjugated velocity. -/
theorem velocity_conjugate (k : SUTwoGroup)
    {c : ℝ → SUTwoTuple κ} (hc : HasTangents c) :
    velocity (fun t => conjugate k (c t)) = adBlock k *ᵥ velocity c := by
  choose D hD using hc
  choose E hE hED using fun i => (hD i).conj k
  refine funext fun ⟨i, l⟩ => ?_
  rw [adBlock_mulVec]
  refine (velocity_eq (c := fun t => conjugate k (c t)) hE i l).trans ?_
  simp only [conjugate, velocity_eq hD, hED]

/-- The differential of a word map at a conjugated tuple is the conjugated differential. -/
theorem differentialMatrix_conjugate [DecidableEq ι] [Fintype ι]
    (w : ι → FreeGroup κ) (k : SUTwoGroup) (u : SUTwoTuple κ) :
    differentialMatrix (wordMap w) (conjugate k u) * adBlock k =
      adBlock k * differentialMatrix (wordMap w) u := by
  ext r p
  obtain ⟨j, l⟩ := p
  let c := fun t => Function.update u j (u j * oneParameter l t)
  have hc : HasTangents c := hasTangents_update u j l
  have hu : c 0 = u := by simp [c, oneParameter_zero]
  have h1 := velocity_wordMap w (u := conjugate k u) (c := fun t => conjugate k (c t))
    (by rw [hu]) fun i => by
      obtain ⟨D, hD⟩ := hc i
      obtain ⟨E, hE, -⟩ := hD.conj k
      exact ⟨E, hE⟩
  simp only [wordMap_conjugate] at h1
  rw [velocity_conjugate k (hasTangents_wordMap w hc), velocity_conjugate k hc,
    velocity_wordMap w hu hc, velocity_update, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h1
  exact (congrFun h1 r).symm

omit [DecidableEq κ] [Fintype κ] in
/-- The orbit matrix in terms of conjugation on tangent vectors. -/
theorem orbitMatrix_eq (u : SUTwoTuple κ) (i : κ) (m l : Fin 3) :
    orbitMatrix u (i, m) l = (adMatrix (u i)⁻¹ - 1) m l := by
  rw [orbitMatrix_apply, sub_eq_add_neg, map_add, map_neg, suTwoUnit_eq_ofCoords,
    toCoords_ofCoords, Matrix.sub_apply, adMatrix, LinearMap.toMatrix'_apply]
  simp [adCoords, coe_inv, star_star, Matrix.one_apply, Pi.single_apply, sub_eq_add_neg]

/-- The orbit matrix at a conjugated tuple is the conjugated orbit matrix. -/
theorem orbitMatrix_conjugate (k : SUTwoGroup) (u : SUTwoTuple κ) :
    orbitMatrix (conjugate k u) * adMatrix k = adBlock k * orbitMatrix u := by
  ext ⟨i, m⟩ l
  have hL : (orbitMatrix (conjugate k u) * adMatrix k) (i, m) l =
      ((adMatrix ((conjugate k u i)⁻¹) - 1) * adMatrix k) m l := by
    simp only [Matrix.mul_apply, orbitMatrix_eq]
  have hR : (adBlock (κ := κ) k * orbitMatrix u) (i, m) l =
      (adMatrix k * (adMatrix (u i)⁻¹ - 1)) m l := by
    simp only [Matrix.mul_apply, adBlock, Matrix.of_apply, Fintype.sum_prod_type, orbitMatrix_eq,
      ite_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun j _ hj => by simp [hj.symm]) (by simp)]
    simp
  rw [hL, hR, sub_mul, mul_sub, one_mul, mul_one, ← adMatrix_mul, ← adMatrix_mul]
  simp [conjugate, mul_assoc]

end Canon.CassonHeegaard
