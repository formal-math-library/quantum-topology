/-
Twists that put a handlebody into general position for a sweep.
-/
import Canon.Lemmas.Walker.Frames.Normal
import Canon.Lemmas.Walker.Perturbation.CentralCharacter
import Canon.Lemmas.Walker.Perturbation.Quadrant
import Canon.Lemmas.Walker.Sweep.Sum

/-!
# General position for a sweep

Let `a`, `b` be standard generators of a surface group.  At the end of the sweep on the handle `i`
one handlebody is bent into the representations with fixed central values on the curves `b k`, and
those with fixed central values on `a i` and on the curves `b k` with `k ≠ i`.  Twists along curves
that cut off handles move the representations of the other handlebody such that they meet both sets
cleanly, and such that no normal vector at the corner lies in the closed quadrant, but the
velocities of conjugation.

## Main definitions

* `ComparisonTheorems.Walker.fixedSide a b q ε`: the representations with fixed values on one generator of
  each handle.

## Main results

* `ComparisonTheorems.Walker.normalVectors_fixedSide`: the normal vectors of this set.
* `ComparisonTheorems.Walker.exists_twistProd_meetCleanly_quadrant`: the twists, for any two families of
  sets.
* `ComparisonTheorems.Walker.Sweep.exists_twistProd_goodPosition`: the twists for a sweep.
-/

open Function Matrix Set SU2Rep WittenVolume
open Casson.IsCassonOrientation (exponentSum)
open scoped ComplexConjugate

noncomputable section

namespace ComparisonTheorems.Walker

variable {Γ G : Type*} [Group Γ] [Group G] {g : ℕ} {a b : Fin g → Γ} {i : Fin g} {χ : Γ →* Circle}
  {q : Fin g → Fin 2} {ε : Fin g → specialUnitaryGroup (Fin 2) ℂ} {j : Γ →* G}

/-! ### Twists for given sets -/

/-- The composite of the twists of two lists. -/
theorem twistProd_append {m n : ℕ} (T : Fin m → HandleCurve Γ g) (T' : Fin n → HandleCurve Γ g)
    (s : Fin m → ℝ) (s' : Fin n → ℝ) : twistProd (Fin.append T T') (Fin.append s s') =
      twistProd T s * twistProd T' s' := by
  have h : (fun j => (Fin.append T T' j).twist (Fin.append s s' j)) =
      Fin.append (fun j => (T j).twist (s j)) fun j => (T' j).twist (s' j) :=
    funext fun j => Fin.addCases (fun j => by simp) (fun j => by simp) j
  rw [twistProd, h, List.ofFn_fin_append, List.prod_append]
  rfl

/-- **General position.**  Let `X` be a set of representations and let the sets `V k` meet it at the
characters `χ k`, cleanly if `(χ k)² = 1`.  For `k ∈ A` let `χ k` be a corner, and let `V k` contain
all representations near it with the same values on the curves `b l`, to first order.  Then twists
along curves that detect all crossed homomorphisms make `X` meet all sets `V k` cleanly, and move
its normal vectors at the corners off the closed quadrant, up to the velocities of conjugation. -/
theorem exists_twistProd_meetCleanly_quadrant (hab : IsStandardGenerators a b) (i : Fin g)
    {X : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {κ : Type*} [Finite κ]
    {V : κ → Set (Γ →* specialUnitaryGroup (Fin 2) ℂ)} {χ : κ → Γ →* Circle}
    (h₁ : ∀ k, IsRegularAt X (χ k)) (h₂ : ∀ k, IsRegularAt (V k) (χ k))
    (h₀ : ∀ k, (∀ γ, (χ k γ : ℂ) ^ 2 = 1) → MeetCleanly X (V k) (χ k)) {A : Set κ}
    (hb : ∀ k ∈ A, ∀ l, (χ k (b l) : ℂ) ^ 2 = 1) (ha : ∀ k ∈ A, (χ k (a i) : ℂ) ^ 2 = 1)
    (hχ : ∀ k ∈ A, ∃ l, (χ k (a l) : ℂ) ^ 2 ≠ 1)
    (hV : ∀ k ∈ A, ∀ z, IsCrossed (χ k) z → (∀ l, z (b l) = 0) → z ∈ normalVectors (V k) (χ k)) :
    ∃ (m : ℕ) (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ), (∀ n, (T n).IsPositive a b) ∧
      IsDetecting T ∧ (∀ k, MeetCleanly (twistProd T s '' X) (V k) (χ k)) ∧
      ∀ k ∈ A, ∀ z ∈ normalVectors (twistProd T s '' X) (χ k), (∀ l, l ≠ i → z (b l) = 0) →
        0 ≤ (z (a i) * conj (z (b i))).re → ∃ c, ∀ γ, z γ = c * ((χ k γ : ℂ) ^ 2 - 1) := by
  obtain ⟨n, T', hT', hd⟩ := exists_handleCurve_detecting hab
  obtain ⟨s', -, hc⟩ := hd.exists_meetCleanly h₁ h₂ h₀ fun _ => infinite_univ
  obtain ⟨m, T, s, hT, hP, h⟩ := exists_twistProd_quadrant (i := i) hab
    (P := fun Y => ∀ k, IsRegularAt Y (χ k) ∧ MeetCleanly Y (V k) (χ k))
    (fun Y hY T _ => Filter.eventually_all.2 fun k =>
      ((hY k).2.eventually_twist T (hY k).1 (h₂ k)).mono fun r hr => ⟨(hY k).1.twist T r, hr⟩)
    (fun k => ⟨(h₁ k).twistProd T' s', hc k⟩) (A := χ '' A) (toFinite _)
    (by rintro _ ⟨k, hk, rfl⟩; exact hb k hk) (by rintro _ ⟨k, hk, rfl⟩; exact ha k hk)
    (by rintro _ ⟨k, hk, rfl⟩; exact hχ k hk)
    (by
      rintro _ ⟨k, hk, rfl⟩ z hz w hw
      exact ((h₁ k).twistProd T' s').hermitianForm_eq_zero hab hz hw)
    (by
      rintro _ ⟨k, hk, rfl⟩ z hz hzb
      obtain ⟨c, hc⟩ := (hc k).subset ⟨hz, hV k hk z (isCrossed_of_mem_normalVectors hz) hzb⟩
      exact ⟨c, fun γ => (congrFun hc γ).symm⟩)
  have e : twistProd (Fin.append T T') (Fin.append s s') '' X =
      twistProd T s '' (twistProd T' s' '' X) := by
    rw [twistProd_append, image_image]
    rfl
  refine ⟨m + n, Fin.append T T', Fin.append s s', ?_, fun ψ z hψ hz hj => hd ψ z hψ hz fun j => ?_,
    fun k => e ▸ (hP k).2, ?_⟩
  · refine Fin.addCases (fun j => ?_) fun j => ?_
    · simpa using hT j
    · simpa using hT' j
  · simpa using hj (Fin.natAdd m j)
  · rw [e]
    exact fun k hk => h _ ⟨k, hk, rfl⟩

/-! ### Fixed values on one generator of each handle -/

/-- The representations with the value `ε k` on the generator number `q k` of every handle `k`. -/
def fixedSide (a b : Fin g → Γ) (q : Fin g → Fin 2)
    (ε : Fin g → specialUnitaryGroup (Fin 2) ℂ) : Set (Γ →* specialUnitaryGroup (Fin 2) ℂ) :=
  {ρ | ∀ k, ρ (standardTuple a b (k, q k)) = ε k}

/-- All values on the other generators are possible, if the given ones are central. -/
theorem exists_mem_fixedSide (hab : IsStandardGenerators a b) (hε : ∀ k A, Commute (ε k) A)
    {y : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ} (hy : ∀ k, y (k, q k) = ε k) :
    ∃ ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ, ρ ∘ standardTuple a b = y := by
  refine hab.exists_hom_of_relator ?_
  have h1 : handle y = fun _ => 1 := by
    funext k
    have h2 : Commute (y (k, 0)) (y (k, 1)) := by
      have h3 := hε k (y (k, 1 - q k))
      rw [← hy] at h3
      generalize q k = l at h3
      fin_cases l
      · exact h3
      · exact h3.symm
    simp [handle, h2.eq]
  rw [relator, h1, List.ofFn_const]
  simp [List.take_replicate]

/-- **Normal vectors of a handlebody with standard slopes**: the crossed homomorphisms that vanish
on the generators with fixed values. -/
theorem normalVectors_fixedSide (hab : IsStandardGenerators a b) (hε : ∀ k A, Commute (ε k) A)
    (hχ : abelianRep χ ∈ fixedSide a b q ε) : normalVectors (fixedSide a b q ε) χ =
      {z | IsCrossed χ z ∧ ∀ k, z (standardTuple a b (k, q k)) = 0} := by
  set x := standardTuple a b
  have hx : Surjective (FreeGroup.lift x) := surjective_lift_standardTuple hab
  refine Subset.antisymm (fun z hz => ⟨isCrossed_of_mem_normalVectors hz, fun k => ?_⟩) ?_
  · obtain ⟨ρ, X, hρ, h0, hX, hz⟩ := hz
    have h1 := hX (x (k, q k)) 0 1
    have h2 : ∀ t, ρ t (x (k, q k)) = ε k := fun t => hρ t k
    simp only [h2] at h1
    rw [hz]
    exact h1.unique (hasDerivAt_const _ _)
  · rintro z ⟨hz, hz0⟩
    let c : ℝ → Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ := fun t p =>
      su2Curve ![0, (z (x p)).re, (z (x p)).im] t
    have hc : ∀ t k, c t (k, q k) = 1 := fun t k => Subtype.ext <| by
      simp [c, su2Curve_coe, hz0, curveFactor, su2Mat, ← Matrix.ext_iff]
    choose ρ hρ using fun t => exists_mem_fixedSide hab hε
      (y := fun p => c t p * abelianRep χ (x p)) fun k => by rw [hc, one_mul, hχ k]
    have hρ' : ∀ t p, ρ t (x p) = c t p * abelianRep χ (x p) := fun t => congrFun (hρ t)
    have hd : ∀ p i j, HasDerivAt (fun t => (c t p).1 i j)
      (su2Mat 0 (z (x p)).re (z (x p)).im i j) 0 := fun p i j => hasDerivAt_su2Curve _ i j
    have h0 : ρ 0 = abelianRep χ := hab.hom_ext_tuple <| funext fun p => by
      refine (hρ' 0 p).trans ?_
      rw [show c 0 p = 1 from su2Curve_zero _, one_mul]
      rfl
    obtain ⟨Y, hY⟩ := exists_hasVelocity_of_basis (.ofFreeGroup (Fin g × Fin 2))
      (σ := fun t => (ρ t).comp (FreeGroup.lift x)) (D := fun p =>
        su2Mat 0 (z (x p)).re (z (x p)).im * (abelianRep χ (x p)).1) fun p i j => by
      have h1 := hasDerivAt_mul_apply (h := fun _ => abelianRep χ (x p)) (E := 0) (hd p)
        (fun i j => hasDerivAt_const _ _) i j
      simpa [hρ'] using h1
    obtain ⟨X, hX, -⟩ := exists_hasVelocity_of_comp hx hY
    refine ⟨ρ, X, fun t k => ?_, h0, hX, congrFun ?_⟩
    · rw [hρ', hc, one_mul, hχ k]
    · refine IsCrossed.ext_of_surjective hx hz (hX.isCrossed h0) fun p => ?_
      have h1 : ∀ t, (ρ t (x p)).1 * (ρ 0 (x p))⁻¹.1 = (c t p).1 := fun t => by
        rw [h0, hρ']
        exact congrArg Subtype.val (mul_inv_cancel_right (c t p) (abelianRep χ (x p)))
      have h2 := hX (x p) 0 1
      simp only [h1] at h2
      rw [h2.unique (hd p 0 1)]
      simp [su2Mat, Complex.re_add_im]

/-- The representations with fixed central values on one generator of each handle have complex
normal spaces. -/
theorem isRegularAt_fixedSide (hab : IsStandardGenerators a b) (hε : ∀ k A, Commute (ε k) A)
    (hχ : abelianRep χ ∈ fixedSide a b q ε) : IsRegularAt (fixedSide a b q ε) χ where
  conj_mem A ρ hρ k := by
    change A * ρ _ * A⁻¹ = ε k
    rw [hρ k, ← (hε k A).eq, mul_inv_cancel_right]
  mem := hχ
  exists_eq := by
    refine ⟨{ carrier := {z | IsCrossed χ z ∧ ∀ k, z (standardTuple a b (k, q k)) = 0}
              zero_mem' := ⟨fun _ _ => by simp, fun _ => rfl⟩
              add_mem' := fun {z w} hz hw => ⟨fun γ δ => ?_, fun k => ?_⟩
              smul_mem' := fun c z hz => ⟨fun γ δ => ?_, fun k => ?_⟩ },
      normalVectors_fixedSide hab hε hχ⟩
    · simp only [Pi.add_apply, hz.1 γ δ, hw.1 γ δ]
      ring
    · simp [hz.2 k, hw.2 k]
    · simp only [Pi.smul_apply, smul_eq_mul, hz.1 γ δ]
      ring
    · simp [hz.2 k]

/-- If the only real homomorphism of a free group that vanishes on given elements, as many as its
rank, is zero, then only finitely many characters have the values `1` or `-1` on these elements. -/
theorem finite_setOf_apply_sq_eq_one (x : FreeGroupBasis (Fin g) G) {c : Fin g → G}
    (hc : ∀ w : G →* Multiplicative ℝ, (∀ k, w (c k) = 1) → w = 1) :
    {η : G →* Circle | ∀ k, (η (c k) : ℂ) ^ 2 = 1}.Finite := by
  let M : Matrix (Fin g) (Fin g) ℤ := of fun k l => exponentSum x (c k) l
  have hM : M.det ≠ 0 := by
    intro h0
    have h1 : (M.map (Int.cast : ℤ → ℝ)).det = 0 := by
      have := RingHom.map_det (Int.castRingHom ℝ) M
      rw [h0, map_zero] at this
      exact this.symm
    obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.2 h1
    refine hv (funext fun l => ?_)
    have hx : ∀ l, x.lift (fun l => Multiplicative.ofAdd (v l)) (x l) = .ofAdd (v l) := by simp
    have h2 := hc (x.lift fun l => .ofAdd (v l)) fun k => by
      rw [apply_eq_prod_exponentSum x]
      simp only [hx, ← ofAdd_zsmul, ← ofAdd_sum]
      refine congrArg Multiplicative.ofAdd (Eq.trans ?_ (congrFun hMv k))
      simp [mulVec, dotProduct, M]
    simpa using (hx l).symm.trans (DFunLike.congr_fun h2 (x l))
  have hfin : {z : Circle | z ^ (2 * M.det.natAbs) = 1}.Finite :=
    ((Polynomial.nthRootsFinset (2 * M.det.natAbs) (1 : ℂ)).finite_toSet.preimage
      Circle.coe_injective.injOn).subset fun z hz => by
        rw [mem_preimage, Finset.mem_coe, Polynomial.mem_nthRootsFinset (by omega)]
        exact_mod_cast congrArg ((↑) : Circle → ℂ) hz
  refine ((Set.Finite.pi' fun _ => hfin).preimage (f := fun (η : G →* Circle) k => η (x k))
    fun η _ η' _ h => x.ext_hom η η' fun k => congrFun h k).subset fun η hη k => ?_
  have h1 := zpow_det_eq_one Mᵀ (y := fun l => η (x l) ^ 2) (fun k => by
    have h2 : (η ^ 2) (c k) = 1 := Circle.ext (by simpa using hη k)
    rw [apply_eq_prod_exponentSum x] at h2
    simpa [M] using h2) k
  rw [det_transpose] at h1
  change η (x k) ^ (2 * M.det.natAbs) = 1
  rw [pow_mul]
  exact pow_natAbs_eq_one.2 h1

/-- Only finitely many abelian representations with fixed central values on one generator of each
handle come from a free group, if no real homomorphism vanishes on these generators. -/
theorem finite_setOf_mem_fixedSide (hj : Surjective j) (x : FreeGroupBasis (Fin g) G)
    (hw : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (standardTuple a b (k, q k))) = 1) → w = 1)
    (hε : ∀ k, ε k = 1 ∨ ε k = Sweep.negOne) :
    {χ : Γ →* Circle |
      abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) ∧
        abelianRep χ ∈ fixedSide a b q ε}.Finite := by
  refine ((finite_setOf_apply_sq_eq_one x hw).image fun η => η.comp j).subset ?_
  rintro χ ⟨h₁, h₂⟩
  obtain ⟨η, rfl⟩ := exists_comp_eq_of_abelianRep_mem (p := MonoidHom.id Γ) surjective_id hj h₁
  refine ⟨η, fun k => ?_, rfl⟩
  have h3 := congrArg (fun A : specialUnitaryGroup (Fin 2) ℂ => A.1 0 0) (h₂ k)
  rcases hε k with h4 | h4
  · rw [h4] at h3
    have h5 : (η (j (standardTuple a b (k, q k))) : ℂ) = 1 := by
      simpa [abelianRep, Gauge.coe_torusSU2] using h3
    rw [h5, one_pow]
  · rw [h4, Sweep.coe_negOne] at h3
    have h5 : (η (j (standardTuple a b (k, q k))) : ℂ) = -1 := by
      simpa [abelianRep, Gauge.coe_torusSU2] using h3
    rw [h5, neg_one_sq]

/-- Clean meetings at central characters, without any twist. -/
theorem meetCleanly_fixedSide (hab : IsStandardGenerators a b) (hj : Surjective j)
    (x : FreeGroupBasis (Fin g) G)
    (hw : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (standardTuple a b (k, q k))) = 1) → w = 1)
    (hε : ∀ k A, Commute (ε k) A) (hχ : ∀ γ, (χ γ : ℂ) ^ 2 = 1)
    (h₁ : abelianRep χ ∈ range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
    (h₂ : abelianRep χ ∈ fixedSide a b q ε) :
    MeetCleanly (range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
      (fixedSide a b q ε) χ := by
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz₁, hz₂⟩
    rw [normalVectors_fixedSide hab hε h₂] at hz₂
    obtain ⟨f, hf⟩ := exists_addMonoidHom_of_mem_normalVectors hj hχ h₁ hz₁
    have h3 : ∀ r : ℂ →+ ℝ, ∀ γ, r (z γ) = 0 := fun r γ => by
      have h4 := hw (r.comp f).toMultiplicativeRight fun k => by
        change Multiplicative.ofAdd (r (f (.ofMul (j _)))) = 1
        rw [hf, hz₂.2 k, map_zero]
        rfl
      rw [← hf]
      exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h4 (j γ))
    exact ⟨0, funext fun γ => (zero_mul _).trans (Complex.ext (h3 Complex.reAddGroupHom γ).symm
      (h3 Complex.imAddGroupHom γ).symm)⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨(isRegularAt_range x hj h₁).coboundary_mem c,
      (isRegularAt_fixedSide hab hε h₂).coboundary_mem c⟩

/-! ### The two ends of a sweep -/

namespace Sweep

/-- The values on the generators of one of the two slopes of the sweep. -/
theorem range_sideRep_fst (hab : IsStandardGenerators a b) {e : ℝ} (he : |e| = 1) :
    range (sideRep hab i id (slide e)) = fixedSide a b 1 (update 1 i (slide e 1)) := by
  have hc : ∀ A, Commute (id A) (slide e A) := fun A => commute_slide (Commute.refl A) e
  ext ρ
  constructor
  · rintro ⟨y, rfl⟩ k
    refine (sideRep_snd hab (hc _) k).trans ?_
    rw [slide_eq_slide he _ 1]
  · intro h
    refine ⟨fun k => ρ (a k), hab.hom_ext_tuple ?_⟩
    rw [sideRep_comp hab (hc _)]
    funext ⟨k, l⟩
    fin_cases l
    · simp [sideTuple]
    · refine Eq.trans ?_ (h k).symm
      simp [sideTuple, slide_eq_slide he _ 1]

/-- The values on the generators of the other slope. -/
theorem range_sideRep_snd (hab : IsStandardGenerators a b) {e : ℝ} (he : |e| = 1) :
    range (sideRep hab i (slide e) fun A => A⁻¹) =
      fixedSide a b (update 1 i 0) (update 1 i (slide e 1)) := by
  have hc : ∀ A, Commute (slide e A) A⁻¹ := fun A =>
    (commute_slide (Commute.refl A) e).symm.inv_right
  ext ρ
  constructor
  · rintro ⟨y, rfl⟩ k
    rcases eq_or_ne k i with rfl | hk
    · have h1 := sideRep_fst hab (hc (y k)) k
      simpa [slide_eq_slide he _ 1] using h1
    · have h1 := sideRep_snd hab (hc (y i)) k
      simpa [hk] using h1
  · intro h
    refine ⟨update (fun k => ρ (a k)) i (ρ (b i))⁻¹, hab.hom_ext_tuple ?_⟩
    rw [sideRep_comp hab (hc _)]
    funext ⟨k, l⟩
    have hk := h k
    rcases eq_or_ne k i with rfl | hk'
    · fin_cases l
      · simpa [sideTuple, slide_eq_slide he _ 1] using hk.symm
      · simp [sideTuple]
    · fin_cases l
      · simp [sideTuple, hk']
      · simpa [sideTuple, hk'] using hk.symm

/-- **General position for a sweep.**  Let `j` be the map to the free group of a handlebody, and let
no real homomorphism of this group vanish on the curves of one of the two slopes at the end of the
sweep on the handle `i`.  Then twists along curves that cut off handles and detect all crossed
homomorphisms move the representations of the handlebody such that they meet those of the two slopes
cleanly at all common characters, and such that no normal vector at the corner lies in the closed
quadrant but the velocities of conjugation. -/
theorem exists_twistProd_goodPosition (hab : IsStandardGenerators a b) (i : Fin g) {e : ℝ}
    (he : |e| = 1) (hj : Surjective j) (x : FreeGroupBasis (Fin g) G)
    (hb : ∀ w : G →* Multiplicative ℝ, (∀ k, w (j (b k)) = 1) → w = 1)
    (ha : ∀ w : G →* Multiplicative ℝ, w (j (a i)) = 1 → (∀ k, k ≠ i → w (j (b k)) = 1) → w = 1) :
    ∃ (m : ℕ) (T : Fin m → HandleCurve Γ g) (s : Fin m → ℝ), (∀ n, (T n).IsPositive a b) ∧
      IsDetecting T ∧
      (∀ χ : Γ →* Circle,
        abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
        abelianRep χ ∈ range (sideRep hab i id (slide e)) →
          MeetCleanly
            (twistProd T s '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
            (range (sideRep hab i id (slide e))) χ) ∧
      (∀ χ : Γ →* Circle,
        abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
        abelianRep χ ∈ range (sideRep hab i (slide (-e)) fun A => A⁻¹) →
          MeetCleanly
            (twistProd T s '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j)
            (range (sideRep hab i (slide (-e)) fun A => A⁻¹)) χ) ∧
      ∀ χ : Γ →* Circle,
        abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) →
        (∃ γ, (χ γ : ℂ) ^ 2 ≠ 1) → (χ (a i) : ℂ) = -e → (χ (b i) : ℂ) = e →
        (∀ k, k ≠ i → (χ (b k) : ℂ) = 1) →
        ∀ z ∈ normalVectors
          (twistProd T s '' range fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) χ,
          (∀ k, k ≠ i → z (b k) = 0) → 0 ≤ (z (a i) * conj (z (b i))).re →
            ∃ c, ∀ γ, z γ = c * ((χ γ : ℂ) ^ 2 - 1) := by
  have he2 : (e : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← sq_abs, he, one_pow, Complex.ofReal_one]
  have hcentral : ∀ {e : ℝ}, |e| = 1 → slide e 1 = 1 ∨ slide e 1 = negOne := fun he => by
    rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
    · exact Or.inl (slide_one 1)
    · exact Or.inr (slide_neg_one 1)
  -- the two sides of the sweep
  let q : Bool → Fin g → Fin 2 := fun l => cond l 1 (update 1 i 0)
  let ε : Bool → Fin g → specialUnitaryGroup (Fin 2) ℂ := fun l =>
    update 1 i (slide (cond l e (-e)) 1)
  have hε : ∀ l k, ε l k = 1 ∨ ε l k = negOne := fun l k => by
    rcases eq_or_ne k i with rfl | hk
    · simp only [ε, update_self]
      exact hcentral (by cases l <;> simpa using he)
    · simp [ε, hk]
  have hεc : ∀ l k A, Commute (ε l k) A := fun l k A => by
    rcases hε l k with h | h <;> rw [h]
    · exact Commute.one_left A
    · exact commute_negOne A
  have hw : ∀ l, ∀ w : G →* Multiplicative ℝ,
      (∀ k, w (j (standardTuple a b (k, q l k))) = 1) → w = 1 := by
    rintro (_ | _) w h
    · refine ha w (by simpa [q] using h i) fun k hk => by simpa [q, hk] using h k
    · exact hb w h
  let κ := Σ l, {χ : Γ →* Circle |
    abelianRep χ ∈ range (fun σ : G →* specialUnitaryGroup (Fin 2) ℂ => σ.comp j) ∧
      abelianRep χ ∈ fixedSide a b (q l) (ε l)}
  have : Finite κ := by
    have := fun l => (finite_setOf_mem_fixedSide hj x (hw l) (hε l)).to_subtype
    infer_instance
  let A : Set κ := {k | k.1 = true ∧ (∃ γ, (k.2.1 γ : ℂ) ^ 2 ≠ 1) ∧ (k.2.1 (a i) : ℂ) = -e ∧
    (k.2.1 (b i) : ℂ) = e ∧ ∀ l, l ≠ i → (k.2.1 (b l) : ℂ) = 1}
  have hsq : ∀ k ∈ A, ∀ l, (k.2.1 (b l) : ℂ) ^ 2 = 1 := fun k hk l => by
    rcases eq_or_ne l i with rfl | hl
    · rw [hk.2.2.2.1, he2]
    · rw [hk.2.2.2.2 l hl, one_pow]
  obtain ⟨m, T, s, hT, hd, hc, h⟩ := exists_twistProd_meetCleanly_quadrant hab i (κ := κ)
    (V := fun k => fixedSide a b (q k.1) (ε k.1)) (χ := fun k => k.2.1)
    (fun k => isRegularAt_range x hj k.2.2.1)
    (fun k => isRegularAt_fixedSide hab (hεc k.1) k.2.2.2)
    (fun k hk => meetCleanly_fixedSide hab hj x (hw k.1) (hεc k.1) hk k.2.2.1 k.2.2.2)
    (A := A)
    hsq
    (fun k hk => by rw [hk.2.2.1, neg_sq, he2])
    (fun k hk => by
      by_contra! h0
      obtain ⟨γ, hγ⟩ := hk.2.1
      refine hγ (sub_eq_zero.1 (congrFun (IsCrossed.ext_of_surjective (χ := k.2.1)
        (surjective_lift_standardTuple hab) (z := fun γ => (k.2.1 γ : ℂ) ^ 2 - 1) (w := 0)
        (fun γ δ => ?_) (fun _ _ => by simp) fun p => ?_) γ))
      · simp only [map_mul, Circle.coe_mul]
        ring
      · rw [Pi.zero_apply, sub_eq_zero]
        obtain ⟨l, n⟩ := p
        fin_cases n
        · exact h0 l
        · exact hsq k hk l)
    (by
      rintro ⟨l, χ, h1, h2⟩ ⟨rfl, -⟩ z hz hzb
      rw [normalVectors_fixedSide hab (hεc true) h2]
      exact ⟨hz, hzb⟩)
  refine ⟨m, T, s, hT, hd, fun χ h1 h2 => ?_, fun χ h1 h2 => ?_, fun χ h1 h2 h3 h4 h5 => ?_⟩
  · rw [range_sideRep_fst hab he] at h2 ⊢
    exact hc ⟨true, χ, h1, h2⟩
  · rw [range_sideRep_snd hab (by rwa [abs_neg])] at h2 ⊢
    exact hc ⟨false, χ, h1, h2⟩
  · refine h ⟨true, χ, h1, fun k => ?_⟩ ⟨rfl, h2, h3, h4, h5⟩
    change Gauge.torusSU2 (χ (b k)) =
      update (1 : Fin g → specialUnitaryGroup (Fin 2) ℂ) i (slide e 1) k
    rcases eq_or_ne k i with rfl | hk
    · rw [update_self]
      rcases eq_or_eq_neg_of_abs_eq he with rfl | rfl
      · rw [slide_one, show χ (b k) = 1 from Circle.ext (by simpa using h4), map_one]
      · rw [slide_neg_one, show χ (b k) = -1 from Circle.ext (by simpa using h4)]
        refine Subtype.ext ?_
        rw [coe_negOne, Gauge.coe_torusSU2]
        ext i j
        fin_cases i <;> fin_cases j <;> simp
    · rw [update_of_ne hk, show χ (b k) = 1 from Circle.ext (by simpa using h5 k hk), map_one,
        Pi.one_apply]

end Sweep

end ComparisonTheorems.Walker
