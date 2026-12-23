/-
Rational weights for characters with a kernel.
-/
import Canon.Lemmas.CassonGordon.Signature.EigenSignature
import Canon.Lemmas.CassonGordon.Signature.PullWeight

/-!
# Weights for characters with a kernel

A rational weight of the image of a character pulls back to a weight of the group.  Completed by
the projection off the classes fixed by the kernel it is a unit, and it computes the signature on
the eigenspace of the character for all isometric actions of the group.

## Main results

* `FarTopology.CG.exists_weight_eigenPart_of_range`.
-/

open Function MonoidAlgebra LinearMap.BilinForm

noncomputable section

namespace FarTopology.CG

variable {G R : Type} [CommGroup G] [Fintype G] [CommGroup R] (φ : G →* R) [Fintype φ.ker]

/-- An element times the average over the kernel is the pull-back of its image. -/
theorem mul_subgroupAverage_eq_pullWeight (a : ℚ[G]) :
    a * subgroupAverage φ.ker = pullWeight φ (a.mapDomain φ) := by
  classical
  induction a using MonoidAlgebra.induction_on with
  | of h =>
    ext x
    rw [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, coeff_pullWeight, ← pullWeight_one]
    simp [coeff_pullWeight, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
      Finsupp.single_apply, eq_comm (a := (1 : R)), inv_mul_eq_one]
  | add a b ha hb =>
    rw [add_mul, ha, hb, MonoidAlgebra.mapDomain_add]
    ext x
    simp [coeff_pullWeight, mul_add]
  | smul r a ha =>
    rw [smul_mul_assoc, ha, MonoidAlgebra.mapDomain_smul]
    ext x
    simp [coeff_pullWeight, mul_left_comm]

omit [Fintype G] in
/-- The real image of a multiple. -/
theorem mapRingHom_castHom_smul (r : ℚ) (a : ℚ[G]) :
    MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) (r • a) =
      (r : ℝ) • MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) a := by
  ext g
  simp

omit [Fintype G] in
/-- The evenness of an element gives that of its real image. -/
theorem mapDomain_inv_mapRingHom {w : ℚ[G]} (hw : w.mapDomain (·⁻¹) = w) :
    (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w).mapDomain (·⁻¹) =
      MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) w := by
  ext g
  show Finsupp.mapDomain (·⁻¹) _ g = _
  conv_lhs => rw [← inv_inv g]
  rw [Finsupp.mapDomain_apply inv_injective]
  simp only [MonoidAlgebra.coeff_mapRingHom]
  exact congrArg _ (by conv_lhs => rw [← hw]
                       exact Finsupp.mapDomain_apply inv_injective w.coeff g)

/-- **The weight of an eigenspace of a character with a kernel.** -/
theorem exists_weight_eigenPart_of_range (χ : G →* Circle) {j : ℕ}
    (hj : j < Nat.card χ.range) :
    ∃ q : ℚ[G], IsUnit q ∧ q.mapDomain (·⁻¹) = q ∧
      ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
        (C : LinearMap.BilinForm ℝ W) (σ : Representation ℝ G W), C.IsSymm →
        (∀ g x y, C (σ g x) (σ g y) = C x y) →
          signatureOn (C.compl₂ (σ.asAlgebraHom (MonoidAlgebra.mapRingHom G (Rat.castHom ℝ) q)))
              ⊤ = C.signatureOn ⊤ - 2 * C.signatureOn (eigenPart χ σ j) := by
  classical
  have : Finite χ.range := Finite.of_surjective χ.rangeRestrict χ.rangeRestrict_surjective
  let _ : Fintype χ.range := Fintype.ofFinite _
  set φ := χ.rangeRestrict
  have hφ : Surjective φ := χ.rangeRestrict_surjective
  have : Fintype φ.ker := Fintype.ofFinite _
  obtain ⟨q', hu', he', -, hq'⟩ := exists_weight_eigenPart χ.range.subtype Subtype.val_injective
    (j := j) (by rwa [Fintype.card_eq_nat_card])
  set s := surjInv hφ
  have hlift : ∀ a : ℚ[χ.range], (a.mapDomain s).mapDomain φ = a := fun a => by
    ext g
    show Finsupp.mapDomain φ (Finsupp.mapDomain s a.coeff) g = _
    rw [← Finsupp.mapDomain_comp, show ⇑φ ∘ s = id from funext (surjInv_eq hφ),
      Finsupp.mapDomain_id]
  set e := subgroupAverage φ.ker
  have he2 : e * e = e := subgroupAverage_mul_self _
  set Q := q'.mapDomain s
  set q := Q * e + (1 - e) with hqdef
  have heven : q.mapDomain (·⁻¹) = q := by
    have hinv : ∀ x y : ℚ[G], (x * y).mapDomain (·⁻¹) = x.mapDomain (·⁻¹) * y.mapDomain (·⁻¹) :=
      fun x y => MonoidAlgebra.mapDomain_mul (invMonoidHom : G →* G) x y
    have hsub : ∀ x y : ℚ[G], (x - y).mapDomain (·⁻¹) = x.mapDomain (·⁻¹) - y.mapDomain (·⁻¹) :=
      fun x y => eq_sub_of_add_eq (by rw [← MonoidAlgebra.mapDomain_add, sub_add_cancel])
    have h : Q.mapDomain (·⁻¹) * e = Q * e := by
      rw [mul_subgroupAverage_eq_pullWeight, mul_subgroupAverage_eq_pullWeight, hlift]
      congr 1
      ext g
      show Finsupp.mapDomain φ (Finsupp.mapDomain (·⁻¹) Q.coeff) g = _
      rw [← Finsupp.mapDomain_comp, show ⇑φ ∘ (·⁻¹) = (·⁻¹) ∘ ⇑φ from funext fun a => map_inv φ a,
        Finsupp.mapDomain_comp]
      show (MonoidAlgebra.mapDomain (·⁻¹) (Q.mapDomain φ)).coeff g = _
      rw [hlift, he']
    rw [hqdef, MonoidAlgebra.mapDomain_add, hinv, hsub, mapDomain_inv_subgroupAverage, h,
      MonoidAlgebra.one_def, MonoidAlgebra.mapDomain_single, inv_one]
  refine ⟨q, ?_, heven, fun W _ _ _ C σ hC hσ => ?_⟩
  · obtain ⟨u, rfl⟩ := hu'
    set P := (↑u⁻¹ : ℚ[χ.range]).mapDomain s
    refine IsUnit.of_mul_eq_one (P * e + (1 - e)) ?_
    have h : Q * P * e = e := by
      rw [mul_subgroupAverage_eq_pullWeight, MonoidAlgebra.mapDomain_mul, hlift, hlift,
        Units.mul_inv, pullWeight_one]
    rw [hqdef]
    linear_combination h + (1 + Q * P - Q - P) * he2
  -- real coefficients
  set f := MonoidAlgebra.mapRingHom G (Rat.castHom ℝ)
  set A := σ.asAlgebraHom
  set E := A (f e)
  have hEA : ∀ w x, A (f (w * e)) x = A (f w) (E x) := fun w x => by
    rw [map_mul, map_mul]
    rfl
  have hEE : ∀ x, E (E x) = E x := fun x => by rw [← hEA, he2]
  have hself := apply_asAlgebraHom_real hσ
    (mapDomain_inv_mapRingHom (mapDomain_inv_subgroupAverage (K := φ.ker)))
  set fix := LinearMap.range E
  set mov := LinearMap.ker E
  have hfix : ∀ x ∈ fix, E x = x := fun x ⟨y, hy⟩ => hy ▸ hEE y
  have hq1 : ∀ x, A (f q) x = A (f Q) (E x) + (x - E x) := fun x => by
    rw [hqdef, map_add, map_add, LinearMap.add_apply, hEA, map_sub, map_one, map_sub, map_one]
    rfl
  -- the action of the image on the fixed part
  have hker : ∀ k ∈ φ.ker, ∀ x ∈ fix, σ k x = x := fun k hk x hx => by
    conv_lhs => rw [← hfix x hx]
    rw [← σ.asAlgebraHom_single_one, show (single k 1 : ℝ[G]) = f (single k 1) by
      simp [f], ← hEA, single_mul_subgroupAverage φ.ker ⟨k, hk⟩]
    exact hfix x hx
  have hmemfix : ∀ g, ∀ x ∈ fix, σ g x ∈ fix := fun g x hx => by
    refine ⟨σ g x, ?_⟩
    rw [← σ.asAlgebraHom_single_one, show (single g 1 : ℝ[G]) = f (single g 1) by simp [f]]
    show A (f e) (A (f (single g 1)) x) = A (f (single g 1)) x
    rw [← Module.End.mul_apply, ← map_mul, ← map_mul, mul_comm e, hEA, hfix x hx]
  have hmove : ∀ g g', φ g = φ g' → ∀ x ∈ fix, σ g x = σ g' x := fun g g' h x hx => by
    have hk := hker (g'⁻¹ * g) (by rw [MonoidHom.mem_ker, map_mul, map_inv, h, inv_mul_cancel]) x hx
    conv_rhs => rw [← hk]
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]
  let τ : Representation ℝ χ.range fix :=
    { toFun := fun r => (σ (s r)).restrict (hmemfix _)
      map_one' := LinearMap.ext fun x => Subtype.ext <| by
        show σ (s 1) x = x
        rw [hmove (s 1) 1 (by rw [map_one]; exact surjInv_eq hφ 1) x x.2, map_one]
        rfl
      map_mul' := fun a b => LinearMap.ext fun x => Subtype.ext <| by
        show σ (s (a * b)) x = σ (s a) (σ (s b) x)
        rw [hmove _ (s a * s b)
            (by rw [map_mul, surjInv_eq hφ, surjInv_eq hφ, surjInv_eq hφ]) x x.2,
          map_mul]
        rfl }
  have hτ : ∀ g (x : fix), (τ (φ g) x : W) = σ g x := fun g x =>
    hmove _ g (surjInv_eq hφ _) x x.2
  set C' := C.restrict fix
  -- the weight on the two parts
  set D : LinearMap.BilinForm ℝ W := C.compl₂ (A (f q))
  have hDsymm : D.IsSymm := ⟨fun x y => by
    show C x (A (f q) y) = C y (A (f q) x)
    rw [apply_asAlgebraHom_real hσ (mapDomain_inv_mapRingHom heven)]
    exact hC.eq _ _⟩
  have horth : ∀ x ∈ fix, ∀ y ∈ mov, C x y = 0 := fun x hx y hy => by
    rw [← hfix x hx, ← hself, show E y = 0 from hy, map_zero]
  have hmov : ∀ y ∈ mov, A (f q) y = y := fun y hy => by
    rw [hq1, show E y = 0 from hy, map_zero, sub_zero, zero_add]
  have hfmem : ∀ x, E x ∈ fix := fun x => ⟨x, rfl⟩
  have hmmem : ∀ x, x - E x ∈ mov := fun x => by
    show E (x - E x) = 0
    rw [map_sub, hEE, sub_self]
  have htop : fix ⊔ mov = ⊤ := eq_top_iff.2 fun x _ =>
    Submodule.mem_sup.2 ⟨_, hfmem x, _, hmmem x, add_sub_cancel _ _⟩
  have hDD : D.signatureOn ⊤ = D.signatureOn fix + D.signatureOn mov := by
    rw [← htop]
    exact signatureOn_sup hDsymm fun x hx y hy => by
      show C x (A (f q) y) = 0
      rw [hmov y hy]
      exact horth x hx y hy
  have hCC : C.signatureOn ⊤ = C.signatureOn fix + C.signatureOn mov := by
    rw [← htop]
    exact signatureOn_sup hC horth
  have hmov' : D.signatureOn mov = C.signatureOn mov :=
    signatureOn_eq_of_pullback D C mov.range_subtype mov.range_subtype fun y => by
      show C (y : W) (A (f q) y) = _
      rw [hmov y y.2]
      rfl
  have halg : ∀ (a : ℚ[G]) (x : fix),
      (τ.asAlgebraHom (MonoidAlgebra.mapRingHom _ (Rat.castHom ℝ) (a.mapDomain φ)) x : W) =
        A (f a) x := fun a x => by
    induction a using MonoidAlgebra.induction_on with
    | of g => simp [A, f, Representation.asAlgebraHom_single, hτ]
    | add a b ha hb => simp [MonoidAlgebra.mapDomain_add, ha, hb]
    | smul r a ha =>
      rw [MonoidAlgebra.mapDomain_smul]
      simp only [mapRingHom_castHom_smul, map_smul, LinearMap.smul_apply, f]
      rw [Submodule.coe_smul, ha]
  have hfix' : D.signatureOn fix = signatureOn (C'.compl₂ (τ.asAlgebraHom
      (MonoidAlgebra.mapRingHom _ (Rat.castHom ℝ) q'))) ⊤ :=
    signatureOn_eq_of_pullback D _ fix.range_subtype (p' := LinearMap.id) LinearMap.range_id
      fun x => by
        show C (x : W) (A (f q) x) = C (x : W) _
        rw [hq1, hfix _ x.2, sub_self, add_zero, ← hlift q']
        exact congrArg _ (halg Q x).symm
  have hC' : C'.signatureOn ⊤ = C.signatureOn fix :=
    signatureOn_eq_of_pullback C' C (p := LinearMap.id) (p' := fix.subtype) LinearMap.range_id
      fix.range_subtype fun x => rfl
  -- the two eigenspaces
  have hm : eigenMultiplicity χ j = eigenMultiplicity χ.range.subtype j := by
    have h : (∀ g, (χ g : ℂ) ^ (2 * j) = 1) ↔
        ∀ r : χ.range, (χ.range.subtype r : ℂ) ^ (2 * j) = 1 :=
      ⟨fun h r => by obtain ⟨g, rfl⟩ := hφ r; exact h g, fun h g => h (φ g)⟩
    simp only [eigenMultiplicity, h]
  have hcard : (Fintype.card G : ℝ) = Nat.card φ.ker * Fintype.card χ.range := by
    have h := φ.sum_comp_of_surjective hφ fun _ => (1 : ℝ)
    simpa using h
  have hE : ∀ x, A (eigenIdempotent χ j) x =
      (τ.asAlgebraHom (eigenIdempotent χ.range.subtype j) ⟨E x, hfmem x⟩ : W) := fun x => by
    have h1 : ∀ k : φ.ker, A (eigenIdempotent χ j) (σ k x) = A
        (eigenIdempotent χ j) x := fun k => by
      rw [← σ.asAlgebraHom_single_one, ← Module.End.mul_apply, ← map_mul]
      refine congrArg (fun w => A w x) ?_
      ext g
      have hk : χ (k : G) = 1 := congrArg Subtype.val (MonoidHom.mem_ker.1 k.2)
      simp [coeff_eigenIdempotent, hk]
    have h2 : A (eigenIdempotent χ j) (E x) = A (eigenIdempotent χ j) x := by
      simp only [E, e, f, subgroupAverage, mapRingHom_castHom_smul, map_sum, map_smul,
        MonoidAlgebra.mapRingHom_single, map_one, A, σ.asAlgebraHom_single_one,
        LinearMap.smul_apply, LinearMap.sum_apply]
      simp only [A] at h1
      simp [h1, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have : Nonempty {x // φ x = 1} := ⟨⟨1, map_one φ⟩⟩
      rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul]
    rw [← h2]
    simp only [eigenIdempotent, map_sum, A, Representation.asAlgebraHom_single,
      LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul]
    have key := φ.sum_comp_of_surjective hφ fun r : χ.range =>
      ((eigenMultiplicity χ j : ℝ) * (((r : Circle) : ℂ) ^ j).re / Fintype.card G) •
        (τ r ⟨E x, hfmem x⟩ : W)
    simp only [hτ] at key
    refine (Finset.sum_congr rfl fun g _ => ?_).trans (key.trans ?_)
    · rw [mul_div_assoc]
      rfl
    · rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hm, hcard]
      congr 1
      have : (Nat.card φ.ker : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
      simp only [Subgroup.coe_subtype]
      field_simp
  have heig : C.signatureOn (eigenPart χ σ j) =
      C'.signatureOn (eigenPart χ.range.subtype τ j) := by
    refine (signatureOn_eq_of_pullback C' C
      (p := τ.asAlgebraHom (eigenIdempotent χ.range.subtype j))
      (p' := fix.subtype ∘ₗ τ.asAlgebraHom (eigenIdempotent χ.range.subtype j)) rfl ?_
      fun x => rfl).symm
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x, by rw [hE, show (⟨E x, hfmem x⟩ : fix) = x from Subtype.ext (hfix _ x.2)]; rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨_, (hE x).symm⟩
  rw [hDD, hfix', hmov', hq' _ C' τ ⟨fun x y => hC.eq (x : W) y⟩ fun r x y => hσ _ x y, hCC, hC',
    heig]
  ring

end FarTopology.CG

end
