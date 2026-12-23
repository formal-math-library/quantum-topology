import Canon.Lemmas.FurtherTheory.OblomkovRozansky.FunctionMap
import Canon.Lemmas.OblomkovRozansky.InvariantCoordinates
import Canon.Lemmas.StatementNotions.OblomkovRozansky.PointMatrix
import Canon.MatrixFactorization.Equivariant.Sections
import Canon.OblomkovRozansky.KoszulMatrices.StrandCrossing.Sanity
import Canon.OblomkovRozansky.KoszulMatrices.Twist

/-!
# Tests of the twists of equivariant factorizations

A function that the group multiplies by the inverse of a character is a map from the twist by this
character: on two strands `u₂₁` has the characters of the diagonal entries of both copies of `B`,
and `x̃₂₁` and the potential those of `T_sc`.  Twists compose by products and are equivalences, and
over a point they determine the character.  The twist of the positive crossing by `⟨-χ_i, χ_{i+1}⟩`,
the example of the source, is inverse to it.
-/

noncomputable section

open CategoryTheory Matrix MatrixFactorization OblomkovRozansky

namespace FurtherTheory.CharacterTwistSanity

open PointMatrix (line line_rep)

variable {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {n ℓ : ℕ} {S : BorelSpace G R₀ n ℓ}
  {F : S.Point → ℂ} {X Y : MixedFactorization S F} {χ ψ : EquivGroup G n ℓ →* ℂˣ}
  {hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ}
  {hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing R₀ n ℓ}

/-- The weights of the copies of `B` and of `T_sc` are regular characters. -/
theorem exists_character (w : Fin ℓ → Fin n → ℤ) (p r : ℤ) :
    ∃ χ : EquivGroup G n ℓ →* ℂˣ, (fun h => (χ h : ℂ)) ∈ equivGroupRing R₀ n ℓ ∧
      ∀ h, χ h = (∏ k, ∏ i, copyEntry G k i h ^ w k i) * h.2.2.1 ^ p * h.2.2.2 ^ r := by
  refine ⟨((∏ k, ∏ i, torusEntry G k i ^ w k i) * scaleCharacter G n ℓ ^ p *
    muCharacter G n ℓ ^ r).comp (strongProj G n ℓ), (mul_mem (mul_mem (prod_mem fun k _ =>
      prod_mem fun i _ => zpow_mem (torusEntry_mem k i) _) (zpow_mem scaleCharacter_mem p))
        (zpow_mem muCharacter_mem r)).2.1, fun h => ?_⟩
  simp [MonoidHom.finsetProd_apply]
  rfl

/-- A function that the group multiplies by `χ⁻¹` is a map from the twist by `χ`. -/
theorem exists_multiplication {f : S.Point → ℂ} (hf : f ∈ S.ring)
    (hw : ∀ (h : EquivGroup G n ℓ) z, χ h * f (h • z) = f z) (X : MixedFactorization S F) :
    ∃ φ : (characterTwist χ hχ).obj X ⟶ X, ∀ z v, φ.field ∅ z v = f z • v :=
  ⟨X.functionHom (twistCharacter χ hχ) hf hw, fun z v =>
    LinearMap.congr_fun (congrFun (Forms.single_apply_self ∅
      fun z => f z • (LinearMap.id : X.carrier →ₗ[ℂ] X.carrier)) z) v⟩

/-- Twists compose by the product of the characters. -/
theorem twist_twist (h : (fun h => ((χ * ψ) h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    (characterTwist χ hχ).obj ((characterTwist ψ hψ).obj X) = (characterTwist (χ * ψ) h).obj X := by
  simp only [characterTwist]
  congr 1
  refine MonoidHom.ext (M := EquivGroup G n ℓ) (N := Module.End ℂ X.carrier) fun g => ?_
  exact smul_smul (χ g : ℂ) (ψ g : ℂ) (X.rep g)

/-- The trivial character changes nothing. -/
theorem twist_one (h : (fun h => ((1 : EquivGroup G n ℓ →* ℂˣ) h : ℂ)) ∈ equivGroupRing R₀ n ℓ) :
    (characterTwist 1 h).obj X = X := by
  have e : ∀ g, ((1 : EquivGroup G n ℓ →* ℂˣ) g : ℂ) • X.rep g = X.rep g := fun g => by simp
  simp only [characterTwist, e]
  rfl

/-- The maps between twists are those between the factorizations. -/
theorem map_surjective (g : (characterTwist χ hχ).obj X ⟶ (characterTwist χ hχ).obj Y) :
    ∃ f : X ⟶ Y, f.field = g.field ∧ (characterTwist χ hχ).map f = g :=
  ⟨{ field := g.field
     homogeneous :=
      { regular := g.homogeneous.regular
        parity := g.homogeneous.parity
        equivariant := fun s T z w => by
          let L : X.carrier →ₗ[ℂ] Y.carrier := g.field T (strongIncl G n ℓ s • z)
          have hc (c d : ℂ) (v : Y.carrier) : c • d • v = d • c • v := smul_comm c d v
          exact smul_right_injective _ (χ (strongIncl G n ℓ s)).ne_zero
            ((L.map_smul _ _).symm.trans ((g.homogeneous.equivariant s T z w).trans (hc _ _ _))) }
     comm := fun m hm =>
      (congrArg (S.act X.sign Y.sign g.field)
        (EquivariantFactorization.twist_total (twistCharacter χ hχ) m).symm).trans
        ((g.comm m hm).trans (EquivariantFactorization.twist_total (twistCharacter χ hχ) _)) },
    rfl, rfl⟩

/-- Over a point the twists of the trivial factorization by characters that differ on the tori are
not isomorphic. -/
theorem point_iso {χ ψ : EquivGroup Unit n 1 →* ℂˣ}
    {hχ : (fun h => (χ h : ℂ)) ∈ equivGroupRing unitFunctions n 1}
    {hψ : (fun h => (ψ h : ℂ)) ∈ equivGroupRing unitFunctions n 1}
    (i : (characterTwist χ hχ).obj (line n) ≅ (characterTwist ψ hψ).obj (line n))
    (s : StrongGroup Unit n 1) : χ (strongIncl Unit n 1 s) = ψ (strongIncl Unit n 1 s) := by
  let z : (ChangeExamples.pointSpace n).Point := ()
  let v : (line n).carrier := (1 : ExteriorAlgebra ℂ (Fin 0 → ℂ))
  let L : (line n).carrier →ₗ[ℂ] (line n).carrier := i.hom.field ∅ z
  have hv : L v ≠ 0 := fun h => one_ne_zero (α := ExteriorAlgebra ℂ (Fin 0 → ℂ)) <| by
    have h1 := (comp_field_empty i.hom i.inv z v).symm
    rw [i.hom_inv_id] at h1
    exact (id_field_empty _ z v).symm.trans (h1.symm.trans
      ((congrArg (i.inv.field ∅ z) h).trans (map_zero _)))
  have h := i.hom.homogeneous.equivariant s ∅ z v
  have h1 : L ((χ (strongIncl Unit n 1 s) : ℂ) • (line n).rep (strongIncl Unit n 1 s) v) =
      ((monomialWeight Unit (∅ : Finset (Root n 1)) s : ℂ) * (s.2.2.2 : ℂ) ^ (0 : ℤ)) •
        (ψ (strongIncl Unit n 1 s) : ℂ) • (line n).rep (strongIncl Unit n 1 s) (L v) := h
  rw [line_rep, line_rep, map_smul] at h1
  exact Units.ext (smul_left_injective ℂ hv (h1.trans (by simp)))

/-- A twist is another factorization if the character of an element of the tori that fixes a point
has a power by the rank other than one. -/
theorem isEmpty_iso_twist {s : StrongGroup G n ℓ} {z : S.Point} (hz : strongIncl G n ℓ s • z = z)
    (h : χ (strongIncl G n ℓ s) ^ Module.finrank ℂ X.carrier ≠ 1) :
    IsEmpty ((characterTwist χ hχ).obj X ≅ X) := by
  refine ⟨fun i => h ?_⟩
  let L : X.carrier →ₗ[ℂ] X.carrier := i.hom.field ∅ z
  let M : X.carrier →ₗ[ℂ] X.carrier := i.inv.field ∅ z
  let ρ := X.rep (strongIncl G n ℓ s)
  have hL : M ∘ₗ L = LinearMap.id := LinearMap.ext fun v => by
    have h1 := (comp_field_empty i.hom i.inv z v).symm
    rw [i.hom_inv_id] at h1
    exact h1.trans (id_field_empty _ z v)
  have hρ : ρ ∘ₗ X.rep (strongIncl G n ℓ s)⁻¹ = LinearMap.id := by
    rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]
    rfl
  have he : L ∘ₗ ((χ (strongIncl G n ℓ s) : ℂ) • ρ) = ρ ∘ₗ L := LinearMap.ext fun v => by
    have h2 := i.hom.homogeneous.equivariant s ∅ z v
    rw [hz] at h2
    exact h2.trans (by simp [monomialWeight]; rfl)
  have hd := congrArg LinearMap.det he
  have h3 := congrArg LinearMap.det hL
  have h4 := congrArg LinearMap.det hρ
  rw [LinearMap.det_comp, LinearMap.det_id] at h3 h4
  rw [LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_smul] at hd
  refine Units.ext ?_
  have h5 : LinearMap.det L ≠ 0 := right_ne_zero_of_mul_eq_one h3
  have h6 : LinearMap.det ρ ≠ 0 := left_ne_zero_of_mul_eq_one h4
  refine mul_right_cancel₀ (mul_ne_zero h5 h6) ?_
  push_cast
  linear_combination hd

/-- The example of the source: the twist of the crossing `C_+^(i)` by `⟨-χ_i, χ_{i+1}⟩` is the
negative one, which is inverse to it. -/
theorem negative_crossing (i : Fin (n - 1)) :
    ∃ (χ : EquivGroup (GL (Fin n) ℂ) n 2 →* ℂˣ) (hχ : (fun h => (χ h : ℂ)) ∈
        equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin n) ℂ) n 2),
      (∀ h, χ h = (copyEntry _ 0 (leftStrand i) h)⁻¹ * copyEntry _ 1 (rightStrand i) h) ∧
      Nonempty ((homotopyClass n).obj (convolutionObj (strandCrossing i true)
        ((characterTwist χ hχ).obj (strandCrossing i true))) ≅
          (homotopyClass n).obj (unitMatrixFactorization n)) := by
  obtain ⟨f⟩ := StrandCrossingSanity.crossing_inverse i true
  have h (Y) (e : Nonempty ((homotopyClass n).obj (strandCrossing i false) ≅
      (homotopyClass n).obj Y)) : Nonempty ((homotopyClass n).obj (convolutionObj
        (strandCrossing i true) Y) ≅ (homotopyClass n).obj (unitMatrixFactorization n)) :=
    e.map fun e => (convolution n).mapIso ((Iso.refl _).prod e.symm) ≪≫ f
  exact ⟨_, _, fun _ => rfl, h _ (StrandCrossingSanity.crossing_twist i)⟩

/-- On two strands it is another factorization. -/
theorem negative_crossing_ne {χ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ} {hχ}
    (h : ∀ g, χ g = (copyEntry _ 0 0 g)⁻¹ * copyEntry _ 1 1 g) :
    IsEmpty ((homotopyClass 2).obj ((characterTwist χ hχ).obj (strandCrossing 0 true)) ≅
      (homotopyClass 2).obj (strandCrossing 0 true)) := by
  obtain rfl : χ = (copyEntry _ 0 0)⁻¹ * copyEntry _ 1 1 := MonoidHom.ext h
  obtain ⟨e⟩ := StrandCrossingSanity.crossing_twist (n := 2) 0
  exact ⟨fun f => (StrandCrossingSanity.crossing_distinct true).1.false (f.symm ≪≫ e.symm)⟩

section TwoStrands

variable {F : (configurationSpace 2 2).Point → ℂ} {χ : EquivGroup (GL (Fin 2) ℂ) 2 2 →* ℂˣ}
  {hχ : (fun h => (χ h : ℂ)) ∈
    equivGroupRing (LinearAlgebraicGroup.regularFunctions (Fin 2) ℂ) 2 2}

/-- The entry `u₂₁` has characters of both copies of `B`. -/
theorem corner_map (e : ∀ h, χ h = copyEntry _ 1 0 h / copyEntry _ 0 1 h)
    (X : MixedFactorization (configurationSpace 2 2) F) :
    ∃ φ : (characterTwist χ hχ).obj X ⟶ X, ∀ z v, φ.field ∅ z v = transition z 1 0 • v := by
  refine exists_multiplication (BorelSpace.mem_leftInvariants.1 (transition_mem 1 0)).1
    (fun h z => ?_) X
  have h0 : (h.2.1 0 : GL (Fin 2) ℂ).val 1 0 = 0 := (h.2.1 0).2 (by decide)
  have h1 : ((h.2.1 1 : GL (Fin 2) ℂ)⁻¹).val 1 0 = 0 := (h.2.1 1)⁻¹.2 (by decide)
  have h2 : (h.2.1 1 : GL (Fin 2) ℂ).val 0 0 * ((h.2.1 1 : GL (Fin 2) ℂ)⁻¹).val 0 0 = 1 :=
    borel_diag_mul_inv (h.2.1 1) 0
  have h3 := (copyEntry (GL (Fin 2) ℂ) 0 1 h).ne_zero
  have e1 : (copyEntry (GL (Fin 2) ℂ) 1 0 h : ℂ) = (h.2.1 1 : GL (Fin 2) ℂ).val 0 0 := rfl
  have e2 : (copyEntry (GL (Fin 2) ℂ) 0 1 h : ℂ) = (h.2.1 0 : GL (Fin 2) ℂ).val 1 1 := rfl
  rw [e, transition_smul, Units.val_div_eq_div_val, div_mul_eq_mul_div, div_eq_iff h3, e1, e2]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  linear_combination (h.2.1 0 : GL (Fin 2) ℂ).val 1 1 * transition z 1 0 * h2

/-- The entry `x̃₂₁` has weight `λ⁻²` and characters of one copy of `B`. -/
theorem framed_map (e : ∀ h, χ h = h.2.2.1 ^ 2 * copyEntry _ 0 0 h / copyEntry _ 0 1 h)
    (X : MixedFactorization (configurationSpace 2 2) F) :
    ∃ φ : (characterTwist χ hχ).obj X ⟶ X, ∀ z v, φ.field ∅ z v = framedX z 1 0 • v := by
  refine exists_multiplication (BorelSpace.mem_leftInvariants.1 (framedX_mem 1 0)).1
    (fun h z => ?_) X
  have h0 : (h.2.1 0 : GL (Fin 2) ℂ).val 1 0 = 0 := (h.2.1 0).2 (by decide)
  have h1 : ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val 1 0 = 0 := (h.2.1 0)⁻¹.2 (by decide)
  have h2 : (h.2.1 0 : GL (Fin 2) ℂ).val 0 0 * ((h.2.1 0 : GL (Fin 2) ℂ)⁻¹).val 0 0 = 1 :=
    borel_diag_mul_inv (h.2.1 0) 0
  have h3 := (copyEntry (GL (Fin 2) ℂ) 0 1 h).ne_zero
  have e1 : (copyEntry (GL (Fin 2) ℂ) 0 0 h : ℂ) = (h.2.1 0 : GL (Fin 2) ℂ).val 0 0 := rfl
  have e2 : (copyEntry (GL (Fin 2) ℂ) 0 1 h : ℂ) = (h.2.1 0 : GL (Fin 2) ℂ).val 1 1 := rfl
  have h4 : ((h.2.2.1 ^ 2 : ℂˣ) : ℂ) * ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) = 1 := by
    rw [← Units.val_mul, inv_pow, mul_inv_cancel, Units.val_one]
  rw [e, framedX_smul, Units.val_div_eq_div_val, Units.val_mul, div_mul_eq_mul_div, div_eq_iff h3,
    e1, e2]
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Fin.sum_univ_two, h0, h1]
  linear_combination (h.2.1 0 : GL (Fin 2) ℂ).val 1 1 * framedX z 1 0 *
    (((h.2.2.1 ^ 2 : ℂˣ) : ℂ) * ((h.2.2.1⁻¹ ^ 2 : ℂˣ) : ℂ) * h2 + h4)

/-- The potential has weight `μ²`. -/
theorem potential_map (e : ∀ h, χ h = (h.2.2.2 ^ 2)⁻¹)
    (X : MixedFactorization (configurationSpace 2 2) F) :
    ∃ φ : (characterTwist χ hχ).obj X ⟶ X, ∀ z v, φ.field ∅ z v = potential 2 z • v :=
  exists_multiplication (potential_mem 2) (fun h z => by
    rw [e, show potential 2 (h • z) = _ from potential_smul h z, ← mul_assoc,
      ← Units.val_pow_eq_pow_val, Units.inv_mul, one_mul]) X

end TwoStrands

end FurtherTheory.CharacterTwistSanity

end
