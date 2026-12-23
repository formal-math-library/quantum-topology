/-
The Verlinde category at a primitive root is modular, with simple objects labelled by diagrams.
-/
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.ModularityCriterion
import Canon.Lemmas.TensorCat.NormalisedModularRelation
import Canon.Lemmas.VerlindeSL.Fusion
import Canon.Lemmas.VerlindeSL.RibbonVer
import Canon.Lemmas.VerlindeSL.RotatedComplementDual

/-!
# The Verlinde category at a primitive root of unity

Let `n ≥ 2`, `l > n`, let `x` be a primitive `2 n l`-th root of unity and `q = x ^ (-n)`.  With
the braiding and the twist of the scalar `x` the Verlinde category is modular.  The objects of
the diagrams with fewer than `n` rows and at most `l - n` columns are simple, pairwise not
isomorphic, every object is a direct sum of them, and the dual of the object of a diagram is
that of its rotated complement.

## Main results

* `VerlindeSL.orderOf_sq_of_isPrimitiveRoot`: `q ^ 2` has order `l`.
* `VerlindeSL.Ver.isModular_twist`: modularity.
* `VerlindeSL.Ver.reducedObj`: the object of a diagram in a Pieri system.
* `VerlindeSL.Ver.reducedObj_spec`: the properties (a)–(d).
-/

open CategoryTheory MonoidalCategory Limits QuantumGroup KazhdanWenzl

namespace VerlindeSL

variable {q : ℂˣ} {n l : ℕ}

/-- If `x` is a primitive `2 n l`-th root of unity and `q = x ^ (-n)`, then `q ^ 2` has
order `l`. -/
theorem orderOf_sq_of_isPrimitiveRoot (hn : n ≠ 0) (hl : l ≠ 0) {x : ℂ}
    (hx : IsPrimitiveRoot x (2 * n * l)) (hq : (q : ℂ) = (x ^ n)⁻¹) : orderOf (q ^ 2) = l := by
  have hne : 2 * n * l ≠ 0 := by simp [hn, hl]
  have h1 : IsPrimitiveRoot (x ^ (2 * n)) l := hx.pow (Nat.pos_of_ne_zero hne) (by ring)
  have h2 : ((q ^ 2 : ℂˣ) : ℂ) = (x ^ (2 * n))⁻¹ := by
    rw [Units.val_pow_eq_pow_val, hq, inv_pow, ← pow_mul, mul_comm n 2]
  rw [← orderOf_units, h2]
  exact h1.inv.eq_orderOf.symm

/-- **Modularity of the Verlinde category.**  For a primitive `2 n l`-th root of unity `x` and
`q = x ^ (-n)`, with the braiding and twist of the scalar `x`, it is modular. -/
theorem Ver.isModular_twist (hn : 2 ≤ n) (hnl : n < l) {x : ℂ}
    (hx : IsPrimitiveRoot x (2 * n * l)) (hq : (q : ℂ) = (x ^ n)⁻¹) (hc : x ^ n * (q : ℂ) = 1)
    (hR : RightRigidCategory (Ver q n).1) :
    letI := Ver.braided hc
    TensorCat.IsModular ℂ (Ver.twist hc) := by
  let _ := Ver.braided hc
  have hl : orderOf (q ^ 2) = l := orderOf_sq_of_isPrimitiveRoot (by omega) (by omega) hx hq
  have hF : TensorCat.IsFusion ℂ (Ver q n).1 := Ver.isFusion q n hn (by omega)
  have hpow : ∀ j, 0 < j → j < n → (q ^ 2) ^ j ≠ 1 := fun j hj hjn h => by
    have := Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one h)
    omega
  have hP : TensorCat.IsPremodular ℂ (Ver.twist hc) := ⟨hF, Ver.isRibbon_twist hc hn hpow hR⟩
  have hdim : TensorCat.premodularDim ℂ (Ver.twist hc) ≠ 0 := fun h0 => by
    obtain ⟨h1, h2⟩ := hP.exists_pos_sqrt_premodularDim
    rw [h0] at h1
    simp at h1
  refine (TensorCat.isModular_iff_premodularDim_ne_zero_and_hasTrivialMugerCenter ℂ _ hP
    (fun X hX => TensorCat.IsLocallyFinite.bijective_algebraMap_end ℂ X)).2 ⟨hdim, ?_⟩
  exact Ver.hasTrivialMugerCenter hn hl hnl (x * (↑q⁻¹ : ℂ))
    (Ver.braiding_vectorObj hc (one_add_sq_ne_zero_of_orderOf hl (by omega))) hx
    (by rw [mul_assoc, Units.inv_mul, mul_one]) hq

variable (n l) in
/-- The diagrams with fewer than `n` rows and at most `l - n` columns. -/
abbrev Reduced : Type :=
  {μ : YoungDiagram // μ.colLen 0 < n ∧ μ.rowLen 0 ≤ l - n}

/-- The object of a reduced diagram in a Pieri system. -/
abbrev Ver.reducedObj (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l))
    (μ : Reduced n l) : (Ver q n).1 :=
  P.T _ (Alc.ofReduced μ.1 μ.2.1 μ.2.2)

/-- The object of the empty diagram is the unit object. -/
theorem Ver.nonempty_reducedObj_iso_unit
    (P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)) (μ : Reduced n l)
    (hμ : μ.1 = ⊥) : Nonempty (Ver.reducedObj P μ ≅ 𝟙_ (Ver q n).1) := by
  have key : ∀ (j : ℕ) (κ : Alc n l j), j = 0 → Nonempty (P.T j κ ≅ 𝟙_ (Ver q n).1) := by
    rintro _ κ rfl
    exact ⟨eqToIso (congrArg (P.T 0) (P.root_unique κ)) ≪≫ P.unitIso⟩
  exact key _ _ (by rw [hμ, YoungDiagram.card_bot])

/-- **The simple objects of the Verlinde category.**  The objects of the reduced diagrams are
simple, pairwise not isomorphic, every object is a direct sum of them, and duals are rotated
complements. -/
theorem Ver.reducedObj_spec (hn : 2 ≤ n) (hl : orderOf (q ^ 2) = l) (hnl : n < l) {c : ℂ}
    (hc : c ^ n * (q : ℂ) = 1) (hR : RightRigidCategory (Ver q n).1)
    {P : PieriSystem ℂ (Ver.vectorObj q n) (Alc n l) (Alc.edge n l)}
    (hP : P.IsCyclicType n (Alc.colLabel n l hnl le_rfl))
    (hidem : ∀ m μ (s : PieriPath (Alc.edge n l) m μ),
      P.proj m μ s ≫ P.incl m μ s = Ver.wordEnd q n m (alcoveIdem q n l m μ s)) :
    (∀ μ, Simple (Ver.reducedObj P μ)) ∧
      (∀ μ ν, Nonempty (Ver.reducedObj P μ ≅ Ver.reducedObj P ν) → μ = ν) ∧
      (∀ Z : (Ver q n).1, ∃ (N : ℕ) (S : Fin N → Reduced n l) (b : Bicone fun i =>
        Ver.reducedObj P (S i)), Nonempty b.IsBilimit ∧ Nonempty (Z ≅ b.pt)) ∧
      ∀ μ : Reduced n l, ∃ ν : Reduced n l, ν.1 = μ.1.rotatedComplement n ∧
        Nonempty ((Ver.reducedObj P μ)ᘁ ≅ Ver.reducedObj P ν) := by
  let _ := Ver.braided hc
  have hT : TensorCat.IsTensor ℂ (Ver q n).1 := Ver.isTensor q n hn (by omega)
  have hS : TensorCat.IsSemisimple (Ver q n).1 := Ver.isSemisimple
  have hsimple : ∀ μ, Simple (Ver.reducedObj P μ) := fun μ => P.simple_T _ _
  refine ⟨hsimple, ?_, ?_, ?_⟩
  · rintro ⟨μ, h₁, h₂⟩ ⟨ν, h₁', h₂'⟩ ⟨e⟩
    exact Subtype.ext (Ver.eq_of_iso_reduced hn hl hnl hP hidem h₁ h₂ h₁' h₂' e)
  · intro Z
    have := TensorCat.IsLocallyFinite.hasFiniteBiproducts ℂ (Ver q n).1
    obtain ⟨N, S, _, hSim, ⟨e⟩⟩ := TensorCat.IsSemisimpleObject.exists_iso_biproduct
      (TensorCat.exists_bicone_simple ℂ Z)
    choose μ h₁ h₂ hiso using fun i => Ver.exists_reduced_of_simple hn hl hnl hP hidem (S i) (hSim i)
    exact ⟨N, fun i => ⟨μ i, h₁ i, h₂ i⟩, biproduct.bicone _, ⟨biproduct.isBilimit _⟩,
      ⟨e ≪≫ biproduct.mapIso fun i => (hiso i).some⟩⟩
  · rintro ⟨μ, h₁, h₂⟩
    refine ⟨⟨μ.rotatedComplement n, (YoungDiagram.rotatedComplement_mem h₁).1,
      (YoungDiagram.rotatedComplement_mem h₁).2.trans h₂⟩, rfl, ?_⟩
    have hpow : ∀ j, 0 < j → j < n → (q ^ 2) ^ j ≠ 1 := fun j hj hjn h => by
      have := Nat.le_of_dvd hj (orderOf_dvd_of_pow_eq_one h)
      omega
    have hγ : c * (↑q⁻¹ : ℂ) * q = c := by rw [mul_assoc, Units.inv_mul, mul_one]
    exact Ver.nonempty_dual_iso_rotatedComplement hn hl hnl hP hidem (c * (↑q⁻¹ : ℂ))
      (Ver.braiding_vectorObj hc (one_add_sq_ne_zero_of_orderOf hl (by omega)))
      (by rw [hγ]; exact hc) (Ver.isRibbon_twist hc hn hpow hR)
      (by rw [hγ]; exact Ver.twist_app_vectorObj hc) h₁ h₂

end VerlindeSL
