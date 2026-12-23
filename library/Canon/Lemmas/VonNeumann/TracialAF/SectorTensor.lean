import Canon.Lemmas.VonNeumann.TracialAF.Sector

/-!
# The unit sector and the composite of two sectors

A sector of a `*`-subalgebra `B` of a complex `*`-algebra is a homomorphism of `B` into square
matrices over the algebra, with entries in `B`, that respects adjoints but not necessarily the
unit. The sectors have a unit, the identity of `B` seen as a `1 × 1` matrix, and a composition,
`b ↦ (σ' (σ b j k) j' k')` indexed by pairs.

For the data `D` of a Gelfand–Naimark–Segal construction of a tracial state and a `*`-subalgebra
`B` of its algebra, the identity extends the unit sector to the von Neumann algebra of `B`, and
the composite of two extensions extends the composite of the sectors
(`TracialData.IsSectorExtension`).

## Main definitions

* `StarSubalgebra.unitSector B`: the unit sector.
* `StarSubalgebra.sectorEntry σ hσ j k`: an entry of a sector, as a linear map of `B`.
* `StarSubalgebra.compSector σ hσ σ'`: the composite of two sectors.

## Main statements

* `TracialData.IsSectorExtension.apply_rep`: an extension of `σ` sends the operator of `b` in `B`
  to the operators of `σ b`.
* `TracialData.isSectorExtension_unitSector`, `TracialData.IsSectorExtension.compSector`: the
  extensions of the unit and of a composite.
-/

open Filter Topology

universe u

namespace StarSubalgebra

variable {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  {J J' : Type*} [Fintype J] [Fintype J']

/-- The unit sector of `B`: an element of `B` as a `1 × 1` matrix. -/
def unitSector (B : StarSubalgebra ℂ A) : B →⋆ₙₐ[ℂ] Matrix Unit Unit A where
  toFun b := Matrix.of fun _ _ => (b : A)
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' b b' := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_apply, Fintype.sum_unique]
    rfl
  map_star' b := by
    refine Matrix.ext fun i j => ?_
    rw [Matrix.star_apply]
    rfl

variable {B : StarSubalgebra ℂ A}

/-- An entry of a sector of `B`, as a linear map of `B`. -/
def sectorEntry (σ : B →⋆ₙₐ[ℂ] Matrix J J A) (hσ : ∀ b j k, σ b j k ∈ B) (j k : J) :
    B →ₗ[ℂ] B where
  toFun b := ⟨σ b j k, hσ b j k⟩
  map_add' b b' := Subtype.ext (by
    show σ (b + b') j k = σ b j k + σ b' j k
    rw [map_add, Matrix.add_apply])
  map_smul' c b := Subtype.ext (by
    show σ (c • b) j k = c • σ b j k
    rw [map_smul, Matrix.smul_apply])

/-- The value of an entry of a sector. -/
theorem coe_sectorEntry (σ : B →⋆ₙₐ[ℂ] Matrix J J A) (hσ : ∀ b j k, σ b j k ∈ B) (j k : J)
    (b : B) : (sectorEntry σ hσ j k b : A) = σ b j k :=
  rfl

/-- The entries of a sector at a product. -/
theorem sectorEntry_mul (σ : B →⋆ₙₐ[ℂ] Matrix J J A) (hσ : ∀ b j k, σ b j k ∈ B) (j k : J)
    (b b' : B) :
    sectorEntry σ hσ j k (b * b') = ∑ l, sectorEntry σ hσ j l b * sectorEntry σ hσ l k b' := by
  refine Subtype.ext ?_
  rw [coe_sectorEntry, map_mul, Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum]
  rfl

/-- The entries of a sector at an adjoint. -/
theorem sectorEntry_star (σ : B →⋆ₙₐ[ℂ] Matrix J J A) (hσ : ∀ b j k, σ b j k ∈ B) (j k : J)
    (b : B) : sectorEntry σ hσ j k (star b) = star (sectorEntry σ hσ k j b) := by
  refine Subtype.ext ?_
  rw [coe_sectorEntry, map_star, Matrix.star_apply]
  rfl

/-- The composite of two sectors of `B`, indexed by pairs: the second homomorphism applied to
the entries of the first. -/
def compSector (σ : B →⋆ₙₐ[ℂ] Matrix J J A) (hσ : ∀ b j k, σ b j k ∈ B)
    (σ' : B →⋆ₙₐ[ℂ] Matrix J' J' A) : B →⋆ₙₐ[ℂ] Matrix (J × J') (J × J') A where
  toFun b := Matrix.of fun p q => σ' (sectorEntry σ hσ p.1 q.1 b) p.2 q.2
  map_smul' c b := by
    refine Matrix.ext fun p q => ?_
    show σ' (sectorEntry σ hσ p.1 q.1 (c • b)) p.2 q.2 =
      c • σ' (sectorEntry σ hσ p.1 q.1 b) p.2 q.2
    rw [map_smul, map_smul, Matrix.smul_apply]
  map_zero' := by
    refine Matrix.ext fun p q => ?_
    show σ' (sectorEntry σ hσ p.1 q.1 0) p.2 q.2 = 0
    rw [map_zero, map_zero, Matrix.zero_apply]
  map_add' b b' := by
    refine Matrix.ext fun p q => ?_
    show σ' (sectorEntry σ hσ p.1 q.1 (b + b')) p.2 q.2 =
      σ' (sectorEntry σ hσ p.1 q.1 b) p.2 q.2 + σ' (sectorEntry σ hσ p.1 q.1 b') p.2 q.2
    rw [map_add, map_add, Matrix.add_apply]
  map_mul' b b' := by
    refine Matrix.ext fun p q => ?_
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    show σ' (sectorEntry σ hσ p.1 q.1 (b * b')) p.2 q.2 =
      ∑ l, ∑ m, σ' (sectorEntry σ hσ p.1 l b) p.2 m * σ' (sectorEntry σ hσ l q.1 b') m q.2
    rw [sectorEntry_mul, map_sum, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_mul, Matrix.mul_apply]
  map_star' b := by
    refine Matrix.ext fun p q => ?_
    rw [Matrix.star_apply]
    show σ' (sectorEntry σ hσ p.1 q.1 (star b)) p.2 q.2 =
      star (σ' (sectorEntry σ hσ q.1 p.1 b) q.2 p.2)
    rw [sectorEntry_star, map_star, Matrix.star_apply]

end StarSubalgebra

namespace TracialData

variable {H₀ : Type u} [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
variable {D : TracialData H₀} {J J' : Type} [Fintype J] [Fintype J']

/-- A continuous extension of a sector `σ` of `B` sends the operator of an element `b` of `B` to
the matrix of the operators of `σ b`. -/
theorem IsSectorExtension.apply_rep {B : StarSubalgebra ℂ D.alg}
    {σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg}
    {Φ : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space)}
    (h : IsSectorExtension B σ Φ) (b : B) (j k : J) : Φ (D.rep b) j k = D.rep (σ b j k) :=
  h.eq_of_tendsto (rep_mem_subAlg b.2) (D.rep_mem_vnAlg _) (b := fun _ => b)
    (by rw [D.rep_Ω]; exact tendsto_const_nhds) j k (by rw [D.rep_Ω]; exact tendsto_const_nhds)

/-- The identity extends the unit sector to the von Neumann algebra of `B`. -/
theorem isSectorExtension_unitSector (B : StarSubalgebra ℂ D.alg) :
    IsSectorExtension B B.unitSector fun x => Matrix.of fun _ _ => x :=
  ⟨fun _ hx _ _ => hx, fun _ _ _ hb _ _ => hb⟩

/-- The composite of the extensions of two sectors extends the composite of the sectors. -/
theorem IsSectorExtension.compSector {B : StarSubalgebra ℂ D.alg}
    {σ : B →⋆ₙₐ[ℂ] Matrix J J D.alg} {σ' : B →⋆ₙₐ[ℂ] Matrix J' J' D.alg}
    {Φ : (D.Space →L[ℂ] D.Space) → Matrix J J (D.Space →L[ℂ] D.Space)}
    {Φ' : (D.Space →L[ℂ] D.Space) → Matrix J' J' (D.Space →L[ℂ] D.Space)}
    (h : IsSectorExtension B σ Φ) (h' : IsSectorExtension B σ' Φ')
    (hσ : ∀ b j k, σ b j k ∈ B) :
    IsSectorExtension B (StarSubalgebra.compSector σ hσ σ') fun x =>
      Matrix.of fun p q => Φ' (Φ x p.1 q.1) p.2 q.2 :=
  ⟨fun x hx p q => h'.1 _ (h.1 x hx p.1 q.1) p.2 q.2, fun x hx b hb p q =>
    h'.2 _ (h.1 x hx p.1 q.1) (fun n => StarSubalgebra.sectorEntry σ hσ p.1 q.1 (b n))
      (h.2 x hx b hb p.1 q.1) p.2 q.2⟩

end TracialData
