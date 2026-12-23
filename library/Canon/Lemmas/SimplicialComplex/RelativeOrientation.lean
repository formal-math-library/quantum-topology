/-
Orientations of a finite simplicial complex relative to its boundary.
-/
import Canon.Lemmas.SimplicialComplex.CycleOrientation
import Canon.Lemmas.SimplicialComplex.RelativeChains
import Canon.Lemmas.SingularHomology.CoefficientChange

/-!
# Orientations relative to the boundary and their fundamental classes

For a finite simplicial complex `K` of dimension `n` with totally ordered vertices, an
orientation relative to the boundary (`Geometry.SimplicialComplex.CycleOrientation.RelBoundary`)
is a choice of signs on the `n`-simplices such that the boundary of the signed sum of the
`n`-simplices is a chain of the boundary `∂K`.

## Main results

* `Geometry.SimplicialComplex.CycleOrientation.RelBoundary.ofMem`,
  `RelBoundary.d_signedSum_mem`: the condition in terms of the chains of the boundary.
* `Geometry.SimplicialComplex.CycleOrientation.toRelBoundary`,
  `fundamentalClass_toRelBoundary`: an orientation is an orientation relative to the boundary,
  and its class in `H_n(K, ∂K; ℤ)` is the image of its class in `H_n(K; ℤ)`.
* `Geometry.SimplicialComplex.CycleOrientation.relBoundaryEquiv`: for a complex without
  boundary the two kinds of orientations are the same.
* `Geometry.SimplicialComplex.CycleOrientation.RelBoundary.fundamentalClass_injective`: for a
  complex without `(n + 1)`-simplices, an orientation relative to the boundary is determined by
  its fundamental class.
* `Geometry.SimplicialComplex.CycleOrientation.RelBoundary.equivSign`,
  `RelBoundary.existsUnique_zsmul_fundamentalClass`: a complex with a single `n`-simplex, no
  `(n + 1)`-simplex and all its `(n - 1)`-simplices in the boundary has two orientations
  relative to the boundary, and the class of each generates `H_n(K, ∂K; ℤ)` freely.
-/

universe u

open AlgebraicTopology CategoryTheory AbstractSimplicialComplex

namespace Geometry.SimplicialComplex

namespace CycleOrientation

variable {E : Type u} [AddCommGroup E] [Module ℝ E] {K : SimplicialComplex ℝ E}
  [LinearOrder K.vertices] {n : ℕ}

namespace RelBoundary

/-- A complex with an orientation relative to the boundary has finitely many simplices. -/
theorem finite (o : RelBoundary K n) : K.faces.Finite :=
  o.2.1

/-- Two orientations relative to the boundary with the same signs are equal. -/
theorem ext {o₁ o₂ : RelBoundary K n} (h : o₁.sign = o₂.sign) : o₁ = o₂ :=
  Subtype.ext h

/-- The boundary of the sum of the oriented `n`-simplices of an orientation relative to the
boundary is a chain of the boundary. -/
theorem d_signedSum_mem (o : RelBoundary K n) :
    ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom (K.signedSum n o.sign) ∈
      K.abstractComplex.boundaryChains n (n - 1) :=
  (relativeChainComplex_d_mkQ_eq_zero_iff _ n n (n - 1) _).1 o.2.2

/-- Signs on the `n`-simplices of a finite complex such that the boundary of the signed sum of
the `n`-simplices is a chain of the boundary form an orientation relative to the boundary. -/
def ofMem (hK : K.faces.Finite) (ε : K.abstractComplex.Simplex n → ℤˣ)
    (h : ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom (K.signedSum n ε) ∈
      K.abstractComplex.boundaryChains n (n - 1)) : RelBoundary K n :=
  ⟨ε, hK, (relativeChainComplex_d_mkQ_eq_zero_iff _ n n (n - 1) _).2 h⟩

/-- A choice of signs on the `n`-simplices is an orientation relative to the boundary exactly
when the complex is finite and, in the boundary of the signed sum of the `n`-simplices, every
`(n - 1)`-simplex outside the boundary of the complex has the coefficient `0`. -/
theorem exists_sign_eq_iff (ε : K.abstractComplex.Simplex n → ℤˣ) :
    (∃ o : RelBoundary K n, o.sign = ε) ↔ K.faces.Finite ∧
      ∀ t : K.abstractComplex.Simplex (n - 1), t.vertices ∉ K.abstractComplex.boundary n →
        Finsupp.lapply (R := ℤ) t
          (((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom (K.signedSum n ε)) =
            0 := by
  constructor
  · rintro ⟨o, rfl⟩
    exact ⟨o.finite, fun t ht => by_contra fun h =>
      ht ((mem_boundaryChains_iff _).1 o.d_signedSum_mem t h)⟩
  · rintro ⟨hK, h⟩
    exact ⟨ofMem hK ε ((mem_boundaryChains_iff _).2 fun t ht => by_contra fun hn => ht (h t hn)),
      rfl⟩

/-- The sum of the oriented `n`-simplices is a cycle of the chain complex modulo the
boundary. -/
theorem isCycle_mkQ_signedSum (o : RelBoundary K n) :
    IsCycle ℤ (K.abstractComplex.relativeChainComplex n) n
      ((K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign)) :=
  o.g_mkQ_signedSum

/-- The fundamental class of an orientation relative to the boundary is the homology class of
the sum of the oriented `n`-simplices modulo the boundary. -/
theorem fundamentalClass_eq_cycleClass (o : RelBoundary K n) :
    o.fundamentalClass = cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
      ((K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign)) :=
  (cycleClass_of_isCycle ℤ n _ o.isCycle_mkQ_signedSum).symm

/-- The opposite orientation relative to the boundary: every `n`-simplex gets the other
orientation. -/
noncomputable def reverse (o : RelBoundary K n) : RelBoundary K n :=
  ofMem o.finite (fun s => -o.sign s) (by
    have h : K.signedSum n (fun s => -o.sign s) = -K.signedSum n o.sign :=
      Finsupp.ext fun s => by
        rw [signedSum_apply o.finite, Finsupp.neg_apply, signedSum_apply o.finite,
          Units.val_neg]
    rw [h]
    exact Submodule.neg_mem ((K.abstractComplex.boundaryChains n (n - 1)).comap
      ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom) o.d_signedSum_mem)

/-- The signs of the opposite orientation. -/
theorem sign_reverse (o : RelBoundary K n) (s : K.abstractComplex.Simplex n) :
    o.reverse.sign s = -o.sign s :=
  rfl

/-- The fundamental class of the opposite orientation is the opposite class. -/
theorem fundamentalClass_reverse (o : RelBoundary K n) :
    o.reverse.fundamentalClass = -o.fundamentalClass := by
  have h : K.signedSum n o.reverse.sign = -K.signedSum n o.sign :=
    Finsupp.ext fun s => by
      rw [signedSum_apply o.finite, Finsupp.neg_apply, signedSum_apply o.finite, sign_reverse,
        Units.val_neg]
  have hq : (K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.reverse.sign) =
      -(K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign) :=
    (congrArg _ h).trans (map_neg _ _)
  rw [fundamentalClass_eq_cycleClass, fundamentalClass_eq_cycleClass, hq]
  exact cycleClass_neg ℤ n _ o.isCycle_mkQ_signedSum

end RelBoundary

/-- An orientation is an orientation relative to the boundary: a cycle is a cycle modulo the
boundary. -/
def toRelBoundary (o : K.CycleOrientation n) : RelBoundary K n :=
  RelBoundary.ofMem o.finite o.sign (by
    rw [o.d_signedSum]
    exact Submodule.zero_mem _)

/-- The fundamental class in `H_n(K, ∂K; ℤ)` of an orientation is the image of its fundamental
class in `H_n(K; ℤ)`. -/
theorem fundamentalClass_toRelBoundary (o : K.CycleOrientation n) :
    o.toRelBoundary.fundamentalClass =
      (HomologicalComplex.homologyMap (K.abstractComplex.toRelativeChainComplex n) n).hom
        o.fundamentalClass := by
  rw [RelBoundary.fundamentalClass_eq_cycleClass, o.fundamentalClass_eq_cycleClass,
    homologyMap_cycleClass ℤ _ n _ o.isCycle_signedSum]
  rfl

/-- For a complex without boundary, the orientations relative to the boundary are the
orientations. -/
def relBoundaryEquiv (h : K.abstractComplex.boundary n = ⊥) :
    K.CycleOrientation n ≃ RelBoundary K n where
  toFun := toRelBoundary
  invFun r :=
    { finite := r.finite
      sign := r.sign
      d_signedSum := by
        have h0 := r.d_signedSum_mem
        rw [boundaryChains_eq_bot_of_boundary_eq_bot h, Submodule.mem_bot] at h0
        exact h0 }
  left_inv _ := CycleOrientation.ext rfl
  right_inv _ := RelBoundary.ext rfl

namespace RelBoundary

/-- A cycle modulo the boundary of a complex without `(n + 1)`-simplices whose homology class
vanishes is `0`. -/
theorem eq_zero_of_cycleClass_eq_zero [IsEmpty (K.abstractComplex.Simplex (n + 1))]
    (c : K.abstractComplex.Simplex n →₀ ℤ)
    (hc : IsCycle ℤ (K.abstractComplex.relativeChainComplex n) n
      ((K.abstractComplex.boundaryChains n n).mkQ c))
    (h : cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
      ((K.abstractComplex.boundaryChains n n).mkQ c) = 0) : c = 0 := by
  obtain ⟨y, hy⟩ := exists_d_eq_of_cycleClass_eq_zero ℤ n _ hc h
  obtain ⟨y', rfl⟩ := (K.abstractComplex.boundaryChains n (n + 1)).mkQ_surjective y
  have hy0 : y' = 0 := Finsupp.ext fun t => isEmptyElim t
  subst hy0
  have h1 : (K.abstractComplex.boundaryChains n n).mkQ c = 0 :=
    hy.symm.trans ((congrArg _ (map_zero _)).trans (map_zero _))
  have h0 : c ∈ K.abstractComplex.boundaryChains n n :=
    (Submodule.Quotient.mk_eq_zero _).1 h1
  have hbot := boundaryChains_eq_bot_of_le (A := K.abstractComplex) (le_refl n)
  exact (Submodule.mem_bot ℤ).1 (hbot ▸ h0)

/-- In a complex without `(n + 1)`-simplices, an orientation relative to the boundary is
determined by its fundamental class. -/
theorem fundamentalClass_injective [IsEmpty (K.abstractComplex.Simplex (n + 1))] :
    Function.Injective (fundamentalClass : RelBoundary K n → _) := by
  intro o₁ o₂ h
  rw [fundamentalClass_eq_cycleClass, fundamentalClass_eq_cycleClass] at h
  have e : (K.abstractComplex.boundaryChains n n).mkQ
      (K.signedSum n o₁.sign - K.signedSum n o₂.sign) =
      (K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o₁.sign) -
        (K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o₂.sign) :=
    map_sub _ _ _
  have hcyc : IsCycle ℤ (K.abstractComplex.relativeChainComplex n) n
      ((K.abstractComplex.boundaryChains n n).mkQ
        (K.signedSum n o₁.sign - K.signedSum n o₂.sign)) :=
    (congrArg (IsCycle ℤ (K.abstractComplex.relativeChainComplex n) n) e).mpr
      (o₁.isCycle_mkQ_signedSum.sub ℤ n o₂.isCycle_mkQ_signedSum)
  have hcls : cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
      ((K.abstractComplex.boundaryChains n n).mkQ
        (K.signedSum n o₁.sign - K.signedSum n o₂.sign)) = 0 :=
    (congrArg (cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n) e).trans
      ((cycleClass_sub ℤ n _ _ o₁.isCycle_mkQ_signedSum o₂.isCycle_mkQ_signedSum).trans
        (sub_eq_zero.2 h))
  have hc := eq_zero_of_cycleClass_eq_zero _ hcyc hcls
  refine ext (funext fun s => Units.ext ?_)
  have hs := congrArg (fun f : K.abstractComplex.Simplex n →₀ ℤ => f s) (sub_eq_zero.1 hc)
  simpa only [signedSum_apply o₁.finite, signedSum_apply o₂.finite] using hs

/-- In a complex without `(n + 1)`-simplices, the class of an integer multiple of the sum of
the oriented `n`-simplices is that multiple of the fundamental class. -/
theorem cycleClass_mkQ_zsmul_signedSum (o : RelBoundary K n) (m : ℤ) :
    IsCycle ℤ (K.abstractComplex.relativeChainComplex n) n
        ((K.abstractComplex.boundaryChains n n).mkQ (m • K.signedSum n o.sign)) ∧
      cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
        ((K.abstractComplex.boundaryChains n n).mkQ (m • K.signedSum n o.sign)) =
          m • o.fundamentalClass := by
  have e : (K.abstractComplex.boundaryChains n n).mkQ (m • K.signedSum n o.sign) =
      m • (K.abstractComplex.boundaryChains n n).mkQ (K.signedSum n o.sign) :=
    map_zsmul _ _ _
  refine ⟨(congrArg (IsCycle ℤ (K.abstractComplex.relativeChainComplex n) n) e).mpr
    (o.isCycle_mkQ_signedSum.smul ℤ n m), ?_⟩
  rw [fundamentalClass_eq_cycleClass]
  exact (congrArg (cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n) e).trans
    ((cycleClass_smul ℤ n m _ o.isCycle_mkQ_signedSum).trans (int_smul_eq_zsmul _ m _))

/-- In a complex with a single `n`-simplex and no `(n + 1)`-simplex, the fundamental class of
an orientation relative to the boundary generates the homology modulo the boundary in degree
`n` freely: every class is a unique integer multiple of it. -/
theorem existsUnique_zsmul_fundamentalClass [Unique (K.abstractComplex.Simplex n)]
    [IsEmpty (K.abstractComplex.Simplex (n + 1))] (o : RelBoundary K n)
    (z : (K.abstractComplex.relativeChainComplex n).homology n) :
    ∃! m : ℤ, z = m • o.fundamentalClass := by
  have hσ : ∀ c : K.abstractComplex.Simplex n →₀ ℤ,
      c = (c default * (o.sign default : ℤ)) • K.signedSum n o.sign := fun c =>
    Finsupp.ext fun s => by
      have hu : ((o.sign default : ℤˣ) : ℤ) * ((o.sign default : ℤˣ) : ℤ) = 1 :=
        Int.units_coe_mul_self _
      rw [Subsingleton.elim s default, Finsupp.smul_apply, signedSum_apply o.finite, smul_eq_mul,
        mul_assoc, hu, mul_one]
  obtain ⟨x, -, rfl⟩ := exists_cycleClass ℤ n z
  obtain ⟨c, rfl⟩ := exists_mkQ_eq K.abstractComplex n n x
  refine ⟨c default * (o.sign default : ℤ), ?_, fun m hm => ?_⟩
  · exact (congrArg (fun c' : K.abstractComplex.Simplex n →₀ ℤ =>
      cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
        ((K.abstractComplex.boundaryChains n n).mkQ c')) (hσ c)).trans
      (o.cycleClass_mkQ_zsmul_signedSum _).2
  · have h1 : cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
        ((K.abstractComplex.boundaryChains n n).mkQ
          ((m - c default * (o.sign default : ℤ)) • K.signedSum n o.sign)) = 0 := by
      rw [(o.cycleClass_mkQ_zsmul_signedSum _).2, sub_zsmul, add_neg_eq_zero, ← hm]
      exact (congrArg (fun c' : K.abstractComplex.Simplex n →₀ ℤ =>
        cycleClass ℤ (K.abstractComplex.relativeChainComplex n) n
          ((K.abstractComplex.boundaryChains n n).mkQ c')) (hσ c)).trans
        (o.cycleClass_mkQ_zsmul_signedSum _).2
    have h2 := eq_zero_of_cycleClass_eq_zero _ (o.cycleClass_mkQ_zsmul_signedSum _).1 h1
    have h3 := congrArg (fun f : K.abstractComplex.Simplex n →₀ ℤ => f default) h2
    simp only [Finsupp.smul_apply, signedSum_apply o.finite, smul_eq_mul, Finsupp.zero_apply,
      mul_eq_zero, Units.ne_zero, or_false] at h3
    exact sub_eq_zero.1 h3

section Sign

variable (hK : K.faces.Finite)
  (hb : n ≠ 0 → ∀ t : K.abstractComplex.Simplex (n - 1),
    t.vertices ∈ K.abstractComplex.boundary n)

include hb in
/-- In a complex all of whose `(n - 1)`-simplices lie in the boundary, the boundary of every
`n`-chain is a chain of the boundary. -/
theorem d_mem_boundaryChains_of_forall_mem (c : K.abstractComplex.Simplex n →₀ ℤ) :
    ((K.abstractComplex.simplicialChainComplex ℤ).d n (n - 1)).hom c ∈
      K.abstractComplex.boundaryChains n (n - 1) := by
  cases n with
  | zero =>
    have h0 : ((K.abstractComplex.simplicialChainComplex ℤ).d 0 (0 - 1)).hom c = 0 :=
      congrArg (fun f => f.hom c)
        ((K.abstractComplex.simplicialChainComplex ℤ).shape 0 (0 - 1) (by simp))
    rw [h0]
    exact Submodule.zero_mem _
  | succ m => exact (mem_boundaryChains_iff _).2 fun s _ => hb (Nat.succ_ne_zero m) s

/-- In a finite complex all of whose `(n - 1)`-simplices lie in the boundary, the orientations
relative to the boundary are all the choices of signs on the `n`-simplices. -/
noncomputable def equivSign : RelBoundary K n ≃ (K.abstractComplex.Simplex n → ℤˣ) where
  toFun o := o.sign
  invFun ε := ofMem hK ε (d_mem_boundaryChains_of_forall_mem hb _)
  left_inv _ := ext rfl
  right_inv _ := rfl

include hK hb in
/-- A finite complex with a single `n`-simplex, all of whose `(n - 1)`-simplices lie in the
boundary, has exactly two orientations relative to the boundary. -/
theorem natCard_eq_two [Unique (K.abstractComplex.Simplex n)] :
    Nat.card (RelBoundary K n) = 2 := by
  rw [Nat.card_congr ((equivSign hK hb).trans (Equiv.funUnique _ _)), Nat.card_eq_fintype_card,
    Fintype.card_units_int]

end Sign

end RelBoundary

end CycleOrientation

end Geometry.SimplicialComplex
