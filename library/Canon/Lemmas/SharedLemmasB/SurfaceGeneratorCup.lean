/-
The form of Atiyah, Bott and Goldman on the generators of a surface group and on a manifold of
classes of representations.
-/
import Canon.Geometry.Manifold.FlatConnection.AtiyahBott
import Canon.Lemmas.FurtherTheory.Goldman.VelocityCocycle
import Canon.Lemmas.Goldman.Parabolic.FundamentalCycle
import Canon.Lemmas.Goldman.Representation.SmoothCurve
import Canon.StatementNotions.PairingForm

/-!
# The form of Atiyah, Bott and Goldman on generators

The library has the form twice: `FlatConnection.atiyahBottGoldmanForm` on tuples of Lie algebra
elements, one for each generator, and `StatementNotions.IsPairingForm` on a manifold of classes of
representations of the fundamental group.  Here a cocycle of the fundamental group is read on the
generators, the cup product on the chain of the relation becomes the sum along the relator, and the
two forms agree.

## Main results

* `linearCombination_relatorChain_eq_goldmanForm`: the cup product on the chain of the relation.
* `isPairingForm_iff_atiyahBottGoldmanForm`: the two forms agree.
-/

open scoped Manifold ContDiff
open FlatConnection Goldman QuasiHamiltonian

noncomputable section

namespace SharedLemmasB.SurfaceGeneratorCup

section Word

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V] {Γ : Type*} [Group Γ] {g : ℕ}

/-- The fan of a word in given letters. -/
theorem fanChain_map {ι : Type*} (t : ι → Γ) (L : List ι) :
    fanChain (L.map t) = ∑ l : Fin L.length, Finsupp.single (((L.take l).map t).prod, t L[l]) 1 :=
  Fintype.sum_equiv (finCongr (by simp)) _ _ fun l => by simp [List.map_take]

/-- The letters of the handles are those of the relator. -/
theorem handleLetters_eq_map (s : Fin g × Fin 2 → Γ) :
    handleLetters (fun i => s (i, 0)) (fun i => s (i, 1)) =
      (surfaceWord g).map fun y => cond y.2 (s y.1) (s y.1)⁻¹ := by
  simp [handleLetters, surfaceWord, List.flatMap_def, List.ofFn_eq_map, Function.comp_def]

/-- The value of the relator is the product of the commutators of the generators. -/
theorem lift_surfaceWord (s : Fin g × Fin 2 → Γ) :
    FreeGroup.lift s (FreeGroup.mk (surfaceWord g)) =
      commutatorPrefix (fun i => s (i, 0)) (fun i => s (i, 1)) g := by
  rw [← prod_handleLetters, handleLetters_eq_map]
  exact FreeGroup.lift_mk

/-- Generators of a closed surface satisfy the relator. -/
theorem lift_surfaceWord_eq_one {s : Fin g × Fin 2 → Γ} {c : Fin 0 → Γ}
    (hs : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) c) :
    FreeGroup.lift s (FreeGroup.mk (surfaceWord g)) = 1 := by
  simpa only [lift_surfaceWord, List.ofFn_zero, List.prod_nil, mul_one] using hs.relation

/-- The chain of the relation of a closed surface is the fan of its relator, corrected for every
generator. -/
theorem relatorChain_eq_surfaceWord (s : Fin g × Fin 2 → Γ) (c : Fin 0 → Γ) :
    relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) c =
      ∑ l : Fin (surfaceWord g).length,
          Finsupp.single (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take l)),
            FreeGroup.lift s (FreeGroup.mk [(surfaceWord g).get l])) 1 -
        ∑ x, (Finsupp.single (s x, (s x)⁻¹) 1 + Finsupp.single (1, 1) 1) := by
  rw [relatorChain_eq, List.ofFn_zero, List.append_nil, handleLetters_eq_map, fanChain_map,
    Fintype.sum_prod_type]
  refine congrArg₂ (· - ·) (Finset.sum_congr rfl fun l _ => by simp) ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two, show (2 : ℤ) = 1 + 1 from rfl, Finsupp.single_add]
  abel

variable {A : Representation k Γ V} {B : LinearMap.BilinForm k V} {U W : Γ → V}

/-- A cocycle on a letter of the relator. -/
theorem termCocycle_comp (hU : ∀ x y, U (x * y) = U x + A x (U y)) (s : Fin g × Fin 2 → Γ)
    (l : Fin (surfaceWord g).length) :
    termCocycle A s l (U ∘ s) = A (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take l)))
      (U (FreeGroup.lift s (FreeGroup.mk [(surfaceWord g).get l]))) := by
  rw [termCocycle, LinearMap.comp_apply]
  refine congrArg _ ?_
  obtain ⟨x, _ | _⟩ := (surfaceWord g).get l <;> simp [letterCocycle, cocycle_inv hU]

/-- A cocycle on a letter of the relator is the difference of its values before and after it. -/
theorem termCocycle_comp_eq_sub (hU : ∀ x y, U (x * y) = U x + A x (U y)) (s : Fin g × Fin 2 → Γ)
    (l : Fin (surfaceWord g).length) :
    termCocycle A s l (U ∘ s) =
      U (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take (l + 1)))) -
        U (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take l))) := by
  rw [termCocycle_comp hU, eq_sub_iff_add_eq', ← hU, ← map_mul, FreeGroup.mul_mk,
    List.get_eq_getElem, ← List.take_succ_eq_append_getElem l.2]

/-- A cocycle on the letters of the relator before a given one. -/
theorem sum_termCocycle_Iio (hU : ∀ x y, U (x * y) = U x + A x (U y)) (s : Fin g × Fin 2 → Γ)
    (l : Fin (surfaceWord g).length) :
    ∑ m ∈ Finset.Iio l, termCocycle A s m (U ∘ s) =
      U (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take l))) := by
  let P (n : ℕ) : V := U (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take n)))
  rw [Finset.sum_congr rfl fun m _ => termCocycle_comp_eq_sub hU s m,
    sum_Iio_eq_sum_range l fun m => P (m + 1) - P m, Finset.sum_range_sub]
  simp [P, cocycle_one hU]

/-- A cocycle on all letters of the relator. -/
theorem sum_termCocycle_univ (hU : ∀ x y, U (x * y) = U x + A x (U y)) (s : Fin g × Fin 2 → Γ) :
    ∑ l, termCocycle A s l (U ∘ s) = U (FreeGroup.lift s (FreeGroup.mk (surfaceWord g))) := by
  let P (n : ℕ) : V := U (FreeGroup.lift s (FreeGroup.mk ((surfaceWord g).take n)))
  rw [Finset.sum_congr rfl fun l _ => termCocycle_comp_eq_sub hU s l,
    Fin.sum_univ_eq_sum_range (fun l => P (l + 1) - P l), Finset.sum_range_sub]
  simp only [P, List.take_length, List.take_zero, ← FreeGroup.one_eq_mk, map_one, cocycle_one hU,
    sub_zero]

/-- **The cup product on the chain of the relation** of two cocycles is the sum along the relator of
their values on the generators. -/
theorem linearCombination_relatorChain_eq_goldmanForm
    (hU : ∀ x y, U (x * y) = U x + A x (U y)) (hW : ∀ x y, W (x * y) = W x + A x (W y))
    (s : Fin g × Fin 2 → Γ) (c : Fin 0 → Γ) :
    Finsupp.linearCombination ℤ (fun xy => B (U xy.1) (A xy.1 (W xy.2)))
        (relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) c) =
      goldmanForm A B s (U ∘ s) (W ∘ s) := by
  have hh (x : Γ) : B (U x) (A x (W x⁻¹)) = -B (U x) (W x) := by
    rw [cocycle_inv hW, map_neg, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel,
      map_one, Module.End.one_apply, map_neg]
  rw [relatorChain_eq_surfaceWord]
  simp only [map_sub, map_sum, map_add, Finsupp.linearCombination_single, one_smul, hh,
    cocycle_one hU, map_zero, LinearMap.zero_apply, add_zero, goldmanForm, LinearMap.add_apply,
    LinearMap.sum_apply, LinearMap.compl₁₂_apply, LinearMap.proj_apply, Function.comp_apply]
  rw [Finset.sum_neg_distrib, sub_neg_eq_add]
  refine congrArg (· + _) (Finset.sum_congr rfl fun l _ => ?_)
  rw [← LinearMap.sum_apply, ← map_sum, sum_termCocycle_Iio hU, termCocycle_comp hW]

variable {G : Type*} [Group G] (C : Representation k G V) (φ : Γ →* G)

/-- A homomorphism carries the values of a word to the values in its images. -/
theorem lift_comp (s : Fin g × Fin 2 → Γ) :
    FreeGroup.lift (φ ∘ s) = φ.comp (FreeGroup.lift s) :=
  FreeGroup.ext_hom _ _ fun x => by simp

/-- The value of a tuple on a letter only depends on the operators of the letters. -/
theorem termCocycle_map (s : Fin g × Fin 2 → Γ) (l : Fin (surfaceWord g).length) :
    termCocycle (C.comp φ) s l = termCocycle C (φ ∘ s) l := by
  simp [termCocycle, letterCocycle, lift_comp]

variable {C φ} {u v : Γ → V}

/-- The derivative of the relator on the values of a cocycle is the value on the relator. -/
theorem sum_termCocycle_apply (hu : ∀ x y, u (x * y) = u x + C (φ x) (u y))
    (s : Fin g × Fin 2 → Γ) :
    (∑ l, termCocycle C (φ ∘ s) l) (u ∘ s) =
      u (FreeGroup.lift s (FreeGroup.mk (surfaceWord g))) := by
  simp only [← sum_termCocycle_univ (A := C.comp φ) hu, termCocycle_map, LinearMap.sum_apply]

/-- The values of a cocycle on generators of a closed surface are killed by the derivative of the
relator. -/
theorem mem_tangentCocycles {s : Fin g × Fin 2 → Γ} {c : Fin 0 → Γ}
    (hs : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) c)
    (hu : ∀ x y, u (x * y) = u x + C (φ x) (u y)) : u ∘ s ∈ tangentCocycles C (φ ∘ s) := by
  rw [tangentCocycles, LinearMap.mem_ker, sum_termCocycle_apply hu, lift_surfaceWord_eq_one hs,
    cocycle_one (ρ := C.comp φ) hu]

/-- The cup product of two cocycles along a homomorphism, from their values on the generators. -/
theorem linearCombination_relatorChain_comp (hu : ∀ x y, u (x * y) = u x + C (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + C (φ x) (v y)) (s : Fin g × Fin 2 → Γ) (c : Fin 0 → Γ) :
    Finsupp.linearCombination ℤ (fun xy => B (u xy.1) (C (φ xy.1) (v xy.2)))
        (relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) c) =
      goldmanForm C B (φ ∘ s) (u ∘ s) (v ∘ s) := by
  refine (linearCombination_relatorChain_eq_goldmanForm (A := C.comp φ) hu hv s c).trans ?_
  simp only [goldmanForm, termCocycle_map]

/-- The holonomies along the generators of a closed surface, with trivial central holonomy. -/
def holonomyPoint {s : Fin g × Fin 2 → Γ} {c : Fin 0 → Γ}
    (hs : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) c)
    (φ : Γ →* G) : centralHolonomyVariety g G 1 :=
  ⟨fun o => o.elim 1 (φ ∘ s), by
    rintro r (rfl | ⟨y, rfl⟩)
    · have h : (FreeGroup.lift fun o : Option (Fin g × Fin 2) => o.elim 1 (φ ∘ s)).comp
          (FreeGroup.map some) = φ.comp (FreeGroup.lift s) := FreeGroup.ext_hom _ _ fun y => by simp
      rw [map_mul, ← MonoidHom.comp_apply, h, MonoidHom.comp_apply, lift_surfaceWord_eq_one hs]
      simp
    · simp, rfl⟩

end Word

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The cup product of two cocycles of a closed surface, from their values on the generators. -/
theorem cupPairing_relatorChain {π : Type*} [Group π] {g : ℕ}
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) (φ : π →* G) {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y))
    (s : Fin g × Fin 2 → π) (c : Fin 0 → π) :
    cupPairing I B φ (relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) c) u v =
      goldmanForm (LieGroup.adjointRepresentation I G) B (φ ∘ s) (u ∘ s) (v ∘ s) := by
  rw [cupPairing_eq_linearCombination_comp]
  exact linearCombination_relatorChain_comp (C := LieGroup.adRepresentation I G) hu hv s c

/-- **The form on generators is the cup product** on the chain of the relation. -/
theorem atiyahBottGoldmanForm_mk_eq_cupPairing {π : Type*} [Group π] {g : ℕ}
    (m : LieGroup.OrthogonalStructure I G) {φ : π →* G} {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y))
    {s : Fin g × Fin 2 → π} (c : Fin 0 → π) {ρ : centralHolonomyVariety g G 1}
    {u' v' : tangentCocycles (LieGroup.adjointRepresentation I G) fun y => ρ.1 (some y)}
    (hρ : ∀ y, ρ.1 (some y) = φ (s y)) (hu' : ∀ y, u'.1 y = u (s y))
    (hv' : ∀ y, v'.1 y = v (s y)) :
    atiyahBottGoldmanForm m ρ (Submodule.Quotient.mk u') (Submodule.Quotient.mk v') =
      cupPairing I m.form φ (relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) c) u v := by
  change goldmanForm _ m.form _ u'.1 v'.1 = _
  rw [cupPairing_relatorChain m.form φ hu hv, show u'.1 = u ∘ s from funext hu',
    show v'.1 = v ∘ s from funext hv', show (fun y => ρ.1 (some y)) = φ ∘ s from funext hρ]

/-- **The point of the moduli space** that a representation of the group of a closed surface gives,
and the cocycles on the generators that two cocycles of the group restrict to. -/
theorem exists_centralHolonomyVariety {π : Type*} [Group π] {g : ℕ} {φ : π →* G}
    {u v : π → GroupLieAlgebra I G}
    (hu : ∀ x y, u (x * y) = u x + LieGroup.adRepresentation I G (φ x) (u y))
    (hv : ∀ x y, v (x * y) = v x + LieGroup.adRepresentation I G (φ x) (v y))
    {s : Fin g × Fin 2 → π} {c : Fin 0 → π}
    (hs : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) c) :
    ∃ (ρ : centralHolonomyVariety g G 1)
      (u' v' : tangentCocycles (LieGroup.adjointRepresentation I G) fun y => ρ.1 (some y)),
      (∀ y, ρ.1 (some y) = φ (s y)) ∧ (∀ y, u'.1 y = u (s y)) ∧ ∀ y, v'.1 y = v (s y) := by
  exact ⟨holonomyPoint hs φ, ⟨u ∘ s, mem_tangentCocycles hs hu⟩,
    ⟨v ∘ s, mem_tangentCocycles hs hv⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type*} [TopologicalSpace K]
  {J : ModelWithCorners ℝ F K} {M : Type*} [TopologicalSpace M] [ChartedSpace K M]
  [IsManifold J ∞ M] [T2Space M] {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]
  {oS : Manifold.Orientation (𝓡 2) S} {x : S} {U : Set ((FundamentalGroup S x)ᵐᵒᵖ →* G)}
  {p : U → M} {w : (y : M) → TangentSpace J y [⋀^Fin 2]→L[ℝ] ℝ}

/-- **The two forms of Atiyah, Bott and Goldman agree.**  Let `aᵢ = s (i, 0)` and `bᵢ = s (i, 1)`
present the fundamental group of a closed surface such that the chain of the relation represents the
fundamental class.  A two-form on a smooth quotient of an open set of representations is the form of
`m` exactly when it has, on the tangent vectors of two curves, the value that the form on twisted
cohomology has on the velocities at the generators. -/
theorem isPairingForm_iff_atiyahBottGoldmanForm {m : LieGroup.OrthogonalStructure I G} {g : ℕ}
    (hS : Surface.IsOfType S g 0 0) (hp : IsSmoothQuotient I J U p)
    {s : Fin g × Fin 2 → (FundamentalGroup S x)ᵐᵒᵖ} {c : Fin 0 → (FundamentalGroup S x)ᵐᵒᵖ}
    (hs : Surface.IsPresentedBySurfaceRelation (fun i => s (i, 0)) (fun i => s (i, 1)) c)
    (hc : IsFundamentalGroupCycle oS x
      (relatorChain (fun i => s (i, 0)) (fun i => s (i, 1)) c)) :
    StatementNotions.IsPairingForm I J oS m.form p w ↔
      ∀ (φ : U) (a b : ℝ → U), a 0 = φ → b 0 = φ → IsSmoothCurve I (fun t => (a t).1) →
        IsSmoothCurve I (fun t => (b t).1) → ∃ (ρ : centralHolonomyVariety g G 1)
          (u v : tangentCocycles (LieGroup.adjointRepresentation I G) fun y => ρ.1 (some y)),
          (∀ y, ρ.1 (some y) = φ.1 (s y)) ∧ (∀ y, u.1 y = velocity I (fun t => (a t).1) (s y)) ∧
            (∀ y, v.1 y = velocity I (fun t => (b t).1) (s y)) ∧
              w (p φ) ![mfderiv 𝓘(ℝ, ℝ) J (p ∘ a) 0 (1 : ℝ), mfderiv 𝓘(ℝ, ℝ) J (p ∘ b) 0 (1 : ℝ)] =
                atiyahBottGoldmanForm m ρ (Submodule.Quotient.mk u) (Submodule.Quotient.mk v) := by
  have := hS.compactSpace
  have := hS.t2Space
  have hvel {φ : U} {a : ℝ → U} (ha : a 0 = φ) (hsa : IsSmoothCurve I fun t => (a t).1) (γ δ) :
      velocity I (fun t => (a t).1) (γ * δ) = velocity I (fun t => (a t).1) γ +
        LieGroup.adRepresentation I G (φ.1 γ) (velocity I (fun t => (a t).1) δ) :=
    ha ▸ FurtherTheory.velocity_mul hsa.contMDiffAt γ δ
  refine ⟨fun h φ a b ha hb hsa hsb => ?_, fun h =>
    ⟨⟨g, hS⟩, ⟨m, rfl⟩, hp, fun c' hc' φ a b ha hb hsa hsb => ?_⟩⟩
  · obtain ⟨ρ, u, v, hρ, hu, hv⟩ := exists_centralHolonomyVariety (hvel ha hsa) (hvel hb hsb) hs
    exact ⟨ρ, u, v, hρ, hu, hv, (h.apply_eq _ hc φ a b ha hb hsa hsb).trans
      (atiyahBottGoldmanForm_mk_eq_cupPairing m (hvel ha hsa) (hvel hb hsb) c hρ hu hv).symm⟩
  · obtain ⟨ρ, u, v, hρ, hu, hv, hw⟩ := h φ a b ha hb hsa hsb
    rw [hw, atiyahBottGoldmanForm_mk_eq_cupPairing m (hvel ha hsa) (hvel hb hsb) c hρ hu hv,
      cupPairing_eq_linearCombination_comp, cupPairing_eq_linearCombination_comp]
    exact hc.linearCombination_congr hc'
      (f := fun x y => m.form (velocity I (fun t => (a t).1) x)
        (((LieGroup.adRepresentation I G).comp φ.1) x (velocity I (fun t => (b t).1) y)))
      (cupProduct_cocycle (fun k => m.adjoint_invariant (φ.1 k)) (hvel ha hsa) (hvel hb hsb))
      (by rw [cocycle_one (ρ := (LieGroup.adRepresentation I G).comp φ.1) (hvel ha hsa), map_zero,
        LinearMap.zero_apply])

end Form

end SharedLemmasB.SurfaceGeneratorCup

end
