/-
The first homology of a group with trivial coefficients from a presentation of its abelianisation.
-/
import Canon.Lemmas.TwistedAlexander.Detection.OrbitChains
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.Finiteness
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Coordinates on the first homology with trivial coefficients

Let the abelianisation of a group `L` be presented by integer generators and an injective matrix
`W` of relations.  One-chains of `L` with trivial coefficients in a commutative ring `k` have
coordinates modulo the columns of `W`, and two cycles have the same coordinates exactly when they
differ by a boundary.  On a set with an action all whose stabilisers are `L`, applying this to
each orbit gives coordinates on the first homology of the permutation module.

* `TwistedAlexanderB.Detection.exists_presentation`: presentations with independent relations.
* `TwistedAlexanderB.Detection.exists_coordinate`: the coordinates.
* `TwistedAlexanderB.Detection.coordinates_single`, `coordinates_bd₂`, `coordinates_gens`,
  `sub_gens_mem_of_coordinates`: coordinates on a set with an action.
* `TwistedAlexanderB.Detection.bijective_of_bijective_mulVec_blocks`: a block monomial matrix
  whose augmentation by the relations is invertible has invertible blocks.
-/

noncomputable section

open Finsupp

namespace TwistedAlexanderB.Detection

/-- A finitely generated group has a presentation of its abelianisation with independent
relations. -/
theorem exists_presentation (L : Type*) [Group L] [Group.FG L] :
    ∃ (s r : ℕ) (W : Matrix (Fin s) (Fin r) ℤ)
      (q : (Fin s → ℤ) →+ Additive (Abelianization L)),
      Function.Injective W.mulVec ∧ Function.Surjective q ∧
        ∀ v, q v = 0 ↔ ∃ w, W.mulVec w = v := by
  classical
  obtain ⟨S, hS⟩ := Group.fg_def.1 (inferInstance : Group.FG L)
  let e := S.equivFin
  let a : Fin S.card → Additive (Abelianization L) := fun i =>
    Additive.ofMul (Abelianization.of (e.symm i : L))
  let q : (Fin S.card → ℤ) →ₗ[ℤ] Additive (Abelianization L) := Fintype.linearCombination ℤ a
  have hq : Function.Surjective q := by
    intro x
    obtain ⟨l, rfl⟩ : ∃ l, Additive.ofMul (Abelianization.of l) = x :=
      ⟨_, congrArg Additive.ofMul (QuotientGroup.mk_surjective (Additive.toMul x)).choose_spec⟩
    have hl : l ∈ Subgroup.closure (S : Set L) := hS ▸ Subgroup.mem_top l
    induction hl using Subgroup.closure_induction with
    | mem y hy => exact ⟨Pi.single (e ⟨y, hy⟩) 1, by simp [q, a]⟩
    | one => exact ⟨0, by simp⟩
    | mul y z _ _ hy hz =>
      obtain ⟨u, hu⟩ := hy
      obtain ⟨v, hv⟩ := hz
      exact ⟨u + v, by rw [map_add, hu, hv, map_mul, ofMul_mul]⟩
    | inv y _ hy =>
      obtain ⟨u, hu⟩ := hy
      exact ⟨-u, by rw [map_neg, hu, map_inv, ofMul_inv]⟩
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin S.card)) (LinearMap.ker q)
  let W : Matrix (Fin S.card) (Fin r) ℤ := Matrix.of fun i j => (b j : Fin S.card → ℤ) i
  have hW : ∀ w, W.mulVec w = ((b.equivFun.symm w : LinearMap.ker q) : Fin S.card → ℤ) := by
    intro w
    ext i
    simp [W, Matrix.mulVec, dotProduct, Module.Basis.equivFun_symm_apply, mul_comm]
  refine ⟨S.card, r, W, q.toAddMonoidHom, fun w w' h => ?_, hq, fun v => ⟨fun hv => ?_, ?_⟩⟩
  · rw [hW, hW] at h
    exact b.equivFun.symm.injective (Subtype.ext h)
  · exact ⟨b.equivFun ⟨v, hv⟩, by rw [hW, LinearEquiv.symm_apply_apply]⟩
  · rintro ⟨w, rfl⟩
    rw [hW]
    exact (b.equivFun.symm w).2

variable {k : Type} [CommRing k] {L : Type} [Group L] {ι κ : Type*} [Fintype ι] [Fintype κ]
  [DecidableEq ι]

/-- Integer vectors as vectors over `k`. -/
def castVec (k : Type) [CommRing k] {ι : Type*} : (ι → ℤ) →+ (ι → k) :=
  (Int.castAddHom k).compLeft ι

omit [Fintype ι] [DecidableEq ι] in
theorem castVec_mulVec (W : Matrix ι κ ℤ) (w : κ → ℤ) :
    castVec k (W.mulVec w) = (W.map fun n : ℤ => (n : k)).mulVec (castVec k w) := by
  funext i
  simp [castVec, Matrix.mulVec, dotProduct]

variable (k) in
/-- The relations over `k`. -/
abbrev relations (W : Matrix ι κ ℤ) : Submodule k (ι → k) :=
  LinearMap.range (W.map fun n : ℤ => (n : k)).mulVecLin

/-- **The coordinates** of one-chains with trivial coefficients. -/
theorem exists_coordinate (W : Matrix ι κ ℤ) (q : (ι → ℤ) →+ Additive (Abelianization L))
    (hq : Function.Surjective q) (hker : ∀ v, q v = 0 ↔ ∃ w, W.mulVec w = v) :
    ∃ ψ : (L →₀ k) →ₗ[k] (ι → k) ⧸ relations k W,
      (∀ c, ψ (bd₂ (1 : Representation k L k) c) = 0) ∧
      (∀ z, ψ z = 0 → z ∈ LinearMap.range (bd₂ (1 : Representation k L k))) ∧
      ∀ (l : L) (v : ι → ℤ), q v = Additive.ofMul (Abelianization.of l) →
        ∀ c : k, ψ (single l c) = c • Submodule.Quotient.mk (castVec k v) := by
  classical
  let f : (ι → ℤ) →+ (ι → k) ⧸ relations k W :=
    (relations k W).mkQ.toAddMonoidHom.comp (castVec k)
  have hf : q.ker ≤ f.ker := fun v hv => by
    obtain ⟨w, rfl⟩ := (hker v).1 hv
    exact AddMonoidHom.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
      ⟨castVec k w, (castVec_mulVec W w).symm⟩)
  let φ : Additive (Abelianization L) →+ (ι → k) ⧸ relations k W :=
    q.liftOfSurjective hq ⟨f, hf⟩
  have hφ : ∀ v, φ (q v) = Submodule.Quotient.mk (castVec k v) := fun v =>
    q.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hq) ⟨f, hf⟩ v
  let ψ : (L →₀ k) →ₗ[k] (ι → k) ⧸ relations k W :=
    lsum k fun l => LinearMap.toSpanSingleton k _ (φ (Additive.ofMul (Abelianization.of l)))
  have hψ : ∀ l c, ψ (single l c) = c • φ (Additive.ofMul (Abelianization.of l)) := fun l c => by
    simp [ψ]
  refine ⟨ψ, fun c => ?_, fun z hz => ?_, fun l v hv c => by rw [hψ, ← hv, hφ]⟩
  · induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | single p m =>
      obtain ⟨g, h⟩ := p
      rw [bd₂_single, map_add, map_sub, hψ, hψ, hψ, MonoidHom.one_apply, Module.End.one_apply,
        map_mul, ofMul_mul, map_add, smul_add]
      abel
  -- the inverse
  let R := LinearMap.range (bd₂ (1 : Representation k L k))
  let ν : L →* Multiplicative ((L →₀ k) ⧸ R) :=
    MonoidHom.mk' (fun l => Multiplicative.ofAdd (Submodule.Quotient.mk (single l 1))) fun g h => by
      rw [← ofAdd_add]
      refine congrArg _ ((Submodule.Quotient.eq _).2 ?_)
      refine ⟨-single (g, h) 1, ?_⟩
      show _ = single (g * h) 1 - (single g 1 + single h 1)
      rw [map_neg, bd₂_single, MonoidHom.one_apply, Module.End.one_apply]
      abel
  let ν' : Additive (Abelianization L) →+ (L →₀ k) ⧸ R :=
    MonoidHom.toAdditiveLeft (Abelianization.lift ν)
  let χ : (ι → k) →ₗ[k] (L →₀ k) ⧸ R :=
    Fintype.linearCombination k fun i => ν' (q (Pi.single i 1))
  have hχ : ∀ v, χ (castVec k v) = ν' (q v) := by
    intro v
    have h : χ.toAddMonoidHom.comp (castVec k) = ν'.comp q :=
      AddMonoidHom.functions_ext' _ _ _ fun i => AddMonoidHom.ext_int (by
        have h1 : castVec k (Pi.single i (1 : ℤ)) = (Pi.single i 1 : ι → k) := by
          funext j
          rcases eq_or_ne j i with rfl | hj
          · simp [castVec]
          · simp [castVec, Pi.single_eq_of_ne hj]
        simp [χ, h1])
    exact DFunLike.congr_fun h v
  have hχW : relations k W ≤ LinearMap.ker χ := by
    rintro _ ⟨w, rfl⟩
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_eq_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [op_smul_eq_smul, map_smul]
    have hcol : Matrix.transpose (W.map fun n : ℤ => (n : k)) j = castVec k (W.mulVec (Pi.single j 1)) := by
      funext i
      simp [castVec, Matrix.transpose_apply]
    rw [hcol, hχ, (hker _).2 ⟨_, rfl⟩, map_zero, smul_zero]
  have hcomp : ((relations k W).liftQ χ hχW).comp ψ = R.mkQ := by
    refine Finsupp.lhom_ext fun l c => ?_
    obtain ⟨v, hv⟩ := hq (Additive.ofMul (Abelianization.of l))
    rw [LinearMap.comp_apply, hψ, ← hv, hφ, map_smul, Submodule.liftQ_apply, hχ, hv,
      Submodule.mkQ_apply]
    simp [ν', ν, ← Submodule.Quotient.mk_smul]
  have h := LinearMap.congr_fun hcomp z
  rw [LinearMap.comp_apply, hz, map_zero] at h
  exact (Submodule.Quotient.mk_eq_zero _).1 h.symm

omit [Fintype ι] [DecidableEq ι] in
theorem bd₁_one (z : L →₀ k) : bd₁ (1 : Representation k L k) z = 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single l c => simp [bd₁_single]

section Orbits

variable {Γ : Type} [Group Γ] {X : Type} [MulAction Γ X] {S : Subgroup Γ}
  (o : OrbitSection X S) (W : Matrix ι κ ℤ)
  (ψ : (S →₀ k) →ₗ[k] (ι → k) ⧸ relations k W)

/-- The coordinates of one-chains of the permutation module, orbit by orbit. -/
def coordinates {Ω : Type*} (xr : Ω → X) :
    (Γ →₀ X →₀ k) →ₗ[k] (Ω → (ι → k) ⧸ relations k W) :=
  LinearMap.pi fun ω => ψ ∘ₗ lapply (xr ω) ∘ₗ o.θ₁ (1 : Representation k Γ k)

/-- Vectors as combinations of the chosen loops at the chosen points. -/
def gens {Ω : Type*} [Fintype Ω] (xr : Ω → X) (l : ι → S) :
    (Ω × ι → k) →ₗ[k] (Γ →₀ X →₀ k) :=
  Fintype.linearCombination k fun p => single (l p.2 : Γ) (single (xr p.1) 1)

variable {Ω : Type*} (xr : Ω → X)

omit [Fintype ι] [DecidableEq ι] in
theorem coordinates_bd₂
    (hψ : ∀ c, ψ (bd₂ (1 : Representation k S k) c) = 0) (c : Γ × Γ →₀ X →₀ k) :
    coordinates o W ψ xr (bd₂ (permRep (1 : Representation k Γ k) X) c) = 0 := by
  funext ω
  simp only [coordinates, LinearMap.pi_apply, LinearMap.comp_apply, lapply_apply, Pi.zero_apply]
  rw [← OrbitSection.bd₂_θ₂, mapRange.linearMap_apply, mapRange_apply]
  exact hψ _

omit [Fintype ι] [DecidableEq ι] in
/-- The coordinates of one edge: they sit at the point of its orbit. -/
theorem coordinates_single [DecidableEq Ω] (hxr : Function.Injective xr)
    {g : Γ} {x : X} {ω : Ω} (hω : o.rep x = xr ω) {a : (ι → k) ⧸ relations k W} {c : k}
    (h : ψ (single (o.loop g x) c) = a) :
    coordinates o W ψ xr (single g (single x c)) = Pi.single ω a := by
  funext ω'
  simp only [coordinates, LinearMap.pi_apply, LinearMap.comp_apply, lapply_apply,
    OrbitSection.θ₁_single, hω, MonoidHom.one_apply, Module.End.one_apply]
  rcases eq_or_ne ω' ω with rfl | hne
  · rw [single_eq_same, Pi.single_eq_same, h]
  · rw [single_eq_of_ne (hxr.ne hne), map_zero, Pi.single_eq_of_ne hne]

variable [Fintype Ω] (l : ι → S)

theorem coordinates_gens (hxr : Function.Injective xr) (hrep : ∀ ω, o.rep (xr ω) = xr ω)
    (hl : ∀ i, ψ (single (l i) 1) = Submodule.Quotient.mk (Pi.single i 1))
    (v : Ω × ι → k) (ω : Ω) :
    coordinates o W ψ xr (gens xr l v) ω = Submodule.Quotient.mk fun i => v (ω, i) := by
  classical
  have hsum : (fun i => v (ω, i)) = ∑ i, v (ω, i) • (Pi.single i 1 : ι → k) :=
    pi_eq_sum_univ' _
  rw [hsum, gens, Fintype.linearCombination_apply, map_sum, Finset.sum_apply,
    Fintype.sum_prod_type, Finset.sum_eq_single ω]
  · rw [← Submodule.mkQ_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, Pi.smul_apply, Submodule.mkQ_apply,
      coordinates_single o W ψ xr hxr (a := Submodule.Quotient.mk (Pi.single i 1)) (hrep ω) ?_,
      Pi.single_eq_same]
    rw [show o.loop (l i : Γ) (xr ω) = l i from hrep ω ▸ o.loop_rep (l i) (xr ω), hl]
  · intro ω' _ hne
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, Pi.smul_apply,
      coordinates_single o W ψ xr hxr (a := Submodule.Quotient.mk (Pi.single i 1)) (hrep ω') ?_,
      Pi.single_eq_of_ne hne.symm, smul_zero]
    rw [show o.loop (l i : Γ) (xr ω') = l i from hrep ω' ▸ o.loop_rep (l i) (xr ω'), hl]
  · simp

omit [DecidableEq ι] in
/-- The combinations of loops are cycles. -/
theorem bd₁_gens (hfix : ∀ g ∈ S, ∀ ω, g • xr ω = xr ω) (v : Ω × ι → k) :
    bd₁ (permRep (1 : Representation k Γ k) X) (gens xr l v) = 0 := by
  rw [gens, Fintype.linearCombination_apply, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  rw [map_smul, bd₁_single, permRep_single, hfix _ (inv_mem (l p.2).2), MonoidHom.one_apply,
    Module.End.one_apply, sub_self, smul_zero]

/-- **Cycles are their coordinates** up to boundaries. -/
theorem sub_gens_mem_of_coordinates (hxr : Function.Injective xr)
    (hrep : ∀ ω, o.rep (xr ω) = xr ω) (hsupp : ∀ x, ∃ ω, o.rep x = xr ω)
    (hfix : ∀ g ∈ S, ∀ ω, g • xr ω = xr ω)
    (hψker : ∀ z, ψ z = 0 → z ∈ LinearMap.range (bd₂ (1 : Representation k S k)))
    (hl : ∀ i, ψ (single (l i) 1) = Submodule.Quotient.mk (Pi.single i 1))
    {z : Γ →₀ X →₀ k} (hz : bd₁ (permRep (1 : Representation k Γ k) X) z = 0)
    {v : Ω × ι → k}
    (hv : ∀ ω, coordinates o W ψ xr z ω = Submodule.Quotient.mk fun i => v (ω, i)) :
    z - gens xr l v ∈ LinearMap.range (bd₂ (permRep (1 : Representation k Γ k) X)) := by
  classical
  let ρ : Representation k Γ k := 1
  have hgen : bd₁ (permRep ρ X) (gens xr l v) = 0 := bd₁_gens xr l hfix v
  set u := z - gens xr l v with hu
  have hu₁ : bd₁ (permRep ρ X) u = 0 := by rw [hu, map_sub, hgen, hz, sub_self]
  have hu₀ : ∀ ω, ψ (o.θ₁ ρ u (xr ω)) = 0 := fun ω => by
    have h : coordinates o W ψ xr u ω = 0 := by
      show coordinates o W ψ xr (z - gens xr l v) ω = 0
      have h1 := LinearMap.map_sub (coordinates o W ψ xr) z (gens xr l v)
      rw [h1, Pi.sub_apply, hv, coordinates_gens o W ψ xr l hxr hrep hl, sub_self]
    exact h
  have hplace : ∀ (x : X), (∃ ω, x = xr ω) → ∀ y : S →₀ k,
      y ∈ LinearMap.range (bd₂ (1 : Representation k S k)) →
      OrbitSection.place₁ (k := k) (single x y) ∈ LinearMap.range (bd₂ (permRep ρ X)) := by
    rintro _ ⟨ω, rfl⟩ _ ⟨c, rfl⟩
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, single_add]; exact Submodule.add_mem _ ha hb
    | single p m =>
      obtain ⟨g, h⟩ := p
      refine ⟨single ((g : Γ), (h : Γ)) (single (xr ω) m), ?_⟩
      simp [bd₂_single, permRep_single, single_add, single_sub, OrbitSection.place₁_single, ρ,
        hfix _ (inv_mem g.2)]
  have hθ : OrbitSection.place₁ (k := k) (o.θ₁ ρ u) ∈ LinearMap.range (bd₂ (permRep ρ X)) := by
    rw [← (o.θ₁ ρ u).sum_single, Finsupp.sum, map_sum]
    refine Submodule.sum_mem _ fun x hx => ?_
    have hxω : ∃ ω, x = xr ω := by
      by_contra h
      refine (mem_support_iff.1 hx) ?_
      have key : ∀ w : Γ →₀ X →₀ k, o.θ₁ ρ w x = 0 := fun w => by
        induction w using Finsupp.induction_linear with
        | zero => simp
        | add a b ha hb => simp [ha, hb]
        | single g y =>
          induction y using Finsupp.induction_linear with
          | zero => simp
          | add a b ha hb => simp [ha, hb]
          | single y c =>
            obtain ⟨ω, hω⟩ := hsupp y
            rw [OrbitSection.θ₁_single, hω, single_eq_of_ne fun hxy => h ⟨ω, hxy⟩]
      exact key u
    refine hplace x hxω _ ?_
    obtain ⟨ω, rfl⟩ := hxω
    exact hψker _ (hu₀ ω)
  rw [OrbitSection.place₁_θ₁, hu₁, map_zero, add_zero] at hθ
  simpa using Submodule.sub_mem _ hθ
    (LinearMap.mem_range_self (bd₂ (permRep ρ X)) (o.homotopy₁ (k := k) u))

end Orbits

omit [Fintype ι] [DecidableEq ι] in
/-- **Blocks of an invertible monomial matrix.**  If the matrix with the block `h ω` at the place
`(σ ω, ω)`, augmented by one copy of `W` for every `ω`, is invertible, then every block induces a
bijection onto the group presented by `W`. -/
theorem bijective_of_bijective_mulVec_blocks {Ω J N : Type*} [Fintype Ω] [DecidableEq Ω]
    [Fintype J] [AddCommGroup N] (W : Matrix ι κ ℤ) (q : (ι → ℤ) →+ N)
    (hq : Function.Surjective q) (hker : ∀ v, q v = 0 ↔ ∃ w, W.mulVec w = v)
    (σ : Ω → Ω) (hσ : Function.Injective σ) (h : Ω → Matrix ι J ℤ)
    (hbij : Function.Bijective (Matrix.fromCols
      (Matrix.of fun (p : Ω × ι) (p' : Ω × J) => if p.1 = σ p'.1 then h p'.1 p.2 p'.2 else 0)
      (Matrix.of fun (p : Ω × ι) (p' : Ω × κ) => if p.1 = p'.1 then W p.2 p'.2 else 0)).mulVec)
    (ω : Ω) : Function.Bijective fun v : J → ℤ => q ((h ω).mulVec v) := by
  classical
  set X : Matrix (Ω × ι) (Ω × J) ℤ :=
    Matrix.of fun p p' => if p.1 = σ p'.1 then h p'.1 p.2 p'.2 else 0
  set D : Matrix (Ω × ι) (Ω × κ) ℤ :=
    Matrix.of fun p p' => if p.1 = p'.1 then W p.2 p'.2 else 0
  have hX : ∀ (x : Ω × J → ℤ) ω i,
      X.mulVec x (σ ω, i) = (h ω).mulVec (fun j => x (ω, j)) i := fun x ω i => by
    simp [X, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, hσ.eq_iff, ite_mul]
  have hD : ∀ (y : Ω × κ → ℤ) ω i,
      D.mulVec y (ω, i) = W.mulVec (fun j => y (ω, j)) i := fun y ω i => by
    simp [D, Matrix.mulVec, dotProduct, Fintype.sum_prod_type, ite_mul]
  constructor
  · intro v v' hvv'
    have h0 : q ((h ω).mulVec (v - v')) = 0 := by
      rw [Matrix.mulVec_sub, map_sub]
      exact sub_eq_zero.2 hvv'
    obtain ⟨w, hw⟩ := (hker _).1 h0
    let x : Ω × J → ℤ := fun p => if p.1 = ω then (v - v') p.2 else 0
    let y : Ω × κ → ℤ := fun p => if p.1 = σ ω then -w p.2 else 0
    have hzero : (Matrix.fromCols X D).mulVec (Sum.elim x y) = 0 := by
      rw [Matrix.fromCols_mulVec_sumElim]
      funext p
      obtain ⟨ω', i⟩ := p
      obtain ⟨ω'', rfl⟩ := (Finite.injective_iff_surjective.1 hσ) ω'
      rw [Pi.add_apply, hX, hD]
      by_cases hω : ω'' = ω
      · subst hω
        have h1 : (fun j => x (ω'', j)) = v - v' := funext fun j => if_pos rfl
        have h2 : (fun j => y (σ ω'', j)) = -w := funext fun j => if_pos rfl
        rw [h1, h2, Matrix.mulVec_neg, hw, Pi.neg_apply, add_neg_cancel, Pi.zero_apply]
      · have h1 : (fun j => x (ω'', j)) = 0 := funext fun j => if_neg hω
        have h2 : (fun j => y (σ ω'', j)) = 0 := funext fun j => if_neg (hσ.ne hω)
        simp [h1, h2]
    have hx := hbij.1 (hzero.trans (Matrix.mulVec_zero _).symm)
    funext j
    have hj := congrFun hx (Sum.inl (ω, j))
    simpa [x, sub_eq_zero] using hj
  · intro n
    obtain ⟨u, rfl⟩ := hq n
    obtain ⟨z, hz⟩ := hbij.2 fun p => if p.1 = σ ω then u p.2 else 0
    rw [← Sum.elim_comp_inl_inr z, Matrix.fromCols_mulVec_sumElim] at hz
    refine ⟨fun j => z (Sum.inl (ω, j)), ?_⟩
    have h1 : u = (h ω).mulVec (fun j => z (Sum.inl (ω, j))) +
        W.mulVec (fun j => z (Sum.inr (σ ω, j))) := funext fun i => by
      have := congrFun hz (σ ω, i)
      rw [Pi.add_apply, hX, hD] at this
      simpa using this.symm
    rw [h1, map_add, (hker _).2 ⟨_, rfl⟩, add_zero]

end TwistedAlexanderB.Detection
