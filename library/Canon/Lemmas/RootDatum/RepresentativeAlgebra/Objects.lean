import Canon.Lemmas.RootDatum.HighestWeight.TensorProduct
import Canon.Lemmas.RootDatum.RepresentativeAlgebra.Comodules

/-!
# Weighted representations as modules, and their highest weight constituents

A weighted representation is a module of the generating algebra, and its maps are the maps of
modules. The matrix coefficients of the irreducible module of a dominant highest weight occur
among those of every module with a singular vector of that weight and a form detecting it.

## Main definitions and results

* `RootPairing.Base.WeightRep.toModule`: the module of a weighted representation.
* `RootPairing.Base.IsWeighted.comm_of_isHom`: maps of weighted representations are module maps.
* `RootPairing.Base.simpleModule`: the irreducible modules of dominant highest weight.
* `RootPairing.Base.IsWeighted.coefficient_simpleModule_mem`: their coefficients in a module.
* `RootPairing.Base.FunctionRing.mem_of_simpleModule`: their coefficients span all functions.
-/

noncomputable section

open Function Finsupp

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  {k : Type u} [Field k] {b : P.Base}

/-- A property closed under the operations of a Lie algebra holds on the free Lie algebra if it
holds on the generators. -/
theorem freeLie_induction {p : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y) → Prop}
    (hof : ∀ s, p (FreeLieAlgebra.of k s)) (h0 : p 0) (hadd : ∀ x y, p x → p y → p (x + y))
    (hsmul : ∀ (c : k) x, p x → p (c • x)) (hlie : ∀ x y, p x → p y → p ⁅x, y⁆)
    (x : FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) : p x := by
  let S : LieSubalgebra k (FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) :=
    { carrier := {z | p z}
      add_mem' := fun ha hb => hadd _ _ ha hb
      zero_mem' := h0
      smul_mem' := fun c _ hz => hsmul c _ hz
      lie_mem' := fun ha hb => hlie _ _ ha hb }
  have h : S.incl.comp (FreeLieAlgebra.lift k fun s => (⟨FreeLieAlgebra.of k s, hof s⟩ : S)) =
      LieHom.id := FreeLieAlgebra.hom_ext fun s => by
    rw [LieHom.comp_apply, FreeLieAlgebra.lift_of_apply]
    rfl
  have hx := LieHom.congr_fun h x
  rw [LieHom.comp_apply, LieHom.id_apply] at hx
  exact hx ▸ (FreeLieAlgebra.lift k _ x : S).2

/-- A linear map that commutes with the generators is a map of modules. -/
theorem comm_of_generators {M N : Hopf.FDRep k (b.genAlgebra k)} {g : M.V →ₗ[k] N.V}
    (hg : ∀ s v, g (M.ρ (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) v) =
      N.ρ (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) (g v))
    (u : b.genAlgebra k) : ∀ v, g (M.ρ u v) = N.ρ u (g v) := by
  induction u using UniversalEnvelopingAlgebra.hopfAlgebra.induction k
    (FreeLieAlgebra k (b.support ⊕ b.support ⊕ Y)) with
  | hr r => intro v; simp [Module.algebraMap_end_apply]
  | hι x =>
    induction x using freeLie_induction (b := b) with
    | hof s => exact hg s
    | h0 => intro v; simp
    | hadd x y hx hy => intro v; simp only [map_add, LinearMap.add_apply, hx, hy]
    | hsmul c x hx => intro v; simp only [map_smul, LinearMap.smul_apply, hx]
    | hlie x y hx hy =>
      intro v
      simp only [LieHom.map_lie, Ring.lie_def, map_sub, map_mul, LinearMap.sub_apply,
        Module.End.mul_apply, hx, hy]
  | hmul a c ha hc => intro v; rw [map_mul, map_mul, Module.End.mul_apply, ha, hc]; rfl
  | hadd a c ha hc => intro v; simp [ha v, hc v]

variable [CharZero k]

/-- A map of weighted representations is a map of modules. -/
theorem IsWeighted.comm_of_isHom {M N : Hopf.FDRep k (b.genAlgebra k)} (hM : b.IsWeighted M)
    (hN : b.IsWeighted N) {g : M.V →ₗ[k] N.V} (hg : hM.toWeightRep.IsHom hN.toWeightRep g)
    (u : b.genAlgebra k) (v : M.V) : g (M.ρ u v) = N.ρ u (g v) := by
  refine comm_of_generators (fun s v => ?_) u v
  rcases s with i | i | y
  · exact hg.map_e i v
  · exact hg.map_f i v
  · suffices g ∘ₗ M.ρ (b.genY k y) = N.ρ (b.genY k y) ∘ₗ g from LinearMap.congr_fun this v
    refine hM.toWeightRep.hom_ext fun μ x hx => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, mem_weightVectors.1 hx y, map_smul,
      mem_weightVectors.1 (hg.wt_mem μ x hx) y]

namespace WeightRep

variable {V : Type u} [AddCommGroup V] [Module k V] (ρ : WeightRep k b V)

open Classical in
/-- The operator of a cocharacter: `⟨μ, y⟩` on the weight `μ`. -/
def yOp (y : Y) : Module.End k V :=
  DirectSum.toModule k X V (fun μ => ((P.toLinearMap μ y : ℤ) : k) • (ρ.wt μ).subtype) ∘ₗ
    ρ.decomposeWt.toLinearMap

omit [CharZero k] in
/-- The values of `yOp`. -/
theorem yOp_apply (y : Y) {μ : X} {x : V} (hx : x ∈ ρ.wt μ) :
    ρ.yOp y x = ((P.toLinearMap μ y : ℤ) : k) • x := by
  rw [yOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, ρ.decomposeWt_of_mem hx,
    DirectSum.toModule_lof]
  rfl

variable [FiniteDimensional k V]

/-- The module of a finite-dimensional weighted representation. -/
@[reducible]
def toModule : Hopf.FDRep k (b.genAlgebra k) where
  V := V
  ρ := UniversalEnvelopingAlgebra.lift k
    (FreeLieAlgebra.lift k (Sum.elim ρ.e (Sum.elim ρ.f ρ.yOp)))

omit [CharZero k] in
/-- A generator acts by its operator. -/
theorem toModule_ρ_ι (s : b.support ⊕ b.support ⊕ Y) :
    ρ.toModule.ρ (UniversalEnvelopingAlgebra.ι k (FreeLieAlgebra.of k s)) =
      Sum.elim ρ.e (Sum.elim ρ.f ρ.yOp) s := by
  rw [UniversalEnvelopingAlgebra.lift_ι_apply, FreeLieAlgebra.lift_of_apply]

omit [CharZero k] in
/-- The raising generators act by the raising operators. -/
theorem toModule_genE (i : b.support) : ρ.toModule.ρ (b.genE k i) = ρ.e i :=
  ρ.toModule_ρ_ι (Sum.inl i)

omit [CharZero k] in
/-- The lowering generators act by the lowering operators. -/
theorem toModule_genF (i : b.support) : ρ.toModule.ρ (b.genF k i) = ρ.f i :=
  ρ.toModule_ρ_ι (Sum.inr (Sum.inl i))

omit [CharZero k] in
/-- The cocharacters act through the weights. -/
theorem toModule_genY (y : Y) : ρ.toModule.ρ (b.genY k y) = ρ.yOp y :=
  ρ.toModule_ρ_ι (Sum.inr (Sum.inr y))

omit [CharZero k] in
/-- The weight spaces are inside the weight spaces of the module. -/
theorem wt_le_weightVectors (μ : X) : ρ.wt μ ≤ weightVectors ρ.toModule μ := fun x hx =>
  mem_weightVectors.2 fun y => by rw [toModule_genY, ρ.yOp_apply y hx]

omit [CharZero k] in
/-- The module is weighted. -/
theorem isWeighted_toModule : b.IsWeighted ρ.toModule where
  comm_y_e y i v := by
    rw [toModule_genY, toModule_genE]
    suffices ρ.yOp y ∘ₗ ρ.e i = ρ.e i ∘ₗ ρ.yOp y + ((P.toLinearMap (P.root i) y : ℤ) : k) • ρ.e i
      from LinearMap.congr_fun this v
    refine ρ.hom_ext fun μ x hx => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      ρ.yOp_apply y hx, ρ.yOp_apply y (ρ.e_mem i μ x hx), map_smul, map_add, Int.cast_add,
      add_smul]
  comm_y_f y i v := by
    rw [toModule_genY, toModule_genF]
    suffices ρ.yOp y ∘ₗ ρ.f i = ρ.f i ∘ₗ ρ.yOp y - ((P.toLinearMap (P.root i) y : ℤ) : k) • ρ.f i
      from LinearMap.congr_fun this v
    refine ρ.hom_ext fun μ x hx => ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      ρ.yOp_apply y hx, ρ.yOp_apply y (ρ.f_mem i μ x hx), map_smul, map_sub, Int.cast_sub,
      sub_smul]
  comm_e_f i j v := by
    classical
    rw [toModule_genE, toModule_genF, toModule_genY]
    suffices ρ.e i ∘ₗ ρ.f j = ρ.f j ∘ₗ ρ.e i + (if i = j then ρ.yOp (P.coroot i) else 0) by
      have h := LinearMap.congr_fun this v
      split_ifs at h ⊢ <;> simpa using h
    refine ρ.hom_ext fun μ x hx => ?_
    have h := ρ.comm i j μ x hx
    rw [sub_eq_iff_eq_add] at h
    split_ifs at h ⊢ with hij
    · rw [LinearMap.comp_apply, h, LinearMap.add_apply, LinearMap.comp_apply,
        ρ.yOp_apply _ hx, add_comm]
      rfl
    · simpa using h
  iSup_weightVectors := eq_top_iff.2 (ρ.iSup_wt ▸ iSup_mono ρ.wt_le_weightVectors)

/-- The weight spaces of the module are those of the representation. -/
theorem weightVectors_toModule (μ : X) : weightVectors ρ.toModule μ = ρ.wt μ := by
  refine le_antisymm (fun x hx => ?_) (ρ.wt_le_weightVectors μ)
  have hc : ∀ ν, ν ≠ μ → ρ.component ν x = 0 := fun ν hν => by
    obtain ⟨y, hy⟩ : ∃ y, P.toLinearMap ν y ≠ P.toLinearMap μ y := by
      by_contra! h
      exact hν (P.toPerfPair.injective (LinearMap.ext h))
    have h1 : ρ.component ν ∘ₗ ρ.yOp y = ((P.toLinearMap ν y : ℤ) : k) • ρ.component ν := by
      classical
      refine ρ.hom_ext fun ν' z hz => ?_
      rw [LinearMap.comp_apply, ρ.yOp_apply y hz, map_smul, LinearMap.smul_apply,
        ρ.component_apply_of_mem ν hz]
      split_ifs with h
      · rw [h]
      · simp
    have h2 := LinearMap.congr_fun h1 x
    rw [LinearMap.comp_apply, ← toModule_genY, mem_weightVectors.1 hx y, map_smul,
      LinearMap.smul_apply, ← sub_eq_zero, ← sub_smul, smul_eq_zero, sub_eq_zero] at h2
    exact h2.resolve_left fun h => hy (Int.cast_injective (α := k) h).symm
  classical
  have hfin := WellFoundedGT.finite_ne_bot_of_iSupIndep ρ.iSupIndep_wt
  have hsum : LinearMap.id = ∑ ν ∈ insert μ hfin.toFinset, ρ.component ν := by
    refine ρ.hom_ext fun ν z hz => ?_
    simp only [LinearMap.sum_apply, LinearMap.id_apply, ρ.component_apply_of_mem _ hz,
      Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · simp only [Finset.mem_insert, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_or,
        not_not] at h
      exact eq_zero_of_wt_eq_bot h.2 hz
  have hx' : x = ∑ ν ∈ insert μ hfin.toFinset, ρ.component ν x := by
    simpa using LinearMap.congr_fun hsum x
  rw [hx', Finset.sum_eq_single μ (fun ν _ h => hc ν h) (fun h => by simp at h)]
  exact ρ.component_mem μ x

/-- The identity is an isomorphism with the weighted representation of the module. -/
theorem isHom_toModule :
    ρ.IsHom (IsWeighted.toWeightRep (ρ.isWeighted_toModule)) LinearMap.id where
  wt_mem μ _ hx := ρ.wt_le_weightVectors μ hx
  map_e i x := (LinearMap.congr_fun (ρ.toModule_genE i) x).symm
  map_f i x := (LinearMap.congr_fun (ρ.toModule_genF i) x).symm

end WeightRep

variable [Fintype ι] [P.IsReduced]

variable (k b) in
/-- The irreducible module of dominant highest weight `l`. -/
@[reducible]
def simpleModule {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) :
    Hopf.FDRep k (b.genAlgebra k) :=
  haveI := b.finiteDimensional_highestSubmodule k hl
  (WeightRep.restrict (isStable_highestSubmodule k b l)).toModule

/-- The irreducible module is weighted. -/
theorem isWeighted_simpleModule {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) :
    b.IsWeighted (simpleModule k b hl) :=
  haveI := b.finiteDimensional_highestSubmodule k hl
  WeightRep.isWeighted_toModule _

open FunctionRing in
/-- A module with a vector `v` of weight `l` killed by the raising generators and a form that
sees only the weight `l`, kills the images of the lowering generators and is `1` at `v` has the
coefficients of the irreducible module of highest weight `l` among its own. -/
theorem IsWeighted.coefficient_simpleModule_mem {N : Hopf.FDRep k (b.genAlgebra k)}
    (hN : b.IsWeighted N) {l : X} (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) {v : N.V}
    {c : N.V →ₗ[k] k} (he : ∀ i, N.ρ (b.genE k i) v = 0)
    (hy : ∀ y z, c (N.ρ (b.genY k y) z) = ((P.toLinearMap l y : ℤ) : k) * c z)
    (hf : ∀ i z, c (N.ρ (b.genF k i) z) = 0) (hcv : c v = 1)
    {S : Submodule k (b.FunctionRing k)} (hS : ∀ w φ, coefficient hN w φ ∈ S)
    (x : (simpleModule k b hl).V) (φ : Module.Dual k (simpleModule k b hl).V) :
    coefficient (isWeighted_simpleModule hl) x φ ∈ S := by
  have := b.finiteDimensional_highestSubmodule k hl
  set ρ := hN.toWeightRep
  have hc : ∀ μ, μ ≠ l → ∀ z ∈ ρ.wt μ, c z = 0 := fun μ hμ z hz => by
    obtain ⟨y, hy'⟩ : ∃ y, P.toLinearMap μ y ≠ P.toLinearMap l y := by
      by_contra! h
      exact hμ (P.toPerfPair.injective (LinearMap.ext h))
    have h := hy y z
    rw [mem_weightVectors.1 hz y, map_smul, smul_eq_mul, ← sub_eq_zero, ← sub_mul,
      mul_eq_zero, sub_eq_zero] at h
    exact h.resolve_left fun h => hy' (Int.cast_injective (α := k) h)
  obtain ⟨hr, -⟩ := WeightRep.range_toCoinduced (ρ := ρ) hc hf (v := v) he hcv
  have hhom := ρ.isHom_toCoinduced hc hf
  let g : N.V →ₗ[k] (simpleModule k b hl).V :=
    (ρ.toCoinduced c).codRestrict (b.highestSubmodule k l) fun z =>
      hr ▸ LinearMap.mem_range_self _ z
  obtain ⟨z, hz⟩ := (hr.symm ▸ x.2 : (x : List b.support →₀ k) ∈ LinearMap.range (ρ.toCoinduced c))
  have hx : x = g z := Subtype.ext hz.symm
  have hg : ρ.IsHom (WeightRep.restrict (isStable_highestSubmodule k b l)) g :=
    ⟨fun μ y hy => hhom.wt_mem μ y hy, fun i y => Subtype.ext (hhom.map_e i y),
      fun i y => Subtype.ext (hhom.map_f i y)⟩
  rw [hx, coefficient_map hN (isWeighted_simpleModule hl) (g := g)
    (fun u w => hN.comm_of_isHom (isWeighted_simpleModule hl) (g := g)
      (WeightRep.IsHom.comp ρ (WeightRep.isHom_toModule _) hg) u w) z φ]
  exact hS _ _

open FunctionRing in
/-- A subspace containing the coefficients of the irreducible modules of dominant highest weight
contains every function. -/
theorem FunctionRing.mem_of_simpleModule {S : Submodule k (b.FunctionRing k)}
    (hS : ∀ (l : X) (hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l) x φ,
      coefficient (isWeighted_simpleModule (k := k) hl) x φ ∈ S)
    (f : b.FunctionRing k) : f ∈ S := by
  suffices ∀ (n : ℕ) (M : Hopf.FDRep k (b.genAlgebra k)) (hM : b.IsWeighted M) v φ,
      Module.finrank k M.V = n → coefficient hM v φ ∈ S from
    FunctionRing.induction (fun M hM v φ => this _ M hM v φ rfl) S.zero_mem
      (fun _ _ => S.add_mem) (fun c _ => S.smul_mem c) f
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro M hM v φ hn
    set ρ := hM.toWeightRep
    by_cases hv0 : v = 0
    · rw [show coefficient hM v φ = coefficientMap hM φ v from rfl, hv0, map_zero]
      exact S.zero_mem
    by_cases hsimple : ρ.IsSimple
    · have hne : (⊤ : Submodule k M.V) ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨v, trivial, hv0⟩
      obtain ⟨l, x, hx, -, hx0⟩ := WeightRep.exists_singular ρ.isStable_top hne
      have hl : ∀ i ∈ b.support, 0 ≤ P.coroot' i l := fun i hi => by
        obtain ⟨N, hN⟩ := ρ.opposite.exists_e_pow_eq_zero ⟨i, hi⟩ x
        obtain ⟨m, hm, -⟩ := ρ.exists_nat_of_singular ⟨i, hi⟩ hx.mem hx0 (hx.e_eq_zero _)
          (p := N) hN
        rw [hm]
        exact Int.natCast_nonneg m
      have := b.finiteDimensional_highestSubmodule k hl
      obtain ⟨g, hg, -⟩ := hsimple.exists_equiv_highest hx hx0
      have hcomm := hM.comm_of_isHom (isWeighted_simpleModule hl) (g := g.toLinearMap)
        (WeightRep.IsHom.comp ρ (WeightRep.isHom_toModule _) hg)
      rw [show φ = (φ ∘ₗ (g.symm : _ →ₗ[k] M.V)) ∘ₗ g.toLinearMap from
          LinearMap.ext fun z => by simp,
        ← coefficient_map hM (isWeighted_simpleModule hl) (g := g.toLinearMap) hcomm]
      exact hS l hl _ _
    · obtain ⟨T, hT, hTbot, hTtop⟩ : ∃ T, ρ.IsStable T ∧ T ≠ ⊥ ∧ T ≠ ⊤ := by
        by_contra! h
        exact hsimple ⟨⟨v, 0, hv0⟩, fun T hT => or_iff_not_imp_left.2 (h T hT)⟩
      obtain ⟨T', hT', hc⟩ := ρ.exists_isCompl_isStable hT
      have hT'top : T' ≠ ⊤ := fun h => hTbot (by simpa [h] using hc.inf_eq_bot)
      have hpart : ∀ W, ρ.IsStable W → W ≠ ⊤ → ∀ w ∈ W, ∀ ψ, coefficient hM w ψ ∈ S := by
        intro W hW hWtop w hw ψ
        let σ := WeightRep.restrict hW
        have hcomm := σ.isWeighted_toModule.comm_of_isHom hM (g := W.subtype)
          ⟨fun μ z hz => by
              rw [show (IsWeighted.toWeightRep σ.isWeighted_toModule).wt μ =
                weightVectors σ.toModule μ from rfl, σ.weightVectors_toModule] at hz
              exact hz,
            fun i z => congrArg Subtype.val (LinearMap.congr_fun (σ.toModule_genE i) z),
            fun i z => congrArg Subtype.val (LinearMap.congr_fun (σ.toModule_genF i) z)⟩
        rw [show coefficient hM w ψ = coefficient σ.isWeighted_toModule (⟨w, hw⟩ : W)
          (ψ ∘ₗ W.subtype) from coefficient_map σ.isWeighted_toModule hM hcomm ⟨w, hw⟩ ψ]
        exact ih _ (hn ▸ Submodule.finrank_lt hWtop) _ _ _ _ rfl
      obtain ⟨a, ha, c, hc', rfl⟩ := Submodule.mem_sup.1
        (hc.sup_eq_top ▸ Submodule.mem_top : v ∈ T ⊔ T')
      rw [show coefficient hM (a + c) φ = coefficient hM a φ + coefficient hM c φ from
        map_add (coefficientMap hM φ) a c]
      exact S.add_mem (hpart T hT hTtop a ha φ) (hpart T' hT' hT'top c hc' φ)

end RootPairing.Base
