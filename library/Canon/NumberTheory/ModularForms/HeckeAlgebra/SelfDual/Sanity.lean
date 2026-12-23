import Canon.Lemmas.ComplementaryLemmas.LevelEleven.Hecke
import Canon.Lemmas.ComplementaryLemmas.LevelEleven.Oldform
import Canon.Lemmas.ComplementaryLemmas.LevelEleven.Pushforward
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Induced
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.LatticeHecke
import Canon.Lemmas.ComplementaryLemmas.WeightTwoPeriods.Unimodular
import Canon.NumberTheory.ModularForms.HeckeAlgebra.SelfDual
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TensorProduct.Free

namespace SelfDualSanity

open ComplementaryLemmas TensorProduct CategoryTheory CongruenceSubgroup
open scoped MatrixGroups ModularForm Pointwise

/-- Multiplication `O × O → O` is a perfect pairing. -/
instance mulIsPerfPair (O : Type*) [CommRing O] : (LinearMap.mul O O).IsPerfPair := by
  have hsurj : ∀ f : Module.Dual O O, LinearMap.mul O O (f 1) = f := fun f =>
    LinearMap.ext fun y => by
      rw [LinearMap.mul_apply', mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  have hinj : Function.Injective (LinearMap.mul O O) := fun a b h => by
    simpa using LinearMap.congr_fun h 1
  have hflip : (LinearMap.mul O O).flip = LinearMap.mul O O :=
    LinearMap.ext₂ fun a b => mul_comm b a
  exact ⟨⟨hinj, fun f => ⟨f 1, hsurj f⟩⟩, hflip ▸ ⟨hinj, fun f => ⟨f 1, hsurj f⟩⟩⟩

/-- `O` with its multiplication pairing is a self-dual `O`-module of rank `1`.
Catalogue: nt-def-self-dual-t-module-of-rank-d. -/
theorem isSelfDualOfRank_self (O : Type*) [CommRing O] :
    Module.IsSelfDualOfRank O O O 1 (LinearMap.mul O O) where
  finite := inferInstance
  free := inferInstance
  genericFree :=
    ⟨Algebra.TensorProduct.basis (O ⊗[O] FractionRing O) (Module.Basis.singleton (Fin 1) O)⟩
  isPerfPair := inferInstance
  adjoint t x y := by simp only [smul_eq_mul, LinearMap.mul_apply']; ring

/-- `(x, y) ↦ 2xy` on `ℤ` is nondegenerate but not perfect, so `ℤ` with it is not self-dual.
Catalogue: nt-def-self-dual-t-module-of-rank-d. -/
theorem not_isSelfDualOfRank_two_mul :
    ¬ Module.IsSelfDualOfRank ℤ ℤ ℤ 1 ((2 : ℤ) • LinearMap.mul ℤ ℤ) := by
  intro h
  obtain ⟨x, hx⟩ := h.isPerfPair.bijective_left.2 LinearMap.id
  have h1 : (2 : ℤ) • (x * 1) = 1 := LinearMap.congr_fun hx 1
  rw [smul_eq_mul, mul_one] at h1
  omega

/-- For `π = fst : ℤ × ℤ → ℤ`, `(1, 0)` annihilates `℘ = ker π = 0 × ℤ`.
Catalogue: nt-def-the-ideals-and-i-associated-to-t-o. -/
theorem one_zero_mem_kerAnnihilator :
    ((1, 0) : ℤ × ℤ) ∈ (AlgHom.fst ℤ ℤ ℤ).kerAnnihilator := by
  rw [AlgHom.kerAnnihilator, Submodule.mem_annihilator]
  rintro ⟨a, b⟩ h
  have ha : a = 0 := h
  simp [ha]

/-- For `π = fst`, `(0, 1) ∈ ℘` does not annihilate `℘`.
Catalogue: nt-def-the-ideals-and-i-associated-to-t-o. -/
theorem zero_one_not_mem_kerAnnihilator :
    ((0, 1) : ℤ × ℤ) ∉ (AlgHom.fst ℤ ℤ ℤ).kerAnnihilator := by
  rw [AlgHom.kerAnnihilator, Submodule.mem_annihilator]
  intro h
  have := congrArg Prod.snd (h (0, 1) (RingHom.mem_ker.2 rfl))
  simp at this

/-- For `T` reduced, `℘ ∩ I = 0`.
Catalogue: nt-def-the-ideals-and-i-associated-to-t-o. -/
theorem ker_inf_kerAnnihilator {O T : Type*} [CommRing O] [CommRing T] [Algebra O T] [IsReduced T]
    (π : T →ₐ[O] O) : RingHom.ker π ⊓ π.kerAnnihilator = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have h := Submodule.mem_annihilator.1 (Submodule.mem_inf.1 hx).2 x (Submodule.mem_inf.1 hx).1
  rw [smul_eq_mul, ← sq] at h
  exact (Submodule.mem_bot T).2 (IsReduced.eq_zero x ⟨2, h⟩)

/-- `π(I)` is the congruence ideal `η = π(Ann(ker π))` of `Canon.RingTheory.CompleteIntersection`.
Catalogue: nt-def-the-ideals-and-i-associated-to-t-o. -/
theorem map_kerAnnihilator {O T : Type*} [CommRing O] [CommRing T] [Algebra O T]
    (π : T →ₐ[O] O) : π.kerAnnihilator.map π = π.congruenceIdeal := rfl

/-- `ℚ × ℚ` acting on itself by multiplication. -/
noncomputable abbrev prodAct : (ℚ × ℚ) →* Module.End ℚ (ℚ × ℚ) :=
  (Algebra.lmul ℚ (ℚ × ℚ) : (ℚ × ℚ) →* Module.End ℚ (ℚ × ℚ))

/-- In `T = ℚ × ℚ`, the `m`-part for `m = ker fst` contains `(1, 0)`: it is the first factor.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem one_zero_mem_supportedAt :
    ((1, 0) : ℚ × ℚ) ∈ Module.End.supportedAt prodAct (RingHom.ker (RingHom.fst ℚ ℚ)) := by
  intro m' hm' hne
  refine ⟨(0, 1), fun h => hne ?_, ?_⟩
  · have hle : RingHom.ker (RingHom.fst ℚ ℚ) ≤ m' := by
      intro x hx
      have hx1 : x.1 = 0 := hx
      have hx' : x = (0, 1) * x := Prod.ext (by simp [hx1]) (by simp)
      rw [hx']
      exact m'.mul_mem_right x h
    exact ((RingHom.ker_isMaximal_of_surjective _ Prod.fst_surjective).eq_of_le hm'.ne_top
      hle).symm
  · show ((0, 1) : ℚ × ℚ) * (1, 0) = 0
    simp

/-- In `T = ℚ × ℚ`, `(0, 1)` is not in the `m`-part for `m = ker fst`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem zero_one_not_mem_supportedAt :
    ((0, 1) : ℚ × ℚ) ∉ Module.End.supportedAt prodAct (RingHom.ker (RingHom.fst ℚ ℚ)) := by
  intro h
  have hne : RingHom.ker (RingHom.snd ℚ ℚ) ≠ RingHom.ker (RingHom.fst ℚ ℚ) := fun he => by
    have h10 : ((1, 0) : ℚ × ℚ) ∈ RingHom.ker (RingHom.snd ℚ ℚ) := RingHom.mem_ker.2 rfl
    rw [he] at h10
    exact one_ne_zero (RingHom.mem_ker.1 h10)
  obtain ⟨s, hs, h0⟩ :=
    h _ (RingHom.ker_isMaximal_of_surjective _ Prod.snd_surjective) hne
  apply hs
  have h0' : s * (0, 1) = 0 := h0
  exact RingHom.mem_ker.2 (by simpa using congrArg Prod.snd h0')

/-- The rank-one test lattice: `ℚ`, `T = ℚ` by multiplication, `w = −1`, `e = ·`. -/
noncomputable def testLattice : HeckeLattice ℚ ℚ ℚ where
  act := Algebra.lmul ℚ ℚ
  atkinLehner := LinearEquiv.neg ℚ
  atkinLehner_involutive x := neg_neg x
  intersection := LinearMap.mul ℚ ℚ
  isPerfPair := inferInstance
  adjoint t x y := by
    show -(t * x) * y = -x * (t * y)
    ring

/-- Over a field every vector lies in the `⊥`-part. -/
theorem mem_supportedAt_bot {M : Type*} [AddCommGroup M] [Module ℚ M] (ρ : ℚ →* Module.End ℚ M)
    (x : M) : x ∈ Module.End.supportedAt ρ ⊥ := fun m' hm' hne =>
  absurd ((Ideal.eq_bot_or_top m').resolve_right hm'.ne_top) hne

/-- `⟨1, 1⟩_T = e(w 1, 1) = −1` on the test lattice: the pairing is twisted by `w`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem tatePairing_test :
    testLattice.tatePairing ⊥ ⟨1, mem_supportedAt_bot _ _⟩ ⟨1, mem_supportedAt_bot _ _⟩ = -1 := by
  show -(1 : ℚ) * 1 = -1
  norm_num

/-- `⟨id, id⟩_H = id(PD(id ∘ w)) = −1` on the test lattice: the cup product is twisted by `w^*`.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
theorem cohomologyPairing_test :
    testLattice.cohomologyPairing ⊥ ⟨LinearMap.id, mem_supportedAt_bot _ _⟩
      ⟨LinearMap.id, mem_supportedAt_bot _ _⟩ = -1 := by
  change (LinearMap.toPerfPair (LinearMap.mul ℚ ℚ)).symm
    (LinearMap.id ∘ₗ ((LinearEquiv.neg ℚ : ℚ ≃ₗ[ℚ] ℚ) : ℚ →ₗ[ℚ] ℚ)) = -1
  rw [LinearEquiv.symm_apply_eq]
  ext
  simp

/-- When `T` is a field (`m = ⊥`), `L_H` is all of `H¹ = Hom_O(M, O)`.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
theorem cohomologyModule_bot : testLattice.cohomologyModule ⊥ = ⊤ :=
  eq_top_iff.2 fun x _ => mem_supportedAt_bot _ x

/-- The transposed action is not trivial: on the test lattice `2^∨` sends `id` to `2 · id`.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
theorem dualAct_test : testLattice.dualAct 2 LinearMap.id 1 = 2 := by
  change (2 : ℚ) * 1 = 2
  norm_num

section LocalRing

open IsLocalRing

variable {O M : Type*} [CommRing O] [IsLocalRing O] [AddCommGroup M] [Module O M]

/-- If `T = O` is a local ring, then the `m`-part of a module is everything. -/
theorem supportedAt_maximalIdeal (ρ : O →* Module.End O M) :
    Module.End.supportedAt ρ (maximalIdeal O) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hm' hne => absurd (eq_maximalIdeal hm') hne

/-- If `T = O` is a local ring and the lattice is free of rank `d`, then `L_T` with the pairing
`⟨x, y⟩_T` is self-dual of rank `d`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem isSelfDualOfRank_tateModule (D : HeckeLattice O O M) {d : ℕ}
    (b : Module.Basis (Fin d) O M) : Module.IsSelfDualOfRank O O (D.tateModule (maximalIdeal O)) d
      (D.tatePairing (maximalIdeal O)) := by
  have := D.isPerfPair
  let e : D.tateModule (maximalIdeal O) ≃ₗ[O] M := .ofTop _ (supportedAt_maximalIdeal _)
  exact
    { finite := Module.Finite.of_basis (b.map e.symm)
      free := Module.Free.of_basis (b.map e.symm)
      genericFree := ⟨Algebra.TensorProduct.basis _ (b.map e.symm)⟩
      isPerfPair := LinearMap.IsPerfPair.compl₁₂ _ (e.trans D.atkinLehner) e
      adjoint t x y := by simp only [map_smul, LinearMap.smul_apply] }

/-- If `T = O` is a local ring and the lattice is free of rank `d`, then `L_H` with the pairing
`⟨ξ, ζ⟩_H` is self-dual of rank `d`.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
theorem isSelfDualOfRank_cohomologyModule (D : HeckeLattice O O M) {d : ℕ}
    (b : Module.Basis (Fin d) O M) :
    Module.IsSelfDualOfRank O O (D.cohomologyModule (maximalIdeal O)) d
      (D.cohomologyPairing (maximalIdeal O)) := by
  have := D.isPerfPair
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  let e : D.cohomologyModule (maximalIdeal O) ≃ₗ[O] Module.Dual O M :=
    .ofTop _ (supportedAt_maximalIdeal _)
  let g : Module.Dual O M ≃ₗ[O] M :=
    D.atkinLehner.dualMap.trans (LinearMap.toPerfPair D.intersection).symm
  have h := LinearMap.IsPerfPair.compl₁₂ (M' := D.cohomologyModule (maximalIdeal O))
    (N' := D.cohomologyModule (maximalIdeal O)) (LinearMap.id : Module.Dual O M →ₗ[O] _) e
    (e.trans g)
  exact
    { finite := Module.Finite.of_basis (b.dualBasis.map e.symm)
      free := Module.Free.of_basis (b.dualBasis.map e.symm)
      genericFree := ⟨Algebra.TensorProduct.basis _ (b.dualBasis.map e.symm)⟩
      isPerfPair := h
      adjoint t x y := by simp only [map_smul, LinearMap.smul_apply] }

end LocalRing

section Homology

open ComplementaryLemmas.WeightTwoPeriods

variable {N : ℕ} [NeZero N] {O T T' : Type*} [CommRing O] [CommRing T] [Algebra O T] [CommRing T']
  [Algebra O T']

/-- **Real example.** The homology of `X₀(N)` with coefficients in `O`, for every `N` and `O`. The
Hecke algebra is the one generated by the transposes of the Hecke operators, and the intersection
form is the unimodular form given by Riemann's bilinear relations.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
noncomputable def heckeHomology (N : ℕ) [NeZero N] (O : Type*) [CommRing O] :
    ModularCurve.HeckeHomology N O (latticeHeckeAlgebra N O) :=
  have h := (Haberland.exists_intersectionForm (N := N)).choose_spec
  have := h.1
  { act := (latticeHeckeAlgebra N O).val
    atkinLehner := (latticeAtkinLehner N).baseChange ℤ O _ _
    atkinLehner_involutive x := by
      refine LinearMap.congr_fun (f := ((latticeAtkinLehner N).baseChange ℤ O _ _).toLinearMap ∘ₗ
        ((latticeAtkinLehner N).baseChange ℤ O _ _).toLinearMap) (g := .id)
        (ext_one_tmul fun φ => ?_) x
      exact congrArg (fun ψ => (1 : O) ⊗ₜ[ℤ] ψ) ((latticeAtkinLehner N).symm_apply_apply φ)
    intersection := (Haberland.exists_intersectionForm (N := N)).choose.baseChange O
    isPerfPair := isPerfPair_baseChange O
    adjoint t := latticeHeckeAlgebra_adjoint O (latticeHecke_adjoint h.2.2) t.2
    act_injective := Subtype.val_injective
    heckeOp n := ⟨_, Algebra.subset_adjoin ⟨n, rfl⟩⟩
    act_heckeOp n φ := ⟨latticeHecke N n φ, rfl, LinearMap.baseChange_tmul ..⟩
    adjoin_heckeOp := by
      refine Eq.trans (congrArg _ (Set.ext fun t => ?_)) Algebra.adjoin_adjoin_coe_preimage
      exact ⟨fun ⟨n, hn⟩ => ⟨n, congrArg Subtype.val hn⟩, fun ⟨n, hn⟩ => ⟨n, Subtype.ext hn⟩⟩
    atkinLehner_induced := ⟨det_atkinLehnerMatrix_pos _, fun φ =>
      ⟨latticeAtkinLehner N φ, rfl, LinearMap.baseChange_tmul ..⟩⟩
    intersection_baseChange := ⟨_, h.2.2, rfl⟩
    intersection_alternating := baseChange_self O h.2.1 }

/-- The image of the Hecke algebra of each datum at level `N` is generated by the transposes of the
Hecke operators.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem HeckeHomology.range_act (D : ModularCurve.HeckeHomology N O T) :
    D.act.range = latticeHeckeAlgebra N O := by
  have h (n : ℕ) : D.act (D.heckeOp n) = (latticeHecke N n).baseChange O := by
    refine ext_one_tmul fun φ => ?_
    obtain ⟨ψ, hψ, h⟩ := D.act_heckeOp n φ
    rw [h, LinearMap.baseChange_tmul]
    exact congrArg (fun ψ => (1 : O) ⊗ₜ[ℤ] ψ) (Subtype.ext hψ)
  rw [← Algebra.map_top, ← D.adjoin_heckeOp, AlgHom.map_adjoin, latticeHeckeAlgebra]
  congr 1
  ext t
  simp [h]

/-- Any two data at level `N` have the same involution, whatever their Hecke algebras.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem HeckeHomology.atkinLehner_eq (D : ModularCurve.HeckeHomology N O T)
    (D' : ModularCurve.HeckeHomology N O T') : D.atkinLehner = D'.atkinLehner :=
  LinearEquiv.toLinearMap_injective
    (isInducedBy_unique D.atkinLehner_induced D'.atkinLehner_induced)

/-- A matrix `g` with `det g > 0` and `g Γ₀(M) g⁻¹ ⊆ Γ₀(N)` induces exactly one map from the
homology of `X₀(M)` to that of `X₀(N)`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem existsUnique_isInducedBy {M : ℕ} [NeZero M] {g : GL (Fin 2) ℚ}
    (hg : 0 < (g.map (Rat.castHom ℝ)).det.val)
    (hΓ : ∀ γ : Gamma0 M, ∃ δ : Gamma0 N, g.map (Rat.castHom ℝ) *
      Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ)) =
        Matrix.SpecialLinearGroup.mapGL ℝ (δ : SL(2, ℤ)) * g.map (Rat.castHom ℝ)) :
    ∃! u : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M →ₗ[O]
      O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N, ComplementaryLemmas.IsInducedBy g u :=
  (exists_isInducedBy O hg hΓ).elim fun u hu => ⟨u, hu, fun _ hv => isInducedBy_unique hv hu⟩

/-- For a prime `p` the Hecke operator on `S₂(Γ₀(N))` is given by the formula of
`ModularCurve.heckeFormula`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem coe_gamma0Hecke_eq (f : CuspForm (Gamma0 N) 2) {p : ℕ} (hp : p.Prime) :
    ⇑(CuspForm.gamma0Hecke N p f) = ModularCurve.heckeFormula N p f :=
  coe_gamma0Hecke_prime f hp

/-- Riemann's bilinear relations determine the intersection form.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem isIntersectionForm_unique
    {e e' : LinearMap.BilinForm ℤ (ModularCurve.jacobianPeriodLattice N)}
    (h : ComplementaryLemmas.IsIntersectionForm N e) (h' : ComplementaryLemmas.IsIntersectionForm N e') :
    e = e' := by
  refine LinearMap.ext₂ fun φ ψ => ?_
  obtain ⟨F, hF⟩ := Haberland.exists_eq_peterssonProduct (Γ := Gamma0 N) φ.1
  obtain ⟨G, hG⟩ := Haberland.exists_eq_peterssonProduct (Γ := Gamma0 N) ψ.1
  have h1 := (h φ ψ F G hF hG).trans (h' φ ψ F G hF hG).symm
  exact_mod_cast mul_left_cancel₀ (by positivity) h1

/-- Any two data at level `N` have the same intersection form.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem HeckeHomology.intersection_eq (D : ModularCurve.HeckeHomology N O T)
    (D' : ModularCurve.HeckeHomology N O T') : D.intersection = D'.intersection := by
  obtain ⟨e, he, h⟩ := D.intersection_baseChange
  obtain ⟨e', he', h'⟩ := D'.intersection_baseChange
  rw [h, h', isIntersectionForm_unique he he']

/-- The intersection pairing of `H₁(X₀(N), ℤ) ⊗ O` is skew: `e(x, y) = −e(y, x)`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem HeckeHomology.intersection_skew (D : ModularCurve.HeckeHomology N O T) (x y) :
    D.intersection x y = -D.intersection y x := by
  have h := D.intersection_alternating (x + y)
  simp only [map_add, LinearMap.add_apply, D.intersection_alternating] at h
  linear_combination h

/-- `Γ₀(1) = SL₂(ℤ)`, so `S₂(Γ₀(1)) = S₂(SL₂(ℤ)) = 0`. -/
instance cuspForm_gamma0_one_subsingleton : Subsingleton (CuspForm (Gamma0 1) 2) := by
  have h1 : Gamma0 1 = ⊤ := eq_top_iff.2 fun γ _ => by
    rw [Gamma0_mem]
    exact Subsingleton.elim _ _
  have h : ((Gamma0 1 : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)) = 𝒮ℒ := by
    rw [h1, MonoidHom.range_eq_map]
  have key : ∀ Γ : Subgroup (GL (Fin 2) ℝ), Γ = 𝒮ℒ → Subsingleton (CuspForm Γ 2) := by
    rintro _ rfl
    exact rank_zero_iff.1 (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))
  exact key _ h

/-- `T` must act faithfully: at level `1`, where the homology vanishes, there is no datum with
`T = ℤ`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem heckeHomology_one_int_isEmpty : IsEmpty (ModularCurve.HeckeHomology 1 ℤ ℤ) :=
  ⟨fun D => zero_ne_one (D.act_injective (ext_one_tmul fun φ => by
    rw [Subsingleton.elim φ 0, TensorProduct.tmul_zero, map_zero, map_zero]))⟩

end Homology

section Eleven

open IsLocalRing
open ComplementaryLemmas.LevelEleven

/-- **Real example.** The homology of `X₀(11)`, a curve of genus one, with coefficients in `O`. The
Hecke algebra is `O`: `Tₙ` is the `n`-th coefficient of `q ∏ (1 - qⁿ)² (1 - q¹¹ⁿ)²`. The involution
is `-1`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
noncomputable def heckeHomologyEleven (O : Type*) [CommRing O] :
    ModularCurve.HeckeHomology 11 O O where
  act := Algebra.ofId O _
  atkinLehner := LinearEquiv.neg O
  atkinLehner_involutive x := by simp
  intersection := (intersectionForm form_ne_zero).baseChange O
  isPerfPair := isPerfPair_baseChange form_ne_zero O
  adjoint t x y := by simp [Algebra.ofId_apply]
  act_injective := ofId_injective form_ne_zero O
  heckeOp n := (eigenvalue n : O)
  act_heckeOp n φ := ⟨eigenvalue n • φ, eigenvalue_smul n φ, by
    rw [← TensorProduct.smul_tmul, zsmul_one]
    simp [TensorProduct.smul_tmul']⟩
  adjoin_heckeOp := Subsingleton.elim _ _
  atkinLehner_induced := ⟨WeightTwoPeriods.det_atkinLehnerMatrix_pos _, fun φ =>
    ⟨-φ, neg_eq_comp φ, by simp [TensorProduct.tmul_neg]⟩⟩
  intersection_baseChange := ⟨intersectionForm form_ne_zero, fun _ _ _ _ h1 h2 =>
    intersectionForm_eq form_ne_zero h1 h2, rfl⟩
  intersection_alternating := intersectionForm_baseChange_self form_ne_zero O

/-- The involution `w₁₁` is `-1` on the homology of `X₀(11)`, whatever the data.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem HeckeHomology.atkinLehner_eleven {O T : Type*} [CommRing O] [CommRing T] [Algebra O T]
    (D : ModularCurve.HeckeHomology 11 O T) (x : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice 11) :
    D.atkinLehner x = -x :=
  LinearEquiv.congr_fun (HeckeHomology.atkinLehner_eq D (heckeHomologyEleven O)) x

/-- **Real example.** For each local ring `O`, `L_T` is self-dual of rank two for the homology of
`X₀(11)` with coefficients in `O`.
Catalogue: nt-con-lt-t-j-z-o-m-as-a-self-dual-t-module-of-rank-2-via-the-weil. -/
theorem isSelfDualOfRank_tateModule_eleven (O : Type*) [CommRing O] [IsLocalRing O] :
    Module.IsSelfDualOfRank O O ((heckeHomologyEleven O).tateModule (maximalIdeal O)) 2
      ((heckeHomologyEleven O).tatePairing (maximalIdeal O)) :=
  isSelfDualOfRank_tateModule _
    ((Module.Basis.finTwoProd O).map (coordinates form_ne_zero O).symm)

/-- **Real example.** For each local ring `O`, `L_H` is self-dual of rank two for the cohomology of
`X₀(11)` with coefficients in `O`.
Catalogue: nt-con-lh-h-1-x-o-m-as-a-self-dual-t-module-of-rank-2-via-cup-produ. -/
theorem isSelfDualOfRank_cohomologyModule_eleven (O : Type*) [CommRing O] [IsLocalRing O] :
    Module.IsSelfDualOfRank O O ((heckeHomologyEleven O).cohomologyModule (maximalIdeal O)) 2
      ((heckeHomologyEleven O).cohomologyPairing (maximalIdeal O)) :=
  isSelfDualOfRank_cohomologyModule _
    ((Module.Basis.finTwoProd O).map (coordinates form_ne_zero O).symm)

/-- In characteristic zero the map to the homology of `X₀(11)` induced by `τ ↦ τ` is not zero. -/
theorem ne_zero_of_isInducedBy {M : ℕ} [NeZero M] (hM : 11 ∣ M) {O : Type*} [CommRing O]
    [CharZero O] {u : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice M →ₗ[O]
      O ⊗[ℤ] ModularCurve.jacobianPeriodLattice 11}
    (hu : ComplementaryLemmas.IsInducedBy (ModularForm.degeneracyMatrix 1) u) : u ≠ 0 := fun h => by
  obtain ⟨φ, k, hk, hφ⟩ := exists_comp_eq_nsmul hM
  obtain ⟨hg, hu⟩ := hu
  obtain ⟨ψ, hψ, hu⟩ := hu φ
  rw [Subtype.ext (hψ.trans hφ.symm), h, LinearMap.zero_apply] at hu
  exact tmul_nsmul_cycleA_ne_zero O hk hu.symm

/-- The zero map from level `44` to level `11` is not induced by `τ ↦ τ`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem not_isInducedBy_zero : ¬ ComplementaryLemmas.IsInducedBy (N := 11) (M := 44) (O := ℤ)
    (ModularForm.degeneracyMatrix 1) 0 :=
  fun h => ne_zero_of_isInducedBy (by norm_num) h rfl

/-- In a level-raising datum from level `11` in characteristic zero the map `α_*` is not zero.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem HeckeHomologyDegeneracy.alpha_ne_zero {N' : ℕ} [NeZero N'] {O T T' : Type*} [CommRing O]
    [CharZero O] [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
    {D : ModularCurve.HeckeHomology 11 O T} {m : Ideal T} {D' : ModularCurve.HeckeHomology N' O T'}
    {m' : Ideal T'} (Φ : D.Degeneracy m D' m') : Φ.alpha ≠ 0 :=
  ne_zero_of_isInducedBy ⟨_, Φ.level_eq⟩ Φ.alpha_induced

end Eleven

section Degeneracy

variable {O T T' M M' : Type*} [CommRing O] [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T']
  [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M'] {m : Ideal T} {m' : Ideal T'}

/-- Degeneracy data on the test lattice: `α = 7`, `β = 3`, `γ = 5`, `p = 2` and `T_p = 4`. -/
noncomputable def testDegeneracy : testLattice.Degeneracy ⊥ testLattice ⊥ where
  alpha := (7 : ℚ) • LinearMap.id
  beta := (3 : ℚ) • LinearMap.id
  gamma := (5 : ℚ) • LinearMap.id
  prime := 2
  prime_prime := Nat.prime_two
  isUnit_prime := isUnit_iff_ne_zero.2 (by norm_num)
  heckeOp := 4
  awayFrom := ⊤
  heckeMap := (⊤ : Subalgebra ℚ ℚ).val
  alpha_comm t := LinearMap.ext fun x => (map_smul (testLattice.act t) (7 : ℚ) x).symm
  beta_comm t := LinearMap.ext fun x => (map_smul (testLattice.act t) (3 : ℚ) x).symm
  gamma_comm t := LinearMap.ext fun x => (map_smul (testLattice.act t) (5 : ℚ) x).symm
  proj := LinearMap.codRestrict _ LinearMap.id (mem_supportedAt_bot _)
  proj_apply _ := rfl
  proj_act _ _ := rfl

/-- With `α = 7`, `β = 3`, `γ = 5`, `p = 2` and `T_p = 4`: `φ_T(1) = 7 - 2⁻¹ · 4 · 3 + 2⁻¹ · 5`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem phiT_test : (testDegeneracy.phiT ⟨1, mem_supportedAt_bot _ _⟩ : ℚ) = 7 / 2 := by
  change (7 : ℚ) * 1 - Ring.inverse ((2 : ℕ) : ℚ) * (4 * (3 * 1)) +
    Ring.inverse ((2 : ℕ) : ℚ) * (5 * 1) = 7 / 2
  rw [Ring.inverse_eq_inv']
  norm_num

/-- `φ'_H` is the transpose of `φ_T`: it sends the inclusion `L_T → ℚ` to `x ↦ φ_T(x)`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem phiH'_test :
    testDegeneracy.phiH' (testLattice.tateModule ⊥).subtype ⟨1, mem_supportedAt_bot _ _⟩ =
      7 / 2 :=
  phiT_test

/-- `φ_T` is Hecke-linear: `φ_T(t x) = φ(t) φ_T(x)` for `t` in the Hecke algebra away from `p`,
`φ : T'^{(p)} → T`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem Degeneracy.phiT_smul {D : HeckeLattice O T M} {D' : HeckeLattice O T' M'}
    (Φ : D.Degeneracy m D' m') (t : Φ.awayFrom) (x : D'.tateModule m') :
    Φ.phiT ((t : T') • x) = Φ.heckeMap t • Φ.phiT x := by
  have hα := LinearMap.congr_fun (Φ.alpha_comm t) (x : M')
  have hβ := LinearMap.congr_fun (Φ.beta_comm t) (x : M')
  have hγ := LinearMap.congr_fun (Φ.gamma_comm t) (x : M')
  simp only [LinearMap.comp_apply] at hα hβ hγ
  change Φ.proj ((Φ.alpha - Ring.inverse (Φ.prime : O) • (D.act Φ.heckeOp ∘ₗ Φ.beta) +
    Ring.inverse (Φ.prime : O) • Φ.gamma) (D'.act t x)) = Φ.heckeMap t • Φ.proj
      ((Φ.alpha - Ring.inverse (Φ.prime : O) • (D.act Φ.heckeOp ∘ₗ Φ.beta) +
        Ring.inverse (Φ.prime : O) • Φ.gamma) x)
  rw [← Φ.proj_act]
  congr 1
  simp only [LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply,
    hα, hβ, hγ, map_add, map_sub, map_smul]
  rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply]

/-- `φ_T` vanishes on the images of the pull-backs `β^*` and `γ^*`. For `y = β^* x` one has
`α_* y = γ_* y = p T_p x` and `β_* y = p (p + 1) x`; for `y = γ^* x` one has
`α_* y = (T_p² - p - 1) x`, `β_* y = p T_p x` and `γ_* y = p (p + 1) x`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem Degeneracy.phiT_eq_zero {D : HeckeLattice O T M} {D' : HeckeLattice O T' M'}
    (Φ : D.Degeneracy m D' m') {y : D'.tateModule m'} {x : M}
    (h : Φ.alpha y = (Φ.prime : O) • D.act Φ.heckeOp x ∧
        Φ.beta y = (Φ.prime * (Φ.prime + 1) : O) • x ∧
        Φ.gamma y = (Φ.prime : O) • D.act Φ.heckeOp x ∨
      Φ.alpha y = D.act Φ.heckeOp (D.act Φ.heckeOp x) - (Φ.prime + 1 : O) • x ∧
        Φ.beta y = (Φ.prime : O) • D.act Φ.heckeOp x ∧
        Φ.gamma y = (Φ.prime * (Φ.prime + 1) : O) • x) : Φ.phiT y = 0 := by
  have hp : Ring.inverse (Φ.prime : O) * Φ.prime = 1 := Ring.inverse_mul_cancel _ Φ.isUnit_prime
  have h1 : Φ.phiT y = Φ.proj (Φ.alpha y - Ring.inverse (Φ.prime : O) •
    D.act Φ.heckeOp (Φ.beta y) + Ring.inverse (Φ.prime : O) • Φ.gamma y) := rfl
  rw [h1, ← map_zero Φ.proj]
  congr 1
  obtain ⟨hα, hβ, hγ⟩ | ⟨hα, hβ, hγ⟩ := h
  · rw [hα, hβ, hγ, map_smul, smul_smul, smul_smul, ← mul_assoc, hp]
    module
  · rw [hα, hβ, hγ, map_smul, smul_smul, smul_smul, ← mul_assoc, hp]
    module

/-- Over `ℤ₃` no degeneracy datum has `p = 3`, which is not invertible there.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem Degeneracy.prime_ne_three [Algebra ℤ_[3] T] [Algebra ℤ_[3] T'] [Module ℤ_[3] M]
    [Module ℤ_[3] M'] {D : HeckeLattice ℤ_[3] T M} {D' : HeckeLattice ℤ_[3] T' M'}
    (Φ : D.Degeneracy m D' m') : Φ.prime ≠ 3 := fun h => by
  have hu := Φ.isUnit_prime
  rw [h] at hu
  exact PadicInt.not_isUnit_iff.2 ((PadicInt.norm_lt_one_iff_dvd _).2 dvd_rfl) hu

end Degeneracy

section Relations

variable {N N' : ℕ} [NeZero N] [NeZero N'] {O T T' : Type*} [CommRing O] [CommRing T] [Algebra O T]
  [CommRing T'] [Algebra O T'] {D : ModularCurve.HeckeHomology N O T} {m : Ideal T}
  {D' : ModularCurve.HeckeHomology N' O T'} {m' : Ideal T'}

/-- The relation `α w' = w γ` between the maps `X₀(Np²) → X₀(N)` (DDT p. 132).
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem HeckeHomologyDegeneracy.alpha_atkinLehner (Φ : D.Degeneracy m D' m') :
    Φ.alpha ∘ₗ D'.atkinLehner.toLinearMap = D.atkinLehner.toLinearMap ∘ₗ Φ.gamma := by
  have hN := Φ.level_eq
  refine WeightTwoPeriods.isInducedBy_unique
    (g := ModularForm.atkinLehnerMatrix ⟨N', NeZero.pos N'⟩)
    (Φ.alpha_induced.comp D'.atkinLehner_induced (c := 1)
      (WeightTwoPeriods.exists_degeneracyMatrix_mul (by simp [hN]))
      WeightTwoPeriods.exists_atkinLehnerMatrix_mul ?_
      (WeightTwoPeriods.det_atkinLehnerMatrix_pos _))
    (D.atkinLehner_induced.comp Φ.gamma_induced (c := 1)
      WeightTwoPeriods.exists_atkinLehnerMatrix_mul
      (WeightTwoPeriods.exists_degeneracyMatrix_mul (by simp [hN])) ?_
      (WeightTwoPeriods.det_atkinLehnerMatrix_pos _))
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ModularForm.degeneracyMatrix, ModularForm.atkinLehnerMatrix,
        Matrix.GeneralLinearGroup.val_mkOfDetNeZero, hN]

/-- The relation `β w' = w β` between the maps `X₀(Np²) → X₀(N)` (DDT p. 132).
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem HeckeHomologyDegeneracy.beta_atkinLehner (Φ : D.Degeneracy m D' m') :
    Φ.beta ∘ₗ D'.atkinLehner.toLinearMap = D.atkinLehner.toLinearMap ∘ₗ Φ.beta := by
  have hN := Φ.level_eq
  have hp : N * Φ.prime ∣ N' := ⟨Φ.prime, hN.trans (by ring)⟩
  have hk : 0 < ((ModularForm.atkinLehnerMatrix ⟨N, NeZero.pos N⟩ * ModularForm.degeneracyMatrix
      ⟨Φ.prime, Φ.prime_prime.pos⟩).map (Rat.castHom ℝ)).det.val := by
    rw [map_mul, map_mul, Units.val_mul]
    exact mul_pos (WeightTwoPeriods.det_atkinLehnerMatrix_pos _)
      (WeightTwoPeriods.det_degeneracyMatrix_pos _)
  refine WeightTwoPeriods.isInducedBy_unique
    (Φ.beta_induced.comp D'.atkinLehner_induced (c := Φ.prime)
      (WeightTwoPeriods.exists_degeneracyMatrix_mul hp)
      WeightTwoPeriods.exists_atkinLehnerMatrix_mul ?_ hk)
    (D.atkinLehner_induced.comp Φ.beta_induced (c := 1)
      WeightTwoPeriods.exists_atkinLehnerMatrix_mul
      (WeightTwoPeriods.exists_degeneracyMatrix_mul hp) (one_smul _ _).symm hk)
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ModularForm.degeneracyMatrix, ModularForm.atkinLehnerMatrix,
      Matrix.GeneralLinearGroup.val_mkOfDetNeZero, hN]
  ring

end Relations

section Existence

variable {N N' : ℕ} [NeZero N] [NeZero N'] {O T T' : Type*} [CommRing O] [CommRing T] [Algebra O T]
  [CommRing T'] [Algebra O T']

/-- Level-raising data exist from level `Np²` to level `N`, for each prime `p ∤ N` invertible in
`O`, whenever `L_T` is a direct summand.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem HeckeHomologyDegeneracy.exists_prime_eq [Module.IsTorsionFree ℤ O]
    (D : ModularCurve.HeckeHomology N O T) (m : Ideal T) (D' : ModularCurve.HeckeHomology N' O T')
    (m' : Ideal T') {p : ℕ} (hp : p.Prime) (hpO : IsUnit (p : O)) (hN' : N' = N * p ^ 2)
    (hpN : ¬ p ∣ N) (proj : O ⊗[ℤ] ModularCurve.jacobianPeriodLattice N →ₗ[O] D.tateModule m)
    (hproj : ∀ x : D.tateModule m, proj x = x) (hT : ∀ (t : T) x, proj (D.act t x) = t • proj x) :
    ∃ Φ : D.Degeneracy m D' m', Φ.prime = p := by
  obtain ⟨F, α, β, γ, hF, hα, hβ, hγ, h⟩ := WeightTwoPeriods.exists_levelRaising hp hN'
    D.act_injective D.act_heckeOp D'.act_heckeOp
  exact ⟨
    { alpha := α
      beta := β
      gamma := γ
      prime := p
      prime_prime := hp
      isUnit_prime := hpO
      heckeOp := D.heckeOp p
      awayFrom := _
      heckeMap := F
      alpha_comm t := (h t).1
      beta_comm t := (h t).2.1
      gamma_comm t := (h t).2.2
      proj := proj
      proj_apply := hproj
      proj_act := hT
      level_eq := hN'
      not_dvd_level := hpN
      alpha_induced := ⟨_, hα⟩
      beta_induced := ⟨_, hβ⟩
      gamma_induced := ⟨_, hγ⟩
      heckeOp_eq := rfl
      awayFrom_eq := rfl
      heckeMap_heckeOp n hn hnp := hF n hnp hn }, rfl⟩

open IsLocalRing in
/-- **Real example.** For all primes `ℓ` and `p ≠ 11, ℓ` there are level-raising data from
`X₀(11 p²)` to `X₀(11)` over `ℤ_ℓ`, and their map `α_*` is not zero.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem HeckeHomologyDegeneracy.exists_eleven {ℓ p : ℕ} [Fact ℓ.Prime] (hp : p.Prime)
    (hpℓ : p ≠ ℓ) (hp' : p ≠ 11) (hN' : N' = 11 * p ^ 2) (m') :
    ∃ Φ : (heckeHomologyEleven ℤ_[ℓ]).Degeneracy (maximalIdeal ℤ_[ℓ]) (heckeHomology N' ℤ_[ℓ]) m',
      Φ.prime = p ∧ Φ.alpha ≠ 0 := by
  obtain ⟨Φ, hΦ⟩ := HeckeHomologyDegeneracy.exists_prime_eq (heckeHomologyEleven ℤ_[ℓ])
    (maximalIdeal ℤ_[ℓ]) (heckeHomology N' ℤ_[ℓ]) m' hp (PadicInt.isUnit_iff.2
      (PadicInt.norm_natCast_eq_one_iff.2 ((Nat.coprime_primes Fact.out hp).2 hpℓ.symm))) hN'
    (fun h => hp' ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).1 h))
    (LinearMap.codRestrict _ LinearMap.id fun x =>
      (supportedAt_maximalIdeal _).ge (Submodule.mem_top (x := x))) (fun _ => rfl) fun _ _ => rfl
  exact ⟨Φ, hΦ, HeckeHomologyDegeneracy.alpha_ne_zero Φ⟩

/-- `N' = Np²` (`p ≠ ℓ`): there is no level-raising datum between the homology lattices of levels
`11` and `22`, since `22 ≠ 11 p²` for every prime `p`.
Catalogue: nt-con-degeneracy-maps-t-t-h-h-between-level-n-and-level-n-hecke-mo. -/
theorem heckeHomologyDegeneracy_eleven_twentyTwo_isEmpty {O T T' : Type*} [CommRing O]
    [CommRing T] [Algebra O T] [CommRing T'] [Algebra O T'] (D : ModularCurve.HeckeHomology 11 O T)
    (m : Ideal T) (D' : ModularCurve.HeckeHomology 22 O T') (m' : Ideal T') :
    IsEmpty (ModularCurve.HeckeHomology.Degeneracy D m D' m') :=
  ⟨fun Φ => by
    have h := Φ.level_eq
    have hp := Φ.prime_prime.two_le
    nlinarith⟩

end Existence

section Differentials

variable {N : ℕ} [NeZero N] {H H' : Subgroup (ZMod N)ˣ} {A : Type*} [CommRing A]

/-- The cusp forms in a group of modular forms. -/
abbrev cuspFormsIn (M : AddSubgroup (ModularForm (GammaH N H) 2)) : AddSubgroup M :=
  (ModularForm.cuspFormSubmodule (GammaH N H) 2).toAddSubgroup.comap M.subtype

omit [NeZero N] in
/-- A form with a nonzero multiple that is a cusp form is a cusp form: the quotient of a group of
forms by the cusp forms in it has no torsion. -/
theorem isTorsionFree_quotient (M : AddSubgroup (ModularForm (GammaH N H) 2)) :
    Module.IsTorsionFree ℤ (M ⧸ (cuspFormsIn M).toIntSubmodule) := by
  refine Module.isTorsionFree_iff_smul_eq_zero.2 fun n x h => ?_
  obtain ⟨f, rfl⟩ := Submodule.mkQ_surjective _ x
  refine or_iff_not_imp_left.2 fun hn => ?_
  rw [← map_zsmul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  have h' : n • (f : ModularForm (GammaH N H) 2) ∈ ModularForm.cuspFormSubmodule (GammaH N H) 2 := h
  have h2 := Submodule.smul_mem _ ((n : ℂ)⁻¹) h'
  rwa [← Int.cast_smul_eq_zsmul ℂ, inv_smul_smul₀ (Int.cast_ne_zero.2 hn)] at h2

omit [NeZero N] in
/-- For a group `M` of forms and the group `S` of cusp forms in it, `A ⊗ S → A ⊗ M` is injective for
every ring `A`. -/
theorem baseChange_subtype_injective (M : AddSubgroup (ModularForm (GammaH N H) 2)) (A : Type*)
    [CommRing A] : Function.Injective ((cuspFormsIn M).subtype.toIntLinearMap.baseChange A) := by
  have := isTorsionFree_quotient M
  exact LinearMap.lTensor_injective_of_exact_of_flat
    (cuspFormsIn M).toIntSubmodule.mkQ (Submodule.mkQ_surjective _)
    (cuspFormsIn M).subtype.toIntLinearMap Subtype.val_injective (LinearMap.exact_subtype_mkQ _) A

/-- **Real example.** The modules `Ω_A ⊆ Ω̃_A` of `X_H(N)` and `X_{H'}(N)`, for every ring `A` in
which `N` is invertible.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
noncomputable def differentialModulesOf (H H' : Subgroup (ZMod N)ˣ) (hA : IsUnit (N : A)) :
    ModularCurve.DifferentialModules N H H' A where
  isUnit_level := hA
  Ω := ModuleCat.of A (A ⊗[ℤ] ModularForm.integralCuspForms N H)
  Ω' := ModuleCat.of A (A ⊗[ℤ] ModularForm.integralCuspForms N H')
  Ωlog := ModuleCat.of A (A ⊗[ℤ] ModularForm.integralForms N H)
  Ωlog' := ModuleCat.of A (A ⊗[ℤ] ModularForm.integralForms N H')
  toLog := ModuleCat.ofHom
    ((ModularForm.integralCuspForms N H).toIntSubmodule.subtype.baseChange A)
  toLog' := ModuleCat.ofHom
    ((ModularForm.integralCuspForms N H').toIntSubmodule.subtype.baseChange A)
  injective_toLog := baseChange_subtype_injective (ModularForm.integralForms N H) A
  injective_toLog' := baseChange_subtype_injective (ModularForm.integralForms N H') A
  qExpansion := Iso.refl _
  qExpansion' := Iso.refl _
  cuspExpansion := Iso.refl _
  cuspExpansion' := Iso.refl _
  toLog_qExpansion := rfl
  toLog_qExpansion' := rfl

/-- Over `𝔽₂`, `2` is not invertible, so there are no level-`2` modules `Ω_A`.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
theorem differentialModules_isEmpty : IsEmpty (ModularCurve.DifferentialModules 2 ⊥ ⊥ (ZMod 2)) :=
  ⟨fun D => by
    have h := D.isUnit_level
    rw [ZMod.natCast_self] at h
    exact not_isUnit_zero h⟩

/-- Under `q`-expansion, `Ω_A` is exactly `A ⊗ S₂(Γ_H(N), ℤ)` inside `A ⊗ M₂(Γ_H(N), ℤ)`: the
image of `Ω_A → Ω̃_A ≅ A ⊗ M₂` is the image of `A ⊗ S₂ → A ⊗ M₂`.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
theorem differentialModules_range_toLog (D : ModularCurve.DifferentialModules N H H' A) :
    LinearMap.range (D.toLog ≫ D.qExpansion.hom).hom =
      LinearMap.range
        ((ModularForm.integralCuspForms N H).toIntSubmodule.subtype.baseChange A) := by
  rw [D.toLog_qExpansion, ModuleCat.hom_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 D.cuspExpansion.toLinearEquiv.surjective)

/-- The same for `X' = X_{H'}(N)`: under `q`-expansion, `Ω'_A` is exactly `A ⊗ S₂(Γ_{H'}(N), ℤ)`
inside `Ω̃'_A ≅ A ⊗ M₂(Γ_{H'}(N), ℤ)`.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
theorem differentialModules_range_toLog' (D : ModularCurve.DifferentialModules N H H' A) :
    LinearMap.range (D.toLog' ≫ D.qExpansion'.hom).hom =
      LinearMap.range
        ((ModularForm.integralCuspForms N H').toIntSubmodule.subtype.baseChange A) := by
  rw [D.toLog_qExpansion', ModuleCat.hom_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 D.cuspExpansion'.toLinearEquiv.surjective)

/-- The group `S₂(Γ_H(N), ℤ)` agrees with the one of `CuspForm.integralForms`.
Catalogue: nt-con-differential-modular-form-modules-a-a-a-a. -/
theorem map_integralCuspForms (hΓ : (Gamma1 N : Subgroup (GL (Fin 2) ℝ)) ≤ GammaH N H) :
    (ModularForm.integralCuspForms N H).map (ModularForm.integralForms N H).subtype =
      (CuspForm.integralForms (GammaH N H) 2 N hΓ).toAddSubgroup.map
        (CuspForm.toModularFormₗ : _ →ₗ[ℂ] ModularForm (GammaH N H) 2).toAddMonoidHom := by
  ext f
  constructor
  · rintro ⟨g, ⟨f, hf⟩, rfl⟩
    exact ⟨f, (congrArg (· ∈ ModularForm.integralForms N H) hf).mpr g.2, hf⟩
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨_, hf⟩, ⟨f, rfl⟩, rfl⟩

end Differentials

section Regular

/-- `ℓ` must be prime: there are no regular-model modules for `ℓ = 4`, `N = 8` (over `ℚ`).
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem regularDifferentialModules_nonprime_isEmpty :
    IsEmpty (ModularCurve.RegularDifferentialModules 8 4 ⊥ ⊥ ℚ) :=
  ⟨fun D => absurd D.prime_ell (by decide)⟩

/-- `ℓ` must divide `N`: there are none for `ℓ = 5 ∤ N = 6` (where `6 / 5 = 1` in `ℕ`).
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem regularDifferentialModules_nondividing_isEmpty :
    IsEmpty (ModularCurve.RegularDifferentialModules 6 5 ⊥ ⊥ ℚ) :=
  ⟨fun D => absurd D.dvd_level (by norm_num)⟩

/-- For `ℓ = 2`, `N = 6`, `N/ℓ = 3` is not invertible in `𝔽₃`: no regular-model modules over `𝔽₃`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem regularDifferentialModules_isEmpty :
    IsEmpty (ModularCurve.RegularDifferentialModules 6 2 ⊥ ⊥ (ZMod 3)) :=
  ⟨fun D => by
    have h := D.isUnit_level_div
    have h3 : ((6 / 2 : ℕ) : ZMod 3) = 0 := by decide
    rw [h3] at h
    exact not_isUnit_zero h⟩

/-- **Real example.** The regular differentials over every `ℤ[ℓ/N]`-algebra `A` in which `ℓ` is not
invertible (DDT p. 122): the base changes of those over `R = ℤ[ℓ/N]`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
noncomputable def regularDifferentialsOf {N ℓ : ℕ} [NeZero N] {H H' : Subgroup (ZMod N)ˣ}
    {A : Type*} [CommRing A] (hℓ : ℓ.Prime) (hN : ℓ ∣ N) (hN' : ¬ ℓ ^ 2 ∣ N)
    (hA : IsUnit ((N / ℓ : ℕ) : A)) (hA' : ¬ IsUnit (ℓ : A))
    (hH : (ZMod.unitsMap (Nat.div_dvd_of_dvd hN)).ker ≤ H ⊓ H') :
    ModularCurve.RegularDifferentialModules N ℓ H H' A where
  prime_ell := hℓ
  dvd_level := hN
  isUnit_level_div := hA
  Ω := ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularCuspForms N ℓ H)
  Ω' := ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularCuspForms N ℓ H')
  Ωlog := ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularForms N ℓ H)
  Ωlog' := ModuleCat.of A (A ⊗[ℤ] ComplementaryLemmas.regularForms N ℓ H')
  toLog := ModuleCat.ofHom
    ((ComplementaryLemmas.regularCuspForms N ℓ H).subtype.toIntLinearMap.baseChange A)
  toLog' := ModuleCat.ofHom
    ((ComplementaryLemmas.regularCuspForms N ℓ H').subtype.toIntLinearMap.baseChange A)
  injective_toLog := baseChange_subtype_injective (ComplementaryLemmas.regularForms N ℓ H) A
  injective_toLog' := baseChange_subtype_injective (ComplementaryLemmas.regularForms N ℓ H') A
  not_sq_dvd_level _ := hN'
  ker_le _ := hH
  baseChange _ := Iso.refl _
  baseChange' _ := Iso.refl _
  baseChangeLog _ := Iso.refl _
  baseChangeLog' _ := Iso.refl _
  toLog_baseChange _ := rfl
  toLog_baseChange' _ := rfl
  differentialModules h := absurd h hA'
  differentialModules_Ω h := absurd h hA'
  differentialModules_Ω' h := absurd h hA'
  differentialModules_Ωlog h := absurd h hA'
  differentialModules_Ωlog' h := absurd h hA'
  differentialModules_toLog h := absurd h hA'
  differentialModules_toLog' h := absurd h hA'

/-- When `ℓ` is invertible in `A`, the modules `Ω_A` of `DifferentialModules` are the regular
differentials.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
noncomputable def regularDifferentialsOfUnit {N ℓ : ℕ} [NeZero N] {H H' : Subgroup (ZMod N)ˣ}
    {A : Type*} [CommRing A] (D : ModularCurve.DifferentialModules N H H' A) (hℓ : ℓ.Prime)
    (hN : ℓ ∣ N) : ModularCurve.RegularDifferentialModules N ℓ H H' A :=
  have h1 : IsUnit (ℓ : A) ∧ IsUnit ((N / ℓ : ℕ) : A) := by
    rw [← IsUnit.mul_iff, ← Nat.cast_mul, Nat.mul_div_cancel' hN]
    exact D.isUnit_level
  { prime_ell := hℓ
    dvd_level := hN
    isUnit_level_div := h1.2
    Ω := D.Ω
    Ω' := D.Ω'
    Ωlog := D.Ωlog
    Ωlog' := D.Ωlog'
    toLog := D.toLog
    toLog' := D.toLog'
    injective_toLog := D.injective_toLog
    injective_toLog' := D.injective_toLog'
    not_sq_dvd_level h := absurd h1.1 h
    ker_le h := absurd h1.1 h
    baseChange h := absurd h1.1 h
    baseChange' h := absurd h1.1 h
    baseChangeLog h := absurd h1.1 h
    baseChangeLog' h := absurd h1.1 h
    toLog_baseChange h := absurd h1.1 h
    toLog_baseChange' h := absurd h1.1 h
    differentialModules _ := D
    differentialModules_Ω _ := rfl
    differentialModules_Ω' _ := rfl
    differentialModules_Ωlog _ := rfl
    differentialModules_Ωlog' _ := rfl
    differentialModules_toLog _ := by simp
    differentialModules_toLog' _ := by simp }

/-- **Real example.** The regular differentials on the model of `X₀(11)` over `ℤ`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
noncomputable def regularDifferentialsEleven :
    ModularCurve.RegularDifferentialModules 11 11 ⊤ ⊤ ℤ :=
  regularDifferentialsOf (by norm_num) dvd_rfl (by norm_num) (by norm_num)
    (by rw [Int.isUnit_iff]; omega) (by simp)

/-- Under the base-change identifications `Ω_A ≅ A ⊗ Ω_R`, `Ω̃_A ≅ A ⊗ Ω̃_R`, the image of
`Ω_A → Ω̃_A` is that of the base change of the inclusion `Ω_R ⊆ Ω̃_R`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem regularDifferentialModules_range_toLog {N ℓ : ℕ} [NeZero N] {H H' : Subgroup (ZMod N)ˣ}
    {A : Type*} [CommRing A] (D : ModularCurve.RegularDifferentialModules N ℓ H H' A)
    (h : ¬ IsUnit (ℓ : A)) : LinearMap.range (D.toLog ≫ (D.baseChangeLog h).hom).hom =
      LinearMap.range
        ((ComplementaryLemmas.regularCuspForms N ℓ H).subtype.toIntLinearMap.baseChange A) := by
  rw [D.toLog_baseChange, ModuleCat.hom_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (D.baseChange h).toLinearEquiv.surjective)

/-- If `M / S` is flat over `ℤ` and `n` is regular on `A`, then `A ⊗ S` is `n`-saturated in `A ⊗ M`. -/
theorem mem_range_baseChange {A S M Q : Type*} [CommRing A] [AddCommGroup S] [AddCommGroup M]
    [AddCommGroup Q] [Module.Flat ℤ Q] {i : S →ₗ[ℤ] M} {q : M →ₗ[ℤ] Q} (h : Function.Exact i q)
    (hq : Function.Surjective q) {n : ℕ} (hn : IsSMulRegular A n) {x : A ⊗[ℤ] M}
    (hx : n • x ∈ LinearMap.range (i.baseChange A)) : x ∈ LinearMap.range (i.baseChange A) := by
  have hex : Function.Exact (i.baseChange A) (q.baseChange A) := lTensor_exact A h hq
  have hinj := Module.Flat.rTensor_preserves_injective_linearMap (M := Q)
    ((n : ℤ) • LinearMap.id : A →ₗ[ℤ] A) fun a b hab => hn (by simpa using hab)
  rw [LinearMap.rTensor_smul, LinearMap.rTensor_id] at hinj
  refine (hex x).1 (hinj ?_)
  obtain ⟨y, hy⟩ := hx
  have h1 := hex.apply_apply_eq_zero y
  rw [hy, map_nsmul] at h1
  simpa using h1

/-- The regular differentials are saturated in those with simple poles at the cusps: if `ℓ x` is
regular, then so is `x`. The multiples by `ℓ` of the regular differentials are not saturated.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem regularDifferentialModules_saturated {N ℓ : ℕ} [NeZero N] {H H' : Subgroup (ZMod N)ˣ}
    {A : Type*} [CommRing A] (D : ModularCurve.RegularDifferentialModules N ℓ H H' A)
    (h : ¬ IsUnit (ℓ : A)) (hreg : IsSMulRegular A ℓ) {x : D.Ωlog}
    (hx : ℓ • x ∈ LinearMap.range D.toLog.hom) : x ∈ LinearMap.range D.toLog.hom := by
  have hQ : Module.IsTorsionFree ℤ (ComplementaryLemmas.regularForms N ℓ H ⧸
      (ComplementaryLemmas.regularCuspForms N ℓ H).toIntSubmodule) := isTorsionFree_quotient _
  have h1 (y : D.Ω) : (D.baseChangeLog h).hom.hom (D.toLog.hom y) =
      (ComplementaryLemmas.regularCuspForms N ℓ H).subtype.toIntLinearMap.baseChange A
        ((D.baseChange h).hom.hom y) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (D.toLog_baseChange h)) y
  obtain ⟨y, hy⟩ := hx
  have h2 : (ComplementaryLemmas.regularCuspForms N ℓ H).subtype.toIntLinearMap.baseChange A
      ((D.baseChange h).hom.hom y) = ℓ • (D.baseChangeLog h).hom.hom x := by
    rw [← h1 y, hy, map_nsmul]
  obtain ⟨z, hz⟩ := mem_range_baseChange
    (i := (ComplementaryLemmas.regularCuspForms N ℓ H).subtype.toIntLinearMap)
    (q := (ComplementaryLemmas.regularCuspForms N ℓ H).toIntSubmodule.mkQ)
    (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _) hreg ⟨_, h2⟩
  have h3 : (D.baseChange h).hom.hom ((D.baseChange h).inv.hom z) = z :=
    (D.baseChange h).toLinearEquiv.apply_symm_apply z
  refine ⟨(D.baseChange h).inv.hom z, (D.baseChangeLog h).toLinearEquiv.injective ?_⟩
  exact (h1 _).trans ((congrArg _ h3).trans hz)

end Regular

section RegularEleven

open ComplementaryLemmas.LevelEleven

/-- The form of level `11` has an integral expansion. -/
theorem form_mem_expansionsIn (R : Subring ℂ) : ⇑form ∈ ComplementaryLemmas.expansionsIn R := by
  obtain ⟨a, ha⟩ := exists_hasSum
  exact ⟨fun n => (a n : R), fun τ => by simpa using ha τ⟩

/-- The form `f(2τ)` has an integral expansion. -/
theorem oldform_mem_expansionsIn (R : Subring ℂ) : ⇑oldform ∈ ComplementaryLemmas.expansionsIn R := by
  obtain ⟨a, ha⟩ := exists_hasSum_oldform
  exact ⟨fun n => (a n : R), fun τ => by simpa using ha τ⟩

/-- The Atkin–Lehner matrices of level `22` at `2`. -/
theorem exists_of_mem_atkinLehnerMatrices_two {W : GL (Fin 2) ℚ}
    (hW : W ∈ ComplementaryLemmas.atkinLehnerMatrices 22 2) : ∃ x y z w : ℤ,
      2 * x * w - 11 * y * z = 1 ∧
        (W.map (Rat.castHom ℝ)).val = !![2 * (x : ℝ), y; 22 * z, 2 * w] := by
  obtain ⟨hdet, x, y, z, w, h⟩ := hW
  rw [Matrix.GeneralLinearGroup.val_det_apply, h, Matrix.det_fin_two_of] at hdet
  refine ⟨x, y, z, w, ?_, ?_⟩
  · have h1 : (2 * x * w - 11 * y * z : ℚ) = 1 := by
      push_cast at hdet
      linear_combination hdet / 2
    exact_mod_cast h1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

/-- The Atkin–Lehner matrices of level `11` at `11`. -/
theorem exists_of_mem_atkinLehnerMatrices_eleven {W : GL (Fin 2) ℚ}
    (hW : W ∈ ComplementaryLemmas.atkinLehnerMatrices 11 11) : ∃ x y z w : ℤ,
      11 * x * w - y * z = 1 ∧
        (W.map (Rat.castHom ℝ)).val = !![11 * (x : ℝ), y; 11 * z, 11 * w] := by
  obtain ⟨hdet, x, y, z, w, h⟩ := hW
  rw [Matrix.GeneralLinearGroup.val_det_apply, h, Matrix.det_fin_two_of] at hdet
  refine ⟨x, y, z, w, ?_, ?_⟩
  · have h1 : (11 * x * w - y * z : ℚ) = 1 := by
      push_cast at hdet
      linear_combination hdet / 11
    exact_mod_cast h1
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [h]

/-- **Real example.** The form `f` of level `11` gives a regular differential on the model of
`X₀(11)` over `ℤ`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem form_mem_regularForms : toGammaH 11 ⊤ form ∈ ComplementaryLemmas.regularForms 11 11 ⊤ := by
  refine ⟨form_mem_expansionsIn _, fun W hW => ?_⟩
  obtain ⟨x, y, z, w, h, hW'⟩ := exists_of_mem_atkinLehnerMatrices_eleven hW
  rw [coe_toGammaH, form_slash_eleven h hW']
  exact neg_mem (form_mem_expansionsIn _)

/-- The regular differentials on the model of `X₀(11)` over `ℤ` are the integral multiples of
the one given by `f`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem exists_eq_zsmul_form (g : ComplementaryLemmas.regularCuspForms 11 11 ⊤) :
    ∃ n : ℤ, g = n • (⟨⟨_, form_mem_regularForms⟩, isCuspForm_toGammaH 11 ⊤ form⟩ :
      ComplementaryLemmas.regularCuspForms 11 11 ⊤) := by
  obtain ⟨a, ha⟩ := g.1.2.1
  obtain ⟨g', hg'⟩ := g.2
  have hle : (Gamma0 11 : Subgroup (GL (Fin 2) ℝ)) ≤ GammaH 11 ⊤ :=
    Subgroup.map_mono fun γ hγ => ⟨⟨γ, hγ⟩, Subgroup.mem_comap.2 (Subgroup.mem_top _), rfl⟩
  obtain ⟨c, hc⟩ := exists_eq_smul form_ne_zero (restrict hle g')
  have hg (τ : UpperHalfPlane) : (g.1 : ModularForm (GammaH 11 ⊤) 2) τ = c * form τ :=
    (DFunLike.congr_fun hg' τ).symm.trans (DFunLike.congr_fun hc τ)
  have h1 := coeff_one_of_hasSum (c := c) (a := fun n => a n) fun τ => by
    rw [← hg]
    exact ha τ
  have h2 : c ∈ (⊥ : Subring ℂ) := by
    rw [← h1]
    exact (Subring.closure_le.2 (by simp [one_mem])) (a 1).2
  obtain ⟨n, hn⟩ := Subring.mem_bot.1 h2
  refine ⟨n, Subtype.ext (Subtype.ext (DFunLike.ext _ _ fun τ => ?_))⟩
  refine (hg τ).trans ?_
  rw [← hn]
  simp [coe_toGammaH]

/-- The form `f(2τ)` of level `22` has an integral `q`-expansion, but the Atkin–Lehner matrices at
`2` carry it to `f/2`: it does not give a regular differential on the model over `ℤ[1/11]`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem oldform_notMem_regularForms :
    toGammaH 22 ⊤ oldform ∉ ComplementaryLemmas.regularForms 22 2 ⊤ := fun h => by
  have hdet : (!![12, 1; 22, 2] : Matrix (Fin 2) (Fin 2) ℚ).det ≠ 0 := by
    norm_num [Matrix.det_fin_two_of]
  have hW : Matrix.GeneralLinearGroup.mkOfDetNeZero !![12, 1; 22, 2] hdet ∈
      ComplementaryLemmas.atkinLehnerMatrices 22 2 := by
    refine ⟨?_, 6, 1, 1, 1, ?_⟩
    · rw [Matrix.GeneralLinearGroup.val_det_apply, Matrix.GeneralLinearGroup.val_mkOfDetNeZero,
        Matrix.det_fin_two_of]
      norm_num
    · rw [Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
      norm_num
  obtain ⟨a, ha⟩ := h.2 _ hW
  obtain ⟨x, y, z, w, h1, hW'⟩ := exists_of_mem_atkinLehnerMatrices_two hW
  have h2 := coeff_one_of_hasSum (c := (2 : ℂ)⁻¹) (a := fun n => a n) fun τ => by
    have h3 := ha τ
    rwa [coe_toGammaH, oldform_slash_two h1 hW'] at h3
  exact half_notMem_closure (h2 ▸ (a 1).2)

/-- The form `2 f(2τ)` gives a regular differential on the model of `X₀(22)` over `ℤ[1/11]`.
Catalogue: nt-con-regular-model-x-of-the-modular-curve-over-z-n-m-and-the-shea. -/
theorem two_nsmul_oldform_mem_regularForms :
    2 • toGammaH 22 ⊤ oldform ∈ ComplementaryLemmas.regularForms 22 2 ⊤ := by
  have h2 : ⇑(2 • toGammaH 22 ⊤ oldform) = (2 : ℂ) • ⇑oldform := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    rfl
  refine ⟨?_, fun W hW => ?_⟩
  · rw [h2, ofNat_smul_eq_nsmul]
    exact nsmul_mem (oldform_mem_expansionsIn _) 2
  · obtain ⟨x, y, z, w, h, hW'⟩ := exists_of_mem_atkinLehnerMatrices_two hW
    rw [h2, ModularForm.smul_slash, map_ofNat, oldform_slash_two h hW',
      smul_inv_smul₀ two_ne_zero]
    exact form_mem_expansionsIn _

end RegularEleven

section SturmLattice

open UpperHalfPlane Filter Asymptotics
open scoped Topology ModularForm Real

/-- A form whose `q`-expansion (width `1`) vanishes below degree `m` is `O(‖q‖ᵐ)` at `∞`. -/
theorem isBigO_of_coeff_eq_zero {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (f : ModularForm Γ k) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (m : ℕ)
    (hm : ∀ n < m, (qExpansion 1 f).coeff n = 0) :
    (f : ℍ → ℂ) =O[atImInfty] fun τ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m := by
  have : Fact (IsCusp OnePoint.infty Γ) := ⟨Γ.isCusp_of_mem_strictPeriods one_pos h1⟩
  have hp : HasFPowerSeriesAt (cuspFunction 1 f) (qExpansionFormalMultilinearSeries 1 f) 0 :=
    (hasFPowerSeries_cuspFunction f one_pos
      (ModularFormClass.analyticAt_cuspFunction_zero f one_pos h1)
      (fun τ => by simpa [smul_eq_mul] using
        ModularForm.hasSum_qExpansion (f := f) one_pos h1 τ)).hasFPowerSeriesAt
  have hO := hp.isBigO_sub_partialSum_pow m
  have hps : ∀ y, (qExpansionFormalMultilinearSeries 1 f).partialSum m y = 0 := fun y =>
    Finset.sum_eq_zero fun i hi => by
      rw [FormalMultilinearSeries.apply_eq_pow_smul_coeff,
        qExpansionFormalMultilinearSeries_coeff, hm i (Finset.mem_range.1 hi), smul_zero]
  simp only [hps, sub_zero, zero_add] at hO
  refine (hO.comp_tendsto (qParam_tendsto_atImInfty one_pos)).congr_left fun τ => ?_
  exact SlashInvariantFormClass.eq_cuspFunction f τ h1 one_ne_zero

/-- Conversely, a form that is `O(‖q‖ᵐ)` at `∞` has `q`-expansion vanishing below degree `m`: the
coefficient `aₙ` is `∫₀¹ q⁻ⁿ f(u + it) du`, of size `O(e^{-2π(m-n)t})` for every large `t`. -/
theorem coeff_eq_zero_of_isBigO {Γ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (F : ModularForm Γ k) (h1 : (1 : ℝ) ∈ Γ.strictPeriods) (m : ℕ)
    (hF : (F : ℍ → ℂ) =O[atImInfty] fun τ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m)
    (n : ℕ) (hn : n < m) : (qExpansion 1 F).coeff n = 0 := by
  obtain ⟨C, hC, hb⟩ := hF.exists_pos
  obtain ⟨A, hA⟩ := (atImInfty_mem _).1 hb.bound
  have key : ∀ t : ℝ, max A 1 ≤ t → ‖(qExpansion 1 F).coeff n‖ ≤ C * Real.exp (-2 * π * t) := by
    intro t ht
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right A 1).trans ht)
    rw [ModularFormClass.qExpansion_coeff_eq_intervalIntegral F one_pos h1 n ht0,
      Complex.ofReal_one, div_one, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C * Real.exp (-2 * π * t)) fun u _ => ?_).trans (by simp)
    set τ : ℍ := ⟨u + t * Complex.I, by simpa using ht0⟩
    have hτ : (τ : ℂ) = u + t * Complex.I := rfl
    have hq : ‖Function.Periodic.qParam 1 (u + t * Complex.I)‖ = Real.exp (-2 * π * t) := by
      rw [Function.Periodic.norm_qParam]; simp
    have hFb := hA τ (by
      change A ≤ (u + t * Complex.I).im
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, Complex.I_re, mul_zero, zero_add, mul_one]
      simpa using (le_max_left A 1).trans ht)
    simp only [Set.mem_ofPred_eq, norm_pow, norm_norm, hτ, hq] at hFb
    set r := Real.exp (-2 * π * t)
    have r0 : 0 < r := Real.exp_pos _
    have r1 : r ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])
    rw [norm_mul, norm_div, norm_one, norm_pow, hq]
    calc 1 / r ^ n * ‖F τ‖ ≤ 1 / r ^ n * (C * r ^ m) := by gcongr
      _ = C * r ^ (m - n) := by
        rw [← Nat.sub_add_cancel hn.le, pow_add]; field_simp; simp
      _ ≤ C * r := by
        gcongr
        exact pow_le_of_le_one r0.le r1 (by omega)
  have hlim : Tendsto (fun t : ℝ => C * Real.exp (-2 * π * t)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith [Real.pi_pos] : -2 * π < 0))).const_mul C
  exact norm_le_zero_iff.1 (ge_of_tendsto hlim (eventually_atTop.2 ⟨max A 1, key⟩))

/-- The norm to `SL(2, ℤ)` of `f` is `O(‖q‖ᵐ)` at `∞` when `f` is: one factor is `f`, the others
are bounded there. -/
theorem norm_isBigO {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.IsArithmetic] {k : ℤ}
    (f : ModularForm Γ k) (m : ℕ)
    (hf : (f : ℍ → ℂ) =O[atImInfty] fun τ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m) :
    (ModularForm.norm 𝒮ℒ f : ℍ → ℂ) =O[atImInfty]
      fun τ => ‖Function.Periodic.qParam 1 (τ : ℂ)‖ ^ m := by
  classical
  let := Fintype.ofFinite (𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ)
  have hSL : IsCusp OnePoint.infty 𝒮ℒ :=
    Subgroup.isCusp_of_mem_strictPeriods one_pos one_mem_strictPeriods_SL
  have hb : ∀ q : 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ,
      UpperHalfPlane.IsBoundedAtImInfty (SlashInvariantForm.quotientFunc f q) := by
    refine Quotient.ind fun ⟨r, hr⟩ => ?_
    have hc : IsCusp OnePoint.infty (ConjAct.toConjAct r⁻¹⁻¹ • Γ) := by
      simpa using hSL.of_isFiniteRelIndex_conj (𝒢 := Γ) hr
    exact OnePoint.isBoundedAt_infty_iff.mp ((ModularForm.translate f r⁻¹).bdd_at_cusps' hc)
  have h1 : SlashInvariantForm.quotientFunc f (⟦1⟧ : 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ) = ⇑f := by
    simp
  have hN : ⇑(ModularForm.norm 𝒮ℒ f) =
      ∏ q : 𝒮ℒ ⧸ Γ.subgroupOf 𝒮ℒ, SlashInvariantForm.quotientFunc f q := rfl
  rw [hN, ← Finset.mul_prod_erase Finset.univ (SlashInvariantForm.quotientFunc f)
    (Finset.mem_univ ⟦1⟧), h1]
  have := hf.mul (Filter.BoundedAtFilter.prod (Finset.univ.erase ⟦1⟧) fun q _ => hb q)
  simp only [Pi.one_apply, mul_one] at this
  refine this.congr_left fun τ => ?_
  simp only [Pi.mul_apply, Finset.prod_apply]
  convert rfl

/-- **Sturm bound.** For `Γ ≤ SL(2, ℤ)` of finite index `d` with `1` a strict period, a form of
weight `k` whose `q`-expansion coefficients `a₀, …, a_K` vanish, `K = ⌊kd/12⌋`, is zero: its norm to
`SL(2, ℤ)` has weight `kd` and vanishes to order `> K`, so is zero by the level-one bound. -/
theorem eq_zero_of_coeff_eq_zero (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex]
    (h1 : (1 : ℝ) ∈ (Γ : Subgroup (GL (Fin 2) ℝ)).strictPeriods) {k : ℤ} (f : ModularForm Γ k)
    (hf : ∀ n ≤ (k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat / 12,
      (qExpansion 1 f).coeff n = 0) : f = 0 := by
  set K := (k * Nat.card (𝒮ℒ ⧸ (Γ : Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat / 12
  have hO := norm_isBigO f (K + 1)
    (isBigO_of_coeff_eq_zero f h1 (K + 1) fun n hn => hf n (Nat.lt_succ_iff.1 hn))
  have hF : ModularForm.norm 𝒮ℒ f = 0 := by
    refine ModularForm.sturm_bound_levelOne ?_
    refine lt_of_lt_of_le (by exact_mod_cast Nat.lt_succ_self K) (PowerSeries.nat_le_order _ _ ?_)
    exact fun n hn => coeff_eq_zero_of_isBigO _ one_mem_strictPeriods_SL _ hO n hn
  exact DFunLike.coe_injective ((ModularForm.norm_eq_zero_iff 𝒮ℒ f).1 hF)

/-- `T = (1 1; 0 1) ∈ Γ_H(N)`. -/
theorem T_mem_gammaH (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    ModularGroup.T ∈ GammaH N H := by
  refine ⟨⟨ModularGroup.T, by
    rw [Gamma0_mem]
    simp only [ModularGroup.T, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, Int.cast_zero]⟩,
    ?_, rfl⟩
  rw [SetLike.mem_coe, Subgroup.mem_comap]
  convert H.one_mem
  exact Units.ext (by
    simp only [Gamma0Map, Fin.isValue, ModularGroup.T, MonoidHom.coe_toHomUnits,
      MonoidHom.coe_mk, OneHom.coe_mk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one, Units.val_one])

/-- `1` is a strict period of `Γ_H(N)`. -/
theorem one_mem_strictPeriods_gammaH (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    (1 : ℝ) ∈ ((GammaH N H : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.strictPeriods_eq_zmultiples_one_of_T_mem (T_mem_gammaH N H)]
  exact AddSubgroup.mem_zmultiples 1

/-- An integral form has integral `q`-expansion coefficients. -/
theorem exists_coeff (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ)
    (f : ModularForm.integralForms N H) (i : ℕ) :
    ∃ z : ℤ, (qExpansion 1 (f : ModularForm (GammaH N H) 2)).coeff i = z := by
  obtain ⟨P, hP⟩ := f.2
  have hP' : PowerSeries.map (Int.castRingHom ℂ) P =
      qExpansion 1 (f : ModularForm (GammaH N H) 2) := hP
  exact ⟨P.coeff i, by rw [← hP', PowerSeries.coeff_map, eq_intCast]⟩

/-- The `q`-expansion coefficients `a₀, …, a_K` of an integral form, in `ℤ`. -/
noncomputable def intCoeffs (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (K : ℕ) :
    ModularForm.integralForms N H →+ (Fin K → ℤ) where
  toFun f i := Classical.choose (exists_coeff N H f i)
  map_zero' := funext fun i => Int.cast_injective (α := ℂ) (by
    rw [← Classical.choose_spec (exists_coeff N H 0 i)]
    simp [UpperHalfPlane.qExpansion_zero])
  map_add' f g := funext fun i => Int.cast_injective (α := ℂ) (by
    have h1 := one_mem_strictPeriods_gammaH N H
    simp only [Pi.add_apply]
    push_cast
    rw [← Classical.choose_spec (exists_coeff N H f i),
      ← Classical.choose_spec (exists_coeff N H g i),
      ← Classical.choose_spec (exists_coeff N H (f + g) i), AddMemClass.coe_add,
      FunLike.coe_add, ModularForm.qExpansion_add one_pos h1, map_add])

/-- `intCoeffs` are the `q`-expansion coefficients. -/
theorem intCoeffs_spec (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) (K : ℕ)
    (f : ModularForm.integralForms N H) (i : Fin K) :
    ((intCoeffs N H K f i : ℤ) : ℂ) = (qExpansion 1 (f : ModularForm (GammaH N H) 2)).coeff i :=
  (Classical.choose_spec (exists_coeff N H f i)).symm

/-- The Sturm bound `K + 1` of weight `2` on `Γ_H(N)`, `K = ⌊2[SL(2, ℤ) : Γ_H(N)]/12⌋`. -/
noncomputable def sturmBound (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) : ℕ :=
  ((2 : ℤ) * Nat.card (𝒮ℒ ⧸ ((GammaH N H : Subgroup SL(2, ℤ)) :
    Subgroup (GL (Fin 2) ℝ)).subgroupOf 𝒮ℒ)).toNat / 12 + 1

/-- An integral form is determined by `a₀, …, a_K`, `K + 1 = sturmBound`. -/
theorem intCoeffs_injective (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    Function.Injective (intCoeffs N H (sturmBound N H)) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf => Subtype.ext ?_
  refine eq_zero_of_coeff_eq_zero (GammaH N H) (one_mem_strictPeriods_gammaH N H) _
    fun n hn => ?_
  have := intCoeffs_spec N H (sturmBound N H) f ⟨n, Nat.lt_succ_of_le hn⟩
  rw [hf] at this
  simpa using this.symm

/-- `M₂(Γ_H(N), ℤ)` is a finitely generated `ℤ`-module (by the Sturm bound). -/
instance finite_integralForms_gammaH (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    Module.Finite ℤ (ModularForm.integralForms N H) :=
  Module.Finite.of_injective (intCoeffs N H (sturmBound N H)).toIntLinearMap
    (intCoeffs_injective N H)

/-- `S₂(Γ_H(N), ℤ)` is a finitely generated `ℤ`-module. -/
instance finite_integralCuspForms (N : ℕ) [NeZero N] (H : Subgroup (ZMod N)ˣ) :
    Module.Finite ℤ (ModularForm.integralCuspForms N H) :=
  Module.Finite.of_injective (ModularForm.integralCuspForms N H).subtype.toIntLinearMap
    Subtype.val_injective

end SturmLattice

end SelfDualSanity
