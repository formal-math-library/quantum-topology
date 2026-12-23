/-
The relative cohomology of a quotient by a finite group.
-/
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.RelativeCohomology.Basic.Basic
import Canon.Lemmas.RelativeCohomology.EvalChain
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Relative

/-!
# Relative cohomology of a quotient by a finite group

Let a finite group `G` act on a space `Y` which is an open part of a normed space on which the
action is linear, and let `q : Y → X` be its quotient.  For an open subset `A` of `X` and
coefficients in a field of characteristic zero, the cohomology of `(X, A)` is the invariant part
of that of `(Y, q⁻¹ A)`.

## Main results

* `OpenCochains.map_quotient_injective`: the pull-back along `q` is injective.
* `OpenCochains.exists_map_quotient_eq`: an invariant class is a pull-back.
-/

open AlgebraicTopology Set StableMappingClass.Moduli

universe u v w

noncomputable section

namespace OpenCochains

section Evaluation

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {B : Type v} [AddCommGroup B] [Module R B] {S : Set X} {T : Set Y} {k : ℕ}

/-- With coefficients in an injective group, a relative class is determined by its values on the
relative cycles. -/
theorem ext_evalChain (hB : Module.Baer ℤ B) {ξ ξ' : relativeCohomology R X B S k}
    (h : ∀ (z : singularChain X k)
      (hz : singularChainBoundary X k z ∈ singularChainsIn X S (k - 1)),
      relativeCohomology.evalChain R B z hz ξ = relativeCohomology.evalChain R B z hz ξ') :
    ξ = ξ' := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ'
  have hzero : ∀ z ∈ relativeCycles X S k,
      Finsupp.linearCombination ℤ (φ.1 - ψ.1) z = 0 := fun z hz => by
    rw [linearCombination_sub_cochain, sub_eq_zero]
    exact h z hz
  refine (relativeCohomology.mk_eq_mk_iff φ ψ).2 ?_
  cases k with
  | zero => exact eq_zero_of_forall_relativeCycles hzero
  | succ m =>
    obtain ⟨χ, hχ, e⟩ := exists_isVanishingOn_coboundary_eq (R := R) hB hzero
    exact ⟨χ, mem_relativeCochains_iff_forall.2 hχ, e⟩

/-- The image of a relative cycle under a map of pairs is a relative cycle. -/
theorem singularChainBoundary_push_mem {f : C(X, Y)} (hf : MapsTo f S T) {z : singularChain X k}
    (hz : singularChainBoundary X k z ∈ singularChainsIn X S (k - 1)) :
    singularChainBoundary Y k (singularChainPush k f z) ∈ singularChainsIn Y T (k - 1) := by
  rw [singularChainBoundary_singularChainPush]
  exact singularChainPush_mem_singularChainsIn _ f hf hz

/-- The value of a pulled back class on a relative cycle is the value on its image. -/
theorem evalChain_map_eq {f : C(X, Y)} (hf : MapsTo f S T) (ξ : relativeCohomology R Y B T k)
    {z : singularChain X k}
    (hz : singularChainBoundary X k z ∈ singularChainsIn X S (k - 1)) :
    relativeCohomology.evalChain R B z hz (relativeCohomology.map R B k f hf ξ) =
      relativeCohomology.evalChain R B (singularChainPush k f z)
        (singularChainBoundary_push_mem hf hz) ξ := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ ξ
  exact (linearCombination_singularChainPush k f φ.1 z).symm

/-- A relative cocycle vanishes on the sum of a boundary and a chain of the subset. -/
theorem linearCombination_succBoundary_add {φ : singularCochain X B k}
    (hφ : φ ∈ relativeCocycles R X B S k) (r : singularChain X (k + 1)) {u : singularChain X k}
    (hu : u ∈ singularChainsIn X S k) :
    Finsupp.linearCombination ℤ φ (succBoundary X k r + u) = 0 := by
  rw [map_add, linearCombination_eq_zero_of_mem_relativeCochains hφ.1 hu, add_zero]
  refine (linearCombination_singularCoboundary_eq (R := R) k φ r).symm.trans ?_
  rw [(mem_relativeCocycles_iff.1 hφ).2]
  exact (cochainEval R B r).map_zero

end Evaluation

variable {F : Type v} [Field F] [CharZero F] {G : Type*} [Group G] [Fintype G] {Y X : Type u}
  [TopologicalSpace Y] [TopologicalSpace X] [MulAction G Y] [ContinuousConstSMul G Y] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Y → E} {L : G → E →L[ℝ] E} {q : C(Y, X)}
  {A : Set X} {k : ℕ}

/-- **The pull-back along a quotient by a finite group is injective** on relative cohomology with
coefficients in a field of characteristic zero. -/
theorem map_quotient_injective (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) (hopen : IsOpenMap q) (hq : Function.Surjective q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) (hA : IsOpen A) :
    Function.Injective (relativeCohomology.map F F k q (mapsTo_preimage q A)) := by
  refine (injective_iff_map_eq_zero _).2 fun c hc =>
    ext_evalChain (Module.Baer.of_divisible F) fun z hz => ?_
  obtain ⟨N, hN, z', -, hz', r, -, u, hu, h⟩ := exists_relativeCycle_lift hι hL hopen hfib hA
    isOpen_univ (subset_univ A) (fun x _ => hq x)
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz
  have h0 := evalChain_map_eq (mapsTo_preimage q A) c hz'
  rw [hc, map_zero] at h0
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  have h1 := congrArg (Finsupp.linearCombination ℤ φ.1) h
  rw [add_assoc, map_zsmul, map_add, linearCombination_succBoundary_add φ.2 r hu, add_zero] at h1
  rw [map_zero]
  exact (smul_eq_zero.1 (h1.trans h0.symm)).resolve_left hN

/-- **Invariant classes come from the quotient**: a relative class of the preimages, fixed by the
pull-backs along the group, is the pull-back of a class of the quotient. -/
theorem exists_map_quotient_eq (hι : Topology.IsOpenEmbedding ι)
    (hL : ∀ (g : G) y, ι (g • y) = L g (ι y)) (hopen : IsOpenMap q) (hq : Function.Surjective q)
    (hfib : ∀ a b, q a = q b ↔ ∃ g : G, g • a = b) (hA : IsOpen A)
    (hinv : ∀ g : G, MapsTo (translateMap G g) (q ⁻¹' A) (q ⁻¹' A))
    {c : relativeCohomology F Y F (q ⁻¹' A) k}
    (hc : ∀ g : G, relativeCohomology.map F F k (translateMap G g) (hinv g) c = c) :
    ∃ b : relativeCohomology F X F A k,
      relativeCohomology.map F F k q (mapsTo_preimage q A) b = c := by
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  -- the values of the class on the relative cycles pass to their images
  let P := relativeCycles Y (q ⁻¹' A) k
  let g : P × (singularChain X (k + 1) × singularChainsIn X A k) →ₗ[ℤ] singularChain X k :=
    ((singularChainPush k q).comp P.subtype).coprod
      ((succBoundary X k).coprod (singularChainsIn X A k).subtype)
  let f : P × (singularChain X (k + 1) × singularChainsIn X A k) →ₗ[ℤ] F :=
    ((Finsupp.linearCombination ℤ φ.1).comp P.subtype).comp (LinearMap.fst ℤ _ _)
  obtain ⟨e, he⟩ := exists_linearMap_comp_eq_of_ker_le (Module.Baer.of_divisible F) g f (by
    rintro ⟨w, s, v⟩ hwsv
    have h0 : singularChainPush k q w.1 + (succBoundary X k s + v.1) = 0 := hwsv
    obtain ⟨N, hN, b, -, u, hu, hbu⟩ := exists_relativeBoundary_transferSum hι hL hopen hfib hA
      isOpen_univ (subset_univ A) (fun x _ => hq x) (z' := w.1)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) w.2 (c := -s)
      ((mem_singularChainsIn_iff _).2 fun _ _ _ => mem_univ _) (Submodule.neg_mem _ v.2)
      (by rw [map_neg, ← neg_add]; exact eq_neg_of_add_eq_zero_left h0)
    have h1 := congrArg (Finsupp.linearCombination ℤ φ.1) hbu
    rw [linearCombination_succBoundary_add φ.2 b hu, map_zsmul, transferSum_apply, map_sum] at h1
    have h2 : ∀ g : G, Finsupp.linearCombination ℤ φ.1 (singularChainPush k (translateMap G g) w.1)
        = Finsupp.linearCombination ℤ φ.1 w.1 := fun g =>
      (evalChain_map_eq (hinv g) (Submodule.Quotient.mk φ) w.2).symm.trans
        (congrArg (relativeCohomology.evalChain F F w.1 w.2) (hc g))
    simp only [h2, Finset.sum_const, Finset.card_univ] at h1
    exact (smul_eq_zero.1 ((smul_eq_zero.1 h1.symm).resolve_left hN)).resolve_left
      Fintype.card_ne_zero)
  have he' : ∀ (w : P) (s : singularChain X (k + 1)) (v : singularChainsIn X A k),
      e (singularChainPush k q w.1 + (succBoundary X k s + v.1)) =
        Finsupp.linearCombination ℤ φ.1 w.1 := fun w s v => LinearMap.congr_fun he (w, s, v)
  refine ⟨Submodule.Quotient.mk ⟨cochainOfLinearMap e, mem_relativeCocycles_iff.2
    ⟨mem_relativeCochains_iff_forall.2 fun σ hσ => ?_, funext fun τ => ?_⟩⟩,
    ext_evalChain (Module.Baer.of_divisible F) fun z hz => ?_⟩
  · have h : e (Finsupp.single σ 1) = 0 := by
      simpa using he' 0 0 ⟨_, single_mem_singularChainsIn_of_forall_mem σ hσ 1⟩
    exact h
  · have h : e (succBoundary X k (Finsupp.single τ 1)) = 0 := by
      simpa using he' 0 (Finsupp.single τ 1) 0
    exact (singularCoboundary_cochainOfLinearMap_apply e τ).trans h
  · have h : e (singularChainPush k q z) = Finsupp.linearCombination ℤ φ.1 z := by
      simpa using he' ⟨z, hz⟩ 0 0
    exact (evalChain_map_eq _ _ hz).trans ((linearCombination_cochainOfLinearMap e _).trans h)

end OpenCochains
