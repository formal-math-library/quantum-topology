/-
Maps that are isomorphisms in rational homology give isomorphisms in complex cohomology.
-/
import Canon.Lemmas.SingularCohomology.IntegralExtension
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.ComplexDuality
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Product.Evaluation
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.Transfer.Chart

/-!
# Maps that are isomorphisms in rational homology

For the trivial action of the one-element group the transfer statements say that a map is an
isomorphism in rational homology: cycles lift up to non-zero multiples, and a cycle whose image
bounds has a multiple which bounds.  Such a map is bijective in complex cohomology, and the
property passes from open sets to their unions.

## Main results

* `StableMappingClass.Recon.IsRationalIso.bijective_map`.
* `StableMappingClass.Recon.isRationalIso_univ`: the property is local on the target.
-/

open AlgebraicTopology StableMappingClass.Moduli Set

noncomputable section

namespace StableMappingClass.Recon

variable {Y X : Type} [TopologicalSpace Y] [TopologicalSpace X]

/-- The trivial action of the one-element group. -/
@[reducible] def trivialAction (Y : Type) : MulAction PUnit.{1} Y where
  smul _ y := y
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

attribute [local instance] trivialAction

/-- The trivial action is continuous. -/
theorem continuousConstSMul_trivialAction (Y : Type) [TopologicalSpace Y] :
    ContinuousConstSMul PUnit.{1} Y :=
  ⟨fun _ => continuous_id⟩

attribute [local instance] continuousConstSMul_trivialAction

/-- Cycles of `V` lift up to multiples, and cycles whose images bound in `V` have multiples that
bound, in every degree. -/
abbrev IsRationalIso (q : C(Y, X)) (V : Set X) : Prop :=
  IsTransferable PUnit.{1} q V

/-- For the trivial action the sum of translates is the chain itself. -/
theorem transferSum_punit (n : ℕ) (c : singularChain Y n) :
    transferSum PUnit.{1} n c = c := by
  rw [transferSum_apply, Fintype.sum_unique,
    show translateMap PUnit.{1} (default : PUnit.{1}) = ContinuousMap.id Y from rfl,
    singularChainPush]
  have h : singularSimplexMap n (ContinuousMap.id Y) = id :=
    funext fun s => SingularSimplex.ext_toMap fun _ => rfl
  rw [h, Finsupp.lmapDomain_id]
  rfl

/-- The property from its two halves, the second without sums of translates. -/
theorem isRationalIso_of {q : C(Y, X)} {V : Set X} (hl : ∀ k, LiftsCycles q V k)
    (hd : ∀ k, ∀ z' ∈ singularChainsIn Y (q ⁻¹' V) k, singularChainBoundary Y k z' = 0 →
      ∀ c ∈ singularChainsIn X V (k + 1), succBoundary X k c = singularChainPush k q z' →
      ∃ N : ℤ, N ≠ 0 ∧ ∃ b ∈ singularChainsIn Y (q ⁻¹' V) (k + 1),
        succBoundary Y k b = N • z') : IsRationalIso q V := fun k =>
  ⟨hl k, fun z' hz' hdz' c hc hdc => by
    obtain ⟨N, hN, b, hb, hdb⟩ := hd k z' hz' hdz' c hc hdc
    exact ⟨N, hN, b, hb, by rw [transferSum_punit, hdb]⟩⟩

/-- **The property is local on the target.** -/
theorem isRationalIso_univ {q : C(Y, X)} (hq : Function.Surjective q) {𝒰 : Set (Set X)}
    (hopen : ∀ U ∈ 𝒰, IsOpen U) (hcover : ⋃₀ 𝒰 = univ)
    (h : ∀ U ∈ 𝒰, ∀ W ⊆ U, IsOpen W → IsRationalIso q W) : IsRationalIso q univ := by
  have hr : ∀ W : Set X, W ⊆ range q := fun W x _ => hq x
  rw [← hcover]
  refine Set.induction_sUnion_of_inter_mem (P := fun W => IsRationalIso q W)
    (B := {W | IsOpen W ∧ ∃ U ∈ 𝒰, W ⊆ U}) (fun W hW => hW.1)
    (fun W hW W' hW' => ⟨hW.1.inter hW'.1, hW.2.imp fun U hU => ⟨hU.1,
      inter_subset_left.trans hU.2⟩⟩)
    (isTransferable_empty q) (fun W hW => ?_)
    (fun U U' hU hU' hPU hPU' hPI => isTransferable_union (fun _ _ => rfl) hU hU' (hr U) (hr U')
      hPU hPU' hPI)
    (fun S hne hdir hSo hPS k => ⟨LiftsCycles.sUnion hne hdir hSo fun W hW => (hPS W hW k).1,
      DetectsBoundaries.sUnion hne hdir hSo fun W hW => (hPS W hW k).2⟩)
    (fun U hU => ⟨hopen U hU, U, hU, subset_rfl⟩)
  obtain ⟨hWo, U, hU, hWU⟩ := hW
  exact h U hU W hWU hWo

/-- Every chain is carried by the whole space. -/
theorem mem_singularChainsIn_univ {n : ℕ} (c : singularChain X n) :
    c ∈ singularChainsIn X univ n :=
  (mem_singularChainsIn_iff c).2 fun _ _ _ => mem_univ _

/-- **A rational isomorphism is bijective in complex cohomology.** -/
theorem IsRationalIso.bijective_map {q : C(Y, X)} (h : IsRationalIso q univ) (n : ℕ) :
    Function.Bijective (singularCohomologyB.map ℂ ℂ n q) := by
  have hlift : ∀ z : singularChain X n, singularChainBoundary X n z = 0 → ∃ N : ℤ, N ≠ 0 ∧
      ∃ z', singularChainBoundary Y n z' = 0 ∧ ∃ r,
        N • z = singularChainPush n q z' + succBoundary X n r := fun z hz => by
    obtain ⟨N, hN, z', -, hdz', r, -, hr⟩ := (h n).1 z (mem_singularChainsIn_univ z) hz
    exact ⟨N, hN, z', hdz', r, hr⟩
  have hdet : ∀ (z' : singularChain Y n) (c : singularChain X (n + 1)),
      singularChainBoundary Y n z' = 0 → succBoundary X n c = singularChainPush n q z' →
      ∃ N : ℤ, N ≠ 0 ∧ ∃ b, succBoundary Y n b = N • z' := fun z' c hz' hc => by
    obtain ⟨N, hN, b, -, hb⟩ := (h n).2 z' (mem_singularChainsIn_univ z') hz' c
      (mem_singularChainsIn_univ c) hc
    exact ⟨N, hN, b, by rw [hb, transferSum_punit]⟩
  have hval : ∀ {Z : Type} [TopologicalSpace Z] (φ : singularCocyclesB ℂ Z ℂ n)
      (r : singularChain Z (n + 1)),
      Finsupp.linearCombination ℤ φ.1 (succBoundary Z n r) = 0 := fun φ r => by
    refine (linearCombination_singularCoboundary_eq (R := ℂ) n φ.1 r).symm.trans ?_
    rw [LinearMap.mem_ker.1 φ.2]
    exact (evalChainCochain r).map_zero
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun a ha => ?_
    obtain ⟨φ, rfl⟩ := singularCohomologyB.exists_mk_eq a
    rw [singularCohomologyB.map_mk, singularCohomologyB.mk_eq_zero_iff,
      coe_singularCocycleMap] at ha
    refine singularCohomologyB.mk_eq_zero_iff.2
      (mem_singularCoboundariesB_of_forall fun z hz => ?_)
    obtain ⟨N, hN, z', hz', r, hr⟩ := hlift z hz
    have h0 := linearCombination_eq_zero_of_mem_singularCoboundariesB ha hz'
    have h1 := congrArg (Finsupp.linearCombination ℤ φ.1) hr
    rw [map_zsmul, map_add, hval φ r, add_zero, linearCombination_singularChainPush] at h1
    exact (smul_eq_zero.1 (h1.trans h0)).resolve_left hN
  · intro b
    obtain ⟨ψ, rfl⟩ := singularCohomologyB.exists_mk_eq b
    -- the value of `ψ` on a lift, divided by the multiple
    have hcyc : ∀ z : relativeCycles X (∅ : Set X) n, singularChainBoundary X n z.1 = 0 :=
      fun z => eq_zero_of_mem_singularChainsIn_of_disjoint
        (disjoint_bot_left (a := (∅ : Set X))) z.2 z.2
    choose N hN z' hz' r hr using fun z : relativeCycles X (∅ : Set X) n => hlift z.1 (hcyc z)
    have huniq : ∀ (z : relativeCycles X (∅ : Set X) n) (M : ℤ) (w : singularChain Y n)
        (s : singularChain X (n + 1)), singularChainBoundary Y n w = 0 →
        M • z.1 = singularChainPush n q w + succBoundary X n s →
        (M : ℂ) * ((N z : ℂ)⁻¹ * Finsupp.linearCombination ℤ ψ.1 (z' z)) =
          Finsupp.linearCombination ℤ ψ.1 w := fun z M w s hw hs => by
      obtain ⟨L, hL, c, hc⟩ := hdet (M • z' z - N z • w) (N z • s - M • r z)
        (by rw [map_sub, map_zsmul, map_zsmul, hz', hw, smul_zero, smul_zero, sub_zero]) (by
          rw [map_sub, map_sub, map_zsmul, map_zsmul, map_zsmul, map_zsmul,
            eq_sub_of_add_eq' hs.symm, eq_sub_of_add_eq' (hr z).symm]
          module)
      have h1 := hval ψ c
      rw [hc, map_zsmul, map_sub, map_zsmul, map_zsmul] at h1
      have h2 := sub_eq_zero.1 ((smul_eq_zero.1 h1).resolve_left hL)
      rw [zsmul_eq_mul, zsmul_eq_mul] at h2
      rw [mul_left_comm, h2, inv_mul_cancel_left₀ (Int.cast_ne_zero.2 (hN z))]
    let l₀ : relativeCycles X (∅ : Set X) n → ℂ := fun z =>
      (N z : ℂ)⁻¹ * Finsupp.linearCombination ℤ ψ.1 (z' z)
    have hNl : ∀ z, (N z : ℂ) * l₀ z = Finsupp.linearCombination ℤ ψ.1 (z' z) := fun z =>
      mul_inv_cancel_left₀ (Int.cast_ne_zero.2 (hN z)) _
    have hadd : ∀ a c, l₀ (a + c) = l₀ a + l₀ c := fun a c => by
      refine mul_left_cancel₀ (show ((N a : ℂ) * (N c : ℂ)) ≠ 0 from
        mul_ne_zero (Int.cast_ne_zero.2 (hN a)) (Int.cast_ne_zero.2 (hN c))) ?_
      have h1 := huniq (a + c) (N a * N c) (N c • z' a + N a • z' c) (N c • r a + N a • r c)
        (by rw [map_add, map_zsmul, map_zsmul, hz', hz', smul_zero, smul_zero, add_zero]) (by
          rw [Submodule.coe_add, smul_add, map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
            map_zsmul, mul_smul, mul_smul, smul_comm (N a) (N c) a.1, hr a, hr c]
          module)
      rw [map_add, map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, ← hNl a, ← hNl c,
        Int.cast_mul] at h1
      exact h1.trans (by ring)
    let l := (AddMonoidHom.mk' l₀ hadd).toIntLinearMap
    have hS : ∀ z : relativeCycles X (∅ : Set X) n,
        (z : singularChain X n) ∈ singularChainsIn X (∅ : Set X) n → l z = 0 := fun z hz => by
      have h0 : z = 0 := Subtype.ext (eq_zero_of_mem_singularChainsIn_of_disjoint
        (disjoint_bot_left (a := (∅ : Set X))) hz hz)
      rw [h0, map_zero]
    have hB : ∀ (w : singularChain X (n + 1)) (z : relativeCycles X (∅ : Set X) n),
        (z : singularChain X n) = singularChainBoundary X (n + 1) w → l z = 0 := fun w z hw => by
      have h1 := huniq z 1 0 w (map_zero _) (by rw [one_smul, map_zero, zero_add, hw]; rfl)
      rw [Int.cast_one, one_mul, map_zero] at h1
      exact h1
    obtain ⟨φ, hφ, hev⟩ := exists_mem_relativeCocycles_eq_int l hS hB
    refine ⟨Submodule.Quotient.mk ⟨φ, LinearMap.mem_ker.2 (funext fun σ => congrFun hφ.2 σ)⟩, ?_⟩
    refine (singularCohomologyB.map_mk (R := ℂ) (A := ℂ) n q _).trans
      (sub_eq_zero.1 ((Submodule.Quotient.mk_sub _).symm.trans
        (singularCohomologyB.mk_eq_zero_iff.2
          (mem_singularCoboundariesB_of_forall fun w hw => ?_))))
    have hpw : singularChainPush n q w ∈ relativeCycles X (∅ : Set X) n := by
      rw [mem_relativeCycles, singularChainBoundary_singularChainPush, hw, map_zero]
      exact Submodule.zero_mem _
    have h1 := huniq ⟨_, hpw⟩ 1 w 0 hw (by rw [one_smul, map_zero, add_zero])
    rw [Int.cast_one, one_mul] at h1
    change evalChainCochain w (singularCochainMap ℂ ℂ n q φ - ψ.1) = 0
    rw [map_sub, sub_eq_zero]
    refine Eq.trans ?_ h1
    refine Eq.trans ?_ (hev ⟨_, hpw⟩)
    exact (linearCombination_singularChainPush n q φ w).symm

end StableMappingClass.Recon
