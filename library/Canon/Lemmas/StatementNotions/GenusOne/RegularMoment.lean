/-
The fibre of the quotient by the moment ideal at a regular point of the torus.
-/
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.StatementNotions.GenusOne.BlockCount
import Canon.Lemmas.StatementNotions.GenusOne.HighestVector
import Canon.Lemmas.StatementNotions.GenusOne.MomentFibre
import Canon.Lemmas.StatementNotions.GenusOne.PointStabiliser
import Canon.Lemmas.StatementNotions.GenusOne.RegularCocentre

/-!
# The fibre of the quotient by the moment ideal at a regular point

Over a regular point of the torus the blocks of the quantum group are matrix algebras, one for each
`l`-th root of the point.  So the twisted cocentre of the fibre has at most the dimension of the
space of functions on the blocks that the twist fixes.

* `StatementNotions.GenusOne.HalfRMatrix.IsRMatrix.finrank_fibre_le_of_regular`
-/

open ChainFactorization Module QuantumGroup StatementNotions.SmallHopf TensorProduct
open FurtherNotions.QuantumGroup.ReductiveDatum

noncomputable section

namespace StatementNotions.GenusOne

/-- **The fibre of an algebra at a point**, with a semilinear endomorphism. -/
private theorem exists_fibre {k S F : Type*} [Field k] [CommRing S] [Algebra k S] [Ring F]
    [Algebra S F] [Algebra k F] [IsScalarTower k S F] (χ : S →ₐ[k] k) {θ : F →+* F} {ψ : S → S}
    (hθ : ∀ s, θ (algebraMap S F s) = algebraMap S F (ψ s)) (hψ : ∀ s, χ (ψ s) = χ s) :
    ∃ (I : Ideal F) (_ : I.IsTwoSided) (θ₀ : F ⧸ I →ₐ[k] F ⧸ I),
      (∀ f, f ∈ I ↔ f ∈ RingHom.ker χ • (⊤ : Submodule S F)) ∧
      (∀ s, Ideal.Quotient.mk I (algebraMap S F s) = algebraMap k _ (χ s)) ∧
      (∀ f, θ₀ (Ideal.Quotient.mk I f) = Ideal.Quotient.mk I (θ f)) := by
  let N := RingHom.ker χ • (⊤ : Submodule S F)
  have hl (a f : F) (hf : f ∈ N) : a * f ∈ N := by
    induction hf using Submodule.smul_induction_on' with
    | smul s hs f _ => exact mul_smul_comm s a f ▸ Submodule.smul_mem_smul hs trivial
    | add f _ f' _ h h' => exact mul_add a f f' ▸ add_mem h h'
  have hr (a f : F) (hf : f ∈ N) : f * a ∈ N := by
    induction hf using Submodule.smul_induction_on' with
    | smul s hs f _ => exact smul_mul_assoc s f a ▸ Submodule.smul_mem_smul hs trivial
    | add f _ f' _ h h' => exact add_mul f f' a ▸ add_mem h h'
  let I : Ideal F := { N.toAddSubmonoid with smul_mem' := fun a f hf => hl a f hf }
  have hI : I.IsTwoSided := ⟨fun a hf => hr a _ hf⟩
  have h1 (s : S) : Ideal.Quotient.mk I (algebraMap S F s) = algebraMap k _ (χ s) := by
    have h : algebraMap S F s - algebraMap k F (χ s) ∈ N := by
      rw [IsScalarTower.algebraMap_apply k S F, ← map_sub, Algebra.algebraMap_eq_smul_one]
      refine Submodule.smul_mem_smul ?_ trivial
      rw [RingHom.mem_ker, map_sub, AlgHom.commutes]
      exact sub_self _
    exact (Ideal.Quotient.eq (I := I)).2 h
  have h2 (f : F) (hf : f ∈ N) : Ideal.Quotient.mk I (θ f) = 0 := by
    induction hf using Submodule.smul_induction_on' with
    | smul s hs f _ =>
      rw [Algebra.smul_def, map_mul, hθ, map_mul, h1, hψ, RingHom.mem_ker.1 hs, map_zero, zero_mul]
    | add f _ f' _ h h' => rw [map_add, map_add, h, h', add_zero]
  exact ⟨I, hI, { Ideal.Quotient.lift I ((Ideal.Quotient.mk I).comp θ) h2 with
    commutes' := fun a => by
      change Ideal.Quotient.mk I (θ (algebraMap k F a)) = _
      rw [IsScalarTower.algebraMap_apply k S F, hθ, h1, hψ, AlgHom.commutes]
      rfl }, fun _ => Iff.rfl, h1, fun _ => rfl⟩

/-- The stabiliser of a regular point of the torus of a group with simply connected derived group. -/
theorem pointStabiliser_eq_bot {I : Type*} [Fintype I] [DecidableEq I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ}
    (hG : ∀ ν : I → ℤ, ∃ x, ∀ i, G.coroot i x = ν i) {s : Multiplicative Λ →* ℂˣ}
    (hs : ∀ i, s (.ofAdd ((rootDatum G).root i)) ≠ 1) :
    pointStabiliser (Subgroup.closure (Set.range (rootDatum G).reflection)) s = ⊥ := by
  have h : {β | s (.ofAdd ((rootDatum G).root β)) = 1} = ∅ := Set.eq_empty_of_forall_notMem hs
  rw [pointStabiliser_eq_pointWeylGroup hG, pointWeylGroup, h, Set.image_empty,
    Subgroup.closure_empty]

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {l : ℕ} {w : List I}

/-- **The fibre of the quotient by a left ideal at a regular point of the torus**, up to the rank:
its dimension is at most the number of the blocks that the twist fixes. -/
theorem HalfRMatrix.IsRMatrix.finrank_fibre_le_of_regular (hP : P.IsRMatrix) (hl : 1 < l)
    (hodd : Odd l) (hd : ∀ i, l.Coprime (G.cartan.d i)) (hq : IsPrimitiveRoot (q : ℂ) l)
    (hg : Uq.IsGoodValue G.cartan q) (hw : G.cartan.IsLongestWord w) {Z : Type*} [CommRing Z]
    [Algebra ℂ Z] [Algebra Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ G.weightDatum q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p =>
        Uq.latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw (l • p)))
    -- the point
    {R S : Type} [CommRing R] [Algebra ℂ R] [Algebra Z R] [IsScalarTower ℂ Z R] [CommRing S]
    [Algebra ℂ S] [Algebra R S] [IsScalarTower ℂ R S] {ε : S →ₐ[ℂ] ℂ}
    (hE : ∀ z r, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.ofRootLattice _
        (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ l →
      ε (algebraMap R S (algebraMap Z R z)) = 0)
    (hF : ∀ z r, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.ofRootLattice _
        (Uq.deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ l →
      ε (algebraMap R S (algebraMap Z R z)) = 0)
    {t : Multiplicative Λ →* ℂˣ}
    (ht : ∀ z x, algebraMap Z (Uq.latticeSpecialization ℂ G.weightDatum q) z =
      Uq.latticeSpecialization.K ℂ _ q (l • x) →
      ε (algebraMap R S (algebraMap Z R z)) = t (.ofAdd x))
    -- the blocks
    (hG : ∀ ν : I → ℤ, ∃ x, ∀ i, G.coroot i x = ν i)
    [Finite (Subgroup.closure (Set.range (rootDatum G).reflection))] {m : ℕ} (hm : m ≠ 0)
    {s : Multiplicative Λ →* ℂˣ} (hs : s * t ^ 2 = 1)
    (hreg : ∀ i, s (.ofAdd ((rootDatum G).root i)) ≠ 1) {ι : Type*} [Finite ι] [DecidableEq ι]
    {c : ι → Multiplicative Λ →* ℂˣ} (hc : ∀ i, c i ^ l = s)
    (hinj : ∀ i j, ∀ w ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
      movePoint w (c i) = c j → i = j)
    (hsurj : ∀ d, d ^ l = s → ∃ i, ∃ w ∈ Subgroup.closure (Set.range (rootDatum G).reflection),
      movePoint w (c i) = d)
    {κ : stableGerms (Subgroup.closure (Set.range (rootDatum G).reflection)) s →+* R} {μ : Λ →+ ℤ}
    {h : torusInvariants ℂ (Subgroup.closure (Set.range (rootDatum G).reflection)) →ₐ[ℂ]
      Uq.latticeSpecialization ℂ G.weightDatum q}
    (hh : ∀ V, h ⟨repCharacter V, repCharacter_mem_torusInvariants V⟩ =
      entriesOf (P.matrix V) (quantumTrace μ V))
    {γ : (∀ i, stableGerms (Subgroup.closure (Set.range (rootDatum G).reflection)) (c i)) →+*
      Subring.center (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q)}
    (hγκ : ∀ y, (γ fun i => Subalgebra.inclusion (stableGerms_le _ (hc i)) y :
      R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) = κ y ⊗ₜ 1)
    (hγh : ∀ f, (γ fun i => expandInvariants _ (c i) m f :
      R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) = 1 ⊗ₜ h f)
    -- the twist
    {ψ : S → S} (hψ : ∀ a, ε (ψ a) = ε a)
    {θ : S ⊗[R] (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) →+*
      S ⊗[R] (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q)}
    (hθψ : ∀ a, θ (a ⊗ₜ 1) = ψ a ⊗ₜ 1) {π : ι → ι}
    (hπ : ∀ i, θ (1 ⊗ₜ (γ (Pi.single i 1) : R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q)) =
      1 ⊗ₜ (γ (Pi.single (π i) 1) : R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q))
    -- the algebra that becomes split
    {B A : Type*} [CommRing B] [Algebra ℂ B] [Algebra B S] [IsScalarTower ℂ B S] [Ring A]
    [Algebra ℂ A] [Algebra B A] [IsScalarTower ℂ B A] {n : ℕ}
    {e : A →ₐ[B] End S (Fin n → S)} (he : IsBaseChange S e.toLinearMap) (J : Ideal A)
    {p : Dual S (Fin n → S)}
    {f : S ⊗[R] (R ⊗[Z] Uq.latticeSpecialization ℂ G.weightDatum q) →ₐ[S] End S (Fin n → S)}
    (hf : Function.Surjective fun a => p ∘ₗ f a)
    (hθ : ∀ a ∈ twistedCommutators S θ, p ∘ₗ f a ∈ dualSpan e J) :
    finrank ℂ ((A ⧸ J) ⧸ ((RingHom.ker ε).comap (algebraMap B S) • ⊤ : Submodule B (A ⧸ J))) ≤
      n * Nat.card {i // π i = i} := by
  let U := Uq.latticeSpecialization ℂ G.weightDatum q
  let F := S ⊗[R] (R ⊗[Z] U)
  have hR := injective_rootSum_weightDatum G
  obtain ⟨K, _, θ₀, hK, hKS, hθ₀⟩ := exists_fibre (F := F) ε hθψ hψ
  -- the quantum group maps onto the fibre
  let j₁ : U →ₐ[ℂ] R ⊗[Z] U := Algebra.TensorProduct.includeRight.restrictScalars ℂ
  let j₂ : R ⊗[Z] U →ₐ[ℂ] F := Algebra.TensorProduct.includeRight.restrictScalars ℂ
  let j : U →ₐ[ℂ] F ⧸ K := (Ideal.Quotient.mkₐ ℂ K).comp (j₂.comp j₁)
  have hjZ z : j (algebraMap Z U z) =
      algebraMap ℂ _ (ε (algebraMap R S (algebraMap Z R z))) := by
    rw [← hKS]
    refine congrArg (Ideal.Quotient.mk K) ?_
    exact (congrArg (1 ⊗ₜ[R] ·) (Algebra.TensorProduct.tmul_one_eq_one_tmul z).symm).trans
      (Algebra.TensorProduct.tmul_one_eq_one_tmul (algebraMap Z R z)).symm
  have hj : Function.Surjective j := by
    have h1 (s : S) (r : R) (u : U) :
        Ideal.Quotient.mk K (s ⊗ₜ (r ⊗ₜ u)) = j (ε (r • s) • u) := by
      rw [map_smul, Algebra.smul_def, ← hKS]
      refine (congrArg (Ideal.Quotient.mk K) ?_).trans (map_mul _ _ _)
      change _ = ((r • s) ⊗ₜ 1) * (1 ⊗ₜ (1 ⊗ₜ u))
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    refine (AlgHom.range_eq_top j).1 ((Algebra.eq_top_iff (A := F ⧸ K)).2 fun x => ?_)
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    induction x using TensorProduct.induction_on with
    | zero => exact (map_zero (Ideal.Quotient.mk K)).symm ▸ zero_mem _
    | add x y hx hy => exact (map_add (Ideal.Quotient.mk K) x y).symm ▸ add_mem hx hy
    | tmul s a =>
      induction a with
      | zero => rw [tmul_zero, map_zero]; exact zero_mem _
      | add a b ha hb => rw [tmul_add, map_add]; exact add_mem ha hb
      | tmul r u => exact ⟨_, (h1 s r u).symm⟩
  have hjp p : ∃ c : ℂ, j (Uq.latticeSpecialization.monomial G.weightDatum G.isFiniteType hg hw
      (l • p)) = algebraMap ℂ _ c := by
    obtain ⟨z, hz⟩ := (hZ' _).2 (Submodule.subset_span ⟨p, rfl⟩)
    exact ⟨_, hz ▸ hjZ z⟩
  obtain ⟨hfin, hrank⟩ := finrank_le_of_monomial G.isFiniteType hl hodd hd hq hg hw j hR hj hjp
  have := Fintype.ofFinite ι
  have hst := pointStabiliser_eq_bot hG hreg
  refine (finrank_fibre_quotient_le he J hf hθ ε Ideal.Quotient.mk_surjective hKS
    (fun f h => (hK f).1 (Ideal.Quotient.eq_zero_iff_mem.1 h)) hθ₀).trans ?_
  have : Nontrivial S := ε.toRingHom.domain_nontrivial
  rw [finrank_fin_fun]
  let η : (∀ i, stableGerms (Subgroup.closure (Set.range (rootDatum G).reflection)) (c i)) →+*
      F ⧸ K := (Ideal.Quotient.mk K).comp (j₂.toRingHom.comp ((Subring.subtype _).comp γ))
  refine Nat.mul_le_mul_left n (finrank_twistedCocentre_le_of_regular G.isFiniteType hl hodd hd hq
    hw (j := j) hrank (fun r => ?_) (fun r => ?_) (t := t) (fun x => ?_) (fun r h => ?_) ?_
    (e := fun i => η (Pi.single i 1)) (fun i a => ?_) (fun i h => ?_) ?_ (fun i i' h => ?_) θ₀
    fun i => ?_)
  · obtain ⟨z, hz⟩ := (hZ' (Uq.latticeSpecialization.ofRootLattice _
      (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ l)).2
        (Submodule.subset_span ⟨(0, 0, Pi.single r 1), by
          rw [← map_pow, ← Uq.specMonomial_single_pos G.isFiniteType hg hw,
            Uq.latticeSpecialization.ofRootLattice_specMonomial]
          simp [← Pi.single_smul]⟩)
    exact hz ▸ (hjZ z).trans (by rw [hE z r hz, map_zero])
  · obtain ⟨z, hz⟩ := (hZ' (Uq.latticeSpecialization.ofRootLattice _
      (Uq.deConciniKacSpecialization.negRootVector ℂ G.cartan q w r) ^ l)).2 (by
        obtain ⟨c, -, hc⟩ := Uq.exists_negRootVector_eq_smul (k := ℂ) G.isFiniteType hg w r
        rw [← map_pow, hc, smul_pow, map_smul]
        refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(Pi.single r 1, 0, 0), ?_⟩)
        rw [← Uq.specMonomial_single_neg G.isFiniteType hg hw,
          Uq.latticeSpecialization.ofRootLattice_specMonomial]
        simp [← Pi.single_smul])
    exact hz ▸ (hjZ z).trans (by rw [hF z r hz, map_zero])
  · obtain ⟨z, hz⟩ := (hZ' (Uq.latticeSpecialization.K ℂ G.weightDatum q (l • x))).2
      (Submodule.subset_span ⟨(0, x, 0), by
        rw [← Uq.latticeSpecialization.monomial_torus G.isFiniteType hg hw]
        simp⟩)
    exact hz ▸ (hjZ z).trans (by rw [ht z x hz])
  · have h1 : (rootDatum G).root ⟨_, CartanDatum.coe_wordRoot_mem_roots G.cartan w r⟩ =
        Uq.rootSum G.weightDatum (G.cartan.wordRoot w r) :=
      (Finsupp.sum_fintype (G.cartan.wordRoot w r) (fun i n => n • G.root i)
        fun i => zero_smul ℤ _).symm
    refine hreg ⟨_, CartanDatum.coe_wordRoot_mem_roots G.cartan w r⟩ ?_
    have h2 := DFunLike.congr_fun hs (.ofAdd (Uq.rootSum G.weightDatum (G.cartan.wordRoot w r)))
    rw [h1]
    change _ * t _ ^ 2 = 1 at h2
    rwa [h, mul_one] at h2
  · rw [← Nat.card_eq_fintype_card, card_block (Nat.ne_zero_of_lt hl) hst hc hinj hsurj]
  · obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    refine (map_mul (Ideal.Quotient.mk K) _ _).symm.trans (.trans (congrArg _ ?_) (map_mul _ _ _))
    change 1 ⊗ₜ (γ (Pi.single i 1) : R ⊗[Z] U) * a = a * 1 ⊗ₜ (γ (Pi.single i 1) : R ⊗[Z] U)
    induction a using TensorProduct.induction_on with
    | zero => rw [mul_zero, zero_mul]
    | add a b ha hb => rw [mul_add, add_mul, ha, hb]
    | tmul s a =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
        mul_one, Subring.mem_center_iff.1 (γ (Pi.single i 1)).2 a]
  · exact hP.tmul_single_notMem hl hodd hd hq hg hw hZ hZ' hE ht hm hs hc hinj hsurj hh hγκ hγh i
      ((hK _).1 (Ideal.Quotient.eq_zero_iff_mem.1 h))
  · rw [← map_sum, show ∑ i, Pi.single i (1 : stableGerms _ (c i)) = 1 from
      Finset.univ_sum_single 1, map_one]
  · rw [← map_mul, ← Pi.single_mul_left, Pi.single_eq_of_ne h, mul_zero, Pi.single_zero, map_zero]
  · exact (hθ₀ _).trans (congrArg (Ideal.Quotient.mk K) (hπ i))

end StatementNotions.GenusOne
