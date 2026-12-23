/-
Modules of the small quantum group with enough deformations are projective.
-/
import Canon.Lemmas.QuantumGroup.DCK.CentralFamily
import Canon.Lemmas.QuantumGroup.DCK.GlobalDimension
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.Deformation
import Canon.Lemmas.StatementNotions.AzumayaFibre.Higman
import Canon.Lemmas.StatementNotions.AzumayaFibre.Proofs.SmallCentre
import Canon.Lemmas.StatementNotions.SmallHopf.Torus

/-!
# Higman's element from derivations

At a root of unity `U_q` is a finite module over the polynomial algebra of its central parameters,
which vanish in the small quantum group, and it has finite global dimension.  Hence a module `W` of
the small quantum group with a family of derivations `U_q → End W` dual to the parameters is
projective, and some operator on `W` has average one under a nonzero left integral.

## Main definition

* `StatementNotions.AzumayaFibre.centralParameter`: the central parameters.

## Main results

* `StatementNotions.AzumayaFibre.centralParameter_mem_lCenter`,
  `StatementNotions.AzumayaFibre.specToSmallHopf_centralParameter`: they are in the `ℓ`-centre, and
  they vanish in the small quantum group.
* `StatementNotions.AzumayaFibre.exists_innerAct_eq_one_of_derivations`: the operator.
-/

open CategoryTheory TensorProduct QuantumGroup

noncomputable section

namespace StatementNotions.AzumayaFibre

section Average

variable {k A N M T : Type*} [Field k] [Ring A] [Algebra k A] [AddCommGroup N] [Module k N]
  [AddCommGroup M] [Module k M] [Group T] [Fintype T]

/-- The average of a section under a finite group is a section.  It commutes with the group and
with the elements on which the group acts by scalars. -/
private theorem exists_average (hT : (Fintype.card T : k) ≠ 0) (κ : T →* A)
    {ρ : A →ₐ[k] Module.End k N} {σ : A →ₐ[k] Module.End k M} {f : M →ₗ[k] N}
    (hf : ∀ a x, f (σ a x) = ρ a (f x)) {s : N →ₗ[k] M} (hs : ∀ x, f (s x) = x) :
    ∃ s' : N →ₗ[k] M, (∀ x, f (s' x) = x) ∧
      (∀ g x, s' (ρ (κ g) x) = σ (κ g) (s' x)) ∧ ∀ a, (∀ g, ∃ c : k, κ g * a = c • (a * κ g)) →
        (∀ x, s (ρ a x) = σ a (s x)) → ∀ x, s' (ρ a x) = σ a (s' x) := by
  have hκ (g : T) : κ g⁻¹ * κ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  have hκ' (g : T) : κ g * κ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  refine ⟨(Fintype.card T : k)⁻¹ • ∑ g, σ (κ g⁻¹) ∘ₗ s ∘ₗ ρ (κ g), fun x => ?_, fun h x => ?_,
    fun a ha hsa x => ?_⟩
  · have h (g : T) : f (σ (κ g⁻¹) (s (ρ (κ g) x))) = x := by
      rw [hf, hs, ← Module.End.mul_apply, ← map_mul, hκ, map_one, Module.End.one_apply]
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum,
      h, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul k, smul_smul,
      inv_mul_cancel₀ hT, one_smul]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    refine congrArg _ (Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => ?_)
    rw [Equiv.coe_mulRight, ← Module.End.mul_apply (ρ _), ← map_mul, ← map_mul,
      ← Module.End.mul_apply (σ _), ← map_mul, ← map_mul, mul_inv_rev, mul_inv_cancel_left]
  · simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply, map_smul, map_sum]
    refine congrArg _ (Finset.sum_congr rfl fun g _ => ?_)
    obtain ⟨c, hc⟩ := ha g
    have h1 : c • (κ g⁻¹ * a) = a * κ g⁻¹ := by
      rw [← one_mul (a * κ g⁻¹), ← hκ g, mul_assoc, ← mul_assoc (κ g), hc, smul_mul_assoc,
        mul_assoc a, hκ', mul_one, mul_smul_comm]
    rw [← Module.End.mul_apply (ρ _), ← map_mul, hc, map_smul, LinearMap.smul_apply, map_smul,
      map_smul, map_mul, Module.End.mul_apply, hsa, ← Module.End.mul_apply (σ _), ← map_mul,
      ← LinearMap.smul_apply, ← map_smul, h1, map_mul, Module.End.mul_apply]

end Average

/-- **Sections from derivations**: a module that is killed by a regular sequence of central elements
and has enough derivations is projective among the modules killed by them. -/
private theorem exists_section_of_derivations {k U W M : Type} [Field k] [Ring U] [Algebra k U]
    [AddCommGroup W] [Module k W] [AddCommGroup M] [Module k M] {n : ℕ} {t : Fin n → U}
    (ht : ∀ i x, Commute (t i) x)
    (hreg : ∀ i x, t i * x ∈ Ideal.span (t '' {j | j < i}) → x ∈ Ideal.span (t '' {j | j < i}))
    (hd : ∀ (V : Type) [AddCommGroup V] [Module U V],
      HasProjectiveDimensionLT (ModuleCat.of U V) (n + 1))
    (ψ : U →ₐ[k] Module.End k W) (hψ : ∀ i, ψ (t i) = 0) (δ : Fin n → U →ₗ[k] Module.End k W)
    (hδ : ∀ i x y, δ i (x * y) = δ i x * ψ y + ψ x * δ i y)
    (h : ∀ i j, δ i (t j) = if i = j then 1 else 0) (σ : U →ₐ[k] Module.End k M)
    (hσ : ∀ i, σ (t i) = 0) {f : M →ₗ[k] W} (hf : ∀ a x, f (σ a x) = ψ a (f x))
    (hfs : Function.Surjective f) :
    ∃ s : W →ₗ[k] M, (∀ x, f (s x) = x) ∧ ∀ a x, s (ψ a x) = σ a (s x) := by
  have h1 (i) : δ i 1 = 0 := by simpa using hδ i 1 1
  let D (i : Fin n) : Module U (W × W) :=
    { smul := fun x p => (ψ x p.1 + δ i x p.2, ψ x p.2)
      one_smul := fun p => by
        show (ψ 1 p.1 + δ i 1 p.2, ψ 1 p.2) = p
        simp [h1]
      mul_smul := fun x y p => by
        show (ψ (x * y) p.1 + δ i (x * y) p.2, ψ (x * y) p.2) =
          (ψ x (ψ y p.1 + δ i y p.2) + δ i x (ψ y p.2), ψ x (ψ y p.2))
        simp only [map_mul, hδ, Module.End.mul_apply, LinearMap.add_apply, map_add, Prod.mk.injEq,
          and_true]
        abel
      smul_zero := fun x => by
        show (ψ x 0 + δ i x 0, ψ x 0) = 0
        simp
      smul_add := fun x p r => by
        show (ψ x (p.1 + r.1) + δ i x (p.2 + r.2), ψ x (p.2 + r.2)) =
          (ψ x p.1 + δ i x p.2 + (ψ x r.1 + δ i x r.2), ψ x p.2 + ψ x r.2)
        simp only [map_add, Prod.mk.injEq, and_true]
        abel
      add_smul := fun x y p => by
        show (ψ (x + y) p.1 + δ i (x + y) p.2, ψ (x + y) p.2) =
          (ψ x p.1 + δ i x p.2 + (ψ y p.1 + δ i y p.2), ψ x p.2 + ψ y p.2)
        simp only [map_add, LinearMap.add_apply, Prod.mk.injEq, and_true]
        abel
      zero_smul := fun p => by
        show (ψ 0 p.1 + δ i 0 p.2, ψ 0 p.2) = 0
        simp }
  have hD (i) (x : U) (p : W × W) :
      letI := D i
      x • p = (ψ x p.1 + δ i x p.2, ψ x p.2) := rfl
  clear_value D
  let := Module.compHom W ψ.toRingHom
  let := Module.compHom M σ.toRingHom
  obtain ⟨s, hs⟩ := FurtherProofs.QuiverAzumaya.exists_section ht hreg (V := W)
    (fun i v => LinearMap.congr_fun (hψ i) v) (hd W)
    (fun i => ⟨W × W, inferInstance, D i, letI := D i
      { toFun := fun a => (a, 0)
        map_add' := fun a b => by rw [Prod.mk_add_mk, add_zero]
        map_smul' := fun x a => by
          rw [RingHom.id_apply, hD, map_zero, map_zero, add_zero]
          rfl }, letI := D i
      { toFun := Prod.snd
        map_add' := fun _ _ => rfl
        map_smul' := fun x a => by
          rw [hD]
          rfl }, fun a b hab => congrArg Prod.fst hab, fun a => ⟨(0, a), rfl⟩, fun p => ⟨fun hp =>
        ⟨p.1, Prod.ext rfl hp.symm⟩, fun ⟨_, ha⟩ => (congrArg Prod.snd ha).symm⟩, fun p => by
        rw [hD, hψ, h, if_pos rfl]
        simp, fun j hj p => by
        rw [hD, hψ, h, if_neg hj.ne']
        simp⟩)
    (M := M) (fun i m => LinearMap.congr_fun (hσ i) m)
    { toFun := f, map_add' := f.map_add, map_smul' := hf } hfs
  refine ⟨{ toFun := s, map_add' := s.map_add, map_smul' := fun c x => ?_ },
    LinearMap.congr_fun hs, s.map_smul⟩
  have e := s.map_smul (algebraMap k U c) x
  rwa [show algebraMap k U c • x = c • x from LinearMap.congr_fun (ψ.commutes c) x,
    show algebraMap k U c • s x = c • s x from LinearMap.congr_fun (σ.commutes c) (s x)] at e

open SmallHopf

section Small

variable {I Λ : Type} [Fintype I] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- A subalgebra of the small quantum group that contains the generators is the whole algebra. -/
private theorem eq_top_of_mem {S : Subalgebra ℂ (SmallHopf G q)} (hE : ∀ i, E G q i ∈ S)
    (hF : ∀ i, F G q i ∈ S) (hK : ∀ μ, K G q μ ∈ S) : S = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  suffices h : ⊤ ≤ S.comap (Ideal.Quotient.mkₐ ℂ (kernel G q)) from h (trivial : x ∈ _)
  refine (Algebra.adjoin_adjoin_coe_preimage (R := ℂ)).ge.trans (Algebra.adjoin_le ?_)
  rintro ⟨_, _⟩ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨μ, rfl⟩)
  exacts [hE i, hF i, hK μ]

/-- A section that commutes with the `E_i` and the `F_i` gives one that commutes with the small
quantum group. -/
private theorem exists_smallHopf_section [hq : Fact (G.IsFrobeniusOrder q)] {N M : Type*}
    [AddCommGroup N] [Module ℂ N] [AddCommGroup M] [Module ℂ M]
    {ρ : SmallHopf G q →ₐ[ℂ] Module.End ℂ N} {σ : SmallHopf G q →ₐ[ℂ] Module.End ℂ M}
    {f : M →ₗ[ℂ] N} (hf : ∀ a x, f (σ a x) = ρ a (f x)) {s : N →ₗ[ℂ] M} (hs : ∀ x, f (s x) = x)
    (hE : ∀ i x, s (ρ (E G q i) x) = σ (E G q i) (s x))
    (hF : ∀ i x, s (ρ (F G q i) x) = σ (F G q i) (s x)) :
    ∃ s' : N →ₗ[ℂ] M, (∀ a x, s' (ρ a x) = σ a (s' x)) ∧ ∀ x, f (s' x) = x := by
  obtain ⟨T, _, _, κ, hκ⟩ := exists_torus (G := G) (q := q) (Nat.zero_lt_one.trans hq.1.one_lt)
  obtain ⟨s', hs', hκ', ha⟩ := exists_average (Nat.cast_ne_zero.2 Fintype.card_ne_zero) κ hf hs
  let S : Subalgebra ℂ (SmallHopf G q) :=
    { carrier := {a | ∀ x, s' (ρ a x) = σ a (s' x)}
      mul_mem' := fun {a b} ha hb x => by
        rw [map_mul, Module.End.mul_apply, ha, hb, map_mul, Module.End.mul_apply]
      add_mem' := fun {a b} ha hb x => by
        rw [map_add, LinearMap.add_apply, map_add, ha, hb, map_add, LinearMap.add_apply]
      algebraMap_mem' := fun r x => by
        rw [AlgHom.commutes, AlgHom.commutes]
        exact s'.map_smul r x }
  have hS : S = ⊤ := by
    refine eq_top_of_mem (fun i => ha _ (fun g => ?_) (hE i)) (fun i => ha _ (fun g => ?_) (hF i))
      fun μ => ?_
    · obtain ⟨μ, hμ⟩ := hκ.le ⟨g, rfl⟩
      exact ⟨_, hμ ▸ K_mul_E μ i⟩
    · obtain ⟨μ, hμ⟩ := hκ.le ⟨g, rfl⟩
      exact ⟨_, hμ ▸ K_mul_F μ i⟩
    · obtain ⟨g, hg⟩ := hκ.ge ⟨μ, rfl⟩
      exact hg ▸ hκ' g
  exact ⟨s', fun a => (hS.ge trivial : a ∈ S), hs'⟩

end Small

variable {I : Type} [Fintype I] [DecidableEq I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)]

variable (G q) in
/-- The generators of the `ℓ`-centre, moved to the augmentation ideal. -/
def centralParameter (w : List I) :
    (Fin w.length ⊕ Fin w.length) ⊕ I → Uq.deConciniKacSpecialization ℂ G.cartan q :=
  Sum.elim (Sum.elim
      (fun r => Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r ^ orderOf q)
      fun r => Uq.chevalleySpec ℂ G.cartan q
        (Uq.deConciniKacSpecialization.posRootVector ℂ G.cartan q w r) ^ orderOf q)
    fun i => Uq.deConciniKacSpecialization.K ℂ G.cartan q (Finsupp.single i (orderOf q : ℤ)) - 1

/-- The central parameters are functions that vanish at the unit. -/
private theorem exists_lCenterHom_eq {w : List I} (hw : G.cartan.IsLongestWord w)
    (i : (Fin w.length ⊕ Fin w.length) ⊕ I) :
    ∃ f, Uq.lCenterHom G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw f =
      centralParameter G q w i ∧ LaurentCotangent.aug ℂ (Fin w.length) I (Fin w.length) f = 0 := by
  rcases i with (r | r) | i
  · exact ⟨Uq.rootCoordinate ℂ w (.inl r), Uq.coe_lCenterEquiv_pos .., Uq.aug_rootCoordinate _⟩
  · exact ⟨Uq.rootCoordinate ℂ w (.inr r), Uq.coe_lCenterEquiv_neg .., Uq.aug_rootCoordinate _⟩
  · refine ⟨AddMonoidAlgebra.single (0, Finsupp.single i 1, 0) 1 - 1, ?_, ?_⟩
    · rw [map_sub, map_one]
      refine congrArg (· - 1) ((Uq.coe_lCenterEquiv_torus ..).trans ?_)
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    · rw [map_sub, map_one, LaurentCotangent.aug_single, if_pos ⟨rfl, rfl⟩, sub_self]

/-- The central parameters are in the `ℓ`-centre. -/
theorem centralParameter_mem_lCenter {w : List I} (hw : G.cartan.IsLongestWord w)
    (i : (Fin w.length ⊕ Fin w.length) ⊕ I) : centralParameter G q w i ∈
      Uq.deConciniKacSpecialization.lCenter ℂ G.cartan q w (orderOf q) := by
  obtain ⟨f, hf, -⟩ := exists_lCenterHom_eq (G := G) (q := q) hw i
  rw [← Uq.range_lCenterHom G.isFiniteType hq.1.one_lt hq.1.odd hq.1.coprime isPrimitiveRoot hw]
  exact ⟨f, hf⟩

/-- The central parameters vanish in the small quantum group. -/
theorem specToSmallHopf_centralParameter {w : List I} (hw : G.cartan.IsLongestWord w)
    (i : (Fin w.length ⊕ Fin w.length) ⊕ I) :
    specToSmallHopf G q (centralParameter G q w i) = 0 := by
  rw [specToSmallHopf_of_mem_lCenter hw (centralParameter_mem_lCenter hw i)]
  obtain ⟨f, hf, hf0⟩ := exists_lCenterHom_eq (G := G) (q := q) hw i
  rw [← hf, Uq.counitSpec_lCenterHom, hf0, map_zero]

/-- **Modules with enough deformations are projective**: a module of the small quantum group with a
family of derivations dual to the central parameters has an operator with average one. -/
theorem exists_innerAct_eq_one_of_derivations {w : List I} (hw : G.cartan.IsLongestWord w)
    {W : Type} [AddCommGroup W] [Module ℂ W] (φ : SmallHopf G q →ₐ[ℂ] Module.End ℂ W)
    (δ : (Fin w.length ⊕ Fin w.length) ⊕ I →
      Uq.deConciniKacSpecialization ℂ G.cartan q →ₗ[ℂ] Module.End ℂ W)
    (hδ : ∀ i x y, δ i (x * y) =
      δ i x * φ (specToSmallHopf G q y) + φ (specToSmallHopf G q x) * δ i y)
    (h : ∀ i j, δ i (centralParameter G q w j) = if i = j then 1 else 0)
    {t : SmallHopf G q} (ht0 : t ≠ 0) (ht : Hopf.IsLeftIntegral ℂ t) :
    ∃ y : Module.End ℂ W, innerAct φ t y = 1 := by
  classical
  obtain ⟨c, hc, hc1, hc2, hc3, -⟩ := Uq.exists_centralFamily G.isFiniteType hq.1.one_lt hq.1.odd
    hq.1.coprime isPrimitiveRoot hw
  have hcp (i) : (c i : Uq.deConciniKacSpecialization ℂ G.cartan q) = centralParameter G q w i := by
    rcases i with (r | r) | i
    exacts [hc1 r, hc2 r, hc3 i]
  obtain ⟨e⟩ : Nonempty (Fin (2 * w.length + Fintype.card I) ≃
      (Fin w.length ⊕ Fin w.length) ⊕ I) :=
    ⟨(Fintype.equivFinOfCardEq (by simp [two_mul])).symm⟩
  let σ : SmallHopf G q →ₐ[ℂ] Module.End ℂ (SmallHopf G q ⊗[ℂ] W) :=
    (Module.End.rTensorAlgHom ℂ (SmallHopf G q) W).comp (Algebra.lmul ℂ (SmallHopf G q))
  have hσ (a : SmallHopf G q) (z : SmallHopf G q ⊗[ℂ] W) :
      σ a z = (LinearMap.mulLeft ℂ a).rTensor W z := rfl
  have hl (a : SmallHopf G q) (z : SmallHopf G q ⊗[ℂ] W) :
      TensorProduct.lift φ.toLinearMap (σ a z) = φ a (TensorProduct.lift φ.toLinearMap z) := by
    rw [hσ]
    induction z with
    | zero => simp
    | tmul x y => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  have hspan (i : Fin (2 * w.length + Fintype.card I)) :
      Ideal.span ((fun i => centralParameter G q w (e i)) '' {j | j < i}) =
        CentralRegular.centralSpan c ((Finset.Iio i).map e.toEmbedding) := by
    rw [CentralRegular.centralSpan, Finset.coe_map, Set.image_image, Finset.coe_Iio]
    exact congrArg (fun f => Ideal.span (f '' _)) (funext fun j => (hcp _).symm)
  obtain ⟨s, hs, hsU⟩ := exists_section_of_derivations (t := fun i => centralParameter G q w (e i))
    (fun i x => by
      rw [← hcp]
      exact CentralRegular.commute_coe c (e i) x) (fun i x hx => by
      rw [hspan, ← hcp] at hx
      rw [hspan]
      exact hc _ _ (by simp) x hx) (Uq.hasProjectiveDimensionLT_spec G.isFiniteType isGoodValue hw)
    (φ.comp (specToSmallHopf G q)) (fun i => by
      rw [AlgHom.comp_apply, specToSmallHopf_centralParameter hw, map_zero])
    (fun i => δ (e i)) (fun i => hδ (e i)) (fun i j => by
      rw [h]
      exact if_congr e.injective.eq_iff rfl rfl) (σ.comp (specToSmallHopf G q)) (fun i => by
      rw [AlgHom.comp_apply, specToSmallHopf_centralParameter hw, map_zero])
    (fun a x => hl (specToSmallHopf G q a) x) fun x => ⟨1 ⊗ₜ x, by simp⟩
  obtain ⟨s', h', hs'⟩ := exists_smallHopf_section hl hs
    (fun i x => specToSmallHopf_E (G := G) (q := q) i ▸ hsU _ x)
    fun i x => specToSmallHopf_F (G := G) (q := q) i ▸ hsU _ x
  exact exists_innerAct_eq_one φ ht0 ht s' h' hs'

end StatementNotions.AzumayaFibre
