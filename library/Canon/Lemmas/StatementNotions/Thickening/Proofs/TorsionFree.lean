/-
The quotient of the moduli algebra by the moment ideal has no torsion.
-/
import Canon.Lemmas.StatementNotions.Thickening.Cotangent
import Canon.Lemmas.StatementNotions.Thickening.Exchange
import Canon.Lemmas.StatementNotions.Thickening.Flat
import Canon.Lemmas.StatementNotions.Thickening.Independence
import Canon.Lemmas.StatementNotions.Thickening.LinearLift
import Canon.Lemmas.StatementNotions.Thickening.SmallQuotient
import Canon.Lemmas.StatementNotions.Thickening.Proofs.Deformation
import Canon.Lemmas.StatementNotions.Thickening.Proofs.MomentThickening
import Canon.Lemmas.StatementNotions.Thickening.Proofs.NaturalFamily
import Canon.Lemmas.StatementNotions.Thickening.Proofs.Projective
import Canon.Lemmas.StatementNotions.Thickening.Proofs.Rank

/-!
# No torsion modulo the moment ideal

In genus at least two the relations of the closed surface are a complete intersection.  So the
moduli algebra modulo products of two relations is an extension with square zero of the algebra
modulo the relations, whose kernel is free.  The moment map of the small quantum group deforms to
the De Concini–Kac form there, and the central parameters become a basis of the kernel.  Hence the
algebra modulo the relations is projective over the small quantum group, and its quotient by the
moment ideal embeds into it by an integral.

## Main results

* `StatementNotions.Thickening.exists_thickening`: the extension and the deformed moment map.
* `StatementNotions.Thickening.mem_momentIdeal_of_mul_mem`: no new zero divisors modulo the moment
  ideal.
-/

open Coalgebra TensorProduct QuantumGroup AffineGroup Module
open ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ShortProofs

noncomputable section

namespace StatementNotions.Thickening

open SmallHopf AzumayaFibre SurfaceRelations

/-- An algebra map that vanishes on the kernel of a surjective one factors through it. -/
theorem exists_algHom_comp_eq {k A A' B : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring A']
    [Algebra k A'] [Ring B] [Algebra k B] {π : A →ₐ[k] A'} (hπ : Function.Surjective π)
    {ψ : A →ₐ[k] B} (h : ∀ a, π a = 0 → ψ a = 0) : ∃ p : A' →ₐ[k] B, p.comp π = ψ := by
  have h' {a b : A} (hab : π a = π b) : ψ a = ψ b := by
    rw [← sub_eq_zero, ← map_sub] at hab ⊢
    exact h _ hab
  let s := Function.surjInv hπ
  have hs : ∀ a, π (s a) = a := Function.surjInv_eq hπ
  exact ⟨{ toFun := fun a => ψ (s a)
           map_one' := by rw [← map_one ψ]; exact h' (by rw [hs, map_one])
           map_mul' := fun a b => by rw [← map_mul]; exact h' (by simp only [hs, map_mul])
           map_zero' := by rw [← map_zero ψ]; exact h' (by rw [hs, map_zero])
           map_add' := fun a b => by rw [← map_add]; exact h' (by simp only [hs, map_add])
           commutes' := fun c => by
            rw [← AlgHom.commutes ψ]; exact h' (by rw [hs, AlgHom.commutes]) },
    AlgHom.ext fun a => h' (hs _)⟩

/-- Central elements generate a two-sided ideal. -/
private theorem isTwoSided_span_range {A ι : Type*} [Ring A] {c : ι → A}
    (hc : ∀ i a, Commute (c i) a) : (Ideal.span (Set.range c)).IsTwoSided := ⟨fun b ha => by
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨i, rfl⟩ := ha
    rw [(hc i b).eq]
    exact Ideal.mul_mem_left _ b (Ideal.subset_span ⟨i, rfl⟩)
  | zero => rw [zero_mul]; exact zero_mem _
  | add a a' _ _ ha ha' => rw [add_mul]; exact add_mem ha ha'
  | smul c a _ ha => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ _ ha⟩

/-- Products of two relations vanish modulo the products of the functions. -/
private theorem map_mul_eq_zero {R A A' : Type*} [CommRing R] [Ring A] [Ring A'] {F : R →+* A}
    (hF : ∀ f a, F f * a = a * F f) {J : Ideal R} {π : A →+* A'} (hπ : ∀ j ∈ J ^ 2, π (F j) = 0)
    {x y : A} (hx : x ∈ Ideal.span (F '' J)) (hy : y ∈ Ideal.span (F '' J)) : π (x * y) = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j', hj', rfl⟩ := hy
      rw [← map_mul]
      exact hπ _ (pow_two J ▸ Ideal.mul_mem_mul hj hj')
    | zero => rw [mul_zero, map_zero]
    | add y y' _ _ hy hy' => rw [mul_add, map_add, hy, hy', add_zero]
    | smul c y _ hy => rw [smul_eq_mul, ← mul_assoc, hF, mul_assoc, map_mul, hy, mul_zero]
  | zero => rw [zero_mul, map_zero]
  | add x x' _ _ hx hx' => rw [add_mul, map_add, hx, hx', add_zero]
  | smul c x _ hx => rw [smul_eq_mul, mul_assoc, map_mul, hx, mul_zero]

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {D : RibbonDatum G ℂ q}
  {g : ℕ} {Fr : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] moduliAlgebra D g}

/-- **The first thickening of the representations of a closed surface** of genus at least two: the
moment map of the small quantum group deforms to one of the De Concini–Kac form, and the central
parameters become a basis of the relations modulo products of two relations. -/
theorem exists_thickening [DecidableEq I] (hD : IsFactorisableBraiding D)
    (hFr : IsFrobeniusMap D g Fr) (hg : 2 ≤ g) {w : List I} (hw : G.cartan.IsLongestWord w)
    {R : SmallHopf G q ⊗[ℂ] SmallHopf G q} (hF : Hopf.IsFactorizable ℂ R)
    (hR : ∀ V W : FreeLusztigRep G ℂ q, Module.endTensorEndAlgHom (R := ℂ) (S := ℂ) (A := ℂ)
      (Algebra.TensorProduct.map (rep V) (rep W) R) = rMatrix D V W) :
    ∃ (A B : Type) (_ : Ring A) (_ : Algebra ℂ A) (_ : Ring B) (_ : Algebra ℂ B) (p : A →ₐ[ℂ] B)
      (ψ : moduliAlgebra D g →ₐ[ℂ] B) (φ : SmallHopf G q →ₐ[ℂ] B)
      (Θ : Uq.deConciniKacSpecialization ℂ G.cartan q →ₐ[ℂ] A),
      Function.Surjective p ∧ (∀ a b, p a = 0 → p b = 0 → a * b = 0) ∧
      (Function.Surjective ψ ∧
        ∀ a, ψ a = 0 ↔ a ∈ Ideal.span (Fr '' relationIdeal (ClassicalFunctions G) g)) ∧
      (∀ V : FreeLusztigRep G ℂ q,
        Algebra.TensorProduct.map (rep V) φ (TensorProduct.comm ℂ _ _ R * R) =
          Algebra.TensorProduct.map (AlgHom.id ℂ _) ψ (momentMatrix D g V)) ∧
      (∀ x, p (Θ x) = φ (specToSmallHopf G q x)) ∧
      (∀ j a, Commute (Θ (centralParameter G q w j)) a) ∧
      (∀ n, p n = 0 → ∃ b : (Fin w.length ⊕ Fin w.length) ⊕ I → A,
        n = ∑ j, b j * Θ (centralParameter G q w j)) ∧
      ∀ b : (Fin w.length ⊕ Fin w.length) ⊕ I → A,
        ∑ j, b j * Θ (centralParameter G q w j) = 0 → ∀ j, p (b j) = 0 := by
  let J := relationIdeal (ClassicalFunctions G) g
  have hb := hD.bicharacter_nsmul_left hq.1
  have hc (f) (a : moduliAlgebra D g) : Fr f * a = a * Fr f :=
    (Subalgebra.mem_center_iff.1 (range_le_center hb hFr ⟨f, rfl⟩) a).symm
  obtain ⟨B, _, _, _, ψ, hψ, hψ0⟩ := exists_quotient hb hFr J
  obtain ⟨A, _, _, _, π, hπ, hπ0⟩ := exists_quotient hb hFr (J ^ 2)
  have hψJ {j} (hj : j ∈ J) : ψ (Fr j) = 0 := (hψ0 _).2 (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hπJ {j} (hj : j ∈ J ^ 2) : π (Fr j) = 0 := (hπ0 _).2 (Ideal.subset_span ⟨j, hj, rfl⟩)
  obtain ⟨p, hp⟩ := exists_algHom_comp_eq hπ (ψ := ψ) fun a ha => (hψ0 a).2
    (Ideal.span_mono (Set.image_mono (Ideal.pow_le_self two_ne_zero)) ((hπ0 a).1 ha))
  have hpπ (a) : p (π a) = ψ a := AlgHom.congr_fun hp a
  have hp2 (a b : A) (ha : p a = 0) (hb : p b = 0) : a * b = 0 := by
    obtain ⟨a, rfl⟩ := hπ a
    obtain ⟨b, rfl⟩ := hπ b
    rw [hpπ, hψ0] at ha hb
    rw [← map_mul]
    exact map_mul_eq_zero (F := Fr.toRingHom) (π := π.toRingHom) hc (fun j hj => hπJ hj) ha hb
  have hker (K : Ideal A) (hK : ∀ j ∈ J, π (Fr j) ∈ K) (n : A) (hn : p n = 0) : n ∈ K := by
    obtain ⟨a, rfl⟩ := hπ n
    rw [hpπ, hψ0] at hn
    have h : Ideal.span (Fr '' J) ≤ K.comap π := Ideal.span_le.2 (Set.image_subset_iff.2 hK)
    exact h hn
  -- the moment map and its deformation
  obtain ⟨φ, hφ, -⟩ := exists_smallMomentMap hD hFr (π := ψ) (fun j hj => hψJ hj) hF hR
  obtain ⟨P, hP⟩ := exists_injective_rep hq.1
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset R
  have : Module.Finite ℂ P.obj.V := P.property.1
  obtain ⟨θ, hθ, hθφ⟩ := exists_linearLift hF hP (α := (smallAction D g).act) hS.symm
    (momentMatrix_mul_one_tmul hR hS.symm P)
  have hpθ (h) : p (π (θ h)) = φ h := (hpπ _).trans (hθφ ψ φ (hφ P) h)
  obtain ⟨Θ, hΘ, hΘc, hΘσ⟩ := exists_deformation hb hw (α := (smallAction D g).act) hπ hp2
    (θ := π.toLinearMap ∘ₗ θ) (fun h a => by
      have e := congrArg π (hθ h a)
      simp only [map_mul, map_sum] at e
      exact e) hpθ
  have hpΘ (j) : p (Θ (centralParameter G q w j)) = 0 := by
    rw [hΘ, specToSmallHopf_centralParameter hw, map_zero]
  -- the central parameters generate the kernel
  have hgen (n : A) (hn : p n = 0) : ∃ b : (Fin w.length ⊕ Fin w.length) ⊕ I → A,
      n = ∑ j, b j * Θ (centralParameter G q w j) := by
    let K := Ideal.span (Set.range fun j => Θ (centralParameter G q w j))
    have := isTwoSided_span_range hΘc
    let σ : A →ₐ[ℂ] A ⧸ K := Ideal.Quotient.mkₐ ℂ K
    have hσ : Function.Surjective σ := Ideal.Quotient.mk_surjective
    have hσ0 (a) : σ a = 0 ↔ a ∈ K := Ideal.Quotient.eq_zero_iff_mem
    obtain ⟨φ', hφ', hφ'θ⟩ := hΘσ σ fun j => (hσ0 _).2 (Ideal.subset_span ⟨j, rfl⟩)
    obtain ⟨p', hp'⟩ := exists_algHom_comp_eq hσ (ψ := p) fun a ha => by
      have h : K ≤ RingHom.ker p := Ideal.span_le.2 (Set.range_subset_iff.2 hpΘ)
      exact h ((hσ0 a).1 ha)
    have hpσ (a) : p' (σ a) = p a := AlgHom.congr_fun hp' a
    have h1 {j} (hj : j ∈ J) : σ (π (Fr j)) = 0 := by
      refine map_frobenius_eq_zero hD hFr hF hR (π := σ.comp π) (hσ.comp hπ) hφ' (p := p')
        (fun a b ha hb => ?_) (fun V => ?_) hj
      · obtain ⟨a, rfl⟩ := hσ a
        obtain ⟨b, rfl⟩ := hσ b
        rw [hpσ] at ha hb
        rw [← map_mul, hp2 a b ha hb, map_zero]
      · have e1 : p'.comp φ' = φ := AlgHom.ext fun h => by
          obtain ⟨n, hn, e⟩ := hφ'θ h
          rw [AlgHom.comp_apply, e, hpσ, map_add, hn, add_zero]
          exact hpθ h
        have e2 : p'.comp (σ.comp π) = ψ := AlgHom.ext fun a => (hpσ _).trans (hpπ a)
        rw [e1, e2]
        exact hφ V
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1
      (hker K (fun j hj => (hσ0 _).1 (h1 hj)) n hn)
    exact ⟨b, hb.symm⟩
  refine ⟨A, B, _, _, _, _, p, ψ, φ, Θ, fun b => ?_, hp2, ⟨hψ, hψ0⟩, hφ, hΘ, hΘc, hgen,
    fun b hb j => ?_⟩
  · obtain ⟨a, rfl⟩ := hψ b
    exact ⟨π a, hpπ a⟩
  -- they are no more than the relations in a basis
  have := GoodLocus.finiteType_classicalFunctions G
  have := GoodLocus.isDomain_classicalFunctions G
  obtain ⟨t, ht, htJ, hti⟩ := exists_cotangent_generators (isKilling_characterKernel G) hg
  refine map_eq_zero_of_sum_mul_eq_zero (p := p.toRingHom) (t := fun i => π (Fr (t i)))
    (fun i => (hpπ _).trans (hψJ (ht i))) (fun n hn => ?_) (fun b hb i => ?_) hpΘ hgen
    ((card_le_finrank_characterKernel hq.1 hw).trans_eq (Fintype.card_fin _).symm) hb j
  · let K := Ideal.span (Set.range fun i => π (Fr (t i)))
    have hK : Ideal.span (Set.range t) ≤ K.comap (π.comp Fr) :=
      Ideal.span_le.2 (Set.range_subset_iff.2 fun i => Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 (hker K (fun j hj => by
      obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (htJ hj)
      rw [map_add, map_add, hπJ hz, add_zero]
      exact hK hy) n hn)
    exact ⟨b, hb.symm⟩
  · choose y hy using fun i => hπ (b i)
    change p (b i) = 0
    rw [← hy, hpπ, hψ0]
    refine mem_span_of_sum_mem hD hFr hti ((hπ0 _).1 ?_) i
    rw [map_sum, ← hb]
    exact Finset.sum_congr rfl fun i _ => by rw [hc, map_mul, hy]

/-- **No torsion modulo the moment ideal.**  In genus at least two, functions that are no zero
divisors on the representations of the closed surface are none modulo the moment ideal. -/
theorem mem_momentIdeal_of_mul_mem (hD : IsFactorisableBraiding D) (hFr : IsFrobeniusMap D g Fr)
    (hg : 2 ≤ g) {f : FramedRing (ClassicalFunctions G) g}
    (hf : ∀ a, f * a ∈ relationIdeal (ClassicalFunctions G) g →
      a ∈ relationIdeal (ClassicalFunctions G) g) {x : moduliAlgebra D g}
    (hx : Fr f * x ∈ momentIdeal D g) : x ∈ momentIdeal D g := by
  classical
  have hb := hD.bicharacter_nsmul_left hq.1
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  obtain ⟨R, hR, hF⟩ := hD.exists_isFactorizable
  obtain ⟨A, B, _, _, _, _, p, ψ, φ, Θ, hp, hp2, ⟨hψ, hψ0⟩, hφ, hΘ, hΘc, hgen, hind⟩ :=
    exists_thickening hD hFr hg hw hF hR
  have hm := map_momentIdeal hF hφ
  -- an integral of the small quantum group kills the image of the moment ideal
  obtain ⟨t, ht0, ht⟩ := Hopf.exists_isLeftIntegral_ne_zero ℂ (SmallHopf G q)
  obtain ⟨y, hy⟩ := hψ (φ t)
  have h0 {b : B} (hb : b ∈ Ideal.span (φ '' {h | counit (R := ℂ) h = 0})) : b * φ t = 0 := by
    induction hb using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨h, hh : counit (R := ℂ) h = 0, rfl⟩ := hb
      rw [← map_mul, ht, hh, zero_smul, map_zero]
    | zero => rw [zero_mul]
    | add b b' _ _ hb hb' => rw [add_mul, hb, hb', add_zero]
    | smul c b _ hb => rw [smul_eq_mul, mul_assoc, hb, mul_zero]
  have h1 : ψ (x * y) = 0 := (hψ0 _).2 (mem_span_of_mul_mem hD hFr hf ((hψ0 _).1 (by
    rw [← mul_assoc, map_mul, hy]
    exact h0 (hm ▸ Ideal.mem_map_of_mem ψ hx))))
  have h2 := mem_span_of_mul_integral_eq_zero hw hp hp2 hΘ hΘc hgen hind ht0 ht
    (b := ψ x) (by rw [← hy, ← map_mul, h1])
  rw [← hm] at h2
  obtain ⟨m, hm, e⟩ := (Ideal.mem_map_iff_of_surjective ψ hψ).1 h2
  have h3 : Ideal.span (Fr '' relationIdeal (ClassicalFunctions G) g) ≤ momentIdeal D g :=
    Ideal.span_le.2 (Set.image_subset_iff.2 fun j hj =>
      IsFrobeniusMap.map_relationIdeal_le_of_bicharacter hFr hb hj)
  rw [← sub_add_cancel x m]
  exact add_mem (h3 ((hψ0 _).1 (by rw [map_sub, e, sub_self]))) hm

end StatementNotions.Thickening

end
