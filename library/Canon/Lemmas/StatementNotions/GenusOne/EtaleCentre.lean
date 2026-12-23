/-
The l-centre of the quantum group of a covering is étale over the functions on the group.
-/
import Canon.Lemmas.QuantumGroup.DCK.LatticeCentral
import Canon.Lemmas.QuantumGroup.DCK.LatticeHopf
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFractions
import Canon.Lemmas.StatementNotions.GenusOne.GradedFractions
import Canon.Lemmas.StatementNotions.GenusOne.PowerMonomials

/-!
# The `l`-centre is étale over the functions on the group

Let `l` be the order of `q` and `M` the weights of a covering of `G` of finite degree.  The
functions on `G` are the values of `R₂₁ R` in the `l`-centre `Z` of the quantum group with the
weights `M`.  The elements of `Z` of the even weights of `G` are the fractions of these functions
with the denominators `K_(2 l x)`, and `Z` is graded by the finite group of the other weights: so
`Z` is étale over the functions on `G`.

## Main result

* `StatementNotions.GenusOne.exists_formallyEtale_powerCentre`
-/

open AddMonoidAlgebra ChainFactorization ClassicalCharacterVariety QuantumGroup
open Uq.latticeSpecialization (K K_mul_K K_zero map_K monomial ofRootLattice)

noncomputable section

namespace StatementNotions.GenusOne

/-- The elements of an algebra `A` that are fractions of elements of an algebra `O`, with
denominators in `T`, in two algebras to which both have homomorphisms. -/
private def fractionSubalgebra {k O A U N : Type*} [CommSemiring k] [CommSemiring O] [Semiring A]
    [Semiring U] [CommSemiring N] [Algebra k O] [Algebra k A] [Algebra k U] [Algebra k N]
    (α : O →ₐ[k] U) (β : O →ₐ[k] N) (L : A →ₐ[k] U) (r : A →ₐ[k] N) (T : Submonoid O)
    (hL : ∀ z u, Commute (L z) u) : Subalgebra k A where
  carrier := {z | ∃ t ∈ T, ∃ a, α a = α t * L z ∧ β a = β t * r z}
  mul_mem' := by
    rintro z z' ⟨t, ht, a, h, h'⟩ ⟨s, hs, c, hc, hc'⟩
    refine ⟨t * s, mul_mem ht hs, a * c, ?_, ?_⟩
    · rw [map_mul, map_mul, map_mul, h, hc, mul_assoc, ← mul_assoc (L z), (hL z _).eq, mul_assoc,
        mul_assoc]
    · rw [map_mul, map_mul, map_mul, h', hc', mul_mul_mul_comm]
  add_mem' := by
    rintro z z' ⟨t, ht, a, h, h'⟩ ⟨s, hs, c, hc, hc'⟩
    refine ⟨t * s, mul_mem ht hs, a * s + t * c, ?_, ?_⟩
    · rw [map_add, map_mul, map_mul, map_mul, map_add, h, hc, mul_add, mul_assoc, (hL z _).eq,
        mul_assoc, mul_assoc]
    · rw [map_add, map_mul, map_mul, map_mul, map_add, h', hc', mul_add]
      ring
  algebraMap_mem' c := ⟨1, one_mem _, algebraMap k O c, by simp, by simp⟩

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {M : Type} [AddCommGroup M] {R : LatticeDatum G.cartan M}
  {f : Λ →+ M}

section Covering

variable (hroot : ∀ i, f (G.weightDatum.root i) = R.root i)
include hroot

/-- The sums of simple roots in the weights of a covering. -/
theorem map_rootSum (x : I →₀ ℤ) : f (Uq.rootSum G.weightDatum x) = Uq.rootSum R x :=
  DFunLike.congr_fun (f := f.comp (Uq.rootSum G.weightDatum)) (g := Uq.rootSum R)
    (Finsupp.addHom_ext fun i n => by simp [Uq.rootSum, hroot]) x

/-- The inclusion of the quantum group of `G` into that of a covering keeps the quantum group with
the root lattice. -/
theorem map_ofRootLattice (hpair : ∀ i x, R.pairing i (f x) = G.weightDatum.pairing i x)
    (u : Uq.deConciniKacSpecialization ℂ G.cartan q) :
    Uq.latticeSpecialization.map f hroot hpair (ofRootLattice _ u) = ofRootLattice R u := by
  have h : (Uq.latticeSpecialization.map f hroot hpair).comp (ofRootLattice G.weightDatum) =
        ofRootLattice (k := ℂ) (ζ := q) R :=
    Uq.latticeSpecialization.hom_ext (R := RootDatum.rootLattice G.cartan) (fun i => by
      refine (congrArg _ (Uq.latticeSpecialization.ofRootLattice_E i)).trans ?_
      exact (Uq.latticeSpecialization.map_E f hroot hpair i).trans
        (Uq.latticeSpecialization.ofRootLattice_E i).symm) (fun i => by
      refine (congrArg _ (Uq.latticeSpecialization.ofRootLattice_F i)).trans ?_
      exact (Uq.latticeSpecialization.map_F f hroot hpair i).trans
        (Uq.latticeSpecialization.ofRootLattice_F i).symm) fun x => by
      refine (congrArg _ (Uq.latticeSpecialization.ofRootLattice_K x)).trans ?_
      refine (map_K f hroot hpair _).trans ?_
      refine Eq.trans ?_ (Uq.latticeSpecialization.ofRootLattice_K x).symm
      rw [map_rootSum hroot]
  exact DFunLike.congr_fun h u

end Covering

section Torus

variable {w : List I}

variable (f R w) in
/-- The degree of the monomial with the exponents `(n, x, m)`: the class of `x` plus the weight of
`m` modulo the even weights of `G`. This is not the weight grading: the powers of the `F_i` are
fractions of functions on `G` and have degree zero, but those of the `E_i` only with a `K`. -/
private def latticeDegree : (Fin w.length → ℕ) × M × (Fin w.length → ℕ) →+
    M ⧸ (f.comp (nsmulAddMonoidHom 2)).range :=
  (QuotientAddGroup.mk' _).comp ((AddMonoidHom.fst M _).comp (AddMonoidHom.snd _ _) +
    (Uq.rootSum R).comp ((G.cartan.wordWeight w).comp
      ((AddMonoidHom.snd M _).comp (AddMonoidHom.snd _ _))))

private theorem single_mem_gradeBy_zero {p : (Fin w.length → ℕ) × M × (Fin w.length → ℕ)}
    (hp : latticeDegree R f w p = 0) (a : ℂ) : single p a ∈ gradeBy ℂ (latticeDegree R f w) 0 :=
  hp ▸ single_mem_gradeBy _ _ _

variable (M w) in
/-- The restriction of the `l`-centre to the torus, on the monomials. -/
private def torusPart : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ)) →ₐ[ℂ]
    AddMonoidAlgebra ℂ M :=
  AddMonoidAlgebra.lift ℂ _ _
    { toFun p := if p.toAdd.1 = 0 ∧ p.toAdd.2.2 = 0 then single p.toAdd.2.1 1 else 0
      map_one' := by simp [one_def]
      map_mul' p p' := by
        have h0 (n n' : Fin w.length → ℕ) : n + n' = 0 ↔ n = 0 ∧ n' = 0 := by
          simp [funext_iff]
        simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, h0]
        split_ifs <;> simp_all [single_mul_single] }

omit [Fintype I] in
private theorem torusPart_single (p : (Fin w.length → ℕ) × M × (Fin w.length → ℕ)) :
    torusPart M w (single p 1) = if p.1 = 0 ∧ p.2.2 = 0 then single p.2.1 1 else 0 := by
  rw [torusPart, AddMonoidAlgebra.lift_single, one_smul]
  rfl

variable (f) in
/-- The map of the weights of `G` that belongs to the values `K_(2 l x)`. -/
private def doubleWeights : AddMonoidAlgebra ℂ Λ →ₐ[ℂ] AddMonoidAlgebra ℂ M :=
  AddMonoidAlgebra.mapDomainAlgHom ℂ ℂ (-(f.comp (nsmulAddMonoidHom 2)))

end Torus

variable [DecidableEq I] (hroot : ∀ i, f (G.weightDatum.root i) = R.root i)
  (hpair : ∀ i x, R.pairing i (f x) = G.weightDatum.pairing i x) (hq : G.IsFrobeniusOrder q)
  {w : List I} (hw : G.cartan.IsLongestWord w)

section Fractions

variable {P : HalfRMatrix G q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
  (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
  {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
  (hφ₀ : IsWeightTorus G φ₀)
include hw hj hj' hP hφ₀

/-- The products of the `F_β ^ l` are fractions of functions on `G`. -/
private theorem exists_eq_mul_lowerPower (n : Fin w.length → ℕ) :
    ∃ t ∈ torusDenominators j φ₀, ∃ a, j a = j t * lowerPower G q w n ∧
      φ₀ a = φ₀ t * if n = 0 then 1 else 0 := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, one_mem _, 1, by simp [lowerPower, Uq.specF, Uq.specE, List.prod_eq_one], by simp⟩
  · obtain ⟨x, hx, a, ha, ha'⟩ := hj.exists_eq_K_mul_lowerPower hφ₀ hj' hP hw hn
    obtain ⟨t, ht, ht'⟩ := hj.exists_eq_K hφ₀ hP hx
    exact ⟨t, ⟨x, hx, ht, ht'⟩, a, by rw [ha, ht], by rw [ha', if_neg hn, mul_zero]⟩

/-- The products of the `E_β ^ l K_(-l β)` are fractions of functions on `G`. -/
private theorem exists_eq_mul_raisePower (n : Fin w.length → ℕ) :
    ∃ t ∈ torusDenominators j φ₀, ∃ a, j a = j t * raisePower G q w n ∧
      φ₀ a = φ₀ t * if n = 0 then 1 else 0 := by
  obtain rfl | hn := eq_or_ne n 0
  · exact ⟨1, one_mem _, 1, by simp [raisePower, Uq.specE, List.prod_eq_one, K_zero], by simp⟩
  · obtain ⟨x, hx, a, ha, ha'⟩ := hj.exists_eq_K_mul_raisePower hφ₀ hj' hP hw hn
    obtain ⟨t, ht, ht'⟩ := hj.exists_eq_K hφ₀ hP hx
    exact ⟨t, ⟨x, hx, ht, ht'⟩, a, by rw [ha, ht], by
      rw [RingHom.mem_ker.1 (hφ₀.loweringIdeal_le_ker ha'), if_neg hn, mul_zero]⟩

end Fractions

section Monomials

variable {b : Module.Basis ((Fin w.length → ℕ) × M × (Fin w.length → ℕ)) ℂ
  (Uq.latticeSpecialization ℂ R q)} (hg : Uq.IsGoodValue G.cartan q)
  (hb : ⇑b = monomial R G.isFiniteType hg hw)

include hq hb

private theorem map_lowerPower (n : Fin w.length → ℕ) :
    Uq.latticeSpecialization.map f hroot hpair (lowerPower G q w n) =
      b (orderOf q • (n, 0, 0)) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  rw [lowerPower, map_ofRootLattice, Uq.specF_nsmul G.isFiniteType hq.one_lt hq.odd hq.coprime hζ hg
    hw, Uq.latticeSpecialization.ofRootLattice_specMonomial, hb]
  simp

private theorem map_raisePower (n : Fin w.length → ℕ) :
    Uq.latticeSpecialization.map f hroot hpair (raisePower G q w n) =
      b (orderOf q • (0, -Uq.rootSum R (G.cartan.wordWeight w n), n)) := by
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have h1 (n : Fin w.length → ℕ) (x : M) :
      q ^ (-R.rootForm (G.cartan.wordWeight w (orderOf q • n)) x) = 1 := by
    rw [map_nsmul, map_nsmul, AddMonoidHom.nsmul_apply, nsmul_eq_mul, zpow_neg, zpow_mul,
      zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one]
  rw [raisePower, map_mul, map_ofRootLattice, Uq.specE_nsmul G.isFiniteType hq.one_lt hq.odd
    hq.coprime hζ hg hw, Uq.latticeSpecialization.ofRootLattice_specMonomial, map_K, hb, map_zero,
    Uq.latticeSpecialization.monomial_mul_K, h1, Units.val_one, one_smul, map_neg,
    map_rootSum hroot, zero_add, map_nsmul, map_nsmul, Prod.smul_mk, Prod.smul_mk, smul_zero,
    smul_neg]

variable {Γ : Type*} [AddCommGroup Γ] {cl : (Fin w.length → ℕ) × M × (Fin w.length → ℕ) →+ Γ}
  {ρ : Γ → (Fin w.length → ℕ) × M × (Fin w.length → ℕ)}
  {div : (Fin w.length → ℕ) × M × (Fin w.length → ℕ) → (Fin w.length → ℕ) × M × (Fin w.length → ℕ)}
  (h : LeadingExponent.IsCentralLattice b (orderOf q) cl ρ div)
include h

omit hq in
private theorem latticeHom_torus (x : M) :
    h.latticeHom (single (0, x, 0) 1) = K ℂ R q (orderOf q • x) := by
  have h1 := h.basis_zero
  have h2 := Uq.latticeSpecialization.K_mul_monomial (R := R) G.isFiniteType hg hw
    (orderOf q • x) 0 0 0
  rw [← hb, map_zero, map_zero, AddMonoidHom.zero_apply, neg_zero, zpow_zero, Units.val_one,
    one_smul, add_zero] at h2
  rw [h.latticeHom_single, one_smul, Prod.smul_mk, Prod.smul_mk, smul_zero, ← h2]
  exact (congrArg _ h1).trans (mul_one _)

/-- The even part of the `l`-centre of the quantum group of `G` has degree zero. -/
private theorem exists_latticeHom_eq {u : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hu : u ∈ powerPart G q ⊓ evenPart G q) :
    ∃ z ∈ gradeBy ℂ (latticeDegree R f w) 0,
      h.latticeHom z = Uq.latticeSpecialization.map f hroot hpair u := by
  classical
  let A₀ := SetLike.GradeZero.subalgebra (gradeBy ℂ (latticeDegree R f w))
  suffices powerPart G q ⊓ evenPart G q ≤
      (A₀.map h.latticeHom).comap (Uq.latticeSpecialization.map f hroot hpair) from this hu
  refine (powerPart_inf_evenPart_le hq hw).trans (Algebra.adjoin_le ?_)
  rintro _ ((⟨n, rfl⟩ | ⟨n, rfl⟩) | ⟨x, rfl⟩)
  · refine ⟨single (n, 0, 0) 1, single_mem_gradeBy_zero (by simp [latticeDegree]) 1, ?_⟩
    refine (h.latticeHom_single _ _).trans ((one_smul _ _).trans ?_)
    exact (map_lowerPower hroot hpair hq hw hg hb n).symm
  · refine ⟨single (0, -Uq.rootSum R (G.cartan.wordWeight w n), n) 1,
      single_mem_gradeBy_zero (by simp [latticeDegree]) 1, ?_⟩
    refine (h.latticeHom_single _ _).trans ((one_smul _ _).trans ?_)
    exact (map_raisePower hroot hpair hq hw hg hb n).symm
  · refine ⟨single (0, f (2 • x), 0) 1, single_mem_gradeBy_zero ?_ 1, ?_⟩
    · refine Eq.trans ?_ ((QuotientAddGroup.eq_zero_iff (f (2 • x))).2 ⟨x, rfl⟩)
      simp [latticeDegree]
    · refine (latticeHom_torus hw hg hb h _).trans ?_
      refine Eq.trans ?_ (map_K f hroot hpair _).symm
      rw [← map_nsmul, smul_comm]

variable {P : HalfRMatrix G q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
  (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
  {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
  (hφ₀ : IsWeightTorus G φ₀)
include hj hj' hP hφ₀

/-- The elements of degree zero are fractions of functions on `G`. -/
private theorem exists_eq_mul_latticeHom
    {z : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ))}
    (hz : z ∈ gradeBy ℂ (latticeDegree R f w) 0) :
    ∃ t ∈ torusDenominators j φ₀, ∃ a, Uq.latticeSpecialization.map f hroot hpair (j a) =
        Uq.latticeSpecialization.map f hroot hpair (j t) * h.latticeHom z ∧
      doubleWeights f (φ₀ a) = doubleWeights f (φ₀ t) * torusPart M w z := by
  let S := fractionSubalgebra ((Uq.latticeSpecialization.map f hroot hpair).comp j)
    ((doubleWeights f).comp (φ₀ : ClassicalFunctions G →ₐ[ℂ] AddMonoidAlgebra ℂ Λ)) h.latticeHom
    (torusPart M w) (torusDenominators j φ₀) h.latticeHom_commute
  suffices z ∈ S from this
  have h₁ (n : Fin w.length → ℕ) : single (n, 0, 0) 1 ∈ S := by
    obtain ⟨t, ht, a, ha, ha'⟩ := exists_eq_mul_lowerPower hq hw hj hj' hP hφ₀ n
    refine ⟨t, ht, a, ?_, ?_⟩
    · rw [h.latticeHom_single, one_smul, ← map_lowerPower hroot hpair hq hw hg hb]
      exact (congrArg (Uq.latticeSpecialization.map f hroot hpair) ha).trans (map_mul _ _ _)
    · refine (congrArg (doubleWeights f) ha').trans ((map_mul _ _ _).trans ?_)
      obtain rfl | hn := eq_or_ne n 0
      · rw [torusPart_single, if_pos rfl, if_pos ⟨rfl, rfl⟩, map_one, one_def]
        rfl
      · rw [torusPart_single, if_neg hn, if_neg fun h => hn h.1, map_zero]
        rfl
  have h₂ (n : Fin w.length → ℕ) :
      single (0, -Uq.rootSum R (G.cartan.wordWeight w n), n) 1 ∈ S := by
    obtain ⟨t, ht, a, ha, ha'⟩ := exists_eq_mul_raisePower hq hw hj hj' hP hφ₀ n
    refine ⟨t, ht, a, ?_, ?_⟩
    · rw [h.latticeHom_single, one_smul, ← map_raisePower hroot hpair hq hw hg hb]
      exact (congrArg (Uq.latticeSpecialization.map f hroot hpair) ha).trans (map_mul _ _ _)
    · refine (congrArg (doubleWeights f) ha').trans ((map_mul _ _ _).trans ?_)
      obtain rfl | hn := eq_or_ne n 0
      · rw [torusPart_single, if_pos rfl, if_pos ⟨rfl, rfl⟩, map_one, map_zero, map_zero, neg_zero,
          one_def]
        rfl
      · rw [torusPart_single, if_neg hn, if_neg fun h => hn h.2, map_zero]
        rfl
  have h₃ (x : Λ) : single (0, f (2 • x), 0) 1 ∈ S := by
    obtain ⟨y, hy, hyx⟩ := exists_dominant_add (G := G) x
    obtain ⟨t, ht, ht'⟩ := hj.exists_eq_K hφ₀ hP hy
    obtain ⟨a, ha, ha'⟩ := hj.exists_eq_K hφ₀ hP hyx
    refine ⟨t, ⟨y, hy, ht, ht'⟩, a, ?_, ?_⟩
    · rw [latticeHom_torus hw hg hb h]
      refine (congrArg (Uq.latticeSpecialization.map f hroot hpair) ha).trans ?_
      refine Eq.trans ?_ (congrArg (Uq.latticeSpecialization.map f hroot hpair · * _) ht).symm
      rw [map_K, map_K, K_mul_K]
      congr 1
      simp only [map_nsmul, map_add]
      module
    · refine (congrArg (doubleWeights f) ha').trans ?_
      refine Eq.trans ?_ (congrArg (doubleWeights f · * _) ht').symm
      rw [torusPart_single, if_pos ⟨rfl, rfl⟩]
      simp only [doubleWeights, mapDomainAlgHom_apply, mapDomain_single, single_mul_single, one_mul]
      congr 1
      simp only [AddMonoidHom.neg_apply, AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, map_neg,
        map_nsmul, map_add]
      module
  have h₄ (p) (hp : latticeDegree R f w p = 0) (c : ℂ) : single p c ∈ S := by
    obtain ⟨n, y, m⟩ := p
    obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).1 hp
    have hx : f (2 • x) = y + Uq.rootSum R (G.cartan.wordWeight w m) := hx
    have h := S.smul_mem (S.mul_mem (S.mul_mem (h₁ n) (h₃ x)) (h₂ m)) c
    rw [single_mul_single, single_mul_single, smul_single] at h
    simpa [hx] using h
  rw [← AddMonoidAlgebra.sum_coeff_single z]
  exact S.sum_mem fun p hp => h₄ p ((mem_gradeBy_iff _ _ _ _).1 hz hp) _

/-- The `l`-centre is étale over the functions on `G`, on the monomials. -/
private theorem exists_formallyEtale_monomials [Module.Finite ℤ M] (hf : Function.Injective f)
    {N : ℕ} (hN : 0 < N) (hM : ∀ y, N • y ∈ f.range) :
    ∃ i : ClassicalFunctions G →ₐ[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ)),
      (∀ a, h.latticeHom (i a) = Uq.latticeSpecialization.map f hroot hpair (j a)) ∧
      (∀ a, torusPart M w (i a) = doubleWeights f (φ₀ a)) ∧
      i.toRingHom.FormallyEtale ∧ i.toRingHom.EssFiniteType := by
  classical
  have hι := Uq.latticeSpecialization.map_injective (k := ℂ) (ζ := q) f hroot hpair hf
  have hmem (a) := exists_latticeHom_eq hroot hpair hq hw hg hb h (hj.mem a)
  let i : ClassicalFunctions G →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ)) :=
    (AlgEquiv.ofInjective h.latticeHom h.latticeHom_injective).symm.toAlgHom.comp
      (((Uq.latticeSpecialization.map f hroot hpair).comp j).codRestrict h.latticeHom.range
        fun a => (hmem a).imp fun _ hz => hz.2)
  have hi (a) : h.latticeHom (i a) = Uq.latticeSpecialization.map f hroot hpair (j a) :=
    congrArg Subtype.val (AlgEquiv.apply_symm_apply
      (AlgEquiv.ofInjective h.latticeHom h.latticeHom_injective) _)
  have hi' : Function.Injective i := fun a a' haa => hj' (hι (by rw [← hi, ← hi, haa]))
  have hi0 (a) : i a ∈ gradeBy ℂ (latticeDegree R f w) 0 := by
    obtain ⟨z, hz, hza⟩ := hmem a
    rwa [h.latticeHom_injective ((hi a).trans hza.symm)]
  have hfrac (z) (hz : z ∈ gradeBy ℂ (latticeDegree R f w) 0) :
      ∃ t ∈ torusDenominators j φ₀, ∃ a, i a = i t * z ∧
        doubleWeights f (φ₀ a) = doubleWeights f (φ₀ t) * torusPart M w z := by
    obtain ⟨t, ht, a, ha, ha'⟩ :=
      exists_eq_mul_latticeHom hroot hpair hq hw hg hb h hj hj' hP hφ₀ hz
    exact ⟨t, ht, a, h.latticeHom_injective (by rw [map_mul, hi, hi, ha]), ha'⟩
  refine ⟨i, hi, fun a => ?_, ?_⟩
  · obtain ⟨t, ⟨x, -, -, hx⟩, a', ha, ha'⟩ := hfrac _ (hi0 a)
    rw [← map_mul] at ha
    rw [hi' ha, map_mul, map_mul] at ha'
    refine (IsUnit.of_mul_eq_one (single (-f (2 • x)) 1) ?_).mul_left_cancel ha'.symm
    rw [hx]
    simp [doubleWeights, single_mul_single, one_def]
  · let _ := i.toRingHom.toAlgebra
    have : IsScalarTower ℂ (ClassicalFunctions G)
        (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ))) :=
      .of_algebraMap_eq fun c => (i.commutes c).symm
    have : Finite (M ⧸ (f.comp (nsmulAddMonoidHom 2)).range) := by
      have := Module.Finite.of_surjective
        (QuotientAddGroup.mk' (f.comp (nsmulAddMonoidHom 2)).range).toIntLinearMap
        (QuotientAddGroup.mk'_surjective _)
      refine Module.finite_of_fg_torsion _ fun {y} => ?_
      obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective y
      obtain ⟨x, hx⟩ := hM y
      refine ⟨⟨(2 * N : ℕ), mem_nonZeroDivisors_of_ne_zero (by positivity)⟩, ?_⟩
      refine (natCast_zsmul _ _).trans ((QuotientAddGroup.eq_zero_iff _).2 ⟨x, ?_⟩)
      rw [AddMonoidHom.comp_apply, nsmulAddMonoidHom_apply, map_nsmul, hx]
      exact (mul_smul 2 N y).symm
    have h1 (y : M) : (single (0, y, 0) 1 * single (0, -y, 0) 1 :
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ))) = 1 := by
      rw [single_mul_single, Prod.mk_add_mk, Prod.mk_add_mk, add_neg_cancel, add_zero, mul_one]
      rfl
    refine formallyEtale_of_graded (gradeBy ℂ (latticeDegree R f w)) hi' (fun γ => ?_)
      (torusDenominators j φ₀) (fun t ht => ?_) hi0 fun z hz => ?_
    · obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective γ
      have hy (y : M) : single (0, y, 0) 1 ∈ gradeBy ℂ (latticeDegree R f w) (y : M ⧸ _) := by
        convert single_mem_gradeBy (latticeDegree R f w) (0, y, 0) (1 : ℂ)
        simp [latticeDegree]
      exact ⟨_, hy y, _, hy (-y), h1 y⟩
    · obtain ⟨x, -, hx, -⟩ := ht
      refine IsUnit.of_mul_eq_one (single (0, -f (2 • x), 0) 1) ((congrArg (· * _) ?_).trans (h1 _))
      exact h.latticeHom_injective ((hi t).trans (by
        rw [hx, latticeHom_torus hw hg hb h, map_K, smul_comm, map_nsmul]))
    · obtain ⟨t, ht, a, ha, -⟩ := hfrac z hz
      exact ⟨t, ht, a, ha⟩

end Monomials

variable (f) in
/-- **The `l`-centre `Z` of the quantum group of a covering is étale** over the functions on `G`,
with a restriction `π` of `Z` to the torus. -/
theorem exists_formallyEtale_powerCentre [Module.Free ℤ M] [Module.Finite ℤ M]
    (hf : Function.Injective f) {N : ℕ} (hN : 0 < N) (hM : ∀ y, N • y ∈ f.range)
    (hg : Uq.IsGoodValue G.cartan q) {P : HalfRMatrix G q}
    {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}
    (hj : P.IsClassicalMap hq j) (hj' : Function.Injective j) (hP : P.IsRMatrix)
    {φ₀ : ClassicalFunctions G →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}
    (hφ₀ : IsWeightTorus G φ₀) {Z : Type*} [CommRing Z] [Algebra ℂ Z]
    [Algebra Z (Uq.latticeSpecialization ℂ R q)]
    [IsScalarTower ℂ Z (Uq.latticeSpecialization ℂ R q)]
    (hZ : Function.Injective (algebraMap Z (Uq.latticeSpecialization ℂ R q)))
    (hZ' : ∀ x, x ∈ (algebraMap Z (Uq.latticeSpecialization ℂ R q)).range ↔
      x ∈ Submodule.span ℂ (Set.range fun p => monomial R G.isFiniteType hg hw (orderOf q • p))) :
    ∃ (i : ClassicalFunctions G →ₐ[ℂ] Z) (π : Z →ₐ[ℂ] AddMonoidAlgebra ℂ M),
      (∀ a, algebraMap Z _ (i a) = Uq.latticeSpecialization.map f hroot hpair (j a)) ∧
      (∀ a, π (i a) = AddMonoidAlgebra.mapDomain (fun x => -f (2 • x)) (φ₀ a)) ∧
      (∀ y z, algebraMap Z _ z = K ℂ R q (orderOf q • y) → π z = single y 1) ∧
      (∀ p z, p.1 ≠ 0 ∨ p.2.2 ≠ 0 →
        algebraMap Z _ z = monomial R G.isFiniteType hg hw (orderOf q • p) → π z = 0) ∧
      i.toRingHom.FormallyEtale ∧ i.toRingHom.EssFiniteType := by
  classical
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  have : NeZero (orderOf q) := ⟨Nat.ne_zero_of_lt hq.one_lt⟩
  have hR : Function.Injective (Uq.rootSum R) := by
    have := hf.comp (injective_rootSum_weightDatum G)
    rwa [show ⇑f ∘ Uq.rootSum G.weightDatum = Uq.rootSum R from funext (map_rootSum hroot)] at this
  obtain ⟨b, hb⟩ := Uq.latticeSpecialization.exists_basis_monomial (R := R) G.isFiniteType hg hw hR
  have h := Uq.latticeSpecialization.isCentralLattice_monomial G.isFiniteType hq.one_lt hq.odd
    hq.coprime hζ hg hw (Module.Free.chooseBasis ℤ M) hR b hb
  obtain ⟨i, hi, hi', he, hfin⟩ :=
    exists_formallyEtale_monomials hroot hpair hq hw hg hb h hj hj' hP hφ₀ hf hN hM
  let ι := IsScalarTower.toAlgHom ℂ Z (Uq.latticeSpecialization ℂ R q)
  let e := (AlgEquiv.ofInjective h.latticeHom h.latticeHom_injective).trans
    ((Subalgebra.equivOfEq _ ι.range (Subalgebra.ext fun x => by
      rw [← Subalgebra.mem_toSubmodule, h.range_latticeHom, hb]
      exact (hZ' x).symm)).trans (AlgEquiv.ofInjective ι hZ).symm)
  have he' (z) : algebraMap Z (Uq.latticeSpecialization ℂ R q) (e z) = h.latticeHom z :=
    congrArg Subtype.val ((AlgEquiv.ofInjective ι hZ).apply_symm_apply _)
  have hsymm {z} {p : (Fin w.length → ℕ) × M × (Fin w.length → ℕ)}
      (hz : algebraMap Z (Uq.latticeSpecialization ℂ R q) z = h.latticeHom (single p 1)) :
      torusPart M w (e.symm z) = if p.1 = 0 ∧ p.2.2 = 0 then single p.2.1 1 else 0 := by
    rw [e.symm_apply_eq.2 (hZ (hz.trans (he' _).symm)), torusPart_single]
  refine ⟨e.toAlgHom.comp i, (torusPart M w).comp e.symm.toAlgHom, fun a => (he' _).trans (hi a),
    fun a => (congrArg (torusPart M w) (e.symm_apply_apply (i a))).trans (hi' a), fun y z hz => ?_,
    fun p z hp hz => ?_, ?_⟩
  · exact (hsymm (hz.trans (latticeHom_torus hw hg hb h y).symm)).trans (if_pos ⟨rfl, rfl⟩)
  · refine (hsymm (hz.trans ?_)).trans (if_neg (by tauto))
    rw [h.latticeHom_single, one_smul, hb]
  · let _ := i.toRingHom.toAlgebra
    let _ := (e.toAlgHom.comp i).toRingHom.toAlgebra
    let e' : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × M × (Fin w.length → ℕ))
        ≃ₐ[ClassicalFunctions G] Z := { e with commutes' := fun _ => rfl }
    exact ⟨(Algebra.FormallyEtale.iff_of_equiv e').1 he,
      (Algebra.EssFiniteType.iff_of_algEquiv e').1 hfin⟩

end StatementNotions.GenusOne

end
