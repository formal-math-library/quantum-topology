/-
Finite-dimensional graded modules over a block with one red strand.
-/
import Canon.FoamCategories.Webster.Proofs.OneStrandSplit
import Canon.KLR.ModuleCategory
import Canon.KLR.UpperDerivedCategory
import Canon.Lemmas.SharedLemmasB.GradedQuotient
import Canon.Lemmas.FloerLinks.Webster.ModAbelian
import Canon.Lemmas.GradedModule.InduceFinite
import Canon.Lemmas.KLR.ModuleExamples

/-!
# Modules over a block with one red strand

The block `T^λ_ν` with one red strand is a quotient of the quiver Hecke algebra `R(ν)`. So its
finite-dimensional graded modules are a full subcategory of those of `R(ν)`: they are the modules
on which, for each sequence of black labels, the power of the first dot that `λ` prescribes is
zero. This compares `KLR.TensorProductAlgebra.FMod` with `KLRAlgebra.FMod`.

Everything here is a helper for proofs; no notion of the library is defined in this file.

## Main results

* `SharedLemmasB.OneRed.quotientMap`: the map from `R(ν)` onto `T^λ_ν`.
* `SharedLemmasB.OneRed.fullyFaithful`: restriction along the quotient map is fully faithful.
* `SharedLemmasB.OneRed.essImage_iff`: its essential image.
-/

noncomputable section

universe u v

open CategoryTheory GradedModuleCatB SharedLemmasB.GradedQuotient

namespace SharedLemmasB.OneRed

open FloerLinks.Webster FloerLinks.Webster.RedOrder
open KLRAlgebra (Seq idem dot)

variable {I : Type u} {C : QuantumGroup.CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} (hQ : KLR.IsParameterPolynomials C Q)
  (lam : Fin 1 → I → ℕ) (ν : Multiset I)

open Classical in
/-- **The quiver Hecke algebra maps onto the block with one red strand**: the red strand is put on
the left of a diagram. -/
def quotientMap : KLRAlgebra Q ν →ₐ[k] KLR.TensorProductAlgebra Q lam ν :=
  (KLR.TensorProductAlgebra.otherEquiv hQ lam (Multiset.toFinsupp_toMultiset ν)).symm.toAlgHom.comp
    ((fromKLR hQ.toOther lam _).comp
      (KLRAlgebra.otherEquiv (Multiset.toFinsupp_toMultiset ν) hQ).toAlgHom)

/-- The map is onto. -/
theorem quotientMap_surjective : Function.Surjective (quotientMap hQ lam ν) :=
  ((KLR.TensorProductAlgebra.otherEquiv hQ lam _).symm.surjective.comp
    (fromKLR_surjective _ lam _)).comp (KLRAlgebra.otherEquiv _ hQ).surjective

/-- The map keeps the degrees. -/
theorem quotientMap_mem (n : ℤ) (a : KLRAlgebra Q ν)
    (ha : a ∈ KLRAlgebra.grading C.pairing Q ν n) : quotientMap hQ lam ν a ∈
      KLR.TensorProductAlgebra.grading C.pairing (fun i => (C.d i : ℤ)) Q lam ν n :=
  KLR.TensorProductAlgebra.otherEquiv_symm_mem_grading hQ _
    (fromKLR_mem_degreePiece _ lam _ (KLRAlgebra.otherEquiv_mem_degreePiece _ hQ ha))

variable {ν}

variable {lam} in
/-- The triple whose red strand is on the left of a sequence. -/
def redFirst (i : Seq ν) : KLR.StendhalTriple lam ν := ⟨i, OrderHom.const _ 0⟩

/-- Black strands stand one place further on the right. -/
theorem blackPos_redFirst (i : Seq ν) (a : Fin (Multiset.card ν)) :
    KLR.StendhalTriple.blackPos (redFirst (lam := lam) i).kappa a = a + 1 := by
  simp [KLR.StendhalTriple.blackPos, KLR.StendhalTriple.kappaCount, redFirst]

/-- The word of this triple. -/
theorem word_redFirst (i : Seq ν) :
    (redFirst (lam := lam) i).word = none :: (List.ofFn i.1).map some := by
  refine List.ext_getElem? fun p => ?_
  rcases p with _ | p
  · exact KLR.StendhalTriple.getElem?_redPos (redFirst i) 0
  · rw [List.getElem?_cons_succ, List.getElem?_map]
    by_cases hp : p < Multiset.card ν
    · have h := KLR.StendhalTriple.getElem?_blackPos (redFirst (lam := lam) i) ⟨p, hp⟩
      rw [blackPos_redFirst] at h
      exact h.trans (congrArg (Option.map some) (i.ofFn_getElem? ⟨p, hp⟩)).symm
    · rw [List.getElem?_eq_none (by rw [KLR.StendhalTriple.length_word]; omega),
        List.getElem?_eq_none (by rw [List.length_ofFn]; omega)]
      rfl

/-- **The map puts the red strand on the left** of the vertical strands of a sequence. -/
theorem quotientMap_idem (i : Seq ν) :
    quotientMap hQ lam ν (idem Q i) = KLR.TensorProductAlgebra.idem Q lam (redFirst i) := by
  classical
  let hν := Multiset.toFinsupp_toMultiset ν
  show (KLR.TensorProductAlgebra.otherEquiv hQ lam hν).symm
    (fromKLR hQ.toOther lam _ (KLRAlgebra.otherEquiv hν hQ (idem Q i))) = _
  rw [AlgEquiv.symm_apply_eq, KLR.TensorProductAlgebra.otherEquiv_idem,
    KLRAlgebra.otherEquiv_idem, fromKLR, Canon.KLR.e, Canon.KLR.lift_mk]
  exact congrArg (Canon.TensorProductAlgebra.e hQ.toOther lam)
    (Canon.Stendhal.Triple.ext (word_redFirst lam i).symm)

/-- The map puts the red strand on the left of a dot. -/
theorem quotientMap_dot (a : Fin (Multiset.card ν)) (i : Seq ν) :
    quotientMap hQ lam ν (dot Q a i) =
      KLR.TensorProductAlgebra.mk Q lam (KLR.StendhalAlgebra.dot Q lam a (redFirst i)) := by
  classical
  let hν := Multiset.toFinsupp_toMultiset ν
  show (KLR.TensorProductAlgebra.otherEquiv hQ lam hν).symm
    (fromKLR hQ.toOther lam _ (KLRAlgebra.otherEquiv hν hQ (dot Q a i))) = _
  rw [AlgEquiv.symm_apply_eq]
  refine Eq.trans ?_ (KLR.TensorProductAlgebra.toOther_mk hQ hν _).symm
  rw [KLRAlgebra.otherEquiv_dot, map_mul, fromKLR, Canon.KLR.x, Canon.KLR.e, Canon.KLR.lift_mk,
    Canon.KLR.lift_mk, KLR.StendhalAlgebra.toOther_dot, map_mul, blackPos_redFirst]
  exact congrArg (_ * Canon.TensorProductAlgebra.e hQ.toOther lam ·)
    (Canon.Stendhal.Triple.ext (word_redFirst lam i).symm)

/-- The map puts the red strand on the left of a crossing. -/
theorem quotientMap_cross (a : Fin (Multiset.card ν - 1)) (i : Seq ν)
    (h : (redFirst (lam := lam) i).Adjacent a) : quotientMap hQ lam ν (KLRAlgebra.cross Q a i) =
      KLR.TensorProductAlgebra.mk Q lam (KLR.StendhalAlgebra.cross Q lam a (redFirst i) h) := by
  classical
  let hν := Multiset.toFinsupp_toMultiset ν
  show (KLR.TensorProductAlgebra.otherEquiv hQ lam hν).symm
    (fromKLR hQ.toOther lam _ (KLRAlgebra.otherEquiv hν hQ (KLRAlgebra.cross Q a i))) = _
  rw [AlgEquiv.symm_apply_eq]
  refine Eq.trans ?_ (KLR.TensorProductAlgebra.toOther_mk hQ hν _).symm
  rw [KLRAlgebra.otherEquiv_cross, map_mul, fromKLR, Canon.KLR.tau, Canon.KLR.e,
    Canon.KLR.lift_mk, Canon.KLR.lift_mk, KLR.StendhalAlgebra.toOther_cross, map_mul,
    blackPos_redFirst]
  exact congrArg (_ * Canon.TensorProductAlgebra.e hQ.toOther lam ·)
    (Canon.Stendhal.Triple.ext (word_redFirst lam i).symm)

/-- The image of a power of a dot on a sequence in the presentation by positions. -/
theorem otherEquiv_dot_pow {μ : I →₀ ℕ} (hν : Finsupp.toMultiset μ = ν) (i : Seq ν)
    (a : Fin (Multiset.card ν)) (n : ℕ) :
    KLRAlgebra.otherEquiv hν hQ (dot Q a i ^ n * idem Q i) =
      Canon.KLR.x hQ.toOther μ a.1 ^ n *
        Canon.KLR.e hQ.toOther (KLRAlgebra.seqEquivOther hν i) := by
  have hc : Commute (Canon.KLR.x hQ.toOther μ a.1)
    (Canon.KLR.e hQ.toOther (KLRAlgebra.seqEquivOther hν i)) := Canon.KLR.x_mul_e _ _ _
  have he : IsIdempotentElem (Canon.KLR.e hQ.toOther (KLRAlgebra.seqEquivOther hν i)) :=
    Canon.KLR.e_mul_self _ _
  rw [map_mul, map_pow, KLRAlgebra.otherEquiv_dot, KLRAlgebra.otherEquiv_idem, hc.mul_pow,
    mul_assoc, ← pow_succ, he.pow_succ_eq]

/-- The first label of a sequence that has a strand. -/
theorem ofFn_eq_cons (i : Seq ν) {a : Fin (Multiset.card ν)} (ha : a.1 = 0) :
    ∃ l, List.ofFn i.1 = i a :: l := by
  have h := i.ofFn_getElem? a
  rw [ha] at h
  rcases hw : List.ofFn i.1 with _ | ⟨c, l⟩
  · simp [hw] at h
  · rw [hw, List.getElem?_cons_zero, Option.some_inj] at h
    exact ⟨l, h ▸ rfl⟩

/-- **The modules that the kernel of the quotient map annihilates** are those on which the power of
the first dot given by the weight is zero. -/
theorem annihilated_iff (N : Type*) [AddCommGroup N] [Module (KLRAlgebra Q ν) N] :
    (∀ r, quotientMap hQ lam ν r = 0 → ∀ x : N, r • x = 0) ↔
      ∀ (i : Seq ν) (a : Fin (Multiset.card ν)), a.1 = 0 → ∀ x : N,
        (dot Q a i ^ lam 0 (i a) * idem Q i) • x = 0 := by
  classical
  let hν := Multiset.toFinsupp_toMultiset ν
  let ε := KLRAlgebra.otherEquiv hν hQ
  refine ⟨fun h i a ha x => h _ ?_ x, fun h r hr x => ?_⟩
  · obtain ⟨l, hl⟩ := ofFn_eq_cons i ha
    have h0 := fromKLR_firstDotRel hQ.toOther lam _
      ⟨rfl, KLRAlgebra.seqEquivOther hν i, i a, l, hl, rfl⟩
    show (KLR.TensorProductAlgebra.otherEquiv hQ lam hν).symm
      (fromKLR hQ.toOther lam _ (ε (dot Q a i ^ lam 0 (i a) * idem Q i))) = 0
    rw [otherEquiv_dot_pow, ha, h0, map_zero, map_zero]
  · let f : Canon.KLR.KLRAlgebra hQ.toOther (Multiset.toFinsupp ν) →+* AddMonoid.End N :=
      (Module.toAddMonoidEnd (KLRAlgebra Q ν) N).comp ε.symm.toRingEquiv.toRingHom
    have hf : ∀ ⦃a b⦄, firstDotRel hQ.toOther lam (Multiset.toFinsupp ν) a b → f a = f b := by
      rintro _ _ ⟨rfl, s, c, l, hs, rfl⟩
      obtain ⟨i, rfl⟩ := (KLRAlgebra.seqEquivOther hν).surjective s
      have hi : List.ofFn i.1 = c :: l := hs
      have hpos : 0 < Multiset.card ν := by
        have := congrArg List.length hi
        rw [List.length_ofFn, List.length_cons] at this
        omega
      obtain ⟨l', hl'⟩ := ofFn_eq_cons i (a := ⟨0, hpos⟩) rfl
      obtain ⟨rfl, -⟩ := List.cons.inj (hi.symm.trans hl')
      rw [map_zero]
      refine AddMonoidHom.ext fun x => ?_
      show ε.symm _ • x = 0
      rw [← otherEquiv_dot_pow hQ hν i ⟨0, hpos⟩, AlgEquiv.symm_apply_apply]
      exact h i _ rfl x
    have h1 : toOriginCyclotomic hQ.toOther lam (Multiset.toFinsupp ν) (ε r) = 0 := by
      refine (originEquiv hQ.toOther lam _).injective ?_
      rw [map_zero]
      exact (fromCyclotomicAlg_apply _).trans
        ((KLR.TensorProductAlgebra.otherEquiv hQ lam hν).symm.injective
          (hr.trans (map_zero _).symm))
    have h2 : RingQuot.lift ⟨f, hf⟩ (RingQuot.mkRingHom _ (ε r)) = f (ε r) :=
      RingQuot.lift_mkRingHom_apply f hf _
    have h3 : RingQuot.mkRingHom (firstDotRel hQ.toOther lam (Multiset.toFinsupp ν)) (ε r) = 0 := by
      rw [← RingQuot.mkAlgHom_coe k]
      exact h1
    rw [h3, map_zero] at h2
    have h4 : ε.symm (ε r) • x = 0 := (DFunLike.congr_fun h2 x).symm
    rwa [AlgEquiv.symm_apply_apply] at h4

section Categories

variable (C Q) (ν) [hQ : Fact (KLR.IsParameterPolynomials C Q)]

/-- **Restriction along the quotient map**, from the finite-dimensional graded modules over the
block with one red strand to those over the quiver Hecke algebra. -/
def inclusion : KLR.TensorProductAlgebra.FMod C.pairing (fun i => (C.d i : ℤ)) Q lam ν ⥤
    KLRAlgebra.FMod C.pairing Q ν :=
  have h : ∀ M : KLR.TensorProductAlgebra.FMod C.pairing (fun i => (C.d i : ℤ)) Q lam ν,
      isFiniteDimensional k _ ((restrict (quotientMap hQ.out lam ν).toRingHom.toNonUnitalRingHom
        (quotientMap_mem hQ.out lam ν)).obj M.obj) := fun M =>
    isFiniteDimensional_restrict _ (quotientMap_mem hQ.out lam ν)
      (fun c a => map_smul (quotientMap hQ.out lam ν) c a) M.obj M.property
  ObjectProperty.lift _ (ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ restrict _
    (quotientMap_mem hQ.out lam ν)) fun M => finite_of_isFiniteDimensional (h M)) h

/-- **The modules over the block with one red strand are a full subcategory** of the modules over
the quiver Hecke algebra. -/
def fullyFaithful : (inclusion C Q lam ν).FullyFaithful where
  preimage f := ⟨(restrictQuotientFullyFaithful (quotientMap_mem hQ.out lam ν)
    (quotientMap_surjective hQ.out lam ν)).preimage f.hom.hom⟩
  map_preimage _ := rfl
  preimage_map _ := rfl

/-- **They are the modules on which the power of the first dot given by the weight is zero**, for
each sequence of labels. -/
theorem essImage_iff (N : KLRAlgebra.FMod C.pairing Q ν) :
    (inclusion C Q lam ν).essImage N ↔
      ∀ (i : Seq ν) (a : Fin (Multiset.card ν)), a.1 = 0 → ∀ x : N.obj.obj,
        (dot Q a i ^ lam 0 (i a) * idem Q i) • x = 0 := by
  rw [← annihilated_iff hQ.out lam]
  constructor
  · rintro ⟨M, ⟨e⟩⟩ r hr x
    let e' := (ObjectProperty.ι _ ⋙ ObjectProperty.ι _).mapIso e
    have hx : e'.hom.1 (e'.inv.1 x) = x :=
      DFunLike.congr_fun (congrArg Subtype.val e'.inv_hom_id) x
    rw [← hx, ← map_smul]
    exact (congrArg _ (smul_restrict_eq_zero (quotientMap_mem hQ.out lam ν) M.obj hr _)).trans
      (map_zero _)
  · intro h
    obtain ⟨M, ⟨e⟩⟩ := exists_restrict_iso (quotientMap_mem hQ.out lam ν)
      (quotientMap_surjective hQ.out lam ν) N.obj.obj h
    have hM : isFiniteDimensional k _ M := isFiniteDimensional_of_restrict
      (quotientMap_mem hQ.out lam ν) (fun c => (quotientMap hQ.out lam ν).commutes c) M
      (isFiniteDimensional_of_mono e.hom N.property)
    exact ⟨⟨M, hM⟩, ⟨ObjectProperty.isoMk _ (ObjectProperty.isoMk _ e)⟩⟩

end Categories

end SharedLemmasB.OneRed

end
