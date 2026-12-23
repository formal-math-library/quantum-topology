import Canon.Lemmas.GeometricCanonicalBasis.Finiteness.FiniteCohomology
import Canon.Lemmas.Supplements.EtaleCohomology.Coordinates
import Canon.Lemmas.Supplements.EtaleCohomology.FiniteCovers
import Canon.Lemmas.Supplements.EtaleCohomology.Frames

/-!
# Finite cohomology of general linear groups

Let `k` be an algebraically closed field and `N` an integer that is invertible in `k`. The
cohomology of `N`-th roots of unity of a product of general linear groups over `k` is finite.

For the proof we free the columns of the matrices one after the other. Where an entry of a new
column is invertible, an elimination removes this column and gives a product with lines and
punctured lines. These open parts cover the group.

## Main definitions

* `EtaleCohomology.IsUniversalFrame K f M`: universal families of matrices with the property
  `IsFrame K`.
* `EtaleCohomology.GeneralLinearAlgebra n k`: the functions on a product of general linear groups.

## Main results

* `EtaleCohomology.IsUniversalFrame.hasFiniteClasses`: finiteness over an algebra with finite
  cohomology.
* `EtaleCohomology.hasFiniteClasses_generalLinearAlgebra`: finiteness for the groups.
-/

universe u v

open CategoryTheory StatementNotions StatementNotions.EtaleCohomology
open ComparisonTheorems.GeometricCanonicalBasis (HasClassesLE hasClassesLE_one_iff
  exists_hasClassesLE_zero)

namespace Supplements.EtaleCohomology

section UniversalFrame

variable {c : Type*} {n : c → Type*} [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {k : Type u}
  [CommRing k] {D E : CommAlgCat.{u} k} {K : Set (Σ i, n i)} {f : D →ₐ[k] E}
  {M : ∀ i, Matrix (n i) (n i) E}

variable (K f M) in
/-- The homomorphism `D → E` and the family of matrices over `E` are universal among the pairs of a
homomorphism `D → B` and a family of matrices over `B` with the property `IsFrame K`. -/
structure IsUniversalFrame : Prop where
  isFrame : IsFrame K M
  existsUnique (B : CommAlgCat.{u} k) (g : D →ₐ[k] B) {M' : ∀ i, Matrix (n i) (n i) B}
    (h : IsFrame K M') : ∃! e : E →ₐ[k] B, e.comp f = g ∧ ∀ i, (M i).map e = M' i

/-- **Elimination**: where the entries in `S` of the column `j` are invertible, one of them
removes this column. -/
theorem IsUniversalFrame.exists_localization [DecidableEq c] {i : c} {j p : n i} (hj : ⟨i, j⟩ ∉ K)
    (hp : ⟨i, p⟩ ∈ insert ⟨i, j⟩ K) (h : IsUniversalFrame (insert ⟨i, j⟩ K) f M)
    {S : Set (n i)} (hpS : p ∈ S) {D' : CommAlgCat.{u} k} {d : D →ₐ[k] D'} {v : n i → D'}
    (hv : ∀ s ∈ S, IsUnit (v s))
    (hd : ∀ (B : CommAlgCat.{u} k) (f : D →ₐ[k] B) (y : n i → B), (∀ s ∈ S, IsUnit (y s)) →
      ∃! g : D' →ₐ[k] B, g.comp d = f ∧ ∀ s, g (v s) = y s)
    {a : E} (ha : ∀ (B : CommAlgCat.{u} k) (g : E →ₐ[k] B),
      IsUnit (g a) ↔ ∀ s ∈ S, IsUnit (g (M i s j))) :
    ∃ (f' : D' →ₐ[k] Localization.Away a) (M' : ∀ i, Matrix (n i) (n i) (Localization.Away a)),
      IsUniversalFrame (E := .of k (Localization.Away a)) K f' M' := by
  let e₀ : E →ₐ[k] Localization.Away a := Algebra.algHom k E _
  let w s := e₀ (M i s j)
  have hw : ∀ s ∈ S, IsUnit (w s) :=
    (ha (.of k (Localization.Away a)) e₀).1 (IsLocalization.Away.algebraMap_isUnit a)
  obtain ⟨f', ⟨hf, hfv⟩, -⟩ := hd (.of k (Localization.Away a)) (e₀.comp f) w hw
  obtain ⟨M', hM'⟩ : ∃ M', pivot p j w * M' = fun i ↦ (M i).map e₀ := by
    obtain ⟨u, hu⟩ := isUnit_pivot (j := j) (hw p hpS)
    exact ⟨_, hu ▸ u.mul_inv_cancel_left _⟩
  refine ⟨f', M', (isFrame_iff_pivot_mul hj hp (hw p hpS)).2 ⟨?_, ?_⟩, fun B g N hN ↦ ?_⟩
  · rw [hM']
    exact h.isFrame.map e₀.toRingHom
  · rw [hM']
    rfl
  · let y s := g (v s)
    have hy : ∀ s ∈ S, IsUnit (y s) := fun s hs ↦ (hv s hs).map g
    replace hN := (isFrame_iff_pivot_mul hj hp (hy p hpS)).1 hN
    obtain ⟨e, ⟨he, heM⟩, huniq⟩ := h.existsUnique B (g.comp d) hN.1
    have hey s : e (M i s j) = y s := by
      rw [← congr_fun hN.2 s, ← heM]
      rfl
    have hea : IsUnit (e a) := (ha B e).2 fun s hs ↦ hey s ▸ hy s hs
    let e' : Localization.Away a →ₐ[k] B := IsLocalization.Away.liftAlgHom a hea
    have he' : e'.comp e₀ = e := AlgHom.ext (IsLocalization.Away.lift_eq a hea)
    have hM₀ (u : Localization.Away a →ₐ[k] B) (hu : ∀ s, u (w s) = y s) :
        (fun i ↦ (M i).map (u.comp e₀)) = pivot p j y * fun i ↦ (M' i).map u := by
      rw [← show u ∘ w = y from funext hu]
      ext1 i
      have := congr_arg (Matrix.map · u) (congr_fun hM' i)
      refine this.symm.trans ((Matrix.map_mul (f := u.toRingHom)).trans ?_)
      exact congr_arg (· * (M' i).map u) (map_pivot u.toRingHom i)
    have hew s : e' (w s) = y s := (DFunLike.congr_fun he' _).trans (hey s)
    refine ⟨e', ⟨(hd B (g.comp d) y hy).unique ⟨?_, fun s ↦ ?_⟩ ⟨rfl, fun s ↦ rfl⟩, ?_⟩,
      fun u ⟨hu, hu'⟩ ↦ ?_⟩
    · rw [AlgHom.comp_assoc, hf, ← AlgHom.comp_assoc, he', he]
    · exact (congr_arg e' (hfv s)).trans (hew s)
    · have h₁ := hM₀ e' hew
      rw [he', funext heM] at h₁
      exact congr_fun ((isUnit_pivot (hy p hpS)).mul_left_cancel h₁).symm
    · have huw s : u (w s) = y s := (congr_arg u (hfv s)).symm.trans (DFunLike.congr_fun hu _)
      refine IsLocalization.algHom_ext (.powers a) (.trans ?_ he'.symm)
      exact huniq _ ⟨(congr_arg u.comp hf).symm.trans (congr_arg (AlgHom.comp · d) hu),
        congr_fun ((hM₀ u huw).trans (congr_arg _ (funext hu')))⟩

end UniversalFrame

section Finiteness

variable {k : Type u} [Field k] [IsAlgClosed k] {J : UnitsResolution.{u, v} k} {N : ℕ}
  (hN : (N : k) ≠ 0)

include hN

/-- **Finiteness for universal matrices**: if the cohomology of `D` is finite, so is that of an
algebra over `D` with a universal family of matrices. -/
theorem IsUniversalFrame.hasFiniteClasses {c : Type*} {n : c → Type*} [DecidableEq c]
    [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)] {K : Finset (Σ i, n i)} {D E : CommAlgCat.{u} k}
    {f : D →ₐ[k] E} {M : ∀ i, Matrix (n i) (n i) E} (h : IsUniversalFrame K f M)
    (hD : HasFiniteClasses (J.torsionComplex N) D) : HasFiniteClasses (J.torsionComplex N) E := by
  induction K using Finset.induction_on generalizing D E with
  | empty =>
    rw [Finset.coe_empty] at h
    obtain ⟨e, ⟨he, -⟩, -⟩ := h.existsUnique D (.id k D) (M' := 1) ⟨isUnit_one, fun _ _ ↦ rfl⟩
    have hM i : M i = 1 := Matrix.ext fun p q ↦ congr_fun (h.isFrame.col_eq ⟨i, q⟩ (by simp)) p
    have : f.comp e = .id k E := (h.existsUnique E f h.isFrame).unique
      ⟨by rw [AlgHom.comp_assoc, he, AlgHom.comp_id], fun i ↦ by
        rw [hM, Matrix.map_one _ (map_zero _) (map_one _)]⟩ ⟨rfl, fun _ ↦ rfl⟩
    exact hD.of_iso (CommAlgCat.isoMk (.ofAlgHom f e this he))
  | insert s K hs ih =>
    obtain ⟨i, j⟩ := s
    rw [Finset.coe_insert] at h
    refine hasFiniteClasses_of_span_eq_top isBoundedFlasque_torsionComplex (Set.toFinite _)
      (h.isFrame.span_eq_top (Set.mem_insert _ _)) (M := {a | ∃ S : Set (n i), S.Nonempty ∧
        (∀ p ∈ S, ⟨i, p⟩ ∈ insert ⟨i, j⟩ (K : Set (Σ i, n i))) ∧
        ∀ (B : CommAlgCat.{u} k) (g : E →ₐ[k] B), IsUnit (g a) ↔ ∀ s ∈ S, IsUnit (g (M i s j))})
      ?_ ?_ ?_
    · rintro _ ⟨p, hp, rfl⟩
      exact ⟨{p}, Set.singleton_nonempty p, by simpa using hp, by simp⟩
    · rintro a ⟨S, hS, hS', ha⟩ _ ⟨p, hp, rfl⟩
      exact ⟨insert p S, Set.insert_nonempty _ _, Set.forall_insert_of_forall hS' hp,
        by simp [ha, and_comm]⟩
    · rintro a ⟨S, ⟨p, hpS⟩, hS', ha⟩
      obtain ⟨D', d, v, hD', hv, hd⟩ := exists_coordinates hN hD S Finset.univ
      obtain ⟨f', M', h'⟩ := h.exists_localization hs (hS' p hpS) hpS (by simpa using hv)
        (by simpa using hd) ha
      exact ih h' hD'

theorem hasFiniteClasses_self : HasFiniteClasses (J.torsionComplex N) (.of k k) := by
  have : NeZero N := ⟨fun h ↦ hN (by rw [h, Nat.cast_zero])⟩
  have h {n : ℤ} (hn : n ≠ -1) : HasClassesLE (J.torsionComplex N) n 1 (.of k k) :=
    hasClassesLE_one_iff.2 (isExactAt_torsionComplex_of_isTorsionAcyclic
      (J.isTorsionAcyclic_of_hasEtaleSections (NeZero.ne N) hN.isUnit) hn)
  refine ⟨fun n ↦ ?_, 0, fun n hn ↦ h (by omega)⟩
  obtain rfl | hn := eq_or_ne n (-1)
  · exact exists_hasClassesLE_zero J k
  · exact ⟨1, h hn⟩

end Finiteness

section GeneralLinear

open MvPolynomial

variable {c : Type} (n : c → Type) [Fintype c] [∀ i, Fintype (n i)] [∀ i, DecidableEq (n i)]
  (k : Type u)

/-- The algebra of functions on a product of general linear groups. -/
abbrev GeneralLinearAlgebra [CommRing k] : Type u :=
  Localization.Away (∏ i, (Matrix.of fun p q ↦ (X ⟨i, p, q⟩ : MvPolynomial (Σ i, n i × n i) k)).det)

theorem isUniversalFrame_generalLinearAlgebra [CommRing k] :
    IsUniversalFrame (D := .of k k) (E := .of k (GeneralLinearAlgebra n k)) Set.univ
      (Algebra.ofId k _) fun i ↦ (Matrix.of fun p q ↦ X ⟨i, p, q⟩).map
        (algebraMap (MvPolynomial (Σ i, n i × n i) k) _) where
  isFrame := by
    refine ⟨Pi.isUnit_iff.2 fun i ↦ (Matrix.isUnit_iff_isUnit_det _).2 ?_, fun _ h ↦ (h ⟨⟩).elim⟩
    have h := IsLocalization.Away.algebraMap_isUnit (S := GeneralLinearAlgebra n k)
      (∏ i, (Matrix.of fun p q ↦ (X ⟨i, p, q⟩ : MvPolynomial (Σ i, n i × n i) k)).det)
    rw [map_prod, IsUnit.prod_univ_iff] at h
    exact (congr_arg IsUnit (RingHom.map_det ..)).mp (h i)
  existsUnique B f {M} hM := by
    let φ : MvPolynomial (Σ i, n i × n i) k →ₐ[k] B := aeval fun s ↦ M s.1 s.2.1 s.2.2
    have hφ : IsUnit (φ (∏ i, (Matrix.of fun p q ↦ X ⟨i, p, q⟩).det)) := by
      rw [map_prod, IsUnit.prod_univ_iff]
      intro i
      rw [AlgHom.map_det]
      convert! (Matrix.isUnit_iff_isUnit_det _).1 (hM.isUnit.apply i)
      ext p q
      exact aeval_X ..
    let e : GeneralLinearAlgebra n k →ₐ[k] B := IsLocalization.Away.liftAlgHom _ hφ
    have he i : ((Matrix.of fun p q ↦ X ⟨i, p, q⟩).map
        (algebraMap (MvPolynomial (Σ i, n i × n i) k) (GeneralLinearAlgebra n k))).map e = M i := by
      ext p q
      exact (IsLocalization.Away.lift_eq _ hφ _).trans (aeval_X ..)
    exact ⟨e, ⟨Algebra.ext_id .., he⟩, fun u ⟨_, hu⟩ ↦
      Localization.algHom_ext _ (MvPolynomial.algHom_ext fun s ↦
        congr_fun₂ ((hu s.1).trans (he s.1).symm) s.2.1 s.2.2)⟩

variable {k}

/-- **Finiteness for general linear groups**: the cohomology of roots of unity of a product of
general linear groups is finite. -/
theorem hasFiniteClasses_generalLinearAlgebra [Field k] [IsAlgClosed k]
    {J : UnitsResolution.{u, v} k} {N : ℕ} (hN : (N : k) ≠ 0) :
    HasFiniteClasses (J.torsionComplex N) (.of k (GeneralLinearAlgebra n k)) := by
  classical
  have h := isUniversalFrame_generalLinearAlgebra n k
  rw [← Finset.coe_univ] at h
  exact h.hasFiniteClasses hN (hasFiniteClasses_self hN)

end GeneralLinear

end Supplements.EtaleCohomology
