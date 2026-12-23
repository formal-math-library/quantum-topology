import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Unramified.Field

/-!
# A coordinate at a smooth point of a curve
-/

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace StatementNotions.GromovWitten

section Dimension

/-- The closed points of the affine space of dimension `n` have height `n`. -/
theorem height_eq_of_isMaximal {k : Type*} [Field k] {n : ℕ} (P : Ideal (MvPolynomial (Fin n) k))
    [P.IsMaximal] : P.height = n := by
  induction n with
  | zero =>
    have := (Ideal.height_le_ringKrullDim_of_isPrime (I := P)).trans_eq
      MvPolynomial.ringKrullDim_of_isNoetherianRing
    rw [ringKrullDim_eq_zero_of_field, Nat.card_fin, Nat.cast_zero, add_zero] at this
    exact le_antisymm (WithBot.coe_le_coe.1 this) zero_le
  | succ n ih =>
    let e := (finSuccEquiv k n).toRingEquiv
    have : (P.comap e.symm).IsMaximal := Ideal.comap_isMaximal_of_equiv e.symm
    have : ((P.comap e.symm).under (MvPolynomial (Fin n) k)).IsMaximal :=
      Polynomial.isMaximal_comap_C_of_isJacobsonRing _
    rw [← RingEquiv.height_comap e.symm, Nat.cast_succ,
      ← ih ((P.comap e.symm).under (MvPolynomial (Fin n) k))]
    exact Polynomial.height_eq_height_add_one _ _

/-- An algebra that is flat over the affine space of dimension `n` has dimension at least `n`. -/
theorem le_ringKrullDim_of_flat {k A : Type*} [Field k] [CommRing A] [Nontrivial A] {n : ℕ}
    [Algebra (MvPolynomial (Fin n) k) A] [Algebra.FiniteType (MvPolynomial (Fin n) k) A]
    [Module.Flat (MvPolynomial (Fin n) k) A] : n ≤ ringKrullDim A := by
  obtain ⟨m, hm⟩ := Ideal.exists_maximal A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing (MvPolynomial (Fin n) k) A
  have : (m.under (MvPolynomial (Fin n) k)).IsMaximal := by
    let : Field (A ⧸ m) := Ideal.Quotient.field m
    have : Module.Finite (MvPolynomial (Fin n) k) (A ⧸ m) :=
      finite_of_finite_type_of_isJacobsonRing _ _
    have := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := MvPolynomial (Fin n) k)
      (⊥ : Ideal (A ⧸ m))
    rwa [IsScalarTower.algebraMap_eq _ A, ← Ideal.comap_comap, Ideal.Quotient.algebraMap_eq,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at this
  refine le_trans ?_ (Ideal.height_le_ringKrullDim_of_isPrime (I := m))
  rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (m.under (MvPolynomial (Fin n) k)) m,
    height_eq_of_isMaximal]
  exact WithBot.coe_le_coe.2 le_self_add

end Dimension

section Ring

variable {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A] [Algebra k A]
  [Algebra.FiniteType k A]

/-- A function has a value at each closed point. -/
theorem exists_sub_algebraMap_mem (m : Ideal A) [m.IsMaximal] (a : A) :
    ∃ c : k, a - algebraMap k A c ∈ m := by
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  obtain ⟨c, hc⟩ := (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := A ⧸ m)).2
    (Ideal.Quotient.mk m a)
  exact ⟨c, Ideal.Quotient.eq.1 hc.symm⟩

/-- The coordinates of an étale chart generate the ideal of a closed point near that point. -/
theorem exists_notMem_mul_mem_span {n : ℕ} (g : MvPolynomial (Fin n) k →ₐ[k] A)
    (hg : (g : MvPolynomial (Fin n) k →+* A).FormallyUnramified) (m : Ideal A) [m.IsMaximal] :
    ∃ c : Fin n → k, (∀ i, g (X i - C (c i)) ∈ m) ∧
      ∃ s ∉ m, ∀ a ∈ m, s * a ∈ Ideal.span (Set.range fun i => g (X i - C (c i))) := by
  choose c hc using fun i => exists_sub_algebraMap_mem (k := k) m (g (X i))
  have hc' (i) : g (X i - C (c i)) ∈ m := by
    rw [map_sub, ← MvPolynomial.algebraMap_eq, g.commutes]; exact hc i
  refine ⟨c, hc', ?_⟩
  set J := Ideal.span (Set.range fun i => g (X i - C (c i))) with hJ
  have hJm : J ≤ m := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hc' i)
  algebraize [(g : MvPolynomial (Fin n) k →+* A)]
  let : Algebra (MvPolynomial (Fin n) k) k := (eval c).toAlgebra
  have : IsScalarTower (MvPolynomial (Fin n) k) k (A ⧸ J) := .of_algebraMap_eq' <| by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · change Ideal.Quotient.mk J (g (C r)) = Ideal.Quotient.mk J (algebraMap k A (eval c (C r)))
      rw [eval_C, ← MvPolynomial.algebraMap_eq, g.commutes]
    · change Ideal.Quotient.mk J (g (X i)) = Ideal.Quotient.mk J (algebraMap k A (eval c (X i)))
      rw [eval_X, ← g.commutes, MvPolynomial.algebraMap_eq, Ideal.Quotient.eq, ← map_sub]
      exact Ideal.subset_span ⟨i, rfl⟩
  have : Algebra.FormallyUnramified k (A ⧸ J) :=
    .of_restrictScalars (MvPolynomial (Fin n) k) k (A ⧸ J)
  have : Module.Finite k (A ⧸ J) := Algebra.FormallyUnramified.finite_of_free k (A ⧸ J)
  have : IsArtinianRing (A ⧸ J) := isArtinian_of_tower k inferInstance
  have : IsReduced (A ⧸ J) := Algebra.FormallyUnramified.isReduced_of_field k (A ⧸ J)
  have := IsArtinianRing.isSemisimpleRing_of_isReduced (A ⧸ J)
  obtain ⟨I, hI⟩ := exists_isCompl (m.map (Ideal.Quotient.mk J))
  obtain ⟨a, ha, s, hs, has⟩ := Submodule.mem_sup.1
    ((hI.sup_eq_top ▸ Submodule.mem_top : (1 : A ⧸ J) ∈ m.map (Ideal.Quotient.mk J) ⊔ I))
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hm {b : A} : Ideal.Quotient.mk J b ∈ m.map (Ideal.Quotient.mk J) ↔ b ∈ m := by
    rw [← Ideal.mem_comap, Ideal.comap_map_mk hJm]
  refine ⟨s, fun h => ?_, fun b hb => ?_⟩
  · have := Ideal.add_mem _ ha (hm.2 h)
    rw [has, ← map_one (Ideal.Quotient.mk J), hm] at this
    exact Ideal.IsPrime.ne_top' (Ideal.eq_top_of_isUnit_mem _ this isUnit_one)
  · rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
    have : Ideal.Quotient.mk J s * Ideal.Quotient.mk J b ∈ m.map (Ideal.Quotient.mk J) ⊓ I :=
      ⟨Ideal.mul_mem_left _ _ (hm.2 hb), Ideal.mul_mem_right _ _ hs⟩
    rwa [hI.inf_eq_bot] at this

/-- If the ideal of a closed point is generated by `t` where `s` is invertible, then each function
there is constant modulo `t`. -/
theorem exists_eq_algebraMap_add_mul {m : Ideal A} [m.IsMaximal] {s t : A} (hs : s ∉ m)
    (ht : ∀ a ∈ m, s * a ∈ Ideal.span {t}) {B : Type*} [CommRing B] [Algebra A B] [Algebra k B]
    [IsScalarTower k A B] [IsLocalization.Away s B] (b : B) :
    ∃ (c : k) (h : B), b = algebraMap k B c + algebraMap A B t * h := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have : (m.map (algebraMap A B)).IsMaximal :=
    IsLocalization.isMaximal_of_isMaximal_disjoint s m inferInstance hs
  have : Algebra.FiniteType A B := IsLocalization.finiteType_of_monoid_fg (.powers s) B
  have : Algebra.FiniteType k B := .trans (S := A) ‹_› ‹_›
  obtain ⟨c, hc⟩ := exists_sub_algebraMap_mem (k := k) (m.map (algebraMap A B)) b
  have : m.map (algebraMap A B) ≤ Ideal.span {algebraMap A B t} := by
    refine Ideal.map_le_iff_le_comap.2 fun a ha => ?_
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (ht a ha)
    have hu := IsLocalization.Away.algebraMap_isUnit (S := B) s
    rw [Ideal.mem_comap, ← Ideal.unit_mul_mem_iff_mem _ hu, ← map_mul, ← hh, map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  obtain ⟨h, hh⟩ := Ideal.mem_span_singleton'.1 (this hc)
  exact ⟨c, h, by rw [mul_comm, hh]; ring⟩

end Ring

/-- A reduced scheme over an algebraically closed field has smooth affine charts in each nonempty
open subset. -/
theorem exists_isStandardSmooth {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsReduced X] {U : X.Opens}
    (hU : (U : Set X).Nonempty) :
    ∃ V : X.Opens, IsAffineOpen V ∧ V ≤ U ∧ (V : Set X).Nonempty ∧
      ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom.IsStandardSmooth := by
  obtain ⟨x, hx, hxU⟩ := f.dense_smoothLocus_of_perfectField.inter_open_nonempty U U.2 hU
  let W : X.Opens := U ⊓ f.smoothLocus
  have : Smooth (W.ι ≫ f) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    exact fun y _ => y.2.2
  obtain ⟨T, hT, V, hV, hxV, e, h⟩ := Smooth.exists_isStandardSmooth (W.ι ≫ f) ⟨x, hx, hxU⟩
  obtain rfl : T = ⊤ := eq_top_iff.2 fun y _ => by
    rw [Subsingleton.elim (α := PrimeSpectrum k) y ((W.ι ≫ f) ⟨x, hx, hxU⟩)]
    exact e hxV
  refine ⟨W.ι ''ᵁ V, hV.image_of_isOpenImmersion W.ι, ?_, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2.1
  · exact ⟨_, ⟨x, hx, hxU⟩, hxV, rfl⟩
  · have he : V ≤ W.ι ⁻¹ᵁ (W.ι ''ᵁ V) := (Scheme.Hom.preimage_image_eq _ _).ge
    rw [← Scheme.Hom.appLE_comp_appLE W.ι f ⊤ (W.ι ''ᵁ V) V le_top he] at h
    have : IsIso (W.ι.appLE (W.ι ''ᵁ V) V he) := by
      rw [Scheme.Opens.ι_appLE]
      exact inferInstanceAs (IsIso (X.presheaf.map (𝟙 (.op (W.ι ''ᵁ V)))))
    rw [CommRingCat.hom_comp, RingHom.isStandardSmooth_respectsIso.cancel_right_isIso] at h
    rwa [CommRingCat.hom_comp, RingHom.isStandardSmooth_respectsIso.cancel_left_isIso]

/-- A reduced curve over an algebraically closed field has a coordinate `t` at some closed point
`q` of each nonempty open subset: near `q` it vanishes at `q` only, and each function is constant
modulo `t`. -/
theorem exists_coordinate {k : Type u} [Field k] [IsAlgClosed k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IsReduced X] [PreconnectedSpace X]
    [Nontrivial X] (hX : topologicalKrullDim X ≤ 1) {U : X.Opens} (hU : (U : Set X).Nonempty) :
    ∃ (V : X.Opens) (q : X) (t : Γ(X, V)), IsAffineOpen V ∧ V ≤ U ∧ q ∈ V ∧ IsClosed {q} ∧
      (X.basicOpen t : Set X) = (V : Set X) \ {q} ∧ t ∈ nonZeroDivisors Γ(X, V) ∧
      ∀ b : Γ(X, V), ∃ (c : k) (h : Γ(X, V)),
        b = ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ V le_top).hom c + t * h := by
  obtain ⟨W, hW, hWU, ⟨x, hx⟩, h⟩ := exists_isStandardSmooth f hU
  let : Algebra k Γ(X, W) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ W le_top).hom.toAlgebra
  obtain ⟨n, g, hg, hg'⟩ := h.exists_etale_mvPolynomial
  let g' : MvPolynomial (Fin n) k →ₐ[k] Γ(X, W) := { g with commutes' := DFunLike.congr_fun hg }
  obtain ⟨hgF, hgU, hgP⟩ := RingHom.Etale.iff_flat_and_formallyUnramified.1 hg'
  algebraize [g]
  have : IsScalarTower k (MvPolynomial (Fin n) k) Γ(X, W) := .of_algebraMap_eq' hg.symm
  have : Algebra.FiniteType k Γ(X, W) :=
    .trans (S := MvPolynomial (Fin n) k) inferInstance inferInstance
  have key (y : Spec Γ(X, W)) (a : Γ(X, W)) : hW.fromSpec y ∈ X.basicOpen a ↔ a ∉ y.asIdeal := by
    change y ∈ hW.fromSpec ⁻¹ᵁ X.basicOpen a ↔ _
    rw [hW.fromSpec_preimage_basicOpen]
    rfl
  have hxy : ∀ x ∈ W, ∃ y, hW.fromSpec y = x := fun x hx => hW.range_fromSpec.ge hx
  obtain ⟨y, rfl⟩ := hxy x hx
  have : Nontrivial Γ(X, W) :=
    ⟨0, 1, fun h => y.2.ne_top ((Ideal.eq_top_iff_one _).2 (h ▸ zero_mem _))⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal Γ(X, W)
  obtain ⟨c, hc, s, hs, hsm⟩ := exists_notMem_mul_mem_span g' hgU m
  have hn : n ≤ 1 := by
    have h₁ := le_ringKrullDim_of_flat (k := k) (A := Γ(X, W)) (n := n)
    have h₂ : ringKrullDim Γ(X, W) ≤ 1 :=
      (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).symm.trans_le
        (hW.fromSpec.isOpenEmbedding.isInducing.topologicalKrullDim_le.trans hX)
    exact_mod_cast h₁.trans h₂
  let q : Spec Γ(X, W) := ⟨m, hm.isPrime⟩
  have hq : IsClosed {hW.fromSpec q} := by
    have := LocallyOfFiniteType.jacobsonSpace f
    refine isClosed_singleton_of_isLocallyClosed_singleton ?_
    rw [← Set.image_singleton]
    have he := hW.fromSpec.isOpenEmbedding
    exact (((PrimeSpectrum.isClosed_singleton_iff_isMaximal q).2 hm).isLocallyClosed).image
      he.isInducing he.isOpen_range.isLocallyClosed
  have hqs {y : Spec Γ(X, W)} (hy : s ∉ y.asIdeal) (h : ∀ i, g' (.X i - C (c i)) ∈ y.asIdeal) :
      y = q := by
    refine PrimeSpectrum.ext (hm.eq_of_le y.2.ne_top fun a ha => ?_).symm
    refine (y.2.mem_or_mem ?_).resolve_left hy
    exact Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact h i) (hsm a ha)
  have hV := hW.isLocalization_basicOpen s
  obtain rfl | rfl : n = 0 ∨ n = 1 := by lia
  · have h : (X.basicOpen s : Set X) = {hW.fromSpec q} := by
      refine Set.Subset.antisymm (fun x hx => ?_) (Set.singleton_subset_iff.2 ((key q s).2 hs))
      obtain ⟨y, rfl⟩ := hxy x (X.basicOpen_le s hx)
      rw [hqs ((key y s).1 hx) fun i => i.elim0]
      rfl
    have := IsClopen.eq_univ ⟨hq, h ▸ (X.basicOpen s).2⟩ (Set.singleton_nonempty _)
    exact (Set.nontrivial_univ.not_subsingleton (this ▸ Set.subsingleton_singleton)).elim
  · set t := g' (.X 0 - C (c 0))
    have ht : Set.range (fun i => g' (.X i - C (c i))) = {t} := Set.range_unique
    refine ⟨X.basicOpen s, hW.fromSpec q, algebraMap _ _ t, hW.basicOpen s,
      (X.basicOpen_le s).trans hWU, (key q s).2 hs, hq, ?_, ?_, fun b => ?_⟩
    · refine (congrArg _ (X.basicOpen_res t _)).trans (Set.ext fun x => ?_)
      refine and_congr_right fun hx => ?_
      obtain ⟨y, rfl⟩ := hxy x (X.basicOpen_le s hx)
      refine (key y t).trans (not_congr ⟨fun h => ?_, fun h => ?_⟩)
      · rw [hqs ((key y s).1 hx) fun i => by rwa [Subsingleton.elim i 0]]
        rfl
      · rw [hW.fromSpec.isOpenEmbedding.injective h]
        exact hc 0
    · refine IsLocalization.nonZeroDivisors_le_comap (.powers s) _ ?_
      have h₀ : (.X 0 - C (c 0) : MvPolynomial (Fin 1) k) ≠ 0 := fun h => by
        simpa using congrArg (eval fun _ => c 0 + 1) h
      have := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := Γ(X, W))
        (mem_nonZeroDivisors_of_ne_zero h₀)
      refine mem_nonZeroDivisors_iff_right.2 fun b hb => this.right_eq_zero_of_smul ?_
      rw [Algebra.smul_def, mul_comm]
      exact hb
    · let : Algebra k Γ(X, X.basicOpen s) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appLE ⊤ (X.basicOpen s) le_top).hom.toAlgebra
      have : IsScalarTower k Γ(X, W) Γ(X, X.basicOpen s) := .of_algebraMap_eq' <|
        congrArg (fun φ => ((Scheme.ΓSpecIso (.of k)).inv ≫ φ).hom)
          (f.appLE_map (U := ⊤) le_top (homOfLE (X.basicOpen_le s)).op).symm
      exact exists_eq_algebraMap_add_mul hs (ht ▸ hsm) b

end StatementNotions.GromovWitten
