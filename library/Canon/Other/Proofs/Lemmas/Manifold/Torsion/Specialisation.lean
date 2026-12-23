import Canon.Other.Proofs.Manifold.Torsion.ChainComplex
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Specialisation of the torsion of a based chain complex

A based complex over a domain whose homology is killed, degree by degree, by elements that a
homomorphism to a field does not send to zero is acyclic over that field. An acyclic complex over
such a field is acyclic over every field into which the domain embeds, and the two torsions are
the images of one fraction of the domain.
-/

noncomputable section

namespace Canon

namespace BasedChainComplex

open Matrix Module

variable {R S : Type*} [CommRing R] [CommRing S]

variable {F K : Type*} [Field F] [Field K] {C : BasedChainComplex R}

/-- If in every degree some element, not killed by a homomorphism to a field, sends all cycles to
boundaries, then the complex is acyclic over that field. -/
theorem isAcyclic_baseChange_of_smul_mem_boundaries (f : R →+* F)
    (h : ∀ i, ∃ a, f a ≠ 0 ∧ ∀ z ∈ C.cycles i, a • z ∈ C.boundaries i) :
    (C.baseChange f).IsAcyclic := by
  have key : ∀ i {m : ℕ} (a : R) (Q : Matrix (Fin (C.rank i)) (Fin m) R),
      (∀ k, (fun l => Q l k) ∈ C.cycles i) →
      (∀ z ∈ C.cycles i, a • z ∈ C.boundaries i) →
      ∃ S' : Matrix (Fin (C.rank (i + 1))) (Fin m) R, C.differential i * S' = a • Q := by
    intro i m a Q hQ ha
    choose v hv using fun k => LinearMap.mem_range.mp (ha _ (hQ k))
    refine ⟨Matrix.of fun l k => v k l, ?_⟩
    ext l k
    exact congrFun (hv k) l
  have hS : ∀ i, ∃ (a : R) (S' : Matrix (Fin (C.rank (i + 1))) (Fin (C.rank i)) R),
      f a ≠ 0 ∧ C.differential i * S' * C.differential i = a • C.differential i ∧
      ∀ z : Fin (C.rank i) → F, z ∈ (C.baseChange f).cycles i →
        f a • z = (C.differential i * S').map f *ᵥ z := by
    intro i
    induction i with
    | zero =>
      obtain ⟨a, ha, hz⟩ := h 0
      obtain ⟨S', hS'⟩ := key 0 a (1 : Matrix (Fin (C.rank 0)) (Fin (C.rank 0)) R)
        (fun k => Submodule.mem_top) hz
      refine ⟨a, S', ha, by rw [hS', Matrix.smul_mul, Matrix.one_mul], fun z _ => ?_⟩
      rw [hS', Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_one f f.map_zero f.map_one,
        Matrix.smul_mulVec, one_mulVec]
    | succ i ih =>
      obtain ⟨A, S₀, hA, h₀, -⟩ := ih
      obtain ⟨a, ha, hz⟩ := h (i + 1)
      set Q : Matrix (Fin (C.rank (i + 1))) (Fin (C.rank (i + 1))) R :=
        A • 1 - S₀ * C.differential i with hQdef
      have hQ : ∀ k, (fun l => Q l k) ∈ C.cycles (i + 1) := by
        intro k
        have h1 : C.differential i * Q = 0 := by
          rw [hQdef, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← Matrix.mul_assoc, h₀,
            sub_self]
        exact funext fun l => congrFun (congrFun h1 l) k
      obtain ⟨S', hS'⟩ := key (i + 1) a Q hQ hz
      refine ⟨a * A, S', by rw [map_mul]; exact mul_ne_zero ha hA, ?_, fun z hzc => ?_⟩
      · rw [hS', hQdef, Matrix.smul_mul, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul,
          Matrix.mul_assoc, C.differential_mul, Matrix.mul_zero, sub_zero, smul_smul]
      · have hd : (C.differential i).map f *ᵥ z = 0 := hzc
        rw [hS', hQdef, smul_sub, smul_smul, Matrix.map_sub f (map_sub f),
          Matrix.map_smul' _ _ _ (map_mul f), Matrix.map_smul' _ _ _ (map_mul f),
          Matrix.map_one f f.map_zero f.map_one, Matrix.map_mul, Matrix.sub_mulVec,
          Matrix.smul_mulVec, Matrix.smul_mulVec, one_mulVec, ← mulVec_mulVec, hd, mulVec_zero,
          smul_zero, sub_zero]
  intro i
  obtain ⟨a, S', ha, -, hz⟩ := hS i
  refine Submodule.Quotient.subsingleton_iff.mpr (Submodule.eq_top_iff'.mpr fun z => ?_)
  refine (Submodule.smul_mem_iff _ ha).mp ⟨S'.map f *ᵥ (z.1 : Fin (C.rank i) → F), ?_⟩
  change (C.differential i).map f *ᵥ (S'.map f *ᵥ (z.1 : Fin (C.rank i) → F)) =
    f a • (z.1 : Fin (C.rank i) → F)
  exact ((hz _ z.2).trans ((congrArg (· *ᵥ (z.1 : Fin (C.rank i) → F)) Matrix.map_mul).trans
    (mulVec_mulVec _ _ _).symm)).symm

/-- The boundary of a standard vector commutes with extension of scalars. -/
theorem map_d_single (φ : R →+* S) (i : ℕ) (k : Fin (C.rank (i + 1))) :
    (fun l => φ (C.d i (Pi.single k 1) l)) = (C.baseChange φ).d i (Pi.single k 1) := by
  ext l
  change φ ((C.differential i *ᵥ Pi.single k 1) l) =
    ((C.differential i).map φ *ᵥ (Pi.single k 1 : Fin (C.rank (i + 1)) → S)) l
  simp

/-- A fraction whose numerator and denominator are both kept non-zero computes an alternating
product of powers `±1` under two homomorphisms to fields. -/
theorem exists_prod_zpow_eq_div (f : R →+* F) (g : R →+* K) (hg : Function.Injective g)
    (δ : ℕ → R) (hδ : ∀ i, f (δ i) ≠ 0) (n : ℕ) :
    ∃ a b : R, f a ≠ 0 ∧ f b ≠ 0 ∧
      (∏ i ∈ Finset.range n, f (δ i) ^ ((-1 : ℤ) ^ (i + 1))) * f b = f a ∧
      (∏ i ∈ Finset.range n, g (δ i) ^ ((-1 : ℤ) ^ (i + 1))) * g b = g a := by
  induction n with
  | zero => exact ⟨1, 1, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, hf, hg'⟩ := ih
    have hgδ : g (δ n) ≠ 0 := fun h => hδ n (by rw [(map_eq_zero_iff g hg).mp h, map_zero])
    rcases (n + 1).even_or_odd with he | ho
    · refine ⟨a * δ n, b, by simp [ha, hδ n], hb, ?_, ?_⟩ <;>
        rw [Finset.prod_range_succ, he.neg_one_pow, zpow_one, map_mul]
      · rw [← hf]; ring
      · rw [← hg']; ring
    · refine ⟨a, b * δ n, ha, by simp [hb, hδ n], ?_, ?_⟩ <;>
        rw [Finset.prod_range_succ, ho.neg_one_pow, _root_.zpow_neg_one, map_mul]
      · rw [← hf]; field_simp [hδ n]
      · rw [← hg']; field_simp [hgδ]

/-- Torsion specialises: a complex over a domain that is acyclic over a field is acyclic over every
field in which the domain embeds, and one fraction of the domain gives both torsions. -/
theorem exists_torsion_baseChange_eq_div (f : R →+* F) (g : R →+* K) (hg : Function.Injective g)
    (hf : (C.baseChange f).IsAcyclic) :
    ∃ (h : (C.baseChange g).IsAcyclic) (a b : R), f a ≠ 0 ∧ f b ≠ 0 ∧
      hf.torsion * f b = f a ∧ h.torsion * g b = g a := by
  -- columns of the differentials that span the boundaries over `F`
  have hspan : ∀ i, Submodule.span F (Set.range fun k => (C.baseChange f).d i (Pi.single k 1)) =
      (C.baseChange f).boundaries i := fun i => by
    rw [boundaries, ← Submodule.map_top, ← (Pi.basisFun F _).span_eq, Submodule.map_span,
      ← Set.range_comp]
    exact congrArg _ (congrArg _ (funext fun k => by simp [Pi.basisFun_apply]))
  have hsel : ∀ i, ∃ s : Fin ((C.baseChange f).boundaryRank i) → Fin (C.rank (i + 1)),
      Submodule.span F (Set.range fun j => (C.baseChange f).d i (Pi.single (s j) 1)) =
        (C.baseChange f).boundaries i := fun i => by
    obtain ⟨v, hv, hvs, -⟩ := Submodule.exists_fun_fin_finrank_span_eq F
      (Set.range fun k => (C.baseChange f).d i (Pi.single k 1))
    choose s hs using hv
    have hn : (C.baseChange f).boundaryRank i = finrank F (Submodule.span F
        (Set.range fun k => (C.baseChange f).d i (Pi.single k 1))) := by
      rw [boundaryRank, hspan i]
    refine ⟨s ∘ Fin.cast hn, Eq.trans ?_ (hspan i)⟩
    refine Eq.trans ?_ hvs
    rw [← (finCongr hn).surjective.range_comp v]
    exact congrArg _ (congrArg _ (funext fun j => hs _))
  choose s hs using hsel
  have hzF : ∀ i, IsEmpty (Fin ((C.baseChange f).betti i)) := fun i => by
    rw [betti_eq_zero hf i]; infer_instance
  let AF : (C.baseChange f).AdaptedLifts hf.homologyBasis :=
    { cycle := fun i j => (hzF i).elim j
      homologyMk_cycle := fun i j => (hzF i).elim j
      lift := fun i j => Pi.single (s i j) 1
      span_lift := hs }
  -- the integral matrices of the adapted bases
  let prevR : ∀ i, Fin ((C.baseChange f).prevRank i) → C.Chains i
    | 0 => Fin.elim0
    | i + 1 => fun j => Pi.single (s i j) 1
  let vR : ∀ i, (Fin ((C.baseChange f).boundaryRank i) ⊕ Fin ((C.baseChange f).betti i)) ⊕
      Fin ((C.baseChange f).prevRank i) → C.Chains i := fun i =>
    Sum.elim (Sum.elim (fun j => C.d i (Pi.single (s i j) 1)) (hzF i).elim) (prevR i)
  let M : ∀ i, Matrix (Fin (C.rank i)) (Fin (C.rank i)) R := fun i =>
    Matrix.of fun k => vR i ((C.baseChange f).blockEquiv i k)
  have hMF : ∀ i, (M i).map f = AF.matrix i := by
    intro i
    have hv : ∀ x, (fun l => f (vR i x l)) = AF.vec i x := by
      rintro ((j | j) | j)
      · exact map_d_single f i (s i j)
      · exact (hzF i).elim j
      · cases i with
        | zero => exact j.elim0
        | succ i =>
          funext l
          change f ((Pi.single _ (1 : R) : Fin (C.rank (i + 1)) → R) l) =
            (Pi.single _ (1 : F) : Fin (C.rank (i + 1)) → F) l
          rw [Pi.single_apply, Pi.single_apply, apply_ite f, map_one, map_zero]
    exact funext fun k => hv _
  have hδ : ∀ i, f (M i).det ≠ 0 := fun i => by
    rw [RingHom.map_det, RingHom.mapMatrix_apply, hMF i]
    exact AF.det_matrix_ne_zero i
  have hδg : ∀ i, ((M i).map g).det ≠ 0 := fun i => by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact fun h => hδ i (by rw [(map_eq_zero_iff g hg).mp h, map_zero])
  -- over `K` the same columns are independent, so the ranks agree and the homology vanishes
  have hind : ∀ i, LinearIndependent K fun j => (C.baseChange g).d i (Pi.single (s i j) 1) := by
    intro i
    have := Matrix.linearIndependent_rows_of_isUnit
      ((isUnit_iff_isUnit_det _).mpr (hδg i).isUnit)
    have h' := this.comp (fun j => ((C.baseChange f).blockEquiv i).symm (Sum.inl (Sum.inl j)))
      (fun x y h => Sum.inl_injective (Sum.inl_injective
        (((C.baseChange f).blockEquiv i).symm.injective h)))
    have heq : (fun j => (C.baseChange g).d i (Pi.single (s i j) 1)) =
        ((M i).map g).row ∘ fun j =>
          ((C.baseChange f).blockEquiv i).symm (Sum.inl (Sum.inl j)) := funext fun j => by
      rw [← map_d_single g]
      funext l
      change _ = g (vR i ((C.baseChange f).blockEquiv i
        (((C.baseChange f).blockEquiv i).symm (Sum.inl (Sum.inl j)))) l)
      rw [Equiv.apply_symm_apply]
      rfl
    rw [heq]
    exact h'
  have hle : ∀ i, (C.baseChange f).boundaryRank i ≤ (C.baseChange g).boundaryRank i := fun i => by
    have h1 := finrank_span_eq_card (hind i)
    rw [Fintype.card_fin] at h1
    rw [← h1]
    refine Submodule.finrank_mono (Submodule.span_le.mpr ?_)
    rintro _ ⟨j, rfl⟩
    exact LinearMap.mem_range_self _ _
  have hle' : ∀ i, (C.baseChange f).prevRank i ≤ (C.baseChange g).prevRank i := fun i => by
    cases i with
    | zero => rfl
    | succ i => exact hle i
  have hcmp : ∀ i, (C.baseChange g).boundaryRank i = (C.baseChange f).boundaryRank i ∧
      (C.baseChange g).betti i = 0 ∧
      (C.baseChange g).prevRank i = (C.baseChange f).prevRank i := fun i => by
    have h1 := (C.baseChange f).rank_eq i
    have h2 := (C.baseChange g).rank_eq i
    have h3 : (C.baseChange g).rank i = (C.baseChange f).rank i := rfl
    have := betti_eq_zero hf i
    have := hle i
    have := hle' i
    omega
  have hg' : (C.baseChange g).IsAcyclic := fun i => finrank_zero_iff.mp (hcmp i).2.1
  have hzK : ∀ i, IsEmpty (Fin ((C.baseChange g).betti i)) := fun i => by
    rw [(hcmp i).2.1]; infer_instance
  let AK : (C.baseChange g).AdaptedLifts hg'.homologyBasis :=
    { cycle := fun i j => (hzK i).elim j
      homologyMk_cycle := fun i j => (hzK i).elim j
      lift := fun i j => Pi.single (s i (finCongr (hcmp i).1 j)) 1
      span_lift := fun i => by
        refine Submodule.eq_of_le_of_finrank_le (Submodule.span_le.mpr ?_) ?_
        · rintro _ ⟨j, rfl⟩
          exact LinearMap.mem_range_self _ _
        · have h1 := finrank_span_eq_card ((hind i).comp _ (finCongr (hcmp i).1).injective)
          rw [Fintype.card_fin] at h1
          exact h1.ge }
  have hMK : ∀ i, (M i).map g = AK.matrix i := by
    intro i
    obtain ⟨h1, h2, h3⟩ := hcmp i
    have hblock : ∀ k, (C.baseChange f).blockEquiv i k =
        Sum.map (Sum.map (Fin.cast h1) (Fin.cast (h2.trans (betti_eq_zero hf i).symm)))
          (Fin.cast h3) ((C.baseChange g).blockEquiv i k) := fun k => by
      apply ((C.baseChange f).blockEquiv i).symm.injective
      rw [Equiv.symm_apply_apply]
      obtain ⟨x, rfl⟩ := ((C.baseChange g).blockEquiv i).symm.surjective k
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      rcases x with (j | j) | j
      · simp [blockEquiv]
      · exact (hzK i).elim j
      · simp [blockEquiv, h1, h2, betti_eq_zero hf i]
    have hv : ∀ x, (fun l => g (vR i (Sum.map (Sum.map (Fin.cast h1)
        (Fin.cast (h2.trans (betti_eq_zero hf i).symm))) (Fin.cast h3) x) l)) = AK.vec i x := by
      rintro ((j | j) | j)
      · exact map_d_single g i _
      · exact (hzK i).elim j
      · cases i with
        | zero => exact j.elim0
        | succ i =>
          funext l
          change g ((Pi.single _ (1 : R) : Fin (C.rank (i + 1)) → R) l) =
            (Pi.single _ (1 : K) : Fin (C.rank (i + 1)) → K) l
          rw [Pi.single_apply, Pi.single_apply, apply_ite g, map_one, map_zero]
          rfl
    funext k
    refine Eq.trans ?_ (hv ((C.baseChange g).blockEquiv i k))
    exact congrArg (fun x => fun l => g (vR i x l)) (hblock k)
  obtain ⟨a, b, ha, hb, hfab, hgab⟩ :=
    exists_prod_zpow_eq_div f g hg (fun i => (M i).det) hδ (C.length + 1)
  refine ⟨hg', a, b, ha, hb, ?_, ?_⟩
  · rw [IsAcyclic.torsion, ← AF.value_eq_torsion, ← hfab]
    refine congrArg (· * f b) (Finset.prod_congr rfl fun i _ => ?_)
    rw [RingHom.map_det f, RingHom.mapMatrix_apply, hMF]
    rfl
  · rw [IsAcyclic.torsion, ← AK.value_eq_torsion, ← hgab]
    refine congrArg (· * g b) (Finset.prod_congr rfl fun i _ => ?_)
    rw [RingHom.map_det g, RingHom.mapMatrix_apply, hMK]
    rfl

end BasedChainComplex

end Canon
