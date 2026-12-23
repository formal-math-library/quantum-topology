import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.SplitStructure.Triangular
import Canon.Lemmas.MainEquivalence.OpenCell.Minors
import Canon.Lemmas.SatakeTheory.Parabolic.Connected
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The open cell of a parabolic subgroup

Let `l` be a cocharacter of a torus in a connected affine algebraic group, with attractor `P`, and
let `U` be the group of points with limit `1` for `-l`.  In a faithful representation with a weight
basis the products `p * u` are the points whose minors on the weights with `l < e` are units: block
elimination gives the two factors as fractions of functions on the group.

## Main results

* `SatakeTheory.Parabolic.eq_zero_of_forall_mul`: products of points of two closed subgroups whose Lie
  algebras add up to the whole one are dense.
* `HopfAlgebra.WeightRep.exists_attractor_mul_unipotent`: the points of the open cell.
-/

noncomputable section

open HopfAlgebra PositiveGradedBialgebra WithConv
open scoped TensorProduct

universe u

namespace SatakeTheory.Parabolic

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- If the Lie algebras of two closed subgroups of a connected group add up to the whole one, then
the products of their points are dense. -/
theorem eq_zero_of_forall_mul (I J : Ideal H) [I.IsHopfIdeal k] [J.IsHopfIdeal k]
    (h : ∀ ξ, ∃ η ∈ idealLie k I, ∃ ζ ∈ idealLie k J, η + ζ = ξ) {a : H}
    (ha : ∀ (p : Points k (H ⧸ I) k) (u : Points k (H ⧸ J) k),
      pointHom (subgroupPoints I p * subgroupPoints J u) a = 0) : a = 0 := by
  let b := Module.finBasis k (idealLie k I)
  let c := Module.finBasis k (idealLie k J)
  let v : Fin _ ⊕ₗ Fin _ → PointDerivation k H := fun i =>
    Sum.elim (fun i => (b i : PointDerivation k H)) (fun j => (c j : PointDerivation k H)) (ofLex i)
  let M : Fin (Module.finrank k (idealLie k I)) ⊕ₗ Fin (Module.finrank k (idealLie k J)) →
      Set (H →ₐ[k] k) := fun i => Sum.elim (fun _ => {g : H →ₐ[k] k | ∀ a ∈ I, g a = 0})
        (fun _ => {g : H →ₐ[k] k | ∀ a ∈ J, g a = 0}) (ofLex i)
  have hv : Submodule.span k (Set.range v) = ⊤ := by
    refine eq_top_iff.2 fun ξ _ => ?_
    obtain ⟨η, hη, ζ, hζ, rfl⟩ := h ξ
    refine add_mem ?_ ?_
    · rw [← Subtype.coe_mk η hη, ← b.sum_repr ⟨η, hη⟩, AddSubmonoidClass.coe_finsetSum]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (.inl i), rfl⟩)
    · rw [← Subtype.coe_mk ζ hζ, ← c.sum_repr ⟨ζ, hζ⟩, AddSubmonoidClass.coe_finsetSum]
      exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨toLex (.inr i), rfl⟩)
  have hM : ∀ i n, toConv (PointDerivation.toForm k H (v i)) ^ n ∈ pointSpan (M i) := by
    rintro (i | j) n
    · exact pow_mem_pointSpan_of_mem_idealLie I (b i).2 n
    · exact pow_mem_pointSpan_of_mem_idealLie J (c j).2 n
  refine eq_zero_of_forall_mem_pointProd v hv M hM
    ((List.finRange _).map (fun i => toLex (.inl i)) ++
      (List.finRange _).map (fun i => toLex (.inr i))) ?_ ?_ fun g hg => ?_
  · refine List.pairwise_append.2 ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 ((List.sortedLT_finRange _).pairwise.imp
        fun h => Sum.Lex.inl_lt_inl_iff.2 h)
    · exact List.pairwise_map.2 ((List.sortedLT_finRange _).pairwise.imp
        fun h => Sum.Lex.inr_lt_inr_iff.2 h)
    · simp only [List.mem_map]
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩
      exact Sum.Lex.inl_lt_inr i j
  · rintro (i | j)
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange i))
    · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange j))
  · rw [List.map_append, List.map_map, List.map_map] at hg
    obtain ⟨p, u, hpu⟩ := exists_mul_of_mem_pointProd I J _ _ (fun N hN => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
        exact fun g hg => hg) (fun N hN => by
        obtain ⟨i, -, rfl⟩ := List.mem_map.1 hN
        exact fun g hg => hg) hg
    exact (congrArg (pointHom · a) hpu).trans (ha p u)

end SatakeTheory.Parabolic

namespace AlgHom

variable {k : Type*} [CommRing k]

/-- A map whose target consists of fractions of its values extends maps that send the denominator
to a unit. -/
theorem exists_comp_eq_of_fractionSubalgebra {H A R : Type*} [CommRing H] [CommRing A] [CommRing R]
    [Algebra k H] [Algebra k A] [Algebra k R] {m : H →ₐ[k] A} (hm : Function.Injective m) {f : H}
    (hf : IsUnit (m f)) (hS : ∀ a, a ∈ m.fractionSubalgebra f) (g : H →ₐ[k] R)
    (hg : IsUnit (g f)) : ∃ ψ : A →ₐ[k] R, ψ.comp m = g := by
  let _ : Algebra H A := m.toRingHom.toAlgebra
  have : IsLocalization.Away f A := (isLocalization_iff ..).2 ⟨?_, fun a => ?_, fun {x y} h => ?_⟩
  · have h : ∀ x, IsLocalization.Away.lift f hg (m x) = g x := IsLocalization.Away.lift_eq f hg
    exact ⟨⟨IsLocalization.Away.lift f hg, fun r => by rw [← m.commutes, ← g.commutes]; exact h _⟩,
      AlgHom.ext h⟩
  · rintro ⟨_, n, rfl⟩
    exact (map_pow m f n).symm ▸ hf.pow n
  · obtain ⟨h, n, hn⟩ := hS a
    exact ⟨⟨h, f ^ n, n, rfl⟩, (congrArg (a * ·) (map_pow m f n)).trans hn⟩
  · exact ⟨1, congrArg _ (hm h)⟩

/-- A subalgebra of a tensor product that contains the two factors is everything. -/
theorem mem_of_include {B B' : Type*} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
    (S : Subalgebra k (B ⊗[k] B')) (h : ∀ b : B, b ⊗ₜ[k] (1 : B') ∈ S)
    (h' : ∀ b : B', (1 : B) ⊗ₜ[k] b ∈ S) (a : B ⊗[k] B') : a ∈ S := by
  induction a using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add a b ha hb => exact add_mem ha hb
  | tmul a b => simpa using mul_mem (h a) (h' b)

end AlgHom

namespace Matrix

variable {A : Type*} [CommRing A] (S : Subring A) {ν : Type*} [Fintype ν] [DecidableEq ν]

/-- The adjugate of a matrix with entries in a subring. -/
theorem adjugate_mem {M : Matrix ν ν A} (hM : ∀ i j, M i j ∈ S) (i j : ν) : M.adjugate i j ∈ S := by
  have h : M = S.subtype.mapMatrix (.of fun i j => ⟨M i j, hM i j⟩) := rfl
  rw [h, ← RingHom.map_adjugate]
  exact SetLike.coe_mem _

/-- **Block elimination.**  If `G * W` does not lower the degree and `W` is unitriangular, the
entries of `W` are fractions of those of `G` with the minors of low degree as denominators. -/
theorem mem_of_mul_eq_zero (deg : ν → ℤ) {G W : Matrix ν ν A} (hG : ∀ i j, G i j ∈ S)
    (hW : ∀ i j, deg j ≤ deg i → W i j = if i = j then 1 else 0)
    (hGW : ∀ i j, deg i < deg j → (G * W) i j = 0)
    (hdet : ∀ j, ∃ a ∈ S, a * (G.toSquareBlockProp fun i => deg i < deg j).det = 1) (i j : ν) :
    W i j ∈ S := by
  rcases le_or_gt (deg j) (deg i) with h | hij
  · rw [hW i j h]
    split_ifs
    exacts [one_mem S, zero_mem S]
  set G' := G.toSquareBlockProp fun i => deg i < deg j
  have h1 : G' *ᵥ (fun r => W r j) = fun r : {i // deg i < deg j} => -G r j := funext fun r => by
    have h := hGW r j r.2
    rw [Matrix.mul_apply, ← Fintype.sum_subtype_add_sum_subtype (fun i => deg i < deg j)
      fun s => G r s * W s j] at h
    refine eq_neg_of_add_eq_zero_left (Eq.trans (congrArg _ (Eq.symm ?_)) h)
    have h0 : ∀ s : {s // ¬ deg s < deg j}, G r s * W s j = if s.1 = j then G r j else 0 :=
      fun s => by
        rw [hW s j (not_lt.1 s.2), mul_ite, mul_one, mul_zero]
        split_ifs with hs
        exacts [by rw [hs], rfl]
    rw [Finset.sum_congr rfl fun s _ => h0 s, Finset.sum_eq_single ⟨j, lt_irrefl _⟩]
    · exact if_pos rfl
    · exact fun s _ hs => if_neg fun h => hs (Subtype.ext h)
    · exact fun h => absurd (Finset.mem_univ _) h
  obtain ⟨a, ha, had⟩ := hdet j
  have h2 : W i j = a * (G'.adjugate *ᵥ fun r => -G r j) ⟨i, hij⟩ := by
    rw [← h1, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul, ← mul_assoc, had, one_mul]
  rw [h2]
  exact mul_mem ha (sum_mem fun r _ => mul_mem (adjugate_mem S (fun _ _ => hG _ _) _ _)
    (neg_mem (hG _ _)))

end Matrix

namespace HopfAlgebra.WeightRep

open SatakeTheory.Parabolic

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {φ : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep φ n) (l : X →+ ℤ)

/-- For large `e` the minor is the determinant. -/
theorem exists_lowMinor_eq_det : ∃ e, ∀ (R : Type u) [CommRing R] [Algebra k R]
    (g : Points k H R), V.lowMinor l e g = (V.mat g).det := by
  obtain ⟨e, he⟩ := (Set.finite_range fun i => l (V.χ i)).bddAbove
  have h : ∀ i, l (V.χ i) < e + 1 := fun i => Int.lt_add_one_of_le (he ⟨i, rfl⟩)
  exact ⟨e + 1, fun R _ _ g => Matrix.det_submatrix_equiv_self (Equiv.subtypeUnivEquiv h) (V.mat g)⟩

/-- A subalgebra containing the entries of the matrices of a point and of its inverse contains its
values. -/
theorem pointHom_mem {R : Type*} [CommRing R] [Algebra k R] (S : Subalgebra k R) {g : Points k H R}
    (h : ∀ i j, V.mat g i j ∈ S) (h' : ∀ i j, V.mat g⁻¹ i j ∈ S) (a : H) : g.val.ofConv a ∈ S := by
  have hle : Algebra.adjoin k ((Set.range fun p : Fin n × Fin n => V.c p.1 p.2) ∪
      Set.range fun p : Fin n × Fin n => antipode k (V.c p.1 p.2)) ≤ S.comap g.val.ofConv := by
    refine Algebra.adjoin_le ?_
    rintro _ (⟨⟨i, j⟩, rfl⟩ | ⟨⟨i, j⟩, rfl⟩)
    · exact h i j
    · exact (congrArg (· ∈ S) (V.mat_inv_apply g i j)).mp (h' i j)
  rw [V.adjoin_eq_top] at hle
  exact hle (Algebra.mem_top (x := a))

/-- The function on the group whose values are the products of the minors. -/
def lowProduct : H := ∏ i, V.lowMinor l (l (V.χ i)) (universalPoint k H)

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The values of the product of the minors. -/
theorem pointHom_lowProduct (g : Points k H R) :
    pointHom g (V.lowProduct l) = ∏ i, V.lowMinor l (l (V.χ i)) g := by
  rw [lowProduct, map_prod]
  exact Finset.prod_congr rfl fun i _ => (V.lowMinor_pointsMap (pointHom g) _ _).symm

variable {l} {p u : Points k H R} (hp : ∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0)
  (hu : ∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0)

include hp hu

/-- The minors of a product. -/
theorem lowMinor_mul_unipotent (e : ℤ) : V.lowMinor l e (p * u) = V.lowMinor l e p := by
  rw [V.lowMinor_mul_left hp, V.lowMinor_of_unipotent hu, mul_one]

/-- The factors of a product of a point of the attractor of `l` and a point with limit `1` for `-l`
are fractions of the values of the product. -/
theorem pointHom_mem_fractionSubalgebra (a : H) :
    pointHom p a ∈ (pointHom (p * u)).fractionSubalgebra (V.lowProduct l) ∧
      pointHom u a ∈ (pointHom (p * u)).fractionSubalgebra (V.lowProduct l) := by
  obtain ⟨g, hg⟩ : ∃ g, p * u = g := ⟨_, rfl⟩
  rw [hg]
  set S := (pointHom g).fractionSubalgebra (V.lowProduct l)
  have hG : ∀ i j, V.mat g i j ∈ S := fun i j => AlgHom.apply_mem_fractionSubalgebra _ _
  have hG' : ∀ i j, V.mat g⁻¹ i j ∈ S := fun i j => by
    rw [V.mat_inv_apply]
    exact AlgHom.apply_mem_fractionSubalgebra _ _
  have hu' := forall_pointHom_inv hu
  have hW : ∀ i j, V.mat u⁻¹ i j ∈ S := Matrix.mem_of_mul_eq_zero S.toSubring (fun i => l (V.χ i))
    hG (fun i j h => V.mat_of_unipotent hu' h) (fun i j h => by
      rw [← V.mat_mul, ← hg, mul_inv_cancel_right]
      exact V.mat_eq_zero_of_attractor hp h) fun j => by
    obtain ⟨a, ha⟩ := (V.isUnit_lowMinor hp (l (V.χ j))).exists_left_inv
    rw [← V.lowMinor_mul_unipotent hp hu, hg] at ha
    refine ⟨a, AlgHom.mem_fractionSubalgebra_of_mul_eq_one
      (Finset.dvd_prod_of_mem (fun i => V.lowMinor l (l (V.χ i)) (universalPoint k H))
        (Finset.mem_univ j)) ?_, ha⟩
    rw [mul_comm, ← V.lowMinor_pointsMap]
    exact ha
  have hU : ∀ i j, V.mat u i j ∈ S := fun i j => by
    obtain ⟨e, he⟩ := V.exists_lowMinor_eq_det l
    have h : V.mat u = (V.mat u⁻¹).adjugate := left_inv_eq_right_inv
      (by rw [← V.mat_mul, mul_inv_cancel, V.mat_one]) (by
        rw [Matrix.mul_adjugate, ← he, V.lowMinor_of_unipotent hu', one_smul])
    rw [h]
    exact Matrix.adjugate_mem S.toSubring hW i j
  have hP : ∀ i j, V.mat p i j ∈ S := fun i j => by
    rw [eq_mul_inv_of_mul_eq hg, V.mat_mul, Matrix.mul_apply]
    exact sum_mem fun r _ => mul_mem (hG i r) (hW r j)
  have hP' : ∀ i j, V.mat p⁻¹ i j ∈ S := fun i j => by
    rw [show p⁻¹ = u * g⁻¹ by rw [← hg]; group, V.mat_mul, Matrix.mul_apply]
    exact sum_mem fun r _ => mul_mem (hU i r) (hG' r j)
  exact ⟨V.pointHom_mem S hP hP' a, V.pointHom_mem S hU hW a⟩

omit hp hu

variable [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

variable (l) in
/-- **The open cell of a parabolic subgroup**: a point whose minors on the weights with `l < e` are
units is a product of a point of the attractor of `l` and a point with limit `1` for `-l`. -/
theorem exists_attractor_mul_unipotent (g : Points k H R) (hg : ∀ e, IsUnit (V.lowMinor l e g)) :
    ∃ p u : Points k H R, (∀ a ∈ attractorIdeal (innerAction φ) l, pointHom p a = 0) ∧
      (∀ a ∈ unipotentIdeal (innerAction φ) (-l), pointHom u a = 0) ∧ p * u = g := by
  set I := attractorIdeal (innerAction φ) l
  set J := unipotentIdeal (innerAction φ) (-l)
  -- the universal product
  let A := (H ⧸ I) ⊗[k] (H ⧸ J)
  let i₁ : H ⧸ I →ₐ[k] A := Algebra.TensorProduct.includeLeft
  let i₂ : H ⧸ J →ₐ[k] A := Algebra.TensorProduct.includeRight
  let p₀ : Points k H A := subgroupPoints I (Points.ofAlgHom k (H ⧸ I) i₁)
  let u₀ : Points k H A := subgroupPoints J (Points.ofAlgHom k (H ⧸ J) i₂)
  have hp₀ : ∀ a ∈ I, pointHom p₀ a = 0 := fun a ha => subgroupPoints_vanish I _ ha
  have hu₀ : ∀ a ∈ J, pointHom u₀ a = 0 := fun a ha => subgroupPoints_vanish J _ ha
  let m : H →ₐ[k] A := pointHom (p₀ * u₀)
  have hm : Function.Injective m := (injective_iff_map_eq_zero m).2 fun a ha =>
    eq_zero_of_forall_mul I J (exists_add_eq_of_attractor _ l) fun p u => by
      let ψ : A →ₐ[k] k := Algebra.TensorProduct.lift (pointHom p) (pointHom u)
        fun _ _ => Commute.all _ _
      have h₁ : pointsMap k H ψ p₀ = subgroupPoints I p := Units.ext (WithConv.ext (AlgHom.ext
        fun a => DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeLeft (pointHom p)
          (pointHom u) fun _ _ => Commute.all _ _) (Ideal.Quotient.mk I a)))
      have h₂ : pointsMap k H ψ u₀ = subgroupPoints J u := Units.ext (WithConv.ext (AlgHom.ext
        fun a => DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight (pointHom p)
          (pointHom u) fun _ _ => Commute.all _ _) (Ideal.Quotient.mk J a)))
      rw [← h₁, ← h₂, ← map_mul]
      exact (congrArg ψ ha).trans (map_zero ψ)
  have hmf : IsUnit (m (V.lowProduct l)) := by
    rw [V.pointHom_lowProduct]
    exact IsUnit.prod_univ_iff.2 fun i =>
      V.lowMinor_mul_unipotent hp₀ hu₀ _ ▸ V.isUnit_lowMinor hp₀ _
  obtain ⟨ψ, hψ⟩ := AlgHom.exists_comp_eq_of_fractionSubalgebra hm hmf (AlgHom.mem_of_include _
    (fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact (V.pointHom_mem_fractionSubalgebra hp₀ hu₀ a).1) fun b => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
      exact (V.pointHom_mem_fractionSubalgebra hp₀ hu₀ a).2) (pointHom g) (by
    rw [V.pointHom_lowProduct]
    exact IsUnit.prod_univ_iff.2 fun i => hg _)
  refine ⟨pointsMap k H ψ p₀, pointsMap k H ψ u₀, fun a ha => ?_, fun a ha => ?_, ?_⟩
  · exact (congrArg ψ (hp₀ a ha)).trans (map_zero ψ)
  · exact (congrArg ψ (hu₀ a ha)).trans (map_zero ψ)
  · rw [← map_mul]
    exact Units.ext (WithConv.ext hψ)

end HopfAlgebra.WeightRep

end
