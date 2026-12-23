/-
Frobenius–Perron dimensions in a fusion category that realises given fusion rules.
-/
import Canon.Lemmas.FSymbol.GrothendieckRing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.HasFusionRules
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# Frobenius–Perron dimensions and fusion rules

Let a fusion category over an algebraically closed field realise the fusion rules `N` on a
finite label type, through the labelling `L` (`TensorCat.RealisesFusionRules k N L`).

* `TensorCat.RealisesFusionRules.mk_mul_mk`: in the Grothendieck ring,
  `[L i] [L j] = ∑ l, N i j l • [L l]`.
* `TensorCat.RealisesFusionRules.FPdim_mul`: the Frobenius–Perron dimensions of the labelled
  objects satisfy the rules, `FPdim (L i) * FPdim (L j) = ∑ l, N i j l * FPdim (L l)`.
* `TensorCat.RealisesFusionRules.one_le_FPdim`: they are at least `1`.
* `TensorCat.RealisesFusionRules.FPdimCat_eq`: the Frobenius–Perron dimension of the category is
  `∑ i, FPdim (L i) ^ 2`.
* `TensorCat.RealisesFusionRules.nonempty_tensor_iso`: when the rules give the product of two labels
  a single summand `l₀`, there is an isomorphism `L i ⊗ L j ≅ L l₀`.
-/

namespace TensorCat

namespace RealisesFusionRules

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] {ι : Type t} [Zero ι] [Fintype ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

/-- In the Grothendieck ring, the product of the classes of two labelled objects is the
combination of the classes of the labelled objects given by the rules. -/
theorem mk_mul_mk (h : RealisesFusionRules k N L) (i j : ι) :
    (GrothendieckRing.mk (L i) * GrothendieckRing.mk (L j) : GrothendieckRing C) =
      ∑ l, (N i j l : ℤ) • GrothendieckRing.mk (L l) := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have hs : ∀ l, Simple (L l) := h.simple
  have o : HomOrthogonal L := fun l l' hll => by
    have h0 := h.finrank_hom l l'
    rw [if_neg hll] at h0
    exact (finrank_zero_iff (R := k)).1 h0
  rw [← GrothendieckRing.mk_tensor,
    GrothendieckRing.mk_eq_sum_finrank_zsmul (k := k) L o (fun Y hY => h.exists_iso Y)
      (L i ⊗ L j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have hl := h.fusionCoeff_eq i j l
  unfold fusionCoeff at hl
  rw [hl]

/-- The Frobenius–Perron dimensions of the labelled objects satisfy the fusion rules. -/
theorem FPdim_mul (h : RealisesFusionRules k N L) (i j : ι) :
    FPdim (L i) * FPdim (L j) = ∑ l, (N i j l : ℝ) * FPdim (L l) := by
  obtain ⟨χ, hχ⟩ := FrobeniusPerron.exists_ringHom_eq_FPdim k (C := C)
  have h1 := congrArg χ (h.mk_mul_mk i j)
  rw [map_mul, hχ, hχ, map_sum] at h1
  rw [h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_zsmul, hχ, zsmul_eq_mul, Int.cast_natCast]

omit [IsAlgClosed k] [Fintype ι] in
/-- The Frobenius–Perron dimension of a labelled object is at least `1`. -/
theorem one_le_FPdim (h : RealisesFusionRules k N L) (i : ι) : 1 ≤ FPdim (L i) :=
  have := h.simple i
  FrobeniusPerron.one_le_FPdim k (L i) (Simple.not_isZero _)

/-- The Frobenius–Perron dimension of the category, computed on the labelled objects: the
numbers `FPdim (L i) ^ 2` added up over the labels. -/
theorem FPdimCat_eq (h : RealisesFusionRules k N L) : FPdimCat k C = ∑ i, FPdim (L i) ^ 2 := by
  have hs : ∀ l, Simple (L l) := h.simple
  exact SimpleClass.finsum_out_eq_sum_of_complete L (fun i j ⟨e⟩ => h.eq_of_iso e)
    (fun Y hY => h.exists_iso Y) (fun X => FPdim X ^ 2)
    fun X Y _ _ ⟨e⟩ => by rw [FrobeniusPerron.FPdim_eq_of_iso e]

omit [IsFusion k C] in
/-- When the rules give the product of two labels a single summand, the product of the
labelled objects is isomorphic to the object with that label. -/
theorem nonempty_tensor_iso [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq ι]
    (h : RealisesFusionRules k N L) (i j l₀ : ι) (hN : ∀ l, N i j l = if l = l₀ then 1 else 0) :
    Nonempty (L i ⊗ L j ≅ L l₀) := by
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hcount⟩ := h.exists_bicone i j
  have hn : n = 1 := by
    have h1 : (Finset.univ : Finset (Fin n)).card =
        ∑ l, (Finset.univ.filter fun a => c a = l).card :=
      Finset.card_eq_sum_card_fiberwise fun a _ => Finset.mem_univ (c a)
    have h2 : ∀ l, (Finset.univ.filter fun a => c a = l).card = if l = l₀ then 1 else 0 := by
      intro l
      rw [← hN l, ← hcount l, Nat.card_eq_fintype_card, Fintype.card_subtype]
    simp only [h2, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.card_univ,
      Fintype.card_fin] at h1
    exact h1
  subst hn
  have hc : c 0 = l₀ := by
    by_contra hne
    have h3 := hcount (c 0)
    rw [hN, if_neg hne] at h3
    have : IsEmpty {a // c a = c 0} := (Nat.card_eq_zero.1 h3).resolve_right
      (not_infinite_iff_finite.2 inferInstance)
    exact this.false ⟨0, rfl⟩
  have h4 : b.π 0 ≫ b.ι 0 = 𝟙 b.pt := by
    have h6 := IsBilimit.total hb
    rwa [Fin.sum_univ_one] at h6
  have h5 : b.ι 0 ≫ b.π 0 = 𝟙 (L (c 0)) := by
    simp
  exact ⟨e ≪≫ ⟨b.π 0, b.ι 0, h4, h5⟩ ≪≫ eqToIso (by rw [hc])⟩

end RealisesFusionRules

end TensorCat
