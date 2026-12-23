import Canon.Lemmas.ModularData.RibbonBoson
import Canon.Lemmas.SphericalCover.PositiveLift
import Canon.Lemmas.SphericalCover.PositiveLiftMugerCenter
import Canon.Lemmas.TensorCat.BurnsidePremodular
import Canon.Lemmas.TensorCat.RibbonDataOfPremodular
import Canon.Lemmas.TensorCat.SelfBraiding
import Canon.Lemmas.TensorCat.SelfBraidingTwist

/-!
# Bosons in integral braided fusion categories with trivial Müger centre

* `TensorCat.exists_isInvertible_braiding_self_eq_id_of_hasTrivialMugerCenter`: an integral
  braided fusion category over an algebraically closed field of characteristic zero whose Müger
  centre is trivial, whose Frobenius–Perron dimension is `p ^ a * q ^ b` for primes `p` and `q`
  and which is not pointed has an invertible object, not isomorphic to the unit object, whose
  braiding with itself is the identity.

The positive lifts in the spherical cover (`TensorCat.SphericalCover.exists_positiveLift`) are a
set of classes closed under the fusion rule of a pre-modular category, with natural dimensions;
their ribbon data (`TensorCat.IsRibbon.exists_isRibbonData`) have trivial Müger centre because
the category has, every set of classes closed under the fusion rule has a class of dimension one
other than the unit by Burnside's theorem for pre-modular categories
(`TensorCat.IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed`), and the numerical theorem
`ModularData.IsRibbonData.exists_ne_one_natDim_eq_one_twist_eq_one` gives a class of dimension
one and twist one other than the unit.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {D : Type u} [Category.{v} D]
  [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D] [IsFusion k D]

/-- **A boson in a non-degenerate braided category of dimension `p ^ a * q ^ b`.** An integral
braided fusion category over an algebraically closed field of characteristic zero whose Müger
centre is trivial, whose Frobenius–Perron dimension is `p ^ a * q ^ b` for primes `p` and `q`
and which is not pointed has an invertible object, not isomorphic to the unit object, whose
braiding with itself is the identity. -/
theorem exists_isInvertible_braiding_self_eq_id_of_hasTrivialMugerCenter
    (hint : ∀ X : D, ∃ n : ℤ, FPdim X = n) (hM : HasTrivialMugerCenter D)
    (hnp : ¬ IsPointed D) (p q a b : ℕ) (hp : p.Prime) (hq : q.Prime)
    (h : FPdimCat k D = (p : ℝ) ^ a * (q : ℝ) ^ b) :
    ∃ g : D, IsInvertible g ∧ IsEmpty (g ≅ 𝟙_ D) ∧ (β_ g g).hom = 𝟙 (g ⊗ g) := by
  classical
  obtain ⟨R⟩ := IsMultitensor.rigid (k := k) (C := D)
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := D)
  have := IsMultitensor.monoidalLinear (k := k) (C := D)
  have hsemi : IsSemisimple D := IsMultifusion.toIsSemisimple (k := k)
  have hunitD : Simple (𝟙_ D) := IsFusion.simple_unit k D
  have hE : IsFusion k (SphericalCover D) := SphericalCover.isFusion k two_ne_zero
  have hfinE : Finite (SimpleClass (SphericalCover D)) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (SphericalCover D)) := Fintype.ofFinite _
  have hfinD : Finite (SimpleClass D) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass D) := Fintype.ofFinite _
  have hpre := SphericalCover.isPremodular_pivotalTwist (C := D) k
  have hR : IsRibbon (pivotalTwist (SphericalCover D) pivotalIso pivotalIso_naturality) := hpre.2
  obtain ⟨F, ℓ, hP0, hℓ, hsurj, hinj, hforget, hFP, hℓ1⟩ :=
    SphericalCover.exists_positiveLift k (C := D) hint
  obtain ⟨φ, t, S, ht, hdata⟩ := hR.exists_isRibbonData k hP0 F (fun x hx => hx)
  have hφ : Function.Injective φ := φ.injective
  -- the Frobenius–Perron dimension of an object of the cover is that of its underlying object
  have hFPE : ∀ A : SphericalCover D, FPdim A = FPdim ((SphericalCover.forget D).obj A) :=
    fun A => by
      let _ := IsLocallyFinite.toAbelian k D
      have := preservesFiniteLimits_of_isSemisimple k (SphericalCover.forget D)
      have := preservesFiniteColimits_of_isSemisimple k (SphericalCover.forget D)
      exact (FrobeniusPerron.FPdim_map_obj k k (SphericalCover.forget D) A).symm
  -- the sum of the squares of the dimensions
  have hdim : ∑ x : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
    pivotalIso pivotalIso_naturality) y.out = F y},
      F x.1 ^ 2 = p ^ a * q ^ b := by
    have hbij : Function.Bijective (fun c : SimpleClass D =>
        (⟨ℓ c, hℓ c⟩ : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
          pivotalIso pivotalIso_naturality) y.out = F y})) :=
      ⟨fun c c' hcc => hinj (congrArg Subtype.val hcc), fun y => by
        obtain ⟨c, hc⟩ := hsurj y.1 y.2
        exact ⟨c, Subtype.ext hc⟩⟩
    rw [← Function.Bijective.sum_comp hbij (fun x => F x.1 ^ 2)]
    have h2 : ((∑ c : SimpleClass D, F (ℓ c) ^ 2 : ℕ) : ℝ) = ((p ^ a * q ^ b : ℕ) : ℝ) := by
      push_cast
      rw [← h, FPdimCat, finsum_eq_sum_of_fintype]
      exact Finset.sum_congr rfl fun c _ => by rw [hFP]
    exact_mod_cast h2
  -- the category is not pointed
  have hnp' : ∃ x : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
    pivotalIso pivotalIso_naturality) y.out = F y},
      F x.1 ≠ 1 := by
    by_contra hcon
    push Not at hcon
    refine hnp fun X hX => ?_
    obtain ⟨i⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, ← FrobeniusPerron.FPdim_eq_of_iso i,
      ← hFP, hcon ⟨ℓ (SimpleClass.mk X), hℓ _⟩, Nat.cast_one]
  -- the Müger centre of the ribbon data is trivial
  have hnd : ∀ x : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
    pivotalIso pivotalIso_naturality) y.out = F y},
      (∀ y, S x y = (F x.1 : ℂ) * F y.1) → x = ⟨SimpleClass.unit k _, hP0.one_mem⟩ :=
    SphericalCover.eq_unit_of_forall_S_eq k hM hP0 F hℓ hsurj hforget hℓ1 ht hdata
  -- Burnside's theorem for the sets of classes closed under the fusion rule
  have hB : ∀ Q : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
    pivotalIso pivotalIso_naturality) y.out = F y} → Prop,
      ModularData.IsFusionClosed
        (fun x y z : {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
          pivotalIso pivotalIso_naturality) y.out = F y} =>
          fusionCoeff k x.1.out y.1.out z.1.out)
        (fun x => ⟨SimpleClass.dual k x.1, hP0.dual_mem _ x.2⟩)
        ⟨SimpleClass.unit k _, hP0.one_mem⟩ Q →
      (∃ x, Q x ∧ x ≠ ⟨SimpleClass.unit k _, hP0.one_mem⟩) →
      ∃ x, Q x ∧ x ≠ ⟨SimpleClass.unit k _, hP0.one_mem⟩ ∧ F x.1 = 1 := by
    intro Q hQ ⟨x₀, hx₀, hx₀1⟩
    have hQ' := ModularData.IsRibbonData.isFusionClosed_of_restrict hP0 hQ
    have hsum : ∑ y : SimpleClass (SphericalCover D) with
        (∃ hy : ribbonScalarDim k (pivotalTwist (SphericalCover D)
          pivotalIso pivotalIso_naturality) y.out = F y, Q ⟨y, hy⟩),
          F y ^ 2 = ∑ x with Q x, F x.1 ^ 2 := by
      rw [Finset.sum_filter, Finset.sum_filter,
        ← ModularData.IsRibbonData.sum_subtype_eq_sum
          (P := fun y => ribbonScalarDim k (pivotalTwist (SphericalCover D)
            pivotalIso pivotalIso_naturality) y.out = F y)
          (fun y => if (∃ hy : ribbonScalarDim k (pivotalTwist (SphericalCover D)
            pivotalIso pivotalIso_naturality) y.out = F y,
            Q ⟨y, hy⟩) then F y ^ 2 else 0) (fun y hy => if_neg fun ⟨hy', _⟩ => hy hy')]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hxQ : Q x
      · rw [if_pos hxQ, if_pos ⟨x.2, hxQ⟩]
      · rw [if_neg hxQ, if_neg fun ⟨_, h'⟩ => hxQ h']
    have hdvd := hdata.sum_sq_dvd_sum_sq hnd hQ
    rw [hdim] at hdvd
    obtain ⟨a', b', hab'⟩ := ModularData.exists_eq_pow_mul_pow_of_dvd hp hq hdvd
    have hpos : 0 < a' + b' := by
      by_contra h0
      have ha0 : a' = 0 := by omega
      have hb0 : b' = 0 := by omega
      rw [ha0, hb0, pow_zero, pow_zero, one_mul] at hab'
      have hsub : ({⟨SimpleClass.unit k _, hP0.one_mem⟩, x₀} :
          Finset {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
            pivotalIso pivotalIso_naturality) y.out = F y}) ⊆
            Finset.univ.filter Q := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ.one_mem⟩
        · rw [Finset.mem_singleton.mp hx]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx₀⟩
      have h2 := Finset.sum_le_sum_of_subset (f := fun x :
        {y // ribbonScalarDim k (pivotalTwist (SphericalCover D)
          pivotalIso pivotalIso_naturality) y.out = F y} => F x.1 ^ 2) hsub
      rw [Finset.sum_pair (Ne.symm hx₀1), hab'] at h2
      dsimp only at h2
      have h3 : 1 ≤ F (SimpleClass.unit k (SphericalCover D)) ^ 2 :=
        Nat.one_le_pow _ _ (hdata.hnpos ⟨SimpleClass.unit k _, hP0.one_mem⟩)
      have h4 : 1 ≤ F x₀.1 ^ 2 := Nat.one_le_pow _ _ (hdata.hnpos x₀)
      omega
    obtain ⟨y, ⟨hy, hyQ⟩, hy1, hFy⟩ :=
      IsRibbon.exists_ne_unit_natDim_eq_one_of_isFusionClosed k hR hQ' F (fun x hx => hx.1)
        hp hq hpos (hsum.trans hab')
    exact ⟨⟨y, hy⟩, hyQ, fun heq => hy1 (congrArg Subtype.val heq), hFy⟩
  obtain ⟨g, hg1, hgn, hgθ⟩ :=
    hdata.exists_ne_one_natDim_eq_one_twist_eq_one hnd hB hp hq hdim hnp'
  obtain ⟨c, hc⟩ := hsurj g.1 g.2
  obtain ⟨i⟩ := hforget c
  rw [hc] at i
  have hgd : ribbonScalarDim k (pivotalTwist (SphericalCover D)
    pivotalIso pivotalIso_naturality) g.1.out = 1 := by
    rw [g.2, hgn, Nat.cast_one]
  have hgt : twistScalar k (pivotalTwist (SphericalCover D)
    pivotalIso pivotalIso_naturality) g.1.out = 1 := by
    have h1 : t g.1 = 1 := hφ (by rw [map_one]; exact hgθ)
    rw [← ht, h1]
    rfl
  have hFPg : FPdim ((SphericalCover.forget D).obj g.1.out) = 1 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso i, ← hFP, hc, hgn, Nat.cast_one]
  have hinvE : IsInvertible g.1.out := by
    rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, hFPE, hFPg]
  refine ⟨(SphericalCover.forget D).obj g.1.out, ?_, ⟨fun j => hg1 ?_⟩, ?_⟩
  · rw [FrobeniusPerron.isInvertible_iff_FPdim_eq_one k, hFPg]
  · obtain ⟨eu⟩ := SimpleClass.nonempty_unit_out_iso k (C := D)
    have hcu : c = SimpleClass.unit k D :=
      SimpleClass.eq_of_nonempty_out_iso ⟨i.symm ≪≫ j ≪≫ eu.symm⟩
    apply Subtype.ext
    change g.1 = SimpleClass.unit k (SphericalCover D)
    rw [← hc, hcu, hℓ1]
  · exact braiding_self_eq_id_of_braided (SphericalCover.forget D) g.1.out
      (hR.braiding_self_eq_id_of_twistScalar_eq_one k g.1.out hinvE hgd hgt)

end TensorCat
