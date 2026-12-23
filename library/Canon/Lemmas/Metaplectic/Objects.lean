/-
The objects that the fusion rules of `SO(N)₂` give in a braided fusion category.
-/
import Canon.Lemmas.Metaplectic.Generation
import Canon.Lemmas.TensorCat.DoubleBraidingScalar
import Canon.Lemmas.TensorCat.HasFusionRulesFPdim
import Canon.Metaplectic.FusionRules

/-!
# Objects of a braided fusion category with the fusion rules of `SO(N)₂`

Let a braided fusion category over `ℂ` realise the fusion rules `Metaplectic.fusionCoeff N` of
`SO(N)₂`, `N > 1` odd, through a labelling `L`.  This file reads off the rules the objects and
the scalars on which the study of the braid group representations on the powers of `L (X 0)`
rests.

## Main results

* `TensorCat.RealisesFusionRules.exists_bicone_of_injective`: a product of two labelled objects in
  which every label occurs at most once is the direct sum of the labelled objects that occur.
* `TensorCat.RealisesFusionRules.finrank_end_tensor`: the endomorphisms of `L i ⊗ L j` form a space
  of dimension `∑ l, N i j l ^ 2`.
* `Metaplectic.exists_objects_of_hasFusionRules`: the object `L Z` is invertible of order two
  and not isomorphic to the unit object; its double braidings with itself and with the objects
  `L (Y i)` are trivial and its double braiding with `L (X 0)` is a sign; the objects `L (Y i)`
  are fixed by `L Z`, with `Hom(𝟙, Y i ⊗ Y i)` of dimension one and `End(Y i ⊗ Y i)` of
  dimension at most three; and `L (X 0) ⊗ L (X 0)` is the direct sum of the unit object and
  the objects `L (Y i)`.
-/

namespace TensorCat

namespace RealisesFusionRules

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe w v u t

variable {k : Type w} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsLocallyFinite k C] [IsSemisimple C] {ι : Type t} [Zero ι]
  {N : ι → ι → ι → ℕ} {L : ι → C}

/-- In a semisimple locally finite category over an algebraically closed field that realises the
fusion rules `N`, let the labels occurring in the product of `i` and `j` occur once each and be
listed without repetition by `lab`.  Then `L i ⊗ L j` is the direct sum of the objects
`L (lab x)`. -/
theorem exists_bicone_of_injective (h : RealisesFusionRules k N L) (i j : ι) {J : Type}
    (lab : J → ι) (hinj : Function.Injective lab) (h1 : ∀ x, N i j (lab x) = 1)
    (h0 : ∀ l, N i j l ≠ 0 → ∃ x, lab x = l) :
    ∃ b : Bicone fun x => L (lab x), Nonempty b.IsBilimit ∧ Nonempty (L i ⊗ L j ≅ b.pt) := by
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hcount⟩ := h.exists_bicone i j
  have hex : ∀ x, ∃ a, c a = lab x := fun x => by
    have h2 := hcount (lab x)
    rw [h1] at h2
    obtain ⟨-, ⟨a, ha⟩⟩ := Nat.card_eq_one_iff_unique.1 h2
    exact ⟨a, ha⟩
  choose a ha using hex
  have hbij : Function.Bijective a := by
    refine ⟨fun x y hxy => hinj ?_, fun a' => ?_⟩
    · rw [← ha x, ← ha y, hxy]
    · have h2 : N i j (c a') ≠ 0 := by
        rw [← hcount (c a')]
        have : Nonempty {a // c a = c a'} := ⟨⟨a', rfl⟩⟩
        exact Nat.card_pos.ne'
      obtain ⟨x, hx⟩ := h0 _ h2
      have h3 := hcount (lab x)
      rw [h1] at h3
      obtain ⟨hsub, -⟩ := Nat.card_eq_one_iff_unique.1 h3
      exact ⟨x, congrArg Subtype.val (hsub.elim ⟨a x, ha x⟩ ⟨a', hx.symm⟩)⟩
  obtain rfl : (fun x => c (a x)) = lab := funext ha
  exact ⟨b.whisker (Equiv.ofBijective a hbij),
    ⟨(b.whiskerIsBilimitIff (Equiv.ofBijective a hbij)).symm hb⟩, ⟨e⟩⟩

/-- In a semisimple locally finite category over an algebraically closed field that realises the
fusion rules `N`, the algebra of endomorphisms of `L i ⊗ L j` has dimension `∑ l, N i j l ^ 2`. -/
theorem finrank_end_tensor [Fintype ι] (h : RealisesFusionRules k N L) (i j : ι) :
    finrank k (L i ⊗ L j ⟶ L i ⊗ L j) = ∑ l, N i j l ^ 2 := by
  classical
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨n, c, b, ⟨hb⟩, ⟨e⟩, hcount⟩ := h.exists_bicone i j
  have : HasBiproduct fun a => L (c a) := HasBiproduct.mk ⟨b, hb⟩
  rw [(Linear.homCongr k (e ≪≫ biproduct.uniqueUpToIso _ hb) (Iso.refl (L i ⊗ L j))).finrank_eq,
    (Semisimple.biproductHomEquiv (k := k) (fun a => L (c a)) (L i ⊗ L j)).finrank_eq,
    finrank_pi_fintype]
  have h1 : ∀ a, finrank k (L (c a) ⟶ L i ⊗ L j) = N i j (c a) := fun a =>
    h.fusionCoeff_eq i j (c a)
  have h2 : ∀ l, (Finset.univ.filter fun a => c a = l).card = N i j l := fun l => by
    rw [← hcount l, Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.sum_congr rfl fun a _ => h1 a, ← Finset.sum_fiberwise' Finset.univ c (N i j)]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Finset.sum_const, h2, smul_eq_mul, sq]

end RealisesFusionRules

end TensorCat


namespace Metaplectic

open Label

variable {N : ℕ} {hN : Odd N}

/-! ### Multiplicities read off the table -/

/-- The label `Y k` occurs in the formal sum `yOf N m` once when `m = k` and not otherwise. -/
theorem count_yOf_Y (m k : ℕ) (hk : IsIndex N k) :
    (yOf N m (hN := hN)).count (Y k hk) = if m = k then 1 else 0 := by
  unfold yOf
  by_cases hm : IsIndex N m
  · rw [dif_pos hm, Multiset.count_singleton]
    simp [eq_comm]
  · rw [dif_neg hm, Multiset.count_zero, if_neg fun h : m = k => hm (h ▸ hk)]

/-- The only label that can occur in the formal sum `yOf N m` is `Y m`. -/
theorem eq_Y_of_mem_yOf {m : ℕ} {l : Label N hN} (hl : l ∈ yOf N m) : ∃ h, l = Y m h := by
  unfold yOf at hl
  by_cases hm : IsIndex N m
  · rw [dif_pos hm, Multiset.mem_singleton] at hl
    exact ⟨hm, hl⟩
  · rw [dif_neg hm] at hl
    exact absurd hl (Multiset.notMem_zero l)

/-- Every label `Y k` occurs once in the sum of all the `Y i`. -/
theorem count_allY_Y (k : ℕ) (hk : IsIndex N k) :
    (allY N (hN := hN)).count (Y k hk) = 1 := by
  rw [allY, Multiset.count_sum']
  simp only [count_yOf_Y]
  rw [Finset.sum_ite_eq']
  simp [hk.1, hk.2]

/-- A label that is not a `Y k` does not occur in the sum of all the `Y i`. -/
theorem count_allY_of_ne {l : Label N hN} (hl : ∀ k hk, l ≠ Y k hk) : (allY N).count l = 0 := by
  rw [Multiset.count_eq_zero, allY, Multiset.mem_sum]
  rintro ⟨m, -, hm⟩
  obtain ⟨h, rfl⟩ := eq_Y_of_mem_yOf hm
  exact hl m h rfl

/-- `Z ⊗ Z = one`. -/
theorem fusionCoeff_Z_Z (l : Label N hN) : fusionCoeff N Z Z l = if l = one then 1 else 0 := by
  simp [fusionCoeff, fusion, Multiset.count_singleton]

/-- `Z ⊗ Y i = Y i`. -/
theorem fusionCoeff_Z_Y (i : ℕ) (hi : IsIndex N i) (l : Label N hN) :
    fusionCoeff N Z (Y i hi) l = if l = Y i hi then 1 else 0 := by
  simp [fusionCoeff, fusion, Multiset.count_singleton]

/-- `Y i ⊗ Z = Y i`. -/
theorem fusionCoeff_Y_Z (i : ℕ) (hi : IsIndex N i) (l : Label N hN) :
    fusionCoeff N (Y i hi) Z l = if l = Y i hi then 1 else 0 := by
  simp [fusionCoeff, fusion, Multiset.count_singleton]

/-- The product of `Z` and any label is a single label. -/
theorem exists_fusionCoeff_Z_eq_ite (a : Label N hN) :
    ∃ l₀, ∀ l, fusionCoeff N Z a l = if l = l₀ then 1 else 0 := by
  cases a with
  | one => exact ⟨Z, fun l => by simp [fusionCoeff, fusion, Multiset.count_singleton]⟩
  | Z => exact ⟨one, fusionCoeff_Z_Z⟩
  | Y i hi => exact ⟨Y i hi, fusionCoeff_Z_Y i hi⟩
  | X a => exact ⟨X (1 - a), fun l => by simp [fusionCoeff, fusion, Multiset.count_singleton]⟩

/-- The label `one` occurs once in `X 0 ⊗ X 0`. -/
theorem fusionCoeff_X_X_one : fusionCoeff N (hN := hN) (X 0) (X 0) one = 1 := by
  have h : (allY N (hN := hN)).count one = 0 := count_allY_of_ne fun k hk => by simp
  simp [fusionCoeff, fusion, h]

/-- Every label `Y i` occurs once in `X 0 ⊗ X 0`. -/
theorem fusionCoeff_X_X_Y (i : ℕ) (hi : IsIndex N i) :
    fusionCoeff N (hN := hN) (X 0) (X 0) (Y i hi) = 1 := by
  simp [fusionCoeff, fusion, count_allY_Y]

/-- The labels that occur in `X 0 ⊗ X 0` are `one` and the `Y i`. -/
theorem eq_one_or_eq_Y_of_fusionCoeff_X_X_ne_zero {l : Label N hN}
    (h : fusionCoeff N (X 0) (X 0) l ≠ 0) : l = one ∨ ∃ i hi, l = Y i hi := by
  by_contra hl
  rw [not_or] at hl
  refine h ?_
  have h2 : (allY N).count l = 0 := count_allY_of_ne fun k hk hlk => hl.2 ⟨k, hk, hlk⟩
  simp [fusionCoeff, fusion, h2, hl.1]

/-- `Y i ⊗ Y i = one + Z + Y (min (2 i) (N - 2 i))`, the last term being absent when its index is
out of range. -/
theorem fusion_Y_self (i : ℕ) (hi : IsIndex N i) :
    fusion N (hN := hN) (Y i hi) (Y i hi) = {one, Z} + yOf N (min (2 * i) (N - 2 * i)) := by
  simp [fusion]

/-- The label `one` occurs once in `Y i ⊗ Y i`. -/
theorem fusionCoeff_Y_Y_one (i : ℕ) (hi : IsIndex N i) :
    fusionCoeff N (hN := hN) (Y i hi) (Y i hi) one = 1 := by
  have h : (yOf N (min (2 * i) (N - 2 * i)) (hN := hN)).count one = 0 :=
    Multiset.count_eq_zero.2 fun hmem => by
      obtain ⟨h, h'⟩ := eq_Y_of_mem_yOf hmem
      cases h'
  rw [fusionCoeff, fusion_Y_self, Multiset.count_add, h]
  simp

/-- The squares of the multiplicities of the labels in `Y i ⊗ Y i` add up to at most three: no
label occurs twice, and at most three labels occur. -/
theorem sum_sq_fusionCoeff_Y_Y_le (i : ℕ) (hi : IsIndex N i) :
    ∑ l, fusionCoeff N (hN := hN) (Y i hi) (Y i hi) l ^ 2 ≤ 3 := by
  have hnodup : (fusion N (hN := hN) (Y i hi) (Y i hi)).Nodup := by
    rw [fusion_Y_self]
    unfold yOf
    split <;> simp
  have hcard : (fusion N (hN := hN) (Y i hi) (Y i hi)).card ≤ 3 := by
    rw [fusion_Y_self]
    unfold yOf
    split <;> simp
  calc ∑ l, fusionCoeff N (Y i hi) (Y i hi) l ^ 2
      ≤ ∑ l, (fusion N (hN := hN) (Y i hi) (Y i hi)).count l := Finset.sum_le_sum fun l _ => by
        have h1 := Multiset.nodup_iff_count_le_one.1 hnodup l
        unfold fusionCoeff
        nlinarith
    _ = (fusion N (hN := hN) (Y i hi) (Y i hi)).card :=
        Multiset.sum_count_eq_card fun a _ => Finset.mem_univ a
    _ ≤ 3 := hcard

end Metaplectic

namespace Metaplectic

open TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion ℂ C]

/-- What the fusion rules of `SO(N)₂`, `N > 1` odd, give in a braided fusion category: an
invertible object `Z` of order two, not isomorphic to the unit, whose double braidings with
itself and with the objects `Y i` are trivial and whose double braiding with `X` is a sign;
simple objects `Y i` fixed by `Z`; and the decomposition of `X ⊗ X` into the unit object and
the `Y i`. -/
theorem exists_objects_of_hasFusionRules (N : ℕ) (hN : 1 < N) (hodd : Odd N) (L : Label N hodd → C)
    (hL : RealisesFusionRules ℂ (fusionCoeff N) L) :
    ∃ (_ι : L Label.Z ⊗ L Label.Z ≅ 𝟙_ C) (μ : ℂ) (r : ℕ) (Y : Fin r → C)
      (p₀ : L (Label.X 0) ⊗ L (Label.X 0) ⟶ 𝟙_ C) (q₀ : 𝟙_ C ⟶ L (Label.X 0) ⊗ L (Label.X 0))
      (p : ∀ i, L (Label.X 0) ⊗ L (Label.X 0) ⟶ Y i)
      (q : ∀ i, Y i ⟶ L (Label.X 0) ⊗ L (Label.X 0)),
      (∀ f : 𝟙_ C ⟶ L Label.Z, f = 0) ∧ μ * μ = 1 ∧
      (β_ (L Label.Z) (L (Label.X 0))).hom ≫ (β_ (L (Label.X 0)) (L Label.Z)).hom =
        μ • 𝟙 (L Label.Z ⊗ L (Label.X 0)) ∧
      (β_ (L Label.Z) (L Label.Z)).hom ≫ (β_ (L Label.Z) (L Label.Z)).hom =
        𝟙 (L Label.Z ⊗ L Label.Z) ∧
      0 < r ∧ (∀ i, Simple (Y i)) ∧ (∀ i, Nonempty (Y i ⊗ L Label.Z ≅ Y i)) ∧
      (∀ i, Nonempty (L Label.Z ⊗ Y i ≅ Y i)) ∧
      (∀ i, (β_ (L Label.Z) (Y i)).hom ≫ (β_ (Y i) (L Label.Z)).hom = 𝟙 (L Label.Z ⊗ Y i)) ∧
      (∀ i, Module.finrank ℂ (𝟙_ C ⟶ Y i ⊗ Y i) = 1) ∧
      (∀ i, Module.finrank ℂ (Y i ⊗ Y i ⟶ Y i ⊗ Y i) ≤ 3) ∧
      p₀ ≫ q₀ + ∑ i, p i ≫ q i = 𝟙 (L (Label.X 0) ⊗ L (Label.X 0)) ∧ q₀ ≠ 0 := by
  have := IsLocallyFinite.hasKernels ℂ C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := ℂ) X Y
  have hunit := hL.simple_unit
  obtain ⟨u⟩ := hL.unit_iso
  have hr : 0 < (N - 1) / 2 := by
    obtain ⟨k, rfl⟩ := hodd
    omega
  have hidx : ∀ i : Fin ((N - 1) / 2), IsIndex N (i + 1) := fun i => ⟨by omega, by omega⟩
  -- the object `Z`
  obtain ⟨ι₀⟩ := hL.nonempty_tensor_iso Label.Z Label.Z Label.one fusionCoeff_Z_Z
  have hZ0 : ∀ f : 𝟙_ C ⟶ L Label.Z, f = 0 := fun f => by
    have h0 := hL.finrank_hom Label.one Label.Z
    rw [if_neg (by simp)] at h0
    have := (finrank_zero_iff (R := ℂ)).1 h0
    rw [← cancel_epi u.hom, Subsingleton.elim (u.hom ≫ f) 0, comp_zero]
  have hz : ∀ a, Simple (L Label.Z ⊗ L a) := fun a => by
    obtain ⟨l₀, hl₀⟩ := exists_fusionCoeff_Z_eq_ite a
    obtain ⟨e⟩ := hL.nonempty_tensor_iso Label.Z a l₀ hl₀
    have := hL.simple l₀
    exact Simple.of_iso e
  obtain ⟨m, hm, hm0, hmul⟩ := hL.exists_doubleBraiding_eq_smul Label.Z hz
  have hμ : m (Label.X 0) * m (Label.X 0) = 1 := by
    rw [← hmul (Label.X 0) (Label.X 0) Label.one (by rw [fusionCoeff_X_X_one]; exact one_ne_zero)]
    exact hm0
  have hmY : ∀ i hi, m (Label.Y i hi) = 1 := fun i hi => by
    rw [hmul (Label.X 0) (Label.X 0) (Label.Y i hi)
      (by rw [fusionCoeff_X_X_Y]; exact one_ne_zero), hμ]
  have hmZ : m Label.Z = 1 := by
    have h1 : IsIndex N 1 := ⟨le_rfl, hr⟩
    have h2 := hmul Label.Z (Label.Y 1 h1) (Label.Y 1 h1)
      (by rw [fusionCoeff_Z_Y, if_pos rfl]; exact one_ne_zero)
    rw [hmY, mul_one] at h2
    exact h2.symm
  -- the decomposition of `X ⊗ X`
  obtain ⟨lab, hnone, hsome⟩ : ∃ lab : Option (Fin ((N - 1) / 2)) → Label N hodd,
      lab none = Label.one ∧ ∀ i, lab (some i) = Label.Y (i + 1) (hidx i) :=
    ⟨fun x => x.elim Label.one fun i => Label.Y (i + 1) (hidx i), rfl, fun _ => rfl⟩
  have hinj : Function.Injective lab := by
    rintro (_ | x) (_ | y) hxy
    · rfl
    · rw [hnone, hsome] at hxy
      cases hxy
    · rw [hnone, hsome] at hxy
      cases hxy
    · rw [hsome, hsome] at hxy
      simp only [Label.Y.injEq, add_left_inj, Fin.val_inj] at hxy
      rw [hxy]
  obtain ⟨b, ⟨hb⟩, ⟨e⟩⟩ := hL.exists_bicone_of_injective (Label.X 0) (Label.X 0) lab hinj
    (by
      rintro (_ | x)
      · rw [hnone]
        exact fusionCoeff_X_X_one
      · rw [hsome]
        exact fusionCoeff_X_X_Y _ _)
    (fun l hl => by
      rcases eq_one_or_eq_Y_of_fusionCoeff_X_X_ne_zero hl with rfl | ⟨i, hi, rfl⟩
      · exact ⟨none, hnone⟩
      · refine ⟨some ⟨i - 1, by have := hi.1; have := hi.2; omega⟩, ?_⟩
        rw [hsome]
        simp only [Label.Y.injEq]
        have := hi.1
        omega)
  obtain ⟨u'⟩ : Nonempty (L (lab none) ≅ 𝟙_ C) := by
    rw [hnone]
    exact ⟨u⟩
  have hsum : (e.hom ≫ b.π none ≫ u'.hom) ≫ (u'.inv ≫ b.ι none ≫ e.inv) +
      ∑ i, (e.hom ≫ b.π (some i)) ≫ (b.ι (some i) ≫ e.inv) =
        𝟙 (L (Label.X 0) ⊗ L (Label.X 0)) := by
    have h1 : (e.hom ≫ b.π none ≫ u'.hom) ≫ u'.inv ≫ b.ι none ≫ e.inv =
        e.hom ≫ (b.π none ≫ b.ι none) ≫ e.inv := by
      simp
    have h2 : ∀ i : Fin ((N - 1) / 2), (e.hom ≫ b.π (some i)) ≫ b.ι (some i) ≫ e.inv =
        e.hom ≫ (b.π (some i) ≫ b.ι (some i)) ≫ e.inv := fun i => by
      simp
    rw [h1, Finset.sum_congr rfl fun i _ => h2 i, ← Preadditive.comp_sum,
      ← Preadditive.comp_add, ← Preadditive.sum_comp, ← Preadditive.add_comp,
      ← Fintype.sum_option fun x => b.π x ≫ b.ι x, IsBilimit.total hb, Category.id_comp,
      e.hom_inv_id]
  have hq₀ : u'.inv ≫ b.ι none ≫ e.inv ≠ 0 := fun h0 => by
    have h1 : (u'.inv ≫ b.ι none ≫ e.inv) ≫ e.hom ≫ b.π none ≫ u'.hom = 𝟙 (𝟙_ C) := by
      simp
    rw [h0, zero_comp] at h1
    exact id_nonzero (𝟙_ C) h1.symm
  refine ⟨ι₀ ≪≫ u, m (Label.X 0), (N - 1) / 2, fun i => L (lab (some i)),
    e.hom ≫ b.π none ≫ u'.hom, u'.inv ≫ b.ι none ≫ e.inv, fun i => e.hom ≫ b.π (some i),
    fun i => b.ι (some i) ≫ e.inv, hZ0, hμ, hm _, ?_, hr, fun i => hL.simple _, fun i => ?_,
    fun i => ?_, fun i => ?_, fun i => ?_, fun i => ?_, hsum, hq₀⟩
  · rw [hm, hmZ, one_smul]
  · beta_reduce
    rw [hsome]
    exact hL.nonempty_tensor_iso _ Label.Z _ (fusionCoeff_Y_Z _ _)
  · beta_reduce
    rw [hsome]
    exact hL.nonempty_tensor_iso Label.Z _ _ (fusionCoeff_Z_Y _ _)
  · beta_reduce
    rw [hsome, hm, hmY, one_smul]
  · beta_reduce
    rw [hsome, ← (Linear.homCongr ℂ u (Iso.refl _)).finrank_eq]
    exact (hL.fusionCoeff_eq _ _ Label.one).trans (fusionCoeff_Y_Y_one _ _)
  · beta_reduce
    rw [hsome, hL.finrank_end_tensor]
    exact sum_sq_fusionCoeff_Y_Y_le _ _

end Metaplectic
