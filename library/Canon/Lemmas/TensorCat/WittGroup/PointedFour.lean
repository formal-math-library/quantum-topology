import Canon.Lemmas.TensorCat.CondensableUnique
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.Lemmas.TensorCat.PointedBraided.Classification
import Canon.Lemmas.TensorCat.PointedBraided.Correspondence
import Canon.Lemmas.TensorCat.PointedBraided.MugerCentre
import Canon.Lemmas.TensorCat.StrongFrobenius.Core
import Canon.Lemmas.TensorCat.WittGroup.FourElementForm
import Mathlib.Algebra.CharZero.Defs

/-!
# Pointed non-degenerate categories of dimension four with a fermion

Let `C` be a pointed braided fusion category with trivial Müger centre, of Frobenius–Perron
dimension four, and `f` an object with `f ⊗ f ≅ 𝟙` and `c_{f,f} = -1`.  The other two simple
objects have the same self-braiding scalar `ω`, an eighth root of unity.

* `TensorCat.PointedFour.exists_invariant`: the simple objects and `ω`.
* `TensorCat.PointedFour.exists_isCondensable`: for `ω = 1` there is a condensable algebra of
  dimension two, that is a Lagrangian one.
* `TensorCat.PointedFour.eq_one_of_isCondensable`: such an algebra exists only for `ω = 1`.
* `TensorCat.PointedFour.isBraidedEquivalent_of_invariant_eq`: `ω` determines the category.
* `TensorCat.PointedFour.exists_of_pow_eight`: every eighth root of unity occurs.

The classification of metric groups of order four is `TensorCat.FermionFour`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped MonObj

universe w v u v₁ u₁

namespace TensorCat

namespace PointedFour

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- The group of simple objects of a pointed category of dimension four with a fermion carries
a non-degenerate form with the fermion as a distinguished element. -/
theorem exists_fermionFour (hP : IsPointed C) (hM : HasTrivialMugerCenter C)
    (h4 : FPdimCat k C = 4) {f : C} (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) :
    ∃ (G : Type u) (_ : CommGroup G) (x : G → C) (q : G → kˣ) (g₀ : G),
      IsGroupOfSimples x ∧
      (∀ (g : G) (X : C), Nonempty (X ≅ x g) → (β_ X X).hom = (q g : k) • 𝟙 (X ⊗ X)) ∧
      Nonempty (f ≅ x g₀) ∧ FermionFour q g₀ := by
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  obtain ⟨x, hx⟩ := hP.exists_isGroupOfSimples h1
  let : CommGroup (Skeleton C)ˣ :=
    { (inferInstance : Group (Skeleton C)ˣ) with mul_comm := fun g h => hx.mul_comm g h }
  obtain ⟨e⟩ := hff
  obtain ⟨g₀, ⟨i⟩⟩ := hx.exists_iso f (simple_of_tensorIso_unit e e)
  obtain ⟨q, hq'⟩ := hx.exists_units_braiding_self (k := k)
  have hq := fun g => hq' g _ ⟨Iso.refl (x g)⟩
  refine ⟨_, inferInstance, x, q, g₀, hx, hq', ⟨i⟩, ?_⟩
  refine ⟨?_, hx.selfBraiding_inv hq, hx.polar_mul_left hq,
    (hx.hasTrivialMugerCenter_iff_radical hq).1 hM,
    (hx.mul_self_eq_one_iff h1 g₀).2 ⟨tensorIso i.symm i.symm ≪≫ e⟩, ?_, two_ne_zero⟩
  · have hr := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hP
    rw [h4, hx.rank_eq_card] at hr
    exact_mod_cast hr.symm
  · have hneg : (β_ f f).hom = (-1 : k) • 𝟙 (f ⊗ f) := by rw [hβ, neg_one_smul]
    have h2 := braiding_self_eq_smul_of_iso i hneg
    rw [hq g₀] at h2
    exact Units.ext ((hx.smul_id_tensor_injective g₀ g₀ h2).trans (by simp))

omit [IsAlgClosed k] [CharZero k] [IsFusion k C] [BraidedCategory C] in
/-- A simple object isomorphic to neither `𝟙` nor `f` has class outside `{1, g₀}`. -/
theorem ne_of_isEmpty {G : Type v₁} [Group G] {x : G → C} (hx : IsGroupOfSimples x)
    (h1 : Simple (𝟙_ C)) {f X : C} {g₀ g : G} (i : f ≅ x g₀) (j : X ≅ x g)
    (hX1 : IsEmpty (X ≅ 𝟙_ C)) (hXf : IsEmpty (X ≅ f)) : g ≠ 1 ∧ g ≠ g₀ := by
  obtain ⟨l⟩ := hx.unit_iso h1
  constructor <;> rintro rfl
  · exact hX1.false (j ≪≫ l)
  · exact hXf.false (j ≪≫ i.symm)

/-- **The invariant of a pointed category of dimension four.** Besides `𝟙` and the fermion `f`
there are two simple objects `a` and `f ⊗ a`; they braid with themselves by one and the same
eighth root of unity `ω`, and `a ⊗ a` is `𝟙` when `ω ^ 4 = 1` and `f` otherwise. -/
theorem exists_invariant (hP : IsPointed C) (hM : HasTrivialMugerCenter C)
    (h4 : FPdimCat k C = 4) {f : C} (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) :
    ∃ (a : C) (ω : kˣ), Simple a ∧ IsEmpty (a ≅ 𝟙_ C) ∧ IsEmpty (a ≅ f) ∧ ω ^ 8 = 1 ∧
      (∀ X : C, Simple X → IsEmpty (X ≅ 𝟙_ C) → IsEmpty (X ≅ f) →
        (β_ X X).hom = (ω : k) • 𝟙 (X ⊗ X)) ∧
      (∀ X : C, Simple X → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f) ∨ Nonempty (X ≅ a) ∨
        Nonempty (X ≅ f ⊗ a)) ∧
      (Nonempty (a ⊗ a ≅ 𝟙_ C) ↔ ω ^ 4 = 1) ∧ (ω ^ 4 ≠ 1 → Nonempty (a ⊗ a ≅ f)) := by
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨G, _, x, q, g₀, hx, hq, ⟨i⟩, hF⟩ := exists_fermionFour hP hM h4 hff hβ
  obtain ⟨c, hc, hcf, hall⟩ := hF.exists_gen
  obtain ⟨l⟩ := hx.unit_iso h1
  refine ⟨x c, q c, hx.simple c, ⟨fun e => hc (hx.eq_of_iso (e ≪≫ l.symm))⟩,
    ⟨fun e => hcf (hx.eq_of_iso (e ≪≫ i))⟩, hF.map_pow_eight hc hcf,
    fun X hX hX1 hXf => ?_, fun X hX => ?_, ?_, fun h => ?_⟩
  · obtain ⟨g, ⟨j⟩⟩ := hx.exists_iso X hX
    obtain ⟨hg, hgf⟩ := ne_of_isEmpty hx h1 i j hX1 hXf
    rw [← hF.map_eq hc hcf hg hgf]
    exact hq g X ⟨j⟩
  · obtain ⟨g, ⟨j⟩⟩ := hx.exists_iso X hX
    rcases hall g with rfl | rfl | rfl | rfl
    · exact Or.inl ⟨j ≪≫ l⟩
    · exact Or.inr (Or.inl ⟨j ≪≫ i.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨j⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨j ≪≫ (hx.tensor_iso g₀ c).some.symm ≪≫
        tensorIso i.symm (Iso.refl _)⟩))
  · rw [← hx.mul_self_eq_one_iff h1, hF.mul_self_eq_one_iff hc hcf]
  · have e := (hF.mul_self_eq hc hcf).resolve_left fun e => h ((hF.mul_self_eq_one_iff hc hcf).1 e)
    exact ⟨(hx.tensor_iso c c).some ≪≫ eqToIso (congrArg x e) ≪≫ i.symm⟩

/-- **A boson gives a Lagrangian algebra.** If a simple object other than `𝟙` has trivial
self-braiding, there is a condensable algebra whose dimension squared is that of the
category. -/
theorem exists_isCondensable (hP : IsPointed C) (hM : HasTrivialMugerCenter C)
    (h4 : FPdimCat k C = 4) {f : C} (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) {a : C} [Simple a] (ha1 : IsEmpty (a ≅ 𝟙_ C))
    (haf : IsEmpty (a ≅ f)) (ha : (β_ a a).hom = 𝟙 (a ⊗ a)) :
    ∃ (A : C) (_ : MonObj A) (_ : IsCommMonObj A),
      IsCondensable k A ∧ FPdim A ^ 2 = FPdimCat k C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : HasZeroObject C := hasZeroObject_of_hasFiniteBiproducts C
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨G, _, x, q, g₀, hx, hq, ⟨i⟩, hF⟩ := exists_fermionFour hP hM h4 hff hβ
  obtain ⟨g, ⟨j⟩⟩ := hx.exists_iso a inferInstance
  obtain ⟨hg, hgf⟩ := ne_of_isEmpty hx h1 i j ha1 haf
  have hqg : q g = 1 := by
    have h := hq g a ⟨j⟩
    rw [ha] at h
    have := hx.simple_tensor (inferInstance : Simple a) (inferInstance : Simple a)
    refine Units.ext (smul_left_injective k (id_nonzero (a ⊗ a)) ?_)
    simp only [Units.val_one, one_smul]
    exact h.symm
  obtain ⟨ε⟩ : Nonempty (a ⊗ a ≅ 𝟙_ C) := by
    obtain ⟨t⟩ := (hx.mul_self_eq_one_iff h1 g).1
      ((hF.mul_self_eq_one_iff hg hgf).2 (by rw [hqg, one_pow]))
    exact ⟨tensorIso j j ≪≫ t⟩
  obtain ⟨A, _, _, hA, b, e, ⟨hb⟩, -, -⟩ := exists_isCondensable_of_boson k two_ne_zero a ε ha
    (fun φ => by
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k φ
      exact ⟨c, hc.symm⟩)
    (id_nonzero _) (fun φ => by
      by_contra hne
      have := isIso_of_hom_simple hne
      exact ha1.false (asIso φ).symm)
  refine ⟨A, inferInstance, inferInstance, hA, ?_⟩
  have hdim : FPdim A = 2 := by
    rw [FrobeniusPerron.FPdim_eq_of_iso e,
      AdditiveOnShortExact.map_binaryBicone (FPdim : C → ℝ)
        (fun _ hS => FrobeniusPerron.FPdim_shortExact k hS) b hb,
      FrobeniusPerron.FPdim_unit k,
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k a).1 (hP a inferInstance)]
    norm_num
  rw [hdim, h4]
  norm_num

/-- **Only `ω = 1` has a Lagrangian algebra.** If the category has a condensable algebra of
dimension squared four, the scalar of the simple objects other than `𝟙` and `f` is `1`. -/
theorem eq_one_of_isCondensable (hP : IsPointed C) (hM : HasTrivialMugerCenter C)
    (h4 : FPdimCat k C = 4) {f : C} (hff : Nonempty (f ⊗ f ≅ 𝟙_ C))
    (hβ : (β_ f f).hom = -𝟙 (f ⊗ f)) {a : C} [Simple a] (ha1 : IsEmpty (a ≅ 𝟙_ C))
    (haf : IsEmpty (a ≅ f)) {ω : k} (ha : (β_ a a).hom = ω • 𝟙 (a ⊗ a))
    {A : C} [MonObj A] (hA : IsCondensable k A) (hL : FPdim A ^ 2 = 4) : ω = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have := IsLocallyFinite.hasKernels k C
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  obtain ⟨hcomm, hs, hconn⟩ := id hA
  have hA2 : FPdim A = 2 := by
    have h0 : 0 ≤ FPdim A := by
      by_cases hz : IsZero A
      · have : Subsingleton (𝟙_ C ⟶ A) := ⟨fun φ ψ => hz.eq_of_tgt φ ψ⟩
        rw [Module.finrank_zero_of_subsingleton] at hconn
        exact absurd hconn zero_ne_one
      · exact zero_le_one.trans (FrobeniusPerron.one_le_FPdim k A hz)
    nlinarith
  obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨e⟩⟩ := exists_bicone_simple k A
  have hn : n = 2 := by
    have h := FPdim_bicone k b hb
    rw [← FrobeniusPerron.FPdim_eq_of_iso e, hA2, Finset.sum_congr rfl fun i _ =>
      (FrobeniusPerron.isInvertible_iff_FPdim_eq_one k (S i)).1 (hP (S i) (hS i))] at h
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  subst hn
  have htot : b.π 0 ≫ b.ι 0 + b.π 1 ≫ b.ι 1 = 𝟙 b.pt :=
    (Fin.sum_univ_two fun i => b.π i ≫ b.ι i).symm.trans (IsBilimit.total hb)
  -- one summand is the unit object
  obtain ⟨φ, hφ, hspan⟩ := finrank_eq_one_iff'.1 hconn
  obtain ⟨i₀, ⟨t₀⟩⟩ : ∃ i, Nonempty (𝟙_ C ≅ S i) := by
    by_contra! hno
    apply hφ
    have hz : ∀ i, φ ≫ e.hom ≫ b.π i = 0 := fun i => by
      by_contra hne
      have := hS i
      have := isIso_of_hom_simple hne
      exact (hno i).false (asIso (φ ≫ e.hom ≫ b.π i))
    calc φ = (φ ≫ e.hom ≫ 𝟙 b.pt) ≫ e.inv := by simp
      _ = 0 := by
        rw [← htot]
        simp only [Preadditive.comp_add]
        simp only [← Category.assoc] at hz ⊢
        simp [hz]
  obtain ⟨i₁, hne, htot'⟩ : ∃ i₁, i₀ ≠ i₁ ∧ b.π i₀ ≫ b.ι i₀ + b.π i₁ ≫ b.ι i₁ = 𝟙 b.pt := by
    fin_cases i₀
    · exact ⟨1, by decide, htot⟩
    · exact ⟨0, by decide, by rw [add_comm]; exact htot⟩
  -- and the other one is not
  have hX1 : IsEmpty (S i₁ ≅ 𝟙_ C) := ⟨fun t => by
    obtain ⟨c, hc⟩ := hspan (t₀.hom ≫ b.ι i₀ ≫ e.inv)
    obtain ⟨d, hd⟩ := hspan (t.inv ≫ b.ι i₁ ≫ e.inv)
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      apply id_nonzero (𝟙_ C)
      calc 𝟙 (𝟙_ C) = (t₀.hom ≫ b.ι i₀ ≫ e.inv) ≫ e.hom ≫ b.π i₀ ≫ t₀.inv := by simp
        _ = 0 := by rw [← hc, zero_comp]
    apply id_nonzero (𝟙_ C)
    calc 𝟙 (𝟙_ C) = (t.inv ≫ b.ι i₁ ≫ e.inv) ≫ e.hom ≫ b.π i₁ ≫ t.hom := by simp
      _ = (d * c⁻¹) • ((t₀.hom ≫ b.ι i₀ ≫ e.inv) ≫ e.hom ≫ b.π i₁ ≫ t.hom) := by
        rw [← hd, ← hc, Linear.smul_comp, Linear.smul_comp, smul_smul, mul_assoc,
          inv_mul_cancel₀ hc0, mul_one]
      _ = 0 := by simp [bicone_ι_π_ne_assoc b hne]⟩
  have := hS i₁
  let B : BinaryBicone (𝟙_ C) (S i₁) :=
    { pt := b.pt
      fst := b.π i₀ ≫ t₀.inv
      snd := b.π i₁
      inl := t₀.hom ≫ b.ι i₀
      inr := b.ι i₁
      inl_fst := by simp
      inl_snd := by simp [bicone_ι_π_ne b hne]
      inr_fst := by simp [bicone_ι_π_ne_assoc b (Ne.symm hne)]
      inr_snd := by simp }
  have hB : B.IsBilimit := isBinaryBilimitOfTotal B (by simpa [B] using htot')
  -- the group and the class of the second summand
  obtain ⟨G, _, x, q, g₀, hx, hq, ⟨i⟩, hF⟩ := exists_fermionFour hP hM h4 hff hβ
  obtain ⟨g, ⟨j⟩⟩ := hx.exists_iso (S i₁) inferInstance
  obtain ⟨c, ⟨l⟩⟩ := hx.exists_iso a inferInstance
  obtain ⟨hc, hcf⟩ := ne_of_isEmpty hx h1 i l ha1 haf
  have := hx.simple_tensor (inferInstance : Simple a) (inferInstance : Simple a)
  obtain rfl : ω = q c := smul_left_injective k (id_nonzero (a ⊗ a)) (ha.symm.trans (hq c a ⟨l⟩))
  have hg : g ≠ 1 := by
    rintro rfl
    exact hX1.false (j ≪≫ (hx.unit_iso h1).some)
  obtain ⟨u⟩ := hx.tensor_iso g g
  have hS2 : Simple (S i₁ ⊗ S i₁) := hx.simple_tensor (hS i₁) (hS i₁)
  -- its square is the unit object, as the multiplication does not vanish on it
  have hgg : g * g = 1 := by
    by_contra hgg
    have hXX : ∀ s : S i₁ ⊗ S i₁ ⟶ A, s = 0 := fun s => by
      have hz : ∀ (m : Fin 2), s ≫ e.hom ≫ b.π m = 0 := fun m => by
        by_contra hne'
        have := hS m
        have := isIso_of_hom_simple hne'
        have r := ((tensorIso j j ≪≫ u).symm ≪≫ asIso (s ≫ e.hom ≫ b.π m))
        rcases (show m = i₀ ∨ m = i₁ by omega) with rfl | rfl
        · exact hgg (hx.eq_of_iso (r ≪≫ t₀.symm ≪≫ (hx.unit_iso h1).some.symm))
        · exact hg (mul_eq_left.1 (hx.eq_of_iso (r ≪≫ j)))
      calc s = (s ≫ e.hom ≫ 𝟙 b.pt) ≫ e.inv := by simp
        _ = 0 := by
          rw [← htot]
          simp only [Preadditive.comp_add]
          simp only [← Category.assoc] at hz ⊢
          simp [hz]
    obtain ⟨σ, hσ, hσl, hσr⟩ := hs
    have hU : ∀ φ : 𝟙_ C ⟶ 𝟙_ C, ∃ c : k, φ = c • 𝟙 _ := fun φ => by
      obtain ⟨c, hc⟩ := endomorphism_simple_eq_smul_id k φ
      exact ⟨c, hc.symm⟩
    have hX0 : ∀ φ : 𝟙_ C ⟶ S i₁, φ = 0 := fun φ => by
      by_contra hne'
      have := isIso_of_hom_simple hne'
      exact hX1.false (asIso φ).symm
    have h00 : (B.inl ≫ e.inv) ≫ (e.hom ≫ B.fst) = 𝟙 (𝟙_ C) := by
      rw [Category.assoc, e.inv_hom_id_assoc, B.inl_fst]
    have h11 : (B.inr ≫ e.inv) ≫ (e.hom ≫ B.snd) = 𝟙 (S i₁) := by
      rw [Category.assoc, e.inv_hom_id_assoc, B.inr_snd]
    have htotA : (e.hom ≫ B.fst) ≫ (B.inl ≫ e.inv) + (e.hom ≫ B.snd) ≫ (B.inr ≫ e.inv) = 𝟙 A := by
      calc _ = e.hom ≫ (B.fst ≫ B.inl + B.snd ≫ B.inr) ≫ e.inv := by simp
        _ = 𝟙 A := by rw [IsBilimit.binary_total hB]; simp [B]
    obtain ⟨α, hα, hη⟩ :=
      UnitSum.exists_unit_eq_smul_inl h00 htotA hX0 hU (MonObj.one_mul A) (id_nonzero _)
    exact UnitSum.inr_tensor_inr_mul_ne_zero h00 h11 htotA hX0 hU (MonObj.one_mul A)
      (MonObj.mul_one A) (id_nonzero _) (id_nonzero _) hα hη σ hσ hσl hσr (hXX _)
  -- so it is a boson
  obtain ⟨ε'⟩ := (hx.mul_self_eq_one_iff h1 g).1 hgg
  obtain ⟨e', hη, φ', hμ⟩ :=
    exists_iso_unit_eq_inl_of_isCondensable (k := k) B hB e (tensorIso j j ≪≫ ε') hA
  have hη0 : η[A] ≠ 0 := fun h0 => id_nonzero (𝟙_ C) <| by
    rw [← B.inl_fst, ← hη, h0, zero_comp, zero_comp]
  have hqg : q g = 1 := by
    have hcm : (β_ (S i₁) (S i₁)).hom ≫ ((B.inr ≫ e'.inv) ⊗ₘ (B.inr ≫ e'.inv)) ≫ μ[A] =
        ((B.inr ≫ e'.inv) ⊗ₘ (B.inr ≫ e'.inv)) ≫ μ[A] := by
      rw [← BraidedCategory.braiding_naturality_assoc, IsCommMonObj.mul_comm]
    rw [hμ, hq g _ ⟨j⟩, Linear.smul_comp, Category.id_comp] at hcm
    have hne' : φ'.hom ≫ η[A] ≠ 0 := fun h0 => hη0 (by
      rw [← cancel_epi φ'.hom, h0, comp_zero])
    exact Units.ext (smul_left_injective k hne' (hcm.trans (one_smul k _).symm))
  by_cases hgf : g = g₀
  · rw [hgf, hF.fermion_value] at hqg
    exact absurd (congrArg Units.val hqg) (by norm_num)
  · rw [hF.map_eq hg hgf hc hcf, hqg, Units.val_one]

variable {D : Type u₁} [Category.{v₁} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]

/-- **The invariant determines the category.** Two such categories in which simple objects
other than the unit and the fermion braid with themselves by the same scalar are braided
equivalent. -/
theorem isBraidedEquivalent_of_invariant_eq
    (hP : IsPointed C) (hM : HasTrivialMugerCenter C) (h4 : FPdimCat k C = 4) {f : C}
    (hff : Nonempty (f ⊗ f ≅ 𝟙_ C)) (hβ : (β_ f f).hom = -𝟙 (f ⊗ f))
    {a : C} [Simple a] (ha1 : IsEmpty (a ≅ 𝟙_ C)) (haf : IsEmpty (a ≅ f))
    (hP' : IsPointed D) (hM' : HasTrivialMugerCenter D) (h4' : FPdimCat k D = 4) {f' : D}
    (hff' : Nonempty (f' ⊗ f' ≅ 𝟙_ D)) (hβ' : (β_ f' f').hom = -𝟙 (f' ⊗ f'))
    {a' : D} [Simple a'] (ha1' : IsEmpty (a' ≅ 𝟙_ D)) (haf' : IsEmpty (a' ≅ f'))
    {ω : k} (ha : (β_ a a).hom = ω • 𝟙 (a ⊗ a)) (ha' : (β_ a' a').hom = ω • 𝟙 (a' ⊗ a')) :
    IsBraidedEquivalent k C D := by
  obtain ⟨G, _, x, q, g₀, hx, hq, ⟨i⟩, hF⟩ := exists_fermionFour hP hM h4 hff hβ
  obtain ⟨H, _, y, r, h₀, hy, hr, ⟨i'⟩, hF'⟩ := exists_fermionFour hP' hM' h4' hff' hβ'
  obtain ⟨g, ⟨j⟩⟩ := hx.exists_iso a inferInstance
  obtain ⟨h, ⟨j'⟩⟩ := hy.exists_iso a' inferInstance
  obtain ⟨hg, hgf⟩ := ne_of_isEmpty hx (IsFusion.simple_unit k C) i j ha1 haf
  obtain ⟨hh, hhf⟩ := ne_of_isEmpty hy (IsFusion.simple_unit k D) i' j' ha1' haf'
  have hω : r h = q g := by
    have := hx.simple_tensor (inferInstance : Simple a) (inferInstance : Simple a)
    have := hy.simple_tensor (inferInstance : Simple a') (inferInstance : Simple a')
    refine Units.ext ?_
    rw [← smul_left_injective k (id_nonzero (a ⊗ a)) (ha.symm.trans (hq g a ⟨j⟩))]
    exact (smul_left_injective k (id_nonzero (a' ⊗ a')) (ha'.symm.trans (hr h a' ⟨j'⟩))).symm
  obtain ⟨e, -, he⟩ := hF.exists_mulEquiv hF' hg hgf hh hhf hω
  have : Finite G := hx.finite
  have : Finite H := hy.finite
  obtain ⟨ζ, Φ, _, hΦ, hfix⟩ := hx.exists_isBraidedEquivalence_to_vecG (k := k)
  obtain ⟨ζ', Φ', _, hΦ', hfix'⟩ := hy.exists_isBraidedEquivalence_to_vecG (k := k)
  exact (isBraidedEquivalent_iff_exists_mulEquiv_of_models hx hy
    (fun g => hq g _ ⟨Iso.refl _⟩) (fun h => hr h _ ⟨Iso.refl _⟩) hΦ hfix hΦ' hfix').2 ⟨e, he⟩

/-- A pre-metric form of order four given by exponents, with a value `-1` on an element of order
two, a second value, and non-degenerate polar, gives a pointed category with that invariant. -/
theorem exists_of_exponent {A : Type} [AddCommGroup A] [Finite A] (hA : Nat.card A = 4)
    {E : Type} [AddCommGroup E] (Φ : E →+ Additive kˣ) (e : A → E) (hneg : ∀ a, e (-a) = e a)
    (hadd : ∀ a b c, e (a + b + c) - (e (a + b) + e c) =
      (e (a + c) - (e a + e c)) + (e (b + c) - (e b + e c)))
    {z : E} (hz : (Φ z).toMul = -1) (hrad : ∀ a, a ≠ 0 → ∃ b, e (a + b) - (e a + e b) = z)
    {f₀ a₀ : A} (hf2 : f₀ + f₀ = 0) (hfe : e f₀ = z) (ha0 : a₀ ≠ 0) (haf : a₀ ≠ f₀) {ω : kˣ}
    (hω : (Φ (e a₀)).toMul = ω) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G)
      (ζ : groupCohomology.mulAbelianCocycles₃ G kˣ)
      (f a : VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)),
      IsFusion k (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) ∧
      IsPointed (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) ∧
      HasTrivialMugerCenter (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) ∧
      FPdimCat k (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) = 4 ∧
      Nonempty (f ⊗ f ≅ 𝟙_ _) ∧ (β_ f f).hom = -𝟙 (f ⊗ f) ∧ Simple a ∧
      IsEmpty (a ≅ 𝟙_ _) ∧ IsEmpty (a ≅ f) ∧
      (β_ a a).hom = (ω : k) • 𝟙 (a ⊗ a) := by
  subst hω
  let P : PreMetricGroup.{0} kˣ :=
    { carrier := A
      form := QuadraticMap.ofMul (fun a => (Φ (e a)).toMul) (fun a => by rw [hneg])
        (fun a b c => by
          have h := congrArg (fun t => (Φ t).toMul) (hadd a b c)
          simpa only [map_sub, map_add, toMul_sub, toMul_add] using h) }
  obtain ⟨ζ, hFus, hx, hq⟩ := VecG.exists_braiding_self_eq_of_preMetricGroup P
  have hq' : ∀ g, _ := fun g => hq g _ ⟨Iso.refl _⟩
  have hval : ∀ a : A, (P.form a).toMul = (Φ (e a)).toMul := fun a => rfl
  have h1 : Simple (𝟙_ (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ))) :=
    IsFusion.simple_unit k _
  refine ⟨Multiplicative A, inferInstance, inferInstance, ζ, _, _, hFus, hx.isPointed, ?_, ?_,
    (hx.mul_self_eq_one_iff h1 (Multiplicative.ofAdd f₀)).1 hf2, ?_,
    hx.simple (Multiplicative.ofAdd a₀), ⟨fun i => ha0 ?_⟩, ⟨fun i => haf ?_⟩, hq' _⟩
  · refine (hx.hasTrivialMugerCenter_iff_radical
      (q := fun g => (P.form g.toAdd).toMul) hq').2 fun g hg => ?_
    by_contra hne
    obtain ⟨b, hb⟩ := hrad g.toAdd fun h0 => hne (Multiplicative.toAdd.injective h0)
    have h := hg (Multiplicative.ofAdd b)
    rw [toAdd_mul, toAdd_ofAdd, hval, hval, hval] at h
    have h' := congrArg (fun t => (Φ t).toMul) hb
    simp only [map_sub, map_add, toMul_sub, toMul_add, h, div_self', hz] at h'
    exact (by norm_num : (1 : k) ≠ -1) (by simpa using congrArg Units.val h')
  · rw [(FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hx.isPointed, hx.rank_eq_card]
    exact_mod_cast hA
  · rw [hq' (Multiplicative.ofAdd f₀), toAdd_ofAdd, hval, hfe, hz, Units.val_neg, Units.val_one,
      neg_one_smul]
  · exact congrArg Multiplicative.toAdd (hx.eq_of_iso (i ≪≫ (hx.unit_iso h1).some.symm))
  · exact congrArg Multiplicative.toAdd (hx.eq_of_iso i)

/-- **Every eighth root of unity occurs** as the invariant of a pointed non-degenerate category
of dimension four with a fermion. -/
theorem exists_of_pow_eight (ω : kˣ) (hω : ω ^ 8 = 1) :
    ∃ (G : Type) (_ : CommGroup G) (_ : Finite G)
      (ζ : groupCohomology.mulAbelianCocycles₃ G kˣ)
      (f a : VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)),
      IsFusion k (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) ∧
      IsPointed (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) ∧
      HasTrivialMugerCenter (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) ∧
      FPdimCat k (VecG k (groupCohomology.mulAbelianCocycles₃.toCocycle ζ)) = 4 ∧
      Nonempty (f ⊗ f ≅ 𝟙_ _) ∧ (β_ f f).hom = -𝟙 (f ⊗ f) ∧ Simple a ∧
      IsEmpty (a ≅ 𝟙_ _) ∧ IsEmpty (a ≅ f) ∧ (β_ a a).hom = (ω : k) • 𝟙 (a ⊗ a) := by
  let pw : ∀ n : ℕ, ∀ t : kˣ, t ^ n = 1 → (ZMod n →+ Additive kˣ) := fun n t ht =>
    ZMod.lift n ⟨zmultiplesHom (Additive kˣ) (Additive.ofMul t), by
      simp [← ofMul_pow, ht]⟩
  have hpw : ∀ n t ht (m : ℕ), pw n t ht (m : ZMod n) = Additive.ofMul (t ^ m) :=
    fun n t ht m => by
      rw [← Int.cast_natCast, ZMod.lift_coe]
      simp [← ofMul_pow]
  have h4 : (ω : k) ^ 4 = 1 ∨ (ω : k) ^ 4 = -1 := by
    apply sq_eq_one_iff.1
    rw [← pow_mul]
    simpa using congrArg Units.val hω
  rcases h4 with h4 | h4
  · have hω4 : ω ^ 4 = 1 := Units.ext (by simpa using h4)
    refine exists_of_exponent (k := k) (A := ZMod 2 × ZMod 2)
      (E := ZMod 4 × ZMod 2) (by simp)
      ((pw 4 ω hω4).coprod (pw 2 (-1) (neg_one_sq)))
      (fun p => (if p.2 = 0 then 0 else 1, p.1 + p.1 * p.2)) (by decide) (by decide)
      (z := (0, 1)) ?_ (by decide) (f₀ := (1, 0)) (a₀ := (0, 1)) (by decide) (by decide)
      (by decide) (by decide) ?_
    · have h := hpw 2 (-1) neg_one_sq 1
      rw [Nat.cast_one, pow_one] at h
      simp only [AddMonoidHom.coprod_apply, map_zero, zero_add, h, toMul_ofMul]
    · have h := hpw 4 ω hω4 1
      rw [Nat.cast_one, pow_one] at h
      simp [h]
  · refine exists_of_exponent (k := k) (A := ZMod 4) (E := ZMod 8) (by simp)
      (pw 8 ω hω) (fun j => ((j.val : ZMod 8)) ^ 2) (by decide) (by decide)
      (z := 4) ?_ (by decide) (f₀ := 2) (a₀ := 1) (by decide) (by decide) (by decide) (by decide) ?_
    · have h := hpw 8 ω hω 4
      rw [Nat.cast_ofNat] at h
      rw [h]
      exact Units.ext (by simpa using h4)
    · have h := hpw 8 ω hω 1
      rw [Nat.cast_one, pow_one] at h
      rw [show ((1 : ZMod 4).val : ZMod 8) ^ 2 = 1 by decide, h, toMul_ofMul]

end PointedFour

end TensorCat
