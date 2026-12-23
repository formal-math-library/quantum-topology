import Canon.Other.Proofs.Category.ModularExtension
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Ribbon
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Trace
import Canon.Other.Proofs.Lemmas.Category.FusionSymbols.Realisation
import Canon.Other.Proofs.Lemmas.Category.Modular.FermionOddTwist
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.Condensation
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.IsingSymbols
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.PointedSymbols
import Canon.Other.Proofs.Lemmas.Category.ModularExtension.SuperVectorEmbedding
import Canon.Other.Proofs.Lemmas.Category.TambaraYamagami.Unitary

/-!
# Existence of the minimal modular extensions of super vector spaces

For every sixteenth root of unity `θ` the pointed or Ising symbols and scalars of `θ` define a
unitary modular category with positive dimensions and central charge `θ`, in which super vector
spaces embed onto the centralizer of the fermion.
-/

open CategoryTheory MonoidalCategory Limits Module ComplexConjugate

namespace Canon

universe v u

variable {E : Type u} [Category.{v} E] [Abelian E] [Linear ℂ E] [MonoidalCategory E]
  [MonoidalPreadditive E] [MonoidalLinear ℂ E] [RigidCategory E] [BraidedCategory E]
  [IsFusionCategory ℂ E]

section Bases

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsFusionCategory ℂ C] {L : Type} {fusion : L → L → Finset L} {unit : L}
  {B : FusionBases ℂ C fusion unit} {R : L → L → L → ℂˣ}

/-- A unitary ribbon fusion category with bases in which a label `φ` is a fermion with double
braiding not trivial on the other labels, all of them with twist `θ`, gives a unitary extension
with charge `θ`. -/
theorem IsSuperVectorCategory.exists_extension_of_bases (hE : IsSuperVectorCategory E)
    (hu : IsUnitary C) (hR : B.HasBraiding R) {φ : L} (hfus : fusion φ φ = {unit})
    (hRφ : R φ φ unit = -1)
    (hmono : ∀ x, x ≠ unit → x ≠ φ → ∃ z ∈ fusion x φ, R x φ z * R φ x z ≠ 1)
    (hd : ∀ x, ∃ d : ℝ, 0 < d ∧ catDim (B.obj x) = (d : ℂ) • 𝟙 (𝟙_ C)) {θ : ℂ}
    (hodd : ∃ x, x ≠ unit ∧ x ≠ φ) (hθ : ∀ x, x ≠ unit → x ≠ φ →
      (RibbonCategory.twist (B.obj x)).hom = θ • 𝟙 (B.obj x)) :
    ∃ M : MinimalModularExtension E, letI := M.ribbon
      M.IsUnitaryExtension ∧ multiplicativeCentralCharge M.carrier = θ := by
  classical
  have := simple_unit ℂ (C := C)
  have : Finite (SimpleClass C) := IsMultifusionCategory.finite_simpleClass (k := ℂ)
  have hs := B.isSplittingFamily
  have hpos : HasPositiveDimensions C := fun X hX => by
    obtain ⟨x, ⟨i⟩⟩ := hs.exists_iso_of_simple X
    obtain ⟨d, hd0, hdx⟩ := hd x
    exact ⟨d, hd0, (catDim_congr i).trans hdx⟩
  set f := B.obj φ
  have hmem : unit ∈ fusion φ φ := hfus ▸ Finset.mem_singleton_self _
  have htot : B.proj φ φ unit ≫ B.incl φ φ unit = 𝟙 _ := by
    have := B.total φ φ
    rwa [hfus, Finset.sum_singleton] at this
  have hf : IsFermion f :=
    { simple := hs.simple φ
      tensor_self := ⟨{ hom := B.proj φ φ unit, inv := B.incl φ φ unit,
                        hom_inv_id := htot,
                        inv_hom_id := B.incl_proj φ φ unit hmem } ≪≫ B.unitIso⟩
      braiding_self := by
        rw [← Category.id_comp (β_ (B.obj φ) (B.obj φ)).hom, ← htot, Category.assoc,
          hR φ φ unit hmem, hRφ, Linear.comp_smul, htot]
        simp }
  have := hf.simple
  have hcent : ∀ X : C, Simple X → Centralizes X f → Nonempty (X ≅ 𝟙_ C) ∨ Nonempty (X ≅ f) := by
    intro X hX hc
    obtain ⟨x, ⟨i⟩⟩ := hs.exists_iso_of_simple X
    by_cases hx : x = unit
    · exact Or.inl ⟨i ≪≫ eqToIso (congrArg B.obj hx) ≪≫ B.unitIso⟩
    by_cases hxφ : x = φ
    · exact Or.inr ⟨i ≪≫ eqToIso (congrArg B.obj hxφ)⟩
    exfalso
    obtain ⟨z, hz, hne1⟩ := hmono x hx hxφ
    have hc' : Centralizes (B.obj x) f := (hc.symm.of_iso_right i).symm
    refine hne1 (Units.ext (hs.eq_of_smul_id_eq (i := z) ?_))
    have h := congrArg (fun g => B.incl x φ z ≫ g ≫ B.proj x φ z) hc'
    simp only [f, Category.assoc] at h
    rw [reassoc_of% (hR x φ z hz), Linear.smul_comp,
      reassoc_of% (hR φ x z (by rwa [B.fusion_comm φ x])), Linear.smul_comp,
      Category.id_comp, B.incl_proj x φ z hz, smul_smul] at h
    simpa [mul_comm] using h
  have hf1 : ¬ Nonempty (f ≅ 𝟙_ C) := hf.not_nonempty_iso_unit hpos
  obtain ⟨x₀, hx₀, hx₀φ⟩ := hodd
  have heq : ∀ y, Nonempty (B.obj x₀ ≅ B.obj y) → x₀ = y := fun y ⟨j⟩ => by
    by_contra h
    exact hs.id_ne_zero x₀ (by rw [← j.hom_inv_id, hs.eq_zero x₀ y h j.hom, zero_comp])
  have := hs.simple x₀
  have hS : IsUnit (sMatrix ℂ C) := IsFermion.isUnit_sMatrix hcent (B.obj x₀)
    (fun ⟨j⟩ => hx₀ (heq _ ⟨j ≪≫ B.unitIso.symm⟩)) (fun ⟨j⟩ => hx₀φ (heq _ ⟨j⟩))
  have : IsModularCategory ℂ C := { isUnit_sMatrix := hS }
  obtain ⟨ψ, hψ, -⟩ := hE.exists_fermion
  have := hψ.simple
  have hψ1 : ¬ Nonempty (ψ ≅ 𝟙_ E) := fun ⟨a⟩ => Test.not_isFermion_of_iso_unit a hψ
  obtain ⟨ι, _, _, _, _, _, hι, ⟨j⟩⟩ := hE.exists_embedding hf hf1 hcent ψ hψ1
  have hmapc : ∀ {X Y : E}, Centralizes X Y → Centralizes (ι.obj X) (ι.obj Y) := fun {X Y} h => by
    have h' := congrArg ι.map h
    rw [ι.map_comp, ι.map_id, Functor.map_braiding, Functor.map_braiding] at h'
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc] at h'
    unfold Centralizes
    rw [← cancel_epi (Functor.OplaxMonoidal.δ ι X Y),
      ← cancel_mono (Functor.LaxMonoidal.μ ι X Y)]
    simpa using h'
  have hc : centralizer ((muegerCentre E).map ι) = ι.essImage := by
    ext X
    refine ⟨fun hX => ?_, fun ⟨Y, ⟨a⟩⟩ => ?_⟩
    · rw [hι]
      rintro _ ⟨⟩
      exact (hX (ι.obj ψ) ⟨ψ, fun Z _ => hE.symmetric ψ Z, ⟨Iso.refl _⟩⟩).of_iso_right j
    · rintro _ ⟨Z, -, ⟨b⟩⟩
      exact (((hmapc (hE.symmetric Y Z)).of_iso_right b).symm.of_iso_right a).symm
  refine ⟨{ carrier := C, incl := ι, centralizer_eq := hc }, ⟨hu, hpos⟩, ?_⟩
  refine hf.multiplicativeCentralCharge_eq hpos hcent hS fun X _ hX1 hX2 => ?_
  obtain ⟨x, ⟨i⟩⟩ := hs.exists_iso_of_simple X
  have := hs.simple x
  rw [twistScalar_congr i]
  refine endScalar_eq_iff.2 (hθ x (fun h => hX1 ⟨i ≪≫ eqToIso (congrArg B.obj h) ≪≫ B.unitIso⟩)
    fun h => hX2 ⟨i ≪≫ eqToIso (congrArg B.obj h)⟩)

end Bases

namespace PointedCocycle

/-- The inverse matrices of the symbols of an abelian cocycle with values of modulus one are the
conjugate transposes. -/
theorem finv_eq_conj {e : Bool} {w : Bool × Bool → Bool × Bool → Bool × Bool → ℂˣ}
    {c : Bool × Bool → Bool × Bool → ℂˣ} (h : IsAbelianCocycle e w c)
    (hw : ∀ x y z, ‖(w x y z : ℂ)‖ = 1) {x y z w' p q : Bool × Bool}
    (hp : p ∈ (symbols h).fusion x y) (hwp : w' ∈ (symbols h).fusion p z)
    (hq : q ∈ (symbols h).fusion y z) (hwq : w' ∈ (symbols h).fusion x q) :
    (symbols h).Finv x y z w' q p = conj ((symbols h).F x y z w' p q) := by
  refine (symbols h).Finv_eq_conj_of_orthonormal (fun x y z w' p p' hp hwp hp' _ => ?_) hp hwp
    hq hwq
  simp only [symbols_fusion, Finset.mem_singleton] at hp hwp hp'
  subst hp hp' hwp
  rw [symbols_fusion, Finset.sum_singleton, if_pos rfl, symbols_F h rfl rfl (op_assoc e x y z),
    ← Complex.inv_eq_conj (hw x y z), mul_inv_cancel₀ (Units.ne_zero _)]

end PointedCocycle

open Test.Ising in
/-- Super vector spaces have a unitary minimal modular extension of every central charge whose
eighth power is `1` or `-1`. -/
theorem IsSuperVectorCategory.exists_extension (hE : IsSuperVectorCategory E) {θ : ℂ}
    (h8 : θ ^ 8 = 1 ∨ θ ^ 8 = -1) :
    ∃ M : MinimalModularExtension E, letI := M.ribbon
      M.IsUnitaryExtension ∧ multiplicativeCentralCharge M.carrier = θ := by
  have h0 : θ ≠ 0 := by rintro rfl; norm_num at h8
  have hn : ‖θ‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (n := 16)
    (by rcases h8 with h | h <;> rw [show θ ^ 16 = θ ^ 8 * θ ^ 8 by ring, h] <;> norm_num)
    (by norm_num)
  rcases h8 with h8 | h8
  · obtain ⟨e, he⟩ : ∃ e : Bool, θ ^ 4 = if e then -1 else 1 := by
      rcases mul_self_eq_one_iff.1 (by rw [← h8]; ring : θ ^ 4 * θ ^ 4 = 1) with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    let u : ℂˣ := Units.mk0 θ h0
    have hu : u ^ 4 = if e then -1 else 1 := Units.ext (by cases e <;> simpa [u] using he)
    have h := PointedCocycle.isAbelianCocycle_standard hu
    obtain ⟨D, _, _, _, _, _, _, _, _, _, B, -, hR, hU⟩ :=
      FusionSymbols.exists_realisation.{u, v} (PointedCocycle.symbols h) (PointedCocycle.inverse e)
        (PointedCocycle.isDualPair h) (fun x => by
          simpa [PointedCocycle.inverse] using
            PointedCocycle.isDualPair h (PointedCocycle.inverse e x))
        (fun x y => congrArg singleton (PointedCocycle.op_comm e x y))
        (PointedCocycle.braiding (PointedCocycle.standardBraiding u)) (PointedCocycle.hexagon h)
        (PointedCocycle.hexagon_inv h)
    let t : Bool × Bool → ℂˣ := fun x => PointedCocycle.standardBraiding u x x
    obtain ⟨r, hr⟩ := FusionBases.exists_ribbonCategory hR t
      (fun x y z hz => by
        obtain rfl : z = PointedCocycle.op e x y := by simpa using hz
        exact PointedCocycle.standardBraiding_balancing hu x y)
      fun x y hxy => PointedCocycle.standardBraiding_inverse x y (Finset.mem_singleton.1 hxy).symm
    let _ : RibbonCategory D := r
    have hsc := B.hasScalarEnd
    have ht : ∀ x, twistScalar ℂ (B.obj x) = (t x : ℂ) := fun x => endScalar_eq_iff.2 (hr x)
    have ho : qdim ℂ (B.obj (false, false)) = 1 :=
      (qdim_congr B.unitIso).trans qdim_tensorUnit
    have hff : qdim ℂ (B.obj (true, false)) = 1 := by
      have h1 := hR.twistScalar_mul_qdim (true, false)
      rw [ht, show (PointedCocycle.symbols h).fusion (true, false) (true, false) =
        {(false, false)} by
        cases e <;> rfl, Finset.sum_singleton] at h1
      simp [t, PointedCocycle.standardBraiding_fermion, ho] at h1
      exact h1
    have hd : ∀ x, qdim ℂ (B.obj x) = 1 := fun x => by
      rcases Bool.eq_false_or_eq_true x.2 with hx | hx
      · have h1 := hR.twistScalar_mul_qdim x
        rw [ht] at h1
        simp only [PointedCocycle.symbols_fusion, Finset.sum_singleton] at h1
        refine mul_left_cancel₀ (t x).ne_zero (h1.trans ?_)
        rw [show PointedCocycle.op e x x = (e, false) by
          clear hU; rcases x with ⟨_ | _, _⟩ <;> simp_all [PointedCocycle.op]]
        cases e
        · rw [ho]
        · rw [hff]
      · clear hU; rcases x with ⟨_ | _, _ | _⟩ <;> simp_all
    have hmon : ∀ v, ‖(PointedCocycle.monomial u v : ℂ)‖ = 1 := fun v => by
      simp [PointedCocycle.monomial, u, hn]
    refine hE.exists_extension_of_bases
      (hU (fun _ _ _ _ _ _ => PointedCocycle.finv_eq_conj h fun _ _ _ => hmon _)
        fun _ _ _ => hmon _) hR
      (φ := (true, false)) (by simp [PointedCocycle.op])
      PointedCocycle.standardBraiding_fermion (fun x hx hxf => ?_)
      (fun x => ⟨1, one_pos, by rw [Complex.ofReal_one]; exact endScalar_eq_iff.1 (hd x)⟩)
      ⟨(false, true), by simp, by simp⟩ fun x hx hxf => ?_
    · refine ⟨_, Finset.mem_singleton_self _, fun h1 => ?_⟩
      rcases x with ⟨_ | _, _ | _⟩ <;> simp at hx hxf <;>
        simp [PointedCocycle.braiding, PointedCocycle.standardBraiding, PointedCocycle.monomial,
          show (1 : ZMod 2).val = 1 from rfl, Units.ext_iff] at h1 <;>
        norm_num at h1
    · rw [hr x, show t x = u from PointedCocycle.standardBraiding_odd x (by
        clear hU; rcases x with ⟨_ | _, _ | _⟩ <;> simp_all)]
      rfl
  · obtain ⟨D', hD'⟩ := IsingSymbols.exists_datum (τ := θ ^ 2 / (1 + θ ^ 4)) (by
      have h1 : 1 + θ ^ 4 ≠ 0 := fun h => by
        have : θ ^ 8 = 1 := by linear_combination (θ ^ 4 - 1) * h
        norm_num [h8] at this
      field_simp
      linear_combination -h8)
    obtain ⟨r, hr2, hr, hr'⟩ := IsingSymbols.exists_root h8 hD'
    let j : ℂˣ := Units.mk0 (θ ^ 4) (pow_ne_zero 4 h0)
    have hj : (j : ℂ) ^ 2 = -1 := by rw [← h8]; simp [j]; ring
    obtain ⟨D, _, _, _, _, _, _, _, _, _, B, -, hR, hU⟩ :=
      FusionSymbols.exists_realisation.{u, v} D'.fusionSymbols TambaraYamagamiDatum.dual
        D'.isDualPair_dual (fun x => by
          simpa [TambaraYamagamiDatum.dual_dual] using
            D'.isDualPair_dual (TambaraYamagamiDatum.dual x))
        (fun x y => by
          rcases x with _ | a <;> rcases y with _ | b <;>
            simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion, mul_comm])
        (braidingScalar D' j r) (hexagon D' hj hr) (by
          rw [braidingScalar_inv D' j r hj]
          exact hexagon D' (by simpa using hj) (inv_root D' hj hr))
    let t : Option (Multiplicative (ZMod 2)) → ℂˣ
      | some a => if a = 1 then 1 else -1
      | none => Units.mk0 θ h0
    obtain ⟨rib, hrib⟩ := FusionBases.exists_ribbonCategory hR t
      (fun x y z hz => by
        change z ∈ TambaraYamagamiDatum.fusion x y at hz
        have hr6 : ((r : ℂ) ^ 3) ^ 2 = θ ^ 6 := by
          linear_combination ((r : ℂ) ^ 4 + (r : ℂ) ^ 2 * θ ^ 2 + θ ^ 4) * hr2
        rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
          simp [TambaraYamagamiDatum.fusion] at hz <;>
          (try rcases eq_one_or_psi x with rfl | rfl) <;>
          (try rcases eq_one_or_psi y with rfl | rfl) <;>
          (try rcases eq_one_or_psi z with rfl | rfl) <;>
          (try simp [psi_ne_one.symm, psi_mul_psi] at hz) <;>
          simp [t, braidingScalar, Units.ext_iff, chi_psi, j]
        all_goals first
          | linear_combination -θ ^ 2 * hr6 - h8
          | linear_combination θ * h8
          | (rw [← mul_inv, ← sq, ← sq, hr2, inv_mul_cancel₀ (pow_ne_zero 2 h0)]))
      fun x y hxy => by
        rcases x with _ | x <;> rcases y with _ | y <;>
          simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion] at hxy ⊢
        rcases eq_one_or_psi x with rfl | rfl <;> rcases eq_one_or_psi y with rfl | rfl <;>
          simp_all [psi_ne_one.symm]
    let _ : RibbonCategory D := rib
    have hsc := B.hasScalarEnd
    have ht : ∀ x, twistScalar ℂ (B.obj x) = (t x : ℂ) := fun x => endScalar_eq_iff.2 (hrib x)
    have ho : qdim ℂ (B.obj (some 1)) = 1 := (qdim_congr B.unitIso).trans qdim_tensorUnit
    have hff : qdim ℂ (B.obj (some psi)) = 1 := by
      have h1 := hR.twistScalar_mul_qdim (some psi)
      simp [ht, t, TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion, psi_mul_psi,
        braidingScalar, chi_psi, ho] at h1
      exact h1
    have hσ : qdim ℂ (B.obj none) = ((Real.sqrt 2 : ℝ) : ℂ) := by
      have h1 := hR.twistScalar_mul_qdim none
      rw [ht] at h1
      change _ = ∑ z ∈ TambaraYamagamiDatum.fusion none none, _ at h1
      rw [show TambaraYamagamiDatum.fusion (none : Option (Multiplicative (ZMod 2))) none =
        {some 1, some psi} by decide, Finset.sum_pair (by decide), ho, hff] at h1
      simp [t, braidingScalar] at h1
      refine mul_left_cancel₀ h0 (h1.trans ?_)
      rw [← hr', Units.val_inv_eq_inv_val]
    have hrn : ‖(r : ℂ)‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
      (by rw [← norm_pow, hr2, norm_pow, hn, one_pow])
    have hjn : ‖(j : ℂ)‖ = 1 := by simp [j, hn]
    have hτ : conj D'.tau = D'.tau := Complex.conj_eq_iff_im.2 <| by
      have him := congrArg Complex.im (tau_mul_tau D')
      have hre := congrArg Complex.re (tau_mul_tau D')
      simp [Complex.mul_im, Complex.mul_re] at him hre
      rcases mul_eq_zero.1 (show D'.tau.re * D'.tau.im = 0 by linarith) with h | h
      · nlinarith [mul_self_nonneg D'.tau.im]
      · exact h
    have hRn : ∀ x y z, ‖(braidingScalar D' j r x y z : ℂ)‖ = 1 := by
      intro x y z
      rcases x with _ | x <;> rcases y with _ | y <;> rcases z with _ | z <;>
        (try rcases eq_one_or_psi x with rfl | rfl) <;>
        (try rcases eq_one_or_psi y with rfl | rfl) <;>
        (try rcases eq_one_or_psi z with rfl | rfl) <;>
        simp [braidingScalar, chi_psi, hrn, hjn]
    refine hE.exists_extension_of_bases (hU (fun _ _ _ _ _ _ => D'.finv_eq_conj hτ) hRn) hR
        (φ := some psi)
      (by simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion, psi_mul_psi])
      (Units.ext (by simp [braidingScalar, chi_psi])) (fun x hx hxf => ?_) (fun x => ?_)
      ⟨none, by simp [TambaraYamagamiDatum.fusionSymbols], by simp⟩ fun x hx hxf => ?_
    · rcases x with _ | x
      · refine ⟨none, by simp [TambaraYamagamiDatum.fusionSymbols, TambaraYamagamiDatum.fusion],
          fun h1 => ?_⟩
        have := congrArg Units.val h1
        simp [braidingScalar, ← sq, hj] at this
        norm_num at this
      · rcases eq_one_or_psi x with rfl | rfl <;>
          simp [TambaraYamagamiDatum.fusionSymbols] at hx hxf
    · rcases x with _ | x
      · exact ⟨Real.sqrt 2, by positivity, endScalar_eq_iff.1 hσ⟩
      · refine ⟨1, one_pos, ?_⟩
        rw [Complex.ofReal_one]
        refine endScalar_eq_iff.1 ?_
        rcases eq_one_or_psi x with rfl | rfl
        · exact ho
        · exact hff
    · rcases x with _ | x
      · exact hrib none
      · rcases eq_one_or_psi x with rfl | rfl <;>
          simp [TambaraYamagamiDatum.fusionSymbols] at hx hxf

end Canon
