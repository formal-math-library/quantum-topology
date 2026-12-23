/-
The slice of the family of flags across the Borel subgroup, at the highest line.
-/
import Canon.Lemmas.RingTheory.AffineDimension.Unramified
import Canon.Lemmas.StatementNotions.GenusOne.CellDerivative
import Canon.Lemmas.StatementNotions.GenusOne.CellEmbedding
import Canon.Lemmas.StatementNotions.GenusOne.ChartRing
import Canon.Lemmas.StatementNotions.GenusOne.EigenvectorField
import Canon.Lemmas.StatementNotions.GenusOne.FlagScheme
import Canon.Lemmas.StatementNotions.GenusOne.HighestOrbit

/-!
# A slice of the family of flags

Lemmas only.  Let `O` be the local ring of the family of flags of a split reductive group, at a
point `s` of the torus and the line of highest weight.  The lower root vectors move as many
functions on `O` independently, and where these functions vanish the line is constant and the
general point of the group lies in the Borel subgroup.  The functions are coordinates of the highest
vector for the roots that are not orthogonal to the highest weight, and coordinates on the big cell
for the other ones.

## Main results

* `AddMonoidAlgebra.transcendental_single`: characters are transcendental.
* `StatementNotions.GenusOne.etaleExtension_lowerPt`: the highest vector of the general point moves by
  the lower root vectors.
* `StatementNotions.GenusOne.exists_slice`: the slice.
-/

noncomputable section

open HopfAlgebra IsLocalRing Module Cardinal
open Multiplicative (ofAdd)
open scoped Matrix

universe u

/-- A character other than `1` is transcendental. -/
theorem AddMonoidAlgebra.transcendental_single {k X : Type*} [Field k] [AddCommGroup X]
    [IsAddTorsionFree X] {x : X} (hx : x ≠ 0) :
    Transcendental k (AddMonoidAlgebra.single x (1 : k)) := by
  classical
  have hinj : Function.Injective fun n : ℕ => n • x :=
    injective_nsmul_iff_not_isOfFinAddOrder.2 (not_isOfFinAddOrder_of_isAddTorsionFree hx)
  refine transcendental_iff.2 fun p hp => Polynomial.ext fun n => ?_
  have h := congrArg (fun f => f.coeff (n • x)) hp
  simp only [Polynomial.aeval_eq_sum_range, AddMonoidAlgebra.single_pow, one_pow,
    AddMonoidAlgebra.smul_single', mul_one, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, hinj.eq_iff, Finset.sum_ite_eq'] at h
  by_contra h0
  rw [if_pos (Finset.mem_range_succ_iff.2 (Polynomial.le_natDegree_of_ne_zero h0))] at h
  exact h0 h

namespace StatementNotions.GenusOne

variable {k H L : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  (D : CellDatum k H ι X Y) {b : D.P.Base} (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  {r : Y} (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)

omit [CharZero k] [Algebra.FiniteType k H] in
include hb hr in
/-- The lower roots. -/
private theorem mem_lneg_iff_root'_neg {i : ι} : i ∈ D.lneg ↔ D.P.root' i r < 0 := by
  rw [D.mem_lneg_iff, hb]
  refine ⟨fun h => ?_, fun h h' => (hr i h').not_gt h⟩
  let _ := D.P.indexNeg
  have h1 := hr (-i) ((RootPairing.Base.IsPos.neg_iff_not b i).2 h)
  simpa [RootPairing.root'] using h1

variable {N : ℕ} {c : Fin N → Fin N → H} (hc : FDComod.IsComatrix (k := k) c) {χ : Fin N → X}
  (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
  {i₀ : Fin N} (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
  [Field L] [Algebra k L] [Algebra H L] [IsScalarTower k H L] [Algebra.FormallyEtale H L]
  {t : Multiplicative X →* L} (ht : Function.Injective t) {a : ι → L}
  (ha : ∀ f, (D.flagPt t a).toAlgHom f = algebraMap H L f)

include hb hr hc hχ hi₀ ht ha

/-- The highest vector of the general point moves by the lower root vectors. -/
theorem etaleExtension_lowerPt {i : ι} (hi : i ∈ D.lneg) (m : Fin N) :
    (D.rootDerivation i).conjugationField.etaleExtension L ((D.lowerPt a).toAlgHom (c m i₀)) =
      ∑ l, (D.root i (c m l)).coeff 1 • (D.lowerPt a).toAlgHom (c l i₀) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap k L).injective
  have hl := fun i => (mem_lneg_iff_root'_neg D hb hr (i := i)).1
  have h1 := lowerPt_apply_highest D hc hχ hi₀ hl a
  let z : Fin N → L := fun j => (D.lowerPt a).toAlgHom (c j i₀)
  have hz0 : z ≠ 0 := fun h => one_ne_zero (h1.symm.trans (congrFun h i₀))
  let M : Matrix (Fin N) (Fin N) L := Matrix.of fun i j => algebraMap H L (c i j)
  let δ := (D.rootDerivation i).conjugationField.etaleExtension L
  have hMz (v : Fin N → L) (m : Fin N) :
      (M *ᵥ v) m = ∑ j, (D.flagPt t a).toAlgHom (c m j) * v j := by
    simp only [ha]
    rfl
  have hM (l m : Fin N) : δ (M l m) = ∑ j, ((D.root i (c l j)).coeff 1 • M j m -
      (D.root i (c j m)).coeff 1 • M l j) := by
    simp only [M, δ, Matrix.of_apply, Derivation.etaleExtension_algebraMap,
      PointDerivation.conjugationField_comatrix hc, map_sum, map_sub, Algebra.smul_def, map_mul,
      ← IsScalarTower.algebraMap_apply, D.toForm_rootDerivation]
  obtain ⟨θ, hθ⟩ := exists_apply_eq_sum_add (A := Matrix.of fun l m => (D.root i (c l m)).coeff 1) δ
    hM hz0 (funext fun m => (hMz z m).trans
      (sum_flagPt_mul_lowerPt D (fun i => (hb i).1) hr hc hχ hi₀ t a m)) fun v hv => by
    obtain ⟨u, hu⟩ := exists_eq_mul_lowerPt D (fun i => (hb i).1) hr hc hχ hi₀ ht a (v := v)
      fun m => (hMz v m).symm.trans (congrFun hv m)
    exact ⟨u, funext hu⟩
  have h2 (l : Fin N) : (D.root i (c i₀ l)).coeff 1 = 0 := by
    by_contra h
    have h2 : D.P.toLinearMap (χ i₀) r = D.P.toLinearMap (χ l) r + D.P.root' i r := by
      rw [eq_add_of_coeff_root_ne_zero D hc hχ h, one_smul, map_add]
      rfl
    have h3 := hl i hi
    obtain rfl | hl' := eq_or_ne l i₀
    · omega
    · have h4 := hi₀ l hl'
      omega
  have h3 := hθ i₀
  simp only [Matrix.of_apply, h2, zero_smul, Finset.sum_const_zero, zero_add, z, h1, mul_one] at h3
  rw [δ.map_one_eq_zero] at h3
  refine (hθ m).trans ?_
  rw [← h3, zero_mul, add_zero]
  rfl

omit hb hr hc hχ hi₀ ht ha

/-- **CHARTS/SLICE.** The slice at the highest line: coordinates `y` of the family of flags that the
lower root vectors move independently, such that the general point lies in the Borel subgroup where
they vanish. -/
theorem exists_slice [Finite ι] [Module.Free ℤ X] [Module.Finite ℤ X]
    [D.P.IsReduced] [FaithfulSMul H L]
    (hb : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
    (hr : ∀ i, b.IsPos i → 0 < D.P.root' i r)
    (hc : FDComod.IsComatrix (k := k) c)
    (hχ : ∀ i j, D.torus (c i j) = if i = j then AddMonoidAlgebra.single (χ i) 1 else 0)
    (hi₀ : ∀ i ≠ i₀, D.P.toLinearMap (χ i) r < D.P.toLinearMap (χ i₀) r)
    -- the point of the torus; the highest weight is regular for the roots with value `1`
    {s : Multiplicative X →* k}
    (hs : ∀ i, s (ofAdd (D.P.root i)) = 1 → D.P.coroot' i (χ i₀) ≠ 0)
    -- the local ring
    {R : Type u} [CommRing R] [IsLocalRing R] [Algebra k R] [Algebra H R] [IsScalarTower k H R]
    [Algebra.FormallyEtale H R] [Algebra.EssFiniteType H R] (p : R →ₐ[k] k)
    (hp : ∀ f, p (algebraMap H R f) = (D.tor s).toAlgHom f)
    -- the field of the general flag
    [Algebra R L] [IsScalarTower k R L] [IsScalarTower H R L]
    -- the flag
    {t : Multiplicative X →* L} (ht : Function.Injective t) {a : ι → L}
    (ha : (D.flagPt t a).toAlgHom = IsScalarTower.toAlgHom k H L)
    {x : Fin N → L} {u : L} (hx : ∀ j, x j = u * (D.lowerPt a).toAlgHom (c j i₀))
    (hx0 : x i₀ ≠ 0)
    -- the point of the highest line and its local ring
    (φ : chartRing R x i₀ →ₐ[k] k) (hφ : ∀ f ∈ maximalIdeal R, φ (algebraMap R _ f) = 0)
    (hφx : ∀ (j) (h : x j / x i₀ ∈ chartRing R x i₀), φ ⟨_, h⟩ = if j = i₀ then 1 else 0)
    {P : Ideal (chartRing R x i₀)} [P.IsPrime] (hP : ∀ f, f ∈ P ↔ φ f = 0) {O : Type u} [CommRing O]
    [Algebra k O] [Algebra H O] [Algebra (chartRing R x i₀) O]
    [IsScalarTower k (chartRing R x i₀) O] [IsScalarTower H (chartRing R x i₀) O]
    [IsLocalization.AtPrime O P]
    [Algebra O L] [IsScalarTower (chartRing R x i₀) O L]
    (ξ : ι → Derivation k O O) (hξ : ∀ i f, algebraMap O L (ξ i f) =
      (D.rootDerivation i).conjugationField.etaleExtension L (algebraMap O L f)) :
    ∃ (y : Fin D.lneg.length → O) (τ : Multiplicative X →* O ⧸ Ideal.span (Set.range y))
      (b : ι → O ⧸ Ideal.span (Set.range y)), (∀ i, ¬ IsUnit (y i)) ∧
      IsUnit (Matrix.of fun i j => ξ (D.lneg.get i) (y j)).det ∧
      (∀ f : H, Ideal.Quotient.mk _ (algebraMap H O f) = (D.borelPt τ b).toAlgHom f) ∧
      (∀ (j) (h : x j / x i₀ ∈ chartRing R x i₀), Ideal.Quotient.mk (Ideal.span (Set.range y))
        (algebraMap _ O (⟨_, h⟩ : chartRing R x i₀)) = if j = i₀ then 1 else 0) ∧
      ∃ 𝔮 : Ideal (O ⧸ Ideal.span (Set.range y)), 𝔮.IsPrime ∧ (∀ i ∈ D.lpos, b i ∈ 𝔮) ∧
        ∀ x ≠ 0, Transcendental k (Ideal.Quotient.mk 𝔮 (τ (ofAdd x))) := by
  classical
  let C := chartRing R x i₀
  have : IsScalarTower k O L := .of_algebraMap_eq fun f => by
    rw [IsScalarTower.algebraMap_apply k C O, ← IsScalarTower.algebraMap_apply C O L,
      ← IsScalarTower.algebraMap_apply k C L]
  have : IsScalarTower H O L := .of_algebraMap_eq fun f => by
    rw [IsScalarTower.algebraMap_apply H C O, ← IsScalarTower.algebraMap_apply C O L,
      ← IsScalarTower.algebraMap_apply H C L]
  have : IsLocalRing O := IsLocalization.AtPrime.isLocalRing O P
  have hinj : Function.Injective (algebraMap O L) := by
    refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
    obtain ⟨⟨f, s⟩, h⟩ := IsLocalization.surj P.primeCompl z
    have h1 : algebraMap C L f = 0 := by
      rw [IsScalarTower.algebraMap_apply C O L, ← h, map_mul, hz, zero_mul]
    rw [show f = 0 from Subtype.ext h1, map_zero] at h
    exact ((IsLocalization.map_units O s).mul_left_eq_zero).1 h
  have : FaithfulSMul O L := (faithfulSMul_iff_algebraMap_injective O L).2 hinj
  have : IsScalarTower k H O := .of_algebraMap_eq fun f => hinj (by
    rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply])
  have hl (i : ι) : i ∈ D.lneg ↔ D.P.root' i r < 0 := mem_lneg_iff_root'_neg D hb hr
  have hu : u ≠ 0 := fun h => hx0 (by rw [hx, h, zero_mul])
  have hx1 (j : Fin N) : x j / x i₀ = (D.lowerPt a).toAlgHom (c j i₀) := by
    rw [hx, hx, lowerPt_apply_highest D hc hχ hi₀ (fun i => (hl i).1), mul_one,
      mul_div_cancel_left₀ _ hu]
  let v (j : Fin N) : O := algebraMap C O ⟨x j / x i₀, Algebra.subset_adjoin ⟨j, rfl⟩⟩
  have hv (j : Fin N) : algebraMap O L (v j) = (D.lowerPt a).toAlgHom (c j i₀) :=
    (IsScalarTower.algebraMap_apply C O L _).symm.trans (hx1 j)
  -- the value at the point
  let ψ : O →ₐ[k] k := IsLocalization.liftAlgHom (M := P.primeCompl) (f := φ) fun f =>
    isUnit_iff_ne_zero.2 fun h => f.2 ((hP _).2 h)
  have hψ (f : C) : ψ (algebraMap C O f) = φ f := IsLocalization.lift_eq _ f
  have hψv (j : Fin N) : ψ (v j) = if j = i₀ then 1 else 0 := (hψ _).trans (hφx j _)
  have hψH (f : H) : ψ (algebraMap H O f) = (D.tor s).toAlgHom f := by
    have h1 (g : R) : φ (algebraMap R C g) = p g := by
      have h2 : g - algebraMap k R (p g) ∈ maximalIdeal R := fun h => by
        have h3 := h.map p
        rw [map_sub, p.commutes, Algebra.algebraMap_self_apply, sub_self] at h3
        exact not_isUnit_zero h3
      have h3 := hφ _ h2
      rwa [map_sub, ← IsScalarTower.algebraMap_apply, map_sub, φ.commutes, sub_eq_zero] at h3
    rw [IsScalarTower.algebraMap_apply H C O, hψ, IsScalarTower.algebraMap_apply H R C, h1, hp]
  have hunit {z : O} (hz : ψ z ≠ 0) : IsUnit z := by
    have h1 : (RingHom.ker ψ).IsMaximal := RingHom.ker_isMaximal_of_surjective ψ
      fun z => ⟨algebraMap k O z, ψ.commutes z⟩
    exact not_not.1 fun h => hz (show z ∈ RingHom.ker ψ from IsLocalRing.eq_maximalIdeal h1 ▸ h)
  -- the coordinates on the big cell
  have hs0 : D.cellPt s (0 : ι → k) = D.tor s := cellPoint_zero D.isRootHom s
  obtain ⟨τ, a₀, hg⟩ : ∃ (τ : Multiplicative X →* O) (a₀ : ι → O),
      ∀ f, (D.cellPt τ a₀).toAlgHom f = algebraMap H O f := by
    obtain ⟨hci, f, hf, hsurj⟩ := D.cell
    have h1 : IsUnit ((Points.ofAlgHom k H (IsScalarTower.toAlgHom k H O)).toAlgHom f) := by
      refine hunit ?_
      have h2 := hf.map (cellEval s (0 : ι → k))
      rw [← AlgHom.comp_apply, ← toAlgHom_cellPoint, ← CellDatum.cellPt, hs0] at h2
      exact (hψH f).trans_ne h2.ne_zero
    obtain ⟨τ, a₀, h⟩ := exists_cellPoint_eq hci hf hsurj _ h1
    exact ⟨τ, a₀, fun f => congrArg (fun g : Points k H O => g.toAlgHom f) h⟩
  have ha₀ (i : ι) : ψ (a₀ i) = 0 := by
    have h1 : pointsMap k H ψ (D.cellPt τ a₀) = D.cellPt s 0 := by
      rw [hs0]
      exact Points.toAlgHom_injective (AlgHom.ext fun f => (congrArg ψ (hg f)).trans (hψH f))
    exact congrFun (D.cellPoint_inj ((D.map_cellPt ψ τ a₀).symm.trans h1)).2 i
  -- the functions
  have hμ (i : ι) : ∃ m, D.P.root' i r < 0 → D.P.coroot' i (χ i₀) ≠ 0 →
      χ m = χ i₀ + D.P.root i ∧ (D.root i (c m i₀)).coeff 1 ≠ 0 := by
    by_cases h : D.P.root' i r < 0 ∧ D.P.coroot' i (χ i₀) ≠ 0
    · obtain ⟨m, hm⟩ := exists_coeff_root_ne_zero D hc hχ hi₀ h.1 h.2
      exact ⟨m, fun _ _ => hm⟩
    · exact ⟨i₀, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  choose μ hμ using hμ
  let w (i : ι) : O := if D.P.root' i r < 0 ∧ D.P.coroot' i (χ i₀) ≠ 0 then v (μ i) else a₀ i
  have hw (i : ι) : ψ (w i) = 0 := by
    simp only [w]
    split_ifs with h
    · rw [hψv, if_neg fun h1 => D.P.ne_zero i (by simpa [h1] using (hμ i h.1 h.2).1)]
    · exact ha₀ i
  -- the derivatives
  have hξH (i : ι) (f : H) : ξ i (algebraMap H O f) =
      algebraMap H O ((D.rootDerivation i).conjugationField f) := hinj (by
    rw [hξ, ← IsScalarTower.algebraMap_apply, Derivation.etaleExtension_algebraMap,
      ← IsScalarTower.algebraMap_apply])
  have hξv {i : ι} (hi : i ∈ D.lneg) (m : Fin N) :
      ψ (ξ i (v m)) = (D.root i (c m i₀)).coeff 1 := by
    have h1 : ξ i (v m) = ∑ l, (D.root i (c m l)).coeff 1 • v l := hinj (by
      rw [hξ, hv, etaleExtension_lowerPt D hb hr hc hχ hi₀ ht (AlgHom.congr_fun ha) hi, map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← hv]
      exact (map_smul (IsScalarTower.toAlgHom k O L) _ _).symm)
    simp [h1, hψv]
  have hξw {i j : ι} (hi : i ∈ D.lneg) (hj : j ∈ D.lneg) : ψ (ξ i (w j)) =
      if j = i then if D.P.coroot' i (χ i₀) ≠ 0 then (D.root i (c (μ i) i₀)).coeff 1 else
        1 - s (ofAdd (D.P.root i)) else 0 := by
    simp only [w]
    by_cases h : D.P.coroot' j (χ i₀) = 0
    · rw [if_neg fun h' => h'.2 h, D.apply_derivation_cell ψ (ξ i) hi
        (fun f => (congrArg ψ (hg f)).trans (hψH f))
        (fun f => (congrArg (fun z => ψ (ξ i z)) (hg f)).trans
          ((congrArg ψ (hξH i f)).trans (hψH _)))]
      exact if_ctx_congr Iff.rfl (fun h' => (if_neg (not_not.2 (h' ▸ h))).symm) fun _ => rfl
    · obtain ⟨h1, h2⟩ := hμ j ((hl j).1 hj) h
      rw [if_pos ⟨(hl j).1 hj, h⟩, hξv hi]
      split_ifs with h3 h4
      · rw [h3]
      · exact (h4 (h3 ▸ h)).elim
      · by_contra h0
        have h5 := h1.symm.trans (eq_add_of_coeff_root_ne_zero D hc hχ h0)
        rw [one_smul, add_right_inj] at h5
        exact h3 (D.P.root.injective h5)
  let y (j : Fin D.lneg.length) : O := w (D.lneg.get j)
  -- the zeros
  have heig (m : Fin N) : ∑ j, algebraMap H O (c m j) * v j =
      (∑ j, algebraMap H O (c i₀ j) * v j) * v m := by
    have h1 (m : Fin N) : algebraMap O L (∑ j, algebraMap H O (c m j) * v j) =
        t (ofAdd (χ i₀)) * (D.lowerPt a).toAlgHom (c m i₀) := by
      rw [← sum_flagPt_mul_lowerPt D (fun i => (hb i).1) hr hc hχ hi₀, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, hv, ← IsScalarTower.algebraMap_apply, ha]
      rfl
    refine hinj ((h1 m).trans ?_)
    rw [map_mul, h1, hv, lowerPt_apply_highest D hc hχ hi₀ (fun i => (hl i).1), mul_one]
  have hzero {A : Type u} [CommRing A] [Algebra k A] (f : O →ₐ[k] A)
      (hf : ∀ i ∈ D.lneg, f (w i) = 0) : (∀ m, f (v m) = if m = i₀ then 1 else 0) ∧
        ∀ i ∈ D.lneg, f (a₀ i) = 0 := by
    have h1 (m : Fin N) : f (v m) = if m = i₀ then 1 else 0 := by
      refine apply_eq_of_lowerPt D hc hχ hi₀ (fun i => (hl i).1) hμ hv f (fun i h h' => ?_) m
      have h2 := hf i ((hl i).2 h)
      simp only [w] at h2
      rwa [if_pos ⟨h, h'⟩] at h2
    refine ⟨h1, fun i hi => ?_⟩
    by_cases h : D.P.coroot' i (χ i₀) = 0
    · have h2 := hf i hi
      simp only [w] at h2
      rwa [if_neg fun h' => h'.2 h] at h2
    · refine eq_zero_of_lowerPt D hc hχ hi₀ (fun i => (hl i).1) (a := f ∘ a₀) (fun m => ?_) hi h
      let T : Multiplicative X →* A := (f : O →* A).comp τ
      have h2 (m : Fin N) : f (∑ j, algebraMap H O (c m j) * v j) =
          T (ofAdd (χ i₀)) * (D.lowerPt (f ∘ a₀)).toAlgHom (c m i₀) := by
        rw [← cellPt_apply_eq D (fun i => (hb i).1) hr hc hχ hi₀, map_sum,
          Finset.sum_eq_single i₀ (fun j _ hj => by rw [map_mul, h1, if_neg hj, mul_zero])
            (by simp), map_mul, h1, if_pos rfl, mul_one, ← hg]
        exact congrArg (fun g : Points k H A => g.toAlgHom (c m i₀)) (D.map_cellPt f τ a₀)
      have h3 := congrArg f (heig m)
      rw [map_mul, h2, h2, h1, lowerPt_apply_highest D hc hχ hi₀ (fun i => (hl i).1), mul_one] at h3
      exact ((Group.isUnit (ofAdd (χ i₀))).map T).mul_left_cancel h3
  let J := Ideal.span (Set.range y)
  let π := Ideal.Quotient.mkₐ k J
  obtain ⟨hv', ha'⟩ := hzero π fun i hi => Ideal.Quotient.eq_zero_iff_mem.2
    (Ideal.subset_span ((List.mem_iff_get.1 hi).imp fun j hj => congrArg w hj))
  refine ⟨y, (π : O →* O ⧸ J).comp τ, fun i => π (a₀ i), fun i h => ?_, hunit ?_, fun f => ?_,
    fun j _ => hv' j, ?_⟩
  · exact not_isUnit_zero ((hw _).symm ▸ h.map ψ)
  · have h1 : ψ.mapMatrix (Matrix.of fun i j => ξ (D.lneg.get i) (y j)) =
        Matrix.diagonal fun i => if D.P.coroot' (D.lneg.get i) (χ i₀) ≠ 0 then
          (D.root (D.lneg.get i) (c (μ (D.lneg.get i)) i₀)).coeff 1 else
            1 - s (ofAdd (D.P.root (D.lneg.get i))) := by
      ext i j
      refine (hξw (List.get_mem _ _) (List.get_mem _ _)).trans ?_
      rw [Matrix.diagonal_apply]
      exact if_congr (D.lneg_nodup.get_inj_iff.trans eq_comm) rfl rfl
    rw [AlgHom.map_det, h1, Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro i _
    split_ifs with h2
    · exact (hμ _ ((hl _).1 (List.get_mem _ _)) h2).2
    · exact sub_ne_zero.2 fun h3 => h2 (hs _ h3.symm)
  · have h1 : D.lowerPt (fun i => π (a₀ i)) = 1 := List.prod_eq_one fun g hg => by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      exact (congrArg (D.x i) (ha' i hi)).trans (D.x_zero i)
    have h2 := (D.map_cellPt π τ a₀).trans (D.lowerPt_mul_borelPt _ _).symm
    rw [h1, one_mul] at h2
    exact (congrArg π (hg f)).symm.trans (congrArg (fun g : Points k H (O ⧸ J) => g.toAlgHom f) h2)
  · -- the generic point of the torus
    let B := AddMonoidAlgebra k X
    let I := Ideal.span (Set.range w)
    let ρ := Ideal.Quotient.mkₐ k I
    have hρ (i : ι) : ρ (w i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨i, rfl⟩)
    obtain ⟨hv₁, ha₁⟩ := hzero ρ fun i _ => hρ i
    have ha₁ (i : ι) : ρ (a₀ i) = 0 := by
      by_cases h : i ∈ D.lneg
      · exact ha₁ i h
      · have h1 := hρ i
        simp only [w] at h1
        rwa [if_neg fun h' => h ((hl i).2 h'.1)] at h1
    let θ : B →ₐ[k] O ⧸ I := AddMonoidAlgebra.lift k (O ⧸ I) X ((ρ : O →* O ⧸ I).comp τ)
    have hθ (f : H) : θ (D.torus f) = algebraMap H (O ⧸ I) f := by
      have h1 : pointsMap k H ρ (D.cellPt τ a₀) = D.tor ((ρ : O →* O ⧸ I).comp τ) := by
        rw [D.map_cellPt, show (fun i => ρ (a₀ i)) = 0 from funext ha₁]
        exact cellPoint_zero D.isRootHom _
      exact (congrArg (fun g : Points k H (O ⧸ I) => g.toAlgHom f) h1).symm.trans
        (congrArg ρ (hg f))
    let _ : Algebra B (O ⧸ I) := θ.toRingHom.toAlgebra
    have : IsScalarTower k B (O ⧸ I) := .of_algebraMap_eq' θ.comp_algebraMap.symm
    have : Algebra.FormallyUnramified B (O ⧸ I) := by
      let _ : Algebra R (O ⧸ I) := ((algebraMap C (O ⧸ I)).comp (algebraMap R C)).toAlgebra
      have : IsScalarTower H R (O ⧸ I) := .of_algebraMap_eq fun f => by
        rw [IsScalarTower.algebraMap_apply H C (O ⧸ I), IsScalarTower.algebraMap_apply H R C]
        rfl
      have hC : Algebra.adjoin R (((↑) : C → L) ⁻¹' Set.range fun j => x j / x i₀) = ⊤ :=
        Algebra.adjoin_adjoin_coe_preimage
      have : Algebra.FormallyUnramified R (O ⧸ I) := .of_isLocalization_of_adjoin hC P.primeCompl
        (f := (ρ : O →+* O ⧸ I)) Ideal.Quotient.mk_surjective (fun _ => rfl) (by
          rintro ⟨_, h⟩ ⟨j, rfl⟩
          refine ⟨if j = i₀ then 1 else 0, Eq.trans ?_ (hv₁ j).symm⟩
          split_ifs <;> simp)
      let _ : Algebra H B := (D.torus : H →+* B).toAlgebra
      have : IsScalarTower H B (O ⧸ I) := .of_algebraMap_eq fun f => (hθ f).symm
      have : Algebra.FormallyUnramified H (O ⧸ I) := .comp H R _
      exact .of_restrictScalars H B _
    have : Algebra.EssFiniteType k O := by
      have : Algebra.FiniteType R C := .adjoin_of_finite (Set.finite_range _)
      have : Algebra.EssFiniteType k R := .comp k H R
      have : Algebra.EssFiniteType k C := .comp k R C
      have : Algebra.EssFiniteType C O := .of_isLocalization O P.primeCompl
      exact .comp k C O
    have : Nontrivial (O ⧸ I) := Ideal.Quotient.nontrivial_iff.2 fun h => by
      have h1 : I ≤ RingHom.ker ψ := Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hw i)
      exact RingHom.ker_ne_top ψ (top_unique (h ▸ h1))
    have : UniqueSums X :=
      (Module.Free.chooseBasis ℤ X).repr.toAddEquiv.uniqueSums_iff.mpr inferInstance
    have : IsDomain B := NoZeroDivisors.to_isDomain _
    have : IsDomain O := hinj.isDomain _
    have : AddMonoid.FG X := AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 ‹_›)
    obtain ⟨q, hq, hqB⟩ := Algebra.FormallyUnramified.exists_isPrime_under_eq_bot k (B := B) ρ
      (Ideal.Quotient.mkₐ_surjective k I) (g := w) (Ideal.Quotient.mkₐ_ker k I) (by
        have h1 := trdeg_add_eq k B (A := MvPolynomial ι B)
        rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id] at h1
        refine h1.trans_le (trdeg_le_of_injective (cellEval (k := k) τ a₀)
          (D.cell.injective_of_comp (h := bigCellMap D.torus D.root D.lneg D.lpos) ?_))
        rw [← toAlgHom_cellPoint]
        intro f g h
        refine FaithfulSMul.algebraMap_injective H L ?_
        rw [IsScalarTower.algebraMap_apply H O L, ← hg, IsScalarTower.algebraMap_apply H O L, ← hg]
        exact congrArg (algebraMap O L) h)
    have hJI : J ≤ I := Ideal.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨_, rfl⟩)
    let g : O ⧸ J →ₐ[k] O ⧸ I := Ideal.Quotient.factorₐ k hJI
    refine ⟨q.comap g, inferInstance, fun i _ => ?_, fun x hx => ?_⟩
    · have h1 : g (π (a₀ i)) = ρ (a₀ i) := rfl
      rw [Ideal.mem_comap, h1, ha₁ i]
      exact q.zero_mem
    · intro halg
      let e := Ideal.quotientMapₐ q g le_rfl
      let j : B →ₐ[k] (O ⧸ I) ⧸ q := (Ideal.Quotient.mkₐ k q).comp θ
      have hj : Function.Injective j := (injective_iff_map_eq_zero _).2 fun z hz => by
        have h1 : z ∈ q.under B := (Ideal.Quotient.eq_zero_iff_mem (I := q)).1 hz
        rwa [hqB] at h1
      have h1 : e (Ideal.Quotient.mk _ (((π : O →* O ⧸ J).comp τ) (ofAdd x))) =
          j (AddMonoidAlgebra.single x 1) := by
        refine congrArg (Ideal.Quotient.mk q) (Eq.symm ?_)
        exact (AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _)
      have : Module.IsReflexive ℤ X := .of_isPerfPair D.P.toLinearMap
      have : IsAddTorsionFree X := .of_isTorsionFree ℤ X
      exact AddMonoidAlgebra.transcendental_single hx
        ((isAlgebraic_algHom_iff j hj).1 (h1 ▸ halg.algHom e))

end StatementNotions.GenusOne
