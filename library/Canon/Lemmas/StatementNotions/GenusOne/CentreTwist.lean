/-
The twist of the quantum group over a local ring on the functions of the group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.CommutingTwist
import Canon.Lemmas.StatementNotions.GenusOne.RMatrixAction
import Canon.Lemmas.StatementNotions.GenusOne.TwistPoint
import Canon.Lemmas.StatementNotions.GenusOne.CentreGenerators

/-!
# The twist of the quantum group on the `l`-centre

Let the quantum group `U` of `G` at a root of unity of order `l` act on a free module over a local
ring `S` by two actions that commute, as the two loops of a handle do near a commuting pair.  The
first action on a free functional is the second one up to the twist `τ`.  If the functions of `G`
act by scalars of `S`, the twist carries them to their images under an automorphism `ψ` of `S`, and
so it does on the whole `l`-centre of `U`.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.twist_algebraMap`
-/

open AffineGroup IsLocalRing Module TensorProduct WithConv QuantumGroup
open HopfAlgebra (antipode)
open ChainFactorization ShortProofs.GoodLocus
open ChainFactorization.IsFrobeniusMap (pullFree)

noncomputable section

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} [hq : Fact (G.IsFrobeniusOrder q)] {P : HalfRMatrix G q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

/-- The square of the antipode fixes the elements that commute with the torus. -/
private theorem antipode_antipode_of_commute {u : Uq.latticeSpecialization ℂ G.weightDatum q}
    (hu : ∀ x, Commute (Uq.latticeSpecialization.K ℂ _ q x) u) : antipode ℂ (antipode ℂ u) = u := by
  classical
  have hμ (i) : G.weightDatum.pairing i G.twoRho =
      G.weightDatum.pairing i (G.weightDatum.root i) := by
    change (G.cartan.d i : ℤ) * G.coroot i (∑ j, G.cartan.twoRho j • G.root j) =
      (G.cartan.d i : ℤ) * G.coroot i (G.root i)
    rw [G.coroot_sum_twoRho_smul_root, G.coroot_root, G.cartan.cartan_diag]
  refine (Uq.latticeSpecialization.antipode_antipode (injective_rootSum_weightDatum G)
    G.isFiniteType (SmallHopf.isGoodValue (q := q)) hμ u).trans ?_
  rw [hu, mul_assoc, Uq.latticeSpecialization.K_mul_K, add_neg_cancel,
    Uq.latticeSpecialization.K_zero, mul_one]

variable (P) in
/-- The square of the antipode fixes the matrix of `R` on a pull-back. -/
private theorem lTensor_antipode_lowerMatrix (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    TensorProduct.map .id (antipode ℂ ∘ₗ antipode ℂ) (P.lowerMatrix (pullFree hq.1 V)) =
      P.lowerMatrix (pullFree hq.1 V) := by
  refine finsum_induction (p := fun t => TensorProduct.map .id (antipode ℂ ∘ₗ antipode ℂ) t = t)
    (map_zero _) (fun x y hx hy => by rw [map_add, hx, hy]) fun p => ?_
  obtain h | h := eq_or_ne ((pullFree hq.1 V).obj.ρ (RestrictedUq.ofRootLattice _ ℂ q
    (P.lower p.1)) * (pullFree hq.1 V).obj.proj p.2) 0
  · rw [h, zero_tmul, map_zero]
  obtain ⟨y, hy⟩ := HalfRMatrix.exists_eq_of_proj_ne_zero V (right_ne_zero_of_mul h)
  have he := P.e_mem_center _ (P.mem_powers_of_lower V (left_ne_zero_of_mul h))
  have he (u) : Commute u (P.e p.1) := Subalgebra.mem_center_iff.1 he u
  rw [TensorProduct.map_tmul, LinearMap.id_apply, LinearMap.comp_apply,
    antipode_antipode_of_commute fun x => (he _).mul_right ?_]
  rw [← hy, ← smul_neg]
  exact (commute_K_orderOf_smul _ _).symm

/-- The entries of the matrix of a point are its values. -/
private theorem coef_secondLeg_pointMatrix {V : ClassicalRep G ℂ} [Module.Finite ℂ V.V]
    {S B : Type*} [CommRing S] [Algebra ℂ S] [Ring B] [Algebra ℂ B] (c : S →ₐ[ℂ] B)
    (z : Points ℂ (ClassicalFunctions G) S) (v : V.V) (φ : Dual ℂ V.V) :
    coef (secondLeg _ c (pointMatrix V z)) v φ = c (z.hom (ClassicalFunctions.coeff V v φ)) := by
  rw [coef, entriesOf_map, pointMatrix, entriesOf_map, entriesOf_coeffMatrix_applyₗ]

/-- A matrix whose entries are the values of a point is the matrix of the point. -/
private theorem eq_secondLeg_pointMatrix {V : ClassicalRep G ℂ} [Module.Finite ℂ V.V]
    {S B : Type*} [CommRing S] [Algebra ℂ S] [Ring B] [Algebra ℂ B] {c : S →ₐ[ℂ] B}
    {z : Points ℂ (ClassicalFunctions G) S} {Y : End ℂ V.V ⊗[ℂ] B}
    (h : ∀ v φ, coef Y v φ = c (z.hom (ClassicalFunctions.coeff V v φ))) :
    Y = secondLeg _ c (pointMatrix V z) :=
  eq_of_coef (finBasis ℂ V.V) fun i j => by rw [h, coef_secondLeg_pointMatrix]

/-- The matrix of `R₂₁ R` on a pull-back under a map with given values on the functions of `G`. -/
private theorem secondLeg_matrix (hj : P.IsClassicalMap hq.1 j) (V : ClassicalRep G ℂ)
    [Module.Finite ℂ V.V] {S B : Type*} [CommRing S] [Algebra ℂ S] [Ring B] [Algebra ℂ B]
    {c : S →ₐ[ℂ] B} {z : Points ℂ (ClassicalFunctions G) S}
    {f : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] B} (h : ∀ g, f (j g) = c (z.hom g)) :
    secondLeg (End ℂ V.V) f (P.matrix (pullFree hq.1 V)) = secondLeg _ c (pointMatrix V z) :=
  eq_secondLeg_pointMatrix fun v φ => by
    rw [← h, hj]
    exact entriesOf_map f (P.matrix (pullFree hq.1 V)) _

section

variable (hj : P.IsClassicalMap hq.1 j) {D : RibbonDatum G ℂ q}
  (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
  {S W F : Type*} [CommRing S] [Algebra ℂ S]
  {x y u p : Points ℂ (ClassicalFunctions G) S} (hpu : p * u = x * y * x⁻¹ * y⁻¹)
  [Ring F] [Algebra S F] [Algebra ℂ F] [IsScalarTower ℂ S F]
  {i : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
  (hij : ∀ f, i (j f) = algebraMap S F (x.hom f))
  [AddCommGroup W] [Module S W] [Module ℂ W] [IsScalarTower ℂ S W] {p₀ : Dual S W}
  {l : F →ₐ[S] End S W} (hp₀ : Function.Bijective fun f : F => p₀ ∘ₗ l f)
  {r m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End S W}
  (hm : toConv m.toLinearMap =
    toConv ((l.restrictScalars ℂ).comp i).toLinearMap * toConv r.toLinearMap)
  (hlr : ∀ f u, Commute (l f) (r u))
  (hmj : ∀ f, m (j f) = algebraMap S _ ((p * u).hom f))
  (hu : ∀ M (hM : isGroupRep G M) v φ, coef (secondLeg _ m
    (P.lowerMatrix (pullObj hq.1 M hM))) v φ = algebraMap S _ (u.hom (coeffAt hM φ v)))
  {τ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
  (hτ : ∀ u, p₀ ∘ₗ l (τ (antipode ℂ u)) = p₀ ∘ₗ r u)
include hj hR hpu hij hp₀ hm hlr hmj hu hτ

/-- The twist of the matrices of the functions of `G`. -/
private theorem secondLeg_twist_matrix (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V] :
    secondLeg (End ℂ V.V) τ (P.matrix (pullFree hq.1 V)) = secondLeg _
      (IsScalarTower.toAlgHom ℂ S F) (pointMatrix V (u * y * x * (u * y)⁻¹)) := by
  obtain ⟨π, hπ, hπl, -⟩ := exists_dualProjection hp₀
  let a := IsScalarTower.toAlgHom ℂ S F
  let X (z : Points ℂ (ClassicalFunctions G) S) : End ℂ V.V ⊗[ℂ] F :=
    secondLeg _ a (pointMatrix V z)
  have hX (z w) : X (z * w) = X z * X w :=
    (congrArg (secondLeg _ a) (pointMatrix_mul V z w)).trans (map_mul ..)
  have hl (z) : secondLeg _ (l.restrictScalars ℂ) (X z) =
      secondLeg _ (IsScalarTower.toAlgHom ℂ S (End S W)) (pointMatrix V z) :=
    eq_secondLeg_pointMatrix fun v φ => by
      rw [coef, entriesOf_map, ← coef, coef_secondLeg_pointMatrix]
      exact l.commutes _
  have h₁ : secondLeg _ (l.restrictScalars ℂ) (X u) =
      secondLeg _ m (P.lowerMatrix (pullFree hq.1 V)) :=
    (hl u).trans (eq_secondLeg_pointMatrix (V := V) (z := u) fun v φ =>
      hu ⟨V.V, V.ρ⟩ (isGroupRep_of_classicalRep G V) v φ).symm
  have h₂ : secondLeg _ (l.restrictScalars ℂ) (X p) =
      secondLeg _ m (P.upperMatrix (pullFree hq.1 V)) := by
    have h := (secondLeg_matrix hj V (c := IsScalarTower.toAlgHom ℂ S (End S W)) hmj).trans
      (hl _).symm
    rw [hX, map_mul, h₁] at h
    exact (((hR.isRMatrixOn (pullFree hq.1 V)).isUnit_lower.map (secondLeg _ m)).mul_right_cancel
      ((map_mul (secondLeg _ m) _ _).symm.trans h)).symm
  have h₃ : secondLeg _ i (P.matrix (pullFree hq.1 V)) = X x := secondLeg_matrix hj V hij
  have h := (hR.isRMatrixOn (pullFree hq.1 V)).mul_secondLeg_mul hm hlr (π := π.restrictScalars ℂ)
    hπl (θ := τ) (fun u => hp₀.1 ((hπ _).trans (hτ u).symm)) (lTensor_antipode_lowerMatrix P V)
    h₁ h₂
  have hX₀ : X 1 = 1 := (congrArg (secondLeg _ a) (pointMatrix_one V)).trans (map_one _)
  have hX₁ (z) : IsUnit (X z) :=
    ⟨⟨X z, X z⁻¹, by rw [← hX, mul_inv_cancel, hX₀], by rw [← hX, inv_mul_cancel, hX₀]⟩, rfl⟩
  refine (hX₁ p).mul_left_cancel ((hX₁ u).mul_right_cancel ((h.trans h₃).trans ?_))
  change X x = X p * X (u * y * x * (u * y)⁻¹) * X u
  rw [← hX, ← hX]
  congr 1
  rw [eq_mul_inv_of_mul_eq hpu]
  group

/-- **The twist of the functions of `G`** over `S` is the conjugation by `u * y`. -/
private theorem twist_apply (f : ClassicalFunctions G) :
    τ (j f) = algebraMap S F ((u * y * x * (u * y)⁻¹).hom f) := by
  obtain ⟨κ, b, hb⟩ := ShortProofs.CharacterVariety.Model.exists_basis_coeff G
  suffices h : (τ.comp j).toLinearMap = ((IsScalarTower.toAlgHom ℂ S F).comp
      (u * y * x * (u * y)⁻¹).hom).toLinearMap from LinearMap.congr_fun h f
  refine b.ext fun n => ?_
  obtain ⟨V, hV, v, φ, hn⟩ := hb n
  rw [hn]
  have h₁ := entriesOf_map τ (P.matrix (pullFree hq.1 V)) (φ ∘ₗ LinearMap.applyₗ v)
  have h₂ := coef_secondLeg_pointMatrix (IsScalarTower.toAlgHom ℂ S F) (u * y * x * (u * y)⁻¹) v φ
  rw [← secondLeg_twist_matrix hj hR hpu hij hp₀ hm hlr hmj hu hτ V] at h₂
  exact (congrArg τ (hj V v φ)).trans (h₁.symm.trans h₂)

end

/-- The antipode inverts the torus elements. -/
private theorem antipode_K (x : Λ) : antipode ℂ (Uq.latticeSpecialization.K ℂ G.weightDatum q x) =
    Uq.latticeSpecialization.K ℂ _ q (-x) :=
  congrArg MulOpposite.unop ((Uq.latticeSpecialization.exists_antipode _
    (injective_rootSum_weightDatum G)).choose_spec.2.2 x)

/-- **The twist of the central torus.** -/
private theorem twist_K {S W F : Type*} [CommRing S] [Algebra ℂ S] [Ring F] [Algebra S F]
    [Algebra ℂ F] [IsScalarTower ℂ S F] {i : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
    {c d : Multiplicative Λ →* Sˣ}
    (hc : ∀ y, i (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S F (c (.ofAdd y)))
    [AddCommGroup W] [Module S W] [Module ℂ W] [IsScalarTower ℂ S W] {p₀ : Dual S W}
    {l : F →ₐ[S] End S W} (hp₀ : Function.Injective fun f : F => p₀ ∘ₗ l f)
    {r m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End S W}
    (hm : toConv m.toLinearMap =
      toConv ((l.restrictScalars ℂ).comp i).toLinearMap * toConv r.toLinearMap)
    (hd : ∀ y, m (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S _ (d (.ofAdd y)))
    {τ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
    (hτ : ∀ u, p₀ ∘ₗ l (τ (antipode ℂ u)) = p₀ ∘ₗ r u) (y : Λ) :
    τ (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S F ((c / d) (.ofAdd y)) := by
  classical
  have hK (x : Λ) : Coalgebra.comul (R := ℂ) (Uq.latticeSpecialization.K ℂ G.weightDatum q x) =
      Uq.latticeSpecialization.K ℂ _ q x ⊗ₜ Uq.latticeSpecialization.K ℂ _ q x :=
    Uq.latticeSpecialization.comul_K (injective_rootSum_weightDatum G) G.isFiniteType
      SmallHopf.isGoodValue x
  have h₁ : Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • y) =
      antipode ℂ (Uq.latticeSpecialization.K ℂ _ q (orderOf q • -y)) := by
    rw [antipode_K, smul_neg, neg_neg]
  have h₂ : algebraMap S (End S W) (d (.ofAdd (-y))) = algebraMap S _ (c (.ofAdd (-y))) *
      r (Uq.latticeSpecialization.K ℂ _ q (orderOf q • -y)) := by
    rw [← hd, ← l.commutes, ← hc]
    refine (DFunLike.congr_fun (congrArg ofConv hm) _).trans ?_
    change LinearMap.mul' ℂ _ (TensorProduct.map _ _ (Coalgebra.comul _)) = _
    rw [hK]
    rfl
  have h₃ : r (Uq.latticeSpecialization.K ℂ _ q (orderOf q • -y)) =
      algebraMap S _ ((c / d) (.ofAdd y)) := by
    have h : (c / d) (.ofAdd y) = (c (.ofAdd (-y)))⁻¹ * d (.ofAdd (-y)) := by
      simp [div_eq_mul_inv]
    rw [h, Units.val_mul, map_mul, h₂, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  refine hp₀ ?_
  change p₀ ∘ₗ l (τ _) = p₀ ∘ₗ l (algebraMap S F _)
  rw [h₁, hτ, h₃, l.commutes]

/-- A unit over a local ring with the inverse of two is determined by its square and its residue. -/
private theorem eq_of_sq_eq_sq {S : Type*} [CommRing S] [IsLocalRing S] (h2 : IsUnit (2 : S))
    {a b : S} (hb : IsUnit b) (h : a ^ 2 = b ^ 2) (hr : residue S a = residue S b) : a = b := by
  have h₁ : IsUnit (a + b) := by
    rw [← residue_ne_zero_iff_isUnit, map_add, hr, ← map_add, ← two_mul]
    exact ((h2.mul hb).map _).ne_zero
  rw [← sub_eq_zero, sq_sub_sq, h₁.mul_right_eq_zero] at h
  exact sub_eq_zero.1 h

/-- **The twist of the quantum group over `S` lies over the twist of `S`** on the `l`-centre. -/
theorem HalfRMatrix.IsClassicalMap.twist_algebraMap (hj : P.IsClassicalMap hq.1 j)
    (hj' : Function.Injective j) (hP : P.IsRMatrix) {D : RibbonDatum G ℂ q}
    (hR : IsRMatrixLeg D (fun V => weightAction D V.obj) P.lowerMatrix P.upperMatrix)
    {S W F : Type*} [CommRing S] [IsLocalRing S] [Algebra ℂ S]
    {x y u p : Points ℂ (ClassicalFunctions G) S} (hpu : p * u = x * y * x⁻¹ * y⁻¹)
    {ψ : S ≃ₐ[ℂ] S} (hψ : x.map ψ.toAlgHom = (u * y) * x * (u * y)⁻¹)
    (hψ' : ∀ s, ψ s - s ∈ maximalIdeal S)
    [Ring F] [Algebra S F] [Algebra ℂ F] [IsScalarTower ℂ S F]
    (hinj : Function.Injective (algebraMap S F))
    {i : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
    (hij : ∀ f, i (j f) = algebraMap S F (x.hom f)) {c : Multiplicative Λ →* Sˣ}
    (hc : ∀ y, i (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S F (c (.ofAdd y)))
    [AddCommGroup W] [Module S W] [Module ℂ W] [IsScalarTower ℂ S W] {p₀ : Dual S W}
    {l : F →ₐ[S] End S W} (hp₀ : Function.Bijective fun f : F => p₀ ∘ₗ l f)
    {r m : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] End S W}
    (hm : toConv m.toLinearMap =
      toConv ((l.restrictScalars ℂ).comp i).toLinearMap * toConv r.toLinearMap)
    (hlr : ∀ f u, Commute (l f) (r u)) {d : Multiplicative Λ →* Sˣ}
    (hd : ∀ y, m (Uq.latticeSpecialization.K ℂ _ q (orderOf q • y)) =
      algebraMap S _ (d (.ofAdd y))) (hd1 : ∀ y, residue S (d y) = 1)
    (hmj : ∀ f, m (j f) = algebraMap S _ ((p * u).hom f))
    (hu : ∀ M (hM : isGroupRep G M) v φ, coef (secondLeg _ m
      (P.lowerMatrix (pullObj hq.1 M hM))) v φ = algebraMap S _ (u.hom (coeffAt hM φ v)))
    {τ : Uq.latticeSpecialization ℂ G.weightDatum q →ₐ[ℂ] F}
    (hτ : ∀ u, p₀ ∘ₗ l (τ (antipode ℂ u)) = p₀ ∘ₗ r u)
    {z : Uq.latticeSpecialization ℂ G.weightDatum q} (hz : z ∈ powerPart G q) {s : S}
    (hs : i z = algebraMap S F s) : τ z = algebraMap S F (ψ s) := by
  -- the twist of a function of `G`
  have hτj (f) : τ (j f) = algebraMap S F (ψ (x.hom f)) := by
    rw [twist_apply hj hR hpu hij hp₀ hm hlr hmj hu hτ, ← hψ]
    rfl
  have hτK := twist_K hc hp₀.1 hm hd hτ
  have hψc₀ (y) (hy : ∀ i, 0 ≤ G.coroot i y) : ψ (c (.ofAdd y)) = (c / d) (.ofAdd y) := by
    obtain ⟨f, hf⟩ := hj.exists_eq_K' hP hy
    rw [smul_comm] at hf
    have h₁ : x.hom f = c (.ofAdd y) ^ 2 := hinj <| by
      rw [← hij, hf, hc, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
    have h₂ : ψ (x.hom f) = (c / d) (.ofAdd y) ^ 2 := hinj <| by
      rw [← hτj, hf, hτK, ofAdd_nsmul, map_pow, Units.val_pow_eq_pow_val]
    refine eq_of_sq_eq_sq ?_ (Units.isUnit _) (by rw [← map_pow, ← h₁, h₂]) ?_
    · exact map_ofNat (algebraMap ℂ S) 2 ▸ (IsUnit.mk0 (2 : ℂ) two_ne_zero).map (algebraMap ℂ S)
    · have h₃ : residue S (ψ (c (.ofAdd y))) = residue S (c (.ofAdd y)) := by
        rw [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]
        exact hψ' _
      have h₄ : (c (.ofAdd y) : S) = (c / d) (.ofAdd y) * d (.ofAdd y) := by
        rw [← Units.val_mul, MonoidHom.div_apply, div_mul_cancel]
      rw [h₃, h₄, map_mul, hd1, mul_one]
  have hψc : (Units.map (ψ : S →* S)).comp c = c / d := MonoidHom.ext fun y => by
    obtain ⟨y₁, h₁, h₂⟩ := exists_dominant_add (G := G) y.toAdd
    have h (χ : Multiplicative Λ →* Sˣ) : χ y = χ (.ofAdd (y₁ + y.toAdd)) / χ (.ofAdd y₁) := by
      rw [ofAdd_add, map_mul, mul_div_cancel_left]
      rfl
    rw [h, h (c / d)]
    exact congrArg₂ (· / ·) (Units.ext (hψc₀ _ h₂)) (Units.ext (hψc₀ _ h₁))
  suffices ∃ s, i z = algebraMap S F s ∧ τ z = algebraMap S F (ψ s) by
    obtain ⟨s', h, h'⟩ := this
    rw [h', hinj (hs.symm.trans h)]
  clear hs
  rw [hj.powerPart_eq_adjoin hj' hP] at hz
  induction hz using Algebra.adjoin_induction with
  | mem z hz =>
    obtain ⟨f, rfl⟩ | ⟨y, rfl⟩ := hz
    · exact ⟨_, hij f, hτj f⟩
    · exact ⟨_, hc y, (hτK y).trans
        (congrArg (fun s : Sˣ => algebraMap S F s) (DFunLike.congr_fun hψc _).symm)⟩
  | algebraMap r =>
    exact ⟨algebraMap ℂ S r, by simp [← IsScalarTower.algebraMap_apply],
      by simp [← IsScalarTower.algebraMap_apply]⟩
  | add z w _ _ hz hw =>
    obtain ⟨a, ha, ha'⟩ := hz
    obtain ⟨b, hb, hb'⟩ := hw
    exact ⟨a + b, by simp [ha, hb], by simp [ha', hb']⟩
  | mul z w _ _ hz hw =>
    obtain ⟨a, ha, ha'⟩ := hz
    obtain ⟨b, hb, hb'⟩ := hw
    exact ⟨a * b, by simp [ha, hb], by simp [ha', hb']⟩

end StatementNotions.GenusOne
