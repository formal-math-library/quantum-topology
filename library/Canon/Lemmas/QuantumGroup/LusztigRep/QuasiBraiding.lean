/-
Lusztig's braiding of `Rep_q^fd(G)` and the twist of `φ`: uniqueness, values, existence.
-/
import Canon.Lemmas.QuantumGroup.LusztigRep.BraidedUnique
import Canon.Lemmas.QuantumGroup.LusztigRep.QuasiAction
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonForm
import Canon.Lemmas.QuantumGroup.LusztigRep.Twist
import Canon.Lemmas.QuantumGroup.QuasiRFamily.Exists

/-!
# Lusztig's braiding and the twist of `φ`

* `FreeLusztigRep.IsLusztigBraiding.isRMatrixBraiding`: Lusztig's braiding is `q^B (x, y)` on a
  highest weight vector tensor a homogeneous vector, over every ring.
* `LusztigRep.IsLusztigBraiding.braidedCategory_eq`,
  `FreeLusztigRep.IsLusztigBraiding.braidedCategory_eq`: it is unique, over every ring.
* `FreeLusztigRep.IsDrinfeldTwist.eq_twist`: the automorphism of `φ` is `FreeLusztigRep.twist`,
  so it is unique.
* `FreeLusztigRep.IsRMatrixBraiding.isLusztigBraiding`: over a domain with `2 ≠ 0` in which `q`
  is not a root of unity, a braiding with the values `q^B (x, y)` on highest weight vectors is
  Lusztig's braiding, so that this braiding exists.
-/

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

namespace QuantumGroup

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

namespace LusztigRep

variable {D : RibbonDatum G k q}

/-- At most one linear map has the values that a family gives. -/
theorem IsLusztigBraidingInvAt.eq {Θ : (I →₀ ℤ) → RestrictedUq (RootDatum.rootLattice G.cartan)
      k q ⊗[k] RestrictedUq (RootDatum.rootLattice G.cartan) k q}
    {X Y : LusztigRep G k q} {c c' : Y.V ⊗[k] X.V →ₗ[k] X.V ⊗[k] Y.V}
    (h : IsLusztigBraidingInvAt D Θ X Y c) (h' : IsLusztigBraidingInvAt D Θ X Y c') : c = c' :=
  TensorProduct.ext (Y.linearMap_ext fun y w hw => X.linearMap_ext fun x v hv =>
    (h x y v w hv hw).trans (h' x y v w hv hw).symm)

/-- **Lusztig's braiding of `Rep_q(G)` is unique**, over every commutative ring. -/
theorem IsLusztigBraiding.braidedCategory_eq (B₁ B₂ : BraidedCategory (LusztigRep G k q))
    (h₁ : @IsLusztigBraiding I _ Λ _ _ _ G k _ q D B₁)
    (h₂ : @IsLusztigBraiding I _ Λ _ _ _ G k _ q D B₂) : B₁ = B₂ := by
  classical
  obtain ⟨Θ, hΘ, h₁⟩ := h₁
  obtain ⟨Θ', hΘ', h₂⟩ := h₂
  obtain rfl := hΘ.eq G.isFiniteType hΘ'
  have h : ∀ X Y : LusztigRep G k q, B₁.braiding X Y = B₂.braiding X Y := fun X Y => by
    have hinv : (B₁.braiding X Y).inv = (B₂.braiding X Y).inv :=
      hom_ext ((h₁ X Y).eq (h₂ X Y))
    exact Iso.ext (by rw [← cancel_mono (B₁.braiding X Y).inv, Iso.hom_inv_id, hinv,
      Iso.hom_inv_id])
  cases B₁
  cases B₂
  congr
  funext X Y
  exact h X Y

/-- **Lusztig's braiding on highest weight vectors of any objects of `Rep_q(G)`**: for `v` of
degree `x` killed by all `E_i^(n)`, `n ≥ 1`, and `w` of degree `y`, it is `q^B (x, y) • w ⊗ v`. -/
theorem IsLusztigBraiding.isBraidingAt [BraidedCategory (LusztigRep G k q)]
    (h : IsLusztigBraiding D) (X Y : LusztigRep G k q) : D.IsBraidingAt X Y (β_ X Y).hom.1 := by
  classical
  obtain ⟨Θ, hΘ, h⟩ := h
  intro x y v w hv hw hE
  have h1 : (β_ X Y).inv.1 (w ⊗ₜ[k] v) =
      (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) :=
    (h X Y x y v w hv hw).trans
      (congrArg _ (finsum_flipAction_tmul_of_forall_E_eq_zero X Y hΘ hv hw hE))
  have h2 : (β_ X Y).hom.1 ((β_ X Y).inv.1 (w ⊗ₜ[k] v)) = w ⊗ₜ[k] v :=
    congrArg (fun f : Y ⊗ X ⟶ Y ⊗ X => f.1 (w ⊗ₜ[k] v)) (β_ X Y).inv_hom_id
  rw [h1] at h2
  have h3 := congrArg (((D.bicharacter x y : kˣ) : k) • ·)
    (((β_ X Y).hom.1.map_smul (((D.bicharacter x y)⁻¹ : kˣ) : k) (v ⊗ₜ[k] w)).symm.trans h2)
  rwa [smul_smul, Units.mul_inv, one_smul] at h3

end LusztigRep

namespace FreeLusztigRep

open LusztigRep (flipAction)

/-- A braiding of `Rep_q^fd(G)` is Lusztig's braiding of `q^B` on the objects that are free of
finite rank: the inverse of `c_(X,Y)` sends `w ⊗ v` to `q^(-B(x, y)) • Θ (v ⊗ w)`. -/
def IsLusztigBraiding (D : RibbonDatum G k q) [BraidedCategory (FreeLusztigRep G k q)] : Prop :=
  ∃ Θ, RestrictedUq.IsQuasiRMatrix G.cartan k q Θ ∧ ∀ X Y : FreeLusztigRep G k q,
    LusztigRep.IsLusztigBraidingInvAt D Θ X.obj Y.obj (β_ X Y).inv.hom.1

variable {D : RibbonDatum G k q}

/-- The restriction of Lusztig's braiding of `Rep_q(G)` to the objects that are free of finite
rank is Lusztig's braiding there. -/
theorem isLusztigBraiding_restrict [BraidedCategory (LusztigRep G k q)]
    (h : LusztigRep.IsLusztigBraiding D) : IsLusztigBraiding D :=
  let ⟨Θ, hΘ, hc⟩ := h
  ⟨Θ, hΘ, fun X Y => hc X.obj Y.obj⟩

/-- **Lusztig's braiding on highest weight vectors**, over every commutative ring. -/
theorem IsLusztigBraiding.isRMatrixBraiding [BraidedCategory (FreeLusztigRep G k q)]
    (h : IsLusztigBraiding D) : IsRMatrixBraiding D := by
  classical
  obtain ⟨Θ, hΘ, h⟩ := h
  intro X Y x y v w hv hw hE
  have h1 : (β_ X Y).inv.hom.1 (w ⊗ₜ[k] v) = (((D.bicharacter x y)⁻¹ : kˣ) : k) •
      ∑ᶠ ν, flipAction X.obj Y.obj (Θ ν) (v ⊗ₜ[k] w) := h X Y x y v w hv hw
  rw [LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero X.obj Y.obj hΘ hv hw hE] at h1
  have h2 : (β_ X Y).hom.hom.1 ((β_ X Y).inv.hom.1 (w ⊗ₜ[k] v)) = w ⊗ₜ[k] v :=
    congrArg (fun f : Y ⊗ X ⟶ Y ⊗ X => f.hom.1 (w ⊗ₜ[k] v)) (β_ X Y).inv_hom_id
  rw [h1] at h2
  have h3 := congrArg (((D.bicharacter x y : kˣ) : k) • ·)
    (((β_ X Y).hom.hom.1.map_smul (((D.bicharacter x y)⁻¹ : kˣ) : k) (v ⊗ₜ[k] w)).symm.trans h2)
  rwa [smul_smul, Units.mul_inv, one_smul] at h3

/-- **Lusztig's braiding is unique**, over every commutative ring. -/
theorem IsLusztigBraiding.braidedCategory_eq (B₁ B₂ : BraidedCategory (FreeLusztigRep G k q))
    (h₁ : @IsLusztigBraiding I _ Λ _ _ _ G k _ q D B₁)
    (h₂ : @IsLusztigBraiding I _ Λ _ _ _ G k _ q D B₂) : B₁ = B₂ := by
  classical
  obtain ⟨Θ, hΘ, h₁⟩ := h₁
  obtain ⟨Θ', hΘ', h₂⟩ := h₂
  obtain rfl := hΘ.eq G.isFiniteType hΘ'
  have h : ∀ X Y : FreeLusztigRep G k q, B₁.braiding X Y = B₂.braiding X Y := fun X Y => by
    have hinv : (B₁.braiding X Y).inv = (B₂.braiding X Y).inv :=
      ObjectProperty.hom_ext _ (LusztigRep.hom_ext ((h₁ X Y).eq (h₂ X Y)))
    exact Iso.ext (by rw [← cancel_mono (B₁.braiding X Y).inv, Iso.hom_inv_id, hinv,
      Iso.hom_inv_id])
  cases B₁
  cases B₂
  congr
  funext X Y
  exact h X Y

/-- `(-1) ^ φ(x) * q^B (x, 2ρ)` is the pivotal scalar `(-1) ^ φ(x) * q ^ ⟨x, 2ρ⟩`. -/
theorem pivotUnit_eq (D : RibbonDatum G k q) (x : Λ) :
    G.pivotUnit q D.parity x = (-1) ^ (D.parity x).val * D.bicharacter x G.twoRho := by
  rw [ReductiveDatum.pivotUnit, ReductiveDatum.zpow_twoRhoCoweight D.qRoot_zpow D.form_root]
  rfl

/-- The twist of `φ` followed by the Drinfeld morphism is the pivotal isomorphism. -/
theorem isDrinfeldTwist_twist (D : RibbonDatum G k q) [BraidedCategory (FreeLusztigRep G k q)] :
    IsDrinfeldTwist D (twist D.parity D.parity_root) := by
  intro X x v f hv
  have h := drinfeldMorphism_apply X (((twist D.parity D.parity_root).hom.app X).hom.1 v) f
  rw [← h]
  have h2 : (TensorCat.drinfeldMorphism X).hom.1
      (((twist D.parity D.parity_root).hom.app X).hom.1 v) =
      (pivotalIso D.parity D.parity_root X).hom.hom.1 v :=
    congrArg (fun g : X ⟶ ((Xᘁ : FreeLusztigRep G k q)ᘁ : FreeLusztigRep G k q) => g.hom.1 v)
      (twist_hom_app_comp_drinfeldMorphism D.parity D.parity_root X)
  rw [h2]
  refine (pivotalIso_hom_apply D.parity D.parity_root X v f).trans ?_
  rw [X.obj.pivot_apply_of_mem D.parity hv, map_smul, smul_eq_mul, pivotUnit_eq]

/-- **The automorphism of `φ` is the twist of `φ`**; in particular it is unique. -/
theorem IsDrinfeldTwist.eq_twist [BraidedCategory (FreeLusztigRep G k q)]
    {θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _} (h : IsDrinfeldTwist D θ) :
    θ = twist D.parity D.parity_root := by
  refine Iso.ext (NatTrans.ext (funext fun X => ?_))
  rw [← cancel_mono (TensorCat.drinfeldMorphism X)]
  refine ObjectProperty.hom_ext _ (LusztigRep.hom_ext (X.obj.linearMap_ext fun x v hv =>
    LinearMap.ext fun f => ?_))
  exact (drinfeldMorphism_apply X _ f).trans ((h X x v f hv).trans
    ((isDrinfeldTwist_twist D X x v f hv).symm.trans (drinfeldMorphism_apply X _ f).symm))

/-- Automorphisms of `φ` for one and the same braiding are equal. -/
theorem IsDrinfeldTwist.eq_of_braided_eq {B B' : BraidedCategory (FreeLusztigRep G k q)}
    (hB : B = B') {θ θ' : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _}
    (h : letI := B; IsDrinfeldTwist D θ) (h' : letI := B'; IsDrinfeldTwist D θ') : θ = θ' := by
  subst hB
  exact h.eq_twist.trans h'.eq_twist.symm

/-- The twist of `φ` has the values `(-1) ^ φ(x) * q^B (x, x + 2ρ)` on highest weight vectors. -/
theorem IsDrinfeldTwist.isTwistAt [BraidedCategory (FreeLusztigRep G k q)]
    (hc : IsRMatrixBraiding D) {θ : 𝟭 (FreeLusztigRep G k q) ≅ 𝟭 _} (h : IsDrinfeldTwist D θ)
    (X : FreeLusztigRep G k q) : D.IsTwistAt X.obj (θ.hom.app X).hom.1 := by
  intro x v hv hE
  rw [h.eq_twist]
  refine (twist_hom_app_apply_of_forall_E_eq_zero D.parity D.parity_root
    (fun a b => D.bicharacter a b) (fun X Y a b v w ha hb hE => hc X Y a b v w ha hb hE)
    X hv hE).trans ?_
  congr 2
  rw [pivotUnit_eq]
  simp only [RibbonDatum.bicharacter]
  rw [map_neg, zpow_neg, inv_inv, map_add, zpow_add, mul_assoc, mul_comm (D.qRoot ^ D.form x x)]

section domain

variable [IsDomain k] (h2 : (2 : k) ≠ 0) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

include hq in
/-- In a domain where `q` is not a root of unity the quantum factorials do not vanish. -/
theorem qFactorial_pow_ne_zero (i : I) (n : ℕ) : qFactorial (q ^ G.cartan.d i) n ≠ 0 := by
  intro h
  refine KBinomial.qFactorial_ne_zero
    (v := Units.map (algebraMap k (FractionRing k) : k →* FractionRing k) (q ^ G.cartan.d i))
    (fun m hm => ?_) n ?_
  · rw [← map_pow, ← pow_mul, map_pow]
    exact fractionRing_pow_ne_one hq _ (Nat.mul_ne_zero (G.cartan.d_pos i).ne' hm)
  · rw [← map_qFactorial, h, map_zero]

include h2 hq

/-- **Over a domain in which `2 ≠ 0` and `q` is not a root of unity, a braiding with the values
`q^B (x, y)` on highest weight vectors is Lusztig's braiding.** -/
theorem IsRMatrixBraiding.isLusztigBraiding [BraidedCategory (FreeLusztigRep G k q)]
    (hc : IsRMatrixBraiding D) : IsLusztigBraiding D := by
  classical
  obtain ⟨Θ, hΘ⟩ := RestrictedUq.exists_isQuasiRMatrix (B := k) (ζ := q) G.isFiniteType
  refine ⟨Θ, hΘ, fun X Y x₀ y₀ v₀ w₀ hv₀ hw₀ => ?_⟩
  have : Module.Finite k X.obj.V := X.property.1
  have : Module.Finite k Y.obj.V := Y.property.1
  have : Module.Free k X.obj.V := X.property.2
  have : Module.Free k Y.obj.V := Y.property.2
  obtain ⟨S, hS⟩ := X.obj.exists_finset_weight
  obtain ⟨S', hS'⟩ := Y.obj.exists_finset_weight
  -- the candidate for the inverse
  let P : Module.End k (X.obj.V ⊗[k] Y.obj.V) := ∑ x ∈ S, ∑ y ∈ S',
    (((D.bicharacter x y)⁻¹ : kˣ) : k) • TensorProduct.map (X.obj.proj x) (Y.obj.proj y)
  let c : Y.obj.V ⊗[k] X.obj.V →ₗ[k] X.obj.V ⊗[k] Y.obj.V :=
    ((∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) * P) ∘ₗ (TensorProduct.comm k Y.obj.V X.obj.V).toLinearMap
  have hP : ∀ {x y : Λ} {v : X.obj.V} {w : Y.obj.V}, v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      P (v ⊗ₜ[k] w) = (((D.bicharacter x y)⁻¹ : kˣ) : k) • (v ⊗ₜ[k] w) := by
    intro x y v w hv hw
    have hv' := LinearMap.congr_fun (X.obj.sum_proj hS) v
    have hw' := LinearMap.congr_fun (Y.obj.sum_proj hS') w
    rw [LinearMap.sum_apply, LinearMap.id_apply] at hv' hw'
    have h1 : ∀ a b, ((((D.bicharacter a b)⁻¹ : kˣ) : k) •
        TensorProduct.map (X.obj.proj a) (Y.obj.proj b)) (v ⊗ₜ[k] w) =
        (((D.bicharacter x y)⁻¹ : kˣ) : k) • (X.obj.proj a v ⊗ₜ[k] Y.obj.proj b w) := by
      intro a b
      rw [LinearMap.smul_apply, TensorProduct.map_tmul]
      by_cases ha : x = a
      · by_cases hb : y = b
        · rw [ha, hb]
        · rw [Y.obj.proj_of_mem_of_ne hw hb, TensorProduct.tmul_zero, smul_zero, smul_zero]
      · rw [X.obj.proj_of_mem_of_ne hv ha, TensorProduct.zero_tmul, smul_zero, smul_zero]
    simp only [P, LinearMap.sum_apply, h1]
    rw [← hv', ← hw', TensorProduct.sum_tmul, Finset.smul_sum]
    simp only [TensorProduct.tmul_sum, Finset.smul_sum]
    rw [hv', hw']
  have hc1 : ∀ {x y : Λ} {v : X.obj.V} {w : Y.obj.V}, v ∈ X.obj.weight x → w ∈ Y.obj.weight y →
      c (w ⊗ₜ[k] v) = (((D.bicharacter x y)⁻¹ : kˣ) : k) •
        (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) (v ⊗ₜ[k] w) := fun hv hw =>
    (congrArg (fun t => (∑ᶠ ν, flipAction X.obj Y.obj (Θ ν)) t) (hP hv hw)).trans (map_smul _ _ _)
  have hmem : ∀ (a : Λ), ∀ t ∈ (LusztigRep.tensorObj Y.obj X.obj).weight a,
      c t ∈ (LusztigRep.tensorObj X.obj Y.obj).weight a := fun a t ht => by
    refine Submodule.tensorGrading_induction (p := fun t => c t ∈
      (LusztigRep.tensorObj X.obj Y.obj).weight a) ?_ (fun y x hyx w hw v hv => ?_)
      (fun s t hs ht => ?_) (fun r t ht => ?_) ht
    · rw [map_zero]
      exact zero_mem _
    · rw [hc1 hv hw]
      refine Submodule.smul_mem _ _ ?_
      rw [← hyx, add_comm y x]
      exact finsum_flipAction_apply_mem X Y hΘ hv hw
    · rw [map_add]
      exact add_mem hs ht
    · rw [map_smul]
      exact Submodule.smul_mem _ _ ht
  have hchi : ∀ (a b : Λ) (i : I), D.bicharacter a (b + G.root i) =
      D.bicharacter a b * q ^ G.rootPairing i a ∧
        D.bicharacter (a + G.root i) b = D.bicharacter a b * q ^ G.rootPairing i b := by
    intro a b i
    simp only [RibbonDatum.bicharacter]
    rw [map_add, map_add, AddMonoidHom.add_apply, D.form_symm (G.root i) b, D.form_root,
      D.form_root, zpow_add, zpow_add, zpow_mul, zpow_mul, D.qRoot_zpow]
    exact ⟨rfl, rfl⟩
  have hchi' : ∀ (a b : Λ) (i : I), D.bicharacter a (b - G.root i) =
      D.bicharacter a b * (q ^ G.rootPairing i a)⁻¹ ∧
        D.bicharacter (a - G.root i) b = D.bicharacter a b * (q ^ G.rootPairing i b)⁻¹ := by
    intro a b i
    have h1 := (hchi a (b - G.root i) i).1
    have h2 := (hchi (a - G.root i) b i).2
    rw [sub_add_cancel] at h1 h2
    exact ⟨by rw [h1, mul_inv_cancel_right], by rw [h2, mul_inv_cancel_right]⟩
  have hKneg : ∀ (V : LusztigRep G k q) (i : I) (a : Λ) (u : V.V), u ∈ V.weight a →
      V.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) u =
        (((q ^ G.rootPairing i a)⁻¹ : kˣ) : k) • u := fun V i a u hu => by
    rw [V.K_apply _ _ _ hu, AddMonoidHom.neg_apply, zpow_neg]
    rfl
  have hKpos : ∀ (V : LusztigRep G k q) (i : I) (a : Λ) (u : V.V), u ∈ V.weight a →
      V.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) u =
        ((q ^ G.rootPairing i a : kˣ) : k) • u := fun V i a u hu => V.K_apply _ _ _ hu
  have hE : ∀ i, c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ
      (RestrictedUq.E G.latticeDatum k q i 1) =
      RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
        (RestrictedUq.E G.latticeDatum k q i 1) ∘ₗ c := by
    intro i
    rw [RestrictedUq.tensorRep_E_one, RestrictedUq.tensorRep_E_one]
    refine TensorProduct.ext (Y.obj.linearMap_ext fun y w hw => X.obj.linearMap_ext
      fun x v hv => ?_)
    have hrel := LinearMap.congr_fun (finsum_flipAction_mul_E X Y hΘ i) (v ⊗ₜ[k] w)
    simp only [Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, map_add] at hrel
    rw [hKneg Y.obj i y w hw, TensorProduct.tmul_smul, map_smul] at hrel
    have hEv : X.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) v ∈ X.obj.weight (x + G.root i) := by
      simpa using X.obj.E_mem i 1 x v hv
    have hEw : Y.obj.ρ (RestrictedUq.E G.latticeDatum k q i 1) w ∈ Y.obj.weight (y + G.root i) := by
      simpa using Y.obj.E_mem i 1 y w hw
    change c ((TensorProduct.map _ _ + TensorProduct.map _ _ : Module.End k _) (w ⊗ₜ[k] v)) =
      (TensorProduct.map _ _ + TensorProduct.map _ _ : Module.End k _) (c (w ⊗ₜ[k] v))
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, hKpos X.obj i x v hv, TensorProduct.tmul_smul, map_smul, hc1 hv hEw, hc1 hEv hw,
      hc1 hv hw, map_smul, LinearMap.add_apply, add_comm (TensorProduct.map (X.obj.ρ _) _ _),
      hrel, smul_add, smul_smul, smul_smul, (hchi x y i).1, (hchi x y i).2]
    congr 2 <;> rw [← Units.val_mul, Units.val_inj] <;> simp [mul_comm, mul_left_comm]
  have hF : ∀ i, c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ
      (RestrictedUq.F G.latticeDatum k q i 1) =
      RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ
        (RestrictedUq.F G.latticeDatum k q i 1) ∘ₗ c := by
    intro i
    rw [RestrictedUq.tensorRep_F_one, RestrictedUq.tensorRep_F_one]
    refine TensorProduct.ext (Y.obj.linearMap_ext fun y w hw => X.obj.linearMap_ext
      fun x v hv => ?_)
    have hrel := LinearMap.congr_fun (finsum_flipAction_mul_F X Y hΘ i) (v ⊗ₜ[k] w)
    simp only [Module.End.mul_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, map_add] at hrel
    rw [hKpos X.obj i x v hv, ← TensorProduct.smul_tmul', map_smul] at hrel
    have hFv : X.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1) v ∈ X.obj.weight (x - G.root i) := by
      simpa using X.obj.F_mem i 1 x v hv
    have hFw : Y.obj.ρ (RestrictedUq.F G.latticeDatum k q i 1) w ∈ Y.obj.weight (y - G.root i) := by
      simpa using Y.obj.F_mem i 1 y w hw
    change c ((TensorProduct.map _ _ + TensorProduct.map _ _ : Module.End k _) (w ⊗ₜ[k] v)) =
      (TensorProduct.map _ _ + TensorProduct.map _ _ : Module.End k _) (c (w ⊗ₜ[k] v))
    rw [LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.id_apply,
      map_add, hKneg Y.obj i y w hw, ← TensorProduct.smul_tmul', map_smul, hc1 hv hFw, hc1 hFv hw,
      hc1 hv hw, map_smul, LinearMap.add_apply, hrel, smul_add, smul_smul, smul_smul,
      (hchi' x y i).1, (hchi' x y i).2, add_comm]
    congr 2 <;> rw [← Units.val_mul, Units.val_inj] <;> simp [mul_comm]
  have hall : ∀ a, c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ a =
      RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ a ∘ₗ c := by
    refine fun a => Hopf.isRepHom_of_adjoin_eq_top
      (RestrictedUq.adjoin_generators G.latticeDatum k q) ?_ a
    have hpow : ∀ (u : RestrictedUq G.latticeDatum k q),
        c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ u =
          RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ u ∘ₗ c → ∀ n,
        c ∘ₗ RestrictedUq.tensorRep G.isFiniteType Y.obj.ρ X.obj.ρ (u ^ n) =
          RestrictedUq.tensorRep G.isFiniteType X.obj.ρ Y.obj.ρ (u ^ n) ∘ₗ c := by
      intro u hu n
      induction n with
      | zero =>
        rw [pow_zero, map_one, map_one]
        rfl
      | succ n ih =>
        rw [pow_succ, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
          ← LinearMap.comp_assoc, ih, LinearMap.comp_assoc, hu, LinearMap.comp_assoc]
    rintro _ ((⟨⟨i, n⟩, rfl⟩ | ⟨⟨i, n⟩, rfl⟩) | ⟨μ, rfl⟩)
    · have h := hpow _ (hE i) n
      rw [RestrictedUq.E_one_pow, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp]
        at h
      exact smul_right_injective _ (qFactorial_pow_ne_zero hq i n) h
    · have h := hpow _ (hF i) n
      rw [RestrictedUq.F_one_pow, map_smul, map_smul, LinearMap.comp_smul, LinearMap.smul_comp]
        at h
      exact smul_right_injective _ (qFactorial_pow_ne_zero hq i n) h
    · refine (LusztigRep.tensorObj Y.obj X.obj).linearMap_ext fun a t ht => ?_
      exact (congrArg c ((LusztigRep.tensorObj Y.obj X.obj).K_apply μ a t ht)).trans
        ((map_smul c _ t).trans
          ((LusztigRep.tensorObj X.obj Y.obj).K_apply μ a (c t) (hmem a t ht)).symm)
  let cm : Y ⊗ X ⟶ X ⊗ Y := ObjectProperty.homMk ⟨c, hall, hmem⟩
  have hcm : cm = (β_ X Y).inv := by
    rw [← cancel_epi (β_ X Y).hom, Iso.hom_inv_id]
    refine hom_ext_tensor_of_isDomain h2 hq fun x v hv hE' y w hw => ?_
    have hEn : ∀ i n, n ≠ 0 → X.obj.ρ (RestrictedUq.E G.latticeDatum k q i n) v = 0 := by
      intro i n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      refine smul_right_injective X.obj.V (qFactorial_pow_ne_zero (G := G) hq i (m + 1)) ?_
      change qFactorial (q ^ G.cartan.d i) (m + 1) •
        X.obj.ρ (RestrictedUq.E G.latticeDatum k q i (m + 1)) v = _ • 0
      rw [← LinearMap.smul_apply, ← map_smul, ← RestrictedUq.E_one_pow, pow_succ, map_mul,
        Module.End.mul_apply, hE' i, map_zero, smul_zero]
    change c ((β_ X Y).hom.hom.1 (v ⊗ₜ[k] w)) = v ⊗ₜ[k] w
    refine (congrArg c (hc X Y x y v w hv hw hEn)).trans ((map_smul c _ _).trans ?_)
    rw [hc1 hv hw, finsum_flipAction_apply X Y hΘ,
      LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero X.obj Y.obj hΘ hv hw hEn, smul_smul,
      Units.mul_inv,
      one_smul]
  rw [← hcm]
  exact (hc1 hv₀ hw₀).trans (by rw [finsum_flipAction_apply X Y hΘ])

end domain

end FreeLusztigRep

end QuantumGroup

end
