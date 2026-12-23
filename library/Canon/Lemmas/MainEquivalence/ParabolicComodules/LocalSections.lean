import Canon.DerivedGeometry.ClassifyingMap
import Canon.Lemmas.ClassicalLanglands.BunUnipotent.GradedHopf.Filtration
import Canon.MainEquivalence.RightInvariants
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Local sections of the quotient by a subgroup

Let `P → G` be a map of affine groups and `r` a function on `G` that does not change under right
translations by `P`.  Where `r` is not zero, let each point of `G` be a product `n p` with `n` in a
given set `N` and `p` in `P`, in one way only.  Then `n` is a function of the values of the
functions that do not change under right translations.

## Main results

* `MainEquivalence.lTensor_comul_eq_tmul_iff`: right translations, on points.
* `MainEquivalence.exists_localSection`: a section where `r` is not zero.
* `MainEquivalence.exists_eq_mul_pointsPrecomp`: the fibres there are orbits of `P`.
-/

noncomputable section

universe u

open DerivedGeometry HopfAlgebra PositiveGradedBialgebra
open Algebra.TensorProduct (includeLeft includeRight map)
open scoped TensorProduct

namespace MainEquivalence

section Localization

variable {k : Type u} [Field k]

/-- Functions on the first factor that are not zero divisors stay so on a product. -/
theorem tmul_one_mem_nonZeroDivisors {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] {a : A} (ha : a ∈ nonZeroDivisors A) : a ⊗ₜ 1 ∈ nonZeroDivisors (A ⊗[k] B) :=
  mem_nonZeroDivisors_iff_left.2 fun x hx => Module.Flat.isSMulRegular_of_nonZeroDivisors ha <| by
    simpa [Algebra.smul_def] using hx

/-- A map of algebras from a localisation. -/
theorem exists_liftAway {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S] {r : B}
    (f : B →ₐ[k] S) (hf : IsUnit (f r)) :
    ∃ g : Localization.Away r →ₐ[k] S, ∀ b, g (algebraMap B _ b) = f b :=
  ⟨IsLocalization.liftAlgHom (M := Submonoid.powers r) (f := f) (by
    rintro ⟨_, n, rfl⟩
    exact (map_pow f r n).symm ▸ hf.pow n), fun b => IsLocalization.lift_eq _ b⟩

/-- Maps of algebras from a localisation are equal if they are equal on the algebra. -/
theorem liftAway_ext {B S : Type u} [CommRing B] [Algebra k B] [CommRing S] [Algebra k S] {r : B}
    {f g : Localization.Away r →ₐ[k] S}
    (h : ∀ b, f (algebraMap B _ b) = g (algebraMap B _ b)) (z : Localization.Away r) : f z = g z :=
  DFunLike.congr_fun (IsLocalization.ringHom_ext (Submonoid.powers r)
    (j := f.toRingHom) (k := g.toRingHom) (RingHom.ext h)) z

end Localization

variable {k A B : Type u} [Field k] [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B]
  {π : B →ₐc[k] A}

/-- Functions that a subgroup multiplies by a function, on points. -/
theorem lTensor_comul_eq_tmul_iff {b : B} {a : A} :
    (π : B →ₐ[k] A).toLinearMap.lTensor B (Coalgebra.comul b) = b ⊗ₜ a ↔
      ∀ {S : Type u} [CommRing S] [Algebra k S] (x : Points k B S) (p : Points k A S),
        pointHom (x * pointsPrecomp π (.of k S) p) b = pointHom x b * pointHom p a := by
  have h {S : Type u} [CommRing S] [Algebra k S] (x : Points k B S) (p : Points k A S) :
      pointHom (x * pointsPrecomp π (.of k S) p) b =
        Algebra.TensorProduct.lift (pointHom x) (pointHom p) (fun _ _ => Commute.all _ _)
          ((π : B →ₐ[k] A).toLinearMap.lTensor B (Coalgebra.comul b)) := by
    rw [pointHom_mul]
    induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul a b => rfl
  refine ⟨fun h₁ {S _ _} x p => ?_, fun h₁ => ?_⟩
  · rw [h, h₁, Algebra.TensorProduct.lift_tmul]
  · have h₂ := h₁ (Points.ofAlgHom k B (includeLeft : B →ₐ[k] B ⊗[k] A))
      (Points.ofAlgHom k A includeRight)
    have h₃ (t : B ⊗[k] A) : Algebra.TensorProduct.lift
        (pointHom (Points.ofAlgHom k B (includeLeft : B →ₐ[k] B ⊗[k] A)))
        (pointHom (Points.ofAlgHom k A includeRight)) (fun _ _ => Commute.all _ _) t = t := by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul x y =>
        rw [Algebra.TensorProduct.lift_tmul]
        change (x ⊗ₜ[k] (1 : A)) * ((1 : B) ⊗ₜ[k] y) = _
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h, h₃] at h₂
    refine h₂.trans ?_
    change (b ⊗ₜ[k] (1 : A)) * ((1 : B) ⊗ₜ[k] a) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Functions that do not change under right translations by a subgroup, on points. -/
theorem mem_rightInvariants_iff_pointHom {b : B} : b ∈ rightInvariants π ↔
    ∀ {S : Type u} [CommRing S] [Algebra k S] (x : Points k B S) (p : Points k A S),
      pointHom (x * pointsPrecomp π (.of k S) p) b = pointHom x b :=
  lTensor_comul_eq_tmul_iff.trans (by simp only [map_one, mul_one])

/-- Maps of algebras on products with points of a subgroup. -/
theorem pointsMap_mul_pointsPrecomp {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S']
    [Algebra k S'] (f : S →ₐ[k] S') (x : Points k B S) (p : Points k A S) :
    pointsMap k B f (x * pointsPrecomp π (.of k S) p) =
      pointsMap k B f x * pointsPrecomp π (.of k S') (pointsMap k A f p) :=
  map_mul _ _ _

variable (π) in
/-- The universal translation by the subgroup. -/
theorem ofAlgHom_comul : Points.ofAlgHom k B ((map (AlgHom.id k B) (π : B →ₐ[k] A)).comp
    (Bialgebra.comulAlgHom k B)) = Points.ofAlgHom k B (includeLeft : B →ₐ[k] B ⊗[k] A) *
      pointsPrecomp π (.of k (B ⊗[k] A)) (Points.ofAlgHom k A includeRight) := by
  refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
  refine Eq.trans ?_ (pointHom_mul _ _ b).symm
  change map (AlgHom.id k B) (π : B →ₐ[k] A) (Coalgebra.comul (R := k) b) = _
  induction Coalgebra.comul (R := k) b using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y =>
    rw [Algebra.TensorProduct.lift_tmul]
    change x ⊗ₜ[k] π y = (x ⊗ₜ[k] (1 : A)) * ((1 : B) ⊗ₜ[k] π y)
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

variable {r : rightInvariants π}

/-- The functions that do not change under right translations stay so where `r` is not zero. -/
theorem exists_eq_of_translate_eq {M : Type u} [CommRing M] [Algebra k M]
    {e : B ⊗[k] A →ₐ[k] M} (he : Function.Injective e)
    {j δ : Localization.Away (r : B) →ₐ[k] M} (hj : ∀ b, j (algebraMap B _ b) = e (b ⊗ₜ 1))
    (hδ : ∀ b, δ (algebraMap B _ b) = e ((π : B →ₐ[k] A).toLinearMap.lTensor B (Coalgebra.comul b)))
    {ι : Localization.Away r →ₐ[k] Localization.Away (r : B)}
    (hι : ∀ b : rightInvariants π, ι (algebraMap _ _ b) = algebraMap B _ (b : B))
    {z : Localization.Away (r : B)} (hz : δ z = j z) : ∃ w, ι w = z := by
  obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers (r : B)) z
  have ha : a ∈ rightInvariants π := by
    refine he ((hδ a).symm.trans (Eq.trans ?_ (hj a)))
    have h₁ : δ (algebraMap B _ ((r : B) ^ m)) = j (algebraMap B _ ((r : B) ^ m)) :=
      (hδ _).trans ((congrArg e (r ^ m).2).trans (hj _).symm)
    exact (congrArg δ h).symm.trans ((map_mul δ _ _).trans ((congrArg₂ (· * ·) hz h₁).trans
      ((map_mul j _ _).symm.trans (congrArg j h))))
  have h₁ := congrArg ι (IsLocalization.mk'_spec (Localization.Away r)
    (⟨a, ha⟩ : rightInvariants π) (⟨r ^ m, m, rfl⟩ : Submonoid.powers r))
  rw [map_mul, hι, hι] at h₁
  exact ⟨_, (IsLocalization.map_units (Localization.Away (r : B))
    (⟨(r : B) ^ m, m, rfl⟩ : Submonoid.powers (r : B))).mul_left_injective (h₁.trans h.symm)⟩

variable (hr : (r : B) ∈ nonZeroDivisors B)
  (N : ∀ {S : Type u} [CommRing S] [Algebra k S], Points k B S → Prop)
  (hN : ∀ {S S' : Type u} [CommRing S] [Algebra k S] [CommRing S'] [Algebra k S']
    (f : S →ₐ[k] S') {n : Points k B S}, N n → N (pointsMap k B f n))
  (hE : ∀ {S : Type u} [CommRing S] [Algebra k S] {x : Points k B S}, IsUnit (pointHom x r) →
    ∃ (n : Points k B S) (p : Points k A S), N n ∧ n * pointsPrecomp π (.of k S) p = x)
  (hU : ∀ {S : Type u} [CommRing S] [Algebra k S] {n n' : Points k B S} {p p' : Points k A S},
    N n → N n' → n * pointsPrecomp π (.of k S) p = n' * pointsPrecomp π (.of k S) p' → n = n')

include hr hN hE hU in
/-- Where `r` is not zero, let each point of the group be a product of a point in `N` and a point of
the subgroup, in one way only.  The point in `N` depends only on the functions that do not change
under right translations. -/
theorem exists_factor : ∃ (n : Points k B (Localization.Away (r : B)))
    (p : Points k A (Localization.Away (r : B))) (s : B →ₐ[k] Localization.Away r)
    (ι : Localization.Away r →ₐ[k] Localization.Away (r : B)), Function.Injective ι ∧
      (∀ b : rightInvariants π, ι (algebraMap _ _ b) = algebraMap B _ (b : B)) ∧
      (∀ b, ι (s b) = pointHom n b) ∧ n * pointsPrecomp π (.of k (Localization.Away (r : B))) p =
        Points.ofAlgHom k B (IsScalarTower.toAlgHom k B (Localization.Away (r : B))) := by
  let e : B →ₐ[k] Localization.Away (r : B) := IsScalarTower.toAlgHom k B _
  have her : IsUnit (e r) := IsLocalization.Away.algebraMap_isUnit (r : B)
  obtain ⟨n, p, hn, hnp⟩ := hE (x := Points.ofAlgHom k B e) her
  obtain ⟨ι, hι⟩ := exists_liftAway (e.comp (rightInvariants π).val) her
  have he : Function.Injective e := IsLocalization.injective _ (Submonoid.powers_le.2 hr)
  have hι' : Function.Injective ι := (injective_iff_map_eq_zero ι).2 fun z hz => by
    obtain ⟨⟨a, ⟨_, m, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers r) z
    have h1 := congrArg ι h
    rw [map_mul, hz, zero_mul, hι] at h1
    obtain rfl : a = 0 := Subtype.ext (he (h1.symm.trans (map_zero e).symm))
    rw [map_zero] at h
    exact (IsLocalization.map_units _ (⟨r ^ m, m, rfl⟩ : Submonoid.powers r)).mul_left_eq_zero.1 h
  -- the translates of `n` by the subgroup are `n`
  let M := Localization.Away ((r : B) ⊗ₜ[k] (1 : A))
  let e₁ : B ⊗[k] A →ₐ[k] M := IsScalarTower.toAlgHom k _ M
  have he₁ : Function.Injective e₁ :=
    IsLocalization.injective M (Submonoid.powers_le.2 (tmul_one_mem_nonZeroDivisors hr))
  have he₁r : IsUnit (e₁ ((r : B) ⊗ₜ[k] (1 : A))) := IsLocalization.Away.algebraMap_isUnit _
  let Δ : B →ₐ[k] B ⊗[k] A := (map (AlgHom.id k B) (π : B →ₐ[k] A)).comp (Bialgebra.comulAlgHom k B)
  obtain ⟨j, hj⟩ := exists_liftAway (e₁.comp includeLeft) he₁r
  obtain ⟨δ, hδ⟩ := exists_liftAway (r := (r : B)) (e₁.comp Δ)
    ((congrArg (fun t => IsUnit (e₁ t)) (mem_rightInvariants.1 r.2)).mpr he₁r)
  have hjn : pointsMap k B δ n = pointsMap k B j n := by
    have h₁ : pointsMap k B δ (Points.ofAlgHom k B e) = pointsMap k B j (Points.ofAlgHom k B e) *
        pointsPrecomp π (.of k M) (Points.ofAlgHom k A (e₁.comp includeRight)) := by
      have h := congrArg (pointsMap k B e₁) (ofAlgHom_comul π)
      rw [map_mul] at h
      refine Eq.trans ?_ (h.trans ?_)
      · exact Units.ext (WithConv.ext (AlgHom.ext hδ))
      · exact congrArg (· * _) (Units.ext (WithConv.ext (AlgHom.ext fun b => (hj b).symm)))
    rw [← hnp, map_mul, map_mul, mul_assoc] at h₁
    refine hU (p := pointsMap k A δ p) (p' := pointsMap k A j p *
      Points.ofAlgHom k A (e₁.comp includeRight)) (hN δ hn) (hN j hn) ?_
    rw [map_mul]
    exact h₁
  have hrange (b : B) : pointHom n b ∈ ι.range :=
    exists_eq_of_translate_eq he₁ hj hδ hι (congrArg (fun x => pointHom x b) hjn)
  exact ⟨n, p, (AlgEquiv.ofInjective ι hι').symm.toAlgHom.comp
    ((pointHom n).codRestrict ι.range hrange), ι, hι', hι, fun b => congrArg Subtype.val
      ((AlgEquiv.ofInjective ι hι').apply_symm_apply ⟨pointHom n b, hrange b⟩), hnp⟩

include hr hN hE hU

/-- **Local sections** of the map to the functions that do not change under right translations. -/
theorem exists_localSection : ∃ s : B →ₐ[k] Localization.Away r,
    s.comp (rightInvariants π).val = IsScalarTower.toAlgHom k _ _ := by
  obtain ⟨n, p, s, ι, hι', hι, hs, hnp⟩ := exists_factor hr N hN hE hU
  refine ⟨s, AlgHom.ext fun b => hι' ?_⟩
  refine (hs b).trans ((mem_rightInvariants_iff_pointHom.1 b.2 n p).symm.trans ?_)
  rw [hnp]
  exact (hι b).symm

/-- Points on which these functions agree differ by a point of the subgroup. -/
theorem exists_eq_mul_pointsPrecomp {S : Type u} [CommRing S] [Algebra k S] {x y : Points k B S}
    (hxy : ∀ b ∈ rightInvariants π, pointHom x b = pointHom y b) (hx : IsUnit (pointHom x r)) :
    ∃ p : Points k A S, x = y * pointsPrecomp π (.of k S) p := by
  obtain ⟨n, p, s, ι, -, hι, hs, hnp⟩ := exists_factor hr N hN hE hU
  obtain ⟨x', hx'⟩ := exists_liftAway (pointHom x) hx
  obtain ⟨y', hy'⟩ := exists_liftAway (pointHom y) (hxy r r.2 ▸ hx)
  have h₁ : pointsMap k B x' n = pointsMap k B y' n := by
    refine Units.ext (WithConv.ext (AlgHom.ext fun b => ?_))
    refine (congrArg x' (hs b)).symm.trans (Eq.trans ?_ (congrArg y' (hs b)))
    refine liftAway_ext (f := x'.comp ι) (g := y'.comp ι) (fun b => ?_) (s b)
    refine (congrArg x' (hι b)).trans (Eq.trans ?_ (congrArg y' (hι b)).symm)
    rw [hx', hy', hxy b b.2]
  have h₂ := congrArg (pointsMap k B x') hnp
  have h₃ := congrArg (pointsMap k B y') hnp
  rw [pointsMap_mul_pointsPrecomp] at h₂ h₃
  have hx₁ : pointsMap k B x' (Points.ofAlgHom k B (IsScalarTower.toAlgHom k B _)) = x :=
    Units.ext (WithConv.ext (AlgHom.ext hx'))
  have hy₁ : pointsMap k B y' (Points.ofAlgHom k B (IsScalarTower.toAlgHom k B _)) = y :=
    Units.ext (WithConv.ext (AlgHom.ext hy'))
  refine ⟨(pointsMap k A y' p)⁻¹ * pointsMap k A x' p, ?_⟩
  rw [map_mul, map_inv, ← hx₁, ← hy₁, ← h₃, ← h₂, mul_assoc, mul_inv_cancel_left, h₁]

end MainEquivalence
