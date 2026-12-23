/-
Images in free groups of the groups of faces of Euler characteristic zero.
-/
import Canon.Lemmas.Surface.FaceEuler
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier

/-!
# The group of a face of characteristic zero in a free group

On a connected non-compact surface of Euler characteristic zero any two homomorphisms of the group
to the integers are proportional. So the image of the group in a free group is cyclic, and two
loops on which one homomorphism takes the same non-zero value have the same image.

## Main results

* `Surface.hom_mul_comm_of_eulerCharacteristic_eq_zero`
* `IsFreeGroup.map_eq_of_hom_mul_comm`
-/

open Set Function Topology CategoryTheory AlgebraicTopology Multiplicative

noncomputable section

namespace IsFreeGroup

variable {H G : Type*} [Group H] [Group G] [IsFreeGroup G]

/-- If the homomorphisms of `H` to the integers are proportional, elements of the same non-zero
value have the same image in a free group. -/
theorem map_eq_of_hom_mul_comm
    (hdep : ∀ (φ ψ : H →* Multiplicative ℤ) (a b : H),
      toAdd (φ a) * toAdd (ψ b) = toAdd (φ b) * toAdd (ψ a))
    (f : H →* G) (φ : H →* Multiplicative ℤ) {a b : H} (hab : φ a = φ b) (ha : φ a ≠ 1) :
    f a = f b := by
  classical
  have : Subsingleton (Generators f.range) := ⟨fun x y => by
    by_contra hxy
    obtain ⟨a', ha'⟩ := f.rangeRestrict_surjective (of x)
    obtain ⟨b', hb'⟩ := f.rangeRestrict_surjective (of y)
    have h := hdep ((lift fun z => if z = x then ofAdd (1 : ℤ) else 1).comp f.rangeRestrict)
      ((lift fun z => if z = y then ofAdd (1 : ℤ) else 1).comp f.rangeRestrict) a' b'
    simp [MonoidHom.comp_apply, ha', hb', hxy, Ne.symm hxy] at h⟩
  set ψ : f.range →* Multiplicative ℤ := lift fun _ => ofAdd (1 : ℤ)
  have hψ : Injective ψ := by
    rcases isEmpty_or_nonempty (Generators f.range) with hE | ⟨⟨x⟩⟩
    · have : Subsingleton f.range := (toFreeGroup f.range).toEquiv.subsingleton
      exact injective_of_subsingleton _
    · set ι : Multiplicative ℤ →* f.range := zpowersHom f.range (of x) with hι
      have h : ι.comp ψ = MonoidHom.id f.range := ext_hom fun z => by
        rw [Subsingleton.elim z x]
        simp [ψ, hι]
      exact LeftInverse.injective (g := ι) fun z => DFunLike.congr_fun h z
  have h := hdep (ψ.comp f.rangeRestrict) φ a b
  rw [hab] at h
  have hne : toAdd (φ b) ≠ 0 := fun h0 => ha (hab.trans (toAdd.injective h0))
  exact congrArg Subtype.val (hψ (toAdd.injective (mul_right_cancel₀ hne h)) :
    f.rangeRestrict a = f.rangeRestrict b)

/-- If all homomorphisms of `H` to the integers are trivial, so are those into a free group. -/
theorem map_eq_one_of_hom_eq_one (hone : ∀ φ : H →* Multiplicative ℤ, φ = 1) (f : H →* G) (a : H) :
    f a = 1 := by
  classical
  rcases isEmpty_or_nonempty (Generators f.range) with hE | ⟨⟨x⟩⟩
  · have : Subsingleton f.range := (toFreeGroup f.range).toEquiv.subsingleton
    exact congrArg Subtype.val (Subsingleton.elim (f.rangeRestrict a) 1)
  · obtain ⟨b, hb⟩ := f.rangeRestrict_surjective (of x)
    have h := DFunLike.congr_fun (hone ((lift fun _ => ofAdd (1 : ℤ)).comp f.rangeRestrict)) b
    simp [hb] at h

end IsFreeGroup

/-- Homomorphisms of a finitely generated group of rank one to the integers are proportional. -/
theorem AddMonoidHom.mul_comm_of_finrank_eq_one {A : Type*} [AddCommGroup A] [m : Module ℤ A]
    [Module.Finite ℤ A] (h : Module.finrank ℤ A = 1) (F G : A →+ ℤ) (a b : A) :
    F a * G b = F b * G a := by
  obtain rfl : m = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  by_contra hne
  have hsmul : ∀ (K : A →+ ℤ) (s : ℤ) (c : A), K (s • c) = s * K c := fun K s c => by
    rw [map_zsmul, smul_eq_mul]
  have hli : LinearIndependent ℤ ![a, b] := LinearIndependent.pair_iff.2 fun s t hst => by
    have h1 := congrArg F hst
    have h2 := congrArg G hst
    simp only [map_add, map_zero, hsmul] at h1 h2
    have hs : s * (F a * G b - F b * G a) = 0 := by linear_combination G b * h1 - F b * h2
    have ht : t * (F a * G b - F b * G a) = 0 := by linear_combination F a * h2 - G a * h1
    exact ⟨(mul_eq_zero.1 hs).resolve_right (sub_ne_zero.2 hne),
      (mul_eq_zero.1 ht).resolve_right (sub_ne_zero.2 hne)⟩
  have := hli.fintype_card_le_finrank
  rw [h, Fintype.card_fin] at this
  omega

/-- Homomorphisms of a finitely generated group of rank zero to the integers vanish. -/
theorem AddMonoidHom.eq_zero_of_finrank_eq_zero {A : Type*} [AddCommGroup A] [m : Module ℤ A]
    [Module.Finite ℤ A] (h : Module.finrank ℤ A = 0) (F : A →+ ℤ) (a : A) : F a = 0 := by
  obtain rfl : m = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  obtain ⟨⟨n, hn⟩, hz⟩ := (Module.finrank_eq_zero_iff_isTorsion.1 h) (x := a)
  have h2 : n * F a = 0 := by
    rw [← smul_eq_mul, ← map_zsmul]
    exact (congrArg F hz).trans (map_zero F)
  exact (mul_eq_zero.1 h2).resolve_left (nonZeroDivisors.ne_zero hn)

/-- If the first Betti number of a path connected space is zero, its fundamental group has no
homomorphism to the integers but the trivial one. -/
theorem FundamentalGroup.hom_eq_one_of_bettiNumber_eq_zero {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] {N : ℕ} (hX : IsHomologyFinite X N) (h : (bettiNumber 1 X).toNat = 0)
    (x : X) (φ : FundamentalGroup X x →* Multiplicative ℤ) : φ = 1 := by
  rw [toNat_bettiNumber] at h
  have := hX.1 1
  let e : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let F := (MonoidHom.toAdditiveLeft (Abelianization.lift φ)).comp
    (Hurewicz.hurewiczAddEquiv e x).symm.toAddMonoidHom
  refine MonoidHom.ext fun p => toAdd.injective ?_
  rw [show toAdd (φ p) = F (Hurewicz.loopClass e x (Additive.ofMul p)) by
    simp [F, ← Hurewicz.hurewiczAddEquiv_apply]]
  exact AddMonoidHom.eq_zero_of_finrank_eq_zero h F _

namespace Surface

variable {S : Type} [TopologicalSpace S] [T2Space S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]

/-- **A face that is an annulus in homology.** The homomorphisms of its group to the integers are
proportional. -/
theorem hom_mul_comm_of_eulerCharacteristic_eq_zero [ConnectedSpace S] [NoncompactSpace S]
    {N : ℕ} (hS : IsHomologyFinite S N) (h : eulerCharacteristic S = 0) (x : S)
    (φ ψ : FundamentalGroup S x →* Multiplicative ℤ) (a b : FundamentalGroup S x) :
    toAdd (φ a) * toAdd (ψ b) = toAdd (φ b) * toAdd (ψ a) := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  have hb : (bettiNumber 1 S).toNat = 1 := by
    rw [eulerCharacteristic_eq_one_sub] at h
    omega
  rw [toNat_bettiNumber] at hb
  have := hS.1 1
  let e : ModuleCat.of ℤ (ULift.{0} ℤ) ≃ₗ[ℤ] ℤ := ULift.moduleEquiv
  let F : (FundamentalGroup S x →* Multiplicative ℤ) →
      ((((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
        (TopCat.of S)) →+ ℤ) := fun χ =>
    (MonoidHom.toAdditiveLeft (Abelianization.lift χ)).comp
      (Hurewicz.hurewiczAddEquiv e x).symm.toAddMonoidHom
  have hF : ∀ χ p, F χ (Hurewicz.loopClass e x (Additive.ofMul p)) = toAdd (χ p) := fun χ p => by
    simp [F, ← Hurewicz.hurewiczAddEquiv_apply]
  rw [← hF φ a, ← hF φ b, ← hF ψ a, ← hF ψ b]
  exact AddMonoidHom.mul_comm_of_finrank_eq_one hb (F φ) (F ψ) _ _

/-- **A face that is a disc in homology.** Its group has no homomorphism to the integers but the
trivial one. -/
theorem hom_eq_one_of_eulerCharacteristic_eq_one [ConnectedSpace S] [NoncompactSpace S]
    {N : ℕ} (hS : IsHomologyFinite S N) (h : eulerCharacteristic S = 1) (x : S)
    (φ : FundamentalGroup S x →* Multiplicative ℤ) : φ = 1 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : PathConnectedSpace S := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  refine FundamentalGroup.hom_eq_one_of_bettiNumber_eq_zero hS ?_ x φ
  rw [eulerCharacteristic_eq_one_sub] at h
  omega

end Surface
