/-
The twist and the braiding on the components of an object of the Verlinde category at level `K`.
-/
import Canon.Lemmas.Ostrik.LevelGraph
import Canon.Lemmas.QuantumSl2.BraidingChannel
import Canon.Lemmas.QuantumSl2.TiltingTwistWeyl
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Trivial twist and braiding at level `K`

Let `s = exp (π i / (2 (K + 2)))`, a primitive root of unity of order `4 (K + 2)`, and let
`W c` be the simple objects of the Verlinde category at `s`, `c ≤ K`.

* `TensorCat.Ostrik.twist_eq_id_iff`: the twist of an object is trivial exactly if
  `4 (K + 2)` divides `c (c + 2)` for each of its components `W c`.
* `TensorCat.Ostrik.comp_braiding_weylSeq`: the braiding of `W a` with itself on a channel is the
  scalar `QuantumSl2.WeightModuleB.channelScalar`.
* `TensorCat.Ostrik.braiding_comp_braiding_eq_id`: the double braiding of two objects is trivial
  if the twists of both and of their product are.
-/

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory QuantumSl2 QuantumGroup

namespace TensorCat.Ostrik

variable {K : ℕ} {s : ℂˣ}
  (hs : (s : ℂ) = Complex.exp (Real.pi * Complex.I / (2 * ((K : ℂ) + 2))))

include hs

/-- The square of the parameter. -/
theorem sq_level : (s : ℂ) ^ 2 = Complex.exp (Real.pi * Complex.I / ((K : ℂ) + 2)) := by
  rw [hs, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  field_simp

/-- The parameter is a primitive root of unity of order `4 (K + 2)`. -/
theorem isPrimitiveRoot_level : IsPrimitiveRoot (s : ℂ) (4 * (K + 2)) := by
  have h : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / ((4 * (K + 2) : ℕ) : ℂ)) := by
    rw [hs]
    congr 1
    push_cast
    field_simp
    ring
  rw [h]
  exact Complex.isPrimitiveRoot_exp _ (by omega)

/-- The fourth power of the parameter is a primitive root of unity of order `K + 2`. -/
theorem isPrimitiveRoot_level_pow_four : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2) :=
  (isPrimitiveRoot_level hs).pow (by omega) rfl

/-- The half period of the parameter is `-1`. -/
theorem zpow_two_level : ((s ^ (2 * ((K : ℤ) + 2)) : ℂˣ) : ℂ) = -1 := by
  rw [show (2 * ((K : ℤ) + 2)) = ((2 * (K + 2) : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    Units.val_pow_eq_pow_val]
  exact ((isPrimitiveRoot_level hs).pow (by omega)
    (show 4 * (K + 2) = 2 * (K + 2) * 2 by ring)).eq_neg_one_of_two_right

variable (hℓ : 2 ≤ K + 2) (hp : IsPrimitiveRoot ((s : ℂ) ^ 4) (K + 2))

include hℓ hp

omit hs in
/-- The quantum integers up to `c ≤ K + 1` do not vanish. -/
theorem qInt_level_ne_zero {c : ℕ} (hc : c ≤ K + 1) :
    ∀ i : ℕ, 1 ≤ i → i ≤ c → qInt (s ^ 2) (i : ℤ) ≠ 0 := fun i h1 h2 h =>
  absurd (Nat.le_of_dvd (by omega) ((FundamentalQuotient.qInt_sq_eq_zero_iff_dvd hℓ hp i).1 h)) (by omega)

omit hs in
/-- The twist of `W c` is `s ^ (c (c + 2))`. -/
theorem twist_weylSeq {c : ℕ} (hc : c ≤ K + 1) :
    (VerlindeCat.twist s).hom.app (VerlindeCat.weylSeq hℓ hp c) =
      (s : ℂ) ^ (c * (c + 2)) • 𝟙 (VerlindeCat.weylSeq hℓ hp c) := by
  rw [VerlindeCat.weylSeq_eq hℓ hp (show c < K + 2 by omega) (isTilting_weyl hℓ hp (by omega))]
  exact VerlindeCat.twist_hom_app_functor_obj_weyl s _

/-- **The twist of an object is trivial** exactly if the twists of its components are. -/
theorem twist_eq_id_iff (Z : VerlindeCat s) :
    (VerlindeCat.twist s).hom.app Z = 𝟙 Z ↔
      ∀ c ≤ K, Module.finrank ℂ (VerlindeCat.weylSeq hℓ hp c ⟶ Z) ≠ 0 →
        4 * (K + 2) ∣ c * (c + 2) := by
  constructor
  · intro h c hc hne
    obtain ⟨f, hf⟩ : ∃ f : VerlindeCat.weylSeq hℓ hp c ⟶ Z, f ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_not] at hall
      have : Subsingleton (VerlindeCat.weylSeq hℓ hp c ⟶ Z) :=
        ⟨fun f g => (hall f).trans (hall g).symm⟩
      exact hne Module.finrank_zero_of_subsingleton
    rw [← (isPrimitiveRoot_level hs).pow_eq_one_iff_dvd]
    have hnat : f ≫ (VerlindeCat.twist s).hom.app Z =
        (VerlindeCat.twist s).hom.app (VerlindeCat.weylSeq hℓ hp c) ≫ f :=
      (VerlindeCat.twist s).hom.naturality f
    rw [h, twist_weylSeq hℓ hp (by omega)] at hnat
    dsimp only [Functor.id_obj] at hnat
    rw [Category.comp_id, Linear.smul_comp, Category.id_comp] at hnat
    have h0 : ((s : ℂ) ^ (c * (c + 2)) - 1) • f = 0 := by rw [sub_smul, one_smul, ← hnat, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 h0).resolve_right hf)
  · intro h
    obtain ⟨D⟩ := VerlindeCat.nonempty_decomposition_weylSeq hℓ hp K rfl Z
    have hsum : (VerlindeCat.twist s).hom.app Z =
        ∑ j, (D.π j ≫ D.ι j) ≫ (VerlindeCat.twist s).hom.app Z := by
      rw [← Preadditive.sum_comp, D.total]
      exact (Category.id_comp _).symm
    refine hsum.trans ((Finset.sum_congr rfl fun j _ => ?_).trans D.total)
    have hnat : D.ι j ≫ (VerlindeCat.twist s).hom.app Z =
        (VerlindeCat.twist s).hom.app (VerlindeCat.weylSeq hℓ hp (D.idx j)) ≫ D.ι j :=
      (VerlindeCat.twist s).hom.naturality (D.ι j)
    have hone : (s : ℂ) ^ ((D.idx j : ℕ) * ((D.idx j : ℕ) + 2)) = 1 := by
      rw [(isPrimitiveRoot_level hs).pow_eq_one_iff_dvd]
      refine h _ (by omega) ?_
      classical
      rw [D.finrank_hom (VerlindeCat.homOrthogonal_weylSeq hℓ hp K rfl)
        (fun i f => VerlindeCat.end_weylSeq hℓ hp i f)
        (VerlindeCat.id_weylSeq_ne_zero hℓ hp K rfl) (D.idx j)]
      have : Nonempty {i : Fin D.n // D.idx i = D.idx j} := ⟨⟨j, rfl⟩⟩
      exact Fintype.card_ne_zero
    rw [Category.assoc, hnat, twist_weylSeq hℓ hp (by omega), hone, one_smul]
    exact congrArg (D.π j ≫ ·) (Category.id_comp _)

omit hs in
/-- **The braiding of `W a` with itself on the channel `W (2 a - 2 j)`.** -/
theorem comp_braiding_weylSeq {a c j : ℕ} (hc : (c : ℤ) = 2 * (a : ℤ) - 2 * j) (hja : j ≤ a)
    (ha : a ≤ K) (hcK : c ≤ K)
    (f : VerlindeCat.weylSeq hℓ hp c ⟶
      VerlindeCat.weylSeq hℓ hp a ⊗ VerlindeCat.weylSeq hℓ hp a) :
    f ≫ (β_ (VerlindeCat.weylSeq hℓ hp a) (VerlindeCat.weylSeq hℓ hp a)).hom =
      WeightModuleB.channelScalar s a j • f := by
  revert f
  rw [VerlindeCat.weylSeq_eq hℓ hp (show a < K + 2 by omega) (isTilting_weyl hℓ hp (by omega)),
    VerlindeCat.weylSeq_eq hℓ hp (show c < K + 2 by omega) (isTilting_weyl hℓ hp (by omega))]
  exact fun f => VerlindeCat.comp_braiding_weyl_self hc hja
    (qInt_level_ne_zero hℓ hp (by omega)) (qInt_level_ne_zero hℓ hp (by omega)) f

omit hs hℓ hp in
/-- The double braiding of two objects is trivial if their twists and that of their product
are. -/
theorem braiding_comp_braiding_eq_id {X Y : VerlindeCat s}
    (hX : (VerlindeCat.twist s).hom.app X = 𝟙 X) (hY : (VerlindeCat.twist s).hom.app Y = 𝟙 Y)
    (hXY : (VerlindeCat.twist s).hom.app (X ⊗ Y) = 𝟙 (X ⊗ Y)) :
    (β_ X Y).hom ≫ (β_ Y X).hom = 𝟙 (X ⊗ Y) := by
  have h : (VerlindeCat.twist s).hom.app (X ⊗ Y) = (β_ X Y).hom ≫ (β_ Y X).hom ≫
      ((VerlindeCat.twist s).hom.app X ⊗ₘ (VerlindeCat.twist s).hom.app Y) :=
    (VerlindeCat s).2.2.2.2.1 X Y
  rw [hXY, hX, hY, id_tensorHom_id] at h
  exact (h.trans (by rw [Category.comp_id])).symm

end TensorCat.Ostrik
