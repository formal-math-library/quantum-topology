import Canon.RepresentationTheory.Categorification.KLR.Diagram

/-!
# The root datum of `SL₂` in every universe

The root datum `X = Y = ℤ`, `α = 2`, `α^∨ = 1` of `SL₂`, its symmetrized form `⟨x, y⟩ = x y / 2`
and the KLR parameters `Q = 0` over `ℚ`, written on lifted copies of `PUnit`, `ℤ` and `ℚ` so that
the index set, the two lattices and the ground ring live in arbitrary universes.  Counter-proofs
of statements that quantify over all root data use it as their one concrete instance.
-/

universe u₁ u₂ u₃ u₄

namespace Stendhal.LiftedSL2

/-- The Cartan matrix `(2)` of `A₁`, indexed by a one-point type. -/
def cartan : Matrix PUnit.{u₁ + 1} PUnit.{u₁ + 1} ℤ := fun _ _ => 2

/-- The product of two lifted integers, as a pairing `Y × X → ℤ`. -/
def pairing : ULift.{u₃} ℤ →ₗ[ℤ] ULift.{u₂} ℤ →ₗ[ℤ] ℤ :=
  LinearMap.mk₂ ℤ (fun y x => y.down * x.down)
    (fun a b c => by simp only [ULift.add_down, add_mul])
    (fun c a b => by simp only [ULift.smul_down, smul_eq_mul, mul_assoc])
    (fun a b c => by simp only [ULift.add_down, mul_add])
    (fun c a b => by simp only [ULift.smul_down, smul_eq_mul, mul_left_comm])

/-- The pairing of two lifted integers is the product of the integers. -/
@[simp] theorem pairing_apply (y : ULift.{u₃} ℤ) (x : ULift.{u₂} ℤ) :
    pairing y x = y.down * x.down := rfl

/-- The product pairing of the lifted integers is perfect. -/
theorem isPerfPair_pairing : (pairing.{u₂, u₃}).IsPerfPair where
  bijective_left := ⟨fun a b h => ULift.ext _ _ (by
      simpa only [pairing_apply, mul_one] using LinearMap.congr_fun h ⟨1⟩),
    fun f => ⟨⟨f ⟨1⟩⟩, LinearMap.ext fun x => by
      have hx : x = x.down • (⟨1⟩ : ULift.{u₂} ℤ) := ULift.ext _ _ (by simp)
      rw [pairing_apply, hx, map_smul, smul_eq_mul, ULift.smul_down, smul_eq_mul, mul_one,
        mul_comm]⟩⟩
  bijective_right := ⟨fun a b h => ULift.ext _ _ (by
      simpa only [LinearMap.flip_apply, pairing_apply, one_mul] using LinearMap.congr_fun h ⟨1⟩),
    fun f => ⟨⟨f ⟨1⟩⟩, LinearMap.ext fun y => by
      have hy : y = y.down • (⟨1⟩ : ULift.{u₃} ℤ) := ULift.ext _ _ (by simp)
      rw [LinearMap.flip_apply, pairing_apply, hy, map_smul, smul_eq_mul, ULift.smul_down,
        smul_eq_mul, mul_one]⟩⟩

/-- The root datum of `SL₂` on lifted integers: `α = 2`, `α^∨ = 1`. -/
def rootDatum : (cartan.{u₁}).RootDatum (ULift.{u₂} ℤ) (ULift.{u₃} ℤ) where
  isGeneralizedCartan := ⟨fun _ => rfl, fun i j h => absurd (Subsingleton.elim i j) h,
    fun _ _ => Iff.rfl⟩
  free_X := inferInstance
  finite_X := inferInstance
  free_Y := inferInstance
  finite_Y := inferInstance
  pairing := pairing
  isPerfPair := isPerfPair_pairing
  simpleRoot _ := ⟨2⟩
  simpleCoroot _ := ⟨1⟩
  injective_simpleRoot := Function.injective_of_subsingleton _
  injective_simpleCoroot := Function.injective_of_subsingleton _
  pairing_simpleCoroot_simpleRoot _ _ := by simp [cartan]

/-- The form `⟨x, y⟩ = x y / 2` on the weights of `SL₂`. -/
def form : (rootDatum.{u₁, u₂, u₃}).SymmetrizedForm where
  form := LinearMap.mk₂ ℤ (fun x y : ULift.{u₂} ℤ => ((x.down : ℚ) * (y.down : ℚ)) / 2)
    (fun _ _ _ => by simp only [ULift.add_down]; push_cast; ring)
    (fun c x y => by
      show (((c • x).down : ℤ) : ℚ) * (y.down : ℚ) / 2 = c • ((x.down : ℚ) * (y.down : ℚ) / 2)
      rw [ULift.smul_down, smul_eq_mul, zsmul_eq_mul]
      push_cast
      ring)
    (fun _ _ _ => by simp only [ULift.add_down]; push_cast; ring)
    (fun c x y => by
      show (x.down : ℚ) * (((c • y).down : ℤ) : ℚ) / 2 = c • ((x.down : ℚ) * (y.down : ℚ) / 2)
      rw [ULift.smul_down, smul_eq_mul, zsmul_eq_mul]
      push_cast
      ring)
  symm := fun _ _ => by simp [mul_comm]
  form_simpleRoot := fun _ _ => by simp [rootDatum]
  exists_form_simpleRoot_self := fun _ => ⟨1, Nat.one_pos, by simp [rootDatum]⟩

/-- The KLR parameters `Q = 0` of `SL₂` over the lifted rationals. -/
noncomputable def qParameters : KLR.QParameters form.{u₁, u₂, u₃} (ULift.{u₄} ℚ) where
  Q _ _ := 0
  Q_self _ := rfl
  Q_swap _ _ := by simp
  isHomogeneous _ _ m hm := by simp at hm
  isUnit_leading i j h := absurd (Subsingleton.elim i j) h

end Stendhal.LiftedSL2
