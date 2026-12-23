/-
The pointed categories of the sixteen-fold way are those of their metric groups.
-/
import Canon.Lemmas.Checks.PointedModular
import Canon.Lemmas.DefectTQFT.Walls.LocalModular
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.TensorCat.PointedBraided.MugerCentre
import Canon.StandardForms.SixteenFold

/-!
# The pointed categories of the sixteen-fold way

For `κ⁸ = 1` let `G_κ` be the group `{1, u, v, u * v}` with `u² = 1`, and with `v² = u` if
`κ⁴ = -1` and `v² = 1` otherwise, and `q_κ` the function with the values `1`, `-1`, `κ`, `κ`.

* `StandardForms.SixteenFold.isPointedCategory_iff_isPreMetricGroupCategory`: a category is the one
  of `κ` exactly when it is the category `C(G_κ, q_κ)` of this metric group.
-/

open CategoryTheory MonoidalCategory TensorCat

universe v u

namespace StandardForms.SixteenFold

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C} {κ : ℂˣ} {ψ : C}

/-- A `C(G_κ, q_κ)` is the category of its group of simple objects, with the function that
takes the values `1`, `-1`, `κ`, `κ`. -/
theorem IsPointedCategory.exists_isPreMetricGroupCategory (h : IsPointedCategory (κ : ℂ) θ ψ) :
    ∃ (G : Type) (_ : CommGroup G) (q : G → ℂˣ) (u w : G), IsPreMetricGroupCategory ℂ θ q ∧
      Nat.card G = 4 ∧ (∀ g, g = 1 ∨ g = u ∨ g = w ∨ g = u * w) ∧ u ^ 2 = 1 ∧
      w ^ 2 = (if κ ^ 4 = -1 then u else 1) ∧ q 1 = 1 ∧ q u = -1 ∧ q w = κ ∧ q (u * w) = κ := by
  obtain ⟨hm, G, _, x, u, w, hx, hcard, hG, hu, hw, -, hd, h1, hxu, hxw, hxuw⟩ := h
  have hF : IsFusion ℂ C := hm.1.1
  obtain ⟨q, hq⟩ := hx.exists_units_braiding_self (k := ℂ)
  have ht (g : G) : (q g : ℂ) = twistScalar ℂ θ (x g) := by
    have := hx.1 g
    have hb := IsLocallyFinite.bijective_algebraMap_end ℂ (x g)
    simpa only [hd, mul_one] using
      braiding_self_scalar_mul_dim_sq hm.1.2.1 hb (hq g (x g) ⟨Iso.refl _⟩)
  refine ⟨G, inferInstance, q, u, w, ⟨hm.1, hx.isPointed, x, hx.1, hx.2.1, hx.2.2.1,
    fun g => hq g (x g) ⟨Iso.refl _⟩, fun g => ?_⟩, hcard, hG, hu, ?_, Units.ext ?_, Units.ext ?_,
    Units.ext ?_, Units.ext ?_⟩
  · have := hx.1 g
    rw [ht]
    exact (twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ (x g))).symm
  · rw [hw]
    congr 1
    rw [← Units.val_inj]
    simp
  · rw [ht, h1, Units.val_one]
  · rw [ht, hxu, Units.val_neg, Units.val_one]
  · rw [ht, hxw]
  · rw [ht, hxuw]

/-- **`C(G_κ, q_κ)` is the category of a metric group.**  A category with twist `θ` is
`C(G_κ, q_κ)` in the sense of `IsPointedCategory`, with a fermion `ψ`, exactly when it is the
category of the group `G = {1, u, w, u * w}` of four elements with `u² = 1`, and with `w² = u` if
`κ⁴ = -1` and `w² = 1` otherwise, for the function `q` on `G` with the values `1`, `-1`, `κ`, `κ`,
and `ψ` is a simple object of twist `-1`. -/
theorem isPointedCategory_iff_isPreMetricGroupCategory :
    IsPointedCategory (κ : ℂ) θ ψ ↔
      (∃ (G : Type) (_ : CommGroup G) (q : G → ℂˣ) (u w : G), IsPreMetricGroupCategory ℂ θ q ∧
        Nat.card G = 4 ∧ (∀ g, g = 1 ∨ g = u ∨ g = w ∨ g = u * w) ∧ u ^ 2 = 1 ∧
        w ^ 2 = (if κ ^ 4 = -1 then u else 1) ∧ q 1 = 1 ∧ q u = -1 ∧ q w = κ ∧ q (u * w) = κ) ∧
      Simple ψ ∧ twistScalar ℂ θ ψ = -1 := by
  refine ⟨fun h => ⟨h.exists_isPreMetricGroupCategory, ?_⟩, ?_⟩
  · obtain ⟨-, G, _, x, u, w, hx, -, -, -, -, ⟨e⟩, -, -, hxu, -, -⟩ := h
    have := hx.1 u
    exact ⟨Simple.of_iso e.symm, (twistScalar_eq_of_iso ℂ θ e).symm.trans hxu⟩
  rintro ⟨⟨G, _, q, u, w, hC, hcard, hG, hu, hw, h1, hqu, hqw, hquw⟩, hψ, hψt⟩
  have hF : IsFusion ℂ C := hC.1.1
  obtain ⟨X, hs, hX, hm, hβ, hθ⟩ := hC.2.2
  have hx : IsGroupOfSimples X :=
    ⟨hs, hX, hm, hC.2.1, Nat.finite_of_card_ne_zero (by rw [hcard]; norm_num)⟩
  have hneg (a : ℂˣ) : a ≠ a * -1 := fun h => by
    have h := congrArg Units.val h
    simp [eq_neg_iff_add_eq_zero, ← two_mul] at h
  have hrad (g : G) (hg : ∀ h, q (g * h) = q g * q h) : g = 1 := by
    rcases hG g with h | h | h | h
    · exact h
    · have := hg w
      rw [h, hquw, hqu, hqw, mul_comm] at this
      exact (hneg κ this).elim
    · have := hg u
      rw [h, mul_comm w u, hquw, hqu, hqw] at this
      exact (hneg κ this).elim
    · have := hg u
      rw [h, mul_right_comm, ← sq, hu, one_mul, hquw, hqu, hqw] at this
      exact (hneg κ this).elim
  have hmod : IsModular ℂ θ := DefectTQFT.Walls.isModular_of_hasTrivialMugerCenter hC.1.2
    ((hx.hasTrivialMugerCenter_iff_radical hβ).2 hrad)
  have hd (g : G) : ribbonScalarDim ℂ θ (X g) = 1 :=
    have := hs g
    have := IsFusion.simple_unit ℂ C
    (congrArg (endScalar ℂ) (Checks.PointedModular.ribbonDim_eq_id hC.1 (hβ g) (hθ g))).trans
      (endScalar_id ℂ (id_nonzero _))
  have ht (g : G) : twistScalar ℂ θ (X g) = q g :=
    have := hs g
    (congrArg (endScalar ℂ) (hθ g)).trans (endScalar_smul_id ℂ (id_nonzero (X g)) _)
  obtain ⟨g, ⟨e⟩, -⟩ := hX ψ hψ
  have hg : q g = -1 := Units.ext (by
    rw [← ht, ← twistScalar_eq_of_iso ℂ θ e, hψt, Units.val_neg, Units.val_one])
  have hκ (h : κ = -1) : ¬κ ^ 4 = -1 := fun h4 =>
    hneg 1 (by rw [one_mul, ← h4, h, Even.neg_one_pow (by decide)])
  have main (u w : G) (hG : ∀ g, g = 1 ∨ g = u ∨ g = w ∨ g = u * w) (hu : u ^ 2 = 1)
      (hw : w ^ 2 = if κ ^ 4 = -1 then u else 1) (hqu : q u = -1) (hqw : q w = κ)
      (hquw : q (u * w) = κ) (i : X u ≅ ψ) : IsPointedCategory (κ : ℂ) θ ψ :=
    ⟨hmod, G, inferInstance, X, u, w, hx, hcard, hG, hu, by
      rw [hw]
      congr 1
      rw [← Units.val_inj]
      simp, ⟨i⟩, hd, by simp [ht, h1], by simp [ht, hqu], by rw [ht, hqw], by rw [ht, hquw]⟩
  rcases hG g with h | h | h | h
  · exact (hneg 1 (by rw [one_mul, ← hg, h, h1])).elim
  · exact main u w hG hu hw hqu hqw hquw (eqToIso (by rw [h]) ≪≫ e.symm)
  · have hk : κ = -1 := by rw [← hqw, ← h, hg]
    rw [if_neg (hκ hk)] at hw
    exact main w u (fun g => by rw [mul_comm w u]; have := hG g; tauto) hw
      (by rw [hu, if_neg (hκ hk)]) (by rw [hqw, hk]) (by rw [hqu, hk]) (by rw [mul_comm, hquw])
      (eqToIso (by rw [h]) ≪≫ e.symm)
  · have hk : κ = -1 := by rw [← hquw, ← h, hg]
    rw [if_neg (hκ hk)] at hw
    have huwu : u * w * u = w := by rw [mul_right_comm, ← sq, hu, one_mul]
    exact main (u * w) u (fun g => by rw [huwu]; have := hG g; tauto)
      (by rw [mul_pow, hu, hw, one_mul]) (by rw [hu, if_neg (hκ hk)]) (by rw [hquw, hk])
      (by rw [hqu, hk]) (by rw [huwu, hqw]) (eqToIso (by rw [h]) ≪≫ e.symm)

end StandardForms.SixteenFold
