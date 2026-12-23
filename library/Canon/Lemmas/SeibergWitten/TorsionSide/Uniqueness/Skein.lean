import Canon.Lemmas.SeibergWitten.TorsionSide.Uniqueness.Induction

/-!
# The skein relation of one valuation

The crossing identity, applied to a valuation and to the zero valuation, is a relation between
the series of a single valuation on the two sides of a crossing and on the smoothing.  When the
auxiliary knot has class `k ≠ 0` in the three fillings and the band piece contributes a signed
translate of `t - 1`, the factor `t ^ k - 1` cancels and the relation is Conway's skein relation,
with the signs and translations that the fillings and the gluing prescribe.

* `SeibergWitten.TorsionSide.Valuation.Crossing.skein`: the relation.
-/

open GroupRing AddMonoidAlgebra

namespace GroupRing

/-- The push-forward along addition of the product with a polynomial is its action. -/
theorem mapSeries_add_prodSeries_coeff {G R : Type*} [AddCommGroup G] [CommRing R]
    (b : AddMonoidAlgebra R G) (f : G → R) :
    mapSeries (fun p : G × G => p.1 + p.2) (prodSeries f ⇑b.coeff) = seriesAction b f := by
  classical
  have key : ∀ n, seriesAction b f n = b.coeff.sum fun m r => r * f (n - m) := fun n => by
    induction b using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [map_add, LinearMap.add_apply, Pi.add_apply, hx, hy, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _]
    | single a r => simp [seriesAction_single, AddMonoidAlgebra.coeff_single]
  funext n
  rw [key, mapSeries_eq_sum
    (b.coeff.support.image fun m => (n - m, m)) ?_ ?_, Finset.sum_image ?_, Finsupp.sum]
  · exact Finset.sum_congr rfl fun m _ => mul_comm _ _
  · intro m _ m' _ he
    exact (Prod.mk.inj he).2
  · rintro ⟨a, m⟩ hne he
    refine Finset.mem_image.2 ⟨m, Finsupp.mem_support_iff.2 fun h0 => hne ?_, ?_⟩
    · simp [h0]
    · rw [← show a + m = n from he, add_sub_cancel_right]
  · intro p hp
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hp
    exact sub_add_cancel n m

end GroupRing

namespace SeibergWitten.TorsionSide.Valuation

universe u v w

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- The valuation all of whose series are zero. -/
instance : Zero (Valuation 𝒯) where
  zero :=
    { series := fun _ _ => 0
      isFiniteBelow := fun _ => isFiniteBelow_zero _
      series_eq := fun _ => rfl
      mapSeries_fillIncl := fun f _ _ => by rw [mapSeries_zero, map_zero]
      series_glue := @fun E₁ E₂ _ f α _ _ => by
        have h : prodSeries (0 : 𝒯.H E₁ → ℤ) (0 : 𝒯.H E₂ → ℤ) = 0 := by ext; simp
        rw [h, mapSeries_zero, map_zero] }

@[simp]
theorem series_zero (E : 𝒯.Piece) (α : 𝒯.H E →+ ℤ) : (0 : Valuation 𝒯).series E α = 0 :=
  rfl

variable (J : Valuation 𝒯)

/-- The series of a piece read through a class, as a series on `ℤ`. -/
noncomputable def valueAlong (E : 𝒯.Piece) (φ : 𝒯.H E →+ ℤ) : ℤ → ℤ :=
  mapSeries φ (J.series E φ)

theorem isFiniteBelow_valueAlong {E : 𝒯.Piece} {φ : 𝒯.H E →+ ℤ} (h : 𝒯.IsAdmissible E φ) :
    IsFiniteBelow (AddMonoidHom.id ℤ) (J.valueAlong E φ) :=
  isFiniteBelow_mapSeries (ψ := AddMonoidHom.id ℤ) (π := φ) (by simpa using h)

variable {J}

theorem valueAlong_of_fill {E M : 𝒯.Piece} (f : 𝒯.Filling E M) {c : 𝒯.H M →+ ℤ}
    {φ : 𝒯.H E →+ ℤ} (hc : c.comp (𝒯.fillIncl f) = φ) (h : 𝒯.IsAdmissible E φ) :
    J.valueAlong E φ =
      seriesAction (single (c (𝒯.fillShift f)) (𝒯.fillSign f : ℤ) *
          (single (c (𝒯.core f)) 1 - 1))
        (J.valueAlong M c) := by
  subst hc
  simpa [valueAlong] using
    mapSeries_comp_fillIncl (J := J) (ψ := AddMonoidHom.id ℤ) f c (by simpa using h)

/-- Gluing a piece whose value is a polynomial multiplies the value by it. -/
theorem valueAlong_of_glue {E₁ E₂ M : 𝒯.Piece} (f : 𝒯.Gluing E₁ E₂ M) (c : 𝒯.H M →+ ℤ)
    (h₁ : 𝒯.IsAdmissible E₁ (c.comp (𝒯.incl₁ f))) (h₂ : 𝒯.IsAdmissible E₂ (c.comp (𝒯.incl₂ f)))
    {b : AddMonoidAlgebra ℤ ℤ} (hb : J.valueAlong E₂ (c.comp (𝒯.incl₂ f)) = ⇑b.coeff) :
    J.valueAlong M c =
      seriesAction (single (c (𝒯.glueShift f)) (𝒯.glueSign f : ℤ) * b)
        (J.valueAlong E₁ (c.comp (𝒯.incl₁ f))) := by
  classical
  have h := mapSeries_series_glue (J := J) (ψ := AddMonoidHom.id ℤ) f c (by simpa using h₁)
    (by simpa using h₂)
  simp only [AddMonoidHom.id_comp] at h
  unfold valueAlong at hb ⊢
  rw [h, hb, map_mul, Module.End.mul_apply]
  congr 1
  exact mapSeries_add_prodSeries_coeff b _

theorem defect_zero {Z : 𝒯.Piece} {π : 𝒯.H Z →+ ℤ × (ℤ × ℤ)} {slope : ℤ × ℤ →+ ℤ}
    (S : SlopeFilling Z π slope) : S.defect J 0 = J.valueAlong S.piece S.meridianHom := by
  simp [SlopeFilling.defect, valueAlong, mapSeries_zero]

namespace Crossing

variable {D : Type*} {piece : D → 𝒯.Piece} {cls : ∀ d, 𝒯.H (piece d) →+ ℤ} {d d' d₀ : D}
  (C : Crossing piece cls d d' d₀)

/-- The sign of the old side in the skein relation. -/
def oldSign : ℤˣ :=
  C.meridional.fillingSign * 𝒯.fillSign C.fillOld

/-- The translation of the old side in the skein relation. -/
def oldShift : ℤ :=
  C.meridional.fillingShift + cls d (𝒯.fillShift C.fillOld)

/-- The sign of the new side in the skein relation. -/
def newSign : ℤˣ :=
  C.twisted.fillingSign * 𝒯.fillSign C.fillNew

/-- The translation of the new side in the skein relation. -/
def newShift : ℤ :=
  C.twisted.fillingShift + cls d' (𝒯.fillShift C.fillNew)

/-- The sign of the smoothing in the skein relation, before that of the band. -/
def smoothSign : ℤˣ :=
  C.longitudinal.fillingSign * 𝒯.fillSign C.fillSmooth * 𝒯.glueSign C.gluing

/-- The translation of the smoothing in the skein relation, before that of the band. -/
def smoothShift : ℤ :=
  C.longitudinal.fillingShift + C.summedCls (𝒯.fillShift C.fillSmooth) +
    C.summedCls (𝒯.glueShift C.gluing)

/-- **The skein relation**: if the auxiliary knot has class `k ≠ 0` in the three fillings and
the value of the band piece is `± t ^ b (t - 1)`, the values at the two sides of the crossing
differ by `q (t - 1)` times that at the smoothing, up to the prescribed units. -/
theorem skein {k : ℤ} (hk : k ≠ 0) (hold : cls d (𝒯.core C.fillOld) = k)
    (hnew : cls d' (𝒯.core C.fillNew) = k) (hsmooth : C.summedCls (𝒯.core C.fillSmooth) = k)
    {b : ℤ} {ε : ℤˣ}
    (hband : J.valueAlong C.band (C.summedCls.comp (𝒯.incl₂ C.gluing)) =
      ⇑(single b (ε : ℤ) * (single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff) :
    seriesAction (single C.newShift (C.newSign : ℤ)) (J.valueAlong (piece d') (cls d')) =
      seriesAction (single C.oldShift (C.oldSign : ℤ)) (J.valueAlong (piece d) (cls d)) -
        C.q • seriesAction
          (single (C.smoothShift + b) ((C.smoothSign * ε : ℤˣ) : ℤ) * (single 1 1 - 1))
          (J.valueAlong (piece d₀) (cls d₀)) := by
  have hadm : ∀ {slope : ℤ × ℤ →+ ℤ} (S : SlopeFilling C.Z C.proj slope),
      𝒯.IsAdmissible S.piece S.meridianHom := fun S => by
    have h : S.meridianHom = (sliceLevel 1 (0 : ℤ →+ ℤ)).comp S.proj := by
      refine AddMonoidHom.ext fun x => ?_
      simp [SlopeFilling.meridianHom]
    rw [h]
    exact S.isAdmissible 1 0 (by simp)
  have hM : ∀ {E M : 𝒯.Piece} (f : 𝒯.Filling E M) {c : 𝒯.H M →+ ℤ} {φ : 𝒯.H E →+ ℤ},
      c.comp (𝒯.fillIncl f) = φ → 𝒯.IsAdmissible E φ → 𝒯.IsAdmissible M c :=
    fun f c φ hc h => ((𝒯.isAdmissible_fill f c).1 (hc ▸ h)).1
  have hJ := isFiniteBelow_valueAlong J (hM C.fillOld C.cls_fillOld (hadm _))
  have hJ' := isFiniteBelow_valueAlong J (hM C.fillNew C.cls_fillNew (hadm _))
  have hJ₀ := isFiniteBelow_valueAlong J C.isAdmissible_smoothed
  have hq₀ := valueAlong_of_fill (J := J) C.fillOld C.cls_fillOld (hadm _)
  have hq₁ := valueAlong_of_fill (J := J) C.fillNew C.cls_fillNew (hadm _)
  have hq₂ := valueAlong_of_fill (J := J) C.fillSmooth C.cls_fillSmooth (hadm _)
  rw [valueAlong_of_glue C.gluing C.summedCls (C.cls_gluing ▸ C.isAdmissible_smoothed)
    C.isAdmissible_band hband, C.cls_gluing, ← Module.End.mul_apply, ← map_mul] at hq₂
  rw [hold] at hq₀
  rw [hnew] at hq₁
  rw [hsmooth] at hq₂
  refine sub_eq_zero.1 (eq_zero_of_seriesAction_single_sub_one (φ := AddMonoidHom.id ℤ) (g := k)
    (by simpa using hk) (IsFiniteBelow.sub (hJ'.seriesAction _) (IsFiniteBelow.sub
      (hJ.seriesAction _) ?_)) ?_)
  · rw [← LinearMap.smul_apply, ← map_zsmul]
    exact hJ₀.seriesAction _
  rw [map_sub (seriesAction _), map_sub (seriesAction _), map_zsmul (seriesAction _)]
  simp only [← Module.End.mul_apply, ← map_mul]
  have key : seriesAction (single C.twisted.fillingShift (C.twisted.fillingSign : ℤ))
      (C.twisted.defect J 0) =
      seriesAction (single C.meridional.fillingShift (C.meridional.fillingSign : ℤ))
          (C.meridional.defect J 0) -
        C.q • seriesAction (single C.longitudinal.fillingShift (C.longitudinal.fillingSign : ℤ))
          (C.longitudinal.defect J 0) := by
    funext n
    simp only [Pi.sub_apply, Pi.smul_apply, seriesAction_single, smul_eq_mul]
    exact defect_eq_sub_mul C.nearlyAdmissible C.q C.meridional C.twisted C.longitudinal n
  rw [defect_zero, defect_zero, defect_zero, hq₀, hq₁, hq₂] at key
  simp only [← Module.End.mul_apply, ← map_mul] at key
  have e : ∀ (a b : ℤ) (r s : ℤˣ), (single (a + b) ((r * s : ℤˣ) : ℤ) : AddMonoidAlgebra ℤ ℤ) =
      single a (r : ℤ) * single b (s : ℤ) := fun a b r s => by
    rw [single_mul_single, Units.val_mul]
  simp only [oldShift, oldSign, newShift, newSign, smoothShift, smoothSign, e]
  have p₂ : ∀ g a c : AddMonoidAlgebra ℤ ℤ, g * (a * c) = a * (c * g) := fun g a c => by ring
  have p₅ : ∀ g a c c' h h' : AddMonoidAlgebra ℤ ℤ,
      g * (a * c * c' * h * h') = a * (c * g * (c' * (h * h'))) := fun g a c c' h h' => by ring
  rw [p₅ (single k 1 - 1), p₂ (single k 1 - 1), p₂ (single k 1 - 1)]
  exact sub_eq_zero.2 key

end Crossing

end SeibergWitten.TorsionSide.Valuation
