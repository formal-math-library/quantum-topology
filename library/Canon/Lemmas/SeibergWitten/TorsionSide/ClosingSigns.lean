import Canon.Lemmas.Braid.TwistGrid
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidSigns
import Canon.Lemmas.SeibergWitten.TorsionSide.Centre

/-!
# The normalisation by closings

A closing of a piece fills all its tori; its sign compares the homology orientation of the piece
with the canonical one of the closed manifold.  So the signs of fillings are cocycles, and two
closings which differ by twists along discs have one sign.  These two rules make the sign of the
exterior of a closed braid, the sign of its meridional closing, coherent on the two sides of
every crossing.  When the values extend to grids of twists at the other crossings, the sign of a
smoothing is a function of the permutations, as `BraidCrossings` asks.

## Main definitions

* `SeibergWitten.TorsionSide.ClosingSigns`: closings and their rules.
* `SeibergWitten.TorsionSide.ClosedCrossing`: a crossing with the closing of its summed piece.
* `SeibergWitten.TorsionSide.BraidClosings`: closed braids with meridional closings.

## Main results

* `SeibergWitten.TorsionSide.ClosedCrossing.value_sub`: the skein relation of signed values.
* `SeibergWitten.TorsionSide.BraidClosings.toBraidCrossings`: the normalisation by closings.
-/

open GroupRing Braid Braid.BraidGroup

noncomputable section

namespace SeibergWitten.TorsionSide

universe u v w t

attribute [local instance] TorusSystem.addCommGroupH

variable {𝒯 : TorusSystem.{u, v, w}}

/-- Closings of pieces with the signs of their homology orientations. -/
structure ClosingSigns (𝒯 : TorusSystem.{u, v, w}) where
  /-- The closings of a piece, with orientations of the cores. -/
  Closing : 𝒯.Piece → Type t
  /-- The sign of a closing. -/
  sign : ∀ {E}, Closing E → ℤˣ
  /-- A filling followed by a closing. -/
  comp : ∀ {E M}, 𝒯.Filling E M → Closing M → Closing E
  sign_comp : ∀ {E M} (f : 𝒯.Filling E M) (κ : Closing M),
    sign (comp f κ) = 𝒯.fillSign f * sign κ
  /-- Two closings differ by twists along discs, which carry cores to cores with orientations. -/
  IsTwist : ∀ {E}, Closing E → Closing E → Prop
  sign_eq_of_isTwist : ∀ {E} {κ κ' : Closing E}, IsTwist κ κ' → sign κ = sign κ'

/-- A signed centred value, the sign moved to the centre. -/
theorem Centring.single_zero_mul_value (Θ : Centring 𝒯) (J : Valuation 𝒯) (E : 𝒯.Piece)
    (c : 𝒯.H E →+ ℤ) (s : ℤ) :
    HahnSeries.single 0 s * Θ.value J E c =
      HahnSeries.single (Θ.centre E c) s * doubledSeries (J.valueAlong E c) := by
  rw [Centring.value, ← mul_assoc, HahnSeries.single_mul_single, zero_add, mul_one]

/-- A crossing with meridional closings of its three pieces and of the summed piece, coherent
orientations, and a band of value `± t ^ b (t - 1)` centred as `± (T - T⁻¹)`. -/
structure ClosedCrossing (Γ : ClosingSigns.{u, v, w, t} 𝒯) (Θ : Centring 𝒯) (J : Valuation 𝒯)
    {D : Type*} {piece : D → 𝒯.Piece} (cls : ∀ d, 𝒯.H (piece d) →+ ℤ)
    (closing : ∀ d, Γ.Closing (piece d)) (d d' d₀ : D) extends
    Valuation.Crossing piece cls d d' d₀ where
  /-- The class of the auxiliary knot. -/
  k : ℤ
  k_ne_zero : k ≠ 0
  core_old : cls d (𝒯.core fillOld) = k
  core_new : cls d' (𝒯.core fillNew) = k
  core_smooth : summedCls (𝒯.core fillSmooth) = k
  /-- The translation of the band. -/
  b : ℤ
  /-- The sign of the band. -/
  ε : ℤˣ
  band_value : J.valueAlong band (summedCls.comp (𝒯.incl₂ gluing)) =
    ⇑(AddMonoidAlgebra.single b (ε : ℤ) *
      (AddMonoidAlgebra.single 1 1 - 1) : AddMonoidAlgebra ℤ ℤ).coeff
  band_centre : Θ.centre band (summedCls.comp (𝒯.incl₂ gluing)) + 2 * b = -1
  /-- The direction of the twist. -/
  u : ℤˣ
  q_eq : q = u
  /-- The closing of the summed piece. -/
  closingSummed : Γ.Closing summed
  coreSign_twisted : twisted.coreSign = meridional.coreSign
  isTwist : Γ.IsTwist (Γ.comp meridional.filling (Γ.comp fillOld (closing d)))
    (Γ.comp twisted.filling (Γ.comp fillNew (closing d')))

namespace ClosedCrossing

variable {Γ : ClosingSigns.{u, v, w, t} 𝒯} {Θ : Centring 𝒯} {J : Valuation 𝒯} {D : Type*}
  {piece : D → 𝒯.Piece} {cls : ∀ d, 𝒯.H (piece d) →+ ℤ} {closing : ∀ d, Γ.Closing (piece d)}
  {d d' d₀ : D} (C : ClosedCrossing Γ Θ J cls closing d d' d₀)

/-- **The two sides of a crossing are coherent.** -/
theorem newSign_mul_sign :
    C.newSign * Γ.sign (closing d') = C.oldSign * Γ.sign (closing d) := by
  have h := Γ.sign_eq_of_isTwist C.isTwist
  simp only [Γ.sign_comp] at h
  simp only [Valuation.Crossing.newSign, Valuation.Crossing.oldSign,
    Valuation.SlopeFilling.fillingSign, C.coreSign_twisted]
  have key : ∀ a c o s : ℤˣ, a * c * o * s = c * (a * (o * s)) := fun a c o s => by ac_rfl
  rw [key, key, h]

/-- The sign of the smoothing against the sides. -/
def smoothingSign : ℤˣ :=
  C.u * (C.smoothSign * C.ε * Γ.sign (closing d₀)) * (C.oldSign * Γ.sign (closing d))

/-- **The signed centred values satisfy the skein relation at a crossing**, up to the sign of the
smoothing. -/
theorem value_sub (hadm : ∀ x, 𝒯.IsAdmissible (piece x) (cls x)) :
    HahnSeries.single 0 (Γ.sign (closing d) : ℤ) * Θ.value J (piece d) (cls d) -
        HahnSeries.single 0 (Γ.sign (closing d') : ℤ) * Θ.value J (piece d') (cls d') =
      HahnSeries.single 0 (C.smoothingSign : ℤ) *
        (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) *
          (HahnSeries.single 0 (Γ.sign (closing d₀) : ℤ) * Θ.value J (piece d₀) (cls d₀)) := by
  have hs₀ : C.q * ((C.smoothSign * C.ε * Γ.sign (closing d₀) : ℤˣ) : ℤ) =
      (C.smoothingSign * (C.oldSign * Γ.sign (closing d)) : ℤˣ) := by
    rw [C.q_eq, ← Units.val_mul, smoothingSign, mul_assoc _ (C.oldSign * _) (C.oldSign * _),
      Int.units_mul_self, mul_one]
  rw [Θ.single_zero_mul_value J, Θ.single_zero_mul_value J, Θ.single_zero_mul_value J]
  exact C.toCrossing.skein_normalized hadm
    (c := Θ.centre _ _) (c' := Θ.centre _ _) (c₀ := Θ.centre _ _) C.k_ne_zero C.core_old
    C.core_new C.core_smooth C.band_value C.newSign_mul_sign hs₀
    (by rw [Θ.centre_new _ C.core_new, Θ.centre_old _ C.core_old])
    (by rw [Θ.centre_smooth _ C.core_smooth C.band_centre, Θ.centre_old _ C.core_old])

end ClosedCrossing

/-- The exteriors of closed braids with meridional closings: a braid has a family of closures,
among them a chosen one; the normalisation is a Markov invariant on all of them, at each crossing
there are closures of the three braids with data, and around it the values extend to twists at the
other crossings. -/
structure BraidClosings (Γ : ClosingSigns.{u, v, w, t} 𝒯) (Θ : Centring 𝒯) (J : Valuation 𝒯) where
  /-- The closures of a braid. -/
  Closure : (Σ n, BraidGroup n) → Type
  /-- A chosen closure. -/
  closure : ∀ x, Closure x
  /-- The exterior of a closure. -/
  exterior : (Σ x, Closure x) → 𝒯.Piece
  /-- The class which is one on every meridian. -/
  exteriorCls : ∀ d, 𝒯.H (exterior d) →+ ℤ
  isAdmissible_exterior : ∀ d, 𝒯.IsAdmissible (exterior d) (exteriorCls d)
  /-- The meridional closing. -/
  closing : ∀ d, Γ.Closing (exterior d)
  markov : ∀ d d', MarkovEquiv d.1 d'.1 →
    HahnSeries.single 0 (Γ.sign (closing d) : ℤ) * Θ.value J (exterior d) (exteriorCls d) =
      HahnSeries.single 0 (Γ.sign (closing d') : ℤ) * Θ.value J (exterior d') (exteriorCls d')
  /-- The closures used at a crossing, for its two sides and its smoothing. -/
  crossingClosures : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
    Closure ⟨n, α * σ i * γ⟩ × Closure ⟨n, α * (σ i)⁻¹ * γ⟩ × Closure ⟨n, α * γ⟩
  /-- The data of a crossing. -/
  crossing : ∀ (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)),
    ClosedCrossing Γ Θ J exteriorCls closing ⟨_, (crossingClosures n α γ i).1⟩
      ⟨_, (crossingClosures n α γ i).2.1⟩ ⟨_, (crossingClosures n α γ i).2.2⟩
  /-- The signed values around each crossing extend to grids of twists. -/
  twistGrid : ∀ (n : ℕ) (i : Fin (n - 1)),
    HasTwistGrid (HahnSeries.single 1 1 - HahnSeries.single (-1) 1)
      (fun β : BraidGroup n => HahnSeries.single 0 (Γ.sign (closing ⟨⟨n, β⟩, closure ⟨n, β⟩⟩) : ℤ) *
        Θ.value J (exterior ⟨⟨n, β⟩, closure ⟨n, β⟩⟩) (exteriorCls ⟨⟨n, β⟩, closure ⟨n, β⟩⟩)) i

namespace BraidClosings

variable {Γ : ClosingSigns.{u, v, w, t} 𝒯} {Θ : Centring 𝒯} {J : Valuation 𝒯}
  (B : BraidClosings Γ Θ J)

/-- The exterior of the chosen closure. -/
def piece (x : Σ n, BraidGroup n) : 𝒯.Piece :=
  B.exterior ⟨x, B.closure x⟩

/-- The class of the chosen closure which is one on every meridian. -/
def cls (x : Σ n, BraidGroup n) : 𝒯.H (B.piece x) →+ ℤ :=
  B.exteriorCls ⟨x, B.closure x⟩

/-- It is admissible. -/
theorem isAdmissible (x : Σ n, BraidGroup n) : 𝒯.IsAdmissible (B.piece x) (B.cls x) :=
  B.isAdmissible_exterior _

/-- The signed value of the chosen closure. -/
def closureValue (x : Σ n, BraidGroup n) : LaurentSeries ℤ :=
  HahnSeries.single 0 (Γ.sign (B.closing ⟨x, B.closure x⟩) : ℤ) *
    Θ.value J (B.exterior ⟨x, B.closure x⟩) (B.exteriorCls ⟨x, B.closure x⟩)

/-- **The skein relation at each crossing**, up to the sign of its smoothing. -/
theorem closureValue_skein (n : ℕ) (α γ : BraidGroup n) (i : Fin (n - 1)) :
    B.closureValue ⟨n, α * σ i * γ⟩ - B.closureValue ⟨n, α * (σ i)⁻¹ * γ⟩ =
      HahnSeries.single 0 ((B.crossing n α γ i).smoothingSign : ℤ) *
        (HahnSeries.single 1 1 - HahnSeries.single (-1) 1) * B.closureValue ⟨n, α * γ⟩ := by
  have h := (B.crossing n α γ i).value_sub B.isAdmissible_exterior
  have e : ∀ {x : Σ n, BraidGroup n} (c : B.Closure x),
      HahnSeries.single 0 (Γ.sign (B.closing ⟨x, c⟩) : ℤ) *
          Θ.value J (B.exterior ⟨x, c⟩) (B.exteriorCls ⟨x, c⟩) = B.closureValue x :=
    fun {x} c => B.markov ⟨x, c⟩ ⟨x, B.closure x⟩ (Relation.EqvGen.refl _)
  rwa [e, e, e] at h

open Classical in
/-- The sign of the smoothings with given permutations whose values are not zero. -/
def permSign (n : ℕ) (a : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (c : Equiv.Perm (Fin n)) : ℤˣ :=
  if h : ∃ x : BraidGroup n × BraidGroup n,
      toPerm n x.1 = a ∧ toPerm n x.2 = c ∧ B.closureValue ⟨n, x.1 * x.2⟩ ≠ 0 then
    (B.crossing n h.choose.1 h.choose.2 i).smoothingSign
  else 1

/-- **The sign of a smoothing depends only on the permutations** where its value is not zero. -/
theorem smoothingSign_eq_permSign {n : ℕ} {α γ : BraidGroup n} (i : Fin (n - 1))
    (hne : B.closureValue ⟨n, α * γ⟩ ≠ 0) :
    (B.crossing n α γ i).smoothingSign = B.permSign n (toPerm n α) i (toPerm n γ) := by
  have h : ∃ x : BraidGroup n × BraidGroup n, toPerm n x.1 = toPerm n α ∧
      toPerm n x.2 = toPerm n γ ∧ B.closureValue ⟨n, x.1 * x.2⟩ ≠ 0 := ⟨(α, γ), rfl, rfl, hne⟩
  rw [permSign, dif_pos h]
  have : CharZero (LaurentSeries ℤ) := charZero_of_inj_zero fun m hm => by
    simpa [← HahnSeries.single_zero_natCast] using
      congrArg (fun s : LaurentSeries ℤ => s.coeff 0) hm
  exact sign_eq_of_twistGrid (value := fun β => B.closureValue ⟨n, β⟩)
    (s := fun α γ => (B.crossing n α γ i).smoothingSign)
    (fun e => by simpa using congrArg (fun s : LaurentSeries ℤ => s.coeff 1) e)
    (fun α γ => by
      rw [← HahnSeries.single_zero_intCast, Int.cast_id]
      exact B.closureValue_skein n α γ i)
    (B.twistGrid n i) h.choose_spec.1.symm h.choose_spec.2.1.symm hne h.choose_spec.2.2

/-- **The normalisation by closings** is coherent up to signs of smoothings which depend only on
the permutations. -/
def toBraidCrossings : BraidCrossings J where
  piece := B.piece
  cls := B.cls
  isAdmissible := B.isAdmissible
  sign x := Γ.sign (B.closing ⟨x, B.closure x⟩)
  centre x := Θ.centre (B.piece x) (B.cls x)
  smoothingSign := B.permSign
  markov x y h := by
    have e := B.markov ⟨x, B.closure x⟩ ⟨y, B.closure y⟩ h
    rwa [Θ.single_zero_mul_value J, Θ.single_zero_mul_value J] at e
  skein n α γ i := by
    have h := B.closureValue_skein n α γ i
    rcases eq_or_ne (B.closureValue ⟨n, α * γ⟩) 0 with h0 | h0
    · rw [h0, mul_zero] at h
      simp only [closureValue, Θ.single_zero_mul_value J] at h h0
      exact h.trans ((congrArg (_ * ·) h0).trans (mul_zero _)).symm
    · rw [B.smoothingSign_eq_permSign i h0] at h
      simp only [closureValue, Θ.single_zero_mul_value J] at h
      exact h

end BraidClosings

end SeibergWitten.TorsionSide
