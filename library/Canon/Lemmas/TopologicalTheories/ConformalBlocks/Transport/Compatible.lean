/-
Flat families at different frames which fit together.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Transport.FlatFamily

/-!
# Compatible flat families

Flat families at two frames without common further points are compatible when they are the
restrictions of one flat family at their union.  Through a frame off two others a flat family at
the one determines one at the other, whichever frame is taken between them, and the families so
determined at all frames are restrictions of one another.

## Main definitions

* `FarTopology.ConformalBlocks.AreCompatible`: compatible families.
* `FarTopology.ConformalBlocks.IsCarried`: families joined through a third frame.

## Main results

* `FarTopology.ConformalBlocks.AreCompatible.trans`: compatibility is transitive.
* `FarTopology.ConformalBlocks.exists_isCarried` and `FarTopology.ConformalBlocks.IsCarried.eq`:
  a family is carried to one and only one family at every frame.
* `FarTopology.ConformalBlocks.IsCarried.isRestriction`: the carried families restrict.
-/

open BordismB CFT Set Function
open scoped Manifold ContDiff

noncomputable section

namespace FarTopology.ConformalBlocks

open PointedCurve (Frame IsBasedAt IsSubframe)

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S : MarkedSurface} {l : S.points → Weight N K}
  {m m' m'' n : ℕ} {F₁ : Frame S m} {F₂ : Frame S m'} {F₃ : Frame S m''}
  {ψ₁ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)}
  {ψ₂ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}
  {ψ₃ : PointedCurve S m'' → Module.Dual ℂ (StateSpace hN l m'')}

/-- Flat families at two frames are **compatible** when they are restrictions of one flat family
at a union of the frames. -/
def AreCompatible (F₁ : Frame S m) (ψ₁ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m))
    (F₂ : Frame S m') (ψ₂ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')) : Prop :=
  ∃ (U : Frame S (m + m'))
    (Θ : PointedCurve S (m + m') → Module.Dual ℂ (StateSpace hN l (m + m'))),
    IsSubframe (Fin.castAddEmb m') F₁ U ∧ IsSubframe (Fin.natAddEmb m) F₂ U ∧
      IsFlatFamily U Θ ∧ IsRestriction (Fin.castAddEmb m') U ψ₁ Θ ∧
        IsRestriction (Fin.natAddEmb m) U ψ₂ Θ

/-- Frames with a union have no common further point. -/
theorem AreCompatible.point_ne (h : AreCompatible F₁ ψ₁ F₂ ψ₂) (a : Fin m) (b : Fin m') :
    F₁.point (Sum.inr a) ≠ F₂.point (Sum.inr b) := by
  obtain ⟨U, -, h₁, h₂, -⟩ := h
  rw [← (h₁ a).1, ← (h₂ b).1]
  intro hab
  have h' : (Fin.castAdd m' a).val = (Fin.natAdd m b).val :=
    congrArg Fin.val (Sum.inr.inj (U.point.injective hab))
  simp only [Fin.val_castAdd, Fin.val_natAdd] at h'
  exact a.2.not_ge ((Nat.le_add_right _ _).trans_eq h'.symm)

/-- Restriction only depends on the values of the family at the based curves. -/
theorem IsRestriction.congr_left {j : Fin m ↪ Fin m'}
    {ψ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)}
    (h : IsRestriction j F₂ ψ₁ ψ₂) (hj : IsSubframe j F₁ F₂)
    (he : ∀ b, b.IsBasedAt F₁ → ψ₁ b = ψ b) : IsRestriction j F₂ ψ ψ₂ := fun b e hb hbe =>
  he b (hj.isBasedAt hb hbe) ▸ h b e hb hbe

/-- Compatibility only depends on the values at the based curves. -/
theorem AreCompatible.congr_right (h : AreCompatible F₁ ψ₁ F₂ ψ₂)
    {ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}
    (he : ∀ b, b.IsBasedAt F₂ → ψ₂ b = ψ b) : AreCompatible F₁ ψ₁ F₂ ψ := by
  obtain ⟨U, Θ, h₁, h₂, hΘ, r₁, r₂⟩ := h
  exact ⟨U, Θ, h₁, h₂, hΘ, r₁, r₂.congr_left h₂ he⟩

/-- Restrictions of one flat family at frames without common further points are compatible. -/
theorem AreCompatible.of_common (hP : HasParallelTransport hN l) {T : Frame S n}
    {Θ : PointedCurve S n → Module.Dual ℂ (StateSpace hN l n)} {j₁ : Fin m ↪ Fin n}
    {j₂ : Fin m' ↪ Fin n} (hne : ∀ a b, F₁.point (Sum.inr a) ≠ F₂.point (Sum.inr b))
    (h₁ : IsSubframe j₁ F₁ T) (h₂ : IsSubframe j₂ F₂ T) (hΘ : IsFlatFamily T Θ)
    (r₁ : IsRestriction j₁ T ψ₁ Θ) (r₂ : IsRestriction j₂ T ψ₂ Θ) :
    AreCompatible F₁ ψ₁ F₂ ψ₂ := by
  obtain ⟨U, u₁, u₂⟩ := PointedCurve.exists_union F₁ F₂ hne
  obtain ⟨J, hJ, e₁, e₂⟩ := u₁.exists_pair u₂ h₁ h₂
  obtain ⟨Ξ, hΞ, rΞ⟩ := hΘ.exists_restriction hP hJ
  exact ⟨U, Ξ, u₁, u₂, hΞ, (e₁.symm ▸ r₁).of_trans hJ hΞ rΞ, (e₂.symm ▸ r₂).of_trans hJ hΞ rΞ⟩

/-- Compatibility is symmetric. -/
theorem AreCompatible.symm (hP : HasParallelTransport hN l) (h : AreCompatible F₁ ψ₁ F₂ ψ₂) :
    AreCompatible F₂ ψ₂ F₁ ψ₁ := by
  have hne := h.point_ne
  obtain ⟨U, Θ, h₁, h₂, hΘ, r₁, r₂⟩ := h
  exact .of_common hP (fun a b => (hne b a).symm) h₂ h₁ hΘ r₂ r₁

/-- A flat family is compatible with one at every frame off its frame. -/
theorem AreCompatible.exists_right (hP : HasParallelTransport hN l)
    (hψ₁ : IsFlatFamily F₁ ψ₁) (hne : ∀ a b, F₁.point (Sum.inr a) ≠ F₂.point (Sum.inr b)) :
    ∃ ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m'),
      IsFlatFamily F₂ ψ ∧ AreCompatible F₁ ψ₁ F₂ ψ := by
  obtain ⟨U, h₁, h₂⟩ := PointedCurve.exists_union F₁ F₂ hne
  obtain ⟨Θ, hΘ, r₁⟩ := hψ₁.exists_lift hP h₁
  obtain ⟨ψ, hψ, r₂⟩ := hΘ.exists_restriction hP h₂
  exact ⟨ψ, hψ, U, Θ, h₁, h₂, hΘ, r₁, r₂⟩

/-- The compatible family is unique at the based curves. -/
theorem AreCompatible.eq_right (hP : HasParallelTransport hN l)
    {ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}
    (h : AreCompatible F₁ ψ₁ F₂ ψ₂) (h' : AreCompatible F₁ ψ₁ F₂ ψ) {b : PointedCurve S m'}
    (hb : b.IsBasedAt F₂) : ψ₂ b = ψ b := by
  obtain ⟨U, Θ, h₁, h₂, hΘ, r₁, r₂⟩ := h
  obtain ⟨U', Θ', h₁', h₂', hΘ', r₁', r₂'⟩ := h'
  obtain ⟨J, hJ, e₁, e₂⟩ := h₁'.exists_pair h₂' h₁ h₂
  obtain ⟨Ξ, hΞ, rΞ⟩ := hΘ.exists_restriction hP hJ
  have hl : IsRestriction _ U' ψ₁ Ξ := (e₁.symm ▸ r₁).of_trans hJ hΞ rΞ
  have hr : IsRestriction _ U' ψ₂ Ξ := (e₂.symm ▸ r₂).of_trans hJ hΞ rΞ
  exact (hr.congr_right fun e he => hl.eq_right h₁' hΞ hΘ' r₁' he).eq_left h₂' r₂' hb

/-- **Compatibility is transitive** through a common frame. -/
theorem AreCompatible.trans (hP : HasParallelTransport hN l) (h : AreCompatible F₁ ψ₁ F₂ ψ₂)
    (h' : AreCompatible F₁ ψ₁ F₃ ψ₃) (hne : ∀ a b, F₂.point (Sum.inr a) ≠ F₃.point (Sum.inr b)) :
    AreCompatible F₂ ψ₂ F₃ ψ₃ := by
  have hne' := h'.point_ne
  obtain ⟨U, Θ, h₁, h₂, hΘ, r₁, r₂⟩ := h
  obtain ⟨T, hU, h₃⟩ := PointedCurve.exists_union U F₃ fun k b => by
    induction k using Fin.addCases with
    | left a => exact (h₁ a).1.trans_ne (hne' a b)
    | right a => exact (h₂ a).1.trans_ne (hne a b)
  obtain ⟨Ξ, hΞ, rΞ⟩ := hΘ.exists_lift hP hU
  obtain ⟨ψ, -, r₃⟩ := hΞ.exists_restriction hP h₃
  have heq : ∀ b, b.IsBasedAt F₃ → ψ b = ψ₃ b := fun b hb =>
    (AreCompatible.of_common hP hne' (h₁.trans hU) h₃ hΞ (r₁.trans hU rΞ) r₃).eq_right hP h' hb
  exact .of_common hP hne (h₂.trans hU) h₃ hΞ (r₂.trans hU rΞ) (r₃.congr_left h₃ heq)

variable {F₀ : Frame S m} {ψ₀ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m)}
  {F : Frame S m'} {ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')}

/-- A family is **carried** from another when some flat family is compatible with both. -/
def IsCarried (F₀ : Frame S m) (ψ₀ : PointedCurve S m → Module.Dual ℂ (StateSpace hN l m))
    (F : Frame S m') (ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')) : Prop :=
  ∃ (n : ℕ) (F₁ : Frame S n) (ψ₁ : PointedCurve S n → Module.Dual ℂ (StateSpace hN l n)),
    IsFlatFamily F₁ ψ₁ ∧ AreCompatible F₁ ψ₁ F₀ ψ₀ ∧ AreCompatible F₁ ψ₁ F ψ

/-- The further points of finitely many frames can be avoided. -/
theorem exists_frame_disjoint (F₀ : Frame S m) (F : Frame S m') :
    ∃ (n : ℕ) (F₁ : Frame S n), ∀ k,
      F₁.point (Sum.inr k) ∉ range F₀.point ∪ range F.point :=
  PointedCurve.exists_frame_avoiding ((finite_range _).union (finite_range _))

/-- **A flat family is carried to every frame.** -/
theorem exists_isCarried (hP : HasParallelTransport hN l) (hψ₀ : IsFlatFamily F₀ ψ₀)
    (F : Frame S m') :
    ∃ ψ : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m'),
      IsFlatFamily F ψ ∧ IsCarried F₀ ψ₀ F ψ := by
  obtain ⟨n, F₁, hF₁⟩ := exists_frame_disjoint F₀ F
  obtain ⟨ψ₁, hψ₁, h₁⟩ := AreCompatible.exists_right hP hψ₀ (F₂ := F₁)
    fun a k h => hF₁ k (Or.inl ⟨_, h⟩)
  obtain ⟨ψ, hψ, h⟩ := AreCompatible.exists_right hP hψ₁ (F₂ := F)
    fun k a h => hF₁ k (Or.inr ⟨_, h.symm⟩)
  exact ⟨ψ, hψ, n, F₁, ψ₁, hψ₁, h₁.symm hP, h⟩

/-- **The carried family is unique** at the based curves. -/
theorem IsCarried.eq (hP : HasParallelTransport hN l)
    {ψ' : PointedCurve S m' → Module.Dual ℂ (StateSpace hN l m')} (h : IsCarried F₀ ψ₀ F ψ)
    (h' : IsCarried F₀ ψ₀ F ψ') {b : PointedCurve S m'} (hb : b.IsBasedAt F) : ψ b = ψ' b := by
  obtain ⟨n, F₁, ψ₁, hψ₁, h₀, h₁⟩ := h
  obtain ⟨n', F₁', ψ₁', -, h₀', h₁'⟩ := h'
  obtain ⟨n'', F₂', hF⟩ := PointedCurve.exists_frame_avoiding
    (((finite_range F₀.point).union (finite_range F.point)).union
      ((finite_range F₁.point).union (finite_range F₁'.point)))
  have e₀ : ∀ a k, F₀.point (Sum.inr a) ≠ F₂'.point (Sum.inr k) := fun a k h =>
    hF k (Or.inl (Or.inl ⟨_, h⟩))
  have e : ∀ k a, F₂'.point (Sum.inr k) ≠ F.point (Sum.inr a) := fun k a h =>
    hF k (Or.inl (Or.inr ⟨_, h.symm⟩))
  have e₁ : ∀ a k, F₁.point (Sum.inr a) ≠ F₂'.point (Sum.inr k) := fun a k h =>
    hF k (Or.inr (Or.inl ⟨_, h⟩))
  have e₁' : ∀ a k, F₁'.point (Sum.inr a) ≠ F₂'.point (Sum.inr k) := fun a k h =>
    hF k (Or.inr (Or.inr ⟨_, h⟩))
  obtain ⟨χ, -, hχ⟩ := AreCompatible.exists_right hP hψ₁ e₁
  have hχ₀ := h₀.trans hP hχ e₀
  have hχ' := (h₀'.symm hP).trans hP hχ₀ e₁'
  exact (hχ.trans hP h₁ e).eq_right hP (hχ'.trans hP h₁' e) hb

/-- A family is carried to itself. -/
theorem IsCarried.self (hP : HasParallelTransport hN l) (hψ₀ : IsFlatFamily F₀ ψ₀) :
    IsCarried F₀ ψ₀ F₀ ψ₀ := by
  obtain ⟨n, F₁, hF₁⟩ := exists_frame_disjoint F₀ F₀
  obtain ⟨ψ₁, hψ₁, h⟩ := AreCompatible.exists_right hP hψ₀ (F₂ := F₁)
    fun a k h => hF₁ k (Or.inl ⟨_, h⟩)
  exact ⟨n, F₁, ψ₁, hψ₁, h.symm hP, h.symm hP⟩

/-- **The carried families restrict to one another.** -/
theorem IsCarried.isRestriction (hP : HasParallelTransport hN l) (hψ₀ : IsFlatFamily F₀ ψ₀)
    {G : Frame S m''} {Ψ : PointedCurve S m'' → Module.Dual ℂ (StateSpace hN l m'')}
    {j : Fin m' ↪ Fin m''} (hj : IsSubframe j F G) (h : IsCarried F₀ ψ₀ F ψ)
    (h' : IsCarried F₀ ψ₀ G Ψ) : IsRestriction j G ψ Ψ := by
  obtain ⟨n, F₁, hF₁⟩ := exists_frame_disjoint F₀ G
  obtain ⟨ψ₁, hψ₁, h₁⟩ := AreCompatible.exists_right hP hψ₀ (F₂ := F₁)
    fun a k h => hF₁ k (Or.inl ⟨_, h⟩)
  obtain ⟨Ψ', hΨ', h₂⟩ := AreCompatible.exists_right hP hψ₁ (F₂ := G)
    fun k a h => hF₁ k (Or.inr ⟨_, h.symm⟩)
  obtain ⟨ψ', -, r⟩ := hΨ'.exists_restriction hP hj
  have hne : ∀ k a, F₁.point (Sum.inr k) ≠ F.point (Sum.inr a) := fun k a e =>
    hF₁ k (Or.inr ⟨_, ((hj a).1.trans e.symm)⟩)
  have hc : IsCarried F₀ ψ₀ F ψ' := by
    obtain ⟨U, Θ, u₁, u₂, hΘ, r₁, r₂⟩ := h₂
    exact ⟨n, F₁, ψ₁, hψ₁, h₁.symm hP,
      .of_common hP hne u₁ (hj.trans u₂) hΘ r₁ (r.trans u₂ r₂)⟩
  have hC : IsCarried F₀ ψ₀ G Ψ' := ⟨n, F₁, ψ₁, hψ₁, h₁.symm hP, h₂⟩
  exact (r.congr_left hj fun b hb => hc.eq hP h hb).congr_right fun e he => hC.eq hP h' he

end FarTopology.ConformalBlocks

end
