/-
The twisted `I`-bundle over a manifold: the quotient map, the fibres, the horizontal boundary and
the local trivializations.
-/
import Canon.Lemmas.Manifold.OrientationCover.Covering
import Mathlib.Topology.FiberBundle.Trivialization
import Mathlib.Topology.Order.IntermediateValue

/-!
# The twisted `I`-bundle over a manifold

The twisted `I`-bundle `Manifold.TwistedIBundle I S` is the quotient of `S' × [0, 1]`, for the
orientation double cover `S'` of `S`, by the involution `(ξ, t) ↦ (τ ξ, 1 - t)`
(`Manifold.TwistedIBundle.flip`).  This file proves:

* two pairs have the same class exactly when they are equal or exchanged by the involution
  (`Manifold.TwistedIBundle.mk_eq_mk_iff`), and the quotient map is open;
* each fibre of the projection to `S` is an embedded copy of the interval
  (`Manifold.TwistedIBundle.isEmbedding_mk_left`, `Manifold.TwistedIBundle.range_mk_left`);
* the classes of the pairs `(ξ, 0)` form an embedded copy of `S'`, which is the image of
  `S' × {0, 1}` (`Manifold.TwistedIBundle.isEmbedding_mk_zero`,
  `Manifold.TwistedIBundle.range_mk_zero`);
* a section of `S'` that is continuous on an open set `U` gives a trivialization of the bundle
  over `U` (`Manifold.TwistedIBundle.trivializationOfSection`), so that the bundle is locally
  trivial with fibre the interval, and is homeomorphic over `S` to `S × [0, 1]` when `S` has an
  orientation;
* conversely, if the bundle is homeomorphic over `S` to `S × [0, 1]`, then `S` is orientable
  (`Manifold.TwistedIBundle.isOrientable_of_homeomorph_prod`).
-/

open scoped Manifold Topology
open Module Set Bundle Topology

noncomputable section

/-- A continuous bijection of the unit interval to itself sends `0` to an end point. -/
theorem unitInterval.apply_zero_eq_zero_or_eq_one {g : unitInterval → unitInterval}
    (hc : Continuous g) (hb : Function.Bijective g) : g 0 = 0 ∨ g 0 = 1 := by
  rcases hc.strictMono_of_inj_boundedOrder' hb.1 with hm | ha
  · obtain ⟨a, ha⟩ := hb.2 0
    have h1 : g a ≤ g 0 := by rw [ha]; exact unitInterval.nonneg'
    have h2 : a = 0 := le_antisymm (hm.le_iff_le.1 h1) unitInterval.nonneg'
    rw [h2] at ha
    exact Or.inl ha
  · obtain ⟨b, hb'⟩ := hb.2 1
    have h1 : g 0 ≤ g b := by rw [hb']; exact unitInterval.le_one'
    have h2 : b = 0 := le_antisymm (ha.le_iff_ge.1 h1) unitInterval.nonneg'
    rw [h2] at hb'
    exact Or.inr hb'

namespace Manifold

namespace TwistedIBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The involution `(ξ, t) ↦ (τ ξ, 1 - t)` of the product of the orientation double cover with the
interval. -/
def flip (a : Cover I S × unitInterval) : Cover I S × unitInterval :=
  (Cover.deck a.1, unitInterval.symm a.2)

/-- The involution `(ξ, t) ↦ (τ ξ, 1 - t)` applied twice is the identity. -/
theorem flip_flip (a : Cover I S × unitInterval) : flip (flip a) = a :=
  Prod.ext (Cover.deck_deck a.1) (unitInterval.symm_symm a.2)

/-- The involution `(ξ, t) ↦ (τ ξ, 1 - t)` is continuous. -/
theorem continuous_flip :
    Continuous (flip : Cover I S × unitInterval → Cover I S × unitInterval) :=
  (Cover.continuous_deck.comp continuous_fst).prodMk
    (unitInterval.continuous_symm.comp continuous_snd)

/-- A pair and its image under the involution have the same class. -/
theorem mk_flip (a : Cover I S × unitInterval) : mk (flip a) = mk a :=
  Eq.symm (Quot.sound (show (fun a b : Cover I S × unitInterval =>
    b = (Cover.deck a.1, unitInterval.symm a.2)) a (flip a) from rfl))

/-- Two pairs have the same class in the twisted `I`-bundle exactly when they are equal or
exchanged by the involution. -/
theorem mk_eq_mk_iff {a b : Cover I S × unitInterval} :
    mk a = mk b ↔ b = a ∨ b = flip a := by
  constructor
  · intro h
    have key : ∀ a b : Cover I S × unitInterval,
        Relation.EqvGen (fun a b : Cover I S × unitInterval =>
          b = (Cover.deck a.1, unitInterval.symm a.2)) a b → b = a ∨ b = flip a := by
      intro a b hab
      induction hab with
      | rel x y hxy => exact Or.inr hxy
      | refl x => exact Or.inl rfl
      | symm x y _ ih =>
        rcases ih with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (flip_flip x).symm
      | trans x y z _ _ ih₁ ih₂ =>
        rcases ih₁ with rfl | rfl <;> rcases ih₂ with rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact Or.inr rfl
        · exact Or.inl (flip_flip x)
    exact key a b (Quot.eqvGen_exact h)
  · rintro (rfl | rfl)
    · rfl
    · exact (mk_flip a).symm

/-- Every point of the twisted `I`-bundle is the class of a pair `(ξ, t)`. -/
theorem surjective_mk :
    Function.Surjective (mk : Cover I S × unitInterval → TwistedIBundle I S) :=
  Quot.mk_surjective

/-- The map from the product of the orientation double cover with the interval to the twisted
`I`-bundle is a quotient map. -/
theorem isQuotientMap_mk :
    IsQuotientMap (mk : Cover I S × unitInterval → TwistedIBundle I S) :=
  isQuotientMap_quot_mk

/-- The map from the product of the orientation double cover with the interval to the twisted
`I`-bundle is continuous. -/
theorem continuous_mk :
    Continuous (mk : Cover I S × unitInterval → TwistedIBundle I S) :=
  continuous_quot_mk

/-- The class of a pair `(ξ, t)` in the twisted `I`-bundle lies over the base point of `ξ`. -/
theorem proj_mk (a : Cover I S × unitInterval) :
    proj (mk a) = Cover.proj a.1 := rfl

/-- The projection of the twisted `I`-bundle is continuous. -/
theorem continuous_proj : Continuous (proj : TwistedIBundle I S → S) :=
  continuous_quot_lift _ (Cover.continuous_proj.comp continuous_fst)

/-- The projection of the twisted `I`-bundle is surjective. -/
theorem surjective_proj : Function.Surjective (proj : TwistedIBundle I S → S) := fun x => by
  obtain ⟨ξ, rfl⟩ := Cover.surjective_proj (I := I) x
  exact ⟨mk (ξ, 0), rfl⟩

/-- The quotient map onto the twisted `I`-bundle is open. -/
theorem isOpenMap_mk :
    IsOpenMap (mk : Cover I S × unitInterval → TwistedIBundle I S) := by
  intro W hW
  rw [← isQuotientMap_mk.isOpen_preimage]
  have hpre : mk ⁻¹' (mk '' W) = W ∪ flip ⁻¹' W := by
    ext a
    constructor
    · rintro ⟨b, hb, hba⟩
      rcases mk_eq_mk_iff.1 hba with rfl | rfl
      · exact Or.inl hb
      · exact Or.inr (by rw [mem_preimage, flip_flip]; exact hb)
    · rintro (h | h)
      · exact ⟨a, h, rfl⟩
      · exact ⟨flip a, h, mk_flip a⟩
  rw [hpre]
  exact hW.union (hW.preimage continuous_flip)

/-- The fibre of the twisted `I`-bundle through the class of `(ξ, t)` is the image of the
interval under `t ↦ [(ξ, t)]`. -/
theorem range_mk_left (ξ : Cover I S) :
    range (fun t : unitInterval => mk (ξ, t)) = proj ⁻¹' {Cover.proj ξ} := by
  ext p
  constructor
  · rintro ⟨t, rfl⟩
    rfl
  · intro hp
    obtain ⟨⟨η, s⟩, rfl⟩ := surjective_mk p
    rcases Cover.eq_or_eq_deck_of_proj_eq (ξ := ξ) (η := η) hp with rfl | rfl
    · exact ⟨s, rfl⟩
    · refine ⟨unitInterval.symm s, ?_⟩
      have h := mk_flip (Cover.deck ξ, s)
      rw [flip, Cover.deck_deck] at h
      exact h

/-- The map `t ↦ [(ξ, t)]` embeds the interval in the twisted `I`-bundle. -/
theorem isEmbedding_mk_left (ξ : Cover I S) :
    IsEmbedding fun t : unitInterval => mk (ξ, t) := by
  have hcont : Continuous fun t : unitInterval => mk (ξ, t) :=
    continuous_mk.comp (continuous_const.prodMk continuous_id)
  refine ⟨(isInducing_iff _).2 (le_antisymm hcont.le_induced fun A hA => ?_), fun t t' h => ?_⟩
  · obtain ⟨W₀, hW₀, hξ, hdeck⟩ := Cover.exists_isOpen_deck_notMem ξ
    refine isOpen_induced_iff.2 ⟨mk '' (W₀ ×ˢ A), isOpenMap_mk _ (hW₀.prod hA), ?_⟩
    ext t
    constructor
    · rintro ⟨⟨η, s⟩, ⟨hη, hs⟩, h⟩
      rcases mk_eq_mk_iff.1 h with h' | h'
      · rw [(Prod.mk.inj h').2]
        exact hs
      · have h1 : ξ = Cover.deck η := (Prod.ext_iff.1 h').1
        have h2 : Cover.deck ξ = η := by rw [h1, Cover.deck_deck]
        exact absurd (h2 ▸ hη) hdeck
    · intro ht
      exact ⟨(ξ, t), ⟨hξ, ht⟩, rfl⟩
  · rcases mk_eq_mk_iff.1 h with h' | h'
    · exact ((Prod.ext_iff.1 h').2).symm
    · exact absurd ((Prod.ext_iff.1 h').1).symm (Cover.deck_ne ξ)

/-- The classes of the pairs `(ξ, 0)` are the classes of the pairs `(ξ, t)` with `t` an end point
of the interval. -/
theorem range_mk_zero :
    range (fun ξ : Cover I S => mk (ξ, (0 : unitInterval))) =
      mk '' (univ ×ˢ {0, 1}) := by
  ext p
  constructor
  · rintro ⟨ξ, rfl⟩
    exact ⟨(ξ, 0), ⟨mem_univ _, Or.inl rfl⟩, rfl⟩
  · rintro ⟨⟨η, s⟩, ⟨-, hs⟩, rfl⟩
    rcases hs with hs | hs
    · exact ⟨η, by rw [show s = 0 from hs]⟩
    · refine ⟨Cover.deck η, ?_⟩
      have h := mk_flip (η, (1 : unitInterval))
      rw [flip, unitInterval.symm_one] at h
      rw [show s = 1 from hs]
      exact h

/-- The map `ξ ↦ [(ξ, 0)]` embeds the orientation double cover in the twisted `I`-bundle. -/
theorem isEmbedding_mk_zero :
    IsEmbedding fun ξ : Cover I S => mk (ξ, (0 : unitInterval)) := by
  have hcont : Continuous fun ξ : Cover I S => mk (ξ, (0 : unitInterval)) :=
    continuous_mk.comp (continuous_id.prodMk continuous_const)
  refine ⟨(isInducing_iff _).2 (le_antisymm hcont.le_induced fun A hA => ?_), fun ξ η h => ?_⟩
  · refine isOpen_induced_iff.2
      ⟨mk '' (A ×ˢ Iio (1 : unitInterval)), isOpenMap_mk _ (hA.prod isOpen_Iio), ?_⟩
    ext ξ
    constructor
    · rintro ⟨⟨η, s⟩, ⟨hη, hs⟩, h⟩
      rcases mk_eq_mk_iff.1 h with h' | h'
      · rw [(Prod.mk.inj h').1]
        exact hη
      · have h1 : (0 : unitInterval) = unitInterval.symm s := (Prod.ext_iff.1 h').2
        have h2 : s = 1 := by
          rw [← unitInterval.symm_symm s, ← h1, unitInterval.symm_zero]
        rw [h2] at hs
        exact absurd (show (1 : unitInterval) < 1 from hs) (lt_irrefl _)
    · intro hξ
      exact ⟨(ξ, 0), ⟨hξ, show (0 : unitInterval) < 1 from zero_lt_one⟩, rfl⟩
  · rcases mk_eq_mk_iff.1 h with h' | h'
    · exact ((Prod.ext_iff.1 h').1).symm
    · have h1 : (0 : unitInterval) = unitInterval.symm 0 := (Prod.ext_iff.1 h').2
      rw [unitInterval.symm_zero] at h1
      exact absurd h1 zero_ne_one

section Trivialization

variable {U : Set S} (s : S → Cover I S)

/-- The points of the orientation double cover over an open set `U` that lie on a section
continuous on `U` form an open set. -/
theorem isOpen_setOf_eq_section (hU : IsOpen U) (hs : ContinuousOn s U)
    (hpt : ∀ y, Cover.proj (s y) = y) :
    IsOpen {ζ : Cover I S | Cover.proj ζ ∈ U ∧
      ζ = s (Cover.proj ζ)} := by
  rw [Cover.isOpen_iff]
  rintro ζ ⟨hζU, hζ⟩
  have hcont : ContinuousAt s (Cover.proj ζ) := hs.continuousAt (hU.mem_nhds hζU)
  have h1 : Cover.sheet ζ univ ∈ 𝓝 (s (Cover.proj ζ)) :=
    hζ ▸ Cover.sheet_mem_nhds ζ Filter.univ_mem
  refine ⟨s ⁻¹' Cover.sheet ζ univ ∩ U,
    Filter.inter_mem (hcont h1) (hU.mem_nhds hζU), ?_⟩
  intro θ hθ
  have hθ' := Cover.mem_sheet.1 hθ
  exact ⟨hθ'.1.2, Cover.eq_of_mem_sheet hθ'.2 hθ'.1.1 (hpt _).symm⟩

open Classical in
/-- The height of a pair `(η, t)` over a section `s` of the orientation double cover: `t` if `η`
lies on the section, `1 - t` if its image under the deck involution does. -/
def height (a : Cover I S × unitInterval) : unitInterval :=
  if a.1 = s (Cover.proj a.1) then a.2
  else if Cover.deck a.1 = s (Cover.proj a.1) then unitInterval.symm a.2
  else 0

open Classical in
/-- The height over a section does not change under the involution `(ξ, t) ↦ (τ ξ, 1 - t)`. -/
theorem height_flip (a : Cover I S × unitInterval) :
    height s (flip a) = height s a := by
  change (if Cover.deck a.1 = s (Cover.proj a.1) then unitInterval.symm a.2
    else if Cover.deck (Cover.deck a.1) = s (Cover.proj a.1)
      then unitInterval.symm (unitInterval.symm a.2) else 0) = height s a
  rw [Cover.deck_deck, unitInterval.symm_symm, height]
  by_cases h1 : a.1 = s (Cover.proj a.1)
  · have h2 : ¬ Cover.deck a.1 = s (Cover.proj a.1) := fun h =>
      Cover.deck_ne a.1 (h.trans h1.symm)
    rw [if_neg h2, if_pos h1, if_pos h1]
  · by_cases h2 : Cover.deck a.1 = s (Cover.proj a.1)
    · rw [if_pos h2, if_neg h1, if_pos h2]
    · rw [if_neg h2, if_neg h1, if_neg h1, if_neg h2]

/-- The height over a section, on the twisted `I`-bundle. -/
def heightQuot : TwistedIBundle I S → unitInterval :=
  Quot.lift (height s) (by
    rintro a b rfl
    exact (height_flip s a).symm)

/-- The height over a section of the class of a pair `(ξ, t)` in the twisted `I`-bundle is the
height of the pair. -/
theorem heightQuot_mk (a : Cover I S × unitInterval) :
    heightQuot s (mk a) = height s a := rfl

/-- For a section `s` of the orientation double cover that is continuous on an open set `U`, the
height over `s` is continuous on the part of the twisted `I`-bundle over `U`. -/
theorem continuousOn_heightQuot (hU : IsOpen U) (hs : ContinuousOn s U)
    (hpt : ∀ y, Cover.proj (s y) = y) :
    ContinuousOn (heightQuot s) (proj ⁻¹' U) := by
  rw [isQuotientMap_mk.continuousOn_isOpen_iff (hU.preimage continuous_proj)]
  have hA₁ := isOpen_setOf_eq_section s hU hs hpt
  have hA₂ := hA₁.preimage (Cover.continuous_deck (I := I) (S := S))
  rintro ⟨η, t⟩ hη
  refine ContinuousAt.continuousWithinAt ?_
  have hηU : Cover.proj η ∈ U := hη
  rcases Cover.eq_or_eq_deck_of_proj_eq (ξ := η)
    (η := s (Cover.proj η)) (hpt _) with h | h
  · have hev : ∀ᶠ b : Cover I S × unitInterval in 𝓝 (η, t),
        (heightQuot s ∘ mk) b = b.2 := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (hA₁.mem_nhds (show η ∈ _ from ⟨hηU, h.symm⟩))] with b hb
      exact if_pos hb.2
    exact continuousAt_snd.congr (Filter.EventuallyEq.symm hev)
  · have hev : ∀ᶠ b : Cover I S × unitInterval in 𝓝 (η, t),
        (heightQuot s ∘ mk) b = unitInterval.symm b.2 := by
      filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
        (hA₂.mem_nhds (show η ∈ _ from ⟨hηU, h.symm⟩))] with b hb
      have hb2 : Cover.deck b.1 = s (Cover.proj b.1) := hb.2
      have hb1 : ¬ b.1 = s (Cover.proj b.1) := fun h' =>
        Cover.deck_ne b.1 (hb2.trans h'.symm)
      exact (if_neg hb1).trans (if_pos hb2)
    exact (unitInterval.continuous_symm.continuousAt.comp continuousAt_snd).congr
      (Filter.EventuallyEq.symm hev)

/-- A section of the orientation double cover that is continuous on an open set `U` gives a
trivialization of the twisted `I`-bundle over `U`: the class of `(s y, t)` goes to `(y, t)`. -/
def trivializationOfSection (hU : IsOpen U) (hs : ContinuousOn s U)
    (hpt : ∀ y, Cover.proj (s y) = y) :
    Trivialization unitInterval (proj : TwistedIBundle I S → S) where
  toFun p := (proj p, heightQuot s p)
  invFun q := mk (s q.1, q.2)
  source := proj ⁻¹' U
  target := U ×ˢ univ
  map_source' _ hp := ⟨hp, mem_univ _⟩
  map_target' q hq := by
    change Cover.proj (s q.1) ∈ U
    rw [hpt]
    exact hq.1
  left_inv' p _ := by
    obtain ⟨⟨η, t⟩, rfl⟩ := surjective_mk p
    change mk (s (Cover.proj η), height s (η, t)) = mk (η, t)
    rcases Cover.eq_or_eq_deck_of_proj_eq (ξ := η)
      (η := s (Cover.proj η)) (hpt _) with h | h
    · rw [height, if_pos h.symm, h]
    · have h1 : ¬ η = s (Cover.proj η) := fun h' =>
        Cover.deck_ne η (h.symm.trans h'.symm)
      rw [height, if_neg h1, if_pos h.symm, h]
      exact mk_flip (η, t)
  right_inv' q _ := by
    refine Prod.ext (hpt q.1) ?_
    change height s (s q.1, q.2) = q.2
    rw [height, if_pos (by rw [hpt])]
  open_source := hU.preimage continuous_proj
  open_target := hU.prod isOpen_univ
  continuousOn_toFun := continuous_proj.continuousOn.prodMk (continuousOn_heightQuot s hU hs hpt)
  continuousOn_invFun := continuous_mk.comp_continuousOn
    ((hs.comp continuousOn_fst fun _ hq => hq.1).prodMk continuousOn_snd)
  baseSet := U
  open_baseSet := hU
  source_eq := rfl
  target_eq := rfl
  proj_toFun _ _ := rfl

end Trivialization

/-- The twisted `I`-bundle is locally trivial with fibre the interval. -/
theorem exists_trivialization (x : S) :
    ∃ e : Trivialization unitInterval (proj : TwistedIBundle I S → S), x ∈ e.baseSet := by
  obtain ⟨ξ, rfl⟩ := Cover.surjective_proj (I := I) x
  obtain ⟨s, hs, hpt, -⟩ := Cover.exists_continuousOn_section
    (Cover.proj ξ) ξ (mem_chart_source H _)
  exact ⟨trivializationOfSection s (chartAt H (Cover.proj ξ)).open_source hs hpt,
    mem_chart_source H _⟩

/-- The level `1/2` of the twisted `I`-bundle is a continuous section: the classes of the pairs
`(ξ, 1/2)` depend only on the point under `ξ`. -/
theorem exists_midSection :
    ∃ z : S → TwistedIBundle I S, Continuous z ∧ (∀ x, proj (z x) = x) ∧
      ∀ (ξ : Cover I S) (t : unitInterval), (t : ℝ) = 1 / 2 →
        z (Cover.proj ξ) = mk (ξ, t) := by
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hm : unitInterval.symm m = m := Subtype.ext (by rw [unitInterval.coe_symm_eq]; norm_num [m])
  have hwd : ∀ ξ η : Cover I S, Cover.proj η = Cover.proj ξ →
      (mk (η, m) : TwistedIBundle I S) = mk (ξ, m) := by
    intro ξ η h
    rcases Cover.eq_or_eq_deck_of_proj_eq h with rfl | rfl
    · rfl
    · have h' := mk_flip (ξ, m)
      rw [flip, hm] at h'
      exact h'
  choose r hr using Cover.surjective_proj (I := I) (S := S)
  refine ⟨fun x => mk (r x, m), ?_, fun x => hr x, fun ξ t ht => ?_⟩
  · have hq : IsQuotientMap (Cover.proj : Cover I S → S) :=
      Cover.isCoveringMap_proj.isQuotientMap Cover.surjective_proj
    rw [hq.continuous_iff]
    have : (fun x => (mk (r x, m) : TwistedIBundle I S)) ∘ Cover.proj =
        fun ξ => mk (ξ, m) := funext fun ξ => hwd ξ (r (Cover.proj ξ)) (hr _)
    rw [this]
    exact continuous_mk.comp (continuous_id.prodMk continuous_const)
  · have htm : t = m := Subtype.ext ht
    rw [htm]
    exact hwd ξ (r (Cover.proj ξ)) (hr _)

/-- Over a manifold with an orientation, the twisted `I`-bundle is homeomorphic over the manifold
to the product with the interval. -/
theorem exists_homeomorph_prod (o : Orientation I S) :
    ∃ φ : TwistedIBundle I S ≃ₜ S × unitInterval, ∀ p, (φ p).1 = proj p :=
  ⟨(trivializationOfSection (fun x => Cover.mk x (o.toFun x)) isOpen_univ
      (Cover.continuous_mk_orientation o).continuousOn
      fun _ => rfl).toOpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv
        rfl univ_prod_univ, fun _ => rfl⟩

/-- If the twisted `I`-bundle over a manifold is homeomorphic over the manifold to the product
with the interval, then the manifold is orientable: the level `0` of the product is a section of
the bundle with values in the classes of the pairs `(ξ, 0)`, a copy of the orientation double
cover. -/
theorem isOrientable_of_homeomorph_prod [FiniteDimensional ℝ E]
    (φ : TwistedIBundle I S ≃ₜ S × unitInterval)
    (hφ : ∀ p, (φ p).1 = proj p) : IsOrientableB I S := by
  have hproj : ∀ (x : S) (t : unitInterval), proj (φ.symm (x, t)) = x := fun x t => by
    rw [← hφ, φ.apply_symm_apply]
  -- the level `0` lies in the copy of the orientation double cover
  have hmem : ∀ x : S, ∃ ξ : Cover I S, mk (ξ, (0 : unitInterval)) = φ.symm (x, 0) := by
    intro x
    obtain ⟨ξ, rfl⟩ := Cover.surjective_proj (I := I) x
    have hj := isEmbedding_mk_left ξ
    have hrange : ∀ t : unitInterval, ∃ u : unitInterval,
        mk (ξ, u) = φ.symm (Cover.proj ξ, t) := fun t => by
      have h : φ.symm (Cover.proj ξ, t) ∈ range fun u : unitInterval => mk (ξ, u) := by
        rw [range_mk_left]
        exact hproj _ t
      exact h
    choose g hg using hrange
    have hgc : Continuous g := by
      rw [hj.isInducing.continuous_iff]
      have : (fun u : unitInterval => mk (ξ, u)) ∘ g =
          fun t => φ.symm (Cover.proj ξ, t) := funext hg
      rw [this]
      exact φ.symm.continuous.comp (continuous_const.prodMk continuous_id)
    have hgi : Function.Injective g := fun t t' h => by
      have h1 : φ.symm (Cover.proj ξ, t) = φ.symm (Cover.proj ξ, t') := by
        rw [← hg t, ← hg t', h]
      exact (Prod.ext_iff.1 (φ.symm.injective h1)).2
    have hgs : Function.Surjective g := fun u => by
      refine ⟨(φ (mk (ξ, u))).2, hj.injective ?_⟩
      change mk (ξ, g (φ (mk (ξ, u))).2) = mk (ξ, u)
      rw [hg]
      have h1 : (Cover.proj ξ, (φ (mk (ξ, u))).2) = φ (mk (ξ, u)) :=
        Prod.ext (show Cover.proj ξ = (φ (mk (ξ, u))).1 from (hφ (mk (ξ, u))).symm) rfl
      rw [h1, φ.symm_apply_apply]
    rcases unitInterval.apply_zero_eq_zero_or_eq_one hgc ⟨hgi, hgs⟩ with h0 | h0
    · exact ⟨ξ, by rw [← hg 0, h0]⟩
    · refine ⟨Cover.deck ξ, ?_⟩
      have h := mk_flip (Cover.deck ξ, (0 : unitInterval))
      rw [flip, Cover.deck_deck, unitInterval.symm_zero] at h
      rw [← hg 0, h0, h]
  choose s hs using hmem
  have hsc : Continuous s := by
    rw [isEmbedding_mk_zero.isInducing.continuous_iff]
    have : (fun ξ : Cover I S => mk (ξ, (0 : unitInterval))) ∘ s =
        fun x => φ.symm (x, 0) := funext hs
    rw [this]
    exact φ.symm.continuous.comp (continuous_id.prodMk continuous_const)
  have hpt : ∀ x, Cover.proj (s x) = x := fun x => by
    have h := hproj x 0
    rw [← hs x] at h
    exact h
  obtain ⟨o, -⟩ := Cover.exists_orientation_of_section hsc hpt
  exact ⟨o⟩

end TwistedIBundle

end Manifold
