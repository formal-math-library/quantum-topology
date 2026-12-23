/-
A turn of a tube does not change the parity of a field.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.BraidCrossingGeometry.MappedFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.LinkDrilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.ParityNatural

/-!
# Fields carried by a turn of a tube

A turn of the tube of a component carries a field which near the component is minus the radial
field with a longitudinal part to a field which extends over the component.  If parities obey
excision, the parity of the field carried is that of the field, as
soon as one such field is joined to its image by lines without zeros.

## Main definitions

* `SeibergWitten.TorsionSide.IsTubeField`: the fields near the component.
* `SeibergWitten.TorsionSide.KeepsParity`: maps that keep the parities of these fields.

## Main results

* `SeibergWitten.TorsionSide.TubeTurn.mfderiv_tube`: the turn fixes these fields near the component.
* `SeibergWitten.TorsionSide.TubeTurn.closedParity_eq`: the parities agree.
* `SeibergWitten.TorsionSide.TubeTurn.keepsParity_comp`: composite turns keep parities.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Knot

noncomputable section

namespace SeibergWitten.TorsionSide

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {L : Link (𝓡 3) M (n + 1)}

/-- A field which near the last component is minus the radial field of its tube plus `c` times
the field along it. -/
def IsTubeField (T : Tube L) (c : ℂ → ℝ) (X : (x : M) → TangentSpace (𝓡 3) x) : Prop :=
  ∃ δ > 0, ∀ p : ℝ × ℂ, ‖p.2‖ < δ →
    X (T (Fin.last n) p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) p (c p.2, -p.2)

/-- Two tube fields of one longitudinal part agree on a neighbourhood of the component. -/
theorem IsTubeField.exists_eq_near [T2Space M] [CompactSpace M] [SecondCountableTopology M]
    {T : Tube L} {c : ℂ → ℝ} {X X' : (x : M) → TangentSpace (𝓡 3) x}
    (hX : IsTubeField T c X) (hX' : IsTubeField T c X')
    (o : Manifold.Orientation (𝓡 3) M) :
    ∃ N : Set M, IsOpen N ∧ range (L (Fin.last n)) ⊆ N ∧ ∀ x ∈ N, X x = X' x := by
  obtain ⟨δ, hδ, h⟩ := hX
  obtain ⟨δ', hδ', h'⟩ := hX'
  refine ⟨(TorusTubes.ofTube T o).tube (Fin.last n) '' {q | ‖q.2‖ < min δ δ'},
    ((TorusTubes.ofTube T o).isOpenEmbedding_tube _).isOpenMap _
      (isOpen_lt continuous_snd.norm continuous_const), ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩
    refine ⟨(Circle.exp t, 0), by simpa using lt_min hδ hδ', ?_⟩
    show T (Fin.last n) (Complex.arg (Circle.exp t : ℂ), 0) = _
    rw [← T.core (Fin.last n) t]
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    exact T.apply_eq_iff.2 ⟨rfl, rfl, ⟨m, by linarith⟩⟩
  · rintro _ ⟨⟨a, w⟩, hw, rfl⟩
    exact (h (Complex.arg (a : ℂ), w) (lt_of_lt_of_le hw (min_le_left _ _))).trans
      (h' (Complex.arg (a : ℂ), w) (lt_of_lt_of_le hw (min_le_right _ _))).symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- The vector `(a, -w)` of the solid torus is the velocity of a spiral. -/
private theorem mfderiv_spiral (T : Tube L) (i : Fin (n + 1)) (t a : ℝ) (w : ℂ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => T i (t + a * s, Real.exp (-s) • w)) 0 (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w) (a, -w) := by
  have h1 : HasDerivAt (fun s : ℝ => ((t + a * s, Real.exp (-s) • w) : ℝ × ℂ)) (a, -w) 0 := by
    have ha : HasDerivAt (fun s : ℝ => t + a * s) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul a).const_add t
    have hw : HasDerivAt (fun s : ℝ => Real.exp (-s) • w) (-w) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp).smul_const w
    exact ha.prodMk hw
  have hT : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i)
      ((fun s : ℝ => ((t + a * s, Real.exp (-s) • w) : ℝ × ℂ)) 0)
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w)) := by
    rw [show (fun s : ℝ => ((t + a * s, Real.exp (-s) • w) : ℝ × ℂ)) 0 = (t, w) by simp]
    exact ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := (hT.comp (0 : ℝ) (hasMFDerivAt_iff_hasFDerivAt.2 h1.hasFDerivAt)).mfderiv
  refine (DFunLike.congr_fun h2 (1 : ℝ)).trans ?_
  exact congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (t, w)) (one_smul ℝ _)

/-- Fields which are the tube field `c` near the component and correspond by `F` away from it
have one parity. -/
def KeepsParity [T2Space M] [CompactSpace M] [SecondCountableTopology M] (T : Tube L)
    (o : Manifold.Orientation (𝓡 3) M) (F : M → M) (c : ℂ → ℝ) : Prop :=
  ∀ ⦃X X' : (x : M) → TangentSpace (𝓡 3) x⦄,
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) →
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) M)) →
    (∀ x, X x ≠ 0) → (∀ x, X' x ≠ 0) → IsTubeField T c X → IsTubeField T c X' →
    (∀ x ∉ range (L (Fin.last n)), mfderiv (𝓡 3) (𝓡 3) F x (X x) = X' (F x)) →
      (closedPiece o).closedParity X = (closedPiece o).closedParity X'

namespace TubeTurn

variable {T : Tube L} {o : Manifold.Orientation (𝓡 3) M} {q : ℤ} {F : M → M}
  (h : TubeTurn T o q F)
include h

/-- The turn fixes the spiral fields near the component. -/
theorem mfderiv_tube (t a : ℝ) {w : ℂ} (hw : w ≠ 0) :
    mfderiv (𝓡 3) (𝓡 3) F (T (Fin.last n) (t, w))
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) (t, w) (a, -w)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) (t - q * Complex.arg w, w) (a, -w) := by
  rw [← mfderiv_spiral T, ← mfderiv_spiral T]
  set γ := fun s : ℝ => T (Fin.last n) (t + a * s, Real.exp (-s) • w)
  have h0 : γ 0 = T (Fin.last n) (t, w) := by simp [γ]
  have hoff : γ 0 ∉ range (L (Fin.last n)) := by
    rintro ⟨t', ht'⟩
    rw [h0, ← T.core] at ht'
    exact hw (T.injective ht').2.1.symm
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 :=
    ((T.contMDiff_self _).comp
      (((contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
        ((Real.contDiff_exp.comp contDiff_id.neg).smul
          contDiff_const)).contMDiff)).mdifferentiableAt (by simp)
  have hfun : F ∘ γ = fun s : ℝ =>
      T (Fin.last n) (t - q * Complex.arg w + a * s, Real.exp (-s) • w) := by
    funext s
    show F (T (Fin.last n) (t + a * s, Real.exp (-s) • w)) = _
    rw [h.apply_tube _ _ (smul_ne_zero (Real.exp_ne_zero _) hw), Complex.real_smul,
      Complex.arg_real_mul _ (Real.exp_pos _)]
    congr 2
    ring
  have h1 := mfderiv_comp (0 : ℝ)
    ((h.isLocalDiffeomorphAt _ hoff).mdifferentiableAt (by simp)) hγ
  rw [hfun] at h1
  rw [h1]
  exact congrArg (fun x => mfderiv (𝓡 3) (𝓡 3) F x (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) :
    EuclideanSpace ℝ (Fin 3))) h0.symm

variable [T2Space M] [CompactSpace M] [SecondCountableTopology M]

open Classical in
/-- A field with lines to its image by the turn can be carried by it. -/
private theorem exists_carried {c : ℂ → ℝ} {Y : (closedPiece o).Field}
    (hYs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    (hY0 : ∀ x, Y x ≠ 0) (hY : IsTubeField T c Y) :
    ∃ Y' : (closedPiece o).Field,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y' x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, Y' x ≠ 0) ∧ IsTubeField T c Y' ∧
      ∀ x ∉ range (L (Fin.last n)), mfderiv (𝓡 3) (𝓡 3) F x (Y x) = Y' (F x) := by
  set core := range (L (Fin.last n)) with hcore
  have hclosed : IsClosed core := by
    rw [hcore, L.range_eq_image_Icc (Fin.last n)]
    exact (isCompact_Icc.image (L.contMDiff _).continuous).isClosed
  have hFcore : ∀ x, F x ∈ core ↔ x ∈ core := fun x => by
    constructor
    · rintro ⟨t, ht⟩
      exact ⟨t, h.bijective.1 ((h.apply_core t).trans ht)⟩
    · rintro ⟨t, rfl⟩
      exact ⟨t, (h.apply_core t).symm⟩
  let G : M → M := surjInv h.bijective.2
  have hFG : ∀ y, F (G y) = y := surjInv_eq h.bijective.2
  have hGF : ∀ x, G (F x) = x := fun x => h.bijective.1 (hFG _)
  let Y' : (closedPiece o).Field := fun y =>
    if y ∈ core then Y y else mfderiv (𝓡 3) (𝓡 3) F (G y) (Y (G y))
  have hoffY : ∀ x ∉ core, Y' (F x) = mfderiv (𝓡 3) (𝓡 3) F x (Y x) := fun x hx => by
    have key : ∀ z, z = x → (mfderiv (𝓡 3) (𝓡 3) F z (Y z) : EuclideanSpace ℝ (Fin 3)) =
        mfderiv (𝓡 3) (𝓡 3) F x (Y x) := by rintro z rfl; rfl
    exact (if_neg fun h' => hx ((hFcore x).1 h')).trans (key _ (hGF x))
  obtain ⟨δ, hδ, hYδ⟩ := hY
  have hY' : IsTubeField T c Y' := by
    refine ⟨δ, hδ, fun p hp => ?_⟩
    by_cases hw : p.2 = 0
    · refine (if_pos ?_).trans (hYδ p hp)
      exact ⟨p.1, by rw [← T.core, ← hw]⟩
    · have hx : T (Fin.last n) (p.1 + q * Complex.arg p.2, p.2) ∉ core := by
        rintro ⟨t', ht'⟩
        rw [← T.core] at ht'
        exact hw (T.injective ht').2.1.symm
      have h1 := hoffY _ hx
      have key : ∀ z z' : ℝ × ℂ, z = z' → (Y' (T (Fin.last n) z) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) z (c p.2, -p.2) →
          (Y' (T (Fin.last n) z') : EuclideanSpace ℝ (Fin 3)) =
            mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (Fin.last n)) z' (c p.2, -p.2) := by
        rintro z z' rfl e; exact e
      refine key (p.1 + q * Complex.arg p.2 - q * Complex.arg p.2, p.2) p
        (Prod.ext (add_sub_cancel_right _ _) rfl) ?_
      have happ := h.apply_tube (p.1 + q * Complex.arg p.2) p.2 hw
      refine ((congrArg (fun z => (Y' z : EuclideanSpace ℝ (Fin 3))) happ).symm.trans h1).trans ?_
      exact (congrArg (fun v : EuclideanSpace ℝ (Fin 3) =>
        (mfderiv (𝓡 3) (𝓡 3) F (T (Fin.last n) (p.1 + q * Complex.arg p.2, p.2)) v :
          EuclideanSpace ℝ (Fin 3))) (hYδ (p.1 + q * Complex.arg p.2, p.2) hp)).trans
        (h.mfderiv_tube _ _ hw)
  obtain ⟨N, hN, hNc, hNY⟩ := hY'.exists_eq_near (⟨δ, hδ, hYδ⟩ : IsTubeField T c Y) o
  refine ⟨Y', fun y => ?_, fun y => ?_, hY', fun x hx => (hoffY x hx).symm⟩
  · by_cases hy : y ∈ core
    · refine (hYs y).congr_of_eventuallyEq ?_
      filter_upwards [hN.mem_nhds (hNc hy)] with z hz
      exact congrArg _ (hNY z hz)
    · obtain ⟨x, rfl⟩ := h.bijective.2 y
      have hx : x ∉ core := fun h' => hy ((hFcore x).2 h')
      have hd := h.isLocalDiffeomorphAt x hx
      have hT : ContMDiffAt (𝓡 3).tangent (𝓡 3).tangent ∞ (tangentMap (𝓡 3) (𝓡 3) F)
          (⟨x, Y x⟩ : TangentBundle (𝓡 3) M) := by
        have hcl : IsOpen coreᶜ := hclosed.isOpen_compl
        have hon : ContMDiffOn (𝓡 3) (𝓡 3) ∞ F coreᶜ := fun z hz =>
          (h.isLocalDiffeomorphAt z hz).contMDiffAt.contMDiffWithinAt
        have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle (𝓡 3) M → M) ⁻¹' coreᶜ) :=
          hcl.preimage (FiberBundle.continuous_proj _ _)
        refine ((hon.contMDiffOn_tangentMapWithin (m := ∞) le_rfl hcl.uniqueMDiffOn).contMDiffAt
          (hopen.mem_nhds hx)).congr_of_eventuallyEq ?_
        filter_upwards [hopen.mem_nhds (show (⟨x, Y x⟩ : TangentBundle (𝓡 3) M) ∈ _ from hx)]
          with v hv
        exact (tangentMapWithin_eq_tangentMap (hcl.uniqueMDiffWithinAt hv)
          ((h.isLocalDiffeomorphAt _ hv).mdifferentiableAt (by simp))).symm
      refine ((hT.comp x (hYs x)).comp_of_eq hd.localInverse_contMDiffAt
        (hd.localInverse_left_inv hd.localInverse_mem_target)).congr_of_eventuallyEq ?_
      filter_upwards [hd.localInverse.open_source.mem_nhds hd.localInverse_mem_source,
        hclosed.isOpen_compl.mem_nhds hy] with z hz hzc
      have hz' : F (hd.localInverse z) = z := hd.localInverse_right_inv hz
      conv_lhs => rw [← hz']
      simp only [comp_apply, tangentMap]
      rw [hoffY _ fun h' => hzc (hz' ▸ (hFcore _).2 h')]
  · by_cases hy : y ∈ core
    · exact fun hz => hY0 y ((if_pos hy).symm.trans hz)
    · obtain ⟨x, rfl⟩ := h.bijective.2 y
      have hx : x ∉ core := fun h' => hy ((hFcore x).2 h')
      have key : ∀ (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
          (v : EuclideanSpace ℝ (Fin 3)), Injective A → A v = 0 → v = 0 := fun A v hA h0 =>
        hA (h0.trans (map_zero A).symm)
      exact fun hz => hY0 x (key (mfderiv (𝓡 3) (𝓡 3) F x) (Y x)
        ((h.isLocalDiffeomorphAt x hx).mfderivToContinuousLinearEquiv (by simp)).injective
        ((hoffY x hx).symm.trans hz))

/-- **A turn keeps parities.**  Parities obey excision; some field is joined to its image by the
turn by lines without zeros.  Then two fields which are the same tube field near the component and
correspond by the turn away from it have one parity. -/
theorem closedParity_eq {c : ℂ → ℝ}
    (hexc : ∀ {Y Y' : TorusManifold}, Y.numEnds = 0 → Y'.numEnds = 0 →
      ∀ (G : Y.carrier → Y'.carrier) (U K : Set Y.carrier), IsOpen U → InjOn G U →
      (∀ x ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ G x) →
      (∀ x ∈ U, Y.orientation.PreservesAt Y'.orientation G x) → IsCompact K → K ⊆ U →
      ∀ (X₁ X₂ : Y.Field) (X₁' X₂' : Y'.Field),
      (∀ X ∈ [X₁, X₂], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y.carrier)) ∧ ∀ x, X x ≠ 0) →
      (∀ X ∈ [X₁', X₂'], ContMDiff (𝓡 3) (𝓡 3).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) Y'.carrier)) ∧ ∀ x, X x ≠ 0) →
      (∀ x ∉ K, X₁ x = X₂ x) → (∀ y ∉ G '' K, X₁' y = X₂' y) →
      (∀ x ∈ U, mfderiv (𝓡 3) (𝓡 3) G x (X₁ x) = X₁' (G x) ∧
        mfderiv (𝓡 3) (𝓡 3) G x (X₂ x) = X₂' (G x)) →
      Y.closedParity X₁ * Y.closedParity X₂ = Y'.closedParity X₁' * Y'.closedParity X₂')
    {X X' Y : (x : M) → TangentSpace (𝓡 3) x}
    (hXs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hX's : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X' x⟩ : TangentBundle (𝓡 3) M))
    (hYs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M))
    (hX0 : ∀ x, X x ≠ 0) (hX'0 : ∀ x, X' x ≠ 0) (hY0 : ∀ x, Y x ≠ 0)
    (hX : IsTubeField T c X) (hX' : IsTubeField T c X') (hY : IsTubeField T c Y)
    (hXX' : ∀ x ∉ range (L (Fin.last n)), mfderiv (𝓡 3) (𝓡 3) F x (X x) = X' (F x))
    (hline : ∀ x ∉ range (L (Fin.last n)), ∀ s : ℝ,
      (1 - s) • (mfderiv (𝓡 3) (𝓡 3) F x (Y x) : EuclideanSpace ℝ (Fin 3)) +
        s • (Y (F x) : EuclideanSpace ℝ (Fin 3)) ≠ 0) :
    (closedPiece o).closedParity X = (closedPiece o).closedParity X' := by
  obtain ⟨Y', hY's, hY'0, hY'T, hYY'⟩ := h.exists_carried hYs hY0 hY
  have hYeq : (closedPiece o).closedParity Y' = (closedPiece o).closedParity Y := by
    obtain ⟨N, -, hNc, hNY⟩ := hY'T.exists_eq_near hY o
    refine TorusManifold.closedParity_eq_of_segment (Y := closedPiece o) Y' Y hY's hYs
      fun s (y : M) => ?_
    change (1 - s) • (@_root_.id (EuclideanSpace ℝ (Fin 3)) (Y' y)) +
      s • (@_root_.id (EuclideanSpace ℝ (Fin 3)) (Y y)) ≠ 0
    by_cases hy : y ∈ range (L (Fin.last n))
    · rw [show (Y' y : EuclideanSpace ℝ (Fin 3)) = Y y from hNY y (hNc hy)]
      intro hz
      refine hY0 y ?_
      have : ((1 - s) + s) • (Y y : EuclideanSpace ℝ (Fin 3)) = 0 := by rw [add_smul]; exact hz
      rwa [sub_add_cancel, one_smul] at this
    · obtain ⟨x, rfl⟩ := h.bijective.2 y
      have hx : x ∉ range (L (Fin.last n)) := fun ⟨t, ht⟩ =>
        hy ⟨t, (h.apply_core t).symm.trans (congrArg F ht)⟩
      have key : ∀ a b c : EuclideanSpace ℝ (Fin 3), a = b → (1 - s) • b + s • c = 0 →
          (1 - s) • a + s • c = 0 := by
        rintro a b c rfl hz
        exact hz
      exact fun hz => hline x hx s (key _ _ _ (hYY' x hx) hz)
  obtain ⟨N, hN, hNc, hNX⟩ := hX.exists_eq_near hY o
  obtain ⟨N', hN', hN'c, hN'X⟩ := hX'.exists_eq_near hY'T o
  set core := range (L (Fin.last n)) with hdef
  have hcore : IsClosed core := by
    rw [hdef, L.range_eq_image_Icc (Fin.last n)]
    exact (isCompact_Icc.image (L.contMDiff _).continuous).isClosed
  -- a neighbourhood of the component carried into one
  obtain ⟨W, hW, hWc, hWN, hWN'⟩ : ∃ W : Set M, IsOpen W ∧ core ⊆ W ∧ W ⊆ N ∧
      ∀ x ∈ W, F x ∈ N' := by
    let τ := (TorusTubes.ofTube T o).tube (Fin.last n)
    have hpre : (univ : Set Circle) ×ˢ ({0} : Set ℂ) ⊆ τ ⁻¹' (N ∩ N') := by
      rintro ⟨a, w⟩ ⟨-, rfl⟩
      have : τ (a, 0) ∈ core := ⟨Complex.arg (a : ℂ), (T.core _ _).symm⟩
      exact ⟨hNc this, hN'c this⟩
    obtain ⟨U, V, -, hV, hU, hV0, hUV⟩ := generalized_tube_lemma isCompact_univ isCompact_singleton
      ((hN.inter hN').preimage τ.continuous) hpre
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV 0 (hV0 rfl)
    refine ⟨τ '' (univ ×ˢ Metric.ball 0 r),
      ((TorusTubes.ofTube T o).isOpenEmbedding_tube _).isOpenMap _
        (isOpen_univ.prod Metric.isOpen_ball), ?_, ?_, ?_⟩
    · rintro _ ⟨t, rfl⟩
      refine ⟨(Circle.exp t, 0), ⟨trivial, Metric.mem_ball_self hr⟩, ?_⟩
      show T (Fin.last n) (Complex.arg (Circle.exp t : ℂ), 0) = _
      rw [← T.core (Fin.last n) t]
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
      exact T.apply_eq_iff.2 ⟨rfl, rfl, ⟨m, by linarith⟩⟩
    · rintro _ ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
      exact (hUV ⟨hU (mem_univ a), hball hw⟩).1
    · rintro _ ⟨⟨a, w⟩, ⟨-, hw⟩, rfl⟩
      show F (T (Fin.last n) (Complex.arg (a : ℂ), w)) ∈ N'
      rcases eq_or_ne w 0 with rfl | h0
      · rw [T.core, h.apply_core]
        exact hN'c (mem_range_self _)
      · rw [h.apply_tube _ _ h0]
        set t := Complex.arg (a : ℂ) - q * Complex.arg w
        have h2 := (hUV (show (Circle.exp t, w) ∈ U ×ˢ V from ⟨hU (mem_univ _), hball hw⟩)).2
        have h3 : τ (Circle.exp t, w) = T (Fin.last n) (t, w) := by
          obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
          exact T.apply_eq_iff.2 ⟨rfl, rfl, ⟨m, by linarith⟩⟩
        exact h3 ▸ h2
  have hU : ∀ x ∈ coreᶜ, mfderiv (𝓡 3) (𝓡 3) F x (Y x) = Y' (F x) := fun x hx => hYY' x hx
  have key := hexc (Y := closedPiece o) (Y' := closedPiece o) rfl rfl F coreᶜ Wᶜ hcore.isOpen_compl
    h.bijective.1.injOn (fun x hx => h.isLocalDiffeomorphAt x hx) (fun x hx => h.preservesAt x hx)
    hW.isClosed_compl.isCompact (compl_subset_compl.2 hWc) X Y X' Y'
    (fun Z hZ => by
      rcases List.mem_pair.1 hZ with rfl | rfl
      exacts [⟨hXs, hX0⟩, ⟨hYs, hY0⟩])
    (fun Z hZ => by
      rcases List.mem_pair.1 hZ with rfl | rfl
      exacts [⟨hX's, hX'0⟩, ⟨hY's, hY'0⟩])
    (fun x hx => hNX x (hWN (not_not.1 hx)))
    (fun y hy => by
      obtain ⟨x, rfl⟩ := h.bijective.2 y
      exact hN'X _ (hWN' x (not_not.1 fun hx => hy ⟨x, hx, rfl⟩)))
    fun x hx => ⟨hXX' x hx, hU x hx⟩
  rw [hYeq] at key
  exact mul_right_cancel key

omit h

/-- Composites of turns which keep parities keep parities. -/
theorem keepsParity_comp {q' : ℤ} {F' : M → M} {c : ℂ → ℝ} (h : TubeTurn T o q F)
    (h' : TubeTurn T o q' F') (hF : KeepsParity T o F c) (hF' : KeepsParity T o F' c) :
    KeepsParity T o (F ∘ F') c := by
  intro X X' hXs hX's hX0 hX'0 hX hX' hXX'
  obtain ⟨X₁, hs, h0, hT, hc⟩ := h'.exists_carried hXs hX0 hX
  refine (hF' hXs hs hX0 h0 hX hT hc).trans (hF hs hX's h0 hX'0 hT hX' fun y hy => ?_)
  obtain ⟨x, rfl⟩ := h'.bijective.2 y
  have hx : x ∉ range (L (Fin.last n)) := fun ⟨t, ht⟩ =>
    hy ⟨t, (h'.apply_core t).symm.trans (congrArg F' ht)⟩
  refine Eq.trans ?_ (hXX' x hx)
  rw [← hc x hx, mfderiv_comp x
    ((h.isLocalDiffeomorphAt _ hy).mdifferentiableAt (by simp))
    ((h'.isLocalDiffeomorphAt x hx).mdifferentiableAt (by simp))]
  rfl

end TubeTurn

end SeibergWitten.TorsionSide

end
