/-
The absolute orientations of discs for all complex structures of a surface.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.JoinedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.LoopSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.Proofs.MarkedClasses
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.CarriedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Persistence.Proofs.NearbyDiscs
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.NearbyLinks
import Canon.Lemmas.FurtherProofs.FloerNaturality.NearbyMaps.Proofs.NearbyTriangleMaps

/-!
# Signs of discs on marked surfaces

The symmetric product of a surface is identified with that of the surface with another complex
structure by a diffeomorphism that is isotopic to the identity of the surface relative to the tori.
Paths of tamed structures lead from the complex structure of the one to that of the other.  They
carry the absolute orientations of the discs to the absolute orientations.

## Main definitions

* `RefinedNotions.SignedNaturality.CarriesSignsTo`: the signs are carried to a marked surface.

## Main results

* `RefinedNotions.SignedNaturality.carriesSignsTo_iff`: nearby marked surfaces.
* `RefinedNotions.SignedNaturality.carriesSignsTo`: the signs are carried to all marked surfaces.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
open FloerAnalysis.SymFamily FloerAnalysis.Orientation FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality FurtherProofs.ContactClass
open FarFloer.Signs FarFloer.Sutured
open FloerAnalysis.Degeneration (Cls)

noncomputable section

namespace RefinedNotions.SignedNaturality

section Joined

variable {d : ℕ} {X X' X'' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X'] [TopologicalSpace X''] [ChartedSpace (Fin d → ℂ) X'']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X')}
  {𝒥'' : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'')} {Tα Tβ : Set X} {Tα' Tβ' : Set X'}
  {Tα'' Tβ'' : Set X''} {o : CoherentOrientation 𝒥 Tα Tβ} {o' : CoherentOrientation 𝒥' Tα' Tβ'}
  {o'' : CoherentOrientation 𝒥'' Tα'' Tβ''} {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {Φ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X'}
  {Ψ : X ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X''}
  {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X'} {J'' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X''}
  {x y : ↥(Tα ∩ Tβ)} {x' y' : ↥(Tα' ∩ Tβ')} {x'' y'' : ↥(Tα'' ∩ Tβ'')}
  {φ : WhitneyClass Tα Tβ (x : X) y} {φ' : WhitneyClass Tα' Tβ' (x' : X') y'}
  {φ'' : WhitneyClass Tα'' Tβ'' (x'' : X'') y''}

/-- Signs are carried by another map if it gives the same signs at the end. -/
theorem CarriesSignOver.congr (h : CarriesSignOver o o' L Φ J' φ φ')
    (hs : ∀ (r : StripRep d X) (b : StripBorder d), r.IsOver φ →
      b.IsFraming (r.operator (L 1)) (stripSections d) (stripTargets d) (stripForms d) →
        o''.sign φ'' J'' (pushRep Ψ r) b = o'.sign φ' J' (pushRep Φ r) b) :
    CarriesSignOver o o'' L Ψ J'' φ φ'' := by
  obtain ⟨r, hr, hL, h⟩ := h
  exact ⟨r, hr, hL, fun f g σ hf hg hσ => (hs r g hr hg).trans (h f g σ hf hg hσ)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X']
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X''] in
/-- Two diffeomorphisms in a row carry a path of structures along. -/
theorem intertwines_trans_iff {Θ : X' ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ X''}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} (hΘ : Intertwines Θ J' J'') :
    Intertwines (Φ.trans Θ) J J'' ↔ Intertwines Φ J J' := by
  refine forall₃_congr fun s m v => ?_
  have hc : ∀ w, mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (Φ.trans Θ) m w =
      mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Θ (Φ m)
        (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) Φ m w) := fun w => DFunLike.congr_fun
    (mfderiv_comp m (Θ.mdifferentiable (by simp) _) (Φ.mdifferentiable (by simp) m)) w
  rw [hc, hc]
  exact ⟨fun h => mfderiv_injective Θ (Φ m) (h.trans (hΘ s _ _).symm),
    fun h => (congrArg _ h).trans (hΘ s _ _)⟩

/-- The sign depends on the representative only, not on the class over which it lies. -/
theorem sign_eq_of_isOver [T2Space X] {x y x' y' : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {φ' : WhitneyClass Tα Tβ (x' : X) y'} {r : StripRep d X} (hr : r.IsOver φ) (hr' : r.IsOver φ')
    (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X) (b : StripBorder d) :
    o.sign φ J r b = o.sign φ' J r b := by
  obtain ⟨h₁, h₂⟩ := points_eq_of_isOver hr hr'
  obtain rfl : x = x' := Subtype.ext h₁
  obtain rfl : y = y' := Subtype.ext h₂
  obtain rfl := class_eq_of_map_eq hr hr' fun _ _ => rfl
  rfl

end Joined

section Isotopies

/-- **Isotopies to two identifications** of one space with others. -/
theorem isIsotopicRel_comp_iff {E X X' : Type*} [TopologicalSpace E] [CompactSpace E] [T2Space E]
    [TopologicalSpace X] [TopologicalSpace X'] {T : Set E} {T' : Set X} (H : E ≃ₜ X) (H' : E ≃ₜ X')
    (hT : MapsTo H T T') {θ : X ≃ X'} (hθ : IsIsotopicRel T' ((H.symm.trans H').symm ∘ θ))
    {f : E → X} : IsIsotopicRel T (H'.symm ∘ θ ∘ f) ↔ IsIsotopicRel T (H.symm ∘ f) := by
  let q : E ≃ E := H.toEquiv.trans (θ.trans H'.toEquiv.symm)
  have hq : IsIsotopicRel T q := (congrArg (IsIsotopicRel T) (funext fun z =>
    H.symm_apply_apply _)).mp (hθ.conj H hT)
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine (congrArg (IsIsotopicRel T) (funext fun z => q.symm_apply_eq.2 ?_)).mp (hq.symm.comp h)
    exact congrArg (fun w => H'.symm (θ w)) (H.apply_symm_apply (f z)).symm
  · exact (congrArg (IsIsotopicRel T) (funext fun z => congrArg (fun w => H'.symm (θ w))
      (H.apply_symm_apply (f z)))).mp (hq.comp h)

/-- The identity of a surface between two marked surfaces, on the unordered tuples. -/
theorem symmetricHomeomorph_marked {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
    (X X' : MarkedSurface S) : (symmetricHomeomorph (d := d) X.map).symm.trans
      (symmetricHomeomorph X'.map) = symmetricHomeomorph (X.map.symm.trans X'.map) :=
  Homeomorph.ext fun z => by
    obtain ⟨w, rfl⟩ := (symmetricHomeomorph X.map).surjective z
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective w
    refine (congrArg (symmetricHomeomorph X'.map) (Homeomorph.symm_apply_apply _ _)).trans
      ((symmetricMap_mk _ p).trans (Eq.symm ((congrArg (symmetricHomeomorph _)
        (symmetricMap_mk _ p)).trans ((symmetricMap_mk _ _).trans ?_))))
    exact congrArg SymmetricProductSpace.mk (funext fun k => congrArg X'.map
      (X.map.symm_apply_apply _))

end Isotopies

variable {N : ℕ} {M : MultiDiagram N} {i j : Fin N} (hij : i ≠ j) {x y : M.Generator i j}

/-- The absolute orientations of the class `φ` of discs are *carried to the marked surface* `X`, by
all diffeomorphisms that are isotopic to the identity of the surface relative to `T`, and along all
paths of structures that are tamed by forms. -/
def CarriesSignsTo (T : Set (SymmetricProductSpace M.Surface M.d)) (X : MarkedSurface M.Surface)
    (φ : Cls (M.curve i) (M.curve j) x y) : Prop :=
  ∀ (Φ : SymmetricProductSpace M.Surface M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ), 𝓘(ℝ, Fin M.d → ℂ)⟯
      SymmetricProductSpace X.Carrier M.d)
    (L : ℝ → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)),
    IsIsotopicRel T ((symmetricHomeomorph X.map).symm ∘ Φ) → ContinuousOn L (Icc 0 1) →
    (∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (L τ)) → L 0 = complexPath M.d _ → Intertwines Φ (L 1) (complexPath M.d _) →
    CarriesSignOver (pairOrientation M hij) (pairOrientation (markedMulti M X) hij) L Φ
      (complexPath M.d _) φ (markedCls X φ)

variable {hij} {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface} (F : NearbyMulti Δ c)
  {φ : Cls (M.curve i) (M.curve j) x y}

/-- The tori lie off the neighbourhood of the diagonal. -/
theorem torus_subset_compl_nearDiagonal (Δ : MultiAnalyticData M) (i : Fin N) :
    torus (range ∘ M.curve i) ⊆ Δ.nearDiagonalᶜ := fun _ hz h =>
  disjoint_left.1 (Δ.disjoint_closure i) (subset_closure h) hz

/-- **Nearby marked surfaces.** -/
theorem carriesSignsTo_iff {a : ℝ}
    (ht : IsTamedPath (torus (range ∘ (markedMulti M (c 0)).curve i))
      (torus (range ∘ (markedMulti M (c 0)).curve j)) (pullbackPath (F.map a) (complexPath _ _)))
    (hs : ∀ {r : StripRep M.d (SymmetricProductSpace (c 0).Carrier M.d)} {b : StripBorder M.d},
      r.IsOver (markedCls (c 0) φ) →
      b.IsFraming (r.operator (pullbackPath (F.map a) (complexPath _ _))) (stripSections M.d)
        (stripTargets M.d) (stripForms M.d) →
      (pairOrientation (markedMulti M (c (F.time a))) hij).sign
          (x := intersectionImage (F.image_torus a i) (F.image_torus a j) _)
          (y := intersectionImage (F.image_torus a i) (F.image_torus a j) _)
          (classImage (F.image_torus a i) (F.image_torus a j) rfl rfl (markedCls (c 0) φ))
          (complexPath M.d _) (pushRep (F.map a) r) b =
        (pairOrientation (markedMulti M (c 0)) hij).sign (markedCls (c 0) φ)
          (pullbackPath (F.map a) (complexPath _ _)) r b) :
    CarriesSignsTo hij Δ.nearDiagonalᶜ (c (F.time a)) φ ↔
      CarriesSignsTo hij Δ.nearDiagonalᶜ (c 0) φ := by
  have : CompactSpace M.Surface := M.isOfType.compactSpace
  have : CompactSpace (c 0).Carrier := (markedMulti M (c 0)).isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace M.Surface M.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  set P := pullbackPath (F.map a) (complexPath M.d _) with hP
  obtain ⟨K, hK, hKc, hK0, hK1⟩ := exists_joiningPath_of_tamed ht.complex ht
  have hV : MapsTo (symmetricHomeomorph (c 0).map) Δ.nearDiagonalᶜ
      (markedMultiData (c 0) Δ).nearDiagonalᶜ := fun z hz h =>
    hz ((symmetricHomeomorph (c 0).map).injective.mem_set_image.1 h)
  have hθ := isIsotopicRel_of_isTrivialisedFamily F.isTrivialisedFamily
    (disjoint_compl_left.mono_right F.support_subset) a
  rw [← symmetricHomeomorph_marked] at hθ
  have hiso : ∀ Φ : SymmetricProductSpace M.Surface M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ),
      𝓘(ℝ, Fin M.d → ℂ)⟯ SymmetricProductSpace (c 0).Carrier M.d,
      IsIsotopicRel Δ.nearDiagonalᶜ ((symmetricHomeomorph (c (F.time a)).map).symm ∘
        Φ.trans (F.map a)) ↔
      IsIsotopicRel Δ.nearDiagonalᶜ ((symmetricHomeomorph (c 0).map).symm ∘ Φ) := fun Φ =>
    isIsotopicRel_comp_iff _ _ hV (θ := (F.map a).toEquiv) hθ
  have hoff := torus_subset_compl_nearDiagonal Δ
  have hsign : ∀ {Φ : SymmetricProductSpace M.Surface M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ),
      𝓘(ℝ, Fin M.d → ℂ)⟯ SymmetricProductSpace (c 0).Carrier M.d}
      {J : EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)},
      IsIsotopicRel Δ.nearDiagonalᶜ ((symmetricHomeomorph (c 0).map).symm ∘ Φ) →
      Intertwines Φ J P → ∀ (r : StripRep M.d (SymmetricProductSpace M.Surface M.d))
      (b : StripBorder M.d), r.IsOver φ → b.IsFraming (r.operator J) (stripSections M.d)
        (stripTargets M.d) (stripForms M.d) →
      (pairOrientation (markedMulti M (c (F.time a))) hij).sign (markedCls (c (F.time a)) φ)
          (complexPath M.d _) (pushRep (Φ.trans (F.map a)) r) b =
        (pairOrientation (markedMulti M (c 0)) hij).sign (markedCls (c 0) φ) P (pushRep Φ r) b := by
    intro Φ J h hi r b hr hb
    have h₁ := isOver_markedCls h (hoff i) (hoff j) hr
    have h₂ := isOver_markedCls ((hiso Φ).2 h) (hoff i) (hoff j) hr
    refine Eq.trans ?_ (hs h₁ ((operator_pushRep hi r).symm ▸ hb))
    rw [pushRep_trans] at h₂ ⊢
    exact sign_eq_of_isOver h₂ (isOver_pushRep (F.image_torus a i) (F.image_torus a j) rfl rfl h₁) _
      _
  have hKf : ∀ τ ∈ Icc (0 : ℝ) 1, IsFormTamed (torus (range ∘ (markedMulti M (c 0)).curve i))
      (torus (range ∘ (markedMulti M (c 0)).curve j)) (K τ) := fun τ hτ =>
    isFormTamed_of_isTamedPath (hK τ hτ)
  refine ⟨fun h Φ L hΦ hLc hL h0 hi => ?_, fun h Φ L hΦ hLc hL h0 hi => ?_⟩
  · have hi₀ : Intertwines Φ (L 1) (K 0) := hK0 ▸ hi
    have h₁ := h (Φ.trans (F.map a)) (joinedPath Φ L K) ((hiso Φ).2 hΦ)
      (continuousOn_joinedPath hi₀ hLc hKc fun τ hτ => (hKf τ hτ).1)
      (isFormTamed_joinedPath (image_torus_of_isIsotopicRel hΦ (hoff i))
        (image_torus_of_isIsotopicRel hΦ (hoff j)) hi₀ hL hKf)
      (joinedPath_zero.trans h0) (intertwines_joinedPath (hK1 ▸ intertwines_pullbackPath _ _))
    have hi₁ : Intertwines Φ (joinedPath Φ L K 1) P := by
      rw [joinedPath_one, ← hK1]
      exact (intertwines_carriedPath Φ.symm (K 1)).symm
    have h₂ := (h₁.congr fun r b hr hb => (hsign hΦ hi₁ r b hr hb).symm)
    rw [← hK1] at h₂
    exact hK0 ▸ h₂.of_joinedPath (fun r hr => isOver_markedCls hΦ (hoff i) (hoff j) hr) hK hKc hi₀
  · obtain ⟨Φ, rfl⟩ : ∃ Ψ : SymmetricProductSpace M.Surface M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ),
        𝓘(ℝ, Fin M.d → ℂ)⟯ SymmetricProductSpace (c 0).Carrier M.d, Ψ.trans (F.map a) = Φ :=
      ⟨Φ.trans (F.map a).symm, Diffeomorph.ext fun z => (F.map a).apply_symm_apply _⟩
    have hΦ := (hiso Φ).1 hΦ
    have hi := (intertwines_trans_iff (intertwines_pullbackPath (F.map a) _)).1 hi
    have hrev : MapsTo (fun τ : ℝ => 1 - τ) (Icc 0 1) (Icc 0 1) := fun τ hτ =>
      ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    have hK0' : K (1 - 1) = complexPath M.d _ := by rw [sub_self, hK0]
    have hK1' : K (1 - 0) = P := by rw [sub_zero, hK1]
    have hKc' : ContinuousOn (fun τ => K (1 - τ)) (Icc 0 1) := hKc.comp (by fun_prop) hrev
    have hi₀ : Intertwines Φ (L 1) (K (1 - 0)) := hK1' ▸ hi
    have h₁ := h Φ (joinedPath Φ L fun τ => K (1 - τ)) hΦ
      (continuousOn_joinedPath hi₀ hLc hKc' fun τ hτ => (hKf _ (hrev hτ)).1)
      (isFormTamed_joinedPath (image_torus_of_isIsotopicRel hΦ (hoff i))
        (image_torus_of_isIsotopicRel hΦ (hoff j)) hi₀ hL fun τ hτ => hKf _ (hrev hτ))
      (joinedPath_zero.trans h0) (by
        rw [joinedPath_one, ← hK0']
        exact (intertwines_carriedPath Φ.symm (K (1 - 1))).symm)
    rw [← hK0'] at h₁
    exact (h₁.of_joinedPath (fun r hr => isOver_markedCls hΦ (hoff i) (hoff j) hr)
      (fun τ hτ => hK _ (hrev hτ)) hKc' hi₀).congr fun r b hr hb => by
        rw [hK1']
        exact hsign hΦ hi r b hr hb

/-- Near each time of a smooth curve of marked surfaces the signs are carried to all or to none. -/
theorem eventually_carriesSignsTo_iff (Δ : MultiAnalyticData M)
    (hc : IsSurfaceFamily univ fun t => (c t).map) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀, (CarriesSignsTo hij Δ.nearDiagonalᶜ (c t) φ ↔
      CarriesSignsTo hij Δ.nearDiagonalᶜ (c t₀) φ) := by
  obtain ⟨F⟩ := nonempty_nearbyMulti (Δ := Δ) (c := fun s => c (t₀ + s))
    (hc.comp (c := fun s => t₀ + s) (by fun_prop) (mapsTo_univ _ _))
  have he : Function.Injective ![i, j] := by
    rintro k l h
    fin_cases k <;> fin_cases l <;> simp_all
  have H := F.areMovingFamilies he
  have h01 : (0 : Fin 2) < 1 := by decide
  have hcp (a : ℝ) := ((markedMultiData (c (t₀ + F.time a)) Δ).pairData i j
    hij).toNearlySymmetricData.isPath_complexStructurePath
  have key := F.eventually_of (Q := fun s => CarriesSignsTo hij Δ.nearDiagonalᶜ (c (t₀ + s)) φ ↔
    CarriesSignsTo hij Δ.nearDiagonalᶜ (c (t₀ + 0)) φ) (by
      filter_upwards [eventually_sign_eq H h01 ((F.eventually_isTamedPath hij).mono
        fun a ha => ha _ (hcp a)) (fun a => isTamedPath_of_isPath (hcp a))
        (x := markedPoint M _ i j x) (y := markedPoint M _ i j y) (markedCls (c (t₀ + 0)) φ),
        F.eventually_isTamedPath hij] with a hs ht
      exact carriesSignsTo_iff F (ht _ (hcp a)) (hs _ _ _ _ _ _))
  have h := ((continuous_sub_right t₀).tendsto' t₀ 0 (sub_self t₀)).eventually key
  simpa only [add_sub_cancel, add_zero] using h

/-- The signs are carried to the surface itself. -/
theorem carriesSignsTo_refl (Δ : MultiAnalyticData M) :
    CarriesSignsTo hij Δ.nearDiagonalᶜ (MarkedSurface.refl M.Surface) φ := by
  intro Φ L hΦ hLc hL h0 hi
  have hsm := isSmoothFamily_curve M
  have hoff := torus_subset_compl_nearDiagonal Δ
  obtain ⟨G, hG, hf, hG0, hG1⟩ := hΦ
  have hG1' : ∀ z, G 1 z = Φ z := fun z => (hG1 z).trans
    ((Homeomorph.symm_apply_eq _).2 (SymmetricProductSpace.map_id' _).symm)
  have hfix : ∀ z ∈ Δ.nearDiagonalᶜ, Φ z = z := fun z hz =>
    (hG1' z).symm.trans ((hf 1 (right_mem_Icc.2 zero_le_one)).2 z hz)
  have hΦ' : IsIsotopicRel (torus (range ∘ M.curve i) ∪ torus (range ∘ M.curve j)) Φ :=
    ⟨G, hG, fun τ hτ => ⟨(hf τ hτ).1, fun z hz => (hf τ hτ).2 z
      (union_subset (hoff i) (hoff j) hz)⟩, hG0, hG1'⟩
  have him : ∀ i, Φ '' torus (range ∘ M.curve i) = torus (range ∘ M.curve i) := fun i =>
    (image_congr fun z hz => hfix z (hoff i hz)).trans (image_id' _)
  refine (carriesSignOver_of_loop (hsm i) (hsm j) (M.transverse i j hij) hLc hL φ h0 hΦ' ?_
    hi).congr fun r b hr _ => ?_
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhdsSet.2 (union_subset
      (disjoint_left.1 (Δ.disjoint_closure i).symm) (disjoint_left.1 (Δ.disjoint_closure j).symm))]
      with z hz
    exact hfix z fun h => hz (subset_closure h)
  · have hx := hfix x.1 (hoff i x.2.1)
    have hy := hfix y.1 (hoff i y.2.1)
    refine sign_eq_of_isOver (o := pairOrientation M hij)
      (isOver_markedCls ⟨G, hG, hf, hG0, hG1⟩ (hoff i) (hoff j) hr) ?_ _ _
    exact classImage_eq_self hΦ' (him i) (him j) hx hy φ ▸ isOver_pushRep (him i) (him j) hx hy hr

/-- **The signs are carried to all marked surfaces.** -/
theorem carriesSignsTo (Δ : MultiAnalyticData M) (X : MarkedSurface M.Surface) :
    CarriesSignsTo hij Δ.nearDiagonalᶜ X φ := by
  have hc : IsSurfaceFamily univ fun t => (X.cone t).map :=
    (MarkedSurface.isSurfaceFamily_cone (X := fun _ : ℝ => X) (X.isSurfaceFamily_const univ)).comp
      (c := fun t : ℝ => ((0 : ℝ), t)) (by fun_prop) fun _ _ => ⟨mem_univ _, mem_univ _⟩
  have e := ((IsLocallyConstant.iff_eventually_eq _).2 fun t₀ =>
    (eventually_carriesSignsTo_iff (hij := hij) (φ := φ) Δ hc t₀).mono fun t h =>
      propext h).apply_eq_of_preconnectedSpace 1 0
  rw [X.cone_zero, X.cone_one] at e
  exact e ▸ carriesSignsTo_refl Δ

end RefinedNotions.SignedNaturality
