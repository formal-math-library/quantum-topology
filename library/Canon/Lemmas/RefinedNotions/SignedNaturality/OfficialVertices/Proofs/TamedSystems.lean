/-
Systems of orientations of two vertices of one diagram, carried along tamed structures.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.CarriedSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.FormTamed.Proofs.MarkedSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.ImageSystems
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnSteps
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators

/-!
# Systems carried between vertices

Two vertices with one embedded diagram have two complex structures on the surface.  A system of
orientations of the first one is carried to one of the second one along a path of tamed structures.
Then both have the absolute signs or none, and the signs of their generators correspond under the
signs with which the discs are carried.

## Main results

* `RefinedNotions.SignedNaturality.HasCarriedSigns.hasAbsoluteSigns_iff_of_isTransportAlong`: two
  families of circles.
* `RefinedNotions.SignedNaturality.IsCarrySign.isAbsolute_iff_of_isTransportedImage`,
  `RefinedNotions.SignedNaturality.IsCarrySign.mul_eq_of_isTransportedImage`: vertices.
-/

open Set HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality StatementNotions
open FloerAnalysis.Orientation FarFloer.ContactIndependence FarFloer.Signs
open FloerAnalysis.Degeneration (Gen Cls)
open FloerAnalysis.Isotopy (isDiagramFamily_lower isDiagramFamily_upper withCircles)
open FurtherProofs.ContactClass (IsIsotopicRel)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

/-- **Systems that are carried along tamed structures** between two complex structures of a surface
have the absolute signs together. -/
theorem HasCarriedSigns.hasAbsoluteSigns_iff_of_isTransportAlong {N : ℕ} {M : MultiDiagram N}
    (Δ : MultiAnalyticData M) {i j : Fin N} (hij : i ≠ j) {Z : MarkedSurface M.Surface}
    {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
    {d' : ℕ} {a' b' : Fin d' → Circle → S'} {κ : Z.Carrier → S'}
    {η : (markedMulti M Z).Generator i j → ℤˣ} {χ : ClassCharacter M.Surface M.d}
    {χ₁ : ClassCharacter Z.Carrier M.d} {χ' : ClassCharacter S' d'}
    (H : HasCarriedSigns κ ((markedMulti M Z).curve i) ((markedMulti M Z).curve j) χ₁ η a' b' χ')
    (hχ : ∀ {x y : M.Generator i j} (φ : Cls (M.curve i) (M.curve j) x y),
      χ₁.disc (markedCls Z φ) = χ.disc φ)
    {ha' : IsSmoothFamily a'} {hb' : IsSmoothFamily b'} {hab' : Crosses a' b'}
    {𝒥 𝒥₀ : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    {𝒥' : Set (EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d'))}
    {o : CoherentOrientation 𝒥 (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))}
    {O : CoherentOrientation 𝒥₀ (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))}
    {o' : CoherentOrientation 𝒥' (torus (range ∘ a')) (torus (range ∘ b'))}
    (h𝒥 : ∀ J ∈ 𝒥, IsTamedPath (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j)) J)
    (hj : AreJoinedPaths 𝒥)
    (h𝒥' : ∀ J ∈ 𝒥', IsTamedPath (torus (range ∘ a')) (torus (range ∘ b')) J)
    (hj' : AreJoinedPaths 𝒥')
    {Φ : SymmetricProductSpace M.Surface M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ), 𝓘(ℝ, Fin d' → ℂ)⟯
      SymmetricProductSpace S' d'}
    (hΦ : ∀ Φ₁ : SymmetricProductSpace M.Surface M.d → SymmetricProductSpace Z.Carrier M.d,
      (∀ q q₁, Carries κ q₁ (Φ q) → Φ₁ q = q₁) →
        IsIsotopicRel Δ.nearDiagonalᶜ ((symmetricHomeomorph Z.map).symm ∘ Φ₁))
    {L : ℝ → EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin d' → ℂ) (SymmetricProductSpace S' d')} (h₀ : L 0 ∈ 𝒥)
    (hL : IsTransportAlong L o O) (hi : IsImageOrientation Φ (L 1) J' O o')
    {G : Set (M.Generator i j)} {G' : Set (Gen a' b')} {ε : M.Generator i j → ℤˣ}
    {ε' : Gen a' b' → ℤˣ}
    (hG : ∀ x x', Carries κ (markedPoint M Z i j x).1 x'.1 →
      (x ∈ G ↔ x' ∈ G') ∧ ε' x' = η (markedPoint M Z i j x) * ε x) :
    HasAbsoluteSigns (isSmoothFamily_curve M i) (isSmoothFamily_curve M j) (M.transverse i j hij) o
      χ G ε ↔ HasAbsoluteSigns ha' hb' hab' o' χ' G' ε' := by
  obtain @⟨a', b', χ', τ, rfl, H₁, H₂, hα, hβ, h⟩ := H
  have hoff := torus_subset_compl_nearDiagonal Δ
  have key : ∀ {x y : M.Generator i j} (φ : Cls (M.curve i) (M.curve j) x y) {u u' : ℤˣ},
      (∀ (r : StripRep M.d (SymmetricProductSpace M.Surface M.d)) (f : StripBorder M.d),
        r.IsOver φ → f.IsFraming (r.operator (L 0)) (stripSections M.d) (stripTargets M.d)
          (stripForms M.d) → o.sign φ (L 0) r f = u * (pairOrientation M hij).sign φ (L 0) r f) →
      (∀ (r : StripRep M.d (SymmetricProductSpace S' M.d)) (g : StripBorder M.d),
        r.IsOver (hα.cls hβ _ _ (markedCls Z φ)) → g.IsFraming (r.operator J') (stripSections M.d)
          (stripTargets M.d) (stripForms M.d) →
        o'.sign (hα.cls hβ _ _ (markedCls Z φ)) J' r g =
          u' * (discOrientation ha' hb' hab').sign (hα.cls hβ _ _ (markedCls Z φ)) J' r g) →
      u' * (η (markedPoint M Z i j x) * η (markedPoint M Z i j y) *
        (χ₁.disc (markedCls Z φ) * χ'.disc (hα.cls hβ _ _ (markedCls Z φ)))) = u :=
    fun {x y} φ {u u'} hu hu' => (h (markedCls Z φ)).mul_eq_of_isTransportAlong hL hi (h𝒥 _ h₀)
      (h𝒥' _ hi.mem') (fun Φ₁ hΦ₁ => ⟨fun r hr => isOver_markedCls (hΦ Φ₁ hΦ₁) (hoff i) (hoff j) hr,
        fun K hKc hK hK₀ hKi => carriesSignsTo Δ Z Φ₁ K (hΦ Φ₁ hΦ₁) hKc hK hK₀ hKi⟩) hu hu'
  have hG' : ∀ x, (x ∈ G ↔ hα.gen hβ (markedPoint M Z i j x) ∈ G') ∧
      ε' (hα.gen hβ (markedPoint M Z i j x)) = η (markedPoint M Z i j x) * ε x := fun x =>
    hG x _ ((Conjugation.carries_iff_eq τ.toHomeomorph _ _).2 rfl)
  refine ⟨fun ho x' hx' y' hy' φ' J hJ r β hr hβ₀ => ?_, fun ho x hx y hy φ J hJ r β hr hβ₀ => ?_⟩
  · obtain ⟨x₁, rfl⟩ := (hα.gen hβ).surjective x'
    obtain ⟨y₁, rfl⟩ := (hα.gen hβ).surjective y'
    obtain ⟨x, rfl⟩ := (markedPoint M Z i j).surjective x₁
    obtain ⟨y, rfl⟩ := (markedPoint M Z i j).surjective y₁
    obtain ⟨φ₁, rfl⟩ := (hα.cls hβ _ _).surjective φ'
    obtain ⟨φ, rfl⟩ := (markedCls Z).surjective φ₁
    obtain ⟨u, hu⟩ := exists_absoluteRatio ha' hb' hab' o' h𝒥' hj' (hα.cls hβ _ _ (markedCls Z φ))
    have e := key φ (ho x ((hG' x).1.2 hx') y ((hG' y).1.2 hy') φ (L 0) h₀)
      fun r g hr hg => hu J' r hi.mem' hr g hg
    rw [hχ] at e
    refine (hu J r hJ hr β hβ₀).trans (congrArg (fun u : ℤˣ => (u : ℤ) * _) ?_)
    rw [(hG' x).2, (hG' y).2]
    exact (by decide : ∀ u p q c c' e f : ℤˣ, u * (p * q * (c * c')) = e * f * c →
      u = p * e * (q * f) * c') _ _ _ _ _ _ _ e
  · obtain ⟨u, hu⟩ := exists_absoluteRatio (isSmoothFamily_curve M i) (isSmoothFamily_curve M j)
      (M.transverse i j hij) o h𝒥 hj φ
    have e := key φ (fun r f hr hf => hu (L 0) r h₀ hr f hf) (ho _ ((hG' x).1.1 hx) _
      ((hG' y).1.1 hy) _ J' hi.mem')
    rw [hχ, (hG' x).2, (hG' y).2] at e
    refine (hu J r hJ hr β hβ₀).trans (congrArg (fun u : ℤˣ => (u : ℤ) * _) (e.symm.trans ?_))
    exact (by decide : ∀ p q c c' e f : ℤˣ, p * e * (q * f) * c' * (p * q * (c * c')) =
      e * f * c) _ _ _ _ _ _

section Vertices

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations} {hd : 0 < n.diagram.genus + 1 - 1}
  {hd' : 0 < n'.diagram.genus + 1 - 1} {W : C(n.diagram.Surface, Circle)}
  {W' : C(n'.diagram.Surface, Circle)} {ε : n.diagram.Generator → ℤˣ}
  {ε' : n'.diagram.Generator → ℤˣ} {k : n.diagram.Surface ≃ₜ n'.diagram.Surface}
  {Φ : n.diagram.SymProduct ≃ₘ^∞⟮𝓘(ℝ, Fin (n.diagram.genus + 1 - 1) → ℂ),
    𝓘(ℝ, Fin (n'.diagram.genus + 1 - 1) → ℂ)⟯ n'.diagram.SymProduct}
  {Ψ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  {Z : MarkedSurface (AnalyticBridge.pointed n.diagram hd).Surface} {η : n.diagram.Generator → ℤˣ}
  (hη : IsCarrySign (withCircles (isDiagramFamily_lower (AnalyticBridge.pointed n.diagram hd))
      (isDiagramFamily_upper _) (AnalyticBridge.pointed n.diagram hd).crosses)
    (withCircles (isDiagramFamily_lower (AnalyticBridge.pointed n'.diagram hd'))
      (isDiagramFamily_upper _) (AnalyticBridge.pointed n'.diagram hd').crosses) Ψ Z
    (ownSurface n' hd') W W' η) (hΨ : ∀ p, Ψ p = k p)
  (hk : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram k)
  (hΦ : IsIdentificationOver k Φ) (hi : IsTransportedImage Φ n.path n'.path o o')
include hη hΨ hk hΦ hi

/-- **Vertices with one embedded diagram**: systems that are carried along tamed structures have the
absolute signs together. -/
theorem IsCarrySign.isAbsolute_iff_of_isTransportedImage
    (hε : ∀ (x : n.diagram.Generator) (x' : n'.diagram.Generator), Carries k x.1 x'.1 →
      ε' x' = η x * ε x) :
    IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε ↔
      IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε' := by
  obtain ⟨κ, hκ, H⟩ := hη
  obtain ⟨L, O, hL₀, hL, hI⟩ := hi
  let D := AnalyticBridge.pointed n.diagram hd
  let M := twoFamilies D
  let Δ : MultiAnalyticData M := twoFamiliesData (AnalyticBridge.data n.diagram hd)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hg : 0 < n.diagram.genus := by omega
  have hg' : 0 < n'.diagram.genus := by omega
  have hZ : ∀ q : n.diagram.SymProduct,
      Carries Z.map.toHomeomorph q (symmetricHomeomorph Z.map q) := fun q => by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective q
    exact ⟨p, .refl _, rfl, (symmetricMap_mk Z.map p).symm⟩
  have hκ₁ : κ ∘ Z.map.toHomeomorph = k := funext fun p => (hκ p).trans (hΨ p)
  have hκ₂ : k ∘ Z.map.toHomeomorph.symm = κ := funext fun p => by
    rw [← hκ₁]
    exact congrArg κ (Z.map.toHomeomorph.apply_symm_apply p)
  refine H.hasAbsoluteSigns_iff_of_isTransportAlong (M := M) (i := 0) (j := 1) Δ h01
    (χ := classTwist W {n.diagram.lower}) (fun φ => ?_) (fun _ => isTamedPath_data hd)
    (fun _ h₀ _ h₁ => exists_joiningPath n.diagram hg h₀ h₁) (fun _ => isTamedPath_data hd')
    (fun _ h₀ _ h₁ => exists_joiningPath n'.diagram hg' h₀ h₁) (fun Φ₁ hΦ₁ => ?_)
    (hL₀ ▸ n.mem_generic.1) hL hI fun x x' hx => ?_
  · exact disc_classTwist_markedCls (M := M) (i := 0) (j := 1) Z W (A := {D.lower})
      (A' := {(markedDiagram D Z).lower}) (iff_of_true rfl rfl)
      (iff_of_false (upper_ne_lower D) (upper_ne_lower (markedDiagram D Z))) φ
  · obtain ⟨G, hG, hGT, hG₀, hG₁⟩ := hΦ
    refine ⟨G, hG, fun τ hτ => ⟨(hGT τ hτ).1, fun x hx => (hGT τ hτ).2 x ?_⟩, hG₀, fun x => ?_⟩
    · have : connectedComponentIn n.diagram.nearDiagonal x = ∅ := connectedComponentIn_eq_empty hx
      exact this ▸ empty_disjoint _
    · exact ((Homeomorph.symm_apply_eq _).2 (hΦ₁ _ _ (hκ₂ ▸ (hZ _).symm.trans (hG₁ x)))).symm
  · have hx' : Carries k x.1 x'.1 := hκ₁ ▸ (hZ x.1).trans hx
    exact ⟨⟨mem_spinGenerators_of_carries hk hx',
      mem_spinGenerators_of_carries (isImageDiagram_symm hk) hx'.symm⟩, (hε x x' hx').trans
        (congrArg (η · * ε x) ((markedGenerator D Z).symm_apply_apply x).symm)⟩

/-- So the signs of the generators of two systems with the absolute signs correspond. -/
theorem IsCarrySign.mul_eq_of_isTransportedImage
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) ε)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) ε')
    {x y : n.diagram.Generator} {x' y' : n'.diagram.Generator}
    (hx : x ∈ n.diagram.spinGenerators s) (hy : y ∈ n.diagram.spinGenerators s)
    (hxx : Carries k x.1 x'.1) (hyy : Carries k y.1 y'.1) :
    η x * (ε x * ε' x') = η y * (ε y * ε' y') := by
  choose v hv using exists_carries (isImageDiagram_symm hk)
  have hvx : ∀ {x x'}, Carries k x.1 x'.1 → v x' = x := fun h =>
    Subtype.ext (Carries.unique (hv _) h.symm)
  have e := ((hη.isAbsolute_iff_of_isTransportedImage hΨ hk hΦ hi
    (ε' := fun x' => η (v x') * ε (v x')) fun x x' hx => by rw [hvx hx]).1 h).mul_eq_mul h' hd'
      (mem_spinGenerators_of_carries hk hxx hx) (mem_spinGenerators_of_carries hk hyy hy)
  rwa [hvx hxx, hvx hyy, mul_assoc, mul_assoc] at e

end Vertices

end RefinedNotions.SignedNaturality
