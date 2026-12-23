/-
The signs of generators with a crossing added, on an official stabilisation and on a surface with a
torus.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.CarriedSigns.Proofs.AppendedCircles
import Canon.Lemmas.RefinedNotions.SignedNaturality.CircleGroups.Proofs.CarriedPaths
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.Proofs.CrossingMaps
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.OwnComplexes
import Canon.Lemmas.RefinedNotions.SignedNaturality.OfficialVertices.Proofs.Stabilisations

/-!
# Signs of generators with a crossing added

An official stabilisation adds a crossing to the generators of a vertex, and so does a torus in the
place of a disc of a surface.  Diffeomorphisms carry the vertices to the surface and to that with
the torus, up to signs of the generators.  With the signs of the official systems and those of the
last crossings these signs are the same for all generators of a structure.

## Main result

* `RefinedNotions.SignedNaturality.crossingSigns_mul_eq`: the signs.
-/

open Set Metric HeegaardFloer FloerAnalysis FloerAnalysis.Stab FurtherTheory.FloerNaturality
open FloerTheory.ConjugationDegree (points_of_appendsCrossing)
open FarFloer.ContactIndependence Supplements.ContactIndependence FurtherProofs.FloerNaturality
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff

noncomputable section

namespace RefinedNotions.SignedNaturality

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X .hat s}
  {o : n.diagram.Orientations} {o' : n'.diagram.Orientations}
  {K : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {k : K.ConnectedSum ε ≃ₜ n'.diagram.Surface}
  {hd : 0 < n.diagram.genus + 1 - 1} {hd' : 0 < n'.diagram.genus + 1 - 1}
  {W : C(n.diagram.Surface, Circle)} {W' : C(n'.diagram.Surface, Circle)}
  {E : PointedDiagram} {N : NeckPlace E} {c : BoundaryCoordinates E.Surface 1} {l : ℝ}
  {hc : IsShrunkCoordinate c N.coord l} {u : C(E.Surface, Circle)} {u' : C(ModelSurface c, Circle)}
  {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  {ψ' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface}
  {a b : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hx : CurveFamily.Crosses a b} {Z : MarkedSurface E.Surface}
  {ha' : IsDiagramFamily (N.model hc) (N.addCircle hc a torusLower)}
  {hb' : IsDiagramFamily (N.model hc) (N.addCircle hc b torusUpper)}
  {hx' : CurveFamily.Crosses (N.addCircle hc a torusLower) (N.addCircle hc b torusUpper)}
  {Z' : MarkedSurface (N.model hc).Surface}

/-- **The signs of the generators** `x × {p}`: those of the official systems, those with which the
absolute systems are carried to the surface `E` and to that with a torus, and those of the last
crossings have the same product for all generators of the structure. -/
theorem crossingSigns_mul_eq (hp : K.IsPlacedBy ε n'.diagram J' k)
    (hgen : n'.diagram.genus = n.diagram.genus + 1) (hi : IsStabilisedOrientation K ε k o o')
    (hm : N.Misses a) (hm' : N.Misses b) {μ : n.diagram.Generator → ℤˣ}
    {μ' : n'.diagram.Generator → ℤˣ}
    (h : IsAbsolute o (classTwist W {n.diagram.lower}) (n.diagram.spinGenerators s) μ)
    (h' : IsAbsolute o' (classTwist W' {n'.diagram.lower}) (n'.diagram.spinGenerators s) μ')
    (hold : ∀ x, ψ x ∉ K.chart.symm '' ball 0 1 → ψ' (oldMap c x) = k (K.oldPart ε (ψ x)))
    (hlower : ψ' '' (newMap c '' range torusLower) = k '' (K.newPart ε '' range K.lowerCircle))
    (hupper : ψ' '' (newMap c '' range torusUpper) = k '' (K.newPart ε '' range K.upperCircle))
    (hu : ∀ x ∉ (c.coord 0).source, u' (oldMap c x) = u x)
    (hu' : ∀ y ∉ (torusCoordinates.coord 0).source, u' (newMap c y) = 1)
    (hr : IsCarriedDiagram (AnalyticBridge.pointed n.diagram hd) (withCircles ha hb hx) ψ.symm)
    (hq : IsCarriedDiagram (AnalyticBridge.pointed n'.diagram hd') (withCircles ha' hb' hx')
      ψ'.symm) {η : n.diagram.Generator → ℤˣ} {η' : n'.diagram.Generator → ℤˣ}
    (hη : IsCarrySign (AnalyticBridge.pointed n.diagram hd) (withCircles ha hb hx) ψ.symm
      (ownSurface n hd) Z W u η)
    (hη' : IsCarrySign (AnalyticBridge.pointed n'.diagram hd') (withCircles ha' hb' hx') ψ'.symm
      (ownSurface n' hd') Z' W' u' η') {x y : n.diagram.Generator} {x' y' : n'.diagram.Generator}
    (hx₀ : x ∈ n.diagram.spinGenerators s) (hy₀ : y ∈ n.diagram.spinGenerators s)
    (hxx : K.AppendsCrossing ε k x.1 x'.1) (hyy : K.AppendsCrossing ε k y.1 y'.1) :
    μ x * μ' x' * η x * η' x' * markedSign (withCircles ha' hb' hx') Z' (hq.generatorEquiv x') =
      μ y * μ' y' * η y * η' y' *
        markedSign (withCircles ha' hb' hx') Z' (hq.generatorEquiv y') := by
  obtain ⟨κ, hκ, H⟩ := hη
  obtain ⟨κ', hκ', H'⟩ := hη'
  have hg : 0 < n.diagram.genus := by omega
  have : NeZero (n.diagram.genus + 1 - 1) := ⟨hd.ne'⟩
  obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators n.diagram hx₀ hy₀
  obtain ⟨f, l, φ₁, φ', κ₁, r, r', β, -, -, hr₁, hr₁', hP⟩ := hasProducts hp hgen hg hxx hyy φ
  choose F hF using exists_appendsCrossing (K := K) (ε := ε) (h := k) hgen
  have hs : ∀ {x : n.diagram.Generator} {x' : n'.diagram.Generator},
      K.AppendsCrossing ε k x.1 x'.1 → x ∈ n.diagram.spinGenerators s →
        x' ∈ n'.diagram.spinGenerators s := fun h hx =>
    FurtherProofs.CrossingClass.mem_spinGenerators_of_appendsCrossing hp h hx
  have e₁ := h x hx₀ y hy₀ φ₁ _ (AnalyticBridge.data n.diagram hd).isPath_complexStructurePath r β
    hr₁ hP.isFraming
  have e₂ := h' x' (hs hxx hx₀) y' (hs hyy hy₀) φ' _
    (AnalyticBridge.data n'.diagram hd').isPath_complexStructurePath r' _ hr₁' hP.isFraming_extend
  have H₁ : HasCarriedSigns (S := n.diagram.Surface) κ n.diagram.lower n.diagram.upper
      (classTwist W {n.diagram.lower}) η (markedDiagram (withCircles ha hb hx) Z).lower
      (markedDiagram (withCircles ha hb hx) Z).upper (classTwist (u.comp
        (Z.map.symm.toHomeomorph : C(Z.Carrier, E.Surface)))
          {(markedDiagram (withCircles ha hb hx) Z).lower}) := by
    have e : η ∘ (markedGenerator (AnalyticBridge.pointed n.diagram hd) (ownSurface n hd)).symm =
        η := funext fun x => congrArg η ((Equiv.symm_apply_eq _).2 (markedGenerator_own hd x).symm)
    rw [e] at H
    exact H
  have H₂ : HasCarriedSigns (S := n'.diagram.Surface) κ' n'.diagram.lower n'.diagram.upper
      (classTwist W' {n'.diagram.lower}) η' (markedDiagram (withCircles ha' hb' hx') Z').lower
      (markedDiagram (withCircles ha' hb' hx') Z').upper (classTwist (u'.comp
        (Z'.map.symm.toHomeomorph : C(Z'.Carrier, (N.model hc).Surface)))
          {(markedDiagram (withCircles ha' hb' hx') Z').lower}) := by
    have e : η' ∘ (markedGenerator (AnalyticBridge.pointed n'.diagram hd')
        (ownSurface n' hd')).symm = η' := funext fun x =>
      congrArg η' ((Equiv.symm_apply_eq _).2 (markedGenerator_own hd' x).symm)
    rw [e] at H'
    exact H'
  have hFx : ∀ {x : n.diagram.Generator} {x' : n'.diagram.Generator},
      K.AppendsCrossing ε k x.1 x'.1 → F x.1 = x'.1 := fun {x x'} hx => SymmetricProductSpace.ext
    ((points_of_appendsCrossing (hF _)).trans (points_of_appendsCrossing hx).symm)
  have hz : ∀ x', Carries κ' x'.1
      (markedGenerator (withCircles ha' hb' hx') Z' (hq.generatorEquiv x')).1 := fun x' => by
    have := carries_markedGenerator hq hκ' x'
    rwa [markedGenerator_own hd' x'] at this
  have hcirc : ∀ {γ : CircleFamily E} {δ : Fin (n.diagram.genus + 1 - 1) → Circle →
      n.diagram.Surface}, (range fun i => range (ψ.symm ∘ δ i)) = range (range ∘ γ) →
      (∀ i, range (δ i) ⊆ (⋃ i, range (n.diagram.lower i)) ∪ ⋃ i, range (n.diagram.upper i)) →
        ∀ i t, ψ (γ i t) ∉ K.chart.symm '' closedBall 0 1 := fun {γ δ} h hδ i t => by
    obtain ⟨j, hj⟩ := h.ge (mem_range_self i)
    obtain ⟨s, hs⟩ := hj.ge (mem_range_self t)
    refine FloerTheory.NaturalityStabilisation.notMem_disc (hδ j ⟨s, ?_⟩)
    exact (ψ.apply_symm_apply _).symm.trans (congrArg ψ hs)
  have hcl := hcirc hr.lower fun i q hq => Or.inl (mem_iUnion.2 ⟨i, hq⟩)
  have hcu := hcirc hr.upper fun i q hq => Or.inr (mem_iUnion.2 ⟨i, hq⟩)
  have hae : ∀ {γ : CircleFamily E} {α : Circle → AngleTorus},
      (∀ i t, ψ (γ i t) ∉ K.chart.symm '' closedBall 0 1) → ∀ i t p, κ p = Z.map (γ i t) →
        Z'.map (N.addCircle hc γ α i.castSucc t) = κ' (placedPart k p) := fun {γ α} h i t p hp => by
    obtain rfl : p = ψ (γ i t) := (ψ.apply_symm_apply p).symm.trans
      (congrArg ψ (Z.map.injective ((hκ p).symm.trans hp)))
    refine Eq.trans (congrArg Z'.map ?_) (hκ' _).symm
    refine (congrFun (Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) _ _ i) t).trans ?_
    exact (ψ'.symm_apply_apply _).symm.trans (congrArg ψ'.symm (hold _ fun h' =>
      h i t (image_mono ball_subset_closedBall h')))
  have hA : ∀ {γ : CircleFamily E} {α : Circle → AngleTorus} {β : Circle → K.Torus},
      ψ' '' (newMap c '' range α) = k '' (K.newPart ε '' range β) →
        range (Z'.map ∘ N.addCircle hc γ α (Fin.last E.d)) = κ' '' (k ∘ K.newPart ε '' range β) :=
    fun {γ α β} h => by
    have h1 : N.addCircle hc γ α (Fin.last E.d) = newMap c ∘ α := Fin.snoc_last _ _
    have h2 : ∀ B : Set (ModelSurface c), κ' '' (ψ' '' B) = Z'.map '' B := fun B =>
      (image_image _ _ _).trans (image_congr fun q _ => (hκ' _).trans
        (congrArg Z'.map (ψ'.symm_apply_apply q)))
    rw [h1, image_comp k, ← h, h2]
    exact (range_comp Z'.map (newMap c ∘ α)).trans (congrArg _ (range_comp _ _))
  have hWa : ∀ {γ : CircleFamily E} {α : Circle → AngleTorus}, N.Misses γ → ∀ i t,
      u' (Z'.map.symm (Z'.map (N.addCircle hc γ α i.castSucc t))) =
        u (Z.map.symm (Z.map (γ i t))) := fun {γ α} h i t => by
    rw [Z'.map.symm_apply_apply, Z.map.symm_apply_apply]
    refine (congrArg u' (congrFun (Fin.snoc_castSucc (α := fun _ => Circle → ModelSurface c) _ _ i)
      t)).trans (hu _ fun h' => h i t ((hc.mem_source _).1 h').1)
  have hWc : u' (Z'.map.symm (κ' (k (K.newPart ε K.crossing)))) = 1 := by
    have h1 : K.crossing ∈ range K.lowerCircle := (K.inter_eq.ge rfl).1
    obtain ⟨_, ⟨_, ⟨t, rfl⟩, rfl⟩, ht⟩ := hlower.ge (mem_image_of_mem k (mem_image_of_mem _ h1))
    refine (congrArg (fun q => u' (Z'.map.symm q)) ((hκ' _).trans (congrArg Z'.map
      ((congrArg ψ'.symm ht.symm).trans (ψ'.symm_apply_apply _))))).trans ?_
    exact (congrArg u' (Z'.map.symm_apply_apply _)).trans (hu' _ (mk_notMem_torusCoord_source t).1)
  have e₃ := sign_extendBorder_eq (d₁ := E.d) (isAppendedPair_placedPart hp) H₁ H₂
    (upper_ne_lower (markedDiagram (withCircles ha hb hx) Z))
    (upper_ne_lower (markedDiagram (withCircles ha' hb' hx') Z')) (hae hcl) (hae hcu) (hA hlower)
    (hA hupper) (hWa hm) (hWa hm') hWc (F := F) (fun x _ => points_of_appendsCrossing (hF x))
    (isTamedPath_data hd (AnalyticBridge.data n.diagram hd).isPath_complexStructurePath)
    (isTamedPath_data hd' (AnalyticBridge.data n'.diagram hd').isPath_complexStructurePath)
    (isSmoothFamily_diagram n.diagram).1 (isSmoothFamily_diagram n.diagram).2.1
    (isSmoothFamily_diagram n.diagram).2.2 (isSmoothFamily_diagram n'.diagram).1
    (isSmoothFamily_diagram n'.diagram).2.1 (isSmoothFamily_diagram n'.diagram).2.2 (hFx hxx)
    (hFx hyy) hr₁ hr₁' (hP.isBorderImage hp hr₁ hF) hP.isSplitOff hP.isFraming hP.isFraming_extend
    (hz x') (hz y')
  have e := e₂.symm.trans ((hP.sign_eq hi hxx hyy hr₁ hr₁').trans e₁)
  rw [e₃, ← mul_assoc, ← Units.val_mul] at e
  have h0 := (discOrientation (isSmoothFamily_diagram n.diagram).1
    (isSmoothFamily_diagram n.diagram).2.1 (isSmoothFamily_diagram n.diagram).2.2).sign_eq_one_or φ₁
      _ r β (isTamedPath_data hd (AnalyticBridge.data n.diagram hd).isPath_complexStructurePath) hr₁
      hP.isFraming
  have e' := (by decide : ∀ m m' v v' t t' w : ℤˣ, m' * v' * (t * v * (t' * v') * w) = m * v →
    m * m' * t * t' * w = 1) _ _ _ _ _ _ _
      (Units.ext (mul_right_cancel₀ (fun h1 => h0.elim (fun h2 => one_ne_zero (h2.symm.trans h1))
        fun h2 => (by decide : (-1 : ℤ) ≠ 0) (h2.symm.trans h1)) e))
  rw [mul_mul_mul_comm (μ x), mul_mul_mul_comm (μ x * _), mul_mul_mul_comm (μ x * _ * _),
    mul_mul_mul_comm (μ x * _ * _ * _), mul_eq_one_iff_eq_inv, Int.units_inv_eq_self] at e'
  exact e'

end RefinedNotions.SignedNaturality
