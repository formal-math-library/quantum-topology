import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.FlatWindowValue
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatMaps
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.KindHeld

/-!
# Held pairs of the flat kinds of two windows

Between bare arcs a class of degree zero that is not zero is of the flat kind of either side, so a
renumbering at the last time of a pair of flat windows keeps a pair of the flat kinds. So held
pairs induce one class at a drawing common to the two surfaces.

## Main definitions

* `LinkHomology.KhovanovRozansky.IsFlatHeld`: the relation by which values in flat windows are held.

## Main results

* `TotalClasses.isFlatClass_of_degree_zero`;
* `LinkHomology.KhovanovRozansky.IsFlatHeld.upToFactor_eq`.
-/

noncomputable section

open Set CategoryTheory MvPolynomial Opposite

namespace Canon.LinkHomology.KhovanovRozansky

open LinkCobordism

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

/-- A crossingless code with two ends has one arc. -/
lemma numArcs_eq_one_of_two {b : ℕ} {T : VirtualTangleDiagram b} [IsEmpty (Fin T.numCrossings)]
    (hb : b = 2) : numArcs T.isInward = 1 := by
  subst hb
  have h := isInward_boundaryPartner (D := T) 0
  have hne : boundaryPartner T 0 ≠ 0 := fun e => by
    rw [e] at h
    simp at h
  rw [show boundaryPartner T 0 = 1 by omega] at h
  refine Fintype.card_eq_one_iff.2 ?_
  rcases hT : T.isInward 0 <;> simp [hT] at h
  · exact ⟨⟨1, h⟩, fun ⟨x, hx⟩ => Subtype.ext
      (Fin.eq_one_of_ne_zero x fun e => by simp [e, hT] at hx)⟩
  · exact ⟨⟨0, hT⟩, fun ⟨x, hx⟩ => Subtype.ext (by_contra fun e => by
      simp [Fin.eq_one_of_ne_zero x e, h] at hx)⟩

namespace TotalClasses

attribute [local instance] ModuleActions.linearOpposite

open Marking

variable {b n : ℕ} {T T' : VirtualTangleDiagram b} [IsEmpty (Fin T.numCrossings)]
  [IsEmpty (Fin T'.numCrossings)] {h : ofCode n T ⟶ ofCode n T'}

omit [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] in
/-- Dots of boundary points commute with all classes. -/
lemma dot_C_comp {p : ZMod 2} {q : ℤ} (hh : IsHomogeneousClass p q h) (j : Fin b) :
    dot (ofCode n T) (C (X j)) ≫ h = h ≫ dot (ofCode n T') (C (X j)) := by
  obtain ⟨g, hg, rfl⟩ := hh
  show ofMap _ _ ≫ ofMap _ _ = ofMap _ _ ≫ ofMap _ _
  rw [ofMap_comp, ofMap_comp]
  refine ofMap_congr _ _ (LinearMap.ext fun v => ?_)
  simp only [LinearMap.comp_apply, scaleBy_apply]
  rw [InnerTangle.C_smul_stateChain, map_smul, InnerTangle.C_smul_stateChain]

/-- **Between bare arcs a class of degree zero that is not zero is of the flat kind.** -/
theorem isFlatClass_of_degree_zero (hn : 1 ≤ n) (side : Bool) (hone : numArcs T.isInward = 1)
    (hin : T'.isInward = T.isInward) (h0 : T.numFreeCircles = 0) (h0' : T'.numFreeCircles = 0)
    (hh : IsHomogeneousClass 0 0 h) (hne : h ≠ 0) : IsFlatClass hn side 0 h := by
  refine ⟨inferInstance, inferInstance, hone, hin,
    fun T₀ _ h₀ h₀' y => ⟨0, by simp [h0, h0'], ?_⟩⟩
  have hmem : ∀ {U : VirtualTangleDiagram b} [IsEmpty (Fin U.numCrossings)],
      U.numFreeCircles = 0 → ∀ m, ∃ j, (minimal U).pointVariable m = C (X j) := fun {U} _ hU m => by
    have := isEmpty_internalMark_minimal (T := U) hU
    rcases m with m | j
    exacts [isEmptyElim m, ⟨j, rfl⟩]
  cases side <;> simp only [Bool.false_eq_true, if_true, if_false]
  · obtain ⟨c, hc⟩ := exists_eq_smul_counit h₀ hn (hh.comp (isHomogeneousClass_counit h₀' hn))
      (by simp [h0, h0']) (by simp [h0, h0'])
    have hc0 : c ≠ 0 := fun e => hne (by
      rw [e, zero_smul] at hc
      rw [← Category.comp_id h, ← counit_comp_unit h₀' hn h0', reassoc_of% hc, Limits.zero_comp])
    refine AbsorbingStage.raisesExponent_zero ?_ hc0 (congrArg Quiver.Hom.op hc)
    rintro _ ⟨_, ⟨m, rfl⟩, rfl⟩
    obtain ⟨j, hj⟩ := hmem h0' m
    exact ⟨_, ⟨_, ⟨.inr j, rfl⟩, rfl⟩, congrArg Quiver.Hom.op
      ((congrArg (fun P => h ≫ dot (ofCode n T') P) hj).trans (dot_C_comp hh j).symm)⟩
  · obtain ⟨c, hc⟩ := exists_eq_smul_unit h₀' hn ((isHomogeneousClass_unit h₀).comp hh)
      (by simp [h0, h0']) (by simp [h0, h0'])
    have hc0 : c ≠ 0 := fun e => hne (by
      rw [e, zero_smul] at hc
      rw [← Category.id_comp h, ← counit_comp_unit h₀ hn h0, Category.assoc, hc, Limits.comp_zero])
    refine AbsorbingStage.raisesExponent_zero ?_ hc0 hc
    rintro _ ⟨m, rfl⟩
    obtain ⟨j, hj⟩ := hmem h0 m
    exact ⟨_, ⟨.inr j, rfl⟩,
      (congrArg (fun P => dot (ofCode n T) P ≫ h) hj).trans (dot_C_comp hh j)⟩

end TotalClasses

namespace InnerTangle

open TotalClasses Marking

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b n : ℕ}
  {T T' : VirtualTangleDiagram b} {p : ZMod 2} {q : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- A pure map whose class inside is zero is null. -/
theorem isNullHomotopic_of_totalClass_eq_zero [IsEmpty (Fin T.numCrossings)]
    [IsEmpty (Fin T'.numCrossings)] (I : InnerTangle L (minimal T) (minimal T'))
    (hf : L.IsChainMap n p q f) (hpure : I.source.IsPure I.target f)
    (h : I.totalClass hf = 0) : L.IsNullHomotopic n p q f := by
  refine I.isNullHomotopic_of_component hf.1 fun a => ?_
  by_cases ha : a = 0
  · subst ha
    simp only [map_zero, Nat.cast_zero, mul_zero, sub_zero]
    exact (isTotalNull_of_ofMap_eq_zero (X := (⟨T, minimal T⟩ : TotalClasses b n))
      (Y := ⟨T', minimal T'⟩) (I.isTotalMorphism_component hf) h).isStateNull
  · rw [(I.isPure_iff hf.1).1 hpure a ha]
    exact isTotalNull_zero.isStateNull

end InnerTangle

variable {L₀ L₁ : Link} {G G' : LinkCobordism L₀ L₁} {m n : ℕ} {side side' : Bool} {hn : 1 ≤ n}
  {a b u v : ℝ} {N : ℕ} {k : Fin (1 + N) → ℕ} {A : ArcCode k 0}

/-- The relation at a time by which values in a pair of flat windows are held since the time `a`:
a pair of maps of the flat kinds of the two sides, out of a diagram with the piece `T₀` over the
disc. -/
def IsFlatHeld (G G' : LinkCobordism L₀ L₁) (hn : 1 ≤ n) (side side' : Bool) (a : ℝ)
    (T₀ : VirtualTangleDiagram m) (τ : ℝ) (_ : Fin m → PictureEnd) {N : ℕ}
    {k : Fin (1 + N) → ℕ} {A : ArcCode k 0} {D D' D'' : LinkDiagram} {C : DiscCut A D}
    {C' : DiscCut A D'} {C'' : DiscCut A D''} (h : C.SharesPieces C') (h' : C.SharesPieces C'')
    (f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain)
    (f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain) :
    Prop :=
  IsFlatPair G G' hn side side' a τ h h' f f' ∧
    (⟨_, C.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, T₀⟩

variable {T₀ : VirtualTangleDiagram m} {eτ eτ' : Fin m → PictureEnd}

/-- A crossingless piece of two ends over the disc has one arc, and where its code is given it has
as many circles. -/
lemma disc_eq_of_sigma_eq {b : ℕ} {T : VirtualTangleDiagram b}
    (e : (⟨b, T⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, T₀⟩) (hm : m = 2)
    (hc : IsEmpty (Fin T₀.numCrossings)) (h0 : T₀.numFreeCircles = 0) :
    IsEmpty (Fin T.numCrossings) ∧ T.numFreeCircles = 0 ∧ numArcs T.isInward = 1 := by
  obtain ⟨rfl, eT⟩ := Sigma.mk.inj_iff.1 e
  obtain rfl := eq_of_heq eT
  exact ⟨hc, h0, numArcs_eq_one_of_two hm⟩

/-- The identity of a bare arc is held with itself. -/
theorem isFlatHeld_id {D : LinkDiagram} {C : DiscCut A D} (hm : m = 2)
    (hc : IsEmpty (Fin T₀.numCrossings)) (h0 : T₀.numFreeCircles = 0)
    (hC : (⟨_, C.disc⟩ : Σ b, VirtualTangleDiagram b) = ⟨m, T₀⟩) :
    IsFlatHeld G G' hn side side' a T₀ a eτ (DiscCut.SharesPieces.refl C)
      (DiscCut.SharesPieces.refl C) LinearMap.id LinearMap.id := by
  obtain ⟨_, -, hone⟩ := disc_eq_of_sigma_eq hC hm hc h0
  exact ⟨⟨0, 0, 0, by simpa using DiscCut.isFlatMap_id (hm := hn) hone side,
    by simpa using DiscCut.isFlatMap_id (hm := hn) hone side', by simp, by simp⟩, hC⟩

variable {D D' D'' E E' : LinkDiagram} {C : DiscCut A D} {C₁ : DiscCut A D'} {C₁' : DiscCut A D''}
  {C₂ : DiscCut A E} {C₂' : DiscCut A E'} {h : C.SharesPieces C₁} {h' : C.SharesPieces C₁'}
  {k₁ : C₁.SharesPieces C₂} {k₁' : C₁'.SharesPieces C₂'}
  {f : (DiscCut.replacement h).marking.Chain →ₗ[ℚ] (DiscCut.replacement h).marking'.Chain}
  {f' : (DiscCut.replacement h').marking.Chain →ₗ[ℚ] (DiscCut.replacement h').marking'.Chain}
  {g : (DiscCut.replacement k₁).marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁).marking'.Chain}
  {g' : (DiscCut.replacement k₁').marking.Chain →ₗ[ℚ] (DiscCut.replacement k₁').marking'.Chain}

/-- Held pairs go on by pairs of the flat kinds. -/
theorem IsFlatHeld.comp (hf : IsFlatHeld G G' hn side side' a T₀ u eτ h h' f f')
    (hg : IsFlatPair G G' hn side side' u v k₁ k₁' g g') :
    IsFlatHeld G G' hn side side' a T₀ v eτ' (h.trans k₁) (h'.trans k₁') (g ∘ₗ f) (g' ∘ₗ f') :=
  ⟨hf.1.comp hg, hf.2⟩

section End

variable {c : ℝ × ℝ} {r ρ : ℝ} {P : OuterPicture m} {l : P.Listing} {V : DrawnDiagram}
  {S S' : P.ListedSection l c r ρ V} {H : LinkDiagram} {C₀ : DiscCut l.code H}
  {j : C₀.SharesPieces S.discCut} {j' : C₀.SharesPieces S'.discCut} {q q' χ₀ : ℤ}
  {F : (DiscCut.replacement j).marking.Chain →ₗ[ℚ] (DiscCut.replacement j).marking'.Chain}
  {F' : (DiscCut.replacement j').marking.Chain →ₗ[ℚ] (DiscCut.replacement j').marking'.Chain}
  {ψ ψ' : GradedMap n H V.diagram}

/-- Two cuts of one drawing with bare arcs over the disc are joined by a map of the flat kind of
degree zero that induces the identity up to a factor. -/
theorem exists_flat_renumbering (hn : 1 ≤ n) (side' : Bool)
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) [IsEmpty (Fin S.discCut.disc.numCrossings)]
    [IsEmpty (Fin S'.discCut.disc.numCrossings)] (hone' : numArcs S'.discCut.disc.isInward = 1)
    (hS' : S'.discCut.disc.numFreeCircles = 0) (hS : S.discCut.disc.numFreeCircles = 0) :
    ∃ K, DiscCut.IsFlatMap hn side' 0 (S'.sharesPieces_discCut S) K ∧
      ∃ χ, (DiscCut.replacement (S'.sharesPieces_discCut S)).Induces n 0 K χ ∧
        χ.upToFactor = (GradedMap.id n V.diagram).upToFactor := by
  obtain ⟨K, hK, hKp, χ, hχ, hid⟩ := S'.exists_isHomotopyEquivalence_renumbered (n := n) S hcr
  let k₀ := S'.sharesPieces_discCut S
  have hgen : HasGenerator n S'.discCut.disc S'.discCut.disc
      ((S'.discCut.disc.numFreeCircles : ℤ) + S'.discCut.disc.numFreeCircles) :=
    hasGenerator_of_partner_eq hn rfl rfl
  have hnull := (DiscCut.innerTangle k₀).not_isNullHomotopic_of_isHomotopyEquivalence hgen hK
  have key : ∀ p, p = 0 → ∀ hc : (DiscCut.replacement k₀).IsChainMap n p 0 K,
      TotalClasses.IsHomogeneousClass 0 0 ((DiscCut.innerTangle k₀).totalClass hc) ∧
        (DiscCut.innerTangle k₀).totalClass hc ≠ 0 := by
    rintro p rfl hc
    exact ⟨⟨_, (DiscCut.innerTangle k₀).isTotalMorphism_component hc, rfl⟩, fun e => hnull
      ((DiscCut.innerTangle k₀).isNullHomotopic_of_totalClass_eq_zero hc hKp.2 e)⟩
  obtain ⟨hhom, hne⟩ := key _ (sub_self (resolutionParity V.diagram)) hKp.1
  have hflat : DiscCut.IsFlatMap hn side' 0 k₀ K :=
    ⟨hKp, TotalClasses.isFlatClass_of_degree_zero hn side' hone' k₀.2 hS' hS hhom hne⟩
  exact ⟨K, hflat, χ, hχ, hid⟩

/-- **At the last time of a pair of flat windows held maps induce one class.** -/
theorem IsFlatHeld.upToFactor_eq (hF : IsFlatHeld G G' hn side side' a T₀ b eτ j j' F F')
    (hcr : ∀ i, ∃ Q, P.place i = .crossing Q) (hp : IsWindowPair G G' c r a b)
    (hχ₀ : HasEulerChar (G.below a) χ₀) (hm : m = 2) (hc : IsEmpty (Fin T₀.numCrossings))
    (h0 : T₀.numFreeCircles = 0)
    (hV : ∀ U : V.link.HoleFilling (.disc c r) P.rim,
      IsEmpty (Fin U.code.numCrossings) ∧ U.code.numFreeCircles = 0)
    (hFp : DiscCut.IsPureMap n q j F) (hψ : (DiscCut.replacement j).Induces n q F ψ)
    (hFp' : DiscCut.IsPureMap n q' j' F') (hψ' : (DiscCut.replacement j').Induces n q' F' ψ')
    (hdeg : ψ.degree = ψ'.degree) :
    ψ.upToFactor = ψ'.upToFactor := by
  obtain ⟨hpair, hC⟩ := hF
  obtain ⟨_, h00, -⟩ := disc_eq_of_sigma_eq hC hm hc h0
  obtain ⟨_, hS, hone⟩ := disc_eq_of_sigma_eq (sigma_disc_eq S) hm (hV S.filling).1 (hV S.filling).2
  obtain ⟨_, hS', hone'⟩ :=
    disc_eq_of_sigma_eq (sigma_disc_eq S') hm (hV S'.filling).1 (hV S'.filling).2
  obtain ⟨K, hflat, χ, hχ, hid⟩ :=
    exists_flat_renumbering (S := S) (S' := S') hn side' hcr hone' hS' hS
  obtain ⟨hKp, -⟩ := id hflat
  let k₀ := S'.sharesPieces_discCut S
  obtain ⟨d, d', e, hd, hd', hG, hG'⟩ := hpair
  have hd'' := hflat.comp hd'
  rw [add_zero] at hd''
  have hpair' : IsFlatPair G G' hn side side' a b j (j'.trans k₀) F (K ∘ₗ F') :=
    ⟨d, d', e, hd, hd'', hG, hG'⟩
  have hp'' := (congrArg (fun z => DiscCut.IsPureMap n z (j'.trans k₀) (K ∘ₗ F'))
    (add_zero q')).mp (hKp.comp hFp')
  have hi := (congrArg (fun z => (DiscCut.replacement (j'.trans k₀)).Induces n z (K ∘ₗ F')
    (GradedMap.comp ψ' χ)) (add_zero q')).mp (hKp.induces_comp hFp' hψ' hχ)
  have hd0 : χ.degree = 0 := hχ.1
  have hdeg' : ψ.degree = (GradedMap.comp ψ' χ).degree := by
    show ψ.degree = ψ'.degree + χ.degree
    rw [hd0, add_zero, hdeg]
  refine (hpair'.upToFactor_eq hp hχ₀ h00 hS hFp hp'' hψ hi hdeg').trans ?_
  rw [GradedMap.upToFactor_comp, hid, GradedMap.upToFactor_id]
  exact Category.comp_id _

end End

end Canon.LinkHomology.KhovanovRozansky

end
