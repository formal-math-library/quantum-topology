import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.SlidDots

/-!
# The class over a large disc of a map over a small one

A pure map over a small disc is one over a larger disc, on any replacement with the same inside and,
along a collapse that keeps purity, on one with fewer marks. Its class there slides the dots, on
the side where the small disc has no marks, and composes with the class of a map back to the dot to
which the two maps compose up to homotopy.

## Main definitions

* `InnerTangle.IsTransport`: the four replacements and the carriers between them fit.

## Main results

* `InnerTangle.exists_transported`.
-/

noncomputable section

open CategoryTheory MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

-- the rational structure on the sums is found one pending instance deeper than by default
set_option maxSynthPendingDepth 4

namespace InnerTangle

open Marking TotalClasses

variable {D D' : LinkDiagram} {b b₀ n : ℕ}
  {T T' : VirtualTangleDiagram b} {U U' : VirtualTangleDiagram b₀}
  [IsEmpty (Fin T.numCrossings)] [IsEmpty (Fin T'.numCrossings)] [IsEmpty (Fin U.numCrossings)]
  [IsEmpty (Fin U'.numCrossings)] {ν μ : Marking T} {ν' μ' : Marking T'} {ρ : Marking U}
  {ρ' : Marking U'}
  -- the small disc, the larger one, the same inside elsewhere and fewer marks
  {L L₁ L₀ : DiagramMatching D D'} (I₀ : InnerTangle L ρ ρ')
  {σ : Fin D.numCrossings ≃. Fin D'.numCrossings}
  {τ : L.marking.InternalMark ≃. L.marking'.InternalMark}
  {α : Fin L.marking.arcs.length ≃. Fin L.marking'.arcs.length} {hσ hslot harc}
  (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν') (K : InnerTangle L₁ ν ν')
  (I : InnerTangle L₀ μ μ') {a : LinkMarking.Carrier L₀.marking L₁.marking}
  {c : LinkMarking.Carrier L₀.marking' L₁.marking'} {p p' : ZMod 2} {q q' : ℤ}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain} {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain}
  {φ : GradedMap n D D'}

/-- Chains are transported from a small disc to a larger one with fewer marks: the boundary of
the small inside lies in the larger, pure maps over the larger disc go on to the other replacement
with the same inside, and the carriers from there take the marks over the disc onto those that are
kept and keep purity. -/
structure IsTransport (n : ℕ) (I₀ : InnerTangle L ρ ρ')
    (J : InnerTangle (L.restrict σ τ α hσ hslot harc) ν ν') (K : InnerTangle L₁ ν ν')
    (I : InnerTangle L₀ μ μ') (a : LinkMarking.Carrier L₀.marking L₁.marking)
    (c : LinkMarking.Carrier L₀.marking' L₁.marking') : Prop where
  marks_le : τ ≤ L.marks
  arcs_le : α ≤ L.arcs
  boundary_source : ∀ j, I₀.source.mark (.inr j) ∈ Set.range J.source.mark
  boundary_target : ∀ j, I₀.target.mark (.inr j) ∈ Set.range J.target.mark
  carriage : DiagramMatching.IsCarriage n a c
  carriage_symm : DiagramMatching.IsCarriage (L₀ := L₀.symm) (L := L₁.symm) n c a
  retract_source : ∀ x, ∃ m, a.retract (K.source.mark x) = I.source.mark m
  retract_target : ∀ x, ∃ m, c.retract (K.target.mark x) = I.target.mark m
  surjective_source : ∀ m, ∃ x, a.retract (K.source.mark x) = I.source.mark m
  surjective_target : ∀ m, ∃ x, c.retract (K.target.mark x) = I.target.mark m
  carry_isPure : ∀ {f}, K.source.IsPure K.target f → I.source.IsPure I.target (a.carry c f)
  carry_isPure_symm : ∀ {g}, K.target.IsPure K.source g → I.target.IsPure I.source (c.carry a g)
  exists_down : ∀ {p : ZMod 2} {q : ℤ} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}
    {φ : GradedMap n D D'} (hf : (L.restrict σ τ α hσ hslot harc).IsChainMap n p q f),
    resolutionParity D + p = resolutionParity D' → J.source.IsPure J.target f →
      (L.restrict σ τ α hσ hslot harc).Induces n q f φ →
        ∃ f₁, ∃ hf₁ : L₁.IsChainMap n p q f₁, K.source.IsPure K.target f₁ ∧
          K.component hf₁.1 0 = J.component hf.1 0 ∧ L₁.Induces n q f₁ φ

omit [IsEmpty (Fin T'.numCrossings)] [IsEmpty (Fin U.numCrossings)]
  [IsEmpty (Fin U'.numCrossings)] in
/-- A composite there and back over the small disc that is a multiple of `π_k` of two of its
boundary points gives such a dot over the larger one, on fewer marks. -/
theorem exists_totalClass_comp_transported (hτ : τ ≤ L.marks) (hα : α ≤ L.arcs)
    (h : DiagramMatching.IsCarriage n a c)
    (h' : DiagramMatching.IsCarriage (L₀ := L₀.symm) (L := L₁.symm) n c a)
    (hret : ∀ x, ∃ m, a.retract (K.source.mark x) = I.source.mark m)
    (hf : L.IsChainMap n p q f) (hJ : J.source.IsPure J.target f)
    {f₁ : L₁.marking.Chain →ₗ[ℚ] L₁.marking'.Chain} (hf₁ : L₁.IsChainMap n p q f₁)
    (hK : K.source.IsPure K.target f₁) (hI : I.source.IsPure I.target (a.carry c f₁))
    (hcl : K.totalClass hf₁ = J.totalClass (hf.restrict hτ hα))
    (hg : L.symm.IsChainMap n p' q' g) {g₁ : L₁.marking'.Chain →ₗ[ℚ] L₁.marking.Chain}
    (hg₁ : L₁.symm.IsChainMap n p' q' g₁) (hKg : K.target.IsPure K.source g₁)
    (hcl' : K.symm.totalClass hg₁ = J.symm.totalClass (isChainMap_symm_restrict hτ hα hg))
    (hp : p + p' = 0) {k : ℕ} (hk : q + q' = 2 * k) {r : ℚ} {x₁ x₂ : ν.InternalMark ⊕ Fin b}
    (hn : L.source.IsNullHomotopic n 0 (q + q')
      (g ∘ₗ f - LinkMarking.scale L.marking (algebraMap ℚ L.marking.Ring r * arcPolynomial k
        (X (J.source.mark x₁)) (X (J.source.mark x₂))))) :
    ∃ m₁ m₂, I.totalClass (h.isChainMap hf₁) ≫ I.symm.totalClass (h'.isChainMap hg₁) =
      dot (⟨T, μ⟩ : TotalClasses b n) (μ.pairPolynomial r k m₁ m₂) := by
  have e := J.totalClass_comp_restrict hτ hα hf hg hp hJ hk hn
  rw [← hcl, ← hcl'] at e
  obtain ⟨m₁, h₁⟩ := hret x₁
  obtain ⟨m₂, h₂⟩ := hret x₂
  exact ⟨m₁, m₂, I.totalClass_comp_carry K h h' hf₁ hg₁ hp hK hKg hI hk e h₁ h₂⟩

omit [IsEmpty (Fin U.numCrossings)] [IsEmpty (Fin U'.numCrossings)] in
/-- **The class over a large disc of a pure map over a small one**: it slides the dots where the
small disc has no marks, and with the class of a map back composes to the dots that the two maps
compose to up to homotopy. -/
theorem exists_transported (ht : IsTransport n I₀ J K I a c)
    (hD : resolutionParity D + p = resolutionParity D')
    (hf : L.IsChainMap n p q f) (hpure : I₀.source.IsPure I₀.target f)
    (hφ : L.Induces n q f φ) :
    ∃ F, ∃ hF : L₀.IsChainMap n p q F, I.source.IsPure I.target F ∧ L₀.Induces n q F φ ∧
      IsHomogeneousClass p q (I.totalClass hF) ∧
      (IsEmpty ρ.InternalMark → DotsGoToDots (I.totalClass hF)) ∧
      (IsEmpty ρ'.InternalMark → DotsComeFromDots (I.totalClass hF)) ∧
      ∀ {g : L.marking'.Chain →ₗ[ℚ] L.marking.Chain} (_ : L.symm.IsChainMap n p' q' g),
          I₀.target.IsPure I₀.source g → p + p' = 0 →
        ∀ {k : ℕ}, q + q' = 2 * k → ∃ G, IsHomogeneousClass p' q' G ∧
          (∀ {r : ℚ} {x₁ x₂}, L.source.IsNullHomotopic n 0 (q + q')
              (g ∘ₗ f - LinkMarking.scale L.marking (algebraMap ℚ L.marking.Ring r * arcPolynomial k
                (X (J.source.mark x₁)) (X (J.source.mark x₂)))) →
            ∃ m₁ m₂, I.totalClass hF ≫ G =
              dot (⟨T, μ⟩ : TotalClasses b n) (μ.pairPolynomial r k m₁ m₂)) ∧
          (∀ {r : ℚ} {x₁ x₂}, L.symm.source.IsNullHomotopic n 0 (q' + q)
              (f ∘ₗ g - LinkMarking.scale L.marking' (algebraMap ℚ L.marking'.Ring r *
                arcPolynomial k (X (J.target.mark x₁)) (X (J.target.mark x₂)))) →
            ∃ m₁ m₂, G ≫ I.totalClass hF =
              dot (⟨T', μ'⟩ : TotalClasses b n) (μ'.pairPolynomial r k m₁ m₂)) := by
  obtain ⟨hτ, hα, hbd, hbd', h, h', hret, hret', hsurj, hsurj', hcarry, hcarry', hdown⟩ := ht
  have hJ : J.source.IsPure J.target f := I₀.isPure_restrict J hτ hα hbd' hf.1 hpure
  obtain ⟨f₁, hf₁, hK, hc, hind₁⟩ := hdown (hf.restrict hτ hα) hD hJ hφ
  have hcl : K.totalClass hf₁ = J.totalClass (hf.restrict hτ hα) :=
    J.totalClass_congr K (hf.restrict hτ hα) hf₁ hc
  refine ⟨a.carry c f₁, h.isChainMap hf₁, hcarry hK, h.induces hf₁ hD φ hind₁,
    ⟨_, I.isTotalMorphism_component (h.isChainMap hf₁), rfl⟩,
    fun _ => I.dotsGoToDots_carry K h hf₁ hK ?_ hsurj hret',
    fun _ => I.dotsComeFromDots_carry K h hf₁ hK ?_ hret hsurj', ?_⟩
  · exact (congrArg DotsGoToDots hcl).mpr (I₀.dotsGoToDots_restrict J hτ hα hf)
  · exact (congrArg DotsComeFromDots hcl).mpr (I₀.dotsComeFromDots_restrict J hτ hα hf)
  intro g hg hgp hp k hk
  have hg' := isChainMap_symm_restrict (L := L) (hσ := hσ) (hslot := hslot) (harc := harc) hτ hα hg
  have hJg : J.target.IsPure J.source g :=
    I₀.symm.isPure_restrict (L := L.symm) (σ := σ.symm) (τ := τ.symm) (α := α.symm)
      (hσ := PEquiv.symm_le_symm hσ) (hslot := (L.restrict σ τ α hσ hslot harc).symm.slot_eq)
      (harc := (L.restrict σ τ α hσ hslot harc).symm.arc_eq) J.symm (PEquiv.symm_le_symm hτ)
      (PEquiv.symm_le_symm hα) hbd hg.1 hgp
  obtain ⟨g₁, ψ, -, hg₁, hKg, hψ, hψ₁, -⟩ := J.symm.exists_isPure_same K.symm hg' hJg
  have hcl' : K.symm.totalClass hg₁ = J.symm.totalClass hg' :=
    J.symm.totalClass_congr K.symm hg' hg₁ (LinearMap.ext fun w =>
      ((congrArg (K.symm.target.coefficient 0) (hψ₁ w)).trans
        (K.symm.target.coefficient_zero_extend _)).trans
      ((congrArg (J.symm.target.coefficient 0) (hψ w)).trans
        (J.symm.target.coefficient_zero_extend _)).symm)
  refine ⟨I.symm.totalClass (h'.isChainMap hg₁),
    ⟨_, I.symm.isTotalMorphism_component (h'.isChainMap hg₁), rfl⟩, fun {r x₁ x₂} hn => ?_,
    fun {r x₁ x₂} hn => ?_⟩
  · exact exists_totalClass_comp_transported J K I hτ hα h h' hret hf hJ hf₁ hK (hcarry hK)
      hcl hg hg₁ hKg hcl' hp hk hn
  · exact exists_totalClass_comp_transported (L := L.symm) (σ := σ.symm) (τ := τ.symm)
      (α := α.symm) (hσ := PEquiv.symm_le_symm hσ)
      (hslot := (L.restrict σ τ α hσ hslot harc).symm.slot_eq)
      (harc := (L.restrict σ τ α hσ hslot harc).symm.arc_eq) J.symm K.symm I.symm
      (PEquiv.symm_le_symm hτ) (PEquiv.symm_le_symm hα) h' h hret' hg hJg hg₁ hKg (hcarry' hKg)
      hcl' hf hf₁ hK hcl (by rw [add_comm, hp]) (by rw [add_comm, hk]) hn

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
