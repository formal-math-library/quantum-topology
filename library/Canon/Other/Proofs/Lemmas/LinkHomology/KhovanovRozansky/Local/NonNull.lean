import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Engine.Equivalence
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Generators.Basic
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.InnerEdgeMarking
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.InnerComponent
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.StateHom
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftFunctor
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.ShiftedCopies

/-!
# Equivalences are not null

If the identity of the chains of a marked tangle is null-homotopic then its complex is zero in
the homotopy category, and so then it has no generator. So where the inside of a replacement has
a generator, no equivalence of the replacement is null-homotopic relative to its outside.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon.LinkHomology.KhovanovRozansky

open MatrixFactorization

namespace Marking

variable {b : ℕ} {D : VirtualTangleDiagram b} (ν : Marking D) (n : ℕ)

/-- The identity of the chains is a map of complexes up to homotopy. -/
lemma isStateMorphism_id : ν.IsStateMorphism ν n 0 0 LinearMap.id := by
  refine ⟨fun p₀ i j v hv => by simpa using hv, by simp, 0, fun p₀ i j v _ s S a e h => ?_,
    by simpa using LinearMap.ext fun v => sub_self (ν.stateEdgeSum n v)⟩
  simp at h

/-- Where the identity of the chains is null-homotopic, the complex is zero in the homotopy
category. -/
lemma isZero_tangleComplex_of_isStateNull_id [IsEmpty ν.MarklessCircle] {ε : Fin b → Bool}
    (hε : D.isInward = ε) (h : ν.IsStateNull ν n 0 0 LinearMap.id) :
    IsZero (ν.tangleComplex n hε) := by
  have hg := ν.isStateMorphism_id n
  have hzero := (stateHom_eq_zero_iff hε hε hg).2 h
  have hiso : IsIso (stateComplexHom hε hε hg) := by
    have : ∀ i, IsIso ((stateComplexHom hε hε hg).f i) := fun i => by
      have hi : IsIso ((stateComplexHom hε hε hg).f i).hom := by
        show IsIso ((CategoryTheory.Quotient.functor _).map (componentHom hε hε hg.1 hg.2.1 i i _))
        have e : componentHom hε hε hg.1 hg.2.1 i i (add_zero i) =
            eqToHom rfl ≫ (shiftZeroIso (ν.chains n hε i)).inv := by
          refine MatrixFactorization.hom_ext (LinearMap.ext fun v => ?_)
          show ν.takeLevel n hε i (ν.putLevel n hε i v) = v
          exact ν.takeLevel_putLevel n hε i v
        rw [e]
        exact (inferInstance : IsIso ((CategoryTheory.Quotient.functor _).map
          (eqToHom (rfl : ν.chains n hε i = ν.chains n hε i) ≫
            (shiftZeroIso (ν.chains n hε i)).inv)))
      exact (isIso_iff_of_reflects_iso _ (finiteCohomology n (boundaryPotential n ε)).ι).1 hi
    exact HomologicalComplex.Hom.isIso_of_components _
  have : IsIso (stateHom hε hε hg) :=
    inferInstanceAs (IsIso ((HomotopyCategory.quotient _ _).map (stateComplexHom hε hε hg)))
  rw [IsZero.iff_id_eq_zero, ← IsIso.hom_inv_id (stateHom hε hε hg)]
  exact (congrArg (· ≫ inv (stateHom hε hε hg)) hzero).trans zero_comp

/-- A tangle whose complex has a generator has no null-homotopic identity. -/
theorem not_isStateNull_id_of_hasGenerator [IsEmpty ν.MarklessCircle]
    {D' : VirtualTangleDiagram b} {χ : ℤ} (hG : HasGenerator n D D' χ) (ν' : Marking D') :
    ¬ ν.IsStateNull ν n 0 0 LinearMap.id := fun h => by
  obtain ⟨_, hgen⟩ := hG
  obtain ⟨⟨e⟩, -⟩ := hgen ν ν'
  exact one_ne_zero (α := ℚ) (e.symm.injective
    ((ν.isZero_tangleComplex_of_isStateNull_id n rfl h).eq_of_src (e.symm 1) (e.symm 0)))

/-- Nor has one to whose complex another has a generator. -/
theorem not_isStateNull_id_of_hasGenerator' [IsEmpty ν.MarklessCircle]
    {D' : VirtualTangleDiagram b} {χ : ℤ} (hG : HasGenerator n D' D χ) (ν' : Marking D') :
    ¬ ν.IsStateNull ν n 0 0 LinearMap.id := fun h => by
  obtain ⟨hε, hgen⟩ := hG
  obtain ⟨⟨e⟩, -⟩ := hgen ν' ν
  exact one_ne_zero (α := ℚ) (e.symm.injective
    ((Functor.map_isZero _ (ν.isZero_tangleComplex_of_isStateNull_id n hε h)).eq_of_tgt (e.symm 1)
      (e.symm 0)))

end Marking

namespace DiagramMatching

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {n : ℕ} {p : ZMod 2}
  {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

/-- If an equivalence is null-homotopic, so is the identity relative to the same outside. -/
lemma IsHomotopyEquivalence.isNullHomotopic_id (hf : L.IsHomotopyEquivalence n p f)
    (h : L.IsNullHomotopic n p 0 f) :
    L.source.IsNullHomotopic n 0 0 LinearMap.id := by
  obtain ⟨-, g, hg, hgf, -⟩ := hf
  let ψ : L.marking'.Chain →ₗ[ℚ] L.marking.Chain := g
  have t := hg.comp_isNullHomotopic (L := L) (L' := L.symm) rfl h
  rw [(by decide : ∀ x : ZMod 2, x + x = 0), add_zero] at t
  have t₁ : L.source.IsNullHomotopic n 0 0 (ψ ∘ₗ f) := t
  have t₂ : L.source.IsNullHomotopic n 0 0 (ψ ∘ₗ f - LinearMap.id) := hgf
  have u := t₁.sub t₂
  have e : ψ ∘ₗ f - (ψ ∘ₗ f - LinearMap.id) = LinearMap.id :=
    LinearMap.ext fun v => sub_sub_cancel (ψ (f v)) v
  exact Eq.mp (congrArg (L.source.IsNullHomotopic n 0 0) e) u

/-- The identity is linear over the outside of a replacement of a diagram by itself. -/
lemma isOutsideLinear_source_id :
    L.source.IsOutsideLinear 0 0 (LinearMap.id : L.marking.Chain →ₗ[ℚ] L.marking.Chain) := by
  refine ⟨fun m m' hm v => ?_, fun r r' hr => ?_, fun c c' hc => ?_⟩
  · obtain ⟨l, hl, hl'⟩ := (PEquiv.mem_trans _ _ _ _).1 hm
    obtain rfl := PEquiv.inj L.marks hl ((PEquiv.mem_iff_mem _).1 hl')
    rfl
  · obtain rfl : r = r' := by
      rcases hr with ⟨c, c', t, hc, rfl, rfl⟩ | ⟨j, j', hj, rfl, rfl⟩
      · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
        obtain rfl := PEquiv.inj L.crossings hd ((PEquiv.mem_iff_mem _).1 hd')
        rfl
      · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hj
        obtain rfl := PEquiv.inj L.arcs hd ((PEquiv.mem_iff_mem _).1 hd')
        rfl
    constructor <;> exact LinearMap.ext fun v => (one_smul ℚ _).symm
  · obtain ⟨d, hd, hd'⟩ := (PEquiv.mem_trans _ _ _ _).1 hc
    obtain rfl := PEquiv.inj L.crossings hd ((PEquiv.mem_iff_mem _).1 hd')
    constructor <;> exact LinearMap.ext fun v => (one_smul ℚ _).symm

end DiagramMatching

namespace InnerTangle

variable {D D' : LinkDiagram} {L : DiagramMatching D D'} {b : ℕ}
  {T T' : VirtualTangleDiagram b} {ν : Marking T} {ν' : Marking T'} (I : InnerTangle L ν ν')
  {n : ℕ} {p : ZMod 2} {f : L.marking.Chain →ₗ[ℚ] L.marking'.Chain}

include I in
/-- Where the identity of the chains of the inside of the first diagram is not null, neither is
the identity relative to the outside. -/
theorem not_isNullHomotopic_source_id (hν : ¬ ν.IsStateNull ν n 0 0 LinearMap.id) :
    ¬ L.source.IsNullHomotopic n 0 0 LinearMap.id := fun h => by
  refine hν ?_
  have hid := (DiagramMatching.isOutsideLinear_source_id (L := L))
  have hn := I.self.isStateNull_component h hid 0
  have e : I.self.component hid 0 = LinearMap.id :=
    LinearMap.ext fun w => (I.self.component_apply hid 0 w).trans
      (I.source.coefficient_zero_extend w)
  have hn' : ν.IsStateNull ν n 0 (0 - 2 * ((0 : I.self.target.OuterMark →₀ ℕ).degree : ℤ))
      LinearMap.id := Eq.mp (congrArg (ν.IsStateNull ν n 0 _) e) hn
  simpa using hn'

include I in
/-- Where the inside of the first diagram has a generator to any tangle, an equivalence is not
null-homotopic. -/
theorem not_isNullHomotopic_of_isHomotopyEquivalence [IsEmpty ν.MarklessCircle]
    {T'' : VirtualTangleDiagram b} {χ : ℤ} (hG : HasGenerator n T T'' χ)
    (hf : L.IsHomotopyEquivalence n p f) : ¬ L.IsNullHomotopic n p 0 f :=
  fun h => I.not_isNullHomotopic_source_id
    (ν.not_isStateNull_id_of_hasGenerator n hG (Marking.onInnerEdges T'')) (hf.isNullHomotopic_id h)

end InnerTangle

end Canon.LinkHomology.KhovanovRozansky

end
