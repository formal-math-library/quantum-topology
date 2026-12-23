import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.AgreeingTransport
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.ReadComposites
import Canon.Lemmas.SatakeTheory.Existence.Idle.UnitRoots
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.IdleRoots

/-!
# Units of inserted idle steps

A chain of one step is read over an operation with one step more, which is idle.  When it has roots
over those of the step and of the union of the steps there is a unit at the new step, and its square
is one.

## Main results

* `SatakeTheory.IsUnitRoot.isOne_square`: units have square one.
* `SatakeTheory.exists_isUnitRoot_isOne`: there are units.
-/

noncomputable section

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsStatement.FactorisationOperation
open scoped TensorProduct

namespace SatakeTheory

/-- The run of the other step. -/
theorem IsStepSpan.exists_isSplit {ρ σ σ' : FactorisationOperation.{w}} {f : ρ ⟶ σ} {g : ρ ⟶ σ'}
    (hs : IsStepSpan f g) {b : Fin ρ.src.index.card}
    (hb : ∀ {S : RootSet ρ} {F : RootSet σ'}, RootSet.IsComap g S F → b ∈ S.carrier)
    {D : RootSet ρ} (hD : b ∉ D.carrier) :
    ∃ (D' D₃ : RootSet ρ) (F : RootSet σ) (F' : RootSet σ'),
      (RootSet.IsSplit D D' D₃ ∨ RootSet.IsSplit D' D D₃) ∧ b ∈ D'.carrier ∧
        RootSet.IsComap f D₃ F ∧ RootSet.IsComap g D' F' := by
  obtain ⟨D₁, D₂, D₃, S, F, F', hp, hS, -, -, h₃, h'⟩ := hs.exists_runs
  have hbS := hb h'
  have h : D ≠ D₃ := by
    rintro rfl
    exact hD (hS.elim (fun e => hp.isSplit.subset_left (e ▸ hbS)) fun e =>
      hp.isSplit.subset_right (e ▸ hbS))
  have hne : D ≠ S := fun e => hD (e ▸ hbS)
  refine ⟨S, D₃, F, F', ?_, hbS, h₃, h'⟩
  rcases hS with rfl | rfl
  · obtain rfl := ((hp.eq_or_eq_or_eq D).resolve_left hne).resolve_right h
    exact Or.inr hp.isSplit
  · obtain rfl := (hp.eq_or_eq_or_eq D).resolve_right fun e => e.elim hne h
    exact Or.inl hp.isSplit

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The other steps of a chain read are idle. -/
theorem isIdleRun_stepReading {x c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
    {h : x.operation.src ⟶ x.operation.tgt} {a : Fin x.operation.src.index.card}
    {hg : ∀ i ∈ heckeInputs x.operation, i = a}
    {hl : ∀ j, Reaches x.operation a j → Reaches (otherOperation x.operation h) a j}
    (e : c = readChain x (stepReading (h := h) hg hl)) {D : RootSet c.operation}
    (hD : ∀ b ∈ D.carrier, (b : ℕ) ≠ a) : IsIdleRun c D := by
  subst e
  have hn : (stepReading (h := h) hg hl).node (aroundAll D.after ∅) ≤
      (stepReading (h := h) hg hl).node (aroundAll D.before ∅) :=
    le_of_eq (ChainNode.ext rfl rfl (Set.ext fun i => and_congr_left fun hi =>
      or_iff_left fun hi' => hD i hi' (congrArg Fin.val (hg i hi))))
  exact (isIdleRun_iff_cutsExtend D).2
    ⟨ChainNode.discHom x.disjoint hn, rfl, x.restrict hn, x.restrict_trans _ _⟩

section Chains

variable {x y y' c : ChainPoint.{u, u + 1} X (hopfGroup k H)}
  {h : x.operation.src ⟶ x.operation.tgt} {a : Fin x.operation.src.index.card}
  {hg : ∀ i ∈ heckeInputs x.operation, i = a}
  {hl : ∀ j, Reaches x.operation a j → Reaches (otherOperation x.operation h) a j}
  {u : ChainPoint.Hom x y} (hu : IsIso u.map) {v : ChainPoint.Hom x y'} (hv : IsIso v.map)
  {f : otherOperation x.operation h ⟶ y.operation}
  (hf : (stepReading (h := h) hg hl).Follows (.self y.operation) f u.operation)
  {f' : otherOperation x.operation h ⟶ y'.operation}
  (hf' : (stepReading (h := h) hg hl).Follows (.self y'.operation) f' v.operation)
  (e : c = readChain x (stepReading (h := h) hg hl)) {p : c ⟶ y} {q : c ⟶ y'}
  (hp : p = eqToHom e ≫ readMap u hf) (hq : q = eqToHom e ≫ readMap v hf')
  {D D' D₃ : RootSet c.operation} (hD : IsIdleRun c D) (ha : ∃ b ∈ D'.carrier, (b : ℕ) = a)
  {E : RootSet x.operation} {F : RootSet y.operation} {F' : RootSet y'.operation}
  (hE : RootSet.IsComap u.operation E F) (hE' : RootSet.IsComap v.operation E F')
  (hD₃ : RootSet.IsComap (ChainPoint.Hom.operation p) D₃ F)
  (hD' : RootSet.IsComap (ChainPoint.Hom.operation q) D' F')

include hH hu hv hp hq ha in
/-- The scalar of an idle run that composes trivially. -/
theorem scalar_eq_one_of_composites {ω₁ : c.RunDet D} {M : ModuleCat.{u} x.algebra}
    [Module.Invertible x.algebra M] {sq : x.SquareMap E M} (hsq : sq.IsBijective)
    (H : ∀ m m' : M, ∃ (ω₂ : c.RunDet D') (ω₃ : c.RunDet D₃) (b : y.RunDet F) (b' : y'.RunDet F'),
      ChainPoint.IsRunPushed u hE (sq (m ⊗ₜ m')) b ∧
        ChainPoint.IsRunPushed v hE' (sq (m ⊗ₜ m')) b' ∧ ChainPoint.IsRunPushed p hD₃ ω₃ b ∧
          ChainPoint.IsRunPushed q hD' ω₂ b' ∧
            ((∃ hs : RootSet.IsSplit D D' D₃, c.IsRunComposite hs ω₁ ω₂ ω₃) ∨
              ∃ hs : RootSet.IsSplit D' D D₃, c.IsRunComposite hs ω₂ ω₁ ω₃)) :
    hD.scalar ω₁ = 1 := by
  subst e
  obtain rfl : p = readMap u hf := hp.trans (Category.id_comp _)
  obtain rfl : q = readMap v hf' := hq.trans (Category.id_comp _)
  obtain ⟨b, hb, hba⟩ := ha
  obtain rfl : a = b := Fin.ext hba.symm
  have key (m m' : M) (z : x.algebra) (hz : z = hD.scalar ω₁) :
      z • sq (m ⊗ₜ m') = sq (m ⊗ₜ m') := by
    obtain ⟨ω₂, ω₃, b, b', h₁, h₂, h₃, h₄, ⟨hs, hc⟩ | ⟨hs, hc⟩⟩ := H m m'
    · exact scalar_smul_of_left hH hs hu hE hv hE' hf hf' h₁ h₂ hc hD₃ h₃ hD hb hD' h₄ z hz
    · exact scalar_smul_of_right hH hs hu hE hv hE' hf hf' h₁ h₂ hc hD₃ h₃ hD hb hD' h₄ z hz
  have hz (z : x.algebra) (hz : z = hD.scalar ω₁) : z = 1 := by
    refine FaithfulSMul.eq_of_smul_eq_smul (α := M ⊗[x.algebra] M) fun t => ?_
    rw [one_smul]
    induction t using TensorProduct.induction_on with
    | zero => exact smul_zero _
    | add t t' ht ht' => exact (smul_add _ t t').trans (congrArg₂ (· + ·) ht ht')
    | tmul m m' => exact hsq.1 ((map_smul sq _ _).trans (key m m' z hz))
  exact hz _ rfl

end Chains

variable {A B U V : RootedChainPoint.{u, u + 1} k H X} {u : B ⟶ U} {v : B ⟶ V} {s : A ⟶ U}
  {t : A ⟶ V} {h : A.chain.operation.src ⟶ A.chain.operation.tgt}
  {a : Fin A.chain.operation.src.index.card} {hg : ∀ i ∈ heckeInputs A.chain.operation, i = a}
  {hl : ∀ j, Reaches A.chain.operation a j → Reaches (otherOperation A.chain.operation h) a j}
  {f : otherOperation A.chain.operation h ⟶ U.chain.operation}
  (hf : (stepReading (h := h) hg hl).Follows (.self U.chain.operation) f
    (RootedChainPoint.Hom.chain s).operation)
  {f' : otherOperation A.chain.operation h ⟶ V.chain.operation}
  (hf' : (stepReading (h := h) hg hl).Follows (.self V.chain.operation) f'
    (RootedChainPoint.Hom.chain t).operation)
  (e : B.chain = readChain A.chain (stepReading (h := h) hg hl))
  (hu : (RootedChainPoint.toChain k H X).map u =
    eqToHom e ≫ readMap (RootedChainPoint.Hom.chain s) hf)
  (hv : (RootedChainPoint.toChain k H X).map v =
    eqToHom e ≫ readMap (RootedChainPoint.Hom.chain t) hf')

include hH hu hv in
/-- **Units have square one.** -/
theorem IsUnitRoot.isOne_square [IsIso (RootedChainPoint.Hom.chain s).map]
    [IsIso (RootedChainPoint.Hom.chain t).map] [IsIso (RootedChainPoint.Hom.chain u).map]
    [IsIso (RootedChainPoint.Hom.chain v).map] {D D' D₃ : RootSet B.chain.operation}
    (hD : IsIdleRun B.chain D) {r : B.root D} (hr : IsUnitRoot u v s t r)
    (hs : RootSet.IsSplit D D' D₃ ∨ RootSet.IsSplit D' D D₃) (ha : ∃ b ∈ D'.carrier, (b : ℕ) = a)
    {E : RootSet A.chain.operation} {F : RootSet U.chain.operation} {F' : RootSet V.chain.operation}
    (gu : RootSet.IsComap (RootedChainPoint.Hom.chain u).operation D₃ F)
    (gv : RootSet.IsComap (RootedChainPoint.Hom.chain v).operation D' F')
    (gs : RootSet.IsComap (RootedChainPoint.Hom.chain s).operation E F)
    (gt : RootSet.IsComap (RootedChainPoint.Hom.chain t).operation E F') :
    hD.IsOne (B.square D (r ⊗ₜ r)) := by
  have := A.invertible E
  refine scalar_eq_one_of_composites hH inferInstance inferInstance hf hf' e hu hv hD ha gs gt gu gv
    (A.square_bijective E) fun y y' => ?_
  obtain ⟨y₂, h₂⟩ := (bijective_root v gv).2 (t.root gt y)
  obtain ⟨y₂', h₂'⟩ := (bijective_root v gv).2 (t.root gt y')
  obtain ⟨y₃, h₃⟩ := (bijective_root u gu).2 (s.root gs y)
  obtain ⟨y₃', h₃'⟩ := (bijective_root u gu).2 (s.root gs y')
  obtain ⟨hl, hr'⟩ := hr gu gv gs gt y y₂ y₃ h₂ h₃
  obtain ⟨hl', hr''⟩ := hr gu gv gs gt y' y₂' y₃' h₂' h₃'
  refine ⟨B.square D' (y₂ ⊗ₜ y₂'), B.square D₃ (y₃ ⊗ₜ y₃'), _, _, s.root_square gs y y',
    t.root_square gt y y', h₃ ▸ h₃' ▸ u.root_square gu y₃ y₃',
    h₂ ▸ h₂' ▸ v.root_square gv y₂ y₂', ?_⟩
  rcases hs with hs | hs
  · exact Or.inl ⟨hs, hl hs ▸ hl' hs ▸ B.square_mul hs r r y₂ y₂'⟩
  · exact Or.inr ⟨hs, hr' hs ▸ hr'' hs ▸ B.square_mul hs y₂ y₂' r r⟩

include hH hu hv in
/-- **A chain with a step inserted has a unit at the new step**, of square one. -/
theorem exists_isUnitRoot_isOne [IsIso (RootedChainPoint.Hom.chain s).map]
    [IsIso (RootedChainPoint.Hom.chain t).map] [IsIso (RootedChainPoint.Hom.chain u).map]
    [IsIso (RootedChainPoint.Hom.chain v).map]
    (hs : IsStepSpan (RootedChainPoint.Hom.chain u).operation
      (RootedChainPoint.Hom.chain v).operation)
    (hA : ∀ E E' : RootSet A.chain.operation, E = E') {b : Fin B.chain.operation.src.index.card}
    (hba : (b : ℕ) = a) (hb : ∀ {S : RootSet B.chain.operation} {F : RootSet V.chain.operation},
      RootSet.IsComap (RootedChainPoint.Hom.chain v).operation S F → b ∈ S.carrier)
    {D : RootSet B.chain.operation} (hD : b ∉ D.carrier) :
    ∃ r : B.root D, IsUnitRoot u v s t r ∧
      ∃ h : IsIdleRun B.chain D, h.IsOne (B.square D (r ⊗ₜ r)) := by
  obtain ⟨D₁, D₂, D₃, S, E₁, E₂, -, -, hU, hV, -⟩ := hs.exists_runs
  have : Subsingleton (RootSet U.chain.operation) := ⟨fun E E' => (hU E).trans (hU E').symm⟩
  have : Subsingleton (RootSet V.chain.operation) := ⟨fun E E' => (hV E).trans (hV E').symm⟩
  obtain ⟨D', D₃, F, F', hs', hb', gu, gv⟩ := hs.exists_isSplit hb hD
  have gs := RootSet.isComap_comap (RootedChainPoint.Hom.chain s).operation F
  have gt := RootSet.isComap_comap (RootedChainPoint.Hom.chain t).operation F'
  rw [hA (RootSet.comap _ F') (RootSet.comap (RootedChainPoint.Hom.chain s).operation F)] at gt
  let ε : B.chain.algebra →+* A.chain.algebra :=
    (ChainPoint.Hom.map (eqToHom e : B.chain ⟶ _)).hom.toRingHom
  obtain ⟨r, hr⟩ := exists_isUnitRoot (ε := ε)
    (fun z => (congrArg (fun m : B.chain ⟶ U.chain => (ChainPoint.Hom.map m).hom z) hu).symm)
    (fun z => (congrArg (fun m : B.chain ⟶ V.chain => (ChainPoint.Hom.map m).hom z) hv).symm)
    hs' gu gv gs gt
  have hD' := isIdleRun_stepReading e (D := D) fun b' hb' h =>
    hD (Fin.ext (h.trans hba.symm) ▸ hb')
  exact ⟨r, hr, hD', hr.isOne_square hH hf hf' e hu hv hD' hs' ⟨b, hb', hba⟩ gu gv gs gt⟩

end SatakeTheory

end
