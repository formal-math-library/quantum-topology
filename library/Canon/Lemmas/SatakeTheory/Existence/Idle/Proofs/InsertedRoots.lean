import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.StepInsertion
import Canon.Lemmas.SatakeTheory.Existence.Idle.Proofs.UnitSquares

/-!
# The root of an inserted idle step

A chain with a root and an idle step inserted has a natural unit at the new step, and its square is
one.  So the chains of the new steps have natural roots of square one.

## Main definitions and results

* `SatakeTheory.insertedStep`, `SatakeTheory.insertedImages`: the chains and their images.
* `SatakeTheory.nonempty_idleRoots`, `SatakeTheory.nonempty_idleRoots_attachStep`: the natural roots.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.FactorisationOperation DerivedGeometry SSet
  SatakeTheory.LocalHecke FactorisationOperad
open scoped TensorProduct

namespace SatakeTheory

section Generators

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

include hH in
/-- Morphisms of chains with roots keep elements of square one. -/
theorem isOne_square_map {A B : RootedChainPoint.{u, u + 1} k H X} (m : A ⟶ B)
    {D : RootSet A.chain.operation} {D' : RootSet B.chain.operation} (hA : IsIdleRun A.chain D)
    (hB : IsIdleRun B.chain D')
    (h : RootSet.IsComap (RootedChainPoint.Hom.chain m).operation D D') {r : A.root D}
    (hr : hA.IsOne (A.square D (r ⊗ₜ r))) : hB.IsOne (B.square D' (m.root h r ⊗ₜ m.root h r)) :=
  (hA.scalar_of_isRunPushed hH hB (RootedChainPoint.Hom.chain m) h (m.root_square h r r)).trans
    ((congrArg _ hr).trans (map_one _))

include hH in
/-- **Idle roots of images** of chains with natural roots of square one. -/
theorem nonempty_idleRoots_of_natTrans {𝒟 : Type*} [Category* 𝒟]
    {K L : 𝒟 ⥤ RootedChainPoint.{u, u + 1} k H X} (m : K ⟶ L)
    (r : ∀ d (G : RootSet (L.obj d).chain.operation),
      (K.obj d).root (RootSet.comap (RootedChainPoint.Hom.chain (m.app d)).operation G))
    (hi : ∀ d (G : RootSet (L.obj d).chain.operation), IsIdleRun (K.obj d).chain
      (RootSet.comap (RootedChainPoint.Hom.chain (m.app d)).operation G))
    (ho : ∀ d G, (hi d G).IsOne ((K.obj d).square _ (r d G ⊗ₜ r d G)))
    (hr : ∀ {d d'} (φ : d ⟶ d') {G G'} (h : RootSet.IsComap
      (RootedChainPoint.Hom.chain (K.map φ)).operation
        (RootSet.comap (RootedChainPoint.Hom.chain (m.app d)).operation G)
        (RootSet.comap (RootedChainPoint.Hom.chain (m.app d')).operation G')),
      (K.map φ).root h (r d G) = r d' G') : Nonempty (IdleRoots L) :=
  ⟨{ generators d :=
      { isIdleRun G := (hi d G).map (m.app d).chain (RootSet.isComap_comap _ G)
        root G := (m.app d).root (RootSet.isComap_comap _ G) (r d G)
        isOne_square G :=
          isOne_square_map hH (m.app d) (hi d G) _ (RootSet.isComap_comap _ G) (ho d G) }
     isMap {d d'} φ D D' h := by
      have h₁ := RootSet.isComap_comap (m.app d).chain.operation D
      have h₂ := RootSet.isComap_comap (m.app d').chain.operation D'
      have h₃ := isComap_of_square (m.naturality φ).symm h h₁
      exact (root_root_of_square (m.naturality φ).symm h h₁ h₃ h₂ (r d D)).trans
        (congrArg ((m.app d').root h₂) (hr φ h₃)) }⟩

end Generators

section Images

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ σ σ' τ : FactorisationOperation.{u + 1}} {Y : FactorisationOperad.{u + 1}} {h : Y ⟶ ρ.tgt}
  {r : NodeReading ρ h} {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ} {f' : otherOperation ρ h ⟶ σ'}
  {o' : ρ ⟶ σ'} {hf : r.Follows (.self σ) f o} {hf' : r.Follows (.self σ') f' o'}
  (J : StepInsertion hL hf hf')

variable (hL) in
/-- The map to the image of a chain with roots. -/
@[reducible]
def localImage (o : ρ ⟶ σ) (z : (localFibre hL ρ).obj) : z.1 ⟶ ((localTransport hL o).obj z).1 :=
  transportHom (RootedChainPoint.toBase k H X) (exists_isHomLift_of_leftFibrations hL) o z

/-- Chains with a step inserted. -/
@[reducible] def insertedStep : (localFibre hL ρ).toBasedCategory ⥤ᵇ
    (localFibre hL (otherOperation ρ h)).toBasedCategory :=
  (twice (localForget hL ρ)).comp J.functor

/-- Their images. -/
@[reducible] def insertedImages (g : otherOperation ρ h ⟶ τ) :
    (localFibre hL ρ).toBasedCategory ⥤ᵇ (localFibre hL τ).toBasedCategory :=
  (insertedStep J).comp (localTransport hL g)

end Images

section Inserted

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {ρ σ σ' τ : FactorisationOperation.{u + 1}} {h : ρ.src ⟶ ρ.tgt} {a : Fin ρ.src.index.card}
  {hg : ∀ i ∈ heckeInputs ρ, i = a}
  {hl : ∀ j, Reaches ρ a j → Reaches (otherOperation ρ h) a j}
  {f : otherOperation ρ h ⟶ σ} {o : ρ ⟶ σ} {f' : otherOperation ρ h ⟶ σ'} {o' : ρ ⟶ σ'}
  {hf : (stepReading (h := h) hg hl).Follows (.self σ) f o}
  {hf' : (stepReading (h := h) hg hl).Follows (.self σ') f' o'}
  (J : StepInsertion hL hf hf')

omit [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Runs over runs, for a map over a map of operations. -/
theorem exists_isComap_of_isMapOver {A B : ChainPoint.{u, u + 1} X (hopfGroup k H)} {m : A ⟶ B}
    {g : ρ ⟶ σ} (hm : IsMapOver (chainBase k H X) g m) {S : RootSet A.operation}
    {F : RootSet B.operation} (h : RootSet.IsComap (ChainPoint.Hom.operation m) S F) :
    ∃ (S' : RootSet ρ) (F' : RootSet σ), RootSet.IsComap g S' F' ∧
      ∀ (b : Fin A.operation.src.index.card) (a : Fin ρ.src.index.card), (b : ℕ) = a →
        (b ∈ S.carrier ↔ a ∈ S'.carrier) := by
  obtain ⟨rfl, rfl, _, e⟩ := hm
  have h' : ChainPoint.Hom.operation m = g :=
    (congrArg Prod.fst e).trans ((Category.id_comp _).trans (Category.comp_id g))
  exact ⟨S, F, h' ▸ h, fun b a hb => (Fin.ext hb : b = a) ▸ Iff.rfl⟩

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- The step that is kept. -/
theorem mem_of_kept (ha : ∀ {S : RootSet (otherOperation ρ h)} {F : RootSet σ'},
      RootSet.IsComap f' S F → a ∈ S.carrier) (w : (rootPairs hL ρ).obj)
    {b : Fin (J.functor.obj w).1.chain.operation.src.index.card} (hb : (b : ℕ) = a)
    {S : RootSet (J.functor.obj w).1.chain.operation}
    {F : RootSet ((localTransport hL o').obj w.snd).1.chain.operation}
    (hS : RootSet.IsComap (RootedChainPoint.Hom.chain (J.kept.app w)).operation S F) :
    b ∈ S.carrier := by
  obtain ⟨S', F', h', hb'⟩ := exists_isComap_of_isMapOver (J.isMapOver_kept w) hS
  exact (hb' b a hb).2 (ha h')

include hH in
/-- **There is a unit at the new step**, of square one. -/
theorem exists_insertedUnit (hs : IsStepSpan f f')
    (ha : ∀ {S : RootSet (otherOperation ρ h)} {F : RootSet σ'},
      RootSet.IsComap f' S F → a ∈ S.carrier) (z : (localFibre hL ρ).obj)
    {D : RootSet ((insertedStep J).obj z).1.chain.operation} (hD : ∀ b ∈ D.carrier, (b : ℕ) ≠ a) :
    ∃ r : ((insertedStep J).obj z).1.root D,
      IsUnitRoot (J.union.app ((twice (localForget hL ρ)).obj z))
        (J.kept.app ((twice (localForget hL ρ)).obj z)) (localImage hL o z) (localImage hL o' z) r ∧
      ∃ h : IsIdleRun ((insertedStep J).obj z).1.chain D,
        h.IsOne (((insertedStep J).obj z).1.square D (r ⊗ₜ r)) := by
  obtain ⟨A, rfl⟩ := z
  let z : (localFibre hL A.chain.operation).obj := ⟨A, rfl⟩
  let w := (twice (localForget hL A.chain.operation)).obj z
  have e : (J.functor.obj w).1.chain = readChain A.chain (stepReading (h := h) hg hl) :=
    congrArg Subtype.val (CategoryTheory.Functor.congr_obj
      (congrArg BasedFunctor.toFunctor J.forget_eq) w)
  have he : (toReadPairs J.forget_eq w).1 = eqToHom e := by
    have key : ∀ {A B : ChainFibre k H X (otherOperation _ h)} (e : A = B),
        (eqToHom e).1 = eqToHom (congrArg Subtype.val e) := by
      rintro _ _ rfl
      rfl
    exact key _
  have hu := J.union_chain w
  have hv := J.kept_chain w
  rw [he] at hu hv
  have hf₁ := follows_transport (hR := exists_isHomLift_of_leftFibrations hL) hf z
  have hf₂ := follows_transport (hR := exists_isHomLift_of_leftFibrations hL) hf' z
  have hv' : (RootedChainPoint.toChain k H X).map (J.kept.app w) = eqToHom e ≫ readImage hf' z :=
    hv.trans (congrArg (eqToHom e ≫ ·) ((congrArg (· ≫ readImage hf' z) (readMap_id _)).trans
      (Category.id_comp _)))
  let b : Fin (J.functor.obj w).1.chain.operation.src.index.card :=
    Fin.cast (congrArg (fun τ : FactorisationOperation.{u + 1} => τ.src.index.card)
      (J.functor.obj w).2.symm) a
  let u₁ : (J.functor.obj w).1 ⟶ ((localTransport hL o).obj z).1 := J.union.app w
  let v₁ : (J.functor.obj w).1 ⟶ ((localTransport hL o').obj z).1 := J.kept.app w
  have i₁ : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain u₁)) :=
    isIso_map_of_isMapOver (J.isMapOver_union w)
  have i₂ : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain v₁)) :=
    isIso_map_of_isMapOver (J.isMapOver_kept w)
  have i₃ : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (localImage hL o z))) :=
    isIso_map_of_isMapOver (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o z)
  have i₄ : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (localImage hL o' z))) :=
    isIso_map_of_isMapOver (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o' z)
  exact exists_isUnitRoot_isOne (A := A) hH (u := u₁) (v := v₁) (s := localImage hL o z)
    (t := localImage hL o' z) hf₁ hf₂ e hu hv'
    (hs.of_isMapOver (J.isMapOver_union w) (J.isMapOver_kept w))
    (eq_of_one_input fun x hx y hy => (hg x hx).trans (hg y hy).symm) (b := b) rfl
    (mem_of_kept J ha w rfl) fun hb => hD b hb rfl

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- Runs of a chain of one step are equal. -/
theorem eq_of_one_step (hg : ∀ i ∈ heckeInputs ρ, i = a) (z : (localFibre hL ρ).obj)
    (E E' : RootSet z.1.chain.operation) : E = E' := by
  obtain ⟨A, rfl⟩ := z
  exact eq_of_one_input (fun x hx y hy => (hg x hx).trans (hg y hy).symm) E E'

omit [IsAlgClosed k] [CharZero k] [ConnectedSpace (PrimeSpectrum H)] in
/-- **Morphisms keep the units.** -/
theorem map_insertedUnit (hs : IsStepSpan f f')
    (ha : ∀ {S : RootSet (otherOperation ρ h)} {F : RootSet σ'},
      RootSet.IsComap f' S F → a ∈ S.carrier) {z z' : (localFibre hL ρ).obj} (φ : z ⟶ z')
    {D : RootSet ((insertedStep J).obj z).1.chain.operation}
    {D' : RootSet ((insertedStep J).obj z').1.chain.operation} (hD : ∀ b ∈ D'.carrier, (b : ℕ) ≠ a)
    {r : ((insertedStep J).obj z).1.root D} {r' : ((insertedStep J).obj z').1.root D'}
    (hr : IsUnitRoot (J.union.app ((twice (localForget hL ρ)).obj z))
      (J.kept.app ((twice (localForget hL ρ)).obj z)) (localImage hL o z) (localImage hL o' z) r)
    (hr' : IsUnitRoot (J.union.app ((twice (localForget hL ρ)).obj z'))
      (J.kept.app ((twice (localForget hL ρ)).obj z')) (localImage hL o z') (localImage hL o' z')
        r')
    (hb : RootSet.IsComap (RootedChainPoint.Hom.chain ((insertedStep J).map φ).1).operation D D') :
    RootedChainPoint.Hom.root ((insertedStep J).map φ).1 hb r = r' := by
  let w := (twice (localForget hL ρ)).obj z
  let w' := (twice (localForget hL ρ)).obj z'
  let u : (J.functor.obj w).1 ⟶ ((localTransport hL o).obj z).1 := J.union.app w
  have i₁ : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain u)) :=
    isIso_map_of_isMapOver (J.isMapOver_union w)
  have i₂ : IsIso (ChainPoint.Hom.map (RootedChainPoint.Hom.chain (localImage hL o' z))) :=
    isIso_map_of_isMapOver (isMapOver_transportHom (exists_isHomLift_of_leftFibrations hL) o' z)
  let b : Fin (J.functor.obj w').1.chain.operation.src.index.card :=
    Fin.cast (congrArg (fun τ : FactorisationOperation.{u + 1} => τ.src.index.card)
      (J.functor.obj w').2.symm) a
  obtain ⟨S, D₃, F, F', hs', -, gu, gv⟩ := (hs.of_isMapOver (J.isMapOver_union w')
    (J.isMapOver_kept w')).exists_isSplit (b := b)
      (mem_of_kept J ha w' rfl) fun hb => hD b hb rfl
  have gs := RootSet.isComap_comap (RootedChainPoint.Hom.chain (localImage hL o z')).operation F
  have gt : RootSet.IsComap (RootedChainPoint.Hom.chain (localImage hL o' z')).operation
      (RootSet.comap (RootedChainPoint.Hom.chain (localImage hL o z')).operation F) F' :=
    (congrArg RootSet.carrier (eq_of_one_step hg z' _ _)).trans (RootSet.isComap_comap _ F')
  have hm {σ : FactorisationOperation.{u + 1}} (o : ρ ⟶ σ) :
      φ.1 ≫ localImage hL o z' = localImage hL o z ≫ ((localTransport hL o).map φ).1 :=
    (existsUnique_transportMap (RootedChainPoint.toBase k H X)
      (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) o
        φ).choose_spec.1.2.symm
  exact IsUnitRoot.map_eq (u := u) (t := localImage hL o' z) hr hr'
    (J.union.naturality ((twice (localForget hL ρ)).map φ))
    (J.kept.naturality ((twice (localForget hL ρ)).map φ)) (hm o) (hm o') hb hs' gu gv gs gt

include hH in
/-- **The images at the new step have natural roots of square one.** -/
theorem nonempty_idleRoots (hs : IsStepSpan f f')
    (ha : ∀ {S : RootSet (otherOperation ρ h)} {F : RootSet σ'},
      RootSet.IsComap f' S F → a ∈ S.carrier) (g : otherOperation ρ h ⟶ τ)
    (hn : ∀ {D : RootSet (otherOperation ρ h)} {G : RootSet τ},
      RootSet.IsComap g D G → a ∉ D.carrier) :
    Nonempty (IdleRoots ((insertedImages J g).toFunctor ⋙ Functor.Fiber.fiberInclusion)) := by
  let K := (insertedStep J).toFunctor ⋙ Functor.Fiber.fiberInclusion
  let L := (insertedImages J g).toFunctor ⋙ Functor.Fiber.fiberInclusion
  let m : K ⟶ L :=
    { app z := localImage hL g ((insertedStep J).obj z)
      naturality z z' φ := (existsUnique_transportMap (RootedChainPoint.toBase k H X)
        (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) g
          ((insertedStep J).map φ)).choose_spec.1.2.symm }
  have hD (z : (localFibre hL ρ).obj) (G : RootSet (L.obj z).chain.operation) :
      ∀ b ∈ (RootSet.comap (RootedChainPoint.Hom.chain (m.app z)).operation G).carrier,
        (b : ℕ) ≠ a := fun b hb hba => by
    obtain ⟨S', F', h', hb'⟩ := exists_isComap_of_isMapOver (isMapOver_transportHom
      (exists_isHomLift_of_leftFibrations hL) g ((insertedStep J).obj z))
        (RootSet.isComap_comap (RootedChainPoint.Hom.chain (m.app z)).operation G)
    exact hn h' ((hb' b a hba).1 hb)
  choose r hr hi ho using fun z G => exists_insertedUnit hH J hs ha z (hD z G)
  exact nonempty_idleRoots_of_natTrans hH m r hi ho fun φ G G' h =>
    map_insertedUnit J hs ha φ (hD _ G') (hr _ G) (hr _ G') h

end Inserted

section Attached

/-- The run over that of an input is the input. -/
theorem carrier_of_isComap_toInputIdentity {Y Z : FactorisationOperad.{u + 1}} {f : Y ⟶ Z}
    {s : Fin Z.index.card} {r : Fin Y.index.card}
    (hr : InfinityCat.positionMap FactorisationOperad.toFinPtd f r = some s)
    {S : RootSet (⟨Y, Z, f, s⟩ : FactorisationOperation.{u + 1})}
    {F : RootSet (colourIdentity Y r)} (h : RootSet.IsComap (toInputIdentity hr) S F) :
    S.carrier = {r} := by
  obtain ⟨x, hx⟩ := S.nonempty
  refine Set.eq_singleton_iff_nonempty_unique_mem.2 ⟨⟨x, hx⟩, fun y hy => ?_⟩
  obtain ⟨-, x', hx', hyx, -⟩ := h.subset hy
  exact (Option.some_injective _ hyx).trans (Option.some_injective _ (F.subset_heckeInputs hx').2)

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X))}
  {c : FactorisationColour.{u + 1}} {hc : c.isHecke = true} {j : c.Label} {p : Equiv.Perm (Fin 2)}
  (J : StepInsertion hL (follows_attachStep_output hc j p) (follows_attachStep_input hc j p))

include hH in
/-- **The new step of a chain with an idle step inserted has natural roots of square one.** -/
theorem nonempty_idleRoots_attachStep :
    Nonempty (IdleRoots ((insertedImages J (toInputIdentity (f := attachStep hc j p)
      (r := newStep (single c)) rfl)).toFunctor ⋙ Functor.Fiber.fiberInclusion)) :=
  nonempty_idleRoots (ρ := forgetOperation c) (h := attachStep hc j p)
    (a := keptStep (single c) (0 : Fin 1)) (hg := fun _ hx => eq_keptStep hx.2)
    (hl := fun i _ => ⟨rfl, i, rfl⟩) (hf := follows_attachStep_output hc j p)
    (hf' := follows_attachStep_input hc j p) hH J (isStepSpan_attachStep hc j p)
    (fun {S F} (h : RootSet.IsComap (toInputIdentity (f := attachStep hc j p)
      (r := keptStep (single c) (0 : Fin 1)) rfl) S F) =>
        (carrier_of_isComap_toInputIdentity rfl h).ge rfl)
    (toInputIdentity (f := attachStep hc j p) (r := newStep (single c)) rfl)
    fun h h' => Fin.succ_ne_zero _ ((carrier_of_isComap_toInputIdentity rfl h).le h')

end Attached

end SatakeTheory

end
