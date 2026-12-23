import Canon.Lemmas.SatakeTheory.ModuleFibre.Proofs.StartEquivalence

/-!
# Chains without modifications and their maps

A chain over an operation by which no Hecke colour acts is a bundle with points of the curve, the
same at all nodes.  So its morphisms are the maps of the bundle with its root that respect the
points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.exists_idleHom`, `SatakeTheory.MainEquivalence.idleHom_ext`: the maps of
  such chains.
* `SatakeTheory.MainEquivalence.constantChain`: the chain of a bundle with points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory ClassicalLanglands
  LanglandsStatement LanglandsSpectral DerivedGeometry LanglandsTheory.Hecke
open SatakeTheory.ModuleFibre

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

section Maps

variable {A B : RootedGlobalChain.{u, u + 1} L} (hA : IsIdle A.chain.operation)
  (hB : IsIdle B.chain.operation)

omit [IsProper X.hom] in
/-- All nodes of an operation by which no Hecke colour acts are restrictions of any cut. -/
theorem _root_.SatakeTheory.ModuleFibre.IsIdle.cut_le {ρ : ModuleOperation.{u + 1}} (h : IsIdle ρ)
    (c : GlobalCut ρ) (n : GlobalNode ρ) : c.1 ≤ n := by
  have := h.subsingleton_globalCut
  rw [Subsingleton.elim c (GlobalCut.start ρ)]
  exact start_le_of_inputs_eq_empty (Set.subset_empty_iff.1 (n.inputs_subset.trans h.le))

include hA hB in
/-- **Maps of the bundle with its root** that respect the points are maps of chains. -/
theorem exists_idleHom (o : A.chain.operation ⟶ B.chain.operation)
    {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (m : A.rootPoint D ⟶ B.rootPoint c) (hp : ∀ i, B.chain.points i =
      testHom (BunPoint.Hom.map m.point) ≫ A.chain.points (ModuleOperation.labelMap o i)) :
    ∃ f : A ⟶ B, GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain f) = o ∧
      ∀ h, RootedGlobalChain.Hom.root f (D := D) (c := c) h = m := by
  have := hA.subsingleton_globalCut
  have := hB.subsingleton_globalCut
  obtain ⟨F, hF, hm⟩ := exists_chainHom (hB.cut_le c) o (D := D) (Subsingleton.elim _ _) m.point hp
  refine ⟨{
    chain := F
    root := fun {D' c'} _ => RootedGlobalChain.castPoint (Subsingleton.elim D' D) ≫ m ≫
      RootedGlobalChain.castPoint (Subsingleton.elim c c')
    root_point := fun {D' c'} h => by
      obtain rfl := Subsingleton.elim D' D
      obtain rfl := Subsingleton.elim c' c
      exact (congrArg SquareRootPoint.Hom.point
        ((Category.id_comp _).trans (Category.comp_id _))).trans (hm _).symm }, hF, fun _ => ?_⟩
  exact (Category.id_comp _).trans (Category.comp_id _)

include hA hB in
/-- **They are determined** by their maps of operations and of bundles with roots. -/
theorem idleHom_ext {f g : A ⟶ B} (ho : GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain f) =
      GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain g))
    {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation} {h h'}
    (e : RootedGlobalChain.Hom.root f (D := D) (c := c) h = RootedGlobalChain.Hom.root g h') :
    f = g := by
  have := hA.subsingleton_globalCut
  have := hB.subsingleton_globalCut
  refine RootedGlobalChain.Hom.ext' (chainHom_ext (hB.cut_le c) ho (congrArg Subtype.val h).le
    (congrArg Subtype.val h').le ((RootedGlobalChain.Hom.root_point f h).symm.trans
      ((congrArg SquareRootPoint.Hom.point e).trans (RootedGlobalChain.Hom.root_point g h'))))
    fun {D' c'} k k' => ?_
  obtain rfl := Subsingleton.elim D' D
  obtain rfl := Subsingleton.elim c' c
  exact congrArg SquareRootPoint.Hom.root e

end Maps

section Constant

variable {ρ : ModuleOperation.{u + 1}} (P : SquareRootPoint L)
  (x : Fin ρ.tgt.size → (testScheme P.point.algebra ⟶ X))

/-- The chain of a bundle with points, without its roots. -/
@[reducible] def constantFibre : (curveFibre X G ρ).obj :=
  ⟨LanglandsTheory.SingleBundle.constantBundle x P.point.torsor, rfl⟩

theorem exists_constantRoots : ∃ R : ∀ D : GlobalCut ρ, RootAt L ((cutFunctor D).obj
    (constantFibre P x)), ∀ D, ∃ f : P ⟶ (R D).point, BunPoint.Hom.map f.point = 𝟙 _ := by
  have ht (D : GlobalCut ρ) : ∃ t : P.point ⟶ (cutFunctor D).obj (constantFibre P x), t.map = 𝟙 _ :=
    LanglandsTheory.SingleBundle.exists_toCut _ P.point.torsor (cutAt (constantFibre P x) D).1
      (cutAt (constantFibre P x) D).2
  choose t ht using ht
  choose R n hn using fun D => exists_rootAt_push P (t D)
  exact ⟨R, fun D => ⟨n D, (congrArg BunPoint.Hom.map (hn D)).trans (ht D)⟩⟩

/-- **The chain of a bundle with a root and points** without modifications. -/
def constantChain : RootedGlobalChain.{u, u + 1} L :=
  (withRoots (constantFibre P x) (exists_constantRoots P x).choose).1

theorem exists_toConstant (c : GlobalCut (constantChain P x).chain.operation) :
    ∃ f : P ⟶ (constantChain P x).rootPoint c, BunPoint.Hom.map f.point = 𝟙 P.point.algebra := by
  obtain ⟨D, rfl⟩ := exists_cutAt_eq (constantFibre P x) c
  obtain ⟨f, hf⟩ := (exists_constantRoots P x).choose_spec D
  obtain ⟨m, hm⟩ := exists_withRootsHom (constantFibre P x) (exists_constantRoots P x).choose D
  refine ⟨f ≫ m, (congrArg BunPoint.Hom.map (SquareRootPoint.comp_point f m)).trans ?_⟩
  rw [hm]
  exact (Category.comp_id _).trans hf

/-- The bundle with its root is that of the chain at the start. -/
def toConstant : P ⟶ (constantChain P x).rootPoint (GlobalCut.start ρ) :=
  (exists_toConstant P x (GlobalCut.start ρ)).choose

theorem map_toConstant : BunPoint.Hom.map (toConstant P x).point = 𝟙 P.point.algebra :=
  (exists_toConstant P x (GlobalCut.start ρ)).choose_spec

instance : IsIso (toConstant P x) := by
  have : (squareRootGerbe L).p.IsHomLift (𝟙 P.point.algebra) (toConstant P x) :=
    IsHomLift.of_fac' _ _ _ rfl rfl ((map_toConstant P x).trans
      ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact LanglandsTheory.BunPicard.isIso_of_isHomLift_id (squareRootGerbe L) (toConstant P x)
    (R := P.point.algebra)

variable {P x} {σ τ : ModuleOperation.{u + 1}} {Q R : SquareRootPoint L}
  {y : Fin σ.tgt.size → (testScheme Q.point.algebra ⟶ X)}
  {z : Fin τ.tgt.size → (testScheme R.point.algebra ⟶ X)}

/-- A map of such chains is given by one of the bundles. -/
structure IsConstantHom (o : ρ ⟶ σ) (m : P ⟶ Q) (f : constantChain P x ⟶ constantChain Q y) :
    Prop where
  operation : GlobalChain.Hom.operation (RootedGlobalChain.Hom.chain f) = o
  root : ∀ h, toConstant P x ≫ RootedGlobalChain.Hom.root f h = m ≫ toConstant Q y

/-- **Maps of bundles that respect the points** give maps of chains. -/
theorem exists_isConstantHom (hρ : IsIdle ρ) (hσ : IsIdle σ) (o : ρ ⟶ σ) (m : P ⟶ Q)
    (hp : ∀ i, y i = testHom (BunPoint.Hom.map m.point) ≫ x (ModuleOperation.labelMap o i)) :
    ∃ f : constantChain P x ⟶ constantChain Q y, IsConstantHom o m f := by
  let m' := inv (toConstant P x) ≫ m ≫ toConstant Q y
  have e : toConstant P x ≫ m' = m ≫ toConstant Q y := IsIso.hom_inv_id_assoc _ _
  have h : BunPoint.Hom.map m'.point = BunPoint.Hom.map m.point := by
    have h := congrArg (fun f => BunPoint.Hom.map (SquareRootPoint.Hom.point f)) e
    refine (Category.id_comp _).symm.trans ((congrArg (· ≫ BunPoint.Hom.map m'.point)
      (map_toConstant P x)).symm.trans (h.trans ?_))
    exact (congrArg (_ ≫ ·) (map_toConstant Q y)).trans (Category.comp_id _)
  obtain ⟨f, hf, hr⟩ := exists_idleHom (A := constantChain P x) (B := constantChain Q y) hρ hσ o m'
    fun i => (hp i).trans (congrArg (testHom · ≫ _) h.symm)
  exact ⟨f, hf, fun h => (congrArg (toConstant P x ≫ ·) (hr h)).trans e⟩

/-- They are unique. -/
theorem IsConstantHom.unique (hρ : IsIdle ρ) (hσ : IsIdle σ) {o : ρ ⟶ σ} {m : P ⟶ Q}
    {f g : constantChain P x ⟶ constantChain Q y} (hf : IsConstantHom o m f)
    (hg : IsConstantHom o m g) : f = g := by
  have := hρ.subsingleton_globalCut
  have h (o' : ρ ⟶ σ) : GlobalCut.start ρ = (GlobalCut.start σ).lift o' := Subsingleton.elim _ _
  exact idleHom_ext (A := constantChain P x) (B := constantChain Q y) hρ hσ
    (hf.operation.trans hg.operation.symm) (h := h _) (h' := h _)
    ((cancel_epi (toConstant P x)).1 ((hf.root _).trans (hg.root _).symm))

/-- Identities. -/
theorem IsConstantHom.id : IsConstantHom (𝟙 ρ) (𝟙 P) (𝟙 (constantChain P x)) where
  operation := rfl
  root _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- Composites. -/
theorem IsConstantHom.comp (hρ : IsIdle ρ) (hσ : IsIdle σ) {o : ρ ⟶ σ} {o' : σ ⟶ τ} {m : P ⟶ Q}
    {m' : Q ⟶ R} {f : constantChain P x ⟶ constantChain Q y}
    {f' : constantChain Q y ⟶ constantChain R z} (hf : IsConstantHom o m f)
    (hf' : IsConstantHom o' m' f') : IsConstantHom (o ≫ o') (m ≫ m') (f ≫ f') where
  operation := congrArg₂ (· ≫ ·) hf.operation hf'.operation
  root h := by
    have := hρ.subsingleton_globalCut
    have := hσ.subsingleton_globalCut
    have h₁ (o : ρ ⟶ σ) : GlobalCut.start ρ = (GlobalCut.start σ).lift o := Subsingleton.elim _ _
    have h₂ (o : σ ⟶ τ) : GlobalCut.start σ = (GlobalCut.start τ).lift o := Subsingleton.elim _ _
    refine (congrArg (toConstant P x ≫ ·) (RootedGlobalChain.Hom.comp_root f f' h (h₁ _)
      (h₂ _))).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf.root _)).trans ?_))
    refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) (hf'.root _)).trans ?_)
    exact (Category.assoc _ _ _).symm

/-- The map of algebras is that of the bundles. -/
theorem IsConstantHom.map_eq (hρ : IsIdle ρ) {o : ρ ⟶ σ} {m : P ⟶ Q}
    {f : constantChain P x ⟶ constantChain Q y} (hf : IsConstantHom o m f) :
    GlobalChain.Hom.map (RootedGlobalChain.Hom.chain f) = BunPoint.Hom.map m.point := by
  have := hρ.subsingleton_globalCut
  have h (o : ρ ⟶ σ) : GlobalCut.start ρ = (GlobalCut.start σ).lift o := Subsingleton.elim _ _
  have e := congrArg (fun f => BunPoint.Hom.map (SquareRootPoint.Hom.point f)) (hf.root (h _))
  have e' := congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point f (h _))
  refine (Category.id_comp _).symm.trans ((congrArg₂ (· ≫ ·) (map_toConstant P x).symm
    e'.symm).trans (e.trans ?_))
  exact (congrArg (_ ≫ ·) (map_toConstant Q y)).trans (Category.comp_id _)

end Constant

end SatakeTheory.MainEquivalence

end
