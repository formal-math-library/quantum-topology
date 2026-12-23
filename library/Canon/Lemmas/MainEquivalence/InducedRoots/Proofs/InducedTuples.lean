import Canon.Lemmas.LanglandsTheory.Hecke.SegalSquare.KeptLifts
import Canon.Lemmas.MainEquivalence.Families.Proofs.IdleTuples
import Canon.Lemmas.MainEquivalence.Isogeny.RootImages
import Canon.MainEquivalence.InducedRoots

/-!
# Induced bundles and their chains

A bundle of a group `M` with a root and points gives one of a group `G`.  Its chain, in which
nothing is modified, is the chain induced from that of the first bundle.

## Main definitions and results

* `SatakeTheory.MainEquivalence.IdleTuple.induced`: the induced bundle.
* `SatakeTheory.MainEquivalence.IdleTuple.exists_inducedIso`: its chain is the induced one.
-/

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement LanglandsTheory.Hecke
open MainEquivalence (inducedRoots twistedChains fromRootImage map_comp_fromRootImage inducedGlobal)
open MainEquivalence.LeviTwist (rootTwistAlong)
open SatakeTheory.ModuleFibre
open SatakeTheory.Tori (bunHopfMap)

noncomputable section

namespace SatakeTheory.MainEquivalence.IdleTuple

/-- Squares compose. -/
private theorem comp_eq_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {a b a' b' : C} {f : a ⟶ b} {r : a' ⟶ b'} {u : a ⟶ a'} {v : b ⟶ b'} (h : u ≫ r = f ≫ v)
    {A B P Q : D} {p : F.obj a ⟶ P} {q : F.obj b ⟶ Q} {x : P ⟶ Q} {y : Q ⟶ B} {z : P ⟶ A}
    {w : A ⟶ B} {n : F.obj a' ⟶ A} {m : F.obj b' ⟶ B} (h₁ : p ≫ x = F.map f ≫ q)
    (h₂ : q ≫ y = F.map v ≫ m) (h₃ : p ≫ z = F.map u ≫ n) (h₄ : F.map r ≫ m = n ≫ w) :
    p ≫ x ≫ y = p ≫ z ≫ w := by
  rw [← Category.assoc, h₁, Category.assoc, h₂, ← F.map_comp_assoc, ← h, F.map_comp_assoc, h₄,
    ← Category.assoc, ← h₃, Category.assoc]

section Chains

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {L : StackLine (bunStack X G)}

/-- Maps from the chain of a bundle to a chain without modifications are maps from the bundle. -/
theorem chainHom_ext {s : IdleTuple L} {B : RootedGlobalChain.{u, u + 1} L}
    (hB : IsIdle B.chain.operation) {φ ψ : s.chain ⟶ B} (h : φ.chain.operation = ψ.chain.operation)
    (h' : ∀ h₁ h₂, s.toStart ≫ φ.root (D := GlobalCut.start _) (c := GlobalCut.start _) h₁ =
      s.toStart ≫ ψ.root h₂) : φ = ψ := by
  have := s.isIdle.subsingleton_globalCut
  have hD : GlobalCut.start _ = (GlobalCut.start B.chain.operation).lift ψ.chain.operation :=
    this.elim _ _
  refine (existsUnique_toIdle (A := s.chain) hB ψ.chain.operation hD (ψ.root hD) fun i =>
    (ψ.chain.points_eq i).trans (congrArg (fun g => testHom g ≫ _) (congrArg BunPoint.Hom.map
      (ψ.root_point hD)).symm)).unique ⟨h, fun h₁ => ?_⟩ ⟨rfl, fun _ => rfl⟩
  exact (cancel_epi s.toStart).1 (h' h₁ hD)

/-- Squares of chains commute if those of their bundles do. -/
theorem chainHom_square {s t : IdleTuple L} {A B : RootedGlobalChain.{u, u + 1} L}
    (hA : IsIdle A.chain.operation) (hB : IsIdle B.chain.operation) {φ : s.chain ⟶ t.chain}
    {ψ : t.chain ⟶ B} {φ' : s.chain ⟶ A} {ψ' : A ⟶ B}
    (h : φ.chain.operation ≫ ψ.chain.operation = φ'.chain.operation ≫ ψ'.chain.operation)
    (h' : ∀ (h₁ h₂ h₃ h₄), s.toStart ≫ φ.root (D := GlobalCut.start _) (c := GlobalCut.start _) h₁ ≫
      ψ.root (c := GlobalCut.start _) h₂ = s.toStart ≫ φ'.root (c := GlobalCut.start _) h₃ ≫
        ψ'.root h₄) : φ ≫ ψ = φ' ≫ ψ' := by
  have h₁ := s.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
    ((GlobalCut.start _).lift φ.chain.operation)
  have h₂ := t.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
    ((GlobalCut.start _).lift ψ.chain.operation)
  have h₃ := s.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
    ((GlobalCut.start _).lift φ'.chain.operation)
  have h₄ := hA.subsingleton_globalCut.elim (GlobalCut.start _)
    ((GlobalCut.start _).lift ψ'.chain.operation)
  exact chainHom_ext hB h fun k k' => (congrArg (s.toStart ≫ ·)
    (RootedGlobalChain.Hom.comp_root φ ψ k h₁ h₂)).trans ((h' h₁ h₂ h₃ h₄).trans
      (congrArg (s.toStart ≫ ·) (RootedGlobalChain.Hom.comp_root φ' ψ' k' h₃ h₄)).symm)

end Chains

variable {k H H' : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing H'] [HopfAlgebra k H'] {π : H →ₐc[k] H'}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {L' R : StackLine (bunStack X (hopfGroup k H'))}
  (i : StackLine.Iso (L'.tensor (R.tensor R)) (L.pullback (bunHopfMap X π)))

/-- **The induced bundle** with the induced root and the same points. -/
def induced : IdleTuple L' ⥤ IdleTuple L where
  obj t := ⟨t.operation, t.isIdle, (rootTwistAlong (bunHopfMap X π) i).obj t.root, t.points⟩
  map {s t} f := ⟨Hom.operation (s := s) (t := t) f, (rootTwistAlong (bunHopfMap X π) i).map
    (Hom.root (s := s) (t := t) f), Hom.points_eq (s := s) (t := t) f⟩
  map_id _ := Hom.ext rfl ((rootTwistAlong (bunHopfMap X π) i).map_id _)
  map_comp _ _ := Hom.ext rfl ((rootTwistAlong (bunHopfMap X π) i).map_comp _ _)

/-- The twisted root of a chain is that of the induced chain. -/
def fromTwist (A : RootedGlobalChain.{u, u + 1} L') (c : GlobalCut A.chain.operation) :
    (rootTwistAlong (bunHopfMap X π) i).obj (A.rootPoint c) ⟶
      ((inducedRoots i).obj A).rootPoint c :=
  fromRootImage i (inducedGlobal π A.chain) (A := (twistedChains (StackLine.Iso.refl _)).obj A) c

/-- It commutes with maps of chains. -/
theorem map_comp_fromTwist {A B : RootedGlobalChain.{u, u + 1} L'} (f : A ⟶ B)
    {D : GlobalCut A.chain.operation} {c : GlobalCut B.chain.operation}
    (h : D = c.lift f.chain.operation) :
    (rootTwistAlong (bunHopfMap X π) i).map (f.root h) ≫ fromTwist i B c =
      fromTwist i A D ≫ ((inducedRoots i).map f).root h :=
  map_comp_fromRootImage (A := (twistedChains (StackLine.Iso.refl _)).obj A)
    (B := (twistedChains (StackLine.Iso.refl _)).obj B) i (inducedGlobal π A.chain)
      (inducedGlobal π B.chain) ((twistedChains (StackLine.Iso.refl _)).map f) h

/-- The induced bundle of a tuple, as that of the induced chain. -/
abbrev toInduced (t : IdleTuple L') : ((induced i).obj t).root ⟶
    ((inducedRoots i).obj t.chain).rootPoint (GlobalCut.start _) :=
  (rootTwistAlong (bunHopfMap X π) i).map t.toStart ≫ fromTwist i t.chain _

theorem map_toInduced (t : IdleTuple L') : (toInduced i t).point.map = 𝟙 _ :=
  (Category.comp_id _).trans t.map_toStart

theorem existsUnique_inducedMap (t : IdleTuple L') :
    ∃! φ : ((induced i).obj t).chain ⟶ (inducedRoots i).obj t.chain,
      φ.chain.operation = 𝟙 t.operation ∧
        ∀ h : GlobalCut.start _ = (GlobalCut.start _).lift φ.chain.operation,
          ((induced i).obj t).toStart ≫ φ.root h = toInduced i t := by
  have := t.isIdle.subsingleton_globalCut
  let s := (induced i).obj t
  have h₀ : (inv s.toStart).point.map = 𝟙 _ := by
    have h := congrArg (fun m => m.point.map) (IsIso.hom_inv_id s.toStart)
    exact (Category.id_comp _).symm.trans ((congrArg (· ≫ _) s.map_toStart.symm).trans h)
  obtain ⟨φ, hφ, hu⟩ := existsUnique_toIdle (A := s.chain) (B := (inducedRoots i).obj t.chain)
    t.isIdle (𝟙 t.operation) (D := GlobalCut.start _) (this.elim _ _)
    (inv s.toStart ≫ toInduced i t) fun j => by
      have h₁ : (inv s.toStart ≫ toInduced i t).point.map = 𝟙 _ :=
        (congrArg₂ (· ≫ ·) h₀ (map_toInduced i t)).trans (Category.comp_id _)
      exact ((congrArg (fun g => testHom g ≫ t.points j) h₁).trans ((congrArg (· ≫ t.points j)
        (PuncturedDiscData.testHom_id t.root.point.algebra)).trans (Category.id_comp _))).symm
  refine ⟨φ, ⟨hφ.1, fun h => ?_⟩, fun ψ hψ => hu ψ ⟨hψ.1, fun h => ?_⟩⟩
  · rw [hφ.2 h, IsIso.hom_inv_id_assoc]
  · rw [← hψ.2 h, IsIso.inv_hom_id_assoc]

/-- The map from the chain of the induced bundle to the induced chain. -/
def inducedMap (t : IdleTuple L') : (induced i ⋙ chains L).obj t ⟶
    (chains L' ⋙ inducedRoots i).obj t :=
  (existsUnique_inducedMap i t).choose

theorem isHomLift_inducedMap (t : IdleTuple L') :
    (rootedCurveBase L).IsHomLift (𝟙 (t.operation, t.root.point.algebra)) (inducedMap i t) := by
  obtain ⟨h, h'⟩ := (existsUnique_inducedMap i t).choose_spec.1
  have hD := t.isIdle.subsingleton_globalCut.elim (GlobalCut.start _)
    ((GlobalCut.start _).lift (existsUnique_inducedMap i t).choose.chain.operation)
  have e := congrArg BunPoint.Hom.map ((existsUnique_inducedMap i t).choose.root_point hD)
  have e' := congrArg (fun m => m.point.map) (h' hD)
  refine IsHomLift.of_fac' _ _ _ rfl rfl (Eq.trans (b := 𝟙 (t.operation, t.root.point.algebra))
    (Prod.ext h ?_) ((Category.id_comp _).trans (Category.comp_id _)).symm)
  exact e.symm.trans ((Category.id_comp _).symm.trans ((congrArg (· ≫ _)
    ((induced i).obj t).map_toStart.symm).trans (e'.trans (map_toInduced i t))))

theorem inducedMap_naturality {s t : IdleTuple L'} (f : s ⟶ t) :
    (induced i ⋙ chains L).map f ≫ inducedMap i t =
      inducedMap i s ≫ (chains L' ⋙ inducedRoots i).map f := by
  obtain ⟨h, h'⟩ := (existsUnique_inducedMap i s).choose_spec.1
  obtain ⟨l, l'⟩ := (existsUnique_inducedMap i t).choose_spec.1
  obtain ⟨g, g'⟩ := (existsUnique_chainMap f).choose_spec.1
  obtain ⟨r, r'⟩ := (existsUnique_chainMap ((induced i).map f)).choose_spec.1
  refine chainHom_square (s := (induced i).obj s) (t := (induced i).obj t) s.isIdle t.isIdle
    ((congrArg₂ (· ≫ ·) r l).trans ((Category.comp_id _).trans
      ((Category.id_comp _).symm.trans (congrArg₂ (· ≫ ·) h g).symm))) fun h₁ h₂ h₃ h₄ => ?_
  exact comp_eq_comp (rootTwistAlong (bunHopfMap X π) i).toFunctor (g' h₄) (r' h₁) (l' h₂) (h' h₃)
    (map_comp_fromTwist i (existsUnique_chainMap f).choose h₄)

/-- **The chain of the induced bundle** is the induced chain, naturally in operations, bundles and
points. -/
theorem exists_inducedIso : ∃ θ : chains L' ⋙ inducedRoots i ≅ induced i ⋙ chains L,
    ∀ t, (rootedCurveBase L).IsHomLift (𝟙 (t.operation, t.root.point.algebra)) (θ.hom.app t) := by
  have h (t : IdleTuple L') : IsIso (inducedMap i t) :=
    LanglandsTheory.Hecke.isIso_of_isHomLift_id (rootedCurveBase_existsUnique_factor L) _
      (isHomLift_inducedMap i t)
  refine ⟨(NatIso.ofComponents (fun t => asIso (inducedMap i t)) fun f =>
    inducedMap_naturality i f).symm, fun t => ?_⟩
  exact @IsHomLift.lift_id_inv _ _ _ _ (rootedCurveBase L) _ _ _ (asIso (inducedMap i t))
    (isHomLift_inducedMap i t)

end SatakeTheory.MainEquivalence.IdleTuple

end
