import Canon.DerivedGeometry.DG.LineConnection
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Cone

/-!
# The cone of an endomorphism of a module with connection

An element of the cone of a map of semifree modules is a pair of elements of the target and the
source.  The cone of an endomorphism of a module with connection has the connection that acts on
both parts.

## Main definitions

* `SatakeTheory.ConnectionModule.cone φ`: the cone of an endomorphism.
-/

universe u v

open CategoryTheory DerivedGeometry

noncomputable section

namespace SatakeTheory

namespace SemifreeModule

open DerivedGeometry.SemifreeModule

variable {k : Type v} [CommRing k] {A : DGAlgCat.{u} k} {M N : SemifreeModule A}

theorem smul_conePair (a : A.carrier) (y : N.basis →₀ A.carrier) (x : M.basis →₀ A.carrier) :
    a • conePair y x = conePair (a • y) (Twist.twist A a • x) := by
  rw [← conePair_coneTargetPart_coneSourcePart (a • conePair y x), coneTargetPart_smul,
    coneSourcePart_smul, coneTargetPart_conePair, coneSourcePart_conePair]

theorem conePair_add (y y' : N.basis →₀ A.carrier) (x x' : M.basis →₀ A.carrier) :
    conePair (y + y') (x + x') = conePair y x + conePair y' x' := by
  rw [← conePair_coneTargetPart_coneSourcePart (conePair y x + conePair y' x'), map_add, map_add,
    coneTargetPart_conePair, coneTargetPart_conePair, coneSourcePart_conePair,
    coneSourcePart_conePair]

variable (f : M.toDGModule ⟶ N.toDGModule)

/-- The part in the target of a homogeneous element of the cone. -/
theorem coneTargetPart_mem {n : ℤ} {z : N.basis ⊕ M.basis →₀ A.carrier}
    (hz : z ∈ (cone f).degSubgroup n) : coneTargetPart z ∈ N.degSubgroup n :=
  fun j => hz (.inl j)

/-- The part in the shifted source of a homogeneous element of the cone. -/
theorem coneSourcePart_mem {n : ℤ} {z : N.basis ⊕ M.basis →₀ A.carrier}
    (hz : z ∈ (cone f).degSubgroup n) : coneSourcePart z ∈ M.degSubgroup (n - 1) := fun i => by
  rw [show n - 1 - M.degree i = n - (M.degree i + 1) by ring]
  exact Twist.twist_mem (hz (.inr i))

end SemifreeModule

namespace ConnectionModule

variable {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k} {δ : DGDerivation R}
  {P Q : ConnectionModule δ}

/-- The map of dg modules underlying a map of modules with connection. -/
def toDGModuleHom (f : P ⟶ Q) : P.toSemifree.toDGModule ⟶ Q.toSemifree.toDGModule :=
  ⟨f.toLinearMap, f.map_mem, f.map_d⟩

/-- The combinations of the generators of a module with connection. -/
abbrev Comb (P : ConnectionModule δ) : Type u := P.toSemifree.basis →₀ R.obj.carrier

/-- The element of the cone of an endomorphism with given parts. -/
abbrev pair (P : ConnectionModule δ) (y x : Comb P) :
    P.toSemifree.basis ⊕ P.toSemifree.basis →₀ R.obj.carrier :=
  SemifreeModule.conePair (N := P.toSemifree) (M := P.toSemifree) y x

/-- The connection on combinations of generators. -/
def combDel (P : ConnectionModule δ) : Comb P →+ Comb P :=
  P.del

theorem combDel_smul (P : ConnectionModule δ) (r : R.obj.carrier) (u : Comb P) :
    combDel P (r • u) = δ.toLinearMap r • u + r • combDel P u :=
  P.del_smul r u

/-- The connection of the cone: it acts on both parts. -/
def coneDel (P : ConnectionModule δ) :
    (P.toSemifree.basis ⊕ P.toSemifree.basis →₀ R.obj.carrier) →+
      (P.toSemifree.basis ⊕ P.toSemifree.basis →₀ R.obj.carrier) :=
  AddMonoidHom.mk' (fun z => pair P (combDel P (SemifreeModule.coneTargetPart z))
      (combDel P (SemifreeModule.coneSourcePart z)))
    fun z w => by
      rw [map_add, map_add, map_add, map_add]
      exact SemifreeModule.conePair_add _ _ _ _

theorem coneDel_pair (P : ConnectionModule δ) (y x : Comb P) :
    coneDel P (pair P y x) = pair P (combDel P y) (combDel P x) := by
  change pair P _ _ = _
  rw [SemifreeModule.coneTargetPart_conePair, SemifreeModule.coneSourcePart_conePair]

/-- The cone of an endomorphism of a module with connection. -/
def cone (φ : P ⟶ P) : ConnectionModule δ where
  toSemifree := SemifreeModule.cone (toDGModuleHom φ)
  del := coneDel P
  del_mem hu := SemifreeModule.conePair_mem (toDGModuleHom φ)
    (P.del_mem (SemifreeModule.coneTargetPart_mem (toDGModuleHom φ) hu))
    (P.del_mem (SemifreeModule.coneSourcePart_mem (toDGModuleHom φ) hu))
  del_smul r u := by
    obtain ⟨y, x, rfl⟩ : ∃ y x, pair P y x = u :=
      ⟨_, _, SemifreeModule.conePair_coneTargetPart_coneSourcePart u⟩
    change coneDel P (r • pair P y x) = δ.toLinearMap r • pair P y x + r • coneDel P (pair P y x)
    rw [SemifreeModule.smul_conePair, coneDel_pair, coneDel_pair, SemifreeModule.smul_conePair,
      SemifreeModule.smul_conePair, ← SemifreeModule.conePair_add, combDel_smul, combDel_smul,
      δ.map_twist]
  del_d u := by
    obtain ⟨y, x, rfl⟩ : ∃ y x, pair P y x = u :=
      ⟨_, _, SemifreeModule.conePair_coneTargetPart_coneSourcePart u⟩
    have hd : ∀ y x : Comb P,
        (SemifreeModule.cone (toDGModuleHom φ)).toDGModule.d (pair P y x) =
          pair P (P.toSemifree.toDGModule.d y + φ.toLinearMap x) (-P.toSemifree.toDGModule.d x) :=
      SemifreeModule.extendD_conePair (toDGModuleHom φ)
    refine ((congrArg (coneDel P) (hd y x)).trans (coneDel_pair P _ _)).trans ?_
    refine Eq.trans ?_ ((congrArg (SemifreeModule.cone (toDGModuleHom φ)).toDGModule.d
      (coneDel_pair P y x)).trans (hd _ _)).symm
    refine congrArg₂ (pair P) ?_ ?_
    · exact (map_add P.del _ _).trans (congrArg₂ (· + ·) (P.del_d y) (φ.map_del x).symm)
    · exact (map_neg P.del _).trans (congrArg (- ·) (P.del_d x))

end ConnectionModule

end SatakeTheory
