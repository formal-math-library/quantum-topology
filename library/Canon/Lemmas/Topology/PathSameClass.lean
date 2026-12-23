/-
Homotopy classes of paths whose ends are equal but not by definition.
-/
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Path

/-!
# Paths in one class

* `Path.SameClass`: homotopy of paths whose ends are equal.
* `Path.sameClass_of_factor`: images of paths with the same ends in a simply connected space.
* `Path.SameClass.swap`, `Path.SameClass.swap₃`: the sides of a square moved round it.
-/

noncomputable section

open unitInterval

namespace Path

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {x x' x'' y y' y'' z z' : X}

/-- Two paths have equal ends and are homotopic. -/
def SameClass (p : Path x y) (q : Path x' y') : Prop :=
  ∃ (hx : x = x') (hy : y = y'), p.Homotopic (q.cast hx hy)

theorem sameClass_of_homotopic {p q : Path x y} (h : p.Homotopic q) : p.SameClass q := by
  exact ⟨rfl, rfl, h⟩

theorem sameClass_of_forall {p : Path x y} {q : Path x' y'} (h : ∀ t, p t = q t) :
    p.SameClass q := by
  have hx : x = x' := by rw [← p.source, h, q.source]
  have hy : y = y' := by rw [← p.target, h, q.target]
  subst hx hy
  rw [Path.ext (funext h)]
  exact ⟨rfl, rfl, Homotopic.refl _⟩

theorem SameClass.refl (p : Path x y) : p.SameClass p :=
  sameClass_of_homotopic (Homotopic.refl p)

theorem sameClass_cast (p : Path x y) (hx : x' = x) (hy : y' = y) :
    (p.cast hx hy).SameClass p :=
  sameClass_of_forall fun _ => rfl

namespace SameClass

variable {p : Path x y} {q : Path x' y'} {r : Path x'' y''}

theorem left_eq (h : p.SameClass q) : x = x' := h.fst

theorem right_eq (h : p.SameClass q) : y = y' := h.snd.fst

theorem homotopic {q : Path x y} (h : p.SameClass q) : p.Homotopic q := h.snd.snd

theorem symm (h : p.SameClass q) : q.SameClass p := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact sameClass_of_homotopic (Homotopic.symm h)

theorem trans (h : p.SameClass q) (h' : q.SameClass r) : p.SameClass r := by
  obtain ⟨rfl, rfl, h⟩ := h
  obtain ⟨rfl, rfl, h'⟩ := h'
  exact sameClass_of_homotopic (Homotopic.trans h h')

theorem comp {u : Path y z} {v : Path y' z'} (h : p.SameClass q) (h' : u.SameClass v) :
    (p.trans u).SameClass (q.trans v) := by
  obtain ⟨rfl, rfl, hpq⟩ := h
  obtain ⟨hy, rfl, huv⟩ := h'
  exact sameClass_of_homotopic (Homotopic.hcomp hpq huv)

theorem reverse (h : p.SameClass q) : p.symm.SameClass q.symm := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact sameClass_of_homotopic (Homotopic.symm₂ h)

theorem image (h : p.SameClass q) (f : C(X, Y)) :
    (p.map f.continuous).SameClass (q.map f.continuous) := by
  obtain ⟨rfl, rfl, h⟩ := h
  exact sameClass_of_homotopic (Homotopic.map h f)

end SameClass

theorem sameClass_assoc (p : Path x y) (q : Path y z) (r : Path z z') :
    ((p.trans q).trans r).SameClass (p.trans (q.trans r)) :=
  sameClass_of_homotopic ⟨Homotopy.transAssoc p q r⟩

theorem sameClass_refl_trans (p : Path x y) : ((Path.refl x).trans p).SameClass p :=
  sameClass_of_homotopic ⟨Homotopy.reflTrans p⟩

theorem sameClass_trans_refl (p : Path x y) : (p.trans (Path.refl y)).SameClass p :=
  sameClass_of_homotopic ⟨Homotopy.transRefl p⟩

theorem sameClass_trans_symm (p : Path x y) : (p.trans p.symm).SameClass (Path.refl x) :=
  sameClass_of_homotopic ⟨(Homotopy.reflTransSymm p).symm⟩

theorem sameClass_symm_trans (p : Path x y) : (p.symm.trans p).SameClass (Path.refl y) :=
  sameClass_of_homotopic ⟨(Homotopy.reflSymmTrans p).symm⟩

/-- Round a square the first sides give the class of the second ones. -/
theorem SameClass.swap {p : Path x y} {q : Path y z} {p' : Path x' y'} {q' : Path y' z'}
    (h : (p.trans q).SameClass (p'.trans q')) :
    (p.symm.trans (p'.cast h.left_eq rfl)).SameClass (q.trans (q'.symm.cast h.right_eq rfl)) := by
  obtain rfl := h.left_eq
  obtain rfl := h.right_eq
  have h1 : (p'.cast h.left_eq rfl).SameClass ((p.trans q).trans q'.symm) :=
    (sameClass_cast _ _ _).trans (((sameClass_trans_refl p').symm.trans
      ((SameClass.refl p').comp (sameClass_trans_symm q').symm)).trans
        ((sameClass_assoc _ _ _).symm.trans (h.symm.comp (SameClass.refl _))))
  refine ((SameClass.refl p.symm).comp (h1.trans (sameClass_assoc _ _ _))).trans
    ((sameClass_assoc _ _ _).symm.trans ?_)
  exact ((sameClass_symm_trans p).comp ((SameClass.refl q).comp
    (sameClass_cast _ _ _).symm)).trans (sameClass_refl_trans _)

/-- Round a square of three sides the first and last sides are moved. -/
theorem SameClass.swap₃ {a a' b b' c c' e e' : X} {p : Path a b} {m : Path b c} {r : Path e c}
    {p' : Path a' b'} {m' : Path b' c'} {r' : Path e' c'}
    (h : ((p.trans m).trans r.symm).SameClass ((p'.trans m').trans r'.symm)) :
    (m.trans (r.symm.trans (r'.cast h.right_eq rfl))).SameClass
      ((p.symm.trans (p'.cast h.left_eq rfl)).trans m') := by
  obtain rfl := h.left_eq
  obtain rfl := h.right_eq
  have h1 : (p.trans (m.trans (r.symm.trans r'))).SameClass (p'.trans m') :=
    (sameClass_assoc _ _ _).symm.trans ((sameClass_assoc _ _ _).symm.trans
      ((h.comp (SameClass.refl r')).trans ((sameClass_assoc _ _ _).trans
        (((SameClass.refl _).comp (sameClass_symm_trans r')).trans (sameClass_trans_refl _)))))
  have hr : (m.trans (r.symm.trans (r'.cast h.right_eq rfl))).SameClass
      (m.trans (r.symm.trans r')) :=
    (SameClass.refl m).comp ((SameClass.refl _).comp (sameClass_cast _ _ _))
  refine hr.trans (((sameClass_refl_trans _).symm.trans
    (((sameClass_symm_trans p).symm.comp (SameClass.refl _)).trans
      ((sameClass_assoc _ _ _).trans ((SameClass.refl p.symm).comp h1)))).trans ?_)
  exact (sameClass_assoc _ _ _).symm.trans
    (((SameClass.refl _).comp (sameClass_cast _ _ _).symm).comp (SameClass.refl _))

/-- Images of paths with the same ends in a simply connected space. -/
theorem sameClass_of_factor [SimplyConnectedSpace Y] (f : C(Y, X)) {a b : Y} (p q : Path a b)
    {p' : Path x y} {q' : Path x' y'} (hp : ∀ t, p' t = f (p t)) (hq : ∀ t, q' t = f (q t)) :
    p'.SameClass q' :=
  ((sameClass_of_forall (q := p.map f.continuous) hp).trans
    (sameClass_of_homotopic ((SimplyConnectedSpace.paths_homotopic p q).map f))).trans
      (sameClass_of_forall (p := q.map f.continuous) fun t => (hq t).symm)

end Path

end
