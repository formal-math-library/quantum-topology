/-
Stratified manifolds and bordisms with labels.
-/
import Canon.Lemmas.OrientedStratified.DisjointUnion

/-!
# Labelled stratified bordisms

A labelled closed stratified manifold carries a label at each of its points, and so does a labelled
bordism, whose labels are constant along the collars of its two ends.  Gluing, cylinders and
disjoint unions carry the labels along.

## Main definitions

* `OrientedStratified.LabelledClosed Λ n`, `OrientedStratified.LabelledBord M N`.
* `OrientedStratified.LabelledBord.Equiv`: equivalence of labelled bordisms.
* `OrientedStratified.LabelledBord.comp`, `OrientedStratified.LabelledBord.cylinder`,
  `OrientedStratified.LabelledBord.sum`, `OrientedStratified.LabelledBord.ofHomeo`: the operations
  of `OrientedStratified.Bord` with labels.
-/

open Set Filter Topology

universe u v

noncomputable section

namespace OrientedStratified

variable {Λ : Type v} {n : ℕ}

/-- A closed stratified manifold with a label at each of its points. -/
structure LabelledClosed (Λ : Type v) (n : ℕ) extends Closed.{u} n where
  /-- The label of a point. -/
  label : carrier → Λ

namespace LabelledClosed

/-- The empty labelled manifold. -/
def empty (Λ : Type v) (n : ℕ) : LabelledClosed.{u} Λ n where
  toClosed := Closed.empty n
  label := PEmpty.elim

/-- The disjoint union of two labelled manifolds. -/
def sum (M N : LabelledClosed.{u} Λ n) : LabelledClosed.{u} Λ n where
  toClosed := M.toClosed.sum N.toClosed
  label := Sum.elim M.label N.label

/-- A homeomorphism that is everywhere an isomorphism of oriented stratified manifolds and keeps the
labels. -/
structure IsIso (M N : LabelledClosed.{u} Λ n) (e : M.carrier ≃ₜ N.carrier) : Prop where
  isIso : Closed.IsIso (M := M.toClosed) (N := N.toClosed) e
  label_eq : ∀ x, N.label (e x) = M.label x

variable {M N P : LabelledClosed.{u} Λ n}

theorem isIso_refl (M : LabelledClosed.{u} Λ n) : IsIso M M (Homeomorph.refl _) :=
  ⟨Closed.isIso_refl _, fun _ => rfl⟩

theorem IsIso.symm {e : M.carrier ≃ₜ N.carrier} (he : IsIso M N e) : IsIso N M e.symm :=
  ⟨he.isIso.symm, fun x => by rw [← he.label_eq, e.apply_symm_apply]⟩

theorem IsIso.trans {e : M.carrier ≃ₜ N.carrier} {e' : N.carrier ≃ₜ P.carrier} (he : IsIso M N e)
    (he' : IsIso N P e') : IsIso M P (e.trans e') :=
  ⟨he.isIso.trans he'.isIso, fun x => (he'.label_eq _).trans (he.label_eq x)⟩

end LabelledClosed

/-- A bordism with labels, which along the collars are those of the two ends. -/
structure LabelledBord (M N : LabelledClosed.{u} Λ n) extends Bord M.toClosed N.toClosed where
  /-- The label of a point. -/
  label : carrier → Λ
  label_in : ∀ p, label (inCollar.toFun p) = M.label p.1
  label_out : ∀ p, label (outCollar.toFun p) = N.label p.1

namespace LabelledBord

variable {M N P M' N' : LabelledClosed.{u} Λ n}

/-- Two labelled bordisms are equivalent when some equivalence of bordisms keeps the labels. -/
def Equiv (W W' : LabelledBord M N) : Prop :=
  ∃ h, Bord.IsEquiv W.toBord W'.toBord h ∧ ∀ x, W'.label (h x) = W.label x

theorem equiv_equivalence : Equivalence (Equiv (M := M) (N := N)) where
  refl W := ⟨_, Bord.isEquiv_refl W.toBord, fun _ => rfl⟩
  symm := fun ⟨_, hh, hl⟩ => ⟨_, hh.symm, fun x => by rw [← hl, Homeomorph.apply_symm_apply]⟩
  trans := fun ⟨_, hh, hl⟩ ⟨_, hk, kl⟩ => ⟨_, hh.trans hk, fun x => (kl _).trans (hl x)⟩

/-- The labelled cylinder. -/
def cylinder (M : LabelledClosed.{u} Λ n) : LabelledBord M M where
  toBord := Bord.cylinder M.toClosed
  label p := M.label p.1
  label_in _ := rfl
  label_out _ := rfl

/-- Gluing of labelled bordisms. -/
def comp (W : LabelledBord M N) (V : LabelledBord N P) : LabelledBord M P where
  toBord := W.toBord.comp V.toBord
  label := GluedSpace.desc W.label V.label fun _ => (W.label_out _).trans (V.label_in _).symm
  label_in := W.label_in
  label_out := V.label_out

/-- The disjoint union of labelled bordisms. -/
def sum (W : LabelledBord M N) (V : LabelledBord M' N') : LabelledBord (M.sum M') (N.sum N') where
  toBord := W.toBord.sum V.toBord
  label := Sum.elim W.label V.label
  label_in := by rintro ⟨y | y, t⟩ <;> exact label_in _ _
  label_out := by rintro ⟨y | y, t⟩ <;> exact label_out _ _

/-- The incoming end reparametrised by an isomorphism. -/
def mapIn (W : LabelledBord M N) (e : M'.carrier ≃ₜ M.carrier) (he : LabelledClosed.IsIso M' M e) :
    LabelledBord M' N where
  toBord := W.toBord.mapIn e he.isIso
  label := W.label
  label_in p := (W.label_in _).trans (he.label_eq p.1)
  label_out := W.label_out

/-- The outgoing end reparametrised by an isomorphism. -/
def mapOut (W : LabelledBord M N) (e : N.carrier ≃ₜ N'.carrier) (he : LabelledClosed.IsIso N N' e) :
    LabelledBord M N' where
  toBord := W.toBord.mapOut e he.isIso
  label := W.label
  label_in := W.label_in
  label_out p := (W.label_out _).trans (he.symm.label_eq p.1)

/-- The cylinder of an isomorphism. -/
def ofHomeo (e : M.carrier ≃ₜ N.carrier) (he : LabelledClosed.IsIso M N e) : LabelledBord M N :=
  (cylinder M).mapOut e he

end LabelledBord

end OrientedStratified
