/-
The tautological trifunctor on the nerve of a tricategory.
-/
import Canon.Lemmas.StatementNotions.SegalNerve.Evaluation
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction
import Canon.Lemmas.StatementNotions.Trifunctor.UnitAxiom
import Canon.StatementNotions.MonoidalPseudofunctor

/-!
# The tautological trifunctor on the nerve of a tricategory

* `StatementNotions.SegalTricategory.CoherentString.segalForm`: the endomorphisms of an object of a
  tricategory, in Segal form.
* `StatementNotions.SegalTricategory.CoherentString.tautological`: the trifunctor that sends a string
  to its arrows.
-/

universe w v u u₀

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

namespace StatementNotions.SegalTricategory

variable {𝒯 : AlgebraicTricategory.{w, v, u, u₀}}

namespace CoherentString

variable {n : ℕ} {v : Fin (n + 1) → 𝒯.Obj} {i j k : Fin (n + 1)} (ij : i ≤ j) (jk : j ≤ k)

/-- The comparison of composites, as an equivalence. -/
def compositeEquivalence :
    Bicategory.Equivalence (Trifunctor.tensor (arrow (v := v) ij) (arrow jk))
      (arrow (ij.trans jk)) :=
  equivalenceOfTrans (composite ij jk) fun S =>
    have ⟨_, ⟨η⟩, ⟨ε⟩⟩ := S.isEquivalence_χ ij jk
    ⟨.mkOfAdjointifyCounit η ε, rfl⟩

/-- The comparison of identities, as an equivalence. -/
def unitEquivalence (i : Fin (n + 1)) :
    Bicategory.Equivalence (Trifunctor.identity (CoherentString v) (v i)) (arrow (le_refl i)) :=
  equivalenceOfTrans (unit i) fun S =>
    have ⟨_, ⟨η⟩, ⟨ε⟩⟩ := S.isEquivalence_ι i
    ⟨.mkOfAdjointifyCounit η ε, rfl⟩

/-- The Segal condition on the nerve. -/
abbrev IsSegalNerve (a : 𝒯.Obj) : Prop :=
  ∀ m : ℕ, Trifunctor.IsProduct fun i : Fin m => (nerve a).map (SimplexCategory.mkOfSucc i).op

/-- The endomorphisms of an object of a tricategory, in Segal form. -/
def segalForm {a : 𝒯.Obj} (h : IsSegalNerve a) : WeakMonoid.{w, max v w, max u v w} where
  toFunctor := nerve a
  isProduct := h

variable {a : 𝒯.Obj} (h : IsSegalNerve a)

/-- The arrows agree with their restrictions. -/
theorem arrow_restrict (s : LabelledSimplex PUnit.{1}) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) :
    (Trifunctor.restrict (segalForm h).strings s θ).comp (arrow (v := fun _ => a) ij) =
      arrow (v := fun _ => a) (θ.monotone ij) :=
  Bicat.pseudofunctor_ext rfl .rfl .rfl
    (heq_of_eq (funext fun _ => Iso.ext (Category.comp_id _)))
    (heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (Category.comp_id _)))

/-- The comparisons of composites agree with their restrictions. -/
theorem composite_restrict (s : LabelledSimplex PUnit.{1}) {m : ℕ}
    (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j k : Fin (m + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    (compositeEquivalence (v := fun _ => a) ij jk).hom.preWhisker
        (Trifunctor.restrict (segalForm h).strings s θ) ≍
      (compositeEquivalence (v := fun _ => a) (θ.monotone ij) (θ.monotone jk)).hom :=
  strongTrans_heq ((Trifunctor.comp_tensor _ _ _).trans
    (congrArg₂ Trifunctor.tensor (arrow_restrict h s θ ij) (arrow_restrict h s θ jk)))
    (arrow_restrict h s θ _) (fun _ => .rfl) fun _ => .rfl

/-- The comparisons of identities agree with their restrictions. -/
theorem unit_restrict (s : LabelledSimplex PUnit.{1}) {m : ℕ}
    (θ : Fin (m + 1) →o Fin (s.len + 1)) (i : Fin (m + 1)) :
    (unitEquivalence (v := fun _ => a) i).hom.preWhisker
        (Trifunctor.restrict (segalForm h).strings s θ) ≍
      (unitEquivalence (v := fun _ => a) (θ i)).hom :=
  strongTrans_heq (Trifunctor.comp_identity _ _) (arrow_restrict h s θ _) (fun _ => .rfl)
    fun _ => .rfl

/-- The comparisons of composites, with inverses that agree with their restrictions. -/
def composites (s : LabelledSimplex PUnit.{1}) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (Trifunctor.tensor (arrow (v := fun _ => a) ij) (arrow jk))
      (arrow (ij.trans jk)) :=
  Trifunctor.composites (D := (segalForm h).strings) (obj := fun _ => a)
    (hom := fun _ _ _ ij => arrow (v := fun _ => a) ij) (arrow_restrict h)
    (fun _ _ _ _ => compositeEquivalence) (composite_restrict h) s ij jk

/-- The comparisons of identities, with inverses that agree with their restrictions. -/
def units (s : LabelledSimplex PUnit.{1}) (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (Trifunctor.identity (CoherentString fun _ : Fin (s.len + 1) => a) a)
      (arrow (le_refl i)) :=
  Trifunctor.units (D := (segalForm h).strings) (obj := fun _ => a)
    (hom := fun _ _ _ ij => arrow (v := fun _ => a) ij) (arrow_restrict h)
    (fun _ => unitEquivalence) (unit_restrict h) s i

/-- The trifunctor that sends a string of endomorphisms to its arrows. -/
def tautological : Trifunctor (segalForm h).strings 𝒯 where
  segal s := h s.len
  obj _ := a
  hom _ _ _ ij := arrow (v := fun _ => a) ij
  hom_restrict := arrow_restrict h
  χ := composites h
  χ_restrict := Trifunctor.composites_restrict _ _ _
  ι := units h
  ι_restrict := Trifunctor.units_restrict _ _ _
  ω _ _ _ _ _ ij jk kl τ := ArrowString.ω (toArrowString τ) ij jk kl
  ω_naturality _ _ _ _ _ ij jk kl _ _ g := (ArrowString.Over.toMap g).ω_comm ij jk kl
  ω_restrict _ _ _ _ _ _ _ _ _ _ _ := .rfl
  γ _ _ _ ij τ := ArrowString.γ (toArrowString τ) ij
  γ_naturality _ _ _ ij _ _ g := (ArrowString.Over.toMap g).γ_comm ij
  γ_restrict _ _ _ _ _ _ _ := .rfl
  δ _ _ _ ij τ := ArrowString.δ (toArrowString τ) ij
  δ_naturality _ _ _ ij _ _ g := (ArrowString.Over.toMap g).δ_comm ij
  δ_restrict _ _ _ _ _ _ _ := .rfl
  hta1 := Trifunctor.hta1_iff_forall.2 fun _ _ _ _ _ _ ij jk kl lm τ =>
    ArrowString.hta1 _ ij jk kl lm (coherent τ).pentagonator
  hta2 := Trifunctor.hta2_iff_forall.2 fun _ _ _ _ ij jk τ =>
    ArrowString.hta2 _ ij jk (coherent τ).middleUnit

end CoherentString

end StatementNotions.SegalTricategory
