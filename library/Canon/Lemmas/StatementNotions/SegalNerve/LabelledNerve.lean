/-
The Segal nerve of a tricategory.
-/
import Canon.CobordismLurie.LabelledSimplex
import Canon.Lemmas.StatementNotions.SegalNerve.Segal

/-!
# The Segal nerve of a tricategory

The Segal nerve of a tricategory is the diagram of the bicategories of its coherent strings of
arrows, over the simplices with vertices labelled by objects. It satisfies the Segal condition.

* `StatementNotions.SegalTricategory.segalNerve`: the diagram.
* `StatementNotions.SegalTricategory.isSegal_segalNerve`: the Segal condition.
* `StatementNotions.SegalTricategory.evaluation`: the trifunctor that sends a string to its arrows.
-/

universe w v u x

noncomputable section

open CategoryTheory AlgebraicTricategory Opposite CobordismLurie
open Bicategory hiding idNat pasteNat
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod Simplicial

namespace StatementNotions.SegalTricategory

variable (S : AlgebraicTricategory.{w, v, u, x})

namespace CoherentString

variable {S} {l m n : ℕ} {v : Fin (n + 1) → S.Obj} {v' : Fin (m + 1) → S.Obj}
  {v'' : Fin (l + 1) → S.Obj} (θ : Fin (m + 1) →o Fin (n + 1)) (φ : Fin (l + 1) →o Fin (m + 1))

/-- Two successive restrictions of strings. -/
theorem restriction_comp_restriction :
    (restriction (v := v) θ).comp (restriction φ) = restriction (θ.comp φ) :=
  Bicat.pseudofunctor_ext rfl .rfl .rfl
    (heq_of_eq (funext fun _ => Iso.ext (Category.comp_id _)))
    (heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (Category.comp_id _)))

/-- The arrows of a restriction. -/
theorem restriction_comp_arrow {i j : Fin (m + 1)} (ij : i ≤ j) :
    (restriction (v := v) θ).comp (arrow ij) = arrow (v := v) (θ.monotone ij) :=
  Bicat.pseudofunctor_ext rfl .rfl .rfl
    (heq_of_eq (funext fun _ => Iso.ext (Category.comp_id _)))
    (heq_of_eq (funext fun _ => funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
      Iso.ext (Category.comp_id _)))

/-- The restriction of strings to some of the vertices, with given labels. -/
def pull (h : v ∘ θ = v') : CoherentString v ⥤ᵖ CoherentString v' :=
  h ▸ restriction θ

theorem pull_comp_pull (h : v ∘ θ = v') (h' : v' ∘ φ = v'') :
    (pull θ h).comp (pull φ h') = pull (θ.comp φ) (by rw [← h', ← h]; rfl) := by
  subst h h'
  exact restriction_comp_restriction θ φ

end CoherentString

/-- The Segal nerve of a tricategory: the bicategories of coherent strings of arrows. -/
def segalNerve : (LabelledSimplex S.Obj)ᵒᵖ ⥤ Bicat.{w, max v w, max u v w} where
  obj s := .of (CoherentString s.unop.vert)
  map f := CoherentString.pull f.unop.1.toOrderHom (funext f.unop.2)
  map_id s := by
    apply Bicat.pseudofunctor_ext <;> rfl
  map_comp f g := (CoherentString.pull_comp_pull ..).symm

variable {S}

/-- The nerve satisfies the Segal condition. -/
theorem isSegal_segalNerve : Trifunctor.IsSegal (segalNerve S) := by
  intro s
  refine ⟨fun σ σ' => ?_, fun b => ?_⟩
  · exact isEquivalence_pi'_of_comp _ (fun i => (CoherentString.arrow
        (v := s.vert ∘ (SimplexCategory.mkOfSucc i).toOrderHom) (Fin.zero_le 1)).mapFunctor
          (CoherentString.comap (SimplexCategory.mkOfSucc i).toOrderHom σ)
          (CoherentString.comap (SimplexCategory.mkOfSucc i).toOrderHom σ'))
      (fun i => CoherentString.isEquivalence_arrow _ _) (CoherentString.isEquivalence_spine σ σ')
  · obtain ⟨σ, hσ⟩ := CoherentString.exists_string (v := s.vert) fun i =>
      (CoherentString.toArrowString (b i)).arr 0 1 (Fin.zero_le 1)
    exact ⟨σ, fun i => equivalent_of_obj (CoherentString.arrow (v := s.vert ∘
      (SimplexCategory.mkOfSucc i).toOrderHom) (Fin.zero_le 1)) CoherentString.isEquivalence_arrow
        (hσ i)⟩

namespace CoherentString

variable (s : LabelledSimplex S.Obj) {i j k : Fin (s.len + 1)}

/-- The arrow of a string between two vertices, on the nerve. -/
def edge (ij : i ≤ j) : (segalNerve S).obj (op s) ⥤ᵖ S.Hom (s.vert i) (s.vert j) :=
  arrow (v := s.vert) ij

/-- The comparison of composites, on the nerve. -/
def edgeComposite (ij : i ≤ j) (jk : j ≤ k) : Bicategory.Equivalence
    (Trifunctor.tensor (edge s ij) (edge s jk)) (edge s (ij.trans jk)) :=
  compositeEquivalence (v := s.vert) ij jk

/-- The comparison of identities, on the nerve. -/
def edgeUnit (i : Fin (s.len + 1)) : Bicategory.Equivalence
    (Trifunctor.identity _ (s.vert i)) (edge s (le_refl i)) :=
  unitEquivalence (v := s.vert) i

variable {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1)) {i j k : Fin (m + 1)}

/-- The arrows agree with their restrictions. -/
theorem edge_restrict (ij : i ≤ j) :
    (Trifunctor.restrict (segalNerve S) s θ).comp (edge ⟨m, s.vert ∘ θ⟩ ij) =
      edge s (θ.monotone ij) :=
  restriction_comp_arrow (v := s.vert) θ ij

/-- The comparisons of composites agree with their restrictions. -/
theorem edgeComposite_restrict (ij : i ≤ j) (jk : j ≤ k) :
    (edgeComposite ⟨m, s.vert ∘ θ⟩ ij jk).hom.preWhisker (Trifunctor.restrict (segalNerve S) s θ) ≍
      (edgeComposite s (θ.monotone ij) (θ.monotone jk)).hom :=
  strongTrans_heq ((Trifunctor.comp_tensor _ _ _).trans
    (congrArg₂ Trifunctor.tensor (edge_restrict s θ ij) (edge_restrict s θ jk)))
    (edge_restrict s θ _) (fun _ => .rfl) fun _ => .rfl

/-- The comparisons of identities agree with their restrictions. -/
theorem edgeUnit_restrict (i : Fin (m + 1)) :
    (edgeUnit ⟨m, s.vert ∘ θ⟩ i).hom.preWhisker (Trifunctor.restrict (segalNerve S) s θ) ≍
      (edgeUnit s (θ i)).hom :=
  strongTrans_heq (Trifunctor.comp_identity _ _) (edge_restrict s θ _) (fun _ => .rfl)
    fun _ => .rfl

end CoherentString

open CoherentString (edge edge_restrict edgeComposite edgeComposite_restrict edgeUnit
  edgeUnit_restrict toArrowString coherent)

variable (S) in
/-- The trifunctor that sends a string to its arrows. -/
def evaluation : Trifunctor (segalNerve S) S where
  segal := isSegal_segalNerve
  obj a := a
  hom s _ _ ij := edge s ij
  hom_restrict s _ θ _ _ ij := edge_restrict s θ ij
  χ := Trifunctor.composites (D := segalNerve S) (obj := fun a => a)
    (hom := fun s _ _ ij => edge s ij) (fun s _ θ _ _ ij => edge_restrict s θ ij)
    (fun s _ _ _ => edgeComposite s) fun s _ θ _ _ _ => edgeComposite_restrict s θ
  χ_restrict := Trifunctor.composites_restrict _ _ _
  ι := Trifunctor.units (D := segalNerve S) (obj := fun a => a)
    (hom := fun s _ _ ij => edge s ij) (fun s _ θ _ _ ij => edge_restrict s θ ij)
    edgeUnit fun s _ θ => edgeUnit_restrict s θ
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

end StatementNotions.SegalTricategory
