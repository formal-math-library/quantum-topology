import Canon.Lemmas.StatementNotions.Supercohomology.EvenCells.Words
import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleClasses
import Canon.Lemmas.StatementNotions.Supercohomology.Ising.Lines
import Canon.Lemmas.StatementNotions.Supercohomology.LineWords

/-!
# The phases of even cells of words in super vector spaces

If the multiplications of even cells of words are the lines of a cochain, the associators are
isomorphisms between products of lines, that is, multiples of the comparisons of these products.
The scalars are the phases of the cells.  The even cells at a vertex are again such cells, and the
pentagon gives their phases.

## Main definitions

* `StatementNotions.WordCells`: even cells of words in super vector spaces.
* `StatementNotions.WordCells.IsLine.phase`: the phases.

## Main results

* `StatementNotions.WordCells.existsUnique_phase`: lines and phases determine the even cells.
* `StatementNotions.WordCells.IsLine.phase_atVertex`: the phases at a vertex.
-/

open CategoryTheory Bicategory HigherFusion TensorCat

noncomputable section

namespace StatementNotions

open FurtherProofs Cells LineWords
open FurtherProofs.EmergentFermions (FermionLines sign sign_add sign_zero sign_one bit_cases)
open FurtherProofs.MultifusionClassification (PathObj)
open ShortProofs.HigherFusion.WittVertices
open UniversalMonoid (word word_injective)
open ComplementaryLemmas.SuperFusion (smallSuper)

/-- The lines of super vector spaces as words. -/
def lineWords : FermionLines (PositiveWord (smallSuper ℂ).carrier) :=
  haveI := (smallSuper ℂ).embedding_linear.1
  haveI := (smallSuper ℂ).embedding_linear.2.1
  superLines.map (positiveEmbedding (smallSuper ℂ))

instance : IsFusion ℂ (PositiveWord (smallSuper ℂ).carrier) := isFusion_positiveWord _ _

/-- The even cells of words in super vector spaces, with the lines of super vector spaces. -/
abbrev WordCells (ι : Type) := EvenCells ((superWords ℂ).reindex fun _ : ι => 0) superLines.line

namespace WordCells

variable {ι κ : Type}

/-- The multiplications are the lines of a cochain. -/
def IsLine (c : WordCells ι) (B : ι → ι → ι → ZMod 2) : Prop :=
  ∀ a b d, word (c.mul a b d) = word (((letters ℂ).lines superLines.line).name (B a b d))

/-- The multiplications are the lines of a cochain, and the associators are multiples of the
comparisons of products of these lines. -/
structure HasPhases (c : WordCells ι) (B : ι → ι → ι → ZMod 2) (M : ι → ι → ι → ι → ℂ) : Prop where
  mul_eq (a b d : ι) : (c.mul a b d : pt (smallSuper ℂ).carrier ⟶ pt _) = line lineWords (B a b d)
  assoc (a b d e : ι) : HasScalar lineWords (cell (c.assoc a b d e).hom) [B a b d, B a d e]
    [B b d e, B a b e, c.parity a b d e] (M a b d e)

namespace HasPhases

variable {c : WordCells ι} {B : ι → ι → ι → ZMod 2} {M : ι → ι → ι → ι → ℂ} (h : HasPhases c B M)
include h

theorem parity_eq (a b d e : ι) : c.parity a b d e = B b d e + B a d e + B a b e + B a b d := by
  have h := (h.assoc a b d e).sum_eq
  simp only [List.sum_cons, List.sum_nil, add_zero] at h
  have two : (2 : ZMod 2) = 0 := rfl
  linear_combination -h - (B b d e + B a b e) * two

theorem arrow_eq (a b t : ι) :
    ((c.square t a b).arrow : pt (smallSuper ℂ).carrier ⟶ pt _) = line lineWords (B a b t) :=
  (Strict.comp_id (B := positiveTwoCat (smallSuper ℂ).carrier ℂ) (a := pt _) _).trans
    (h.mul_eq a b t)

end HasPhases

/-- The names of the lines at a vertex of words. -/
abbrev lineNames (t : ι) : VertexNames ((superWords ℂ).reindex fun _ : ι => 0) t superLines.line :=
  (lettersAt t).lines superLines.line

theorem cell_iso_lineNames (t : ι) (b : ZMod 2) : cell ((lineNames t).iso b).hom = 1 := by
  have h := congrArg (single (smallSuper ℂ).carrier).map
    ((smallSuper ℂ).embedding.asEquivalence.functor_unitIso_comp (superLines.line b))
  rw [CategoryTheory.Functor.map_comp] at h
  let W : CentralCat ℂ ι (SuperVec ℂ).1 := (superWords ℂ).reindex fun _ : ι => 0
  have e : ((lineNames t).iso b).hom = 𝟙 ((W.central.fn t).obj (superLines.line b)) :=
    h.trans (CategoryTheory.Functor.map_id _ _)
  exact (congrArg cell e).trans (cell_id _)

namespace HasPhases

variable {c : WordCells ι} {B : ι → ι → ι → ZMod 2} {M : ι → ι → ι → ι → ℂ} (h : HasPhases c B M)
  {t : ι} (a b d e : ι)

theorem snd_eq : ((c.squareMul (lineNames t) a b d).snd : pt (smallSuper ℂ).carrier ⟶ pt _) =
    line lineWords (c.parity a b d t) :=
  Strict.id_comp (B := positiveTwoCat (smallSuper ℂ).carrier ℂ) (b := pt _) _

theorem snd_lineHom : ((c.lineHom (t := t) a b d e).snd : pt (smallSuper ℂ).carrier ⟶ pt _) =
    line lineWords (c.parity a b d e) := c.snd_lineHom a b d e

theorem comp_eq {f g : pt (smallSuper ℂ).carrier ⟶ pt _} {bs cs : List (ZMod 2)}
    (hf : f = lines lineWords bs) (hg : g = lines lineWords cs) :
    𝟙 (pt _) ≫ f ≫ 𝟙 (pt _) ≫ g ≫ 𝟙 (pt _) = lines lineWords (bs ++ cs) := by
  rw [Strict.id_comp, Strict.id_comp, Strict.comp_id, hf, hg, lines_append]

include h

theorem squareMul : HasScalar lineWords (cell (c.squareMul (lineNames t) a b d).iso.hom)
    [B a b d, B a d t] [B b d t, B a b t, c.parity a b d t] (M a b d t) := by
  refine (h.assoc a b d t).of_eq ((c.cell_squareMul (lineNames t) a b d).trans ?_)
  exact (congrArg (fun x => _ * c.lineCell a b d t x) (cell_iso_lineNames t _)).trans
    ((congrArg (_ * ·) (map_one _)).trans (mul_one _))

theorem right : HasScalar lineWords
    (cell (PathObj.Hom.right (c.squareMul (lineNames t) a b d) (c.square t d e)).iso.hom)
      [B a b d, B d e t, B a d t] [B d e t, B b d t, B a b t, c.parity a b d t]
        (sign (B a b d * B d e t) * M a b d t) :=
  (((hasScalar_cross (h.mul_eq a b d) (h.arrow_eq d e t)).right
    (eq_lines_singleton (h.arrow_eq a d t))).mul ((h.squareMul a b d).left
      (eq_lines_singleton (h.arrow_eq d e t)))).of_eq (PathObj.Hom.cell_iso_right _ _)

/-- The phase of the source of an associator of squares. -/
theorem source : HasScalar lineWords (cell (c.sourceHom (lineNames t) a b d e).iso.hom)
    [B a b d, B a d e, B a e t] [B d e t, B b d t, B a b t, c.parity a b d t, c.parity a d e t]
      (M a d e t * (sign (B a b d * B d e t) * M a b d t)) :=
  (((h.squareMul a d e).left (eq_lines_singleton (h.mul_eq a b d))).mul
    ((h.right a b d e).right (eq_lines_singleton (snd_eq a d e)))).of_eq
      (PathObj.Hom.cell_iso_comp _ _)

theorem left : HasScalar lineWords
    (cell (PathObj.Hom.left (c.square t a b) (c.squareMul (lineNames t) b d e)).iso.hom)
      [B b d e, B b e t, B a b t] [B d e t, B b d t, B a b t, c.parity b d e t]
        (M b d e t * sign (c.parity b d e t * B a b t)) :=
  (((h.squareMul b d e).right (eq_lines_singleton (h.arrow_eq a b t))).mul
    ((hasScalar_crossInv (h.arrow_eq a b t) (snd_eq b d e)).left (comp_eq
      (eq_lines_singleton (h.arrow_eq d e t)) (eq_lines_singleton (h.arrow_eq b d t))))).of_eq
        (PathObj.Hom.cell_iso_left _ _)

/-- The phase of the action of a line. -/
theorem lineHom : HasScalar lineWords (cell (c.lineHom (t := t) a b d e).iso.hom)
    [c.parity a b d e, B a e t] [B a e t, c.parity a b d e]
      (sign (c.parity a b d e * B a e t)) := by
  let A : pt (smallSuper ℂ).carrier ⟶ pt _ := (c.square t a e).arrow
  let g : pt (smallSuper ℂ).carrier ⟶ pt _ := line lineWords (c.parity a b d e)
  refine HasScalar.of_eq (hasScalar_crossInv (f := A) (g := g) (h.arrow_eq a e t) rfl)
    ((c.cell_iso_lineHom a b d e).trans ?_)
  have e₁ : Cells.right A (cell (𝟙 g)) = 1 := by rw [cell_id, map_one]
  exact (congrArg (fun x : Cells (positiveTwoCat (smallSuper ℂ).carrier ℂ) => x * _) e₁).trans
    (one_mul _)

/-- The phase of the target of an associator of squares. -/
theorem target : HasScalar lineWords (cell (c.targetHom (lineNames t) a b d e).iso.hom)
    [B b d e, B a b e, c.parity a b d e, B a e t]
    [B d e t, B b d t, B a b t, c.parity b d e t, c.parity a b e t, c.parity a b d e]
      (sign (c.parity a b d e * B a e t) * M a b e t *
        (M b d e t * sign (c.parity b d e t * B a b t))) := by
  have h' : HasScalar lineWords
      (cell ((c.squareMul (lineNames t) a b e).comp (c.lineHom a b d e)).iso.hom)
      [B a b e, c.parity a b d e, B a e t] [B b e t, B a b t, c.parity a b e t, c.parity a b d e]
        (sign (c.parity a b d e * B a e t) * M a b e t) :=
    (((h.lineHom a b d e).left (eq_lines_singleton (h.mul_eq a b e))).mul
      ((h.squareMul a b e).right (eq_lines_singleton (snd_lineHom a b d e)))).of_eq
        (PathObj.Hom.cell_iso_comp (c.squareMul (lineNames t) a b e) _)
  exact ((h'.left (eq_lines_singleton (h.mul_eq b d e))).mul
    ((h.left a b d e).right (ds := [c.parity a b e t, c.parity a b d e])
      (congrArg₂ (fun f g : pt (smallSuper ℂ).carrier ⟶ pt _ => f ≫ g) (snd_eq a b e)
        (eq_lines_singleton (snd_lineHom a b d e))))).of_eq (PathObj.Hom.cell_iso_comp _ _)

/-- The pentagon, as an equation of phases. -/
theorem pentagon {z : ℂ} (hz : HasScalar lineWords
    (cell ((c.atVertex (lineNames t)).assoc a b d e).hom) [c.parity a b d t, c.parity a d e t]
      [c.parity b d e t, c.parity a b e t, c.parity a b d e] z) :
    M a b d e * (sign (c.parity a b d e * B a e t) * M a b e t *
      (M b d e t * sign (c.parity b d e t * B a b t))) =
        M a d e t * (sign (B a b d * B d e t) * M a b d t) * z :=
  ((((h.assoc a b d e).right (eq_lines_singleton (h.arrow_eq a e t))).mul (h.target a b d e)).of_eq
    (c.pentagon (lineNames t) a b d e).symm).unique (id_line_ne_zero _)
      ((h.source a b d e).mul (hz.left (comp_eq (eq_lines_singleton (h.arrow_eq d e t))
        (comp_eq (eq_lines_singleton (h.arrow_eq b d t)) (eq_lines_singleton (h.arrow_eq a b t))))))

/-- Even cells are determined by their lines and phases. -/
theorem eq {c' : WordCells ι} (h' : HasPhases c' B M) : c = c' := by
  have hp (a b d e : ι) : c.parity a b d e = c'.parity a b d e :=
    (h.parity_eq a b d e).trans (h'.parity_eq a b d e).symm
  exact EvenCells.ext' (fun _ _ => rfl)
    (fun a b d => congrArg word ((h.mul_eq a b d).trans (h'.mul_eq a b d).symm)) hp
    fun a b d e => (h.assoc a b d e).eq (h'.assoc a b d e)
      (congrArg ([B b d e, B a b e, ·]) (hp a b d e))

end HasPhases

variable {c : WordCells ι} {B : ι → ι → ι → ZMod 2}

namespace IsLine

variable (h : c.IsLine B)
include h

theorem existsUnique_hasPhases :
    ∃! M : ι → ι → ι → ι → ℂˣ, HasPhases c B fun a b d e => M a b d e := by
  have h' (a b d : ι) : (c.mul a b d : pt (smallSuper ℂ).carrier ⟶ pt _) =
    line lineWords (B a b d) := word_injective (h a b d)
  have he (a b d e : ι) : ∃ z : ℂˣ, HasScalar lineWords (cell (c.assoc a b d e).hom)
      [B a b d, B a d e] [B b d e, B a b e, c.parity a b d e] z :=
    exists_hasScalar lineWords (c.assoc a b d e)
      (congrArg₂ (fun f g : pt (smallSuper ℂ).carrier ⟶ pt _ => f ≫ g) (h' a b d)
        (eq_lines_singleton (h' a d e)))
      ((Strict.id_comp (B := positiveTwoCat (smallSuper ℂ).carrier ℂ) (b := pt _) _).trans
        (congrArg₂ (fun f g : pt (smallSuper ℂ).carrier ⟶ pt _ => f ≫ g) (h' b d e)
          (congrArg₂ (fun f g : pt (smallSuper ℂ).carrier ⟶ pt _ => f ≫ g) (h' a b e)
            (eq_lines_singleton rfl))))
  choose M hM using he
  refine ⟨M, ⟨h', hM⟩, fun M' h' => ?_⟩
  funext a b d e
  exact Units.ext ((h'.assoc a b d e).unique (id_line_ne_zero _) (hM a b d e))

/-- The phases of the associators of even cells of words whose multiplications are lines. -/
def phase : ι → ι → ι → ι → ℂˣ := h.existsUnique_hasPhases.choose

theorem hasPhases : HasPhases c B fun a b d e => h.phase a b d e :=
  h.existsUnique_hasPhases.choose_spec.1

theorem phase_eq_of_hasPhases {M : ι → ι → ι → ι → ℂˣ}
    (h' : HasPhases c B fun a b d e => M a b d e) : h.phase = M :=
  h.existsUnique_hasPhases.unique h.hasPhases h'

/-- The phases only depend on the even cells and their lines. -/
theorem phase_congr {c' : WordCells ι} {B' : ι → ι → ι → ZMod 2} (h' : c'.IsLine B') (e : c = c')
    (e' : B = B') : h.phase = h'.phase := by
  subst e e'
  rfl

/-- The parities are the coboundary of the lines. -/
theorem parity_eq (a b d e : ι) : c.parity a b d e = B b d e + B a d e + B a b e + B a b d :=
  h.hasPhases.parity_eq a b d e

/-- The phases of a restriction. -/
theorem phase_restrict (f : κ → ι)
    (h' : IsLine (c.restrict f) fun a b d => B (f a) (f b) (f d)) (a b d e : κ) :
    h'.phase a b d e = h.phase (f a) (f b) (f d) (f e) :=
  congrFun₂ (congrFun₂ (h'.phase_eq_of_hasPhases
    (M := fun a b d e => h.phase (f a) (f b) (f d) (f e))
    ⟨fun a b d => h.hasPhases.mul_eq (f a) (f b) (f d), fun _ _ _ _ => h.hasPhases.assoc _ _ _ _⟩)
      a b) d e

/-- **The phases at a vertex.** -/
theorem phase_atVertex {t : ι}
    (h' : IsLine (c.atVertex (lineNames t)) fun a b d => c.parity a b d t) (a b d e : ι) :
    h'.phase a b d e = h.phase a b d e * h.phase a b e t * h.phase b d e t /
      (h.phase a b d t * h.phase a d e t) *
        (-1) ^ (c.parity a b d e * B a e t + c.parity b d e t * B a b t +
          B a b d * B d e t).val := by
  have e₁ := h.hasPhases.pentagon a b d e (h'.hasPhases.assoc a b d e)
  have hs (s : ZMod 2) : (((-1 : ℂˣ) ^ s.val : ℂˣ) : ℂ) = sign s := by
    obtain rfl | rfl := bit_cases s
    · rw [sign_zero, ZMod.val_zero, pow_zero, Units.val_one]
    · rw [sign_one, ZMod.val_one, pow_one, Units.val_neg, Units.val_one]
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_div_eq_div_val, hs, sign_add]
  have h₁ := (h.phase a b d t).ne_zero
  have h₂ := (h.phase a d e t).ne_zero
  have h₃ := FurtherProofs.EmergentFermions.sign_mul_self (B a b d * B d e t)
  field_simp
  linear_combination -sign (B a b d * B d e t) * e₁ -
    (h'.phase a b d e : ℂ) * h.phase a b d t * h.phase a d e t * h₃

end IsLine

/-- **Phases determine the even cells.** -/
theorem existsUnique_phase (B : ι → ι → ι → ZMod 2) (M : ι → ι → ι → ι → ℂˣ) :
    ∃! c : WordCells ι, ∃ h : c.IsLine B, h.phase = M := by
  let p (a b d e : ι) : ZMod 2 := B b d e + B a d e + B a b e + B a b d
  have hp (a b d e : ι) : [B a b d, B a d e].sum = [B b d e, B a b e, p a b d e].sum := by
    simp only [p, List.sum_cons, List.sum_nil, add_zero]
    have two : (2 : ZMod 2) = 0 := rfl
    linear_combination -(B b d e + B a b e) * two
  let L (s : ZMod 2) : pt (smallSuper ℂ).carrier ⟶ pt _ := line lineWords s
  choose x hx using fun a b d e => exists_iso lineWords
    (f := L (B a b d) ≫ L (B a d e)) (g := 𝟙 (pt _) ≫ L (B b d e) ≫ L (B a b e) ≫ L (p a b d e))
    (bs := [B a b d, B a d e]) (cs := [B b d e, B a b e, p a b d e])
    (congrArg (L _ ≫ ·) (eq_lines_singleton rfl)) ((Strict.id_comp _).trans
      (congrArg (L _ ≫ L _ ≫ ·) (eq_lines_singleton rfl))) (hp a b d e) (M a b d e)
  let c : WordCells ι :=
    { obj := fun _ _ => pt (smallSuper ℂ).carrier
      isInvertible_obj := fun _ _ => isInvertible_unit (D := (superWords ℂ).toGrayCat) 0
      mul := fun a b d => L (B a b d)
      isEquivalence_mul := fun a b d => isEquivalence_line lineWords (B a b d)
      parity := p
      assoc := x }
  have hc : HasPhases c B fun a b d e => M a b d e := ⟨fun _ _ _ => rfl, hx⟩
  exact ⟨c, ⟨fun _ _ _ => rfl, IsLine.phase_eq_of_hasPhases _ hc⟩, fun c' ⟨h, hM⟩ =>
    HasPhases.eq (hM ▸ h.hasPhases) hc⟩

end WordCells

end StatementNotions
