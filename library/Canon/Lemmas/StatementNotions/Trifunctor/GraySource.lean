/-
The axioms of a trifunctor out of a Gray category.
-/
import Canon.Lemmas.StatementNotions.Tricategory.GrayNerve
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction
import Canon.Lemmas.StatementNotions.Trifunctor.UnitAxiom

/-!
# Trifunctors out of a Gray category

Composition in a Gray category `G` is strictly associative and unital, so its pentagonator and its
middle unit cells are identities. In algebraic form, the data of a trifunctor from `G` to a
tricategory are pseudofunctors on the bicategories of morphisms of `G`, adjoint equivalences `χ` and
`ι`, and cells `ω`, `γ` and `δ` at composable 1-morphisms. These data are also data on the Segal
form of `G`, and satisfy the two axioms there precisely if they do so in algebraic form.

* `StatementNotions.GrayTrifunctorData`: the pseudofunctors and the comparisons `χ` and `ι`.
* `StatementNotions.GrayTrifunctorCells`: the cells `ω`, `γ` and `δ`.
* `StatementNotions.GrayTrifunctorCells.hta1_iff`, `StatementNotions.GrayTrifunctorCells.hta2_iff`: the
  axioms (HTA1) and (HTA2) in Segal form are those in algebraic form.
-/

universe w v u u₀ w' v' u' u₀' w₁ v₁ u₁ w₂ v₂ u₂

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans CategoryTheory.Prod

namespace StatementNotions

open Trifunctor GrayNerve SegalTricategory

attribute [local instance] piBicategory

section Transport

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] {B : Type u₂} [Bicategory.{w₂, v₂} B]

/-- A transformation, with its components in another form. -/
def transWithApp {F G : A ⥤ᵖ B} (θ : F ⟶ G) (app : ∀ x, F.obj x ⟶ G.obj x) (h : app = θ.app) :
    F ⟶ G :=
  .ofEq rfl θ app (h ▸ θ.naturality) (heq_of_eq h) (by subst h; rfl)

theorem transWithApp_eq {F G : A ⥤ᵖ B} (θ : F ⟶ G) (app : ∀ x, F.obj x ⟶ G.obj x)
    (h : app = θ.app) : transWithApp θ app h = θ := by
  subst h
  rfl

/-- An adjoint equivalence of pseudofunctors is also one between equal pseudofunctors, with the same
components. -/
theorem exists_equivalence_app {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G')
    (e : Bicategory.Equivalence F G) :
    ∃ e' : Bicategory.Equivalence F' G', ∀ x, e'.hom.app x ≍ e.hom.app x := by
  subst hF hG
  exact ⟨e, fun _ => .rfl⟩

end Transport

/-- The first data of a trifunctor from a Gray category `G` to a tricategory `𝒯`, in algebraic form:
the values of the objects, pseudofunctors on the bicategories of morphisms, and the comparisons `χ`
of composites and `ι` of identities, which are adjoint equivalences. -/
structure GrayTrifunctorData (G : GrayCategory.{w, v, u, u₀})
    (𝒯 : AlgebraicTricategory.{w', v', u', u₀'}) where
  /-- The values of the objects. -/
  obj : G.Obj → 𝒯.Obj
  /-- The pseudofunctors on the bicategories of morphisms. -/
  map (a b : G.Obj) : G.Hom a b ⥤ᵖ 𝒯.Hom (obj a) (obj b)
  /-- The comparison of composites. -/
  χ (a b c : G.Obj) : Bicategory.Equivalence
    (((map a b).prod (map b c)).comp (𝒯.comp _ _ _)) ((G.comp a b c).comp (map a c))
  /-- The comparison of identities. -/
  ι (a : G.Obj) : Bicategory.Equivalence (𝒯.id (obj a)) ((const _ (G.id a)).comp (map a a))

variable {G : GrayCategory.{w, v, u, u₀}} {𝒯 : AlgebraicTricategory.{w', v', u', u₀'}}

namespace GrayTrifunctorData

variable (F : GrayTrifunctorData G 𝒯) {a b c : G.Obj}

/-- The component of `χ` at two 1-morphisms with the composite `p`. -/
def χApp {f : G.Hom a b} {g : G.Hom b c} {p : G.Hom a c} (h : (G.comp a b c).obj (f, g) = p) :
    compObj 𝒯.comp ((F.map a b).obj f) ((F.map b c).obj g) ⟶ (F.map a c).obj p :=
  h ▸ (F.χ a b c).hom.app (f, g)

/-- The component of `ι` at the identity `i`. -/
def ιApp {i : G.Hom a a} (h : G.id a = i) : idObj 𝒯.id (F.obj a) ⟶ (F.map a a).obj i :=
  h ▸ (F.ι a).hom.app pt

section Strings

variable {A : Type u₁} [Bicategory.{w₁, v₁} A] (P : A ⥤ᵖ G.Hom a b) (Q : A ⥤ᵖ G.Hom b c)
  (R : A ⥤ᵖ G.Hom a c) (h : GrayNerve.mul P Q = R)

theorem pairing_comp_tensor :
    (pairing P Q).comp (((F.map a b).prod (F.map b c)).comp (𝒯.comp _ _ _)) =
      tensor (P.comp (F.map a b)) (Q.comp (F.map b c)) := by
  rw [← Pseudofunctor.comp_assoc]
  exact (congrArg (fun X => X.comp (𝒯.comp _ _ _))
    (pairing_comp_prodMap P Q (F.map a b) (F.map b c))).trans (Pseudofunctor.comp_assoc _ _ _)

include h in
theorem exists_composite : ∃ e : Bicategory.Equivalence
      (tensor (P.comp (F.map a b)) (Q.comp (F.map b c))) (R.comp (F.map a c)),
    (fun x => F.χApp (congrArg (fun X => X.obj x) h)) = e.hom.app := by
  subst h
  obtain ⟨e, he⟩ := exists_equivalence_app (F.pairing_comp_tensor P Q)
    (Pseudofunctor.comp_assoc _ _ _).symm (restrictEquivalence (pairing P Q) (F.χ a b c))
  exact ⟨e, funext fun x => (eq_of_heq (he x)).symm⟩

/-- The comparison of the composites of two families of 1-morphisms. -/
def composite : Bicategory.Equivalence
    (tensor (P.comp (F.map a b)) (Q.comp (F.map b c))) (R.comp (F.map a c)) :=
  withHom (transWithApp (F.exists_composite P Q R h).choose.hom _
    (F.exists_composite P Q R h).choose_spec) (F.exists_composite P Q R h).choose
    (transWithApp_eq _ _ _).symm

theorem exists_unit (I : A ⥤ᵖ G.Hom a a) (h : const A (G.id a) = I) :
    ∃ e : Bicategory.Equivalence (identity A (F.obj a)) (I.comp (F.map a a)),
      (fun x => F.ιApp (congrArg (fun X => X.obj x) h)) = e.hom.app := by
  subst h
  let T : A ⥤ᵖ LocallyDiscrete (Discrete PUnit.{1}) :=
    (Bicategory.Prod.sectL A pt).toPseudofunctor.comp (Bicategory.Prod.snd A _).toPseudofunctor
  have hT : T.comp ((const _ (G.id a)).comp (F.map a a)) =
      (const A (G.id a)).comp (F.map a a) := by
    rw [← Pseudofunctor.comp_assoc, comp_const]
  obtain ⟨e, he⟩ := exists_equivalence_app rfl hT (restrictEquivalence T (F.ι a))
  exact ⟨e, funext fun x => (eq_of_heq (he x)).symm⟩

/-- The comparison of identities, for a constant family. -/
def unit (I : A ⥤ᵖ G.Hom a a) (h : const A (G.id a) = I) :
    Bicategory.Equivalence (identity A (F.obj a)) (I.comp (F.map a a)) :=
  withHom (transWithApp (F.exists_unit I h).choose.hom _ (F.exists_unit I h).choose_spec)
    (F.exists_unit I h).choose (transWithApp_eq _ _ _).symm

end Strings

/-- The values of the edges of strings in `G`: those of the composites. -/
def segalHom (s : LabelledSimplex G.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j) :
    (diagram G).obj (op s) ⥤ᵖ 𝒯.Hom (F.obj (s.vert i)) (F.obj (s.vert j)) :=
  (segment (o := s.vert) j ij).comp (F.map (s.vert i) (s.vert j))

/-- The comparison of composites, on the Segal form of `G`. -/
def segalχ (s : LabelledSimplex G.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k) :
    Bicategory.Equivalence (tensor (F.segalHom s ij) (F.segalHom s jk))
      (F.segalHom s (ij.trans jk)) :=
  F.composite _ _ _ (segment_mul_segment (o := s.vert) k ij jk)

/-- The comparison of identities, on the Segal form of `G`. -/
def segalι (s : LabelledSimplex G.Obj) (i : Fin (s.len + 1)) :
    Bicategory.Equivalence (identity _ (F.obj (s.vert i))) (F.segalHom s (le_refl i)) :=
  F.unit _ (segment_self (o := s.vert) i).symm

end GrayTrifunctorData

/-- The constraint cells `ω`, `γ` and `δ` of a trifunctor from a Gray category, in algebraic form.
Each is given at composable 1-morphisms. The composites have names, with equations: by the strict
laws of `G`, both ways to compose three 1-morphisms have the same composite `p`, and a 1-morphism is
its own composite with an identity `i`. -/
structure GrayTrifunctorCells (F : GrayTrifunctorData G 𝒯) where
  /-- The cell `ω` at three composable 1-morphisms. -/
  ω {a b c d : G.Obj} {f : G.Hom a b} {g : G.Hom b c} {h : G.Hom c d} {fg : G.Hom a c}
    {gh : G.Hom b d} {p : G.Hom a d} (e₁ : (G.comp a b c).obj (f, g) = fg)
    (e₂ : (G.comp a c d).obj (fg, h) = p) (e₃ : (G.comp b c d).obj (g, h) = gh)
    (e₄ : (G.comp a b d).obj (f, gh) = p) :
    AssocCell (F.χApp e₁) (F.χApp e₂) (F.χApp e₃) (F.χApp e₄)
  /-- The cell `γ` at a 1-morphism. -/
  γ {a b : G.Obj} {i : G.Hom a a} {f : G.Hom a b} (e₁ : G.id a = i)
    (e₂ : (G.comp a a b).obj (i, f) = f) : LeftCell (F.ιApp e₁) (F.χApp e₂)
  /-- The cell `δ` at a 1-morphism. -/
  δ {a b : G.Obj} {i : G.Hom b b} {f : G.Hom a b} (e₁ : G.id b = i)
    (e₂ : (G.comp a b b).obj (f, i) = f) : RightCell (F.ιApp e₁) (F.χApp e₂)

namespace GrayTrifunctorCells

variable {F : GrayTrifunctorData G 𝒯} (C : GrayTrifunctorCells F)

/-- The axiom (HTA1) in algebraic form, at all quadruples of composable 1-morphisms `f`, `g`, `h`,
`k`. The pentagonator of `G` is the identity of the identity of their composite `p`. -/
def HTA1 : Prop :=
  ∀ {a b c d e : G.Obj} {f : G.Hom a b} {g : G.Hom b c} {h : G.Hom c d} {k : G.Hom d e}
    {fg : G.Hom a c} {gh : G.Hom b d} {hk : G.Hom c e} {fgh : G.Hom a d} {ghk : G.Hom b e}
    {p : G.Hom a e} (e₁ : (G.comp a b c).obj (f, g) = fg) (e₂ : (G.comp b c d).obj (g, h) = gh)
    (e₃ : (G.comp c d e).obj (h, k) = hk) (e₄ : (G.comp a c d).obj (fg, h) = fgh)
    (e₅ : (G.comp a b d).obj (f, gh) = fgh) (e₆ : (G.comp b d e).obj (gh, k) = ghk)
    (e₇ : (G.comp b c e).obj (g, hk) = ghk) (e₈ : (G.comp a d e).obj (fgh, k) = p)
    (e₉ : (G.comp a c e).obj (fg, hk) = p) (e₁₀ : (G.comp a b e).obj (f, ghk) = p),
    hta1Left (C.ω e₁ e₄ e₂ e₅) (C.ω e₅ e₈ e₆ e₁₀) (C.ω e₂ e₆ e₃ e₇) =
      hta1Right (C.ω e₁ e₉ e₇ e₁₀) (C.ω e₄ e₈ e₃ e₉) (mapAut (F.map a e) (Iso.refl (𝟙 p)))

/-- The axiom (HTA2) in algebraic form, at all pairs of composable 1-morphisms `f` and `g`. The
middle unit cell of `G` is the identity of the identity of their composite `p`. -/
def HTA2 : Prop :=
  ∀ {a b c : G.Obj} {f : G.Hom a b} {g : G.Hom b c} {i : G.Hom b b} {p : G.Hom a c}
    (e₁ : G.id b = i) (e₂ : (G.comp a b b).obj (f, i) = f) (e₃ : (G.comp b b c).obj (i, g) = g)
    (e₄ : (G.comp a b c).obj (f, g) = p),
    hta2Left (F.χApp e₄) (C.γ e₁ e₃) =
      hta2Right (C.ω e₂ e₄ e₃ e₄) (C.δ e₁ e₂) (mapAut (F.map a c) (Iso.refl (𝟙 p)))

section Segal

theorem segment_obj (s : LabelledSimplex G.Obj) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (τ : Strings s.vert) : (G.comp _ _ _).obj ((segment j ij).obj τ, (segment k jk).obj τ) =
      (segment k (ij.trans jk)).obj τ :=
  congrArg (fun X => X.obj τ) (segment_mul_segment (o := s.vert) k ij jk)

theorem segment_self_obj (s : LabelledSimplex G.Obj) (i : Fin (s.len + 1)) (τ : Strings s.vert) :
    G.id (s.vert i) = (segment i (le_refl i)).obj τ :=
  congrArg (fun X => X.obj τ) (segment_self (o := s.vert) i).symm

/-- The cells `ω` on the Segal form of `G`. -/
def segalω (s : LabelledSimplex G.Obj) {i j k l : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
    (kl : k ≤ l) (τ : (diagram G).obj (op s)) : AssocCell ((F.segalχ s ij jk).hom.app τ)
      ((F.segalχ s (ij.trans jk) kl).hom.app τ) ((F.segalχ s jk kl).hom.app τ)
      ((F.segalχ s ij (jk.trans kl)).hom.app τ) :=
  C.ω (segment_obj s ij jk τ) (segment_obj s (ij.trans jk) kl τ) (segment_obj s jk kl τ)
    (segment_obj s ij (jk.trans kl) τ)

/-- The cells `γ` on the Segal form of `G`. -/
def segalγ (s : LabelledSimplex G.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j)
    (τ : (diagram G).obj (op s)) :
    LeftCell ((F.segalι s i).hom.app τ) ((F.segalχ s (le_refl i) ij).hom.app τ) :=
  C.γ (segment_self_obj s i τ) (segment_obj s (le_refl i) ij τ)

/-- The cells `δ` on the Segal form of `G`. -/
def segalδ (s : LabelledSimplex G.Obj) {i j : Fin (s.len + 1)} (ij : i ≤ j)
    (τ : (diagram G).obj (op s)) :
    RightCell ((F.segalι s j).hom.app τ) ((F.segalχ s ij (le_refl j)).hom.app τ) :=
  C.δ (segment_self_obj s j τ) (segment_obj s ij (le_refl j) τ)

end Segal

variable {a b c d e : G.Obj}

/-- The equation of (HTA1) does not depend on the names of the 1-morphisms and composites. -/
theorem hta1_congr {f f' : G.Hom a b} {g g' : G.Hom b c} {h h' : G.Hom c d} {k k' : G.Hom d e}
    {fg fg' : G.Hom a c} {gh gh' : G.Hom b d} {hk hk' : G.Hom c e} {fgh fgh' : G.Hom a d}
    {ghk ghk' : G.Hom b e} {p p' : G.Hom a e} (hf : f = f') (hg : g = g') (hh : h = h')
    (hk₀ : k = k') (e₁ : (G.comp a b c).obj (f, g) = fg) (e₂ : (G.comp b c d).obj (g, h) = gh)
    (e₃ : (G.comp c d e).obj (h, k) = hk) (e₄ : (G.comp a c d).obj (fg, h) = fgh)
    (e₅ : (G.comp a b d).obj (f, gh) = fgh) (e₆ : (G.comp b d e).obj (gh, k) = ghk)
    (e₇ : (G.comp b c e).obj (g, hk) = ghk) (e₈ : (G.comp a d e).obj (fgh, k) = p)
    (e₉ : (G.comp a c e).obj (fg, hk) = p) (e₁₀ : (G.comp a b e).obj (f, ghk) = p)
    (e₁' : (G.comp a b c).obj (f', g') = fg') (e₂' : (G.comp b c d).obj (g', h') = gh')
    (e₃' : (G.comp c d e).obj (h', k') = hk') (e₄' : (G.comp a c d).obj (fg', h') = fgh')
    (e₅' : (G.comp a b d).obj (f', gh') = fgh') (e₆' : (G.comp b d e).obj (gh', k') = ghk')
    (e₇' : (G.comp b c e).obj (g', hk') = ghk') (e₈' : (G.comp a d e).obj (fgh', k') = p')
    (e₉' : (G.comp a c e).obj (fg', hk') = p') (e₁₀' : (G.comp a b e).obj (f', ghk') = p')
    (H : hta1Left (C.ω e₁ e₄ e₂ e₅) (C.ω e₅ e₈ e₆ e₁₀) (C.ω e₂ e₆ e₃ e₇) =
      hta1Right (C.ω e₁ e₉ e₇ e₁₀) (C.ω e₄ e₈ e₃ e₉) (Iso.refl _)) :
    hta1Left (C.ω e₁' e₄' e₂' e₅') (C.ω e₅' e₈' e₆' e₁₀') (C.ω e₂' e₆' e₃' e₇') =
      hta1Right (C.ω e₁' e₉' e₇' e₁₀') (C.ω e₄' e₈' e₃' e₉') (Iso.refl _) := by
  subst hf hg hh hk₀ e₁ e₂ e₃ e₄ e₆ e₈ e₁' e₂' e₃' e₄' e₆' e₈'
  exact H

/-- The equation of (HTA2) does not depend on the names of the 1-morphisms and composites. -/
theorem hta2_congr {f f' : G.Hom a b} {g g' : G.Hom b c} {i i' : G.Hom b b} {p p' : G.Hom a c}
    (hf : f = f') (hg : g = g') (e₁ : G.id b = i) (e₂ : (G.comp a b b).obj (f, i) = f)
    (e₃ : (G.comp b b c).obj (i, g) = g) (e₄ : (G.comp a b c).obj (f, g) = p)
    (e₁' : G.id b = i') (e₂' : (G.comp a b b).obj (f', i') = f')
    (e₃' : (G.comp b b c).obj (i', g') = g') (e₄' : (G.comp a b c).obj (f', g') = p')
    (H : hta2Left (F.χApp e₄) (C.γ e₁ e₃) =
      hta2Right (C.ω e₂ e₄ e₃ e₄) (C.δ e₁ e₂) (Iso.refl _)) :
    hta2Left (F.χApp e₄') (C.γ e₁' e₃') =
      hta2Right (C.ω e₂' e₄' e₃' e₄') (C.δ e₁' e₂') (Iso.refl _) := by
  subst hf hg e₁ e₄ e₁' e₄'
  exact H

/-- **The axiom (HTA1) in Segal form is that in algebraic form**, for the trifunctors out of a Gray
category. -/
theorem hta1_iff :
    Trifunctor.HTA1 isSegal_diagram F.segalHom F.segalχ C.segalω ↔ C.HTA1 := by
  constructor
  · intro H a b c d e f g h k fg gh hk fgh ghk p e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀
    let o : Fin 5 → G.Obj := ![a, b, c, d, e]
    let τ : Strings o := fun t => match t with
      | 0 => f
      | 1 => g
      | 2 => h
      | 3 => k
    have ht (t : Fin 4) : (segment (o := o) t.succ (Fin.castSucc_le_succ t)).obj τ = τ t :=
      congrArg (fun X => X.obj τ) (segment_castSucc_succ (o := o) t)
    have h₀ := (H ⟨4, o⟩ (Fin.castSucc_le_succ (0 : Fin 4)) (Fin.castSucc_le_succ (1 : Fin 4))
      (Fin.castSucc_le_succ (2 : Fin 4)) (Fin.castSucc_le_succ (3 : Fin 4)) τ).trans
        (congrArg (hta1Right _ _) (mapAut_refl _ _))
    rw [mapAut_refl]
    exact C.hta1_congr (ht 0) (ht 1) (ht 2) (ht 3) _ _ _ _ _ _ _ _ _ _
      e₁ e₂ e₃ e₄ e₅ e₆ e₇ e₈ e₉ e₁₀ h₀
  · intro H s i j k l m ij jk kl lm τ
    have h₀ := H (segment_obj s ij jk τ) (segment_obj s jk kl τ) (segment_obj s kl lm τ)
      (segment_obj s (ij.trans jk) kl τ) (segment_obj s ij (jk.trans kl) τ)
      (segment_obj s (jk.trans kl) lm τ) (segment_obj s jk (kl.trans lm) τ)
      (segment_obj s (ij.trans (jk.trans kl)) lm τ) (segment_obj s (ij.trans jk) (kl.trans lm) τ)
      (segment_obj s ij (jk.trans (kl.trans lm)) τ)
    rw [mapAut_refl] at h₀ ⊢
    exact h₀

/-- **The axiom (HTA2) in Segal form is that in algebraic form**, for the trifunctors out of a Gray
category. -/
theorem hta2_iff :
    Trifunctor.HTA2 isSegal_diagram F.segalHom F.segalχ F.segalι C.segalω C.segalγ C.segalδ ↔
      C.HTA2 := by
  constructor
  · intro H a b c f g i p e₁ e₂ e₃ e₄
    let o : Fin 3 → G.Obj := ![a, b, c]
    let τ : Strings o := fun t => match t with
      | 0 => f
      | 1 => g
    have ht (t : Fin 2) : (segment (o := o) t.succ (Fin.castSucc_le_succ t)).obj τ = τ t :=
      congrArg (fun X => X.obj τ) (segment_castSucc_succ (o := o) t)
    have h₀ := (H ⟨2, o⟩ (Fin.castSucc_le_succ (0 : Fin 2)) (Fin.castSucc_le_succ (1 : Fin 2))
      τ).trans (congrArg (hta2Right _ _) (mapAut_refl _ _))
    rw [mapAut_refl]
    exact C.hta2_congr (ht 0) (ht 1) _ _ _ _ e₁ e₂ e₃ e₄ h₀
  · intro H s i j k ij jk τ
    have h₀ := H (segment_self_obj s j τ) (segment_obj s ij (le_refl j) τ)
      (segment_obj s (le_refl j) jk τ) (segment_obj s ij jk τ)
    rw [mapAut_refl] at h₀ ⊢
    exact h₀

end GrayTrifunctorCells

end StatementNotions
