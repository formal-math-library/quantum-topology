import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.Strictify.Matching
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.Coherence.LayerPaths

/-!
# Congruences on paths of layers

A congruence singles out invertible 2-cells between paths of layers so that the identifications
are among them and composites, inverses, composites with further layers and lifts of them are too.
Composites of moves are one.
-/

namespace Canon.SymmetricMonoidalBicategoryData

open CategoryTheory Bicategory

universe w v u o g

variable {M : Type u} [Bicategory.{w, v} M] [SymmetricMonoidalBicategoryData M]
  {O : Type o} {obj : O → M} {G : List O → List O → Type g}
  {hom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}

/-- A class of invertible 2-cells between paths containing the identities and closed under
composition, inverses, further layers in front, further paths behind and lifts. -/
structure IsLayerCongruence (P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj hom ≅ q.eval obj hom) → Prop) : Prop where
  /-- No change. -/
  refl {L L' : List O} (p : Layers G L L') : P (Iso.refl (p.eval obj hom))
  /-- A change undone. -/
  symm {L L' : List O} {p q : Layers G L L'} {m : p.eval obj hom ≅ q.eval obj hom} :
    P m → P (p := q) (q := p) m.symm
  /-- One change after another. -/
  trans {L L' : List O} {p q r : Layers G L L'} {m : p.eval obj hom ≅ q.eval obj hom}
    {n : q.eval obj hom ≅ r.eval obj hom} : P m → P n → P (p := p) (q := r) (m ≪≫ n)
  /-- A change behind a further layer. -/
  prepend {L L' L'' : List O} (f : Layer G L L') {p q : Layers G L' L''}
    {m : p.eval obj hom ≅ q.eval obj hom} :
    P m → P (p := .cons f p) (q := .cons f q) (whiskerLeftIso (f.eval obj hom) m)
  /-- A change in front of a further path. -/
  append {L L' L'' : List O} {p q : Layers G L L'} {m : p.eval obj hom ≅ q.eval obj hom}
    (r : Layers G L' L'') : P m → P (p := p.append r) (q := q.append r)
      (p.evalAppend obj hom r ≪≫ whiskerRightIso m _ ≪≫ (q.evalAppend obj hom r).symm)
  /-- A change with a letter put in front. -/
  lift (x : O) {L L' : List O} {p q : Layers G L L'} {m : p.eval obj hom ≅ q.eval obj hom} :
    P m → P (p := p.lift x) (q := q.lift x)
      (p.evalLift obj hom x ≪≫ tensorIso (Iso.refl _) m ≪≫ (q.evalLift obj hom x).symm)

namespace IsLayerCongruence

variable {P : ∀ {L L' : List O} {p q : Layers G L L'}, (p.eval obj hom ≅ q.eval obj hom) → Prop}
  (h : IsLayerCongruence (obj := obj) (hom := hom) P)

include h in
/-- The identification of equal paths belongs. -/
theorem eqToIso {L L' : List O} {p q : Layers G L L'} (e : p = q) :
    P (p := p) (q := q) (CategoryTheory.eqToIso (congrArg (Layers.eval obj hom) e)) := by
  subst e
  simpa using h.refl p

include h in
/-- A change behind a further path belongs. -/
theorem prependPath : ∀ {L L' L'' : List O} (r : Layers G L L') {p q : Layers G L' L''}
    {m : p.eval obj hom ≅ q.eval obj hom}, P m → P (p := r.append p) (q := r.append q)
      (r.evalAppend obj hom p ≪≫ whiskerLeftIso _ m ≪≫ (r.evalAppend obj hom q).symm)
  | _, _, _, .nil _, p, q, m, hm => by
      convert hm using 1
      ext
      simp [Layers.evalAppend]
  | _, _, _, .cons f r, p, q, m, hm => by
      have e : (Layers.cons f r).evalAppend obj hom p ≪≫ whiskerLeftIso _ m ≪≫
            ((Layers.cons f r).evalAppend obj hom q).symm =
          whiskerLeftIso (f.eval obj hom)
            (r.evalAppend obj hom p ≪≫ whiskerLeftIso _ m ≪≫ (r.evalAppend obj hom q).symm) := by
        ext
        simp only [Layers.evalAppend, Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom,
          Iso.trans_inv, whiskerLeftIso_inv, Iso.symm_inv]
        bicategory
      rw [e]
      exact h.prepend f (prependPath r hm)

include h in
/-- The comparison of the unitors of a path with an empty path in front and behind belongs. -/
theorem mem_unitor_comparison {L L' : List O} {p : Layers G L L'}
    (i : 𝟙 (nest obj L) ≫ p.eval obj hom ≅ p.eval obj hom ≫ 𝟙 (nest obj L'))
    (hi : i.hom = (λ_ (p.eval obj hom)).hom ≫ (ρ_ _).inv) :
    P (p := (Layers.nil (G := G) L).append p) (q := p.append (.nil L'))
      ((Layers.nil (G := G) L).evalAppend obj hom p ≪≫ i ≪≫
        (p.evalAppend obj hom (.nil L')).symm) := by
  refine (congrArg (fun j => P (p := (Layers.nil (G := G) L).append p)
    (q := p.append (.nil L')) j) (Iso.ext ?_)).mpr (h.eqToIso (Layers.append_nil p).symm)
  have hn := Layers.evalAppend_nil (obj := obj) (hom := hom) p
  simp only [Iso.trans_hom, Iso.symm_hom, hi, CategoryTheory.eqToIso.hom]
  rw [← cancel_mono ((p.evalAppend obj hom (.nil L')).hom ≫ (ρ_ (p.eval obj hom)).hom),
    hn]
  simp [Layers.evalAppend]
  rw [← hn, Iso.inv_hom_id_assoc, Iso.inv_hom_id]

end IsLayerCongruence

end Canon.SymmetricMonoidalBicategoryData

namespace Canon.SymmetricMonoidalComputad

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData

universe w v u t g

variable {B : Type u} [Bicategory.{w, v} B] [SymmetricMonoidalBicategory B]
  {O : Type t} {obj : O → B} {G : List O → List O → Type g}
  {layerHom : ∀ {L L' : List O}, G L L' → (nest obj L ⟶ nest obj L')}
  {P : ∀ {L L' : List O} {p q : Layers G L L'},
    (p.eval obj layerHom ≅ q.eval obj layerHom) → Prop}

/-- A change with the letters of a word put in front, as an invertible 2-cell. -/
def Word.liftIso (x : Word O) {l l' : List O} {p q : Layers G l l'}
    (m : p.eval obj layerHom ≅ q.eval obj layerHom) :
    (x.liftLayers p).eval obj layerHom ≅ (x.liftLayers q).eval obj layerHom :=
  match x with
  | .unit => m
  | .of a => p.evalLift obj layerHom a ≪≫ tensorIso (Iso.refl _) m ≪≫
      (q.evalLift obj layerHom a).symm
  | .tensor x y => Word.liftIso x (Word.liftIso y m)

/-- The invertible 2-cell put in front is the 2-cell put in front. -/
theorem Word.liftIso_hom : ∀ (x : Word O) {l l' : List O} {p q : Layers G l l'}
    (m : p.eval obj layerHom ≅ q.eval obj layerHom), (x.liftIso m).hom = x.liftCell m.hom
  | .unit, _, _, _, _, _ => rfl
  | .of _, _, _, _, _, _ => rfl
  | .tensor x y, _, _, _, _, m =>
      (Word.liftIso_hom x (y.liftIso m)).trans (congrArg x.liftCell (Word.liftIso_hom y m))

/-- A congruence contains the changes with the letters of a word put in front. -/
theorem Word.liftIso_mem (h : IsLayerCongruence (obj := obj) (hom := layerHom) P) :
    ∀ (x : Word O) {l l' : List O} {p q : Layers G l l'}
      {m : p.eval obj layerHom ≅ q.eval obj layerHom}, P m →
      P (p := x.liftLayers p) (q := x.liftLayers q) (x.liftIso m)
  | .unit, _, _, _, _, _, hm => hm
  | .of a, _, _, _, _, _, hm => h.lift a hm
  | .tensor x y, _, _, _, _, _, hm => Word.liftIso_mem h x (Word.liftIso_mem h y hm)

end Canon.SymmetricMonoidalComputad
