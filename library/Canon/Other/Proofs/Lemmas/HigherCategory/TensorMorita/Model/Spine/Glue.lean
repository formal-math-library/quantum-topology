import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.CollagePoint
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Spine.TailCoherence

/-!
# The collage glued from a tail

A collage with a last point, an end datum there and a tail are a collage with one more point,
whose restriction to the old points is the given one on the nose.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Section 2.2.
-/

noncomputable section

open CategoryTheory Limits

namespace Canon

universe w

variable {k : Type w} [Field k] {I : Type} [Preorder I]

attribute [local instance] Collage.lastMonoidal Collage.lastRightAction Collage.edgeAction

namespace Tail

variable {B : Collage k (WithTop I)} {D : EndDatum B.lastPoint} (T : Tail B D)

/-- The categories of the glued collage. -/
def gluedHom : ∀ i j : WithTop (WithTop I), i ≤ j → FiniteCode k
  | some x, some y, h => B.hom x y (WithTop.coe_le_coe.1 h)
  | some x, none, _ => T.catTop x
  | none, none, _ => D.last
  | none, some y, h => absurd h (WithTop.not_top_le_coe y)

/-- Composition in the glued collage. -/
def gluedComp : ∀ {i j l : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l),
    (T.gluedHom i j h).Obj ⥤ (T.gluedHom j l h').Obj ⥤ (T.gluedHom i l (h.trans h')).Obj
  | some _, some _, some _, _, _ => B.comp _ _
  | some _, some _, none, h, _ => T.actTop (WithTop.coe_le_coe.1 h)
  | some x, none, none, _, _ => T.ractTop x
  | none, none, none, _, _ => D.mul
  | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
  | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

/-- The units of the glued collage. -/
def gluedUnit : ∀ i : WithTop (WithTop I), (T.gluedHom i i le_rfl).Obj
  | some x => B.unit x
  | none => D.unit

/-- The associator of the glued collage. -/
def gluedAssoc : ∀ {i j l p : WithTop (WithTop I)} (h : i ≤ j) (h' : j ≤ l) (h'' : l ≤ p)
    (X : (T.gluedHom i j h).Obj) (Y : (T.gluedHom j l h').Obj) (Z : (T.gluedHom l p h'').Obj),
    ((T.gluedComp (h.trans h') h'').obj (((T.gluedComp h h').obj X).obj Y)).obj Z ≅
      ((T.gluedComp h (h'.trans h'')).obj X).obj (((T.gluedComp h' h'').obj Y).obj Z)
  | some _, some _, some _, some _, _, _, _ => B.assoc _ _ _
  | some _, some _, some _, none, h, h', _ => fun X Y Z ↦
    (T.assocR (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') X Y).app Z
  | some _, some _, none, none, h, _, _ => fun X Y Z ↦
    (T.middle (WithTop.coe_le_coe.1 h) X Z).app Y
  | some x, none, none, none, _, _, _ => fun X Y Z ↦ (T.ractAssoc x Y Z).app X
  | none, none, none, none, _, _, _ => D.mulAssoc
  | _, _, none, some p, _, _, h'' => absurd h'' (WithTop.not_top_le_coe p)
  | _, none, some l, _, _, h', _ => absurd h' (WithTop.not_top_le_coe l)
  | none, some j, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe j)

/-- The left unitor of the glued collage. -/
def gluedLeftUnitor : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j),
    (T.gluedComp le_rfl h).obj (T.gluedUnit i) ≅ 𝟭 _
  | some _, some _, _ => B.leftUnitor _
  | some x, none, _ => T.actUnitor x
  | none, none, _ => D.mulLeftUnitor
  | none, some j, h => absurd h (WithTop.not_top_le_coe j)

/-- The right unitor of the glued collage. -/
def gluedRightUnitor : ∀ {i j : WithTop (WithTop I)} (h : i ≤ j),
    (T.gluedComp h le_rfl).flip.obj (T.gluedUnit j) ≅ 𝟭 _
  | some _, some _, _ => B.rightUnitor _
  | some x, none, _ => T.ractUnitor x
  | none, none, _ => D.mulRightUnitor
  | none, some j, h => absurd h (WithTop.not_top_le_coe j)

/-- The collage with one more point glued from a tail. -/
def glue : Collage k (WithTop (WithTop I)) where
  hom := T.gluedHom
  comp := T.gluedComp
  rightExactLinear_left {i j l} h h' :=
    match i, j, l, h, h' with
    | some _, some _, some _, _, _ => B.rightExactLinear_left _ _
    | some _, some _, none, h, _ => T.actTop_left (WithTop.coe_le_coe.1 h)
    | some x, none, none, _, _ => T.ractTop_left x
    | none, none, none, _, _ => D.mul_left
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  rightExactLinear_right {i j l} h h' :=
    match i, j, l, h, h' with
    | some _, some _, some _, _, _ => B.rightExactLinear_right _ _
    | some _, some _, none, h, _ => T.actTop_right (WithTop.coe_le_coe.1 h)
    | some x, none, none, _, _ => T.ractTop_right x
    | none, none, none, _, _ => D.mul_right
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)
  unit := T.gluedUnit
  assoc := T.gluedAssoc
  assoc_naturality_left {i j l p} h h' h'' :=
    match i, j, l, p, h, h', h'' with
    | some _, some _, some _, some _, _, _, _ => B.assoc_naturality_left _ _ _
    | some _, some _, some _, none, h, h', _ => fun f Y Z ↦
      T.assocR_naturality_left (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') f Y Z
    | some _, some _, none, none, h, _, _ => fun f Y Z ↦
      T.middle_naturality_left (WithTop.coe_le_coe.1 h) f Y Z
    | some x, none, none, none, _, _, _ => fun f Y Z ↦ (T.ractAssoc x Y Z).hom.naturality f
    | none, none, none, none, _, _, _ => D.mulAssoc_left
    | _, _, none, some p, _, _, h'' => absurd h'' (WithTop.not_top_le_coe p)
    | _, none, some l, _, _, h', _ => absurd h' (WithTop.not_top_le_coe l)
    | none, some j, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe j)
  assoc_naturality_middle {i j l p} h h' h'' :=
    match i, j, l, p, h, h', h'' with
    | some _, some _, some _, some _, _, _, _ => B.assoc_naturality_middle _ _ _
    | some _, some _, some _, none, h, h', _ => fun X _ _ g Z ↦
      T.assocR_naturality_middle (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') X g Z
    | some _, some _, none, none, h, _, _ => fun X _ _ g Z ↦
      (T.middle (WithTop.coe_le_coe.1 h) X Z).hom.naturality g
    | some x, none, none, none, _, _, _ => fun X _ _ g Z ↦
      T.ractAssoc_naturality_middle x X g Z
    | none, none, none, none, _, _, _ => fun X _ _ g Z ↦ D.mulAssoc_middle X g Z
    | _, _, none, some p, _, _, h'' => absurd h'' (WithTop.not_top_le_coe p)
    | _, none, some l, _, _, h', _ => absurd h' (WithTop.not_top_le_coe l)
    | none, some j, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe j)
  assoc_naturality_right {i j l p} h h' h'' :=
    match i, j, l, p, h, h', h'' with
    | some _, some _, some _, some _, _, _, _ => B.assoc_naturality_right _ _ _
    | some _, some _, some _, none, h, h', _ => fun X Y _ _ e ↦
      (T.assocR (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') X Y).hom.naturality e
    | some _, some _, none, none, h, _, _ => fun X Y _ _ e ↦
      T.middle_naturality_right (WithTop.coe_le_coe.1 h) X Y e
    | some x, none, none, none, _, _, _ => fun X Y _ _ e ↦
      T.ractAssoc_naturality_right x X Y e
    | none, none, none, none, _, _, _ => fun X Y _ _ e ↦ D.mulAssoc_right X Y e
    | _, _, none, some p, _, _, h'' => absurd h'' (WithTop.not_top_le_coe p)
    | _, none, some l, _, _, h', _ => absurd h' (WithTop.not_top_le_coe l)
    | none, some j, _, _, h, _, _ => absurd h (WithTop.not_top_le_coe j)
  leftUnitor := T.gluedLeftUnitor
  rightUnitor := T.gluedRightUnitor
  pentagon {i j l p q} h h' h'' e :=
    match i, j, l, p, q, h, h', h'', e with
    | some _, some _, some _, some _, some _, _, _, _, _ => B.pentagon _ _ _ _
    | some _, some _, some _, some _, none, h, h', h'', _ => T.pentagon_assocR
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h') (WithTop.coe_le_coe.1 h'')
    | some _, some _, some _, none, none, h, h', _, _ => T.pentagon_assocR_middle
      (WithTop.coe_le_coe.1 h) (WithTop.coe_le_coe.1 h')
    | some _, some _, none, none, none, h, _, _, _ =>
      T.pentagon_middle_ractAssoc (WithTop.coe_le_coe.1 h)
    | some x, none, none, none, none, _, _, _, _ => T.pentagon_ractAssoc x
    | none, none, none, none, none, _, _, _, _ => D.pentagon_mul
    | _, _, _, none, some q, _, _, _, e => absurd e (WithTop.not_top_le_coe q)
    | _, _, none, some p, _, _, _, h'', _ => absurd h'' (WithTop.not_top_le_coe p)
    | _, none, some l, _, _, _, h', _, _ => absurd h' (WithTop.not_top_le_coe l)
    | none, some j, _, _, _, h, _, _, _ => absurd h (WithTop.not_top_le_coe j)
  triangle {i j l} h h' :=
    match i, j, l, h, h' with
    | some _, some _, some _, _, _ => B.triangle _ _
    | some _, some _, none, h, _ => T.triangle_assocR (WithTop.coe_le_coe.1 h)
    | some x, none, none, _, _ => T.triangle_ractAssoc x
    | none, none, none, _, _ => D.triangle_mul
    | _, none, some z, _, h' => absurd h' (WithTop.not_top_le_coe z)
    | none, some y, _, h, _ => absurd h (WithTop.not_top_le_coe y)

/-- The inclusion of the old points. -/
abbrev oldPoints (I : Type) [Preorder I] : WithTop I →o WithTop (WithTop I) :=
  ⟨WithTop.some, fun _ _ h ↦ WithTop.coe_le_coe.2 h⟩

/-- The glued collage restricts to the given one. -/
theorem glue_restrict_old : T.glue.restrict (oldPoints I) = B := rfl

/-- The two last points. -/
abbrev lastPoints (I : Type) [Preorder I] : WithTop PUnit.{1} →o WithTop (WithTop I) :=
  ⟨WithTop.map fun _ ↦ (⊤ : WithTop I), fun a b h ↦ match a, b, h with
    | _, none, _ => le_top
    | some _, some _, _ => le_rfl
    | none, some y, h => absurd h (WithTop.not_top_le_coe y)⟩

/-- The glued collage restricts to the end datum at the two last points. -/
theorem ofCollage_glue :
    EndDatum.ofCollage (T.glue.restrict (lastPoints I)) = D := rfl

end Tail

/-- A collage on two points is known by its first point and its end datum. -/
theorem EndDatum.ext_ofCollage {K K' : Collage k (WithTop PUnit.{1})}
    (h₀ : K.restrict (OrderHom.const PUnit.{1} ((PUnit.unit : PUnit.{1}) : WithTop PUnit)) =
      K'.restrict (OrderHom.const PUnit.{1} ((PUnit.unit : PUnit.{1}) : WithTop PUnit)))
    (h : HEq (EndDatum.ofCollage K) (EndDatum.ofCollage K')) : K = K' := by
  have e : (⟨_, EndDatum.ofCollage K⟩ : Σ V, EndDatum (k := k) V) = ⟨_, EndDatum.ofCollage K'⟩ :=
    Sigma.ext h₀ h
  refine Collage.ext_of_heq ?_ ?_ ?_ ?_ ?_ ?_
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) hij
    exacts [congrArg (fun p ↦ p.2.last) e, absurd hij (WithTop.not_top_le_coe _),
      congrArg (fun p ↦ p.2.edge) e,
      congrArg (fun p ↦ p.1.hom PUnit.unit PUnit.unit le_rfl) e]
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) (_ | ⟨⟩) hij hjl
    exacts [congr_arg_heq (fun p ↦ p.2.mul) e, absurd hjl (WithTop.not_top_le_coe _),
      absurd hij (WithTop.not_top_le_coe _), absurd hij (WithTop.not_top_le_coe _),
      congr_arg_heq (fun p ↦ p.2.ract) e, absurd hjl (WithTop.not_top_le_coe _),
      congr_arg_heq (fun p ↦ p.2.act) e,
      congr_arg_heq (fun p ↦ p.1.comp (i := PUnit.unit) (j := PUnit.unit) (l := PUnit.unit)
        le_rfl le_rfl) e]
  · rintro (_ | ⟨⟩)
    exacts [congr_arg_heq (fun p ↦ p.2.unit) e, congr_arg_heq (fun p ↦ p.1.unit PUnit.unit) e]
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) (_ | ⟨⟩) (_ | ⟨⟩) h h' h''
    all_goals first
      | exact absurd h (WithTop.not_top_le_coe _)
      | exact absurd h' (WithTop.not_top_le_coe _)
      | exact absurd h'' (WithTop.not_top_le_coe _)
      | exact congr_arg_heq (fun p ↦ p.2.mulAssoc) e
      | exact congr_arg_heq (fun p ↦ p.2.ractAssoc) e
      | exact congr_arg_heq (fun p ↦ p.2.middle) e
      | exact congr_arg_heq (fun p ↦ p.2.actAssoc) e
      | exact congr_arg_heq (fun p ↦ p.1.assoc (i := PUnit.unit) (j := PUnit.unit)
          (l := PUnit.unit) (p := PUnit.unit) le_rfl le_rfl le_rfl) e
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) hij
    exacts [congr_arg_heq (fun p ↦ p.2.mulLeftUnitor) e, absurd hij (WithTop.not_top_le_coe _),
      congr_arg_heq (fun p ↦ p.2.actUnitor) e,
      congr_arg_heq (fun p ↦ p.1.leftUnitor (i := PUnit.unit) (j := PUnit.unit) le_rfl) e]
  · rintro (_ | ⟨⟩) (_ | ⟨⟩) hij
    exacts [congr_arg_heq (fun p ↦ p.2.mulRightUnitor) e, absurd hij (WithTop.not_top_le_coe _),
      congr_arg_heq (fun p ↦ p.2.ractUnitor) e,
      congr_arg_heq (fun p ↦ p.1.rightUnitor (i := PUnit.unit) (j := PUnit.unit) le_rfl) e]

end Canon

end
