/-
The morphisms of exchanges between transitive systems of objects.
-/
import Canon.Lemmas.RefinedNotions.SignedNaturality.Interface.Proofs.CircleSystem
import Canon.Lemmas.FurtherProofs.FloerNaturality.ExchangeMaps.Proofs.ExchangeHoms

/-!
# The morphisms of exchanges of a theory of circles

Lower circles and upper circles of two handlebodies give two transitive systems of objects.  When
there are enough families with exchanges from the first upper circles to the second ones, the
morphisms of all exchanges are one morphism between the two systems.

## Main definitions

* `RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass`: classes of families with exchanges.
* `RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass.exchangeHom`: the morphism.

## Main results

* `RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass.vertexIso_comp_exchangeHom`: it is a
  map of transitive systems.
* `RefinedNotions.SignedNaturality.CircleTheory.IsExchangeClass.exchangeHom_eq_turnHom`: its values.
-/

open CategoryTheory Set HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FurtherProofs.FloerNaturality hiding vertexIso IsExchangeClass exchangeHom
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped ENNReal

universe u v

noncomputable section

namespace RefinedNotions.SignedNaturality.CircleTheory

variable {f : Flavour} {C : Type u} [Category.{v} C] [Fact (1 ≤ (3 : ℝ≥0∞))]
  {E : PointedDiagram} {m : Fin E.k}

variable (K : CircleTheory f m C) (S S' : TupleSystem E)
  (Q Q' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop)
  (a₀ b₀ b₀' : CircleFamily E) (R : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop)

/-- A class of exchanges between the transitive system of `a₀` and `b₀` and that of `a₀` and `b₀'`
whose families have exchanges in the theory `K`. -/
structure IsExchangeClass : Prop extends
    FurtherProofs.FloerNaturality.IsExchangeClass m f S S' Q Q' a₀ b₀ b₀' R where
  /-- The families have exchanges in the theory. -/
  exchanged : ∀ {N} {c : Fin N → CircleFamily E} {σ}, R c σ → K.Exchanged S S' c σ

variable {K S S' Q Q' a₀ b₀ b₀' R} (hX : K.IsExchangeClass S S' Q Q' a₀ b₀ b₀' R)

namespace IsExchangeClass

include hX

variable (t t' t'' : TurnVertex S S' R)

/-- The first pair of an exchange. -/
abbrev source : CircleVertex m f S Q a₀ b₀ :=
  t.source hX.toIsExchangeClass

/-- The second pair of an exchange. -/
abbrev target : CircleVertex m f S' Q' a₀ b₀' :=
  t.target hX.toIsExchangeClass

/-- The class of the maps of the exchange. -/
def hom : K.complex (hX.source t) ⟶ K.complex (hX.target t) :=
  K.turnHom (hX.exchanged t.mem) t.fstPath t.sndPath

/-- The maps of two exchanges correspond to each other. -/
def Corresponds : Prop :=
  (K.vertexIso hX.isSided_fst hX.references_fst (hX.source t) (hX.source t')).hom ≫ hX.hom t' =
    hX.hom t ≫ (K.vertexIso hX.isSided_snd hX.references_snd (hX.target t) (hX.target t')).hom

variable {t t' t''}

variable {hX} in
/-- Exchanges that correspond to a third one. -/
theorem Corresponds.trans (h : hX.Corresponds t t') (h' : hX.Corresponds t' t'') :
    hX.Corresponds t t'' := by
  have e := congrArg Iso.hom (K.vertexIso_trans hX.isSided_fst hX.references_fst
    (hX.source t) (hX.source t') (hX.source t''))
  have e' := congrArg Iso.hom (K.vertexIso_trans hX.isSided_snd hX.references_snd
    (hX.target t) (hX.target t') (hX.target t''))
  rw [Corresponds, ← e, ← e', Iso.trans_hom, Iso.trans_hom, Category.assoc, h', ← Category.assoc, h,
    Category.assoc]

variable {hX} in
/-- Exchanges correspond to each other in both orders. -/
theorem Corresponds.symm (h : hX.Corresponds t t') : hX.Corresponds t' t := by
  have e := K.vertexIso_comp_vertexIso hX.isSided_fst hX.references_fst (hX.source t')
    (hX.source t)
  have e' := K.vertexIso_comp_vertexIso hX.isSided_snd hX.references_snd (hX.target t)
    (hX.target t')
  rw [Corresponds, ← Category.comp_id (hX.hom t), ← e', ← Category.assoc (hX.hom t), ← h,
    Category.assoc, ← Category.assoc, e, Category.id_comp]

variable (t t')

/-- Another first upper family. -/
theorem exists_corresponds_fst {x : CircleFamily E}
    (h : R ![t.lower, t.fst, t.snd, x] ![0, 1, 2, 1]) : ∃ t₁ : TurnVertex S S' R,
      hX.Corresponds t t₁ ∧ t₁.lower = t.lower ∧ t₁.fst = x ∧ t₁.snd = t.snd := by
  have hc := (hX.isExchanged h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses t.lower x := hc.crosses 0 3 (by decide)
  obtain ⟨q⟩ : Nonempty (CirclePath S t.isLower hx hcr t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![t.lower, x, t.snd] ![0, 1, 2] :=
    hX.triple h (i := 0) (j := 3) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : Q f ![t.lower, t.fst, x] {0} {1, 2} := hX.triple_fst (hX.triple h (i := 0) (j := 1)
    (l := 3) (by decide) (by decide) (by decide)) (by simp) (by simp)
  refine ⟨⟨t.lower, x, t.snd, t.isLower, hx, t.isSnd, hcr, t.crosses_snd, h₁, t.surface, q,
    t.sndPath⟩, ?_, rfl, rfl, rfl⟩
  have e := (K.isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).upper (hX.source t)
    (hc₀ := hX.related h₁ 1) (hs := hX.isSided_fst.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_fst.isSided h₂) h₂
  exact (congrArg (· ≫ _) e).trans ((K.upperHom_comp_turnHom (hX.exchanged h) _ _ _ _ _ _).trans
    ((Category.comp_id _).symm.trans (congrArg (fun i : _ ≅ _ => hX.hom t ≫ i.hom)
      (K.vertexIso_self hX.isSided_snd hX.references_snd (hX.target t)).symm)))

/-- Another second upper family. -/
theorem exists_corresponds_snd {x : CircleFamily E}
    (h : R ![t.lower, t.fst, t.snd, x] ![0, 1, 2, 2]) : ∃ t₁ : TurnVertex S S' R,
      hX.Corresponds t t₁ ∧ t₁.lower = t.lower ∧ t₁.fst = t.fst ∧ t₁.snd = x := by
  have hc := (hX.isExchanged h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses t.lower x := hc.crosses 0 3 (by decide)
  obtain ⟨q⟩ : Nonempty (CirclePath S' t.isLower hx hcr t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![t.lower, t.fst, x] ![0, 1, 2] :=
    hX.triple h (i := 0) (j := 1) (l := 3) (by decide) (by decide) (by decide)
  have h₂ : Q' f ![t.lower, t.snd, x] {0} {1, 2} := hX.triple_snd (hX.triple h (i := 0) (j := 2)
    (l := 3) (by decide) (by decide) (by decide)) (by simp) (by simp)
  refine ⟨⟨t.lower, t.fst, x, t.isLower, t.isFst, hx, t.crosses_fst, hcr, h₁, t.surface, t.fstPath,
    q⟩, ?_, rfl, rfl, rfl⟩
  have e := (K.isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).upper (hX.target t)
    (hc₀ := hX.related h₁ 2) (hs := hX.isSided_snd.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_snd.isSided h₂) h₂
  exact (congrArg (fun i : _ ≅ _ => i.hom ≫ _)
    (K.vertexIso_self hX.isSided_fst hX.references_fst (hX.source t))).trans
    ((Category.id_comp _).trans ((K.turnHom_comp_upperHom (hX.exchanged h) _ _ _ _ _ _).symm.trans
      (congrArg (hX.hom t ≫ ·) e.symm)))

/-- Another lower family. -/
theorem exists_corresponds_lower {x : CircleFamily E}
    (h : R ![t.lower, t.fst, t.snd, x] ![0, 1, 2, 0]) : ∃ t₁ : TurnVertex S S' R,
      hX.Corresponds t t₁ ∧ t₁.lower = x ∧ t₁.fst = t.fst ∧ t₁.snd = t.snd := by
  have hc := (hX.isExchanged h).choose
  have hx : IsDiagramFamily E x := hc.isDiagramFamily 3
  have hcr : CurveFamily.Crosses x t.fst := hc.crosses 3 1 (by decide)
  have hcr' : CurveFamily.Crosses x t.snd := hc.crosses 3 2 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S hx t.isFst hcr t.surface) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' hx t.isSnd hcr' t.surface) := nonempty_pathDatum _ _
  have h₁ : R ![x, t.fst, t.snd] ![0, 1, 2] :=
    hX.triple h (i := 3) (j := 1) (l := 2) (by decide) (by decide) (by decide)
  have h₂ : Q f ![x, t.lower, t.fst] {0, 1} {2} := hX.triple_fst (hX.triple h (i := 3) (j := 0)
    (l := 1) (by decide) (by decide) (by decide)) (by simp) (by simp)
  have h₃ : Q' f ![x, t.lower, t.snd] {0, 1} {2} := hX.triple_snd (hX.triple h (i := 3) (j := 0)
    (l := 2) (by decide) (by decide) (by decide)) (by simp) (by simp)
  refine ⟨⟨x, t.fst, t.snd, hx, t.isFst, t.isSnd, hcr, hcr', h₁, t.surface, r, q⟩, ?_, rfl, rfl,
    rfl⟩
  have e := (K.isEdgeRelation_vertexIso hX.isSided_fst hX.references_fst).lower (hX.source t)
    (hc₀ := hX.related h₁ 0) (hs := hX.isSided_fst.pair h₂ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) r (hX.isSided_fst.isSided h₂) h₂
  have e' := (K.isEdgeRelation_vertexIso hX.isSided_snd hX.references_snd).lower (hX.target t)
    (hc₀ := hX.related h₁ 0) (hs := hX.isSided_snd.pair h₃ (i := 0) (j := 2) (by decide) (by simp)
      (by simp)) q (hX.isSided_snd.isSided h₃) h₃
  exact (congrArg (· ≫ _) e).trans ((K.lowerHom_comp_turnHom (hX.exchanged h) _ _ _ _ _ _ _
    _).trans (congrArg (hX.hom t ≫ ·) e'.symm))

variable {t t'} in
/-- The same families over any two marked surfaces. -/
theorem corresponds_of_eq (h₁ : t'.lower = t.lower) (h₂ : t'.fst = t.fst) (h₃ : t'.snd = t.snd) :
    hX.Corresponds t t' := by
  obtain ⟨a, b, b', ha, hb, hb', hx, hx', h, Z, r, q⟩ := t
  obtain ⟨_, _, _, _, _, _, _, _, _, Y, r', q'⟩ := t'
  dsimp only at h₁ h₂ h₃
  subst h₁ h₂ h₃
  have hs := hX.isSided_fst.pair (hX.fst h) (i := 0) (j := 1) (by decide) rfl rfl
  have hs' := hX.isSided_snd.pair (hX.snd h) (i := 0) (j := 2) (by decide) rfl rfl
  have H := (hX.isSided_fst.isSided hs).isStrong (i := 0) (j := 1) (ha := ha) (hb := hb) (hx := hx)
    (by simp) (by simp)
  have H' := (hX.isSided_snd.isSided hs').isStrong (i := 0) (j := 1) (ha := ha) (hb := hb')
    (hx := hx') (by simp) (by simp)
  have hk := (hX.isSided_fst.isSided hs).choose_spec.one
  have e := (K.isEdgeRelation_vertexIso (f := f) hX.isSided_fst hX.references_fst).transport
    (hX.source ⟨_, _, _, ha, hb, hb', hx, hx', h, Z, r, q⟩) r' (hk := hk) (hS := H.1)
    (hord := H.2) hs
  have e' := (K.isEdgeRelation_vertexIso (f := f) hX.isSided_snd hX.references_snd).transport
    (hX.target ⟨_, _, _, ha, hb, hb', hx, hx', h, Z, r, q⟩) q' (hk := hk) (hS := H'.1)
    (hord := H'.2) hs'
  exact (congrArg (· ≫ _) e).trans ((K.transport_comp_turnHom (hX.exchanged h)
    r r' q q').trans (congrArg (_ ≫ ·) e'.symm))

/-- **The maps of any two exchanges correspond to each other.** -/
theorem corresponds : hX.Corresponds t t' := by
  -- common first upper circles
  obtain ⟨x, h, h'⟩ := hX.exists_common_triple t.mem t'.mem 1
  obtain ⟨s, e, -, hx, -⟩ := hX.exists_corresponds_fst t h
  obtain ⟨s', e', -, hx', -⟩ := hX.exists_corresponds_fst t' h'
  -- common second upper circles
  obtain ⟨y, h, h'⟩ := hX.exists_common_triple s.mem s'.mem 2
  obtain ⟨s₁, e₁, -, hx₁, hy⟩ := hX.exists_corresponds_snd s h
  obtain ⟨s₁', e₁', -, hx₁', hy'⟩ := hX.exists_corresponds_snd s' h'
  -- common lower circles
  obtain ⟨z, h, h'⟩ := hX.exists_common_triple s₁.mem s₁'.mem 0
  obtain ⟨s₂, e₂, hz, hx₂, hy₂⟩ := hX.exists_corresponds_lower s₁ h
  obtain ⟨s₂', e₂', hz', hx₂', hy₂'⟩ := hX.exists_corresponds_lower s₁' h'
  exact (e.trans (e₁.trans e₂)).trans ((hX.corresponds_of_eq (hz'.trans hz.symm) (by
    rw [hx₂', hx₁', hx', hx₂, hx₁, hx]) (by rw [hy₂', hy', hy₂, hy])).trans
      (e'.trans (e₁'.trans e₂')).symm)

/-- There are exchanges. -/
theorem nonempty_turnVertex : Nonempty (TurnVertex S S' R) := by
  obtain ⟨c, h⟩ := hX.nonempty
  have hc := (hX.isExchanged h).choose
  have Z : MarkedSurface E.Surface := MarkedSurface.refl E.Surface
  obtain ⟨r⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 1)
    (hc.crosses 0 1 (by decide)) Z) := nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' (hc.isDiagramFamily 0) (hc.isDiagramFamily 2)
    (hc.crosses 0 2 (by decide)) Z) := nonempty_pathDatum _ _
  exact ⟨⟨_, _, _, hc.isDiagramFamily 0, hc.isDiagramFamily 1, hc.isDiagramFamily 2,
    hc.crosses 0 1 (by decide), hc.crosses 0 2 (by decide),
    hX.triple h (i := 0) (j := 1) (l := 2) (by decide) (by decide) (by decide), Z, r, q⟩⟩

/-- **The morphism of exchanges** between the complexes of the two transitive systems. -/
def exchangeHom (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀') :
    K.complex v ⟶ K.complex w :=
  have t : TurnVertex S S' R := hX.nonempty_turnVertex.some
  (K.vertexIso hX.isSided_fst hX.references_fst v (hX.source t)).hom ≫ hX.hom t ≫
    (K.vertexIso hX.isSided_snd hX.references_snd (hX.target t) w).hom

/-- **The morphism of exchanges** commutes with the identifications of the first complexes. -/
theorem vertexIso_comp_exchangeHom (v v' : CircleVertex m f S Q a₀ b₀)
    (w : CircleVertex m f S' Q' a₀ b₀') :
    (K.vertexIso hX.isSided_fst hX.references_fst v v').hom ≫ hX.exchangeHom v' w =
      hX.exchangeHom v w := by
  refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) ?_)
  exact congrArg Iso.hom (K.vertexIso_trans hX.isSided_fst hX.references_fst v v' _)

/-- **The morphism of exchanges** commutes with the identifications of the second complexes. -/
theorem exchangeHom_comp_vertexIso (v : CircleVertex m f S Q a₀ b₀)
    (w w' : CircleVertex m f S' Q' a₀ b₀') :
    hX.exchangeHom v w ≫ (K.vertexIso hX.isSided_snd hX.references_snd w w').hom =
      hX.exchangeHom v w' := by
  refine (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) ?_)))
  exact congrArg Iso.hom (K.vertexIso_trans hX.isSided_snd hX.references_snd _ w w')

/-- The morphism of exchanges for the pairs of an exchange. -/
theorem exchangeHom_eq_hom (t : TurnVertex S S' R) :
    hX.exchangeHom (hX.source t) (hX.target t) = hX.hom t := by
  let s : TurnVertex S S' R := hX.nonempty_turnVertex.some
  have e := hX.corresponds t s
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans ((Category.assoc _ _ _).trans
    ((congrArg (hX.hom t ≫ ·) ?_).trans (Category.comp_id _))))
  exact K.vertexIso_comp_vertexIso hX.isSided_snd hX.references_snd (hX.target t) (hX.target s)

variable {a b b' : CircleFamily E} {ha : IsDiagramFamily E a} {hb : IsDiagramFamily E b}
  {hb' : IsDiagramFamily E b'} {hx : CurveFamily.Crosses a b} {hx' : CurveFamily.Crosses a b'}
  {Z : MarkedSurface E.Surface}

/-- **The morphism of exchanges** is the class of the triangle maps of each exchange. -/
theorem exchangeHom_eq_turnHom (h : R ![a, b, b'] ![0, 1, 2]) (r : CirclePath S ha hb hx Z)
    (q : CirclePath S' ha hb' hx' Z) {h₁ h₂ h₃ h₁' h₂' h₃'} :
    hX.exchangeHom ⟨a, b, ha, hb, hx, h₁, h₂, h₃, Z, r⟩ ⟨a, b', ha, hb', hx', h₁', h₂', h₃', Z, q⟩ =
      K.turnHom (hX.exchanged h) r q :=
  exchangeHom_eq_hom hX ⟨a, b, b', ha, hb, hb', hx, hx', h, Z, r, q⟩

end IsExchangeClass

/-- **The morphisms of two exchanges** compose. -/
theorem exchangeHom_comp {S'' : TupleSystem E}
    {Q'' : ∀ {N : ℕ}, Flavour → (Fin N → CircleFamily E) → Set (Fin N) → Set (Fin N) → Prop}
    {b₀'' : CircleFamily E} {R' R'' : ∀ {N : ℕ}, (Fin N → CircleFamily E) → (Fin N → Fin 3) → Prop}
    (hX' : K.IsExchangeClass S' S'' Q' Q'' a₀ b₀' b₀'' R')
    (hX'' : K.IsExchangeClass S S'' Q Q'' a₀ b₀ b₀'' R'') {a b b' b'' : CircleFamily E}
    (hc : AreFamilies E ![a, b, b', b'']) (h : R ![a, b, b'] ![0, 1, 2])
    (h' : R' ![a, b', b''] ![0, 1, 2]) (h'' : R'' ![a, b, b''] ![0, 1, 2])
    (H : IsDoubleExchange hc.multi m f {0} {1} {2} {3} fun i j => {x | x.1 ∈
      (![S, S, S', S''] : Fin 4 → TupleSystem E) j (![a, b, b', b''] i) (![a, b, b', b''] j)})
    {Z : MarkedSurface E.Surface} (hT : K.TopTriple ![b, b', b''] Z)
    (v : CircleVertex m f S Q a₀ b₀) (w : CircleVertex m f S' Q' a₀ b₀')
    (u : CircleVertex m f S'' Q'' a₀ b₀'') :
    hX.exchangeHom v w ≫ hX'.exchangeHom w u = hX''.exchangeHom v u := by
  have hx := hc.crosses 0 1 (by decide)
  have hx' := hc.crosses 0 2 (by decide)
  have hx'' := hc.crosses 0 3 (by decide)
  obtain ⟨r⟩ : Nonempty (CirclePath S (hc.isDiagramFamily 0) (hc.isDiagramFamily 1) hx Z) :=
    nonempty_pathDatum _ _
  obtain ⟨q⟩ : Nonempty (CirclePath S' (hc.isDiagramFamily 0) (hc.isDiagramFamily 2) hx' Z) :=
    nonempty_pathDatum _ _
  obtain ⟨t⟩ : Nonempty (CirclePath S'' (hc.isDiagramFamily 0) (hc.isDiagramFamily 3) hx'' Z) :=
    nonempty_pathDatum _ _
  let s₁ : TurnVertex S S' R := ⟨a, b, b', _, _, _, hx, hx', h, Z, r, q⟩
  let s₂ : TurnVertex S' S'' R' := ⟨a, b', b'', _, _, _, hx', hx'', h', Z, q, t⟩
  let s₃ : TurnVertex S S'' R'' := ⟨a, b, b'', _, _, _, hx, hx'', h'', Z, r, t⟩
  have e : hX.hom s₁ ≫ hX'.hom s₂ = hX''.hom s₃ := K.turnHom_comp hc H hT _ _ _ r q t
  let x := hX.source s₁
  let y := hX.target s₁
  let z := hX'.target s₂
  have e₁ : hX.exchangeHom x y = hX.hom s₁ := hX.exchangeHom_eq_hom s₁
  have e₂ : hX'.exchangeHom y z = hX'.hom s₂ := hX'.exchangeHom_eq_hom s₂
  have e₃ : hX''.exchangeHom x z = hX''.hom s₃ := hX''.exchangeHom_eq_hom s₃
  have key : hX.exchangeHom x w ≫ hX'.exchangeHom w z = hX''.exchangeHom x z := by
    rw [← hX'.vertexIso_comp_exchangeHom w y z, ← Category.assoc]
    refine (congrArg (· ≫ _) (hX.exchangeHom_comp_vertexIso x w y)).trans ?_
    rw [e₁, e₂, e₃]
    exact e
  rw [← hX.vertexIso_comp_exchangeHom v x w, ← hX'.exchangeHom_comp_vertexIso w z u,
    ← hX''.vertexIso_comp_exchangeHom v x u, ← hX''.exchangeHom_comp_vertexIso x z u, ← key]
  simp only [Category.assoc]

end RefinedNotions.SignedNaturality.CircleTheory
