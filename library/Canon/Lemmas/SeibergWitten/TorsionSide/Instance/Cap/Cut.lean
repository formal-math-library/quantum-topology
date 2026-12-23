/-
The cuts of cappings into the capped pieces and solid tori.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Capping
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.DrillFilling
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Base
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SolidTorusPiece
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.Split

/-!
# The cut of a capping

A piece on the open solid torus of a filling makes the filling a gluing.  Given one for every
filling, a capping of a piece cuts its closed manifold into the piece and one solid torus for each
filling, and a gluing followed by a capping cuts it into the two factors and the solid tori.  The
map on homology of the piece is that of the capping, the factor of the capping is a monomial times
the product over the solid tori of the cores less one, and the centres add up.

## Main definitions

* `SeibergWitten.TorsionSide.FillingTorus`: a piece on the solid torus of a filling.
* `SeibergWitten.TorsionSide.TorusFilling.fillingTorus`: that of a linear filling.
* `SeibergWitten.TorsionSide.Comparison.Capping.split`: the closed manifold split.
* `SeibergWitten.TorsionSide.Comparison.Capping.cut`,
  `SeibergWitten.TorsionSide.Comparison.Capping.glueCut`: the cuts.

## Main results

* `SeibergWitten.TorsionSide.Comparison.Capping.inclH_split_none`: the map of the piece.
* `SeibergWitten.TorsionSide.Comparison.Capping.factor_eq`: the factor.
* `SeibergWitten.TorsionSide.Comparison.Capping.two_nsmul_totalShift_add`: the centres.
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold SingularHomology AddMonoidAlgebra

noncomputable section

namespace SeibergWitten.TorsionSide

/-- A piece with one end on the open solid torus of a filling, whose end is the filled one with
the coordinate along it reversed. -/
structure FillingTorus {E M : TorusManifold} (f : TorusFilling E M) where
  /-- The piece. -/
  piece : TorusManifold
  /-- Its embedding. -/
  incl : C(piece.carrier, M.carrier)
  /-- It is open. -/
  isOpenEmbedding_incl : Topology.IsOpenEmbedding incl
  /-- It is smooth, as is its inverse. -/
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ incl
  /-- It preserves orientation. -/
  preserves_incl : piece.orientation.Preserves M.orientation incl
  /-- Its range is the solid torus. -/
  range_incl : range incl = range f.solidTorus
  /-- Its end. -/
  slot : Fin piece.numEnds
  /-- It is the only one. -/
  eq_slot : ∀ i, i = slot
  /-- The identification of the tori. -/
  seamMap : Torus ≃ₘ^∞⟮(𝓡 1).prod (𝓡 1), (𝓡 1).prod (𝓡 1)⟯ Torus
  /-- The end is the filled one with the coordinate along it reversed. -/
  incl_seam : ∀ q t, f.incl (E.torusEnd f.slot (q, t)) =
    incl (piece.torusEnd slot (seamMap q, -t))

namespace FillingTorus

variable {E M : TorusManifold} {f : TorusFilling E M} (T : FillingTorus f)

/-- **A filling is a gluing** of the piece and the solid torus. -/
def gluing : TorusGluing E T.piece M :=
  haveI : IsEmpty {i // i ∉ range fun _ : Fin 1 => T.slot} :=
    ⟨fun i => i.2 ⟨0, (T.eq_slot i.1).symm⟩⟩
  { incl₁ := f.incl
    incl₂ := T.incl
    isOpenEmbedding_incl₁ := f.isOpenEmbedding_incl
    isOpenEmbedding_incl₂ := T.isOpenEmbedding_incl
    isLocalDiffeomorph_incl₁ := f.isLocalDiffeomorph_incl
    isLocalDiffeomorph_incl₂ := T.isLocalDiffeomorph_incl
    preserves_incl₁ := f.preserves_incl
    preserves_incl₂ := T.preserves_incl
    numSeams := 1
    slot₁ := ⟨fun _ => f.slot, fun _ _ _ => Subsingleton.elim _ _⟩
    slot₂ := ⟨fun _ => T.slot, fun _ _ _ => Subsingleton.elim _ _⟩
    seamMap := fun _ => T.seamMap
    incl_seam := fun _ => T.incl_seam
    range_union := by rw [T.range_incl]; exact f.range_union
    range_inter := by
      rw [T.range_incl, f.range_inter]
      exact (iUnion_const _).symm
    endEquiv := (((Equiv.subtypeEquivRight fun i =>
      ⟨fun h e => h ⟨0, e.symm⟩, fun h ⟨_, e⟩ => h e.symm⟩).sumCongr (Equiv.refl _)).trans
        (Equiv.sumEmpty _ _)).trans f.endEquiv
    incl₁_torusEnd := fun i p => f.incl_torusEnd ⟨i.1, fun e => i.2 ⟨0, e.symm⟩⟩ p
    incl₂_torusEnd := fun i => absurd ⟨0, (T.eq_slot i.1).symm⟩ i.2 }

theorem inclH₁_gluing : T.gluing.inclH₁ = f.inclH :=
  rfl

private theorem mem_range_incl (q : Circle × ℂ) : f.solidTorus q ∈ range T.incl :=
  T.range_incl.ge (mem_range_self q)

/-- The solid torus in the piece. -/
def tube : C(Circle × ℂ, T.piece.carrier) :=
  liftThrough T.isOpenEmbedding_incl.isEmbedding f.solidTorus T.mem_range_incl

theorem incl_comp_tube : T.incl.comp T.tube = f.solidTorus :=
  comp_liftThrough _ _ _

theorem surjective_tube : Function.Surjective T.tube := fun x => by
  obtain ⟨q, hq⟩ := T.range_incl.le (mem_range_self x)
  exact ⟨q, T.isOpenEmbedding_incl.injective
    ((congrArg (fun g : C(Circle × ℂ, M.carrier) => g q) T.incl_comp_tube).trans hq)⟩

/-- It is connected. -/
theorem connectedSpace : ConnectedSpace T.piece.carrier :=
  T.surjective_tube.connectedSpace T.tube.continuous

/-- The class of its core. -/
def core : T.piece.H :=
  TorusManifold.coreClass T.tube

/-- Its core is that of the filling. -/
theorem mapH_core : TorusManifold.mapH T.incl T.core = f.core := by
  rw [core, TorusFilling.core, TorusManifold.coreClass, TorusManifold.coreClass,
    TorusManifold.mapH_classMap, ← integralH1.map_comp_apply, ← ContinuousMap.comp_assoc,
    T.incl_comp_tube]

end FillingTorus

/-- **The solid torus of a linear filling** is a piece on it. -/
def TorusFilling.fillingTorus {E M : TorusManifold} (f : TorusFilling E M) (hf : f.IsLinear) :
    FillingTorus f where
  piece := f.solidPiece
  incl := f.solidPieceIncl
  isOpenEmbedding_incl := f.isOpenEmbedding_solidPieceIncl
  isLocalDiffeomorph_incl := f.isLocalDiffeomorph_solidPieceIncl
  preserves_incl := f.preserves_solidPieceIncl
  range_incl := f.range_solidPieceIncl
  slot := ⟨0, Nat.one_pos⟩
  eq_slot i := Fin.ext (Nat.lt_one_iff.1 i.isLt)
  seamMap := hf.exists_seam.choose.symm
  incl_seam q t := by
    rw [hf.exists_seam.choose_spec.2, Diffeomorph.apply_symm_apply, neg_neg]

/-- Its identification of the tori is an automorphism. -/
theorem TorusFilling.seamMap_fillingTorus {E M : TorusManifold} (f : TorusFilling E M)
    (hf : f.IsLinear) (a b : Torus) :
    (f.fillingTorus hf).seamMap (a * b) =
      (f.fillingTorus hf).seamMap a * (f.fillingTorus hf).seamMap b := by
  refine hf.exists_seam.choose.injective ?_
  show hf.exists_seam.choose (hf.exists_seam.choose.symm (a * b)) =
    hf.exists_seam.choose (hf.exists_seam.choose.symm a * hf.exists_seam.choose.symm b)
  rw [hf.exists_seam.choose_spec.1, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply,
    Diffeomorph.apply_symm_apply]

/-- Its core is the class of the core of the piece. -/
theorem TorusFilling.core_fillingTorus {E M : TorusManifold} (f : TorusFilling E M)
    (hf : f.IsLinear) : (f.fillingTorus hf).core = f.solidPieceCore := by
  refine congrArg TorusManifold.coreClass (ContinuousMap.ext fun q => ?_)
  exact f.isOpenEmbedding_solidPieceIncl.injective
    (congrArg (fun g : C(Circle × ℂ, M.carrier) => g q) (f.fillingTorus hf).incl_comp_tube)

namespace Comparison.Capping

variable {K : Comparison} (T : ∀ {E M : K.Piece} (f : K.Fill E M), FillingTorus f.filling)

/-- The fillings of a capping. -/
def Tori : ∀ {E : K.Piece}, Capping E → Type
  | _, nil _ => Empty
  | _, cons _ c => Unit ⊕ Tori c

instance instFintypeTori : ∀ {E : K.Piece} (c : Capping E), Fintype c.Tori
  | _, nil _ => inferInstanceAs (Fintype Empty)
  | _, cons _ c =>
    haveI := instFintypeTori c
    inferInstanceAs (Fintype (Unit ⊕ c.Tori))

/-- The solid tori of a capping. -/
def torus : ∀ {E : K.Piece} (c : Capping E), c.Tori → TorusManifold
  | _, nil _ => Empty.elim
  | _, cons f c => Sum.elim (fun _ => (T f).piece) (torus c)

/-- Their cores. -/
def torusCore : ∀ {E : K.Piece} (c : Capping E) (j : c.Tori), (torus T c j).H
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => (T f).core
    | .inr j => torusCore c j

theorem connectedSpace_torus :
    ∀ {E : K.Piece} (c : Capping E) (j : c.Tori), ConnectedSpace (torus T c j).carrier
  | _, nil _ => fun j => j.elim
  | _, cons f c => fun j => match j with
    | .inl _ => (T f).connectedSpace
    | .inr j => connectedSpace_torus c j

/-- **The closed manifold of a capping split** into the piece and the solid tori. -/
def split : ∀ {E : K.Piece} (c : Capping E),
    TorusSplit c.closed.manifold (TorusManifold.headed E.manifold (torus T c))
  | E, nil _ => TorusSplit.refl E.manifold
  | _, cons f c => (split c).refine (T f).gluing.split

/-- The map on homology of the piece is that of the capping. -/
theorem inclH_split_none :
    ∀ {E : K.Piece} (c : Capping E), (c.split T).inclH none = c.incl
  | E, nil _ => TorusSplit.inclH_refl E.manifold
  | _, cons f c => ((split T c).inclH_refine_none _).trans (by
      rw [inclH_split_none c]
      rfl)

/-- The class of a core in the closed manifold. -/
def closedCore {E : K.Piece} (c : Capping E) (j : c.Tori) : c.closed.manifold.H :=
  (c.split T).inclH (some j) (c.torusCore T j)

/-- The class of the first core is the image of that of its filling. -/
theorem closedCore_cons_inl {E M : K.Piece} (f : K.Fill E M) (c : Capping M) :
    (cons f c).closedCore T (.inl ()) = c.incl f.filling.core := by
  refine (DFunLike.congr_fun ((split T c).inclH_refine_inl (T f).gluing.split ())
    (T f).core).trans ?_
  exact (DFunLike.congr_fun (inclH_split_none T c) _).trans (congrArg c.incl (T f).mapH_core)

/-- The classes of the others are those of the rest of the capping. -/
theorem closedCore_cons_inr {E M : K.Piece} (f : K.Fill E M) (c : Capping M) (j : c.Tori) :
    (cons f c).closedCore T (.inr j) = c.closedCore T j :=
  rfl

/-- The total shift of a capping. -/
def totalShift : ∀ {E : K.Piece} (c : Capping E), c.closed.manifold.H
  | _, nil _ => 0
  | _, cons f c => c.incl f.shift + totalShift c

/-- The total sign of a capping. -/
def totalSign : ∀ {E : K.Piece}, Capping E → ℤˣ
  | _, nil _ => 1
  | _, cons f c => f.sign * totalSign c

/-- **The factor of a capping** is a monomial times the product over its solid tori of the cores
less one. -/
theorem factor_eq : ∀ {E : K.Piece} (c : Capping E),
    c.factor = single c.totalShift (c.totalSign : ℤ) *
      ∏ j, (single (c.closedCore T j) 1 - 1)
  | E, nil h => by
    show (1 : AddMonoidAlgebra ℤ E.manifold.H) = _
    rw [Finset.prod_eq_one fun j _ => j.elim, mul_one]
    rfl
  | _, cons f c => by
    have key : ∀ {G ι : Type} [AddCommGroup G] [Fintype ι] (g : Unit ⊕ ι → G) (h : ι → G)
        (a t x : G) (σ τ : ℤˣ) (F : AddMonoidAlgebra ℤ G), g (.inl ()) = x → (∀ j, g (.inr j) = h j) →
        F = single t (τ : ℤ) * ∏ j, (single (h j) 1 - 1) →
        single a (σ : ℤ) * (single x 1 - 1) * F =
          single (a + t) ((σ * τ : ℤˣ) : ℤ) * ∏ j, (single (g j) 1 - 1) := by
      intro G ι _ _ g h a t x σ τ F hx hh hF
      rw [Fintype.prod_sum_type, Fintype.prod_unique, show (default : Unit) = () from rfl, hx, hF,
        Units.val_mul, ← single_mul_single]
      simp only [hh]
      ring
    refine Eq.trans (congrArg (· * c.factor) ?_) (key ((cons f c).closedCore T) (c.closedCore T)
      (c.incl f.shift) c.totalShift (c.incl f.filling.core) f.sign c.totalSign c.factor
      (closedCore_cons_inl T f c) (closedCore_cons_inr T f c) (factor_eq c))
    show mapDomainRingHom ℤ c.incl (single f.shift (f.sign : ℤ) *
        (single f.filling.core 1 - 1)) = _
    rw [map_mul, map_sub, map_one, mapDomainRingHom_apply, mapDomainRingHom_apply,
      mapDomain_single, mapDomain_single]
    rfl

/-- **The centres of a capping**: twice the total shift, the centre of the piece and the cores
give that of the closed manifold. -/
theorem two_nsmul_totalShift_add {fillSign : ∀ {E M : TorusManifold}, TorusFilling E M → ℤˣ → Prop}
    {glueSign : ∀ {E₁ E₂ M : TorusManifold}, TorusGluing E₁ E₂ M → ℤˣ → Prop}
    (T : ∀ {E M : (ofDegree fillSign glueSign).Piece} (f : (ofDegree fillSign glueSign).Fill E M),
      FillingTorus f.filling) :
    ∀ {E : (ofDegree fillSign glueSign).Piece} (c : Capping E),
      2 • c.totalShift + (c.incl E.base.1 + ∑ j, c.closedCore T j) = c.closed.base.1
  | E, nil h => by
    have key : ∀ {G ι : Type} [AddCommGroup G] [Fintype ι] [IsEmpty ι] (g : ι → G) (m : G),
        2 • (0 : G) + (m + ∑ j, g j) = m := by
      intro G ι _ _ _ g m
      simp
    have : IsEmpty (nil (K := ofDegree fillSign glueSign) h).Tori := inferInstanceAs (IsEmpty Empty)
    exact key _ E.base.1
  | E, cons f c => by
    have key : ∀ {G ι : Type} [AddCommGroup G] [Fintype ι] (g : Unit ⊕ ι → G) (h : ι → G)
        (a t x i m z : G), g (.inl ()) = x → (∀ j, g (.inr j) = h j) → i + 2 • a + x = m →
        2 • t + (m + ∑ j, h j) = z → 2 • (a + t) + (i + ∑ j, g j) = z := by
      intro G ι _ _ g h a t x i m z hx hh hm hz
      rw [Fintype.sum_sum_type, Fintype.sum_unique, show (default : Unit) = () from rfl, hx, ← hz,
        ← hm, smul_add]
      simp only [hh]
      abel
    refine key ((cons f c).closedCore T) (c.closedCore T) (c.incl f.shift) c.totalShift
      (c.incl f.filling.core) (c.incl (f.filling.inclH E.base.1)) _ _ (closedCore_cons_inl T f c)
      (closedCore_cons_inr T f c) ?_ (two_nsmul_totalShift_add T c)
    rw [← f.isComparison.1, map_add, map_add, map_nsmul]
    rfl

/-- **The cut of a capping.** -/
def cut {E : K.Piece} (c : Capping E) :
    TorusCut c.closed.manifold (TorusManifold.headed E.manifold (torus T c)) :=
  (c.split T).toCut c.numEnds_closed

/-- The cut of a capping has the map of the capping on the piece. -/
theorem mapH_cut_none {E : K.Piece} (c : Capping E) :
    TorusManifold.mapH ((c.cut T).incl none) = c.incl :=
  c.inclH_split_none T

section Glue

variable {E₁ E₂ M : K.Piece} (f : K.Glue E₁ E₂ M) (c : Capping M)

/-- The closed manifold of a gluing followed by a capping, split. -/
def glueSplit : TorusSplit c.closed.manifold
    (TorusManifold.headed E₁.manifold (Sum.elim (fun _ : Unit => E₂.manifold) (torus T c))) :=
  (c.split T).refine f.gluing.split

/-- **The cut of a gluing followed by a capping.** -/
def glueCut : TorusCut c.closed.manifold
    (TorusManifold.headed E₁.manifold (Sum.elim (fun _ : Unit => E₂.manifold) (torus T c))) :=
  (c.glueSplit T f).toCut c.numEnds_closed

theorem mapH_glueCut_none :
    TorusManifold.mapH ((c.glueCut T f).incl none) = c.incl.comp f.gluing.inclH₁ :=
  ((c.split T).inclH_refine_none _).trans (by rw [inclH_split_none]; rfl)

theorem mapH_glueCut_inl :
    TorusManifold.mapH ((c.glueCut T f).incl (some (.inl ()))) =
      c.incl.comp f.gluing.inclH₂ :=
  ((c.split T).inclH_refine_inl _ ()).trans (by rw [inclH_split_none]; rfl)

theorem mapH_glueCut_inr (j : c.Tori) :
    TorusManifold.mapH ((c.glueCut T f).incl (some (.inr j))) (c.torusCore T j) =
      c.closedCore T j :=
  rfl

end Glue

/-- The seams of the split are linear when those of the solid tori are. -/
theorem isLinear_split
    (hT : ∀ {E M : K.Piece} (f : K.Fill E M) a b,
      (T f).seamMap (a * b) = (T f).seamMap a * (T f).seamMap b) :
    ∀ {E : K.Piece} (c : Capping E), (c.split T).IsLinear
  | _, nil _ => fun k => k.elim0
  | _, cons f c => (isLinear_split hT c).refine
      (TorusGluing.IsLinear.split (f := (T f).gluing) fun _ => hT f)

end Comparison.Capping

end SeibergWitten.TorsionSide

end
