import Canon.Lemmas.MainEquivalence.Commutators.Proofs.SheafTriples

/-!
# Three colours of sheaves joined in two steps

Two of three colours are joined first, in one of two orders, and their join is then joined with the
third colour.  This is the colour of the exterior product of the three sheaves.

## Main definitions and results

* `SatakeTheory.MainEquivalence.SheafTriple.FirstJoin`,
  `SatakeTheory.MainEquivalence.SheafTriple.OuterJoin`,
  `SatakeTheory.MainEquivalence.SheafTriple.LastJoin`: two of three colours joined first.
* `SatakeTheory.MainEquivalence.SheafTriple.FirstJoin.comp_join`,
  `SatakeTheory.MainEquivalence.SheafTriple.OuterJoin.comp_join`,
  `SatakeTheory.MainEquivalence.SheafTriple.LastJoin.comp_join`: their joins with the third.
-/

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement InfinityCat InfinityCat.Operators LanglandsSpectral.RankOne
  SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s t l n : ℕ}

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} {R : SheafReading hm X W P O}
  {A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t))}

namespace SheafTriple

variable {E : SheafTriple R A V U} {ω₁ : Fin (r + 1) → Fin (n + 1)}
  {ω₂ : Fin (s + 1) → Fin (n + 1)} {ω₃ : Fin (t + 1) → Fin (n + 1)}

section First

variable {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (s + 1) → Fin (l + 1)}

/-- The exterior product of the last two of three sheaves, apart. -/
def firstIso {χ : Fin (l + 1) → Fin (n + 1)} (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₂ : ∀ i, χ (ψ i) = ω₂ i)
    (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (B ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A ≅
      B ⊗ (sheafRelabel χ).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) :=
  α_ _ _ _ ≪≫ whiskerLeftIso B (relabelTensor h₁ h₂ V A)

theorem firstIso_hom {χ : Fin (l + 1) → Fin (n + 1)} (h₁ : ∀ i, χ (φ i) = ω₁ i)
    (h₂ : ∀ i, χ (ψ i) = ω₂ i) (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (V : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s)))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    (firstIso h₁ h₂ B V A).hom = (α_ B ((sheafRelabel ω₂).obj V) ((sheafRelabel ω₁).obj A)).hom ≫
      B ◁ (relabelTensor h₁ h₂ V A).hom :=
  rfl

/-- Three colours, of which the first two are joined first. -/
structure FirstJoin (E : SheafTriple R A V U) (h : AreJointlySurjective φ ψ) where
  /-- The first two colours. -/
  pair : SheafPair R A V
  /-- The map to them. -/
  select : E.tuple ⟶ pair.tuple
  isHomLift_select : P.IsHomLift (selectFirst (r := r) (s := s) (t := t)) select
  select_fst : select ≫ pair.fst = E.fst
  select_snd : select ≫ pair.snd = E.snd
  /-- Their join, with the third colour. -/
  joined : SheafPair R ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) U
  /-- The map to it, for each order. -/
  arrow (o : Equiv.Perm (Fin 2)) : E.tuple ⟶ joined.tuple
  isStronglyCocartesian_arrow (o : Equiv.Perm (Fin 2)) :
    P.IsStronglyCocartesian (joinFirst (t := t) h o) (arrow o)
  arrow_fst (o : Equiv.Perm (Fin 2)) : arrow o ≫ joined.fst = select ≫ (pair.join h o).total
  arrow_snd (o : Equiv.Perm (Fin 2)) : arrow o ≫ joined.snd = E.trd

variable {h : AreJointlySurjective φ ψ}

/-- The first two colours can be joined. -/
theorem nonempty_firstJoin (hP : HasTuples P) (E : SheafTriple R A V U) :
    Nonempty (E.FirstJoin h) := by
  obtain ⟨F⟩ := SheafPair.nonempty R hP A V
  obtain ⟨q, hq, hq₁, hq₂⟩ := F.exists_hom hP selectFirst (a := E.fst) (v := E.snd)
    (selectFirst_positionMap_zero.symm ▸ E.isStronglyCocartesian_fst)
    (selectFirst_positionMap_one.symm ▸ E.isStronglyCocartesian_snd)
  obtain ⟨G⟩ := SheafPair.nonempty R hP ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) U
  choose σ hσ hσ₁ hσ₂ using fun o => G.exists_hom hP (joinFirst (t := t) h o)
    (isStronglyCocartesian_comp hq (F.isStronglyCocartesian_join h o)
      (joinFirst_positionMap_zero h o))
    ((joinFirst_positionMap_one (t := t) h o).symm ▸ E.isStronglyCocartesian_trd)
  exact ⟨⟨F, q, hq.toIsHomLift, hq₁, hq₂, G, σ, hσ, hσ₁, hσ₂⟩⟩

/-- **The first two of three colours may be joined first.** -/
theorem FirstJoin.comp_join (D : E.FirstJoin h) {χ : Fin (l + 1) → Fin (n + 1)}
    (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₂ : ∀ i, χ (ψ i) = ω₂ i) {o o' : Equiv.Perm (Fin 2)}
    {h' : AreJointlySurjective χ ω₃} {c : E.labelled ω₁ ω₂ ω₃ ⟶ (R.point n).obj
      (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A)}
    (hc : SheafOp.ofHom R c = E.op ω₁ ω₂ ω₃) (hb : c.base.1 = joinFirst h o ≫ joinPair h' o') :
    D.arrow o ≫ (D.joined.join h' o').total =
      c.total ≫ (R.colour n).map (firstIso h₁ h₂ ((sheafRelabel ω₃).obj U) V A).hom := by
  rw [firstIso_hom]
  let q : E.labelled ω₁ ω₂ ω₃ ⟶ (relabelObjects χ).obj (D.pair.labelled φ ψ) :=
    ⟨⟨selectFirst, fun (a : Fin 3) (b : Fin 2) h i => match a, b, h with
      | 0, 0, _ => h₁ i
      | 1, 1, _ => h₂ i
      | 2, _, h => nomatch h⟩, D.select, D.isHomLift_select⟩
  let σ : E.labelled ω₁ ω₂ ω₃ ⟶ D.joined.labelled χ ω₃ :=
    ⟨tripleFirst o h h₁ h₂, D.arrow o, (D.isStronglyCocartesian_arrow o).toIsHomLift⟩
  have e₁ : D.pair.fstAt h₁ q = E.fstOp ω₁ ω₂ ω₃ := congrArg (SheafOp.ofPart R ω₁)
    ((Category.assoc _ _ _).symm.trans
      (hom_relabel_ext h₁ selectFirst_positionMap_zero D.select_fst))
  have e₂ : D.pair.sndAt h₂ q = E.sndOp ω₁ ω₂ ω₃ := congrArg (SheafOp.ofPart R ω₂)
    ((Category.assoc _ _ _).symm.trans
      (hom_relabel_ext h₂ selectFirst_positionMap_one D.select_snd))
  have e₃ : σ ≫ D.joined.fstHom χ ω₃ = q ≫ (relabelObjects χ).map (D.pair.join h o) := by
    exact BaseChange.Hom.ext (Subtype.ext ((joinFirst_positionMap_zero h o).trans
      (congrArg (fun g => selectFirst ≫ g.1) (D.pair.base_join h o).symm))) (D.arrow_fst o)
  have e₄ : σ ≫ D.joined.sndHom χ ω₃ = E.trdHom ω₁ ω₂ ω₃ :=
    BaseChange.Hom.ext (Subtype.ext (joinFirst_positionMap_one h o)) (D.arrow_snd o)
  have H : Operators.Disjoint (D.pair.sndAt h₂ q).positions (D.pair.fstAt h₁ q).positions := by
    rw [e₁, e₂]
    exact E.disjoint_snd_fst ω₁ ω₂ ω₃
  have e₅ : SheafOp.ofPart R χ (σ ≫ D.joined.fstHom χ ω₃) =
      ((E.sndOp ω₁ ω₂ ω₃).tensor (E.fstOp ω₁ ω₂ ω₃) (E.disjoint_snd_fst ω₁ ω₂ ω₃)).map
        (relabelTensor h₁ h₂ V A).hom :=
    (congrArg (SheafOp.ofPart R χ) e₃).trans ((D.pair.ofPart_join h₁ h₂ q h o H).trans
      (congrArg (OpTo.map · _) (OpTo.tensor_congr e₂ e₁ H)))
  refine D.joined.comp_total_join h' o' (p := σ) hb ?_
  refine (D.joined.ofHom_comp_join h' o' σ e₅ (congrArg (SheafOp.ofPart R ω₃) e₄)
    (OpTo.disjoint_map_tensor _ (E.disjoint_trd_snd ω₁ ω₂ ω₃)
      (E.disjoint_trd_fst ω₁ ω₂ ω₃) _)).trans
    ((OpTo.tensor_map_left (E.disjoint_trd_snd ω₁ ω₂ ω₃) (OpTo.disjoint_tensor_left _
      (E.disjoint_trd_fst ω₁ ω₂ ω₃) (E.disjoint_snd_fst ω₁ ω₂ ω₃)) _ _ _).symm.trans
        (congrArg (OpTo.map · _) hc.symm))

end First

section Outer

variable {φ : Fin (r + 1) → Fin (l + 1)} {ψ : Fin (t + 1) → Fin (l + 1)}

/-- The exterior product of the outer two of three sheaves, apart. -/
def outerIso {χ : Fin (l + 1) → Fin (n + 1)} (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₃ : ∀ i, χ (ψ i) = ω₃ i)
    (U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t)))
    (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) :
    ((sheafRelabel ω₃).obj U ⊗ B) ⊗ (sheafRelabel ω₁).obj A ≅
      (sheafRelabel χ).obj ((sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj A) ⊗ B :=
  α_ _ _ _ ≪≫ whiskerLeftIso _ (β_ _ _) ≪≫ (α_ _ _ _).symm ≪≫
    whiskerRightIso (relabelTensor h₁ h₃ U A) B

theorem outerIso_hom {χ : Fin (l + 1) → Fin (n + 1)} (h₁ : ∀ i, χ (φ i) = ω₁ i)
    (h₃ : ∀ i, χ (ψ i) = ω₃ i) (U : ColoursQCoh hm (spreadPrestack X W (Labels.{u} t)))
    (B : ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))
    (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))) : (outerIso h₁ h₃ U B A).hom =
      (α_ ((sheafRelabel ω₃).obj U) B ((sheafRelabel ω₁).obj A)).hom ≫
        (sheafRelabel ω₃).obj U ◁ (β_ B ((sheafRelabel ω₁).obj A)).hom ≫
          (α_ ((sheafRelabel ω₃).obj U) ((sheafRelabel ω₁).obj A) B).inv ≫
            (relabelTensor h₁ h₃ U A).hom ▷ B :=
  rfl

/-- Three colours, of which the outer two are joined first. -/
structure OuterJoin (E : SheafTriple R A V U) (h : AreJointlySurjective φ ψ) where
  /-- The outer two colours. -/
  pair : SheafPair R A U
  /-- The map to them. -/
  select : E.tuple ⟶ pair.tuple
  isHomLift_select : P.IsHomLift (selectOuter (r := r) (s := s) (t := t)) select
  select_fst : select ≫ pair.fst = E.fst
  select_snd : select ≫ pair.snd = E.trd
  /-- The second colour, with their join. -/
  joined : SheafPair R V ((sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj A)
  /-- The map to it, for each order. -/
  arrow (o : Equiv.Perm (Fin 2)) : E.tuple ⟶ joined.tuple
  isStronglyCocartesian_arrow (o : Equiv.Perm (Fin 2)) :
    P.IsStronglyCocartesian (joinOuter (t := s) h o) (arrow o)
  arrow_fst (o : Equiv.Perm (Fin 2)) : arrow o ≫ joined.fst = E.snd
  arrow_snd (o : Equiv.Perm (Fin 2)) : arrow o ≫ joined.snd = select ≫ (pair.join h o).total

variable {h : AreJointlySurjective φ ψ}

/-- The outer two colours can be joined. -/
theorem nonempty_outerJoin (hP : HasTuples P) (E : SheafTriple R A V U) :
    Nonempty (E.OuterJoin h) := by
  obtain ⟨F⟩ := SheafPair.nonempty R hP A U
  obtain ⟨q, hq, hq₁, hq₂⟩ := F.exists_hom hP selectOuter (a := E.fst) (v := E.trd)
    (selectOuter_positionMap_zero.symm ▸ E.isStronglyCocartesian_fst)
    (selectOuter_positionMap_one.symm ▸ E.isStronglyCocartesian_trd)
  obtain ⟨G⟩ := SheafPair.nonempty R hP V ((sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj A)
  choose σ hσ hσ₁ hσ₂ using fun o => G.exists_hom hP (joinOuter (t := s) h o)
    ((joinOuter_positionMap_zero (t := s) h o).symm ▸ E.isStronglyCocartesian_snd)
    (isStronglyCocartesian_comp hq (F.isStronglyCocartesian_join h o)
      (joinOuter_positionMap_one h o))
  exact ⟨⟨F, q, hq.toIsHomLift, hq₁, hq₂, G, σ, hσ, hσ₁, hσ₂⟩⟩

/-- **The outer two of three colours may be joined first.** -/
theorem OuterJoin.comp_join (D : E.OuterJoin h) {χ : Fin (l + 1) → Fin (n + 1)}
    (h₁ : ∀ i, χ (φ i) = ω₁ i) (h₃ : ∀ i, χ (ψ i) = ω₃ i) {o o' : Equiv.Perm (Fin 2)}
    {h' : AreJointlySurjective ω₂ χ} {c : E.labelled ω₁ ω₂ ω₃ ⟶ (R.point n).obj
      (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A)}
    (hc : SheafOp.ofHom R c = E.op ω₁ ω₂ ω₃) (hb : c.base.1 = joinOuter h o ≫ joinPair h' o') :
    D.arrow o ≫ (D.joined.join h' o').total =
      c.total ≫ (R.colour n).map (outerIso h₁ h₃ U ((sheafRelabel ω₂).obj V) A).hom := by
  rw [outerIso_hom]
  let q : E.labelled ω₁ ω₂ ω₃ ⟶ (relabelObjects χ).obj (D.pair.labelled φ ψ) :=
    ⟨⟨selectOuter, fun (a : Fin 3) (b : Fin 2) h i => match a, b, h with
      | 0, 0, _ => h₁ i
      | 1, _, h => nomatch h
      | 2, 1, _ => h₃ i⟩, D.select, D.isHomLift_select⟩
  let σ : E.labelled ω₁ ω₂ ω₃ ⟶ D.joined.labelled ω₂ χ :=
    ⟨tripleOuter o h h₁ h₃, D.arrow o, (D.isStronglyCocartesian_arrow o).toIsHomLift⟩
  have e₁ : D.pair.fstAt h₁ q = E.fstOp ω₁ ω₂ ω₃ := congrArg (SheafOp.ofPart R ω₁)
    ((Category.assoc _ _ _).symm.trans
      (hom_relabel_ext h₁ selectOuter_positionMap_zero D.select_fst))
  have e₂ : D.pair.sndAt h₃ q = E.trdOp ω₁ ω₂ ω₃ := congrArg (SheafOp.ofPart R ω₃)
    ((Category.assoc _ _ _).symm.trans
      (hom_relabel_ext h₃ selectOuter_positionMap_one D.select_snd))
  have e₃ : σ ≫ D.joined.sndHom ω₂ χ = q ≫ (relabelObjects χ).map (D.pair.join h o) := by
    exact BaseChange.Hom.ext (Subtype.ext ((joinOuter_positionMap_one h o).trans
      (congrArg (fun g => selectOuter ≫ g.1) (D.pair.base_join h o).symm))) (D.arrow_snd o)
  have e₄ : σ ≫ D.joined.fstHom ω₂ χ = E.sndHom ω₁ ω₂ ω₃ :=
    BaseChange.Hom.ext (Subtype.ext (joinOuter_positionMap_zero h o)) (D.arrow_fst o)
  have H : Operators.Disjoint (D.pair.sndAt h₃ q).positions (D.pair.fstAt h₁ q).positions := by
    rw [e₁, e₂]
    exact E.disjoint_trd_fst ω₁ ω₂ ω₃
  have e₅ : SheafOp.ofPart R χ (σ ≫ D.joined.sndHom ω₂ χ) =
      ((E.trdOp ω₁ ω₂ ω₃).tensor (E.fstOp ω₁ ω₂ ω₃) (E.disjoint_trd_fst ω₁ ω₂ ω₃)).map
        (relabelTensor h₁ h₃ U A).hom :=
    (congrArg (SheafOp.ofPart R χ) e₃).trans ((D.pair.ofPart_join h₁ h₃ q h o H).trans
      (congrArg (OpTo.map · _) (OpTo.tensor_congr e₂ e₁ H)))
  refine D.joined.comp_total_join h' o' (p := σ) hb ?_
  refine (D.joined.ofHom_comp_join h' o' σ (congrArg (SheafOp.ofPart R ω₂) e₄) e₅
    (OpTo.disjoint_map_tensor _ (E.disjoint_trd_snd ω₁ ω₂ ω₃).symm
      (E.disjoint_snd_fst ω₁ ω₂ ω₃) _).symm).trans
        ((OpTo.tensor_map_middle (E.disjoint_trd_snd ω₁ ω₂ ω₃) (OpTo.disjoint_tensor_left _
          (E.disjoint_trd_fst ω₁ ω₂ ω₃) (E.disjoint_snd_fst ω₁ ω₂ ω₃)) _ _ _).symm.trans
            (congrArg (OpTo.map · _) hc.symm))

end Outer

section Last

variable {φ : Fin (s + 1) → Fin (l + 1)} {ψ : Fin (t + 1) → Fin (l + 1)}

/-- Three colours, of which the last two are joined first. -/
structure LastJoin (E : SheafTriple R A V U) (h : AreJointlySurjective φ ψ) where
  /-- The last two colours. -/
  pair : SheafPair R V U
  /-- The map to them. -/
  select : E.tuple ⟶ pair.tuple
  isHomLift_select : P.IsHomLift (selectLast (r := r) (s := s) (t := t)) select
  select_fst : select ≫ pair.fst = E.snd
  select_snd : select ≫ pair.snd = E.trd
  /-- The first colour, with their join. -/
  joined : SheafPair R A ((sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj V)
  /-- The map to it, for each order. -/
  arrow (o : Equiv.Perm (Fin 2)) : E.tuple ⟶ joined.tuple
  isStronglyCocartesian_arrow (o : Equiv.Perm (Fin 2)) :
    P.IsStronglyCocartesian (joinLast (t := r) h o) (arrow o)
  arrow_fst (o : Equiv.Perm (Fin 2)) : arrow o ≫ joined.fst = E.fst
  arrow_snd (o : Equiv.Perm (Fin 2)) : arrow o ≫ joined.snd = select ≫ (pair.join h o).total

variable {h : AreJointlySurjective φ ψ}

/-- The last two colours can be joined. -/
theorem nonempty_lastJoin (hP : HasTuples P) (E : SheafTriple R A V U) :
    Nonempty (E.LastJoin h) := by
  obtain ⟨F⟩ := SheafPair.nonempty R hP V U
  obtain ⟨q, hq, hq₁, hq₂⟩ := F.exists_hom hP selectLast (a := E.snd) (v := E.trd)
    (selectLast_positionMap_zero.symm ▸ E.isStronglyCocartesian_snd)
    (selectLast_positionMap_one.symm ▸ E.isStronglyCocartesian_trd)
  obtain ⟨G⟩ := SheafPair.nonempty R hP A ((sheafRelabel ψ).obj U ⊗ (sheafRelabel φ).obj V)
  choose σ hσ hσ₁ hσ₂ using fun o => G.exists_hom hP (joinLast (t := r) h o)
    ((joinLast_positionMap_zero (t := r) h o).symm ▸ E.isStronglyCocartesian_fst)
    (isStronglyCocartesian_comp hq (F.isStronglyCocartesian_join h o)
      (joinLast_positionMap_one h o))
  exact ⟨⟨F, q, hq.toIsHomLift, hq₁, hq₂, G, σ, hσ, hσ₁, hσ₂⟩⟩

/-- **The last two of three colours may be joined first.** -/
theorem LastJoin.comp_join (D : E.LastJoin h) {χ : Fin (l + 1) → Fin (n + 1)}
    (h₂ : ∀ i, χ (φ i) = ω₂ i) (h₃ : ∀ i, χ (ψ i) = ω₃ i) {o o' : Equiv.Perm (Fin 2)}
    {h' : AreJointlySurjective ω₁ χ} {c : E.labelled ω₁ ω₂ ω₃ ⟶ (R.point n).obj
      (((sheafRelabel ω₃).obj U ⊗ (sheafRelabel ω₂).obj V) ⊗ (sheafRelabel ω₁).obj A)}
    (hc : SheafOp.ofHom R c = E.op ω₁ ω₂ ω₃) (hb : c.base.1 = joinLast h o ≫ joinPair h' o') :
    D.arrow o ≫ (D.joined.join h' o').total = c.total ≫ (R.colour n).map
      ((relabelTensor h₂ h₃ U V).hom ▷ (sheafRelabel ω₁).obj A) := by
  let q : E.labelled ω₁ ω₂ ω₃ ⟶ (relabelObjects χ).obj (D.pair.labelled φ ψ) :=
    ⟨⟨selectLast, fun (a : Fin 3) (b : Fin 2) h i => match a, b, h with
      | 0, _, h => nomatch h
      | 1, 0, _ => h₂ i
      | 2, 1, _ => h₃ i⟩, D.select, D.isHomLift_select⟩
  let σ : E.labelled ω₁ ω₂ ω₃ ⟶ D.joined.labelled ω₁ χ :=
    ⟨tripleLast o h h₂ h₃, D.arrow o, (D.isStronglyCocartesian_arrow o).toIsHomLift⟩
  have e₁ : D.pair.fstAt h₂ q = E.sndOp ω₁ ω₂ ω₃ := congrArg (SheafOp.ofPart R ω₂)
    ((Category.assoc _ _ _).symm.trans
      (hom_relabel_ext h₂ selectLast_positionMap_zero D.select_fst))
  have e₂ : D.pair.sndAt h₃ q = E.trdOp ω₁ ω₂ ω₃ := congrArg (SheafOp.ofPart R ω₃)
    ((Category.assoc _ _ _).symm.trans
      (hom_relabel_ext h₃ selectLast_positionMap_one D.select_snd))
  have e₃ : σ ≫ D.joined.sndHom ω₁ χ = q ≫ (relabelObjects χ).map (D.pair.join h o) := by
    exact BaseChange.Hom.ext (Subtype.ext ((joinLast_positionMap_one h o).trans
      (congrArg (fun g => selectLast ≫ g.1) (D.pair.base_join h o).symm))) (D.arrow_snd o)
  have e₄ : σ ≫ D.joined.fstHom ω₁ χ = E.fstHom ω₁ ω₂ ω₃ :=
    BaseChange.Hom.ext (Subtype.ext (joinLast_positionMap_zero h o)) (D.arrow_fst o)
  have H : Operators.Disjoint (D.pair.sndAt h₃ q).positions (D.pair.fstAt h₂ q).positions := by
    rw [e₁, e₂]
    exact E.disjoint_trd_snd ω₁ ω₂ ω₃
  have e₅ : SheafOp.ofPart R χ (σ ≫ D.joined.sndHom ω₁ χ) =
      ((E.trdOp ω₁ ω₂ ω₃).tensor (E.sndOp ω₁ ω₂ ω₃) (E.disjoint_trd_snd ω₁ ω₂ ω₃)).map
        (relabelTensor h₂ h₃ U V).hom :=
    (congrArg (SheafOp.ofPart R χ) e₃).trans ((D.pair.ofPart_join h₂ h₃ q h o H).trans
      (congrArg (OpTo.map · _) (OpTo.tensor_congr e₂ e₁ H)))
  refine D.joined.comp_total_join h' o' (p := σ) hb ?_
  refine (D.joined.ofHom_comp_join h' o' σ (congrArg (SheafOp.ofPart R ω₁) e₄) e₅
    (OpTo.disjoint_map_tensor _ (E.disjoint_trd_fst ω₁ ω₂ ω₃).symm
      (E.disjoint_snd_fst ω₁ ω₂ ω₃).symm _).symm).trans
        ((OpTo.tensor_map_right (E.disjoint_trd_snd ω₁ ω₂ ω₃) (OpTo.disjoint_tensor_left _
          (E.disjoint_trd_fst ω₁ ω₂ ω₃) (E.disjoint_snd_fst ω₁ ω₂ ω₃)) _ _).symm.trans
            (congrArg (OpTo.map · _) hc.symm))

end Last

end SheafTriple

end SatakeTheory.MainEquivalence
