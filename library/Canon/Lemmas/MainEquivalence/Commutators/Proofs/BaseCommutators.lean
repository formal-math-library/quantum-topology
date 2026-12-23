import Canon.Lemmas.MainEquivalence.Commutators.Proofs.BaseJoins
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.UnitCommutators

/-!
# Commutators with a sheaf acted on by a base colour

A base colour acts on the colour of a sheaf.  It may as well act after a join with another colour.
So a map of colours that commutes with a sheaf commutes with the sheaf acted on by a base colour.

## Main definitions and results

* `SatakeTheory.MainEquivalence.BaseAction`: a sheaf acted on by a base colour.
* `SatakeTheory.MainEquivalence.BaseAction.nonempty_join`: **it may act before or after a join.**
* `SatakeTheory.MainEquivalence.IsCommutator.of_baseAction`: maps that commute with such sheaves.
-/

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement InfinityCat InfinityCat.Operators
  LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor FactorisationOperad
open CategoryTheory.Functor (BaseChange)
open CategoryTheory.Functor.LaxMonoidal CategoryTheory.Functor.OplaxMonoidal
open LanglandsTheory.RanTuples (Labels wholeObj)
open SatakeTheory.CoarseFunctor.SheafReading (sheafRelabel)
open FactorisationColour (whole)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {r s n : ℕ} {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {X : Over (Spec (CommRingCat.of k))}
  {W : Prestack k} {𝒴 : Type*} [Category* 𝒴] {P : 𝒴 ⥤ FactorisationOperad.{u + 1}} {𝒞 : ℕ → Type*}
  [∀ n, Category* (𝒞 n)] {O : ∀ n, 𝒞 n ⥤ FinPtd.{u + 1}} (R : SheafReading hm X W P O)
  {𝒳 : Type*} [Category* 𝒳] {Q : 𝒳 ⥤ FactorisationOperad.{u + 1}} {Φ : 𝒴 ⥤ 𝒳}
  {hΦ : KeepsOperations P Q Φ}
  {A A' : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r))}
  {V N : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))}
  {φ : Fin (r + 1) → Fin (n + 1)} {ψ : Fin (s + 1) → Fin (n + 1)}
  {h : AreJointlySurjective φ ψ}

/-- The sheaf `N` is the sheaf `V` acted on by a base colour. -/
structure BaseAction (V N : ColoursQCoh hm (spreadPrestack X W (Labels.{u} s))) where
  /-- The base colour. -/
  base : 𝒴
  /-- The base colour beside the colour of `V`. -/
  tuple : 𝒴
  /-- Its first colour. -/
  fst : tuple ⟶ base
  /-- Its second colour. -/
  snd : tuple ⟶ (R.colour s).obj V
  /-- The action. -/
  act : tuple ⟶ (R.colour s).obj N
  isStronglyCocartesian_fst :
    P.IsStronglyCocartesian (positionMap (baseBeside s s) (0 : Fin 2)) fst
  isStronglyCocartesian_snd :
    P.IsStronglyCocartesian (positionMap (baseBeside s s) (1 : Fin 2)) snd
  isStronglyCocartesian_act : P.IsStronglyCocartesian (actBase (s := s) id) act

variable {R}

namespace BaseAction

variable (D : BaseAction R V N)

/-- The action before and after a join. -/
structure Join (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r)))
    (h : AreJointlySurjective φ ψ) where
  /-- The base colour and the two colours. -/
  tuple : 𝒴
  /-- The base colour. -/
  base : tuple ⟶ D.base
  /-- The first colour. -/
  fst : tuple ⟶ (R.colour r).obj A
  /-- The second colour. -/
  snd : tuple ⟶ (R.colour s).obj V
  isStronglyCocartesian_base :
    P.IsStronglyCocartesian (positionMap (baseBesidePair r s) (0 : Fin 3)) base
  isStronglyCocartesian_fst :
    P.IsStronglyCocartesian (positionMap (baseBesidePair r s) (1 : Fin 3)) fst
  isStronglyCocartesian_snd :
    P.IsStronglyCocartesian (positionMap (baseBesidePair r s) (2 : Fin 3)) snd
  /-- The two colours without the base colour. -/
  pair : SheafPair R A V
  /-- The map to them. -/
  select : tuple ⟶ pair.tuple
  isHomLift_select : P.IsHomLift (keepPair φ ψ).1 select
  select_fst : select ≫ pair.fst = fst
  select_snd : select ≫ pair.snd = snd
  /-- The map to the base colour and the second colour. -/
  second : tuple ⟶ D.tuple
  isHomLift_second : P.IsHomLift (keepSecond φ ψ).1 second
  second_fst : second ≫ D.fst = base
  second_snd : second ≫ D.snd = snd
  /-- The two colours after the action. -/
  acted : SheafPair R A N
  /-- The action. -/
  act : tuple ⟶ acted.tuple
  isStronglyCocartesian_act : P.IsStronglyCocartesian (actSecond φ ψ).1 act
  act_fst : act ≫ acted.fst = fst
  act_snd : act ≫ acted.snd = second ≫ D.act
  /-- The base colour beside the join. -/
  joined : 𝒴
  /-- The base colour. -/
  joinedBase : joined ⟶ D.base
  /-- The join. -/
  joinedSheaf : joined ⟶ (R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)
  isStronglyCocartesian_joinedBase :
    P.IsStronglyCocartesian (positionMap (baseBeside s n) (0 : Fin 2)) joinedBase
  isStronglyCocartesian_joinedSheaf :
    P.IsStronglyCocartesian (positionMap (baseBeside s n) (1 : Fin 2)) joinedSheaf
  /-- The map to them, for each order. -/
  arrow (o : Equiv.Perm (Fin 2)) : tuple ⟶ joined
  isHomLift_arrow (o : Equiv.Perm (Fin 2)) : P.IsHomLift (joinBesideBase h o).1 (arrow o)
  arrow_base (o : Equiv.Perm (Fin 2)) : arrow o ≫ joinedBase = base
  arrow_sheaf (o : Equiv.Perm (Fin 2)) : arrow o ≫ joinedSheaf = select ≫ (pair.join h o).total
  /-- The action on the join. -/
  final : joined ⟶ (R.colour n).obj ((sheafRelabel ψ).obj N ⊗ (sheafRelabel φ).obj A)
  isStronglyCocartesian_final : P.IsStronglyCocartesian (actBase ψ) final
  arrow_final (o : Equiv.Perm (Fin 2)) : arrow o ≫ final = act ≫ (acted.join h o).total

/-- **The base colour may act before or after the join.** -/
theorem nonempty_join (hP : HasTuples P) (A : ColoursQCoh hm (spreadPrestack X W (Labels.{u} r)))
    (h : AreJointlySurjective φ ψ) : Nonempty (D.Join A h) := by
  have hB : P.obj D.base = single (whole s false) :=
    have := D.isStronglyCocartesian_fst
    IsHomLift.codomain_eq P (positionMap (baseBeside s s) (0 : Fin 2)) D.fst
  obtain ⟨T, π, hT, hπ⟩ := hP.exists_tuple (baseBesidePair r s) (fun b : Fin 3 => match b with
    | 0 => D.base
    | 1 => (R.colour r).obj A
    | 2 => (R.colour s).obj V) fun b : Fin 3 => match b with
      | 0 => hB
      | 1 => ((R.point r).obj A).obj_total
      | 2 => ((R.point s).obj V).obj_total
  let base : T ⟶ D.base := π (0 : Fin 3)
  let fst : T ⟶ (R.colour r).obj A := π (1 : Fin 3)
  let snd : T ⟶ (R.colour s).obj V := π (2 : Fin 3)
  have h₀ : P.IsStronglyCocartesian (positionMap (baseBesidePair r s) (0 : Fin 3)) base := hπ _
  have h₁ : P.IsStronglyCocartesian (positionMap (baseBesidePair r s) (1 : Fin 3)) fst := hπ _
  have h₂ : P.IsStronglyCocartesian (positionMap (baseBesidePair r s) (2 : Fin 3)) snd := hπ _
  obtain ⟨F⟩ := SheafPair.nonempty R hP A V
  obtain ⟨f, hf, hf₁, hf₂⟩ := exists_hom_couple (keepPair φ ψ).1 hP F.isStronglyCocartesian_fst
    F.isStronglyCocartesian_snd (a := fst) (v := snd) ((keepPair_spec φ ψ).1.symm ▸ h₁)
    ((keepPair_spec φ ψ).2.symm ▸ h₂)
  obtain ⟨d, hd, hd₁, hd₂⟩ := exists_hom_couple (keepSecond φ ψ).1 hP D.isStronglyCocartesian_fst
    D.isStronglyCocartesian_snd (a := base) (v := snd) ((keepSecond_spec φ ψ).1.symm ▸ h₀)
    ((keepSecond_spec φ ψ).2.symm ▸ h₂)
  obtain ⟨E⟩ := SheafPair.nonempty R hP A N
  obtain ⟨e, he, he₁, he₂⟩ := exists_hom_couple (actSecond φ ψ).1 hP E.isStronglyCocartesian_fst
    E.isStronglyCocartesian_snd (a := fst) (v := d ≫ D.act) ((actSecond_spec φ ψ).1.symm ▸ h₁)
    (isStronglyCocartesian_comp hd D.isStronglyCocartesian_act (actSecond_spec φ ψ).2)
  obtain ⟨G, γ, hG, hγ⟩ := hP.exists_tuple (baseBeside s n) (fun b : Fin 2 => match b with
    | 0 => D.base
    | 1 => (R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A))
    fun b : Fin 2 => match b with
      | 0 => hB
      | 1 => ((R.point n).obj _).obj_total
  let γ₀ : G ⟶ D.base := γ (0 : Fin 2)
  let γ₁ : G ⟶ (R.colour n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) := γ (1 : Fin 2)
  have hγ₀ : P.IsStronglyCocartesian (positionMap (baseBeside s n) (0 : Fin 2)) γ₀ := hγ _
  have hγ₁ : P.IsStronglyCocartesian (positionMap (baseBeside s n) (1 : Fin 2)) γ₁ := hγ _
  choose σ hσ hσ₀ hσ₁ using fun o => exists_hom_couple (joinBesideBase h o).1 hP hγ₀ hγ₁ (a := base)
    (v := f ≫ (F.join h o).total) ((joinBesideBase_spec h o).1.symm ▸ h₀)
    (isStronglyCocartesian_comp hf (F.isStronglyCocartesian_join h o) (joinBesideBase_spec h o).2)
  obtain ⟨c, hc, ec⟩ := exists_fac (hσ (Equiv.refl _)) (isHomLift_comp he.toIsHomLift
    (E.isStronglyCocartesian_join h (Equiv.refl _)).toIsHomLift rfl)
    (joinBesideBase_actBase h (Equiv.refl _)).symm
  have hc' : P.IsStronglyCocartesian (actBase ψ) c :=
    isStronglyCocartesian_of_fac (hσ (Equiv.refl _)) hc
      (ec ▸ isStronglyCocartesian_comp he (E.isStronglyCocartesian_join h (Equiv.refl _)) rfl)
      (joinBesideBase_actBase h (Equiv.refl _)).symm
  let x : BaseChange (CommonLabels.forget (Fin (n + 1))) P := ⟨besidePairLabels φ ψ, T, hT⟩
  let y : BaseChange (CommonLabels.forget (Fin (n + 1))) P := ⟨baseBesideLabels ψ id, G, hG⟩
  let z : BaseChange (CommonLabels.forget (Fin (n + 1))) P :=
    ⟨(baseBesideLabels ψ id).part (0 : Fin 2), D.base, hB⟩
  let σ' (o) : x ⟶ y := ⟨joinBesideBase h o, σ o, (hσ o).toIsHomLift⟩
  let γ₀' : y ⟶ z := ⟨(baseBesideLabels ψ id).toPart (0 : Fin 2), γ₀, hγ₀.toIsHomLift⟩
  let γ₁' : y ⟶ (R.point n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A) :=
    ⟨(baseBesideLabels ψ id).toPart (1 : Fin 2), γ₁, hγ₁.toIsHomLift⟩
  let c' : y ⟶ (R.point n).obj ((sheafRelabel ψ).obj N ⊗ (sheafRelabel φ).obj A) :=
    ⟨besideAct (χ := id) (ψ' := ψ) fun _ => rfl, c, hc⟩
  let f' : x ⟶ F.labelled φ ψ := ⟨keepPair φ ψ, f, hf.toIsHomLift⟩
  let e' : x ⟶ E.labelled φ ψ := ⟨actSecond φ ψ, e, he.toIsHomLift⟩
  have hπ : IsOperatorTuple (O n) (a := (R.read n).obj y) (n := 2) (x := fun i => match i with
      | 0 => (R.read n).obj z
      | 1 => (R.read n).obj ((R.point n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A)))
      (fun i => match i with
        | 0 => (R.read n).map γ₀'
        | 1 => (R.read n).map γ₁') := fun i => match i with
          | 0 => R.isStronglyCocartesian_read (f := γ₀') hγ₀
          | 1 => R.isStronglyCocartesian_read (f := γ₁') hγ₁
  have key (o o') : (R.read n).map (σ' o) = (R.read n).map (σ' o') := by
    refine hπ.hom_ext (R.isOperatorCategory n) (Functor.congr_obj (R.read_comp n) y)
      fun i => match i with
        | 0 => ?_
        | 1 => ?_
    · refine ((R.read n).map_comp _ _).symm.trans ((congrArg (R.read n).map ?_).trans
        ((R.read n).map_comp _ _))
      exact BaseChange.Hom.ext (Subtype.ext ((joinBesideBase_spec h o).1.trans
        (joinBesideBase_spec h o').1.symm)) ((hσ₀ o).trans (hσ₀ o').symm)
    · refine ((R.read n).map_comp _ _).symm.trans (Eq.trans ?_ ((R.read n).map_comp _ _))
      have e₁ (o) : σ' o ≫ γ₁' = f' ≫ F.join h o := BaseChange.Hom.ext (Subtype.ext
        ((joinBesideBase_spec h o).2.trans
          (congrArg (fun g => (keepPair φ ψ).1 ≫ g.1) (F.base_join h o).symm))) (hσ₁ o)
      refine (cancel_mono (eqToHom (R.read_point _))).1 (?_ : SheafOp.ofHom R (σ' o ≫ γ₁') =
        SheafOp.ofHom R (σ' o' ≫ γ₁'))
      rw [e₁, e₁, SheafOp.ofHom_comp, SheafOp.ofHom_comp, F.ofHom_join, F.ofHom_join]
  refine ⟨⟨T, base, fst, snd, h₀, h₁, h₂, F, f, hf.toIsHomLift, hf₁, hf₂, d, hd.toIsHomLift,
    hd₁, hd₂, E, e, he, he₁, he₂, G, γ₀, γ₁, hγ₀, hγ₁, σ, fun o => (hσ o).toIsHomLift, hσ₀, hσ₁, c,
    hc', fun o => ?_⟩⟩
  have e₂ (o) : (σ' o ≫ c').base = (e' ≫ E.join h o).base := Subtype.ext
    ((joinBesideBase_actBase h o).trans
      (congrArg (fun g => (actSecond φ ψ).1 ≫ g.1) (E.base_join h o).symm))
  have e₃ : σ' (Equiv.refl _) ≫ c' = e' ≫ E.join h (Equiv.refl _) := BaseChange.Hom.ext (e₂ _) ec
  refine congrArg BaseChange.Hom.total (SheafOp.hom_ext R (f := σ' o ≫ c')
    (g := e' ≫ E.join h o) (e₂ o) ?_)
  rw [SheafOp.ofHom_comp, key o (Equiv.refl _), ← SheafOp.ofHom_comp, e₃, SheafOp.ofHom_comp,
    SheafOp.ofHom_comp, E.ofHom_join, E.ofHom_join]

variable {D}

namespace Join

variable (hΦ) in
/-- The image of the action on the join. -/
@[simps]
def image (J : D.Join A h) : MemberJoin Q (actBase.{u + 1} ψ) (1 : Fin 2) (fun _ _ => Φ.obj D.base)
    ((colourImage R hΦ n).obj ((sheafRelabel ψ).obj V ⊗ (sheafRelabel φ).obj A))
    ((colourImage R hΦ n).obj ((sheafRelabel ψ).obj N ⊗ (sheafRelabel φ).obj A)) where
  tuple := Φ.obj J.joined
  member := Φ.map J.joinedSheaf
  isStronglyCocartesian_member := hΦ.keepsAt _ _ _ J.isStronglyCocartesian_joinedSheaf
  others _ _ := Φ.map J.joinedBase
  isStronglyCocartesian_others (b : Fin 2) h := match b, h with
    | 0, _ => hΦ.keepsAt _ _ _ J.isStronglyCocartesian_joinedBase
    | 1, h => absurd rfl h
  arrow := Φ.map J.final
  isStronglyCocartesian_arrow := hΦ.keepsAt _ _ _ J.isStronglyCocartesian_final

variable (hΦ) in
/-- A map of the base colour and two colours that comes from a map of the first colour. -/
def IsMap (J : D.Join A h) (J' : D.Join A' h)
    (κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A')
    (τ : Φ.obj J.tuple ⟶ Φ.obj J'.tuple) : Prop :=
  Q.IsHomLift (𝟙 (baseBesidePair.{u + 1} r s)) τ ∧ τ ≫ Φ.map J'.base = Φ.map J.base ∧
    τ ≫ Φ.map J'.fst = Φ.map J.fst ≫ κ.1 ∧ τ ≫ Φ.map J'.snd = Φ.map J.snd

/-- There is such a map. -/
theorem exists_isMap (hQ : HasTuples Q) (J : D.Join A h) (J' : D.Join A' h)
    (κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A') :
    ∃ τ, IsMap hΦ J J' κ τ := by
  have hJ {A} (J : D.Join A h) : Q.obj (Φ.obj J.tuple) = baseBesidePair r s :=
    have := J.isStronglyCocartesian_fst
    (Functor.congr_obj hΦ.comp_eq _).trans
      (IsHomLift.domain_eq P (positionMap (baseBesidePair r s) (1 : Fin 3)) J.fst)
  obtain ⟨τ, ⟨hτ, e⟩, -⟩ := hQ.hasMembers (𝟙 (baseBesidePair r s)) (hJ J) (hJ J')
    (E := fun a : Fin 3 => match a with
      | 0 => Φ.obj D.base
      | 1 => Φ.obj ((R.colour r).obj A')
      | 2 => Φ.obj ((R.colour s).obj V))
    (fun a : Fin 3 => match a with
      | 0 => Φ.map J'.base
      | 1 => Φ.map J'.fst
      | 2 => Φ.map J'.snd)
    (fun a : Fin 3 => match a with
      | 0 => hΦ.keepsAt _ _ _ J'.isStronglyCocartesian_base
      | 1 => hΦ.keepsAt _ _ _ J'.isStronglyCocartesian_fst
      | 2 => hΦ.keepsAt _ _ _ J'.isStronglyCocartesian_snd)
    (fun a : Fin 3 => match a with
      | 0 => Φ.map J.base
      | 1 => Φ.map J.fst ≫ κ.1
      | 2 => Φ.map J.snd)
    (fun a : Fin 3 => match a with
      | 0 => isHomLift_congr (hΦ.isHomLift J.isStronglyCocartesian_base.toIsHomLift)
          (Category.id_comp _).symm
      | 1 => isHomLift_comp (hΦ.isHomLift J.isStronglyCocartesian_fst.toIsHomLift) κ.2
          ((Category.id_comp _).trans (Category.comp_id _).symm)
      | 2 => isHomLift_congr (hΦ.isHomLift J.isStronglyCocartesian_snd.toIsHomLift)
          (Category.id_comp _).symm)
  exact ⟨τ, hτ, e (0 : Fin 3), e (1 : Fin 3), e (2 : Fin 3)⟩

/-- A map of joins that comes from the first colour does so after the action. -/
theorem isMap_acted (hQ : HasTuples Q) {J : D.Join A h} {J' : D.Join A' h}
    {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    {τ : Φ.obj J.tuple ⟶ Φ.obj J'.tuple} (hτ : IsMap hΦ J J' κ τ) {o : Equiv.Perm (Fin 2)} {f m}
    (hf : (J.pair.image hΦ h o).IsMap (J'.pair.image hΦ h o) κ f)
    (hm : (J.image hΦ).IsMap (J'.image hΦ) f m) :
    (J.acted.image hΦ h o).IsMap (J'.acted.image hΦ h o) κ m := by
  obtain ⟨hτ, h₀, h₁, h₂⟩ := hτ
  refine MemberJoin.isMap_of_comp hQ (σ := Φ.map J.act) (σ' := Φ.map J'.act)
    (hΦ.isHomLift J'.isStronglyCocartesian_act.toIsHomLift) hτ
    (SheafTriple.map_comp_map_comp J.act_fst J'.act_fst h₁.symm)
    (fun _ _ => SheafTriple.map_comp_map J.act_snd J'.act_snd ?_)
    (hΦ.keepsAt _ _ _ J.isStronglyCocartesian_act)
    (SheafTriple.map_comp_map_comp' (J.arrow_final o).symm (J'.arrow_final o).symm
      (hm.comp_arrow hQ (σ := Φ.map (J.arrow o)) (σ' := Φ.map (J'.arrow o))
        (hΦ.isHomLift (J'.isHomLift_arrow o)) hτ
        (SheafTriple.map_comp_map_comp' (J.arrow_sheaf o) (J'.arrow_sheaf o)
          (hf.comp_arrow hQ (σ := Φ.map J.select) (σ' := Φ.map J'.select)
            (hΦ.isHomLift J'.isHomLift_select) hτ
            (SheafTriple.map_comp_map_comp J.select_fst J'.select_fst h₁.symm)
            (fun _ _ => SheafTriple.map_comp_map J.select_snd J'.select_snd h₂.symm)
            (hΦ.isHomLift J.isHomLift_select)))
        (fun _ _ => SheafTriple.map_comp_map (J.arrow_base o) (J'.arrow_base o) h₀.symm)
        (hΦ.isHomLift (J.isHomLift_arrow o))))
  have e : Φ.map J.second = τ ≫ Φ.map J'.second :=
    hom_ext_couple (keepSecond φ ψ).1 hQ (hΦ.keepsAt _ _ _ D.isStronglyCocartesian_fst)
      (hΦ.keepsAt _ _ _ D.isStronglyCocartesian_snd) (hΦ.isHomLift J.isHomLift_second)
      (isHomLift_comp hτ (hΦ.isHomLift J'.isHomLift_second) (Category.id_comp _).symm)
      ((SheafTriple.map_comp_map J.second_fst J'.second_fst h₀.symm).trans
        (Category.assoc _ _ _).symm)
      ((SheafTriple.map_comp_map J.second_snd J'.second_snd h₂.symm).trans
        (Category.assoc _ _ _).symm)
  rw [Φ.map_comp, Φ.map_comp, e, Category.assoc]

end Join

/-- **Maps that commute with a sheaf** commute with it acted on by a base colour. -/
theorem _root_.SatakeTheory.MainEquivalence.IsCommutator.of_baseAction
    [∀ n, Preadditive (Q.Fiber (wholeObj.{u} n))]
    [∀ n, Preadditive (ColoursQCoh hm (spreadPrestack X W (Labels.{u} n)))]
    [∀ n, (colourImage R hΦ n).Additive] (hP : HasTuples P) (hQ : HasTuples Q)
    (D : BaseAction R V N) {κ : (colourImage R hΦ r).obj A ⟶ (colourImage R hΦ r).obj A'}
    (hV : IsCommutator hΦ V h κ 0) : IsCommutator hΦ N h κ 0 := by
  obtain ⟨J⟩ := D.nonempty_join hP A h
  obtain ⟨J'⟩ := D.nonempty_join hP A' h
  obtain ⟨f, g, hf, hg, e⟩ := hV.exists_isMap hP J.pair J'.pair
  rw [Functor.map_zero] at e
  obtain rfl : f = g := sub_eq_zero.1 e.symm
  obtain ⟨τ, hτ⟩ := Join.exists_isMap hQ J J' κ
  obtain ⟨m, hm, -⟩ := MemberJoin.existsUnique_isMap hQ (J.image hΦ) (J'.image hΦ) f
  exact ⟨J.acted, J'.acted, m, m, Join.isMap_acted hQ hτ hf hm, Join.isMap_acted hQ hτ hg hm,
    (Functor.map_zero _ _ _).trans (sub_self _).symm⟩

end BaseAction

end SatakeTheory.MainEquivalence
