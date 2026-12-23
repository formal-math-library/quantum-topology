import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.IsoTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ParameterTransport

/-!
# Transports of connections commute with the action and with maps

The transports with constant parameter that extend connections along a smooth curve in
characteristic zero are unique, commute with the action of the group and commute with the maps of
torsors over changes of parameters that commute with the connections.

## Main results

* `DeRhamCrystal.Transport.eq_of_extendsConnection`: uniqueness;
* `DeRhamCrystal.Transport.map_act_parameter`: equivariance;
* `DeRhamCrystal.Transport.map_mapOver_parameter`: naturality.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor (pointAlong pointAlong_proj pointAlong_congr pointAlong_act
  pointAlong_mapOver)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)

namespace SatakeTheory.RankOne.DeRhamCrystal

open SatakeTheory.RankOne _root_.DeRhamCrystal

variable {k : Type u} [CommRing k] {R R' : CommAlgCat.{u} k}
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  {P : SchemeTorsor G (X ⊗ parameters R)} {Q : SchemeTorsor G (X ⊗ parameters R')}

/-- A transport extends a connection along `X` if it agrees with it to first order. -/
def Transport.ExtendsConnection (τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b)
    (C : P.ConnectionAlongFst) : Prop :=
  ∀ {T : Type u} [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ parameters R) (p)
    (hp : p ≫ P.proj = c ≫ firstSnd X ▷ parameters R) (h),
    τ.map p (c ≫ firstFst X ▷ parameters R) h = pointAlong C.iso c p hp

variable [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom]
  {C : P.ConnectionAlongFst} {τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
  (hτ : τ.ExtendsConnection C)

include hτ in
/-- **At most one transport extends a connection.** -/
theorem Transport.eq_of_extendsConnection
    {τ' : Transport P.proj fun T _ _ a b => IsParameterClose T a b}
    (hτ' : τ'.ExtendsConnection C) : τ = τ' := by
  have := P.isAffineHom_proj
  have e := fun {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) b
      (h : IsParameterClose T (p ≫ P.proj) b) =>
    τ.map_comp_of_firstOrder_parameter τ' (𝟙 _) (Category.id_comp _)
      (fun c q hq k₁ k₂ => (τ'.map_congr (Category.comp_id q) rfl (h' := k₁)).trans
        ((hτ' c q hq k₁).trans ((hτ c q hq k₁).symm.trans (Category.comp_id _).symm)))
      p b h (by rwa [Category.comp_id])
  refine Transport.ext ?_
  funext T _ _ p b h
  exact ((τ'.map_congr (Category.comp_id p) rfl (h' := h)).symm.trans (e p b h)).trans
    (Category.comp_id _) |>.symm

include hτ in
/-- **The transport commutes with the action.** -/
theorem Transport.map_act_parameter {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot)
    (g : (Spec (.of T)).asOver (Spec (.of k)) ⟶ G) (b) (h : IsParameterClose T (p ≫ P.proj) b)
    (h') :
    τ.map (lift p g ≫ P.act) b h' = lift (τ.map p b h) g ≫ P.act := by
  have := P.isAffineHom_proj
  have hfst : IsAffineHom (fst P.tot G).left := by
    rw [Over.fst_left]
    exact MorphismProperty.of_isPullback (P := @IsAffineHom)
      (IsPullback.of_hasPullback P.tot.hom G.hom).flip inferInstance
  have : IsAffineHom (fst P.tot G ≫ P.proj).left := by
    rw [Over.comp_left]
    infer_instance
  have hfst' : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot ⊗ G) (b : _ ⟶ X ⊗ parameters R),
      IsParameterClose T (q ≫ fst P.tot G ≫ P.proj) b →
        IsParameterClose T ((q ≫ fst P.tot G) ≫ P.proj) b :=
    fun q b h => by rwa [Category.assoc]
  let σ : Transport (fst P.tot G ≫ P.proj) (fun T _ _ a b => IsParameterClose T a b) :=
  { map := fun q b h => lift (τ.map (q ≫ fst P.tot G) b (hfst' q b h)) (q ≫ snd P.tot G)
    map_proj := fun q b h => by rw [lift_fst_assoc, τ.map_proj]
    comp_map := fun φ q b h h' => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, τ.comp_map φ _ _ _ (by simpa using h')]
        exact τ.map_congr (Category.assoc _ _ _).symm rfl
      · simp
    map_self := fun q h => by
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst]
        exact (τ.map_congr rfl (Category.assoc _ _ _).symm (h' := .refl _)).trans (τ.map_self _ _)
      · simp
    map_map := fun q b b' h h' h'' => by
      apply CartesianMonoidalCategory.hom_ext
      · refine (lift_fst _ _).trans (Eq.trans ?_ (lift_fst _ _).symm)
        refine (τ.map_congr (lift_fst _ _) rfl (h' := ?_)).trans (τ.map_map _ _ _ _ _ _)
        simpa using h'
      · simp }
  have hσ : IsParameterClose T ((lift p g) ≫ fst P.tot G ≫ P.proj) b := by
    rwa [lift_fst_assoc]
  refine (σ.map_comp_of_firstOrder_parameter τ P.act P.act_proj (fun c q hq k₁ k₂ => ?_)
    (lift p g) b hσ h').trans ?_
  · have hq' : (q ≫ fst P.tot G) ≫ P.proj = c ≫ firstSnd X ▷ parameters R := by
      rw [Category.assoc, hq]
    have hqa : (lift (q ≫ fst P.tot G) (q ≫ snd P.tot G) ≫ P.act) ≫ P.proj =
        c ≫ firstSnd X ▷ parameters R := by
      rw [Category.assoc, P.act_proj, lift_fst_assoc, hq']
    have hsplit : q ≫ P.act = lift (q ≫ fst P.tot G) (q ≫ snd P.tot G) ≫ P.act := by
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    refine (τ.map_congr hsplit rfl (h' := hsplit ▸ k₂)).trans ((hτ c _ hqa _).trans ?_)
    refine (pointAlong_act C.iso c _ hq' _).trans ?_
    exact congrArg (fun z => lift z (q ≫ snd P.tot G) ≫ P.act)
      (hτ c _ hq' (hfst' q _ k₁)).symm
  · change lift (τ.map (lift p g ≫ fst P.tot G) b _) (lift p g ≫ snd P.tot G) ≫ P.act = _
    rw [τ.map_congr (lift_fst p g) rfl (h' := h), lift_snd]

section MapOver

variable {g : parameters R' ⟶ parameters R} (m : SchemeTorsor.MapOver (X ◁ g) Q P)

omit [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom] [IsSeparated X.hom] in
/-- Changes of parameters keep pairs close with constant parameter. -/
theorem IsParameterClose.map_mapOver {T : Type u} [CommRing T] [Algebra k T]
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot} {b} (h : IsParameterClose T (p ≫ Q.proj) b) :
    IsParameterClose T ((p ≫ m.hom) ≫ P.proj) (b ≫ X ◁ g) := by
  rw [Category.assoc, m.isPullback.w, ← Category.assoc]
  refine ⟨?_, ?_⟩
  · simpa using h.1
  · simp only [Category.assoc, whiskerLeft_snd]
    simpa using congrArg (· ≫ g) h.2

omit [Algebra ℚ k] [SmoothOfRelativeDimension 1 X.hom] [IsAffineHom G.hom] in
/-- The transport pulled back along a map of torsors. -/
def Transport.pullMapOver (τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b) :
    Transport Q.proj (fun T _ _ a b => IsParameterClose T a b) where
  map p b h := m.isPullback.lift (τ.map (p ≫ m.hom) (b ≫ X ◁ g) (h.map_mapOver m)) b
    (τ.map_proj _ _ _)
  map_proj p b h := IsPullback.lift_snd _ _ _ _
  comp_map φ p b h h' := by
    apply m.isPullback.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst,
        τ.comp_map φ _ _ _ (by
          have := h'.map_mapOver m
          simpa only [Category.assoc] using this)]
      exact τ.map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    · simp
  map_self p h := by
    apply m.isPullback.hom_ext
    · rw [IsPullback.lift_fst]
      refine (τ.map_congr rfl ?_ (h' := .refl _)).trans (τ.map_self _ _)
      rw [Category.assoc, Category.assoc, m.isPullback.w]
    · simp
  map_map p b b' h h' h'' := by
    apply m.isPullback.hom_ext
    · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.trans ?_ (IsPullback.lift_fst _ _ _ _).symm)
      refine (τ.map_congr (IsPullback.lift_fst _ _ _ _) rfl (h' := ?_)).trans
        (τ.map_map _ _ _ _ _ _)
      rw [τ.map_proj]
      exact (h.map_mapOver m).symm.trans (h''.map_mapOver m)
    · simp

variable {D : Q.ConnectionAlongFst}
  {σ : Transport Q.proj fun T _ _ a b => IsParameterClose T a b}

include hτ in
/-- **Maps over changes of parameters commuting with connections commute with the transports.** -/
theorem Transport.map_mapOver_parameter (hσ : σ.ExtendsConnection D)
    (hm : m.Commutes (firstOver X ◁ g) (whisker_exchange (firstSnd X) g)
      (whisker_exchange (firstFst X) g) D.iso C.iso)
    {T : Type u} [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Q.tot)
    (b) (h : IsParameterClose T (p ≫ Q.proj) b) (h') :
    τ.map (p ≫ m.hom) (b ≫ X ◁ g) h' = σ.map p b h ≫ m.hom := by
  have hσ' : (τ.pullMapOver m).ExtendsConnection D := fun {T} _ _ c q hq k => by
    apply m.isPullback.hom_ext
    · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.trans ?_
        (pointAlong_mapOver C.iso m hm c q hq).symm)
      have e : (c ≫ firstFst X ▷ parameters R') ≫ X ◁ g =
          (c ≫ firstOver X ◁ g) ≫ firstFst X ▷ parameters R := by
        rw [Category.assoc, Category.assoc, whisker_exchange]
      exact (τ.map_congr rfl e (h' := e ▸ k.map_mapOver m)).trans (hτ _ _ _ _)
    · exact (IsPullback.lift_snd _ _ _ _).trans (pointAlong_proj D.iso c q hq).symm
  rw [eq_of_extendsConnection hσ hσ']
  exact (IsPullback.lift_fst m.isPullback _ _ _).symm

end MapOver

end SatakeTheory.RankOne.DeRhamCrystal
