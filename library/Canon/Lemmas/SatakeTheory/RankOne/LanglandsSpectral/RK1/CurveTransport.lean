import Canon.Lemmas.LanglandsSpectral.RK1.PullbackPoints
import Canon.Lemmas.LanglandsStatement.RankOne.JacobianTransport.FormalTransport
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ConnectionTorsors

/-!
# The transport of a formal section along a map of a curve

Let `E` be a torsor on `A × V` with an addition and a formal section and `P` its inverse image
along `f × V`, for a curve `X` with a map `f : X ⟶ A`, with a connection along `X` that is the
transport of the formal section to first order.  Then at every point of `V` the transport of the
connection is that of the formal section, as transports extending connections are unique.

See more: Laumon, *Transformation de Fourier généralisée*, §2.

## Main definitions

* `LanglandsSpectral.IsCurveConnection`: the connection is the transport to first order.
* `LanglandsSpectral.pointToTorsor`: the bundle at a point of `V`, to `E`.

## Main results

* `LanglandsSpectral.IsCurveConnection.transport_comp`: the transports agree.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open DerivedGeometry DeRhamCrystal SatakeTheory.RankOne.DeRhamCrystal
  SatakeTheory.RankOne.LanglandsStatement
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open AlgebraicGeometry.SchemeTorsor (pointAlong pointAlong_proj pointAlong_mapOver)
open AlgebraicGeometry.Scheme.diagonalNeighbourhood (firstOver firstFst firstSnd)
open scoped MonObj

namespace SatakeTheory.RankOne.LanglandsSpectral

open SatakeTheory.RankOne _root_.LanglandsSpectral

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {A V X : Over (Spec (CommRingCat.of k))}

/-- Points close with constant parameter go to points close in the first factor. -/
theorem isCloseFst_comp_whisker {W : Over (Spec (CommRingCat.of k))} (f : X ⟶ A) (h : W ⟶ V)
    {T : Type u} [CommRing T] [Algebra k T]
    {a b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ W}
    (hab : IsClose (a ≫ fst X W) (b ≫ fst X W) ∧ a ≫ snd X W = b ≫ snd X W) :
    IsCloseFst T (a ≫ X ◁ h ≫ f ▷ V) (b ≫ X ◁ h ≫ f ▷ V) := by
  refine ⟨?_, ?_⟩
  · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc]
    simpa only [Category.assoc] using hab.1.comp_right f
  · simp only [Category.assoc, whiskerRight_snd, whiskerLeft_snd]
    rw [reassoc_of% hab.2]

variable [GrpObj A] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
  {E : SchemeTorsor (multiplicativeGroup k) (A ⊗ V)} {e₀ : V ⟶ E.tot} {Φ : E.Addition e₀}
  {f : X ⟶ A} {P : SchemeTorsor (multiplicativeGroup k) (X ⊗ V)}

/-- The connection `c` is the transport of the formal section to first order along `f`. -/
def IsCurveConnection (S : Φ.FormalSection) (m : SchemeTorsor.MapOver (f ▷ V) P E)
    (c : P.ConnectionAlongFst) : Prop :=
  ∀ {T : Type u} [CommRing T] [Algebra k T]
    (z : (Spec (.of T)).asOver (Spec (.of k)) ⟶ firstOver X ⊗ V) (p)
    (hp : p ≫ P.proj = z ≫ firstSnd X ▷ V)
    (h : IsCloseFst T ((p ≫ m.hom) ≫ E.proj) (z ≫ firstFst X ▷ V ≫ f ▷ V)),
    pointAlong c.iso z p hp ≫ m.hom =
      S.transportPoint (p ≫ m.hom) (z ≫ firstFst X ▷ V ≫ f ▷ V) h

variable (m : SchemeTorsor.MapOver (f ▷ V) P E) {c : P.ConnectionAlongFst}

/-- The bundle at a point, to the torsor on `A × V`. -/
abbrev pointToTorsor (a : SchemePoint V) :
    SchemeTorsor.MapOver (X ◁ pointMap a ≫ f ▷ V) (P.pullback (X ◁ pointMap a)) E :=
  (pullbackPointToFamily P a).compOver m rfl

omit [GrpObj A] in
/-- The maps of bundles at points go to the identity of the torsor on `A × V`. -/
theorem pullbackPointBunHom_pointToTorsor {a b : SchemePoint V} (φ : a ⟶ b) :
    (pullbackPointBunHom P c φ).torsor.hom ≫ (pointToTorsor m a).hom = (pointToTorsor m b).hom :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ m.hom) (pullbackPointBunHom_hom P c φ))

omit [GrpObj A] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Points close with constant parameter over a point of `V`, in the torsor on `A × V`. -/
theorem isCloseFst_pointToTorsor (a : SchemePoint V) {T : Type u} [CommRing T] [Algebra k T]
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback (X ◁ pointMap a)).tot}
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters a.1}
    (h : IsParameterClose T (p ≫ (P.pullback (X ◁ pointMap a)).proj) b) :
    IsCloseFst T ((p ≫ (pointToTorsor m a).hom) ≫ E.proj) (b ≫ X ◁ pointMap a ≫ f ▷ V) := by
  refine (congrArg (IsCloseFst T · _) ?_).mpr (isCloseFst_comp_whisker f (pointMap a) h)
  exact (Category.assoc _ _ _).trans
    ((congrArg (p ≫ ·) (pointToTorsor m a).isPullback.w).trans (Category.assoc _ _ _).symm)

variable [IsCommMonObj A] [IsAbelianVariety A] [IsAlgClosed k] (S : Φ.FormalSection)
  (he₀ : e₀ ≫ E.proj = lift 1 (𝟙 V))

/-- The transport of the formal section, pulled back to the bundle at a point. -/
def pullPointTransport (a : SchemePoint V) :
    Transport (P.pullback (X ◁ pointMap a)).proj (fun T _ _ a b => IsParameterClose T a b) where
  map p b h := (pointToTorsor m a).isPullback.lift
    ((S.transport he₀).map _ _ (isCloseFst_pointToTorsor m a h)) b
    ((S.transport he₀).map_proj _ _ _)
  map_proj p b h := IsPullback.lift_snd _ _ _ _
  comp_map φ p b h h' := by
    apply (pointToTorsor m a).isPullback.hom_ext
    · rw [Category.assoc, IsPullback.lift_fst, IsPullback.lift_fst,
        (S.transport he₀).comp_map φ _ _ _ (by
          have := isCloseFst_pointToTorsor m a h'
          simpa only [Category.assoc] using this)]
      exact (S.transport he₀).map_congr (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm
    · simp
  map_self p h := by
    apply (pointToTorsor m a).isPullback.hom_ext
    · rw [IsPullback.lift_fst]
      refine ((S.transport he₀).map_congr rfl ?_ (h' := .refl _)).trans
        ((S.transport he₀).map_self _ _)
      exact (Category.assoc _ _ _).trans
        ((congrArg (p ≫ ·) (pointToTorsor m a).isPullback.w.symm).trans (Category.assoc _ _ _).symm)
    · simp
  map_map p b b' h h' h'' := by
    apply (pointToTorsor m a).isPullback.hom_ext
    · refine (IsPullback.lift_fst _ _ _ _).trans (Eq.trans ?_ (IsPullback.lift_fst _ _ _ _).symm)
      refine ((S.transport he₀).map_congr (IsPullback.lift_fst _ _ _ _) rfl (h' := ?_)).trans
        ((S.transport he₀).map_map _ _ _ _ _ _)
      rw [(S.transport he₀).map_proj]
      exact (isCloseFst_pointToTorsor m a h).symm.trans (isCloseFst_pointToTorsor m a h'')
    · simp

variable {m S} [CharZero k]

include he₀ in
/-- **The transport of the connection at a point of `V` is that of the formal section.** -/
theorem IsCurveConnection.transport_comp (hc : IsCurveConnection S m c) (a : SchemePoint V)
    {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (P.pullback (X ◁ pointMap a)).tot)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters a.1)
    (h : IsParameterClose T (p ≫ (P.pullback (X ◁ pointMap a)).proj) b) (h') :
    (connectionTransport (pullbackPoint P c a)).map p b h ≫ (pointToTorsor m a).hom =
      (S.transport he₀).map (p ≫ (pointToTorsor m a).hom) (b ≫ X ◁ pointMap a ≫ f ▷ V) h' := by
  have := isAffineHom_group (k := k) (H := LaurentPolynomial k)
  have hext : (pullPointTransport m S he₀ a).ExtendsConnection
      (pullbackPointConnection P c a) := fun {T} _ _ z q hq h₀ => by
    apply (pointToTorsor m a).isPullback.hom_ext
    · refine (IsPullback.lift_fst _ _ _ _).trans ?_
      have e : (z ≫ firstFst X ▷ parameters a.1) ≫ X ◁ pointMap a ≫ f ▷ V =
          (z ≫ firstOver X ◁ pointMap a) ≫ firstFst X ▷ V ≫ f ▷ V := by
        simp only [Category.assoc]
        rw [whisker_exchange_assoc]
      have hq' : (q ≫ (pullbackPointToFamily P a).hom) ≫ P.proj =
          (z ≫ firstOver X ◁ pointMap a) ≫ firstSnd X ▷ V := by
        rw [Category.assoc, (pullbackPointToFamily P a).isPullback.w, reassoc_of% hq,
          Category.assoc, whisker_exchange]
      have hz : IsCloseFst T (((q ≫ (pullbackPointToFamily P a).hom) ≫ m.hom) ≫ E.proj)
          ((z ≫ firstOver X ◁ pointMap a) ≫ firstFst X ▷ V ≫ f ▷ V) := by
        rw [← e]
        exact (congrArg (IsCloseFst T · _) (by
          simp only [pointToTorsor, SchemeTorsor.MapOver.compOver, Category.assoc])).mp
            (isCloseFst_pointToTorsor m a h₀)
      refine ((S.transport he₀).map_congr (Category.assoc _ _ _).symm e (h' := hz)).trans ?_
      refine (hc _ _ hq' hz).symm.trans ?_
      refine ((congrArg (· ≫ m.hom) (pointAlong_mapOver c.iso (pullbackPointToFamily P a)
        (pullbackPointToFamily_commutes P c a) z q hq)).symm.trans ?_)
      exact Category.assoc _ _ _
    · exact (IsPullback.lift_snd _ _ _ _).trans (pointAlong_proj _ z q hq).symm
  rw [Transport.eq_of_extendsConnection
    (extendsConnection_connectionTransport (pullbackPoint P c a)) hext]
  exact IsPullback.lift_fst _ _ _ _

end SatakeTheory.RankOne.LanglandsSpectral

end
