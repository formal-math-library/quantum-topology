import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.EvaluationPushforward
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.EvaluationFibres

/-!
# Local systems at one tuple of points

A local system on a curve has a value at each tuple of points: its restriction to their formal
neighbourhoods.  Pushforward along evaluation at all tuples restricts to pushforward along this map.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.atPoint`: the points of a product with a given second entry.
* `SatakeTheory.CoarseFunctor.exists_evaluateAt`: the value of local systems at one tuple.
* `SatakeTheory.CoarseFunctor.exists_couniversal_evaluateAt`: pushforward to one tuple.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite InfinityCat DerivedGeometry
  DerivedGeometry.Prestack SSet LanglandsStatement LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

section

variable {k : Type u} [CommRing k] (Y : Prestack k) {D : Prestack k} (x : point k ⟶ D)

/-- The points of a product whose second entry is a given one. -/
def atPoint : Y ⟶ prod Y D :=
  prod.lift (𝟙 Y) (toPoint Y ≫ x)

/-- They are the fibre of the product. -/
theorem isPullback_atPoint :
    IsPullback (Hom.points (atPoint Y x)) (Hom.points (toPoint Y)) (Hom.points (prod.snd Y D))
      (Hom.points x) := by
  refine IsPullback.of_right (h₁₂ := Hom.points (prod.fst Y D)) (v₁₃ := Y.proj) (h₂₂ := D.proj)
    ?_ (congrArg Hom.points (prod.lift_snd _ _)) (IsPullback.of_hasPullback _ _)
  have h₁ : Hom.points (atPoint Y x) ≫ Hom.points (prod.fst Y D) = 𝟙 _ :=
    congrArg Hom.points (prod.lift_fst _ _)
  have h₂ : IsIso (Hom.points x ≫ D.proj) :=
    (Hom.points_proj x).symm ▸ inferInstanceAs (IsIso (𝟙 _))
  rw [h₁]
  exact IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans
    ((Hom.points_proj (atPoint Y x ≫ prod.snd Y D)).symm.trans
      ((congrArg (fun f => Hom.points f ≫ D.proj) (prod.lift_snd _ _)).trans
        (Category.assoc _ _ _)))⟩

/-- A map of the first factors keeps the second entry. -/
theorem atPoint_map {S : Prestack k} (f : S ⟶ Y) :
    atPoint S x ≫ prod.map f (𝟙 D) = f ≫ atPoint Y x := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, prod.map_fst, atPoint, atPoint, prod.lift_fst,
      ← Category.assoc, prod.lift_fst, Category.id_comp, Category.comp_id]
  · rw [Category.assoc, Category.assoc, prod.map_snd, Category.comp_id, atPoint, atPoint,
      prod.lift_snd, prod.lift_snd, ← Category.assoc, comp_toPoint]

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k} {κ : Type u}
  {x : point k ⟶ tuplesDeRham X κ} {B₀ : Prestack k} {β : B₀ ⟶ spreadPrestack X B κ}
  {π : B₀ ⟶ point k}
  (hβ : IsPullback (Hom.points β) (Hom.points π) (Hom.points (spreadProj X B κ)) (Hom.points x))

include hβ

/-- **The value of local systems at one tuple of points.** -/
theorem exists_evaluateAt : ∃ ρ : localSystems X B ⟶ B₀,
    atPoint (localSystems X B) x ≫ restrictToTuple X B κ = ρ ≫ β ∧
      IsPullback (Hom.points ρ) (Hom.points (atPoint (localSystems X B) x)) (Hom.points β)
        (Hom.points (restrictToTuple X B κ)) := by
  have sq := isPullback_atPoint (localSystems X B) x
  have w : restrictToTuple X B κ ≫ spreadProj X B κ = prod.snd _ _ :=
    Tori.restrictToTuple_comp_spreadProj X B κ
  let r := atPoint (localSystems X B) x ≫ restrictToTuple X B κ
  have hr : Hom.points r ≫ Hom.points (spreadProj X B κ) =
      Hom.points (toPoint _) ≫ Hom.points x :=
    (congrArg Hom.points ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) w))).trans sq.w
  let ρ : localSystems X B ⟶ B₀ := ObjectProperty.homMk (Over.homMk (hβ.lift _ _ hr) (by
    refine ((congrArg (_ ≫ ·) (Hom.points_proj β)).symm.trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hβ.lift_fst _ _ hr)))).trans ?_
    exact Hom.points_proj r))
  have hρ : r = ρ ≫ β := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hβ.lift_fst _ _ hr).symm)
  refine ⟨ρ, hρ, (IsPullback.of_bot (v₂₁ := Hom.points π) (v₂₂ := Hom.points (spreadProj X B κ))
    (h₃₁ := Hom.points x) ?_ (congrArg Hom.points hρ) hβ).flip⟩
  have h₁ : Hom.points ρ ≫ Hom.points π = Hom.points (toPoint _) := hβ.lift_snd _ _ hr
  have h₂ : Hom.points (restrictToTuple X B κ) ≫ Hom.points (spreadProj X B κ) =
      Hom.points (prod.snd (localSystems X B) (tuplesDeRham X κ)) := congrArg Hom.points w
  exact (congrArg₂ (fun a b => IsPullback (Hom.points (atPoint (localSystems X B) x)) a b
    (Hom.points x)) h₁ h₂).mpr sq

variable [CharZero k] [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] [Finite κ]
  [Nonempty κ] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
  (hL : IsPerfectArtinStack (localSystems X B))

include hη hL

/-- **Pushforward of sheaves on local systems to one tuple of points.** -/
theorem exists_couniversal_evaluateAt {S : Prestack k} {f : S ⟶ localSystems X B}
    {M : qcohHo.obj (op (localSystems X B))} {N : qcohHo.obj (op S)}
    {u : (sheafPullback f).obj M ⟶ N}
    (hu : ∀ Z, Function.Bijective fun g : Z ⟶ M => (sheafPullback f).map g ≫ u) {s : S ⟶ B₀}
    (hs : s ≫ β = f ≫ atPoint _ x ≫ restrictToTuple X B κ)
    {V : qcohHo.obj (op (spreadPrestack X B κ))}
    {v : (sheafPullback (restrictToTuple X B κ)).obj V ⟶ (sheafPullback (forgetTuple X B κ)).obj M}
    (hv : ∀ Z, Function.Bijective fun g : Z ⟶ V =>
      (sheafPullback (restrictToTuple X B κ)).map g ≫ v) :
    ∃ v' : (sheafPullback s).obj ((sheafPullback β).obj V) ⟶ (sheafPullback f).obj M,
      Arrow.mk v' = Arrow.mk ((sheafPullback (f ≫ atPoint _ x)).map v) ∧
        ∀ Z, Function.Bijective fun g : Z ⟶ _ => (sheafPullback s).map g ≫ v' ≫ u := by
  have := quasicategory_dgAlgebra k
  obtain ⟨ρ, hρ, sq⟩ := exists_evaluateAt hβ
  have hβ' : SSet.leftFibrations (Hom.points β) := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) hβ.flip (by
      exact (isDiscreteLeftFibration_nerveElements _ _).leftFibrations_of_comp (Hom.points_proj x)
        (point k).property)
  have w : atPoint (localSystems X B) x ≫ forgetTuple X B κ = 𝟙 _ := prod.lift_fst _ _
  have e : (sheafPullback (atPoint (localSystems X B) x)).obj
      ((sheafPullback (forgetTuple X B κ)).obj M) = M :=
    Functor.congr_obj ((sheafPullback_comp _ _).symm.trans
      ((congrArg sheafPullback w).trans (sheafPullback_id _))) M
  obtain ⟨v₀, h₀, hv₀⟩ := exists_couniversal_of_isPullback
    (Tori.hasPerfectFibres_restrictToTuple X hη hL κ) hβ' sq hρ.symm hv e
  have hs' : s = f ≫ ρ := ObjectProperty.hom_ext _ (Over.OverMorphism.ext (hβ.hom_ext
    (congrArg Hom.points (hs.trans ((congrArg (f ≫ ·) hρ).trans (Category.assoc _ _ _).symm)))
    ((Category.comp_id _).symm.trans ((Hom.points_proj (s ≫ π)).trans
      ((Hom.points_proj ((f ≫ ρ) ≫ π)).symm.trans (Category.comp_id _))))))
  obtain ⟨v', h', hv'⟩ := exists_couniversal_comp
    ((congrArg sheafPullback hs').trans (sheafPullback_comp f ρ)) hv₀ hu
  exact ⟨v', h'.trans ((mk_map_congr (F := sheafPullback f) rfl h₀).trans
    (mk_map_congr (sheafPullback_comp f (atPoint _ x)).symm (f := v) rfl)), hv'⟩

end SatakeTheory.CoarseFunctor
