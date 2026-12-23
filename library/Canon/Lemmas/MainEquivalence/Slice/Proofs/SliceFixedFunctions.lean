import Canon.Lemmas.MainEquivalence.Separated.Proofs.FamilyGraph
import Canon.Lemmas.MainEquivalence.Slice.Proofs.FiniteFixedFunctions
import Canon.MainEquivalence.SliceFamily

/-!
# Functions on a slice that the multiplicative group does not change

A slice family of local systems maps to the stack of connections with poles, over its invariant
parameters.  Maps from it over `k⸨X⸩` extend over `k⟦X⟧` up to the multiplicative group.  So the
functions on the family that a general point of this group does not change are finite over the
charts of the stack.

## Main results

* `MainEquivalence.SliceFamily.extendsUpToAction`
* `SatakeTheory.MainEquivalence.hasFiniteFixedFunctions`
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat AlgebraicGeometry ClassicalLanglands
open DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral SatakeTheory.CoarseFunctor
open LanglandsStatement SatakeTheory.MainEquivalence
open scoped PowerSeries LaurentSeries

noncomputable section

namespace MainEquivalence

section

variable {k : Type u} [CommRing k] {L Y : Prestack k} {P : ClassicalPrestack k}
  (η : P.animatedPoints ⟶ L.obj)
  (hη : ∀ R : CommAlgCat.{u} k, HigherCat.IsWeakEquivalence
    (pullback.map P.pointsProjection (SSet.const (X := Δ[0]) (nerveEquiv.symm R)) L.obj.hom
      (SSet.const ((animatedAlgebras.ofAlgebraFunctor k).app _ (nerveEquiv.symm R)))
      η.left (𝟙 _) (animatedAlgebras.ofAlgebraFunctor k) (Over.w η).symm
      ((SSet.const_comp _ _).trans (Category.id_comp _).symm)))

include hη in
/-- **Points over `B` that come from classical points over a larger algebra come from classical
points over `B`.** -/
theorem exists_classical_factor {i : L ⟶ Y} {B : CommAlgCat.{u} k} {y : Y.points _⦋0⦌}
    (hy : Y.proj.app _ y = discreteVertex B) {ρ : P.obj} {φ : B ⟶ P.p.obj ρ} (hi : FactorsOver φ i)
    (d : Edge y (imagePoint (η ≫ i.hom) ρ))
    (hd : DiscretePoint.hom (x := ⟨y, B, hy⟩) (y := discreteImage (η ≫ i.hom) ρ) d = φ) :
    ∃ (τ : P.obj) (θ : Edge y (imagePoint (η ≫ i.hom) τ)) (n : τ ⟶ ρ),
      IsIso (DiscretePoint.hom (x := ⟨y, B, hy⟩) (y := discreteImage (η ≫ i.hom) τ) θ) ∧
        homotopyHom θ ≫ homotopyHom (imageEdge (η ≫ i.hom) n) = homotopyHom d := by
  have := animatedAlgebras.quasicategory k
  have hq : Quasicategory L.points := quasicategory_of_leftFibrations L.property
  have : Quasicategory L.obj.left := hq
  have := quasicategory_of_leftFibrations Y.property
  obtain ⟨d', hd', hdd'⟩ := DiscretePoint.exists_edge_over_homMk Y.property (x := ⟨y, B, hy⟩)
    (y := discreteImage (η ≫ i.hom) ρ) d
  rw [hd] at hd'
  obtain ⟨l, w, v, hw, hv, ⟨t⟩⟩ := hi (l := imagePoint η ρ) d' hd'
  let l' : DiscretePoint L.proj := ⟨l, B, by
    rw [← v.src_eq, δ_naturality_apply, hv]
    exact (discreteEdge φ).src_eq⟩
  obtain ⟨τ, δ, hδ⟩ := exists_edge_discreteImage η hη l'
  have : IsIso (DiscretePoint.hom (x := discreteImage η ρ) (y := discreteImage η ρ)
      (Edge.id (imagePoint η ρ))) := by
    rw [DiscretePoint.hom_eq_of_edge (x := discreteImage η ρ) (y := discreteImage η ρ)
      (id_edge_over (discreteImage η ρ))]
    infer_instance
  obtain ⟨n, hn⟩ := exists_hom_of_edges η hη (c := l') (b := discreteImage η ρ) δ
    (Edge.id (imagePoint η ρ)) v
  have iδ : IsIso (homotopyHom δ) := (CoreKan.isInvertibleEdge_iff_isIso _).1
    (DiscretePoint.isInvertibleEdge L.property (x := discreteImage η τ) (y := l') δ)
  obtain ⟨ε, hε⟩ := TwoCells.exists_homMk_eq (inv (homotopyHom δ))
  have hεδ : DiscretePoint.hom (x := l') (y := discreteImage η τ) ε ≫
      DiscretePoint.hom (x := discreteImage η τ) (y := l') δ = 𝟙 B := by
    refine (DiscretePoint.hom_eq_of_comp_eq (x := l') (y := discreteImage η τ) (z := l')
      (c := Edge.id l) ?_).trans
        (DiscretePoint.hom_eq_of_edge (x := l') (y := l') (id_edge_over l'))
    exact (congrArg (· ≫ homotopyHom δ) hε).trans ((IsIso.inv_hom_id _).trans
      (Truncated.HomotopyCategory.homMk_id _).symm)
  obtain ⟨θ, hθ⟩ := TwoCells.exists_homMk_eq (homotopyHom w ≫ homotopyHom (ε.map (Hom.points i)))
  refine ⟨τ, θ, n, ?_, ?_⟩
  · let v' : DiscretePoint Y.proj := l'.map (Hom.points i) (Hom.points_proj i)
    have h₁ : DiscretePoint.hom (x := v') (y := discreteImage (η ≫ i.hom) τ)
        (ε.map (Hom.points i)) = inv (DiscretePoint.hom (x := discreteImage η τ) (y := l') δ) :=
      (DiscretePoint.hom_map (x := l') (y := discreteImage η τ) ε (Hom.points i)
        (Hom.points_proj i)).trans (IsIso.eq_inv_of_inv_hom_id hεδ)
    have h₂ := DiscretePoint.hom_eq_of_comp_eq (x := ⟨y, B, hy⟩) (y := v')
      (z := discreteImage (η ≫ i.hom) τ) hθ.symm
    rw [h₁, DiscretePoint.hom_eq_of_edge (x := ⟨y, B, hy⟩) (y := v') hw] at h₂
    exact (congrArg (fun f => IsIso f) ((Category.id_comp _).symm.trans h₂)).mp inferInstance
  · have h₁ : homotopyHom ε ≫ homotopyHom (imageEdge η n) = homotopyHom v := by
      refine (congrArg (· ≫ _) hε).trans ((IsIso.inv_comp_eq _).2 (Eq.trans ?_ hn))
      exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
        (Category.comp_id _)).symm
    refine (congrArg (· ≫ _) hθ).trans ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
      (homotopyHom_map_comp (Hom.points i) h₁)).trans
        (((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨t⟩).trans hdd')))

end

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- The action on a family of local systems, on the maps from it as a point of the prestack of local
systems. -/
def EquivariantFamily.mapAction [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom]
    {Λ : Type u} [AddCommGroup Λ]
    (S : EquivariantFamily X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Λ) :
    MapAction (LanglandsStatement.classicalLocalSystems X H) ⟨S.family, trivial⟩ Λ where
  move t m := ObjectProperty.homMk (S.move t m.hom)
  one_move m := ObjectProperty.hom_ext _ (S.one_move m.hom)
  mul_move t t' m := ObjectProperty.hom_ext _ (S.mul_move t t' m.hom)
  move_comp t m f := ObjectProperty.hom_ext _ (S.move_comp t m.hom f.hom)

/-- A point of the multiplicative group with a scalar of infinite order as coordinate comes from a
general point over the field. -/
theorem exists_scalar_character {k B : Type u} [Field k] [CharZero k] [CommRing B] [Algebra k B]
    {g : Multiplicative (ULift.{u} ℤ) →* B} {c : k} (hg : g (.ofAdd ⟨1⟩) = algebraMap k B c)
    (hc : ∀ n : ℕ, 0 < n → c ^ n ≠ 1) : ∃ t : Multiplicative (ULift.{u} ℤ) →* k,
      (algebraMap k B : k →* B).comp t = g ∧ ∀ l ≠ 0, t (.ofAdd l) ≠ 1 := by
  obtain ⟨c, hc, h⟩ : ∃ c' : kˣ, (∀ n : ℕ, 0 < n → (c' : k) ^ n ≠ 1) ∧
      g (.ofAdd ⟨1⟩) = algebraMap k B c' := by
    by_cases h : c = 0
    · have : Subsingleton B := by
        refine subsingleton_of_zero_eq_one ?_
        have h₁ : (1 : Multiplicative (ULift.{u} ℤ)) = .ofAdd ⟨1⟩ * .ofAdd ⟨-1⟩ := rfl
        rw [← map_one g, h₁, map_mul, hg, h, map_zero, zero_mul]
      refine ⟨Units.mk0 2 two_ne_zero, fun n hn h => ?_, Subsingleton.elim _ _⟩
      have : ((2 ^ n : ℕ) : k) = (1 : ℕ) := by simpa using h
      exact (Nat.one_lt_two_pow hn.ne').ne' (Nat.cast_injective this)
    · exact ⟨Units.mk0 c h, hc, hg⟩
  let e : Multiplicative (ULift.{u} ℤ) ≃* Multiplicative ℤ :=
    AddEquiv.toMultiplicative AddEquiv.ulift
  let t := (Units.coeHom k).comp ((zpowersHom kˣ c).comp e.toMonoidHom)
  have ht (n : ℤ) : t (.ofAdd ⟨n⟩) = (c ^ n : kˣ) := rfl
  refine ⟨t, ?_, fun ⟨n⟩ hn h => ?_⟩
  · have h' : ((algebraMap k B : k →* B).comp t).comp e.symm.toMonoidHom =
        g.comp e.symm.toMonoidHom :=
      MonoidHom.ext_mint ((congrArg (algebraMap k B) ((ht 1).trans (by simp))).trans h.symm)
    exact MonoidHom.ext fun x => by simpa using DFunLike.congr_fun h' (e x)
  · obtain ⟨m, hm, h⟩ := isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_iff_zpow_eq_one.2
      ⟨n, fun h => hn (congrArg ULift.up h), Units.ext ((ht n).symm.trans h)⟩)
    exact hc m hm (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])

/-- **Maps from a slice family extend up to the action** in the stack of connections with poles. -/
theorem SliceFamily.extendsUpToAction [CharZero k] [IsSmoothProjectiveCurve X.hom]
    [Algebra.Smooth k H] {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
    (hη : IsClassifyingStack k H η)
    {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
    {P : PoleChart X} (hP : P.IsAdapted) {ι : Type (u + 1)}
    {u : ι → (P.bundleStack BG).points _⦋0⦌} (hu : P.MeetsLocalSystems BG u)
    {R : Type u} [CommRing R] [Algebra k R] {s : R} (S : SliceFamily H X s) :
    ExtendsUpToAction (P := LanglandsStatement.classicalLocalSystems X H)
      (f ≫ (toOpenPole hu).hom) (CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩))
      S.mapAction (CommAlgCat.ofHom S.param) := by
  let φ := CommAlgCat.ofHom (Algebra.algHom k k⟦X⟧ k⸨X⸩)
  have hw (R : CommAlgCat.{u} k) := isWeakEquivalence_fibre_of_fibreFamily
    (P := classicalLocalSystems X H) f R (hf.2 R)
  intro y hy ρ e d m r hd hr
  replace hd := (Iso.eq_comp_inv e).2 hd
  have hφ : Function.Injective (φ ≫ e.inv).hom :=
    (CommAlgCat.algEquivOfIso e).symm.injective.comp (IsFractionRing.injective k⟦X⟧ k⸨X⸩)
  obtain ⟨τ, θ, n, hθ, hn⟩ := exists_classical_factor (P := classicalLocalSystems X H) f hw hy
    (factorsOver_toOpenPole hP hη hu hφ) d hd
  have := animatedAlgebras.quasicategory k
  have := quasicategory_of_leftFibrations (P.openPole BG u).property
  let y' : DiscretePoint (P.openPole BG u).proj := ⟨y, _, hy⟩
  let θ' : CommAlgCat.of k k⟦X⟧ ⟶ (classicalLocalSystems X H).p.obj τ :=
    DiscretePoint.hom (x := y') (y := discreteImage (P := classicalLocalSystems X H)
      (f ≫ (toOpenPole hu).hom) τ) θ
  have : IsIso θ' := hθ
  have hθn : θ' ≫ (classicalLocalSystems X H).p.map n = φ ≫ e.inv := by
    obtain ⟨c, hc, hc'⟩ := exists_edge_image (P := classicalLocalSystems X H)
      (f ≫ (toOpenPole hu).hom) (w := y') θ n
    exact hc'.symm.trans ((DiscretePoint.hom_eq_of_homMk_eq (x := y')
      (y := discreteImage (P := classicalLocalSystems X H) (f ≫ (toOpenPole hu).hom) ρ)
      (hc.trans hn)).trans hd)
  have hn' : (classicalLocalSystems X H).p.map n ≫ e.hom = inv θ' ≫ φ := by
    rw [IsIso.eq_inv_comp, ← Category.assoc, hθn]
    simp
  obtain ⟨t, i, hi⟩ := S.exists_comp_eq_move (τ := τ.obj) (ρ := ρ.obj)
    (CommAlgCat.algEquivOfIso (asIso θ').symm) (CommAlgCat.algEquivOfIso e) n.hom m.hom
    (fun x => congrArg (fun g : τ.obj.toBunPoint.algebra ⟶ CommAlgCat.of k k⸨X⸩ => g.hom x) hn')
    fun x => ⟨r.hom x, (congrArg (fun g : CommAlgCat.of k R ⟶ CommAlgCat.of k k⸨X⸩ => g.hom x)
      hr).symm⟩
  exact ⟨τ, θ, n, t, ObjectProperty.homMk i, hθ, hn, ObjectProperty.hom_ext _ hi⟩

end MainEquivalence

namespace SatakeTheory.MainEquivalence

open _root_.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]
  {BG : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}

/-- **The functions on a slice that a general point of the multiplicative group does not change are
finite** on the charts of the stack of connections with poles. -/
theorem hasFiniteFixedFunctions (hη : IsClassifyingStack k H η)
    {f : Over.mk (nerveMap (localSystemAlgebras X H) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      (localSystems X BG).obj} (hf : IsLocalSystemDictionary η f)
    {P : PoleChart X} (hP : P.IsAdapted) {ι : Type (u + 1)}
    {u : ι → (P.bundleStack BG).points _⦋0⦌} (hu : P.MeetsLocalSystems BG u)
    (hY : IsSmoothStack (P.openPole BG u))
    {S₀ : Prestack k} {x₀ : DiscretePoint S₀.proj} (hx₀ : IsStronglyInitial x₀.pt)
    [Algebra.Smooth k x₀.R] {s : x₀.R} (S : SliceFamily H X s)
    [Algebra.Smooth k S.family.toBunPoint.algebra]
    {g : Multiplicative (ULift.{u} ℤ) →* S.family.toBunPoint.algebra} {c : k}
    (hg : g (.ofAdd ⟨1⟩) = algebraMap k _ c) (hc : ∀ n : ℕ, 0 < n → c ^ n ≠ 1)
    {v : (Prestack.prod S₀ (localSystems X BG)).points _⦋0⦌}
    (hv : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ v =
      (localSystemPoint f S.family).pt)
    {a : Edge x₀.pt ((Hom.points (Prestack.prod.fst S₀ (localSystems X BG))).app _ v)}
    (ha : S₀.proj.app _ a.edge = (discreteEdge (CommAlgCat.ofHom S.param)).edge)
    {γ : Edge v v} (hγ : (Hom.points (Prestack.prod.snd S₀ (localSystems X BG))).app _ γ.edge =
      f.left.app (op ⦋1⦌) (ComposableArrows.mk₁ (ObjectProperty.homMk (S.move g (𝟙 _)) :
        (⟨S.family, trivial⟩ : ObjectProperty.FullSubcategory _) ⟶ ⟨S.family, trivial⟩)))
    {h : pointSlice _ v ⟶ pointSlice _ v} (w : h ≫ pointSlice.toBase _ v = pointSlice.toBase _ v)
    (hh : (Hom.points h).app _ (pointSlice.identityPoint _ v) = altSlice.edgeVertex v γ)
    (x : DiscretePoint (Prestack.prod S₀ (P.openPole BG u)).proj) (hx : IsSmoothPoint _ x.pt) :
    HasFiniteFixedFunctions
      (f := pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S₀) (toOpenPole hu))
      h (by rw [← Category.assoc, w]) x := by
  obtain ⟨t, rfl, ht⟩ := exists_scalar_character hg hc
  have hsm {A : CommAlgCat.{u} k} (hA : Algebra.Smooth k A) :
      animatedAlgebras.IsSmoothOverBase (discreteVertex A) :=
    ⟨discreteEdge (CommAlgCat.ofHom (Algebra.ofId k _)),
      isSmooth_discreteEdge (RingHom.smooth_algebraMap.2 hA)⟩
  have := pointSlice.quasicategory_base (Prestack.prod S₀ (localSystems X BG))
  let f' : pointSlice _ v ⟶ Prestack.prod S₀ (P.openPole BG u) :=
    pointSlice.toBase _ v ≫ Prestack.prod.map (𝟙 S₀) (toOpenPole hu)
  have hz : IsStronglyInitial (pointSlice.identityPoint _ v) :=
    HomInitial.isStronglyInitial_identity v
  have hzs : animatedAlgebras.IsSmoothOverBase
      ((pointSlice _ v).proj.app _ (pointSlice.identityPoint _ v)) := by
    refine (congrArg animatedAlgebras.IsSmoothOverBase ?_).mpr
      (hsm (A := (localSystemPoint f S.family).R) ‹Algebra.Smooth k S.family.toBunPoint.algebra›)
    exact (congrArg ((Prestack.prod S₀ (localSystems X BG)).proj.app _)
      (pointSlice.toBase_identityPoint _ v)).trans ((congrArg (fun q :
        (Prestack.prod S₀ (localSystems X BG)).points ⟶ _ => q.app _ v)
          (Hom.points_proj (prod.snd _ _))).symm.trans
            ((congrArg ((localSystems X BG).proj.app _) hv).trans
              (localSystemPoint f S.family).over))
  have := x.algebra_smooth_of_isSmoothOverBase (CoarseFunctor.isSmoothOverBase_prod hY hx₀ (by
    rw [x₀.over]
    exact hsm ‹_›) hx)
  obtain ⟨q, hq⟩ := SatakeTheory.CoarseFunctor.exists_discretePoint_chartBaseChange f' hz hzs x hx
  have := smooth_chartBaseChange f' hz hzs x hx q hq
  refine hasFiniteFixedFunctions_pointSlice hx₀ (P := classicalLocalSystems X H) f (toOpenPole hu)
    (A := ⟨S.family, trivial⟩) hv S.mapAction ha (fun t m => ?_)
    (S.extendsUpToAction hη hf hP hu) ht hγ w hh hq
  exact CommAlgCat.hom_ext (AlgHom.ext fun r => S.move_param t m.hom r)

end SatakeTheory.MainEquivalence
