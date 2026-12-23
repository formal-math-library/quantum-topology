import Canon.Lemmas.InfinityCat.LeftFibrationComponents
import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.DGPointTensor
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.SpecSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Gluing.Proofs.HomotopyTimes
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.RigidifiedSystems
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.EntryRestriction

/-!
# Local systems with given values and a given restriction to a point

A family of local systems whose values are given up to equivalence moves to one whose restriction to
a point is a given constant one.  Its values are identified with the given ones, by an isomorphism
with a prescribed value at the point.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.CoarseFunctor.atPoint_universalMap`: values at a point are those of the restriction.
* `SatakeTheory.CoarseFunctor.exists_systemAt`: the family and the isomorphism.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet
open AlgebraicGeometry DerivedGeometry InfinityCat DerivedGeometry.Prestack
open LanglandsStatement LanglandsSpectral SatakeTheory.Tori
open SSet.Truncated (HomotopyCategory)
open InfinityCat.SegalFibration (mapHo)

noncomputable section

namespace SatakeTheory.CoarseFunctor

/-- A value of a map of products with an interval. -/
theorem lift_const_whiskerRight_comp {K L M : SSet.{u}} (a : K ⟶ L) (x : K _⦋0⦌)
    (R : L ⊗ Δ[1] ⟶ M) : lift (SSet.const x) (𝟙 Δ[1]) ≫ a ▷ Δ[1] ≫ R =
      lift (SSet.const (a.app _ x)) (𝟙 Δ[1]) ≫ R := by
  rw [lift_whiskerRight_assoc, const_comp]

section

variable {k : Type u} [CommRing k]

/-- The points at a moved second entry. -/
theorem atPoint_map_right (Y : Prestack k) {C D : Prestack k} (x : point k ⟶ C) (g : C ⟶ D) :
    atPoint Y x ≫ prod.map (𝟙 Y) g = atPoint Y (x ≫ g) := by
  refine prod.hom_ext ?_ ?_
  · rw [Category.assoc, prod.map_fst, Category.comp_id, atPoint, atPoint, prod.lift_fst,
      prod.lift_fst]
  · rw [Category.assoc, prod.map_snd, atPoint, atPoint, prod.lift_snd, ← Category.assoc,
      prod.lift_snd, Category.assoc]

/-- Between dg points of the point there is an edge over each edge of algebras. -/
theorem exists_edge_point {z z' : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (a : Edge ((dgPoints.algebra (point k)).app _ z) ((dgPoints.algebra (point k)).app _ z')) :
    ∃ d : Edge z z', (dgPoints.algebra (point k)).app _ d.edge = a.edge := by
  have : IsIso (point k).proj := inferInstanceAs (IsIso (𝟙 (animatedAlgebras k : SSet.{u + 1})))
  have : IsIso (dgPoints.algebra (point k)) := (isPullback_dgPoints (point k)).isIso_snd_of_isIso
  exact ⟨(a.map (inv (dgPoints.algebra (point k)))).ofEq
    (congrArg (fun g => g.app (op ⦋0⦌) z) (IsIso.hom_inv_id (dgPoints.algebra (point k))))
    (congrArg (fun g => g.app (op ⦋0⦌) z') (IsIso.hom_inv_id (dgPoints.algebra (point k)))),
    congrArg (fun g => g.app (op ⦋1⦌) a.edge) (IsIso.inv_hom_id (dgPoints.algebra (point k)))⟩

end

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {S : Prestack k}

/-- The value of a local system at a point is that of its restriction to the point. -/
theorem atPoint_universalMap (B : Prestack k) {κ : Type u} [Unique κ]
    (x : point k ⟶ tuplesDeRham X κ) :
    atPoint (localSystems X B) (x ≫ entryPoint X default) ≫ universalMap X B =
      atPoint _ x ≫ restrictToTuple X B κ ≫ entryValue X B default := by
  refine Eq.trans ?_ (congrArg (atPoint _ x ≫ ·) (restrictToTuple_entryValue X B default)).symm
  exact (congrArg (· ≫ universalMap X B) (atPoint_map_right _ x _).symm).trans
    (Category.assoc _ _ _)

variable [CharZero k]

/-- **Local systems with given values and a given restriction to a point.**  A family of local
systems with the values `Q` at the points `P` moves to one that is constant at `x`; its values stay
`Q`, and its value at `x` is identified with that of `Q` along a given edge. -/
theorem exists_systemAt [IsSeparated X.hom] {B : Prestack k} (hB : IsDerivedStack B.obj)
    {κ : Type u} [Unique κ] {x : point k ⟶ tuplesDeRham X κ} {o : point k ⟶ spreadPrestack X B κ}
    (ho : o ≫ spreadProj X B κ = x) {J : Type (u + 1)} [Category.{u} J]
    {P : nerve J ⟶ (dgPoints (prod S (schemeDeRham X)) : SSet.{u + 1})}
    {Q : nerve J ⟶ (dgPoints B : SSet.{u + 1})} {f₀ : S ⟶ localSystems X B}
    (h : AreNaturallyEquivalentOver (dgPoints.algebra B)
      (P ≫ dgPointsMap (prod.map f₀ (𝟙 _) ≫ universalMap X B)) Q)
    {q : J} {v : (dgPoints S : SSet.{u + 1}) _⦋0⦌} (hv : IsStronglyInitial v)
    (hq : P.app (op ⦋0⦌) (nerveEquiv.symm q) =
      (dgPointsMap (atPoint S (x ≫ entryPoint X default))).app _ v)
    {z : (dgPoints (point k) : SSet.{u + 1}) _⦋0⦌}
    (m : Edge ((dgPointsMap (o ≫ entryValue X B default)).app _ z)
      (Q.app (op ⦋0⦌) (nerveEquiv.symm q))) :
    ∃ (f : S ⟶ localSystems X B)
      (θ : nerveToHo ⋙ mapHo (P ≫ dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X B)) ≅
        nerveToHo ⋙ mapHo Q)
      (d : Edge z ((dgPointsMap (toPoint S)).app _ v))
      (e : (dgPointsMap (o ≫ entryValue X B default)).app _ ((dgPointsMap (toPoint S)).app _ v) =
        (P ≫ dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X B)).app (op ⦋0⦌)
          (nerveEquiv.symm q)),
      f ≫ atPoint _ x ≫ restrictToTuple X B κ = toPoint S ≫ o ∧
      (∀ j, ∃ h, (mapHo (dgPoints.algebra B)).map (θ.hom.app j) = eqToHom h) ∧
      HomotopyCategory.homMk
          ((d.map (dgPointsMap (o ≫ entryValue X B default))).ofEq rfl e).toTruncated ≫
        θ.hom.app q = HomotopyCategory.homMk m.toTruncated := by
  have := quasicategory_dgAlgebra k
  have := animatedAlgebras.quasicategory k
  have hp : leftFibrations (dgPoints.algebra B) :=
    MorphismProperty.of_isPullback (P := leftHornInclusions.rlp) (isPullback_dgPoints B) B.2
  have := hp.innerFibration
  have : Quasicategory (dgPoints B : SSet.{u + 1}) :=
    quasicategory_of_innerFibration (dgPoints.algebra B)
  obtain ⟨-, K, K₀, K₁, hK, -⟩ := h
  let C := schemeDeRham X
  let a := atPoint S (x ≫ entryPoint X default)
  let Φ : (S ⟶ localSystems X B) → ((dgPoints (prod S C) : SSet.{u + 1}) ⟶ dgPoints B) :=
    fun f => dgPointsMap (prod.map f (𝟙 _) ≫ universalMap X B)
  let val : localSystems X B ⟶ B := atPoint _ x ≫ restrictToTuple X B κ ≫ entryValue X B default
  let o' : point k ⟶ B := o ≫ entryValue X B default
  have hval : ∀ f, (P ≫ Φ f).app (op ⦋0⦌) (nerveEquiv.symm q) =
      (dgPointsMap (f ≫ val)).app _ v := fun f => by
    refine (congrArg ((Φ f).app _) hq).trans ?_
    refine (congrArg (fun m => m.app (op ⦋0⦌) v) (dgPointsMap_comp _ _)).symm.trans ?_
    refine congrArg (fun g => (dgPointsMap g).app (op ⦋0⦌) v) ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ universalMap X B) (atPoint_map _ _ f)).trans ((Category.assoc _ _ _).trans
        (congrArg (f ≫ ·) (atPoint_universalMap B x)))))
  -- The edge of the point, and the edge over the initial point that it asks for.
  obtain ⟨d, hd⟩ := exists_edge_point ((m.map (dgPoints.algebra B)).ofEq
    (congrArg (fun g => g.app (op ⦋0⦌) z) (dgPointsMap_algebra o')) (show _ =
      (dgPoints.algebra (point k)).app _ ((dgPointsMap (toPoint S)).app _ v) by
    have hQ : Q ≫ dgPoints.algebra B = (P ≫ Φ f₀) ≫ dgPoints.algebra B := by
      rw [← K₁, Category.assoc, hK, ι₁_fst_assoc]
    refine (congrArg (fun g => g.app (op ⦋0⦌) (nerveEquiv.symm q)) hQ).trans ?_
    refine (congrArg ((dgPoints.algebra B).app _) (hval f₀)).trans ?_
    exact (congrArg (fun g => g.app (op ⦋0⦌) v) (dgPointsMap_algebra (f₀ ≫ val))).trans
      (congrArg (fun g => g.app (op ⦋0⦌) v) (dgPointsMap_algebra (toPoint S))).symm))
  obtain ⟨ε, hε, hεt⟩ := exists_edge_over_of_edges hp
    (MapEdge.component K K₀ K₁ (nerveEquiv.symm q)) (app_component_edge K₀ K₁ hK _) m
    (d.map (dgPointsMap o'))
    ((congrArg (fun g => g.app (op ⦋1⦌) d.edge) (dgPointsMap_algebra o')).trans hd)
  -- The family, from the edge among the points over animated algebras.
  let pt : ∀ Y : Prestack k, (dgPoints Y : SSet.{u + 1}) ⟶ Y.points := fun Y =>
    (dgPoints Y).ι ≫ fst _ _
  have hpt : ∀ {Y Z : Prestack k} (g : Y ⟶ Z) (y : (dgPoints Y : SSet.{u + 1}) _⦋0⦌),
      (pt Z).app _ ((dgPointsMap g).app _ y) = (Hom.points g).app _ ((pt Y).app _ y) :=
    fun _ _ => rfl
  let w : S.points _⦋0⦌ := (pt S).app _ v
  have hw : IsStronglyInitial w :=
    (AnimatedEquivalence.isEquivalence_dgPoints_fst S).isStronglyInitial_app hv
  have ho' : (dgPointsMap o').app _ ((dgPointsMap (toPoint S)).app _ v) =
      (dgPointsMap (toPoint S ≫ o')).app _ v :=
    (congrArg (fun l => l.app (op ⦋0⦌) v) (dgPointsMap_comp (toPoint S) o')).symm
  have hs := (congrArg ((pt B).app _) (hval f₀)).trans (hpt (f₀ ≫ val) v)
  have ht := (congrArg ((pt B).app _) ho').trans (hpt (toPoint S ≫ o') v)
  obtain ⟨f, h, ε', hf, h₀, h₁, hh, hε', hc⟩ := exists_rigidified hB hw f₀ ho
    ((ε.map (pt B)).ofEq hs ht)
    ((congrArg (fun l => l.app (op ⦋1⦌) ε.edge) (isPullback_dgPoints B).w).trans
      ((congrArg ((toAnimated k).app _) hε).trans (σ_naturality_apply (toAnimated k) 0 _)))
  -- The homotopy of the values.
  let hC := homotopyTimes C hh ≫ Hom.points (universalMap X B)
  have hhC : hC ≫ B.proj = fst _ _ ≫ (prod S C).proj :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Hom.points_proj _)).trans
      (homotopyTimes_proj C hh))
  let H := P ▷ Δ[1] ≫ dgPointsHomotopy hC hhC
  have H₀ : ι₀ ≫ H = P ≫ Φ f₀ := by
    refine (ι₀_comp_assoc _ _).trans (congrArg (P ≫ ·) ?_)
    exact LanglandsTheory.Hecke.ι₀_dgPointsHomotopy _ hhC ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Hom.points (universalMap X B)) (lift_const_homotopyTimes C hh _ h₀)))
  have H₁ : ι₁ ≫ H = P ≫ Φ f := by
    refine (ι₁_comp_assoc _ _).trans (congrArg (P ≫ ·) ?_)
    exact LanglandsTheory.Hecke.ι₁_dgPointsHomotopy _ hhC ((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ Hom.points (universalMap X B)) (lift_const_homotopyTimes C hh _ h₁)))
  have hH : H ≫ dgPoints.algebra B = fst _ _ ≫ (P ≫ Φ f₀) ≫ dgPoints.algebra B := by
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (dgPointsHomotopy_algebra hC hhC)).trans
      ((whiskerRight_fst_assoc _ _ _).trans (congrArg (fst _ _ ≫ ·) ?_)))
    exact ((Category.assoc _ _ _).trans (congrArg (P ≫ ·) (dgPointsMap_algebra _))).symm
  obtain ⟨θ, hθ, hθq⟩ := exists_iso_of_homotopies hp H₀ H₁ hH K₀ K₁ hK
  -- Its component at the point is the edge.
  have hfv : f ≫ val = toPoint S ≫ o' :=
    (congrArg (f ≫ ·) (Category.assoc _ _ _).symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ entryValue X B default) hf).trans (Category.assoc _ _ _)))
  have e : (dgPointsMap o').app _ ((dgPointsMap (toPoint S)).app _ v) =
      (P ≫ Φ f).app (op ⦋0⦌) (nerveEquiv.symm q) :=
    ho'.trans ((congrArg (fun g => (dgPointsMap g).app (op ⦋0⦌) v) hfv).symm.trans (hval f).symm)
  have hH' : lift (SSet.const (nerveEquiv.symm q)) (𝟙 Δ[1]) ≫ H ≫ pt B =
      lift (SSet.const w) (𝟙 Δ[1]) ≫ h ≫ Hom.points val := by
    have hD : dgPointsHomotopy hC hhC ≫ pt B = pt _ ▷ Δ[1] ≫ hC := by
      rw [dgPointsHomotopy, Subcomplex.lift_ι_assoc, lift_fst]
    refine (congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (P ▷ Δ[1] ≫ ·) hD))).trans ?_
    refine (lift_const_whiskerRight_comp P _ _).trans
      ((lift_const_whiskerRight_comp _ _ _).trans ?_)
    refine (congrArg (fun y => lift (SSet.const y) (𝟙 Δ[1]) ≫ hC)
      ((congrArg ((pt _).app _) hq).trans (hpt a v))).trans ?_
    refine (lift_const_whiskerRight_comp (Hom.points a) w hC).symm.trans
      (congrArg (lift (SSet.const w) (𝟙 Δ[1]) ≫ ·) ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Hom.points (universalMap X B))
      (atPoint_homotopyTimes C hh _)).trans ((Category.assoc _ _ _).trans (congrArg (h ≫ ·) ?_)))
    exact congrArg Hom.points (atPoint_universalMap B x)
  have hcomp : HomotopyCategory.homMk
      (MapEdge.component H H₀ H₁ (nerveEquiv.symm q)).toTruncated =
      HomotopyCategory.homMk (ε.ofEq rfl e).toTruncated := by
    have : (mapHo (pt B)).IsEquivalence :=
      isEquivalence_hoFunctor_map (AnimatedEquivalence.isEquivalence_dgPoints_fst B)
    have he := ht.symm.trans (congrArg ((pt B).app _) e)
    have hE : (MapEdge.component H H₀ H₁ (nerveEquiv.symm q)).map (pt B) = ε'.ofEq hs.symm he :=
      Edge.ext ((SSet.yonedaEquiv_comp _ _).symm.trans
        ((congrArg SSet.yonedaEquiv ((Category.assoc _ _ _).trans hH')).trans hε'))
    refine (mapHo (pt B)).map_injective ((Truncated.mapHomotopyCategory_homMk _ _).trans (Eq.trans
      ?_ (Truncated.mapHomotopyCategory_homMk _ _).symm))
    exact (congrArg (fun a => HomotopyCategory.homMk a.toTruncated) hE).trans
      (homMk_ofEq_congr hs.symm he hc)
  refine ⟨f, θ, d, e, hf, hθ, ?_⟩
  have key : ∀ {c} (e : (dgPointsMap o').app _ ((dgPointsMap (toPoint S)).app _ v) = c)
      (t : HomotopyCategory.mk (V := (truncation 2).obj (dgPoints B : SSet.{u + 1})) c ⟶
        HomotopyCategory.mk (Q.app (op ⦋0⦌) (nerveEquiv.symm q))),
      HomotopyCategory.homMk (ε.ofEq rfl e).toTruncated ≫ t = HomotopyCategory.homMk
        (MapEdge.component K K₀ K₁ (nerveEquiv.symm q)).toTruncated →
      HomotopyCategory.homMk ((d.map (dgPointsMap o')).ofEq rfl e).toTruncated ≫ t =
        HomotopyCategory.homMk m.toTruncated := by
    rintro _ rfl t ht
    exact hεt t ht
  exact key e (θ.hom.app q) ((congrArg (· ≫ _) hcomp.symm).trans (hθq q))

end SatakeTheory.CoarseFunctor

end
