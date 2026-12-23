import Canon.Lemmas.StatementNotions.Supercohomology.ReducedClass
import Mathlib.Algebra.Exact.Basic

/-!
# The exact sequence of reduced supercohomology

The reduced classes of a superspace are the homotopy classes of pairs of an anomaly and a cochain,
modulo the cochains of the point.  They form an exact sequence with the supercohomology of the point
and of the superspace, in which the connecting map is the anomaly.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherFusion HigherCat StatementNotions
open StatementNotions.Supersimplex

namespace AdditionalLemmas

open Supercochain

variable {X Y : Superspace.{0}}

/-- The cocycle of a map into `Σ⁴SH` on a simplex, with the tautological trivialisation of its
twist. -/
noncomputable def mapCocycle {n c : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace X supercohomologySpace).obj n) (b : n ⟶ c) (p : (borel X).obj c) :
    Supersimplex (Fin (c.unop.len + 1)) :=
  withParity (universalParity p.1) (f.1.app c b p)

theorem parity_mapCocycle {n c : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace X supercohomologySpace).obj n) (b : n ⟶ c) (p : (borel X).obj c) :
    (mapCocycle f b p).parity = universalParity p.1 :=
  parity_withParity _ _

theorem mapCocycle_map {n c d : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace X supercohomologySpace).obj n) (θ : c ⟶ d) (b : n ⟶ c)
    (p : (borel X).obj c) :
    mapCocycle f (b ≫ θ) ((borel X).map θ p) = pullback θ.unop.toOrderHom (mapCocycle f b p) := by
  have h : f.1.app d (b ≫ θ) ((borel X).map θ p) = pullback θ.unop.toOrderHom (f.1.app c b p) :=
    congrArg (fun m => m p) (f.1.naturality θ b)
  rw [mapCocycle, h, universalParity_map]
  rfl

theorem mapCocycle_smul {n c : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace X supercohomologySpace).obj n) (b : n ⟶ c) (z : BZTwo.{0}.X.obj c)
    (p : (borel X).obj c) :
    mapCocycle f b (borelSmul z p) = translate (potential z) (mapCocycle f b p) := by
  have h : f.1.app c b (borelSmul z p) = translate (potential z) (f.1.app c b p) := f.2 c b z p
  rw [mapCocycle, h, universalParity_smul]
  exact withParity_translate _ _ _

namespace ReducedPair

/-- The pullback of a pair along a map of superspaces. -/
def comap (f : X ⟶ Y) {n : SimplexCategoryᵒᵖ} (x : ReducedPair Y n) : ReducedPair X n where
  anomaly := x.anomaly
  cochain c b p := x.cochain c b (p.1, f.hom.app c p.2)
  cochain_map {c d} θ b p := by
    have h : f.hom.app d (X.X.map θ p.2) = Y.X.map θ (f.hom.app c p.2) :=
      congrArg (fun m => m p.2) (f.hom.naturality θ)
    exact (congrArg (fun q => x.cochain d (b ≫ θ) (_, q)) h).trans
      (x.cochain_map θ b (p.1, f.hom.app c p.2))
  cochain_smul {c} b z p := (congrArg (fun q => x.cochain c b (_, q))
    ((isModHom_iff_smulApp BZTwo.X X.X Y.X f.hom).1 f.isModHom c z p.2)).trans
      (x.cochain_smul b z (p.1, f.hom.app c p.2))
  isLawful b p := x.isLawful b (p.1, f.hom.app _ p.2)
  coboundary b p := x.coboundary b (p.1, f.hom.app _ p.2)

/-- A cocycle, as a pair without an anomaly. -/
noncomputable def ofMap {n : SimplexCategoryᵒᵖ}
    (f : (Superspace.mapSpace X supercohomologySpace).obj n) : ReducedPair X n where
  anomaly := 1
  cochain _ b p := ofCocycle (mapCocycle f b p)
  cochain_map θ b p := congrArg ofCocycle (mapCocycle_map f θ b p)
  cochain_smul b z p := (congrArg ofCocycle (mapCocycle_smul f b z p)).trans rfl
  isLawful b p := parity_mapCocycle f b p ▸ isLawful_ofCocycle (mapCocycle f b p)
  coboundary b p _ := parity_mapCocycle f b p ▸ coboundary_ofCocycle (mapCocycle f b p) _ _ _ _ _ _

/-- A pair without an anomaly is a cocycle. -/
def toMap {n : SimplexCategoryᵒᵖ} (x : ReducedPair X n) (h : x.anomaly = 1) :
    (Superspace.mapSpace X supercohomologySpace).obj n :=
  ⟨{ app := fun c b => ↾fun p => toCocycle (x.isLawful b p) fun i j k l m o =>
        (x.coboundary b p ![i, j, k, l, m, o]).trans (congrFun (congrFun (congrFun h c) p.1) _)
     naturality := fun {c d} θ b => by
      ext p
      have h := x.cochain_map θ b p
      exact Supersimplex.ext (universalParity_map θ p) (congrArg Supercochain.majorana h)
        (congrArg Supercochain.fermion h) (congrArg Supercochain.phase h) },
    fun c b z p => by
      have h := x.cochain_smul b z p
      exact Supersimplex.ext (universalParity_smul z p) (congrArg Supercochain.majorana h)
        (congrArg Supercochain.fermion h) (congrArg Supercochain.phase h)⟩

theorem toMap_congr {n : SimplexCategoryᵒᵖ} {x y : ReducedPair X n} (h : x = y)
    (hx : x.anomaly = 1) : x.toMap hx = y.toMap (h ▸ hx) := by
  subst h
  rfl

theorem ofMap_toMap {n : SimplexCategoryᵒᵖ} (x : ReducedPair X n) (h : x.anomaly = 1) :
    ofMap (x.toMap h) = x :=
  ReducedPair.ext h.symm (funext fun _ => funext fun _ => funext fun _ =>
    congrArg ofCocycle (withParity_parity _))

theorem mk_toMap_ofMap (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌) :
    SSet.π₀.mk ((ofMap f).toMap rfl) = SSet.π₀.mk f := by
  refine Eq.trans (congrArg SSet.π₀.mk ?_) (mk_matched (zeroMap X) f)
  exact map_ext fun p => Supersimplex.ext (parity_withParity _ _).symm rfl rfl rfl

end ReducedPair

theorem anomaly_eq_of_edge {x y : (reducedSpace X) _⦋0⦌} (e : SSet.Edge x y) :
    ReducedPair.anomaly x = ReducedPair.anomaly y := by
  have h : ReducedPair.anomaly e.edge = ReducedPair.anomaly x :=
    congrArg ReducedPair.anomaly e.src_eq
  exact h.symm.trans (congrArg ReducedPair.anomaly e.tgt_eq)

/-- The anomaly of a homotopy class of pairs. -/
noncomputable def anomalyHom (X : Superspace.{0}) :
    SSet.π₀ (reducedSpace X) →+ Additive PointPhase :=
  AddMonoidHom.mk' (SSet.π₀.lift (fun x => .ofMul (ReducedPair.anomaly x)) fun _ _ e =>
    congrArg Additive.ofMul (anomaly_eq_of_edge e)) fun a b => by
      induction a with | mk x
      induction b with | mk y
      rfl

/-- The pullback of homotopy classes of pairs along a map of superspaces. -/
noncomputable def reducedMap (f : X ⟶ Y) :
    SSet.π₀ (reducedSpace Y) →+ SSet.π₀ (reducedSpace X) :=
  AddMonoidHom.mk' (SSet.mapπ₀ { app := fun _ => ↾(ReducedPair.comap f) }) fun a b => by
    induction a with | mk x
    induction b with | mk y
    rfl

theorem ofCocycle_sum {ι : Type} {γ : ι → ι → ZMod 2} {x y : Supersimplex ι} (hx : x.parity = γ)
    (hy : y.parity = γ) : ofCocycle (withParity γ (sum x y)) =
      stack γ (ofCocycle (withParity γ x)) (ofCocycle (withParity γ y)) := by
  subst hx
  have h : withParity x.parity y = y := by rw [← hy, withParity_parity]
  rw [sum_eq_stack x y hy, h, withParity_parity]
  exact congrArg ofCocycle (withParity_parity (Supersimplex.stack x y hy))

theorem parity_matched_zeroMap (f : (Superspace.mapSpace X supercohomologySpace) _⦋0⦌)
    {c : SimplexCategoryᵒᵖ} (b : op ⦋0⦌ ⟶ c) (p : (borel X).obj c) :
    ((matched (zeroMap X) f).1.app c b p).parity = universalParity p.1 :=
  parity_withParity _ _

/-- The map from supercohomology to the homotopy classes of pairs. -/
noncomputable def ofClass (X : Superspace.{0}) :
    supercohomologyFour.obj (op X) →+ SSet.π₀ (reducedSpace X) :=
  AddMonoidHom.mk' (SSet.mapπ₀ { app := fun _ => ↾ReducedPair.ofMap }) fun a b => by
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective b
    rw [← mk_matched (zeroMap X) f, ← mk_matched (zeroMap X) g]
    have h (c b p) := parity_matched_zeroMap (c := c) f b p
    have h' (c b p) := parity_matched_zeroMap (c := c) g b p
    refine (congrArg (SSet.mapπ₀ _) ((existsUnique_addCommGroup X).choose_spec.1 _ _
      (mapSum (matched (zeroMap X) f) (matched (zeroMap X) g)) fun c b p => isStack_iff.2
        ⟨(h' c b p).trans (h c b p).symm, sum_eq_stack _ _ _⟩)).trans
          (congrArg SSet.π₀.mk (ReducedPair.ext (one_mul 1).symm
            (funext fun c => funext fun b => funext fun p => ofCocycle_sum (h c b p) (h' c b p))))

/-- Supercohomology classes are determined by their pairs. -/
theorem ofClass_injective (X : Superspace.{0}) : Function.Injective (ofClass X) := by
  classical
  let R (x : ReducedPair X (op ⦋0⦌)) : supercohomologyFour.obj (op X) :=
    if h : x.anomaly = 1 then SSet.π₀.mk (x.toMap h) else 0
  have hR (x : ReducedPair X (op ⦋0⦌)) (h : x.anomaly = 1) : R x = SSet.π₀.mk (x.toMap h) :=
    dif_pos h
  have hR' (x : ReducedPair X (op ⦋0⦌)) (h : ¬ x.anomaly = 1) : R x = 0 := dif_neg h
  let r : SSet.π₀ (reducedSpace X) → supercohomologyFour.obj (op X) :=
    SSet.π₀.lift R fun x y e => by
      have h := anomaly_eq_of_edge e
      by_cases hx : ReducedPair.anomaly x = 1
      · have he : ReducedPair.anomaly e.edge = 1 :=
          (congrArg ReducedPair.anomaly e.src_eq : _ = ReducedPair.anomaly x).trans hx
        exact (hR x hx).trans (Eq.trans (SSet.π₀.sound ⟨ReducedPair.toMap e.edge he,
          ReducedPair.toMap_congr e.src_eq he, ReducedPair.toMap_congr e.tgt_eq he⟩)
            (hR y (h.symm.trans hx)).symm)
      · exact (hR' x hx).trans (hR' y fun hy => hx (h.trans hy)).symm
  refine Function.LeftInverse.injective (g := r) fun a => ?_
  obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective a
  exact (hR (.ofMap f) rfl).trans (ReducedPair.mk_toMap_ofMap f)

/-- The homotopy classes of pairs without an anomaly are the supercohomology classes. -/
theorem ofClass_exact (X : Superspace.{0}) : Function.Exact (ofClass X) (anomalyHom X) := by
  intro a
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    exact ⟨SSet.π₀.mk (ReducedPair.toMap x h), congrArg SSet.π₀.mk (ReducedPair.ofMap_toMap x h)⟩
  · rintro ⟨b, rfl⟩
    obtain ⟨f, rfl⟩ := SSet.π₀.mk_surjective b
    rfl

theorem ofClass_map (f : X ⟶ Y) (a : supercohomologyFour.obj (op Y)) :
    ofClass X ((supercohomologyFour.map f.op).hom a) = reducedMap f (ofClass Y a) := by
  obtain ⟨g, rfl⟩ := SSet.π₀.mk_surjective a
  rfl

theorem anomalyHom_reducedMap (f : X ⟶ Y) (a : SSet.π₀ (reducedSpace Y)) :
    anomalyHom X (reducedMap f a) = anomalyHom Y a := by
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  rfl

/-- The reduced classes along a map of superspaces: pairs up to homotopy, modulo the pullbacks of
cochains on the target. -/
def ReducedClass (f : X ⟶ Y) : Type :=
  SSet.π₀ (reducedSpace X) ⧸ (reducedMap f).range

noncomputable instance (f : X ⟶ Y) : AddCommGroup (ReducedClass f) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The anomalies modulo the coboundaries of cochains on a superspace. -/
def AnomalyClass (Y : Superspace.{0}) : Type :=
  Additive PointPhase ⧸ (anomalyHom Y).range

noncomputable instance (Y : Superspace.{0}) : AddCommGroup (AnomalyClass Y) :=
  QuotientAddGroup.Quotient.addCommGroup _

/-- The connecting map: the anomaly of a reduced class. -/
noncomputable def connecting (f : X ⟶ Y) : ReducedClass f →+ AnomalyClass Y :=
  QuotientAddGroup.map _ _ (anomalyHom X) (by
    rintro _ ⟨a, rfl⟩
    exact ⟨a, (anomalyHom_reducedMap f a).symm⟩)

/-- The reduced class of a supercohomology class. -/
noncomputable def toReduced (f : X ⟶ Y) : supercohomologyFour.obj (op X) →+ ReducedClass f :=
  (QuotientAddGroup.mk' (reducedMap f).range).comp (ofClass X)

/-- A class has a trivial reduced class exactly when it is a pullback. -/
theorem map_exact_toReduced (f : X ⟶ Y) :
    Function.Exact (supercohomologyFour.map f.op) (toReduced f) := by
  intro a
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    obtain ⟨c, rfl⟩ := (ofClass_exact Y b).1 ((anomalyHom_reducedMap f b).symm.trans
      ((congrArg _ hb).trans ((ofClass_exact X _).2 ⟨a, rfl⟩)))
    exact ⟨c, ofClass_injective X ((ofClass_map f c).trans hb)⟩
  · rintro ⟨c, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨ofClass Y c, (ofClass_map f c).symm⟩

/-- A reduced class has a trivial anomaly exactly when it comes from supercohomology. -/
theorem toReduced_exact_connecting (f : X ⟶ Y) : Function.Exact (toReduced f) (connecting f) := by
  intro a
  refine ⟨fun h => ?_, ?_⟩
  · induction a using QuotientAddGroup.induction_on with | H a
    obtain ⟨b, hb⟩ := (QuotientAddGroup.eq_zero_iff _).1 h
    obtain ⟨c, hc⟩ := (ofClass_exact X (a - reducedMap f b)).1 (by
      rw [map_sub, anomalyHom_reducedMap, hb, sub_self])
    exact ⟨c, (congrArg QuotientAddGroup.mk hc).trans (QuotientAddGroup.eq.2 ⟨b, by abel⟩)⟩
  · rintro ⟨c, rfl⟩
    exact (QuotientAddGroup.eq_zero_iff _).2 ⟨0, (map_zero _).trans
      ((ofClass_exact X _).2 ⟨c, rfl⟩).symm⟩

end AdditionalLemmas
