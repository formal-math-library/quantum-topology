import Canon.Lemmas.SatakeTheory.CoarseFunctor.Higgs.MovedPoints
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.InvariantCovectors
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.FamilyLoops
import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.LatticeTangents

/-!
# Products of a family of loops with jets of arcs

The loops of a family can be multiplied by arcs in the group.  Up to deep arcs these have a smooth
scheme of parameters, the jets.  Their constant term is a smooth map to the product with the group,
and small translates by arcs are deformations.

## Main definitions

* `SatakeTheory.HeckeSlices.jetLoops`: the family of the products.
* `SatakeTheory.HeckeSlices.jetCentre`: the constant term.

## Main results

* `SatakeTheory.HeckeSlices.smooth_jetCentre`: the constant term is smooth.
* `SatakeTheory.HeckeSlices.exists_jetDeformation`: deformations by arcs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra
open SatakeTheory.CoarseFunctor SatakeTheory.OneLabel SatakeTheory.Transforms
open PositiveGradedBialgebra (pointHom)
open SatakeTheory.PointFibre (centre)
open scoped PowerSeries TensorProduct

namespace SatakeTheory.HeckeSlices

section Products

variable {k : Type u} [Field k] {A B Q : CommAlgCat.{u} k}

/-- Maps out of the functions on a product. -/
def prodLift (f : A ⟶ Q) (g : B ⟶ Q) : prodAlgebra A B ⟶ Q :=
  CommAlgCat.ofHom (Algebra.TensorProduct.productMap f.hom g.hom)

@[reassoc (attr := simp)]
theorem prodFst_prodLift (f : A ⟶ Q) (g : B ⟶ Q) : prodFst A B ≫ prodLift f g = f :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_left _ _)

@[reassoc (attr := simp)]
theorem prodSnd_prodLift (f : A ⟶ Q) (g : B ⟶ Q) : prodSnd A B ≫ prodLift f g = g :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.productMap_right _ _)

theorem prodAlgebra_hom_ext {f g : prodAlgebra A B ⟶ Q} (h : prodFst A B ≫ f = prodFst A B ≫ g)
    (h' : prodSnd A B ≫ f = prodSnd A B ≫ g) : f = g :=
  CommAlgCat.hom_ext (Algebra.TensorProduct.ext (congrArg CommAlgCat.Hom.hom h)
    (congrArg CommAlgCat.Hom.hom h'))

theorem smooth_prodAlgebra (hA : Algebra.Smooth k A) (hB : Algebra.Smooth k B) :
    Algebra.Smooth k (prodAlgebra A B) :=
  .comp k A (A ⊗[k] B)

/-- Maps that lift points along square-zero thickenings are smooth. -/
theorem smooth_of_exists_lift [Algebra.FiniteType k A] [Algebra.FiniteType k Q] (f : A ⟶ Q)
    (h : ∀ (R : Type u) [CommRing R] [Algebra k R] (I : Ideal R), I ^ 2 = ⊥ →
      ∀ (a : A ⟶ .of k R) (b : Q ⟶ .of k (R ⧸ I)),
        f ≫ b = a ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) →
          ∃ c : Q ⟶ .of k R, f ≫ c = a ∧ c ≫ CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I) = b) :
    f.hom.toRingHom.Smooth := by
  let _ : Algebra A Q := f.hom.toRingHom.toAlgebra
  have : IsScalarTower k A Q := .of_algebraMap_eq fun r => (f.hom.commutes r).symm
  have : Algebra.FormallySmooth A Q := .of_comp_surjective fun R _ _ I hI b => by
    let _ : Algebra k R := ((algebraMap A R).comp (algebraMap k A)).toAlgebra
    have : IsScalarTower k A R := .of_algebraMap_eq fun _ => rfl
    obtain ⟨c, hc, hc'⟩ := h R I hI (CommAlgCat.ofHom (IsScalarTower.toAlgHom k A R))
      (CommAlgCat.ofHom (b.restrictScalars k)) (CommAlgCat.hom_ext (AlgHom.ext b.commutes))
    exact ⟨{ c.hom with commutes' := fun a => congrArg (fun f => f.hom a) hc },
      AlgHom.ext fun x => congrArg (fun f => f.hom x) hc'⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k _
  have : Algebra.FiniteType A Q := .of_restrictScalars_finiteType k _ _
  have : Algebra.FinitePresentation A Q := Algebra.FinitePresentation.of_finiteType.1 ‹_›
  exact RingHom.smooth_algebraMap.2 ⟨inferInstance, inferInstance⟩

end Products

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {A D K Q R : CommAlgCat.{u} k}

section ConstantTerms

theorem centre_mapAlgHom (f : Q ⟶ R) :
    (centre R).comp (PowerSeries.mapAlgHom f.hom) = f.hom.comp (centre (k := k) Q) :=
  AlgHom.ext fun x => by
    change PowerSeries.constantCoeff (PowerSeries.mapAlgHom f.hom x) =
      f.hom (PowerSeries.constantCoeff x)
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact PowerSeries.coeff_map f.hom.toRingHom 0 x

/-- The constant term of arcs is natural. -/
theorem map_centre (f : Q ⟶ R) (b : ArcGroup k H Q) :
    pointsMap k H f.hom (pointsMap k H (centre Q) b) =
      pointsMap k H (centre R) (pointsMap k H (PowerSeries.mapAlgHom f.hom) b) := by
  rw [pointsMap_pointsMap, pointsMap_pointsMap, centre_mapAlgHom]

theorem centre_constantArc (p : Points k H Q) : pointsMap k H (centre Q) (constantArc p) = p :=
  Points.toAlgHom_injective (AlgHom.ext fun x =>
    PowerSeries.constantCoeff_C (R := Q) (pointHom p x))

theorem map_constantArc (f : Q ⟶ R) (p : Points k H Q) :
    pointsMap k H (PowerSeries.mapAlgHom f.hom) (constantArc p) =
      constantArc (pointsMap k H f.hom p) :=
  Points.toAlgHom_injective (AlgHom.ext fun x => PowerSeries.map_C f.hom.toRingHom (pointHom p x))

end ConstantTerms

section SmallArcs

/-- The points `1 + e v` are natural. -/
theorem map_smallPoint {A B A' B' : CommAlgCat.{u} k} {c : A ⟶ B} {e : B} {he : e * e = 0}
    {c' : A' ⟶ B'} {e' : B'} {he' : e' * e' = 0} {i : A ⟶ A'} {j : B ⟶ B'} (h : i ≫ c' = c ≫ j)
    (hj : j.hom e = e') (v : tangentSpace k H A) :
    pointsMap k H j.hom (smallPoint c he v) = smallPoint c' he' (tangentBaseChange i.hom v) := by
  refine Points.toAlgHom_injective (AlgHom.ext fun x =>
    (congrArg j.hom (toAlgHom_smallPoint c he v x)).trans
      (Eq.trans ?_ (toAlgHom_smallPoint c' he' _ x).symm))
  rw [map_add, map_mul, hj]
  exact congrArg₂ (fun a b => a + b * e') (j.hom.commutes _)
    (congrArg (fun f => f.hom (v.1 x)) h.symm)

variable (R) in
theorem seriesConst_eps_mul_eps : PowerSeries.C (R := (dual R : Type u)) DualNumber.eps *
    PowerSeries.C DualNumber.eps = 0 := by
  rw [← map_mul, DualNumber.eps_mul_eps, map_zero]

/-- The arc `1 + ε w`. -/
def smallArc (w : tangentSpace k H (R : Type u)⟦X⟧) : ArcGroup k H (dual R) :=
  smallPoint (A := .of k (R : Type u)⟦X⟧) (B := .of k (dual R : Type u)⟦X⟧)
    (CommAlgCat.ofHom (PowerSeries.mapAlgHom (dualι R).hom)) (seriesConst_eps_mul_eps R) w

variable (w : tangentSpace k H (R : Type u)⟦X⟧)

/-- Its constant term. -/
theorem centre_smallArc : pointsMap k H (centre (dual R)) (smallArc w) =
    tangentPoint (tangentBaseChange (centre R) w) := by
  refine (map_smallPoint (i := CommAlgCat.ofHom (centre R)) (c' := dualι R)
    (j := CommAlgCat.ofHom (centre (dual R))) (he' := DualNumber.eps_mul_eps)
      (CommAlgCat.hom_ext (centre_mapAlgHom (dualι R)).symm)
        (PowerSeries.constantCoeff_C _) w).trans ?_
  rw [smallPoint, dualLift_dualι_eps]
  rfl

/-- The arc `1 + ε w` as a loop. -/
theorem toLoopGroup_smallArc : ArcGroup.toLoopGroup k H _ (smallArc w) = smallPoint
    (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι R).hom)) (laurentConst_eps_mul_eps R)
      (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k R) w) :=
  map_smallPoint (i := CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k R))
    (j := CommAlgCat.ofHom (LaurentSeries.ofPowerSeriesAlgHom k (dual R)))
    (CommAlgCat.hom_ext (ofPowerSeriesAlgHom_mapAlgHom k (dualι R))) rfl w

/-- The arc `1 + ε w` at `ε = 0`. -/
theorem map_smallArc : pointsMap k H (PowerSeries.mapAlgHom (dualπ R).hom) (smallArc w) = 1 := by
  have h : PowerSeries.mapAlgHom (dualπ R).hom (PowerSeries.C DualNumber.eps) = 0 := by
    rw [PowerSeries.mapAlgHom_apply, PowerSeries.map_C]
    exact map_zero PowerSeries.C
  exact pointsMap_smallPoint (A := .of k (R : Type u)⟦X⟧) (B := .of k (dual R : Type u)⟦X⟧)
    (A' := .of k (R : Type u)⟦X⟧) (q := CommAlgCat.ofHom (PowerSeries.mapAlgHom (dualπ R).hom)) _
      (seriesConst_eps_mul_eps R) h w

end SmallArcs

section Jets

variable {n : ℕ}

/-- The jets of arcs are natural. -/
theorem comp_jetPoint (f : Q ⟶ R) (b : ArcGroup k H Q) : f.hom.comp (ArcGroup.jetPoint b n) =
    ArcGroup.jetPoint (pointsMap k H (PowerSeries.mapAlgHom f.hom) b) n :=
  JetAlgebra.algHom_ext fun x i hi => (congrArg f.hom (ArcGroup.jetPoint_coordinate b hi x)).trans
    ((PowerSeries.coeff_map f.hom.toRingHom i _).symm.trans
      (ArcGroup.jetPoint_coordinate (pointsMap k H (PowerSeries.mapAlgHom f.hom) b) hi x).symm)

variable [Algebra.FormallySmooth k H]

theorem jetPoint_jetArc (φ : JetAlgebra k H n →ₐ[k] Q) : ArcGroup.jetPoint (jetArc φ) n = φ :=
  JetAlgebra.algHom_ext fun x _ hi =>
    (ArcGroup.jetPoint_coordinate _ hi x).trans (coeff_jetArc φ x hi)

/-- Arcs with the same jets differ by a deep arc. -/
theorem coeff_inv_mul_jetArc (b : ArcGroup k H Q) (x : H) {i : ℕ} (hi : i < n) :
    PowerSeries.coeff i (pointHom (b⁻¹ * jetArc (ArcGroup.jetPoint b n)) x) =
      PowerSeries.coeff i (pointHom (1 : ArcGroup k H Q) x) := by
  let p : (Q : Type u)⟦X⟧ →ₐ[k] TruncatedDisc Q n := TruncatedDisc.ofSeries.restrictScalars k
  have h : pointsMap k H p (jetArc (ArcGroup.jetPoint b n)) = pointsMap k H p b :=
    Points.toAlgHom_injective (AlgHom.ext fun x => TruncatedDisc.ext_coeff fun i hi =>
      (TruncatedDisc.coeff_ofSeries hi _).trans (((coeff_jetArc _ x hi).trans
        (ArcGroup.jetPoint_coordinate b hi x)).trans (TruncatedDisc.coeff_ofSeries hi _).symm))
  have h₁ : pointsMap k H p (b⁻¹ * jetArc (ArcGroup.jetPoint b n)) = pointsMap k H p 1 := by
    rw [map_mul, map_inv, h, inv_mul_cancel, map_one]
  exact (TruncatedDisc.coeff_ofSeries hi _).symm.trans
    ((congrArg (fun g => TruncatedDisc.coeff i (pointHom g x)) h₁).trans
      (TruncatedDisc.coeff_ofSeries hi _))

/-- The constant term of an arc is that of its jet. -/
theorem centre_jetArc (hn : 0 < n) (b : ArcGroup k H Q) :
    pointsMap k H (centre Q) (jetArc (ArcGroup.jetPoint b n)) = pointsMap k H (centre Q) b := by
  refine Points.toAlgHom_injective (AlgHom.ext fun x => ?_)
  change PowerSeries.constantCoeff (pointHom (jetArc (ArcGroup.jetPoint b n)) x) =
    PowerSeries.constantCoeff (pointHom b x)
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  exact (coeff_jetArc _ x hn).trans (ArcGroup.jetPoint_coordinate b hn x)

variable (k H) in
/-- The functions on the jets of arcs. -/
abbrev arcJets (n : ℕ) : CommAlgCat.{u} k := .of k (JetAlgebra k H n)

/-- **The products of the loops of a family with arcs**, up to deep arcs. -/
abbrev jetLoops (n : ℕ) (g : LoopGroup k H D) : LoopGroup k H (prodAlgebra D (arcJets k H n)) :=
  mapLoop (prodFst _ _) g * ArcGroup.toLoopGroup k H _ (jetArc (prodSnd D (arcJets k H n)).hom)

theorem mapLoop_jetLoops (d : prodAlgebra D (arcJets k H n) ⟶ Q) (g : LoopGroup k H D) :
    mapLoop d (jetLoops n g) = mapLoop (prodFst _ _ ≫ d) g *
      ArcGroup.toLoopGroup k H _ (jetArc (prodSnd D (arcJets k H n) ≫ d).hom) := by
  refine (map_mul (pointsMap k H (LaurentSeries.mapCoeffAlgHom d.hom)) _ _).trans
    (congrArg (_ * ·) ((map_toLoopGroup d _).trans (congrArg _ (map_jetArc _ _))))

variable (H A D n) in
/-- **The constant term** of the arcs in the products. -/
def jetCentre : withGroup (prodAlgebra A D) H ⟶ prodAlgebra A (prodAlgebra D (arcJets k H n)) :=
  groupPair (prodLift (prodFst _ _) (prodFst _ _ ≫ prodSnd _ _))
    (pointsMap k H (centre _) (jetArc (prodSnd D (arcJets k H n) ≫ prodSnd A _).hom))

/-- The components of a point with values in jets. -/
theorem jetCentre_comp (d : prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ Q) :
    jetCentre H A D n ≫ d = groupPair (prodLift (prodFst _ _ ≫ d) (prodFst _ _ ≫ prodSnd _ _ ≫ d))
      (pointsMap k H (centre Q) (jetArc (prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ d).hom)) := by
  rw [jetCentre, groupPair_comp, map_centre, map_jetArc]
  exact congrArg (groupPair · _) (prodAlgebra_hom_ext (by simp) (by simp))

/-- The point over a given one with the jet of a given arc. -/
def jetPair (n : ℕ) (φ : withGroup (prodAlgebra A D) H ⟶ Q) (b : ArcGroup k H Q) :
    prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ Q :=
  prodLift (prodFst A D ≫ basePart φ) (prodLift (prodSnd A D ≫ basePart φ)
    (CommAlgCat.ofHom (ArcGroup.jetPoint b n)))

theorem jetCentre_jetPair (hn : 0 < n) {φ : withGroup (prodAlgebra A D) H ⟶ Q}
    {b : ArcGroup k H Q} (hb : pointsMap k H (centre Q) b = groupPart φ) :
    jetCentre H A D n ≫ jetPair n φ b = φ := by
  conv_rhs => rw [← groupPair_basePart_groupPart φ, ← hb, ← centre_jetArc hn]
  rw [jetCentre_comp]
  exact congrArg₂ groupPair (prodAlgebra_hom_ext (by simp [jetPair]) (by simp [jetPair]))
    (by simp [jetPair])

theorem basePart_jetCentre_comp (d : prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ Q) :
    basePart (jetCentre H A D n ≫ d) =
      prodLift (prodFst _ _ ≫ d) (prodFst _ _ ≫ prodSnd _ _ ≫ d) := by
  rw [jetCentre_comp, basePart_groupPair]

theorem groupPart_jetCentre_comp (d : prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ Q) :
    groupPart (jetCentre H A D n ≫ d) =
      pointsMap k H (centre Q) (jetArc (prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ d).hom) := by
  rw [jetCentre_comp, groupPart_groupPair]

theorem jetCentre_hom_ext {f g : prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ Q}
    (h : jetCentre H A D n ≫ f = jetCentre H A D n ≫ g)
    (h' : prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ f =
      prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ g) :
    f = g := by
  have h₁ := congrArg basePart h
  rw [basePart_jetCentre_comp, basePart_jetCentre_comp] at h₁
  exact prodAlgebra_hom_ext (by simpa using congrArg (prodFst _ _ ≫ ·) h₁)
    (prodAlgebra_hom_ext (by simpa using congrArg (prodSnd _ _ ≫ ·) h₁) h')

/-- **Small translates by arcs are deformations**, up to a deep arc. -/
theorem exists_jetDeformation (hn : 0 < n) (g : LoopGroup k H D)
    (φ : prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ Q) (w : tangentSpace k H (Q : Type u)⟦X⟧) :
    ∃ (d : prodAlgebra A (prodAlgebra D (arcJets k H n)) ⟶ dual Q) (a : ArcGroup k H (dual Q)),
      d ≫ dualπ Q = φ ∧ prodFst _ _ ≫ d = prodFst _ _ ≫ φ ≫ dualι Q ∧
      (∀ x, ∀ i < n, PowerSeries.coeff i (pointHom a x) =
        PowerSeries.coeff i (pointHom (1 : ArcGroup k H (dual Q)) x)) ∧
      mapLoop (prodSnd _ _ ≫ d) (jetLoops n g) =
        mapLoop (prodSnd _ _ ≫ φ ≫ dualι Q) (jetLoops n g) *
          smallPoint (CommAlgCat.ofHom (LaurentSeries.mapCoeffAlgHom (dualι Q).hom))
            (laurentConst_eps_mul_eps Q)
              (tangentBaseChange (LaurentSeries.ofPowerSeriesAlgHom k Q) w) *
            ArcGroup.toLoopGroup k H _ a ∧
      jetCentre H A D n ≫ d =
        groupDirection (jetCentre H A D n ≫ φ) (tangentBaseChange (centre Q) w) := by
  let φ₀ : arcJets k H n ⟶ Q := prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ φ
  let b : ArcGroup k H (dual Q) := jetArc (φ₀ ≫ dualι Q).hom * smallArc w
  let δ := groupDirection (jetCentre H A D n ≫ φ) (tangentBaseChange (centre Q) w)
  have hb : pointsMap k H (centre (dual Q)) b = groupPart δ := by
    refine Eq.trans ?_ (groupPart_groupPair _ _).symm
    rw [map_mul, centre_smallArc, groupPart_jetCentre_comp]
    exact congrArg (· * _) ((congrArg _ (map_jetArc φ₀.hom (dualι Q).hom).symm).trans
      (map_centre (dualι Q) _).symm)
  have hd : jetCentre H A D n ≫ jetPair n δ b = δ := jetCentre_jetPair hn hb
  have hδ : basePart δ = basePart (jetCentre H A D n ≫ φ) ≫ dualι Q := basePart_groupPair _ _
  rw [basePart_jetCentre_comp] at hδ
  refine ⟨jetPair n δ b, b⁻¹ * jetArc (ArcGroup.jetPoint b n), jetCentre_hom_ext ?_ ?_, ?_,
    fun x i hi => coeff_inv_mul_jetArc b x hi, ?_, hd⟩
  · rw [← Category.assoc, hd, groupDirection_comp]
  · have h : pointsMap k H (PowerSeries.mapAlgHom (dualπ Q).hom) b = jetArc φ₀.hom := by
      rw [map_mul, map_smallArc, mul_one, map_jetArc]
      rfl
    have h₁ : CommAlgCat.ofHom (ArcGroup.jetPoint b n) ≫ dualπ Q = φ₀ :=
      CommAlgCat.hom_ext ((comp_jetPoint (dualπ Q) b).trans (by rw [h, jetPoint_jetArc]))
    refine Eq.trans ?_ h₁
    simp [jetPair]
  · rw [jetPair, prodFst_prodLift, hδ]
    simp
  · have h₁ : prodFst D (arcJets k H n) ≫ prodSnd A _ ≫ jetPair n δ b =
        prodFst _ _ ≫ prodSnd _ _ ≫ φ ≫ dualι Q := by simp [jetPair, hδ]
    have h₂ : prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ jetPair n δ b =
        CommAlgCat.ofHom (ArcGroup.jetPoint b n) := by simp [jetPair]
    rw [mapLoop_jetLoops, mapLoop_jetLoops, h₁, h₂, ← toLoopGroup_smallArc,
      mul_assoc (mapLoop _ g), ← map_mul, mul_assoc, ← map_mul]
    exact congrArg (fun a => _ * ArcGroup.toLoopGroup k H _ a) (mul_inv_cancel_left b _).symm

/-- **The constant term of jets** is a smooth map. -/
theorem smooth_jetCentre [Algebra.Smooth k H] (hn : 0 < n) (hA : Algebra.Smooth k A)
    (hD : Algebra.Smooth k D) : (jetCentre H A D n).hom.toRingHom.Smooth := by
  have hJ : Algebra.Smooth k (arcJets k H n) := JetAlgebra.smooth k H n
  have : Algebra.Smooth k (withGroup (prodAlgebra A D) H) :=
    smooth_prodAlgebra (B := .of k H) (smooth_prodAlgebra hA hD) ‹_›
  have := smooth_prodAlgebra hA (smooth_prodAlgebra hD hJ)
  refine smooth_of_exists_lift _ fun R _ _ I hI a b hb => ?_
  let q : CommAlgCat.of k R ⟶ CommAlgCat.of k (R ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let φ : arcJets k H n ⟶ CommAlgCat.of k (R ⧸ I) := prodSnd D (arcJets k H n) ≫ prodSnd A _ ≫ b
  obtain ⟨χ, hχ⟩ := Algebra.FormallySmooth.comp_surjective k (JetAlgebra k H n) I hI φ.hom
  let c : Points k H R := pointsMap k H (centre R) (jetArc χ)
  let e : Points k H (CommAlgCat.of k R) := groupPart a * c⁻¹
  have hχ' : pointsMap k H (PowerSeries.mapAlgHom q.hom) (jetArc χ) = jetArc φ.hom :=
    (map_jetArc _ _).trans (congrArg jetArc hχ)
  have he : pointsMap k H q.hom e = 1 := by
    have h := congrArg groupPart hb
    rw [groupPart_jetCentre_comp] at h
    have hc : pointsMap k H q.hom c = pointsMap k H q.hom (groupPart a) :=
      (map_centre q _).trans ((congrArg _ hχ').trans h)
    exact (map_mul _ _ _).trans (by rw [map_inv, hc]; exact mul_inv_cancel _)
  have h₁ : jetCentre H A D n ≫ jetPair n a (constantArc e * jetArc χ) = a :=
    jetCentre_jetPair hn (by
      rw [map_mul, centre_constantArc]
      exact inv_mul_cancel_right _ c)
  have h₂ : pointsMap k H (PowerSeries.mapAlgHom q.hom) (constantArc e * jetArc χ) =
      jetArc φ.hom := by
    rw [map_mul, hχ', map_constantArc, he]
    exact (congrArg (· * _) (map_one _)).trans (one_mul _)
  have h₃ : CommAlgCat.ofHom (ArcGroup.jetPoint (constantArc e * jetArc χ) n) ≫ q = φ :=
    CommAlgCat.hom_ext ((comp_jetPoint q _).trans (by rw [h₂, jetPoint_jetArc]))
  refine ⟨_, h₁, jetCentre_hom_ext (by rw [hb, reassoc_of% h₁]) (Eq.trans ?_ h₃)⟩
  simp [jetPair, q]

end Jets

end SatakeTheory.HeckeSlices

end
