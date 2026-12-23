import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.ParameterTransport

/-!
# Transports over an algebra as transports over the ground ring

A transport over `R` on a scheme over `Spec R` gives one over the ground ring along the related
points with the same parameter: the parameter of a point makes its values an algebra over `R`.

## Main definitions

* `DeRhamCrystal.Transport.underBaseTransport`: the transport over the ground ring.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace SatakeTheory.RankOne.DeRhamCrystal

open SatakeTheory.RankOne _root_.DeRhamCrystal

variable {k : Type u} [CommRing k] {R : CommAlgCat.{u} k}
  {Y Z : Over (Spec (CommRingCat.of k))}

/-- The algebra structure over the parameters given by a point. -/
abbrev parameterAlgebra {T : Type u} [CommRing T] [Algebra k T]
    (x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ parameters R) : Algebra R T :=
  (algHomEquivSpec.symm x).toRingHom.toAlgebra

/-- It is over the ground ring. -/
theorem isScalarTower_parameterAlgebra {T : Type u} [CommRing T] [Algebra k T]
    (x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ parameters R) :
    letI := parameterAlgebra x
    IsScalarTower k R T :=
  letI := parameterAlgebra x
  .of_algebraMap_eq fun r => ((algHomEquivSpec.symm x).commutes r).symm

/-- The point of the parameters is that of the structure it gives. -/
theorem left_eq_spec_map {T : Type u} [CommRing T] [Algebra k T]
    (x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ parameters R) :
    letI := parameterAlgebra x
    x.left = Spec.map (CommRingCat.ofHom (algebraMap R T)) :=
  (congrArg (fun m => m.left) (Equiv.apply_symm_apply algHomEquivSpec x)).symm

/-- The structure of a point with given parameter. -/
theorem parameterAlgebra_eq {T : Type u} [CommRing T] [Algebra k T] [inst : Algebra R T]
    (x : (Spec (.of T)).asOver (Spec (.of k)) ⟶ parameters R)
    (h : x.left = Spec.map (CommRingCat.ofHom (algebraMap R T))) : parameterAlgebra x = inst :=
  Algebra.algebra_ext _ _ fun r =>
    congr($(congrArg CommRingCat.Hom.hom (Spec.map_injective ((left_eq_spec_map x).symm.trans h)))
      r)

variable {s : Y ⟶ parameters R} {π : Z ⟶ Y}

variable (s π) in
/-- A point with its parameter. -/
theorem left_comp_eq_spec_map {T : Type u} [CommRing T] [Algebra k T]
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) :
    letI := parameterAlgebra (p ≫ π ≫ s)
    p.left ≫ (π ≫ s).left = Spec.map (CommRingCat.ofHom (algebraMap R T)) :=
  left_eq_spec_map (p ≫ π ≫ s)

variable {Rel : ∀ (T : Type u) [CommRing T] [Algebra k T],
    ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) →
      ((Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) → Prop}
  {RelR : ∀ (T : Type u) [CommRing T] [Algebra R T],
    ((Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) →
      ((Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left) → Prop}
  (hs : ∀ (T : Type u) [CommRing T] [Algebra k T] a b, Rel T a b → a ≫ s = b ≫ s)
  (hR : ∀ (T : Type u) [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T] a b,
    Rel T (underBase R s a) (underBase R s b) → RelR T a b)

include hs in
/-- A related point has the same parameter. -/
theorem left_comp_eq_of_rel {T : Type u} [CommRing T] [Algebra k T]
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y} (h : Rel T (p ≫ π) b) :
    letI := parameterAlgebra (p ≫ π ≫ s)
    b.left ≫ s.left = Spec.map (CommRingCat.ofHom (algebraMap R T)) := by
  let := parameterAlgebra (p ≫ π ≫ s)
  exact (congrArg (fun m => m.left) ((hs T _ _ h).symm.trans (Category.assoc _ _ _))).trans
    (left_eq_spec_map (p ≫ π ≫ s))

include hR in
/-- Related points over the ground ring are related over the parameters. -/
theorem rel_of_underBase {T : Type u} [CommRing T] [Algebra k T] [Algebra R T]
    [IsScalarTower k R T]
    {p : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left}
    {b : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left}
    (h : Rel T (underBase R (π ≫ s) p ≫ π) (underBase R s b)) :
    RelR T (p ≫ overBaseMap s π) b :=
  hR T _ _ ((underBase_comp_overBaseMap s π p).symm ▸ h)

/-- The value over the ground ring of a transport over the parameters. -/
def Transport.underValue (τ : Transport (overBaseMap s π) RelR) {T : Type u} [CommRing T]
    [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
    (b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y) (h : Rel T (p ≫ π) b) :
    (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z :=
  letI := parameterAlgebra (p ≫ π ≫ s)
  haveI := isScalarTower_parameterAlgebra (p ≫ π ≫ s)
  underBase R (π ≫ s)
    (τ.map (overBase R (π ≫ s) p (left_comp_eq_spec_map s π p))
      (overBase R s b (left_comp_eq_of_rel hs h))
      (rel_of_underBase hR (by
        rwa [show underBase R (π ≫ s) (overBase R (π ≫ s) p (left_comp_eq_spec_map s π p)) = p from
          Over.OverMorphism.ext rfl, show underBase R s (overBase R s b (left_comp_eq_of_rel hs h))
          = b from Over.OverMorphism.ext rfl])))

/-- The value computed with any compatible structure. -/
theorem Transport.underValue_left (τ : Transport (overBaseMap s π) RelR) {T : Type u}
    [CommRing T] [Algebra k T] [inst : Algebra R T] [IsScalarTower k R T]
    (pR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
    (bR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left)
    (h : RelR T (pR ≫ overBaseMap s π) bR) (h') :
    (τ.underValue hs hR (underBase R (π ≫ s) pR) (underBase R s bR) h').left =
      (τ.map pR bR h).left := by
  have e : parameterAlgebra (underBase R (π ≫ s) pR ≫ π ≫ s) = inst :=
    parameterAlgebra_eq _ (Over.w pR)
  exact (underBase_left R (π ≫ s) _).trans (τ.map_left_congr e
    ((overBase_left R (π ≫ s) _ _).trans (underBase_left R (π ≫ s) pR))
    ((overBase_left R s _ _).trans (underBase_left R s bR)))

/-- The value computed with any compatible lift of the points. -/
theorem Transport.underValue_left_of_eq (τ : Transport (overBaseMap s π) RelR) {T : Type u}
    [CommRing T] [Algebra k T] [Algebra R T] [IsScalarTower k R T]
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y} (h : Rel T (p ≫ π) b)
    {pR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left}
    {bR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left}
    (hp : underBase R (π ≫ s) pR = p) (hb : underBase R s bR = b) :
    ∃ hr : RelR T (pR ≫ overBaseMap s π) bR,
      (τ.underValue hs hR p b h).left = (τ.map pR bR hr).left := by
  subst hp hb
  exact ⟨rel_of_underBase hR h, τ.underValue_left hs hR pR bR _ h⟩

include hs in
/-- A point and a related one lift to the parameters of the first. -/
theorem exists_lifts {T : Type u} [CommRing T] [Algebra k T]
    {p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z}
    {b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Y} (h : Rel T (p ≫ π) b) :
    ∃ (_ : Algebra R T) (_ : IsScalarTower k R T)
      (pR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk (π ≫ s).left)
      (bR : (Spec (.of T)).asOver (Spec (.of R)) ⟶ Over.mk s.left),
      underBase R (π ≫ s) pR = p ∧ underBase R s bR = b := by
  let := parameterAlgebra (p ≫ π ≫ s)
  have := isScalarTower_parameterAlgebra (p ≫ π ≫ s)
  exact ⟨_, this, overBase R _ p (left_comp_eq_spec_map s π p),
    overBase R _ b (left_comp_eq_of_rel hs h), Over.OverMorphism.ext rfl, Over.OverMorphism.ext rfl⟩

/-- The values lie over their points. -/
theorem Transport.underValue_proj (τ : Transport (overBaseMap s π) RelR) {T : Type u}
    [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b)
    (h : Rel T (p ≫ π) b) : τ.underValue hs hR p b h ≫ π = b := by
  obtain ⟨_, _, pR, bR, hp, hb⟩ := exists_lifts (s := s) hs h
  obtain ⟨hr, e⟩ := τ.underValue_left_of_eq hs hR h hp hb
  refine Over.OverMorphism.ext ((congrArg (· ≫ π.left) e).trans ?_)
  exact (congrArg (fun m => m.left) (τ.map_proj pR bR hr)).trans (congrArg (fun m => m.left) hb)

/-- The values are natural in the algebra. -/
theorem Transport.spec_comp_underValue (τ : Transport (overBaseMap s π) RelR) {T T' : Type u}
    [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b) (h : Rel T (p ≫ π) b) (h') :
    algHomEquivSpec φ ≫ τ.underValue hs hR p b h =
      τ.underValue hs hR (algHomEquivSpec φ ≫ p) (algHomEquivSpec φ ≫ b) h' := by
  obtain ⟨_, _, pR, bR, hp, hb⟩ := exists_lifts (s := s) hs h
  let : Algebra R T' := (φ.toRingHom.comp (algebraMap R T)).toAlgebra
  have : IsScalarTower k R T' := .of_algebraMap_eq fun r =>
    ((congrArg φ (IsScalarTower.algebraMap_apply k R T r)).symm.trans (φ.commutes r)).symm
  let φR : T →ₐ[R] T' := { φ.toRingHom with commutes' := fun _ => rfl }
  have hφ : φR.restrictScalars k = φ := AlgHom.ext fun _ => rfl
  obtain ⟨hr, e⟩ := τ.underValue_left_of_eq hs hR h hp hb
  obtain ⟨hr', e'⟩ := τ.underValue_left_of_eq hs hR h'
    (pR := algHomEquivSpec φR ≫ pR) (bR := algHomEquivSpec φR ≫ bR)
    (by rw [underBase_spec_comp, hφ, hp]) (by rw [underBase_spec_comp, hφ, hb])
  refine Over.OverMorphism.ext (Eq.trans ?_ e'.symm)
  exact (congrArg ((algHomEquivSpec φ).left ≫ ·) e).trans
    (congrArg (fun m => m.left) (τ.comp_map φR pR bR hr hr'))

/-- Over the same point nothing moves. -/
theorem Transport.underValue_self (τ : Transport (overBaseMap s π) RelR) {T : Type u}
    [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z)
    (h : Rel T (p ≫ π) (p ≫ π)) : τ.underValue hs hR p (p ≫ π) h = p := by
  obtain ⟨_, _, pR, bR, hp, hb⟩ := exists_lifts (s := s) hs h
  obtain ⟨hr, e⟩ := τ.underValue_left_of_eq hs hR h hp
    (bR := pR ≫ overBaseMap s π) (by rw [underBase_comp_overBaseMap, hp])
  exact Over.OverMorphism.ext (e.trans ((congrArg (fun m => m.left) (τ.map_self pR hr)).trans
    (congrArg (fun m => m.left) hp)))

/-- The values are transitive. -/
theorem Transport.underValue_underValue (τ : Transport (overBaseMap s π) RelR) {T : Type u}
    [CommRing T] [Algebra k T] (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ Z) (b b')
    (h : Rel T (p ≫ π) b) (h') (h'') :
    τ.underValue hs hR (τ.underValue hs hR p b h) b' h' = τ.underValue hs hR p b' h'' := by
  obtain ⟨_, _, pR, bR, hp, hb⟩ := exists_lifts (s := s) hs h
  obtain ⟨bR', hb'⟩ : ∃ bR', underBase R s bR' = b' := by
    have e := (hs T _ _ h'').symm.trans ((Category.assoc p π s).trans
      (congrArg (· ≫ π ≫ s) hp.symm))
    exact ⟨overBase R s b' ((congrArg (fun m => m.left) e).trans (Over.w pR)),
      Over.OverMorphism.ext rfl⟩
  obtain ⟨hr, e⟩ := τ.underValue_left_of_eq hs hR h hp hb
  obtain ⟨hr'', e''⟩ := τ.underValue_left_of_eq hs hR h'' hp hb'
  obtain ⟨hr', e'⟩ := τ.underValue_left_of_eq hs hR h' (pR := τ.map pR bR hr)
    (Over.OverMorphism.ext e.symm) hb'
  exact Over.OverMorphism.ext (e'.trans ((congrArg (fun m => m.left)
    (τ.map_map pR bR bR' hr hr' hr'')).trans e''.symm))

/-- A transport over the parameters gives one over the ground ring. -/
def Transport.underBaseTransport (τ : Transport (overBaseMap s π) RelR) : Transport π Rel where
  map := τ.underValue hs hR
  map_proj := τ.underValue_proj hs hR
  comp_map := τ.spec_comp_underValue hs hR
  map_self := τ.underValue_self hs hR
  map_map := τ.underValue_underValue hs hR

end SatakeTheory.RankOne.DeRhamCrystal
