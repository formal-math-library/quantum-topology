import Canon.Lemmas.ClassicalLanglands.Torsor.AffinePointsDescent
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystems.FieldPoints.CarriedPoints

/-!
# Descent of torsors given at the classical points

Torsors on `Spec (R ⊗ B)` given functorially at the classical points `(B, x)` of a smooth
separated curve `X` come from one torsor `P` on `X × Spec R`: a point of `X × Spec R` with values
in an algebra is close to the image of a classical point, and the torsors of two such agree.
Since they only see points up to closeness, `P` has a transport along close points with constant
parameter, equivariant and given on the classical points by the maps of the torsors.

## Main results

* `LanglandsStatement.PointwiseTorsors.exists_transport`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits AlgebraicGeometry Opposite
open DerivedGeometry SatakeTheory.RankOne.DerivedGeometry DeRhamCrystal
  SatakeTheory.RankOne.DeRhamCrystal
open scoped TensorProduct

namespace SatakeTheory.RankOne.LanglandsStatement

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] {R : CommAlgCat.{u} k} {T : Type u} [CommRing T]
  [Algebra k T]

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- The parameter of a point. -/
abbrev pointParameter (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) : R →ₐ[k] T :=
  algHomEquivSpec.symm (c ≫ snd _ _)

omit [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] in
/-- Parameters are natural in the algebra of values. -/
theorem pointParameter_comp {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    {c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (h : algHomEquivSpec φ ≫ c = c') : pointParameter c' = φ.comp (pointParameter c) :=
  algHomEquivSpec.injective (by
    rw [Equiv.apply_symm_apply, algHomEquivSpec_comp, Equiv.apply_symm_apply, ← h,
      Category.assoc])

/-- A classical point under a point with parameters, chosen. -/
def chosenPoint (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) : ReductionPoint X :=
  (exists_isClose_pointLift (c ≫ fst _ _)).choose

/-- Its map. -/
def chosenHom (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) :
    (chosenPoint c).1.obj →ₐ[k] T :=
  (exists_isClose_pointLift (c ≫ fst _ _)).choose_spec.choose

/-- It is close to the point. -/
theorem isClose_chosenHom (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) :
    IsClose (algHomEquivSpec (chosenHom c) ≫ pointLift (chosenPoint c)) (c ≫ fst _ _) :=
  (exists_isClose_pointLift (c ≫ fst _ _)).choose_spec.choose_spec

/-- The chosen points of a point and of its image have close images. -/
theorem isClose_chosenHom_comp {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    {c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (h : algHomEquivSpec φ ≫ c = c') :
    IsClose (algHomEquivSpec (chosenHom c') ≫ pointLift (chosenPoint c'))
      (algHomEquivSpec (φ.comp (chosenHom c)) ≫ pointLift (chosenPoint c)) := by
  have e := (isClose_chosenHom c).comp φ
  rw [← algHomEquivSpec_comp_assoc, ← Category.assoc, h] at e
  exact (isClose_chosenHom c').trans e.symm

namespace PointwiseTorsors

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] (F : PointwiseTorsors X G R)

/-- The torsor at a point with parameters. -/
abbrev atPoint (T : Type u) [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) :
    SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k))) :=
  (F.obj (chosenPoint c)).pullback (algHomEquivSpec (valuesHom (pointParameter c) (chosenHom c)))

/-- Points of the torsor at a point are known by their images. -/
theorem atPoint_hom_ext {c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    {N : Over (Spec (CommRingCat.of k))} {a b : N ⟶ (F.atPoint T c).tot}
    (h : a ≫ (F.obj _).pullbackFst _ = b ≫ (F.obj _).pullbackFst _)
    (h' : a ≫ (F.atPoint T c).proj = b ≫ (F.atPoint T c).proj) : a = b :=
  ((F.obj _).isPullback_pullbackFst _).hom_ext h h'

/-- The torsors at points have maps that carry points. -/
theorem exists_atPointMap {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R)
    (c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R)
    (h : algHomEquivSpec φ ≫ c = c') :
    ∃ μ : SchemeTorsor.MapOver (algHomEquivSpec φ) (F.atPoint T' c') (F.atPoint T c),
      F.IsCarried (pointParameter c') (chosenHom c') (φ.comp (chosenHom c))
        (F.atPoint T' c').proj ((F.obj _).pullbackFst _) (μ.hom ≫ (F.obj _).pullbackFst _) := by
  obtain ⟨m, hm⟩ := F.exists_mapOver_isCarried (SchemeTorsor.MapOver.ofPullback _ _)
    (isClose_chosenHom_comp φ h)
  refine ⟨(SchemeTorsor.MapOver.ofPullback _ _).lift m _ ?_, ?_⟩
  · rw [← algHomEquivSpec_comp, comp_valuesHom, pointParameter_comp φ h]
  · exact Eq.mpr (congrArg (F.IsCarried _ _ _ _ _)
      (SchemeTorsor.MapOver.lift_hom_fst _ _ _ _)) hm

/-- The maps of the torsors at points compose. -/
theorem exists_atPoint_functorial :
    ∃ μ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
        (φ : T →ₐ[k] T') (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R)
        (c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R),
        algHomEquivSpec φ ≫ c = c' →
          SchemeTorsor.MapOver (algHomEquivSpec φ) (F.atPoint T' c') (F.atPoint T c),
      SchemeTorsor.IsFunctorial F.atPoint @μ ∧
        ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
          (φ : T →ₐ[k] T') (c c') (h : algHomEquivSpec φ ≫ c = c'),
          F.IsCarried (pointParameter c') (chosenHom c') (φ.comp (chosenHom c))
            (F.atPoint T' c').proj ((F.obj _).pullbackFst _)
              ((μ φ c c' h).hom ≫ (F.obj _).pullbackFst _) := by
  obtain ⟨μ, hμ⟩ : ∃ μ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
      (φ : T →ₐ[k] T') (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R)
      (c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R),
      algHomEquivSpec φ ≫ c = c' →
        SchemeTorsor.MapOver (algHomEquivSpec φ) (F.atPoint T' c') (F.atPoint T c),
      ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
        (φ : T →ₐ[k] T') (c c') (h : algHomEquivSpec φ ≫ c = c'),
        F.IsCarried (pointParameter c') (chosenHom c') (φ.comp (chosenHom c))
          (F.atPoint T' c').proj ((F.obj _).pullbackFst _)
            ((μ φ c c' h).hom ≫ (F.obj _).pullbackFst _) :=
    ⟨fun φ c c' h => (F.exists_atPointMap φ c c' h).choose,
      fun φ c c' h => (F.exists_atPointMap φ c c' h).choose_spec⟩
  refine ⟨@μ, fun {T T' T''} _ _ _ _ _ _ φ ψ c c' c'' h h' h'' => ?_, @hμ⟩
  refine F.atPoint_hom_ext ?_ ?_
  · have h₁ := (hμ φ c c' h).comp ψ (μ ψ c' c'' h').hom (F.atPoint T'' c'').proj
      (μ ψ c' c'' h').isPullback.w
    rw [← pointParameter_comp ψ h', ← Category.assoc] at h₁
    exact ((hμ ψ c' c'' h').trans h₁).unique (hμ (ψ.comp φ) c c'' h'')
  · rw [Category.assoc, (μ φ c c' h).isPullback.w, reassoc_of% (μ ψ c' c'' h').isPullback.w,
      (μ (ψ.comp φ) c c'' h'').isPullback.w, algHomEquivSpec_comp]

variable {P : SchemeTorsor G (X ⊗ parameters R)}
  (e : ∀ (T : Type u) [CommRing T] [Algebra k T]
    (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R),
      SchemeTorsor.MapOver c (F.atPoint T c) P)

/-- A point of `P` that a point of the torsor at a classical point under its base gives. -/
def IsPlaced (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) {x : ReductionPoint X}
    (β : x.1.obj →ₐ[k] T) {N : Over (Spec (CommRingCat.of k))}
    (g : N ⟶ (Spec (.of T)).asOver (Spec (.of k))) (w : N ⟶ (F.obj x).tot) (p : N ⟶ P.tot) :
    Prop :=
  ∃ s : N ⟶ (F.atPoint T c).tot, s ≫ (F.atPoint T c).proj = g ∧
    F.IsCarried (pointParameter c) (chosenHom c) β g (s ≫ (F.obj _).pullbackFst _) w ∧
      s ≫ (e T c).hom = p

variable {F e} {c b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
  {x x' : ReductionPoint X} {β : x.1.obj →ₐ[k] T} {β' : x'.1.obj →ₐ[k] T}
  {N : Over (Spec (CommRingCat.of k))} {g : N ⟶ (Spec (.of T)).asOver (Spec (.of k))}
  {w : N ⟶ (F.obj x).tot} {w' : N ⟶ (F.obj x').tot} {p : N ⟶ P.tot}

/-- The point given lies over its base. -/
theorem IsPlaced.proj (h : F.IsPlaced e c β g w p) : p ≫ P.proj = g ≫ c := by
  obtain ⟨s, hs, -, rfl⟩ := h
  rw [Category.assoc, (e T c).isPullback.w, reassoc_of% hs]

/-- A carried point gives the same point. -/
theorem IsPlaced.carried (h : F.IsPlaced e c β g w p)
    (h' : F.IsCarried (pointParameter c) β β' g w w') : F.IsPlaced e c β' g w' p := by
  obtain ⟨s, hs, hc, hp⟩ := h
  exact ⟨s, hs, hc.trans h', hp⟩

/-- Two points of torsors that give one point are carried to each other. -/
theorem IsPlaced.isCarried (h : F.IsPlaced e c β g w p) (h' : F.IsPlaced e c β' g w' p) :
    F.IsCarried (pointParameter c) β β' g w w' := by
  obtain ⟨s, hs, hc, hp⟩ := h
  obtain ⟨s', hs', hc', hp'⟩ := h'
  obtain rfl : s = s' :=
    (e T c).isPullback.hom_ext (hp.trans hp'.symm) (hs.trans hs'.symm)
  exact hc.symm.trans hc'

/-- A point of a torsor gives one point. -/
theorem IsPlaced.unique (h : F.IsPlaced e c β g w p) {p' : N ⟶ P.tot}
    (h' : F.IsPlaced e c β g w p') : p = p' := by
  obtain ⟨s, hs, hc, rfl⟩ := h
  obtain ⟨s', hs', hc', rfl⟩ := h'
  rw [((F.obj _).isPullback_pullbackFst _).hom_ext (hc.symm.unique hc'.symm)
    (hs.trans hs'.symm)]

/-- Giving points commutes with the action. -/
theorem IsPlaced.act (h : F.IsPlaced e c β g w p) (a : N ⟶ G) :
    F.IsPlaced e c β g (lift w a ≫ (F.obj x).act) (lift p a ≫ P.act) := by
  obtain ⟨s, hs, hc, rfl⟩ := h
  refine ⟨lift s a ≫ (F.atPoint T c).act, ?_, ?_, ?_⟩
  · rw [Category.assoc, (F.atPoint T c).act_proj, lift_fst_assoc, hs]
  · have e' : (lift s a ≫ (F.atPoint T c).act) ≫ (F.obj (chosenPoint c)).pullbackFst
        (algHomEquivSpec (valuesHom (pointParameter c) (chosenHom c))) =
        lift (s ≫ (F.obj (chosenPoint c)).pullbackFst _) a ≫ (F.obj _).act := by
      rw [Category.assoc, SchemeTorsor.act_pullbackFst, comp_lift_assoc]
      simp
    rw [e']
    exact hc.act a
  · rw [Category.assoc, (e T c).act_hom, comp_lift_assoc]
    simp

variable (F e) in
/-- Every point of `P` is given by one of the torsor at a classical point under its base. -/
theorem exists_isPlaced (hβ : IsClose (algHomEquivSpec β ≫ pointLift x) (c ≫ fst _ _))
    (p : N ⟶ P.tot) (hp : p ≫ P.proj = g ≫ c) : ∃ w, F.IsPlaced e c β g w p := by
  let s := (e T c).isPullback.lift p g hp
  obtain ⟨w, hw⟩ := F.exists_isCarried (β := chosenHom c) (β' := β) (ρ := pointParameter c)
    ((isClose_chosenHom c).trans hβ.symm) (g := g) (s ≫ (F.obj _).pullbackFst _) (by
      rw [Category.assoc, SchemeTorsor.pullbackFst_proj, ← Category.assoc, IsPullback.lift_snd])
  exact ⟨w, s, IsPullback.lift_snd _ _ _ _, hw, IsPullback.lift_fst _ _ _ _⟩

variable (F e) in
/-- Every point of the torsor at a classical point gives one of `P`. -/
theorem exists_isPlaced_of_point (hβ : IsClose (algHomEquivSpec β ≫ pointLift x) (c ≫ fst _ _))
    (w : N ⟶ (F.obj x).tot)
    (hw : w ≫ (F.obj x).proj = g ≫ algHomEquivSpec (valuesHom (pointParameter c) β)) :
    ∃ p, F.IsPlaced e c β g w p := by
  obtain ⟨w₀, hw₀⟩ := F.exists_isCarried (β' := chosenHom c)
    (hβ.trans (isClose_chosenHom c).symm) w hw
  let s := ((F.obj _).isPullback_pullbackFst _).lift w₀ g hw₀.proj
  exact ⟨s ≫ (e T c).hom, s, IsPullback.lift_snd _ _ _ _,
    (congrArg (F.IsCarried _ _ _ _ · w) (IsPullback.lift_fst _ _ _ _)).mpr hw₀.symm, rfl⟩

variable (F e) in
/-- A torsor that maps to the one at a classical point maps to `P`. -/
theorem exists_mapOver_isPlaced {W : SchemeTorsor G ((Spec (.of T)).asOver (Spec (.of k)))}
    (m : SchemeTorsor.MapOver (algHomEquivSpec (valuesHom (pointParameter c) β)) W (F.obj x))
    (hβ : IsClose (algHomEquivSpec β ≫ pointLift x) (c ≫ fst _ _)) :
    ∃ E : SchemeTorsor.MapOver c W P, F.IsPlaced e c β W.proj m.hom E.hom := by
  obtain ⟨m', hm⟩ := F.exists_mapOver_isCarried m (hβ.trans (isClose_chosenHom c).symm)
  obtain ⟨n, hn⟩ : ∃ n : SchemeTorsor.MapOver (𝟙 _) W (F.atPoint T c),
      n.hom ≫ (F.obj _).pullbackFst _ = m'.hom :=
    ⟨(SchemeTorsor.MapOver.ofPullback _ _).lift m' (𝟙 _) (Category.id_comp _),
      SchemeTorsor.MapOver.lift_hom_fst _ _ _ _⟩
  refine ⟨n.compOver (e T c) (Category.id_comp _), n.hom, ?_, hn ▸ hm.symm, rfl⟩
  rw [n.isPullback.w, Category.comp_id]

section Descended

variable {μ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R)
    (c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R),
    algHomEquivSpec φ ≫ c = c' →
      SchemeTorsor.MapOver (algHomEquivSpec φ) (F.atPoint T' c') (F.atPoint T c)}
  (hμ : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (c c') (h : algHomEquivSpec φ ≫ c = c'),
    F.IsCarried (pointParameter c') (chosenHom c') (φ.comp (chosenHom c))
      (F.atPoint T' c').proj ((F.obj _).pullbackFst _)
        ((μ φ c c' h).hom ≫ (F.obj _).pullbackFst _))
  (he : ∀ {T T' : Type u} [CommRing T] [Algebra k T] [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') (c : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R) (c')
    (h : algHomEquivSpec φ ≫ c = c'), (μ φ c c' h).hom ≫ (e T c).hom = (e T' c').hom)

include hμ he in
/-- Giving points is natural. -/
theorem IsPlaced.comp (h : F.IsPlaced e c β g w p) {T' : Type u} [CommRing T'] [Algebra k T']
    (φ : T →ₐ[k] T') {c' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (hcc : algHomEquivSpec φ ≫ c = c') {N' : Over (Spec (CommRingCat.of k))} (l : N' ⟶ N)
    (g' : N' ⟶ (Spec (.of T')).asOver (Spec (.of k))) (hl : l ≫ g = g' ≫ algHomEquivSpec φ) :
    F.IsPlaced e c' (φ.comp β) g' (l ≫ w) (l ≫ p) := by
  obtain ⟨s, hs, hc, rfl⟩ := h
  obtain ⟨s', h₁, h₂⟩ := (μ φ c c' hcc).isPullback.exists_lift (l ≫ s) g'
    (by rw [Category.assoc, hs, hl])
  refine ⟨s', h₂, ?_, ?_⟩
  · have k₁ := (hμ φ c c' hcc).comp (AlgHom.id k T') s' g'
      (by rw [h₂, algHomEquivSpec_id, Category.comp_id])
    rw [AlgHom.id_comp, AlgHom.id_comp, AlgHom.id_comp, ← Category.assoc s' (μ φ c c' hcc).hom, h₁,
      Category.assoc] at k₁
    have k₂ := hc.comp φ l g' hl
    rw [← pointParameter_comp φ hcc] at k₂
    exact k₁.trans k₂
  · rw [← he φ c c' hcc, ← Category.assoc, h₁, Category.assoc]

variable (F e) in
/-- Points of `P` over close points that are given by the same point of a torsor. -/
def IsMoved (c b : (Spec (.of T)).asOver (Spec (.of k)) ⟶ X ⊗ parameters R)
    (p p' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) : Prop :=
  ∃ (x : ReductionPoint X) (β : x.1.obj →ₐ[k] T) (w : _ ⟶ (F.obj x).tot),
    F.IsPlaced e c β (𝟙 _) w p ∧ F.IsPlaced e b β (𝟙 _) w p'

/-- Moved points are unique. -/
theorem IsMoved.unique {q q' q'' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    (hcb : pointParameter c = pointParameter b) (h : F.IsMoved e c b q q')
    (h' : F.IsMoved e c b q q'') : q' = q'' := by
  obtain ⟨x, β, w, hw, hw'⟩ := h
  obtain ⟨x₁, β₁, w₁, hw₁, hw₁'⟩ := h'
  exact (hw'.carried (hcb ▸ hw.isCarried hw₁)).unique hw₁'

variable (F e) in
/-- Points move to all close points with the same parameter. -/
theorem exists_isMoved {q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} (hq : q ≫ P.proj = c)
    (h : IsParameterClose T c b) : ∃ q', F.IsMoved e c b q q' := by
  obtain ⟨x, β, hβ⟩ := exists_isClose_pointLift (c ≫ fst _ _)
  obtain ⟨w, hw⟩ := F.exists_isPlaced e hβ q (g := 𝟙 _) (by rw [hq, Category.id_comp])
  have hcb : pointParameter c = pointParameter b := congrArg algHomEquivSpec.symm h.2
  have hproj : w ≫ (F.obj x).proj = 𝟙 _ ≫ algHomEquivSpec (valuesHom (pointParameter b) β) := by
    obtain ⟨s, -, hs, -⟩ := hw
    exact hcb ▸ hs.proj
  obtain ⟨q', hq'⟩ := F.exists_isPlaced_of_point e (hβ.trans h.1) w hproj
  exact ⟨q', x, β, w, hw, hq'⟩

include hμ he in
/-- Moving is natural. -/
theorem IsMoved.comp {q q' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot}
    (h : F.IsMoved e c b q q') {T' : Type u} [CommRing T'] [Algebra k T'] (φ : T →ₐ[k] T')
    {c' b' : (Spec (.of T')).asOver (Spec (.of k)) ⟶ X ⊗ parameters R}
    (hc : algHomEquivSpec φ ≫ c = c') (hb : algHomEquivSpec φ ≫ b = b') :
    F.IsMoved e c' b' (algHomEquivSpec φ ≫ q) (algHomEquivSpec φ ≫ q') := by
  obtain ⟨x, β, w, hw, hw'⟩ := h
  exact ⟨x, φ.comp β, _, hw.comp hμ he φ hc _ _ (by simp),
    hw'.comp hμ he φ hb _ _ (by simp)⟩

end Descended

variable (F) in
/-- **Torsors at the classical points give a torsor with an equivariant transport**, that on the
classical points is given by their maps. -/
theorem exists_transport [IsAffineHom G.hom] :
    ∃ (P : SchemeTorsor G (X ⊗ parameters R))
      (τ : Transport P.proj fun T _ _ a b => IsParameterClose T a b)
      (E : ∀ x, SchemeTorsor.MapOver (parameterLift x R) (F.obj x) P),
      (∀ {T : Type u} [CommRing T] [Algebra k T]
        (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot)
        (a : (Spec (.of T)).asOver (Spec (.of k)) ⟶ G) (b) (h : IsParameterClose T (p ≫ P.proj) b)
        (h'), τ.map (lift p a ≫ P.act) b h' = lift (τ.map p b h) a ≫ P.act) ∧
      ∀ {x y : ReductionPoint X} (f : x ⟶ y) {T : Type u} [CommRing T] [Algebra k T]
        (q : (Spec (.of T)).asOver (Spec (.of k)) ⟶ (F.obj y).tot) (h),
        τ.map (q ≫ (E y).hom) ((q ≫ (F.map f).hom) ≫ (F.obj x).proj ≫ parameterLift x R) h =
          (q ≫ (F.map f).hom) ≫ (E x).hom := by
  obtain ⟨μ, hμf, hμ⟩ := F.exists_atPoint_functorial
  have : IsSeparated (parameters R).hom :=
    inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))
  have : IsSeparated (X ⊗ parameters R).hom := by
    rw [Over.tensorObj_hom]
    infer_instance
  obtain ⟨P, e, he⟩ := SchemeTorsor.exists_of_affinePoints (U := F.atPoint) (μ := @μ) hμf
  have hpar : ∀ x : ReductionPoint X, pointParameter (parameterLift x R) =
      (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] x.1.obj) := fun x =>
    (congrArg algHomEquivSpec.symm (lift_snd _ _)).trans (Equiv.symm_apply_apply _ _)
  have hE : ∀ x : ReductionPoint X, ∃ E : SchemeTorsor.MapOver (parameterLift x R) (F.obj x) P,
      F.IsPlaced e (parameterLift x R) (Algebra.TensorProduct.includeRight :
        x.1.obj →ₐ[k] R ⊗[k] x.1.obj) (F.obj x).proj (𝟙 _) E.hom := fun x =>
    F.exists_mapOver_isPlaced e (SchemeTorsor.MapOver.idMap _ (by
      rw [hpar x]
      exact (congrArg algHomEquivSpec (valuesHom_eq (AlgHom.id k _))).trans algHomEquivSpec_id))
      (congrArg (_ ≫ ·) (lift_fst _ _).symm)
  choose E hE using hE
  have hmove : ∀ (T : Type u) [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) b (_ : IsParameterClose T (p ≫ P.proj) b),
      ∃ p', F.IsMoved e (p ≫ P.proj) b p p' := fun T _ _ p b h => F.exists_isMoved e rfl h
  choose v hv using hmove
  have huniq : ∀ {T : Type u} [CommRing T] [Algebra k T]
      {p p' : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot} {b}
      (h : IsParameterClose T (p ≫ P.proj) b), F.IsMoved e (p ≫ P.proj) b p p' → v T p b h = p' :=
    fun {T} _ _ p p' b h h' => (hv T p b h).unique (congrArg algHomEquivSpec.symm h.2) h'
  have hproj : ∀ {T : Type u} [CommRing T] [Algebra k T]
      (p : (Spec (.of T)).asOver (Spec (.of k)) ⟶ P.tot) b (h : IsParameterClose T (p ≫ P.proj) b),
      v T p b h ≫ P.proj = b := fun {T} _ _ p b h => by
    obtain ⟨x, β, w, -, hw⟩ := hv T p b h
    rw [hw.proj, Category.id_comp]
  refine ⟨P, {
    map := fun {T} _ _ p b h => v T p b h
    map_proj := fun p b h => hproj p b h
    comp_map := fun φ p b h h' => (huniq h' ((hv _ p b h).comp hμ he φ
      (Category.assoc _ _ _).symm rfl)).symm
    map_self := fun p h => by
      obtain ⟨x, β, hβ⟩ := exists_isClose_pointLift ((p ≫ P.proj) ≫ fst _ _)
      obtain ⟨w, hw⟩ := F.exists_isPlaced e hβ p (g := 𝟙 _) (Category.id_comp _).symm
      exact huniq h ⟨x, β, w, hw, hw⟩
    map_map := fun {T} _ _ p b b' h h' h'' => by
      refine (huniq h'' ?_).symm
      obtain ⟨x, β, w, hw, hw'⟩ := hv T p b h
      obtain ⟨x₁, β₁, w₁, hw₁, hw₁'⟩ := hv T (v T p b h) b' h'
      refine ⟨x₁, β₁, w₁, hw.carried ?_, hw₁'⟩
      have hb : pointParameter (p ≫ P.proj) = pointParameter b := congrArg algHomEquivSpec.symm h.2
      rw [hproj p b h] at hw₁
      exact hb ▸ hw'.isCarried hw₁ }, E, fun {T} _ _ p a b h h' => huniq h' ?_,
    fun {x y} f {T} _ _ q h => huniq h ?_⟩
  · obtain ⟨x, β, w, hw, hw'⟩ := hv T p b h
    have hp : (lift p a ≫ P.act) ≫ P.proj = p ≫ P.proj := by
      rw [Category.assoc, P.act_proj, lift_fst_assoc]
    exact ⟨x, β, _, hp.symm ▸ hw.act a, hw'.act a⟩
  · obtain ⟨ψ, hψ⟩ := algHomEquivSpec.surjective (q ≫ (F.obj y).proj)
    let ψ' := ψ.comp (Algebra.TensorProduct.map (AlgHom.id k R) f.1.hom.hom)
    have hψ' : algHomEquivSpec ψ' = (q ≫ (F.map f).hom) ≫ (F.obj x).proj := by
      rw [Category.assoc, (F.map f).isPullback.w, ← Category.assoc, ← hψ, algHomEquivSpec_comp]
    have hq : algHomEquivSpec ψ ≫ parameterLift y R = (q ≫ (E y).hom) ≫ P.proj := by
      rw [Category.assoc, (E y).isPullback.w, reassoc_of% hψ]
    have hq' : algHomEquivSpec ψ' ≫ parameterLift x R =
        (q ≫ (F.map f).hom) ≫ (F.obj x).proj ≫ parameterLift x R := by
      rw [hψ']
      exact Category.assoc _ _ _
    have hy := (hE y).comp hμ he ψ hq q (𝟙 _) (by rw [hψ, Category.id_comp])
    have hx := (hE x).comp hμ he ψ' hq' (q ≫ (F.map f).hom) (𝟙 _) (by rw [hψ', Category.id_comp])
    rw [Category.comp_id] at hy hx
    have hR : ψ'.comp (Algebra.TensorProduct.includeRight : x.1.obj →ₐ[k] R ⊗[k] x.1.obj) =
        (ψ.comp Algebra.TensorProduct.includeRight).comp f.1.hom.hom :=
      AlgHom.ext fun b => by simp [ψ']
    have hL : ψ'.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] x.1.obj) =
        ψ.comp (Algebra.TensorProduct.includeLeft : R →ₐ[k] R ⊗[k] y.1.obj) :=
      AlgHom.ext fun r => by simp [ψ']
    rw [hR] at hx
    refine ⟨y, _, q, hy, hx.carried ?_⟩
    rw [pointParameter_comp ψ' hq', hpar x, hL]
    exact isCarried_map f _ q (by rw [valuesHom_eq, hψ, Category.id_comp])

end PointwiseTorsors

end SatakeTheory.RankOne.LanglandsStatement

end
