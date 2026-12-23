import Canon.LanglandsStatement.Hecke.Stack
import Canon.LanglandsStatement.SatakeFunctor.PuncturedDiscRing

/-!
# Points of the Hecke stack of torsors with a common restriction

Two torsors on one base under one torsor on another base are isomorphic on every scheme over both
bases, compatibly with the maps from the common torsor.  So two torsors on the curve with a common
restriction off the graphs of some points are a point of the Hecke stack, and maps of torsors that
commute with maps of the common restrictions are a morphism of such points.

## Main definitions

* `SatakeTheory.HeckeKernel.commonIso`: the isomorphism.
* `SatakeTheory.HeckeKernel.commonPoint`, `SatakeTheory.HeckeKernel.commonPointMap`: the points of the
  Hecke stack and their morphisms.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.HeckeKernel

section Torsors

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {D D' Y Y' U U' : Over B}
  {T : SchemeTorsor G D} {P Q : SchemeTorsor G Y} {b c : D ⟶ Y} (s : MapOver b T P)
  (t : MapOver c T Q) {v : U ⟶ D} {j : U ⟶ Y} (hs : v ≫ b = j) (ht : v ≫ c = j)

/-- The restriction of a torsor maps to the torsor over it. -/
def toCommon : MapOver v (P.pullback j) T :=
  s.lift (MapOver.ofPullback P j) v hs

/-- Its composite with the map of the torsors is the projection. -/
theorem toCommon_hom : (toCommon s hs).hom ≫ s.hom = P.pullbackFst j :=
  MapOver.lift_hom_fst _ _ _ _

/-- **Torsors under a common one are isomorphic** where both maps of bases agree. -/
def commonIso : P.pullback j ≅ Q.pullback j :=
  ((MapOver.ofPullback Q j).lift ((toCommon s hs).compOver t ht) (𝟙 U)
    (Category.id_comp j)).toIso rfl

/-- The isomorphism is over the common torsor. -/
theorem commonIso_hom :
    (commonIso s t hs ht).hom.hom ≫ Q.pullbackFst j = (toCommon s hs).hom ≫ t.hom :=
  MapOver.lift_hom_fst _ _ _ (Category.id_comp j)

variable {T' : SchemeTorsor G D'} {P' Q' : SchemeTorsor G Y'} {b' c' : D' ⟶ Y'}
  {s' : MapOver b' T' P'} {t' : MapOver c' T' Q'} {v' : U' ⟶ D'} {j' : U' ⟶ Y'}
  {hs' : v' ≫ b' = j'} {ht' : v' ≫ c' = j'} {s t hs ht} {ν : D' ⟶ D} {f : Y' ⟶ Y} {g : U' ⟶ U}
  (n : MapOver ν T' T) (p : MapOver f P' P) (q : MapOver f Q' Q) (w : g ≫ j = j' ≫ f)
  (hv : v' ≫ ν = g ≫ v)

include hv

/-- The maps to common torsors are natural. -/
theorem toCommon_naturality (hp : s'.hom ≫ p.hom = n.hom ≫ s.hom) :
    (toCommon s' hs').hom ≫ n.hom = (p.restrict g w).hom ≫ (toCommon s hs).hom := by
  refine s.isPullback.hom_ext ?_ ?_
  · rw [Category.assoc, ← hp, ← Category.assoc, toCommon_hom, Category.assoc, toCommon_hom,
      MapOver.restrict_hom_fst]
  · rw [Category.assoc, n.isPullback.w, ← Category.assoc, (toCommon s' hs').isPullback.w,
      Category.assoc, hv, Category.assoc, (toCommon s hs).isPullback.w,
      MapOver.restrict_hom_proj_assoc]

/-- **The isomorphisms are natural.** -/
theorem restrict_commonIso (hp : s'.hom ≫ p.hom = n.hom ≫ s.hom)
    (hq : t'.hom ≫ q.hom = n.hom ≫ t.hom) :
    (commonIso s' t' hs' ht').hom.hom ≫ Q'.pullbackFst j' ≫ q.hom =
      (p.restrict g w).hom ≫ (commonIso s t hs ht).hom.hom ≫ Q.pullbackFst j := by
  rw [commonIso_hom, ← Category.assoc, commonIso_hom, Category.assoc, hq, ← Category.assoc,
    toCommon_naturality n p w hv hp, Category.assoc]

/-- **Maps that commute with the isomorphisms commute with those of the common torsors** where
these are all of the part. -/
theorem comm_of_restrict_commonIso [IsIso v'] (hp : s'.hom ≫ p.hom = n.hom ≫ s.hom)
    (h : (commonIso s' t' hs' ht').hom.hom ≫ Q'.pullbackFst j' ≫ q.hom =
      (p.restrict g w).hom ≫ (commonIso s t hs ht).hom.hom ≫ Q.pullbackFst j) :
    t'.hom ≫ q.hom = n.hom ≫ t.hom := by
  have : IsIso (toCommon s' hs').hom := (toCommon s' hs').isPullback.isIso_fst_of_isIso
  rw [← cancel_epi (toCommon s' hs').hom]
  rw [commonIso_hom, ← Category.assoc, commonIso_hom, Category.assoc] at h
  rw [h, ← Category.assoc, ← Category.assoc, toCommon_naturality n p w hv hp]

end Torsors

section Isomorphisms

variable {B : Scheme.{u}} {G : Over B} [GrpObj G] {Y U : Over B} {P Q : SchemeTorsor G Y}
  {j : U ⟶ Y} (β : P.pullback j ≅ Q.pullback j)

/-- An isomorphism of restrictions as a map from the first restriction to the second torsor. -/
def isoMap : MapOver j (P.pullback j) Q :=
  (MapOver.ofIso β).compOver (MapOver.ofPullback Q j) (Category.id_comp j)

/-- **Every isomorphism of restrictions is that of torsors under a common one.** -/
theorem commonIso_isoMap :
    commonIso (MapOver.ofPullback P j) (isoMap β) (Category.id_comp j) (Category.id_comp j) =
      β := by
  refine Iso.ext (SchemeTorsor.Hom.ext ((Q.isPullback_pullbackFst j).hom_ext ?_ ?_))
  · have h : toCommon (MapOver.ofPullback P j) (Category.id_comp j) = MapOver.idMap _ rfl :=
      MapOver.hom_ext_of_comp (MapOver.ofPullback P j)
        ((toCommon_hom (MapOver.ofPullback P j) (Category.id_comp j)).trans
          (Category.id_comp _).symm)
    rw [commonIso_hom, h]
    exact Category.id_comp _
  · rw [SchemeTorsor.Hom.hom_proj, SchemeTorsor.Hom.hom_proj]

end Isomorphisms

section Points

variable {k : Type u} [CommRing k] {X G : Over (Spec (CommRingCat.of k))} [GrpObj G] {ι : Type u}
  [Fintype ι] {R R' : CommAlgCat.{u} k} {x : ι → (testScheme R ⟶ X)}
  {x' : ι → (testScheme R' ⟶ X)} {D D' : Over (Spec (CommRingCat.of k))} {T : SchemeTorsor G D}
  {T' : SchemeTorsor G D'} {P Q : SchemeTorsor G (X ⊗ testScheme R)}
  {P' Q' : SchemeTorsor G (X ⊗ testScheme R')} {b c : D ⟶ X ⊗ testScheme R}
  {b' c' : D' ⟶ X ⊗ testScheme R'}

/-- **The point of the Hecke stack** of two torsors with a common restriction off the graphs. -/
def commonPoint (s : MapOver b T P) (t : MapOver c T Q) (v : graphsComplement x ⟶ D)
    (hs : v ≫ b = graphsComplementι x) (ht : v ≫ c = graphsComplementι x) :
    HeckePoint X G ι where
  algebra := R
  points := x
  source := P
  target := Q
  modification := commonIso s t hs ht

variable [IsSeparated X.hom] {s : MapOver b T P} {t : MapOver c T Q} {v : graphsComplement x ⟶ D}
  {hs : v ≫ b = graphsComplementι x} {ht : v ≫ c = graphsComplementι x}
  {s' : MapOver b' T' P'} {t' : MapOver c' T' Q'} {v' : graphsComplement x' ⟶ D'}
  {hs' : v' ≫ b' = graphsComplementι x'} {ht' : v' ≫ c' = graphsComplementι x'} {ν : D' ⟶ D}

/-- **The morphism of points** of maps of the torsors and of the common restrictions. -/
def commonPointMap [Mono b] (φ : R ⟶ R') (hx : ∀ i, x' i = testHom φ ≫ x i)
    (n : MapOver ν T' T) (p : MapOver (X ◁ testHom φ) P' P) (q : MapOver (X ◁ testHom φ) Q' Q)
    (hν : ν ≫ b = b' ≫ X ◁ testHom φ) (hp : s'.hom ≫ p.hom = n.hom ≫ s.hom)
    (hq : t'.hom ≫ q.hom = n.hom ≫ t.hom) :
    commonPoint s t v hs ht ⟶ commonPoint s' t' v' hs' ht' where
  map := φ
  points_eq := hx
  source := p
  target := q
  modification_comm := restrict_commonIso n p q (graphsComplementMap_ι _ x x' hx)
    ((cancel_mono b).1 (by
      rw [Category.assoc, Category.assoc, hν, hs, graphsComplementMap_ι, ← hs', Category.assoc]))
    hp hq

/-- The identities are a morphism that is the identity. -/
theorem commonPointMap_id [Mono b] {ν : D ⟶ D} {hx : ∀ i, x i = testHom (𝟙 R) ≫ x i}
    {n : MapOver ν T T}
    {p : MapOver (X ◁ testHom (𝟙 R)) P P} {q : MapOver (X ◁ testHom (𝟙 R)) Q Q}
    {hν : ν ≫ b = b ≫ X ◁ testHom (𝟙 R)} {hp : s.hom ≫ p.hom = n.hom ≫ s.hom}
    {hq : t.hom ≫ q.hom = n.hom ≫ t.hom} (ep : p.hom = 𝟙 _) (eq : q.hom = 𝟙 _) :
    commonPointMap (v := v) (v' := v) (hs := hs) (ht := ht) (hs' := hs) (ht' := ht) (𝟙 R) hx n p q
      hν hp hq = 𝟙 _ :=
  HeckePoint.Hom.ext rfl ep eq

/-- Composites of morphisms of points. -/
theorem commonPointMap_comp [Mono b] [Mono b'] {R'' : CommAlgCat.{u} k}
    {x'' : ι → (testScheme R'' ⟶ X)} {D'' : Over (Spec (CommRingCat.of k))}
    {T'' : SchemeTorsor G D''} {P'' Q'' : SchemeTorsor G (X ⊗ testScheme R'')}
    {b'' c'' : D'' ⟶ X ⊗ testScheme R''} {s'' : MapOver b'' T'' P''} {t'' : MapOver c'' T'' Q''}
    {v'' : graphsComplement x'' ⟶ D''} {hs'' : v'' ≫ b'' = graphsComplementι x''}
    {ht'' : v'' ≫ c'' = graphsComplementι x''} {ν' : D'' ⟶ D'} {ν'' : D'' ⟶ D}
    {φ : R ⟶ R'} {φ' : R' ⟶ R''} {φ'' : R ⟶ R''} (hφ : φ'' = φ ≫ φ')
    {hx : ∀ i, x' i = testHom φ ≫ x i} {hx' : ∀ i, x'' i = testHom φ' ≫ x' i}
    {hx'' : ∀ i, x'' i = testHom φ'' ≫ x i}
    {n : MapOver ν T' T} {n' : MapOver ν' T'' T'} {n'' : MapOver ν'' T'' T}
    {p : MapOver (X ◁ testHom φ) P' P} {q : MapOver (X ◁ testHom φ) Q' Q}
    {p' : MapOver (X ◁ testHom φ') P'' P'} {q' : MapOver (X ◁ testHom φ') Q'' Q'}
    {p'' : MapOver (X ◁ testHom φ'') P'' P} {q'' : MapOver (X ◁ testHom φ'') Q'' Q}
    {hν : ν ≫ b = b' ≫ X ◁ testHom φ} {hν' : ν' ≫ b' = b'' ≫ X ◁ testHom φ'}
    {hν'' : ν'' ≫ b = b'' ≫ X ◁ testHom φ''} {hp : s'.hom ≫ p.hom = n.hom ≫ s.hom}
    {hq : t'.hom ≫ q.hom = n.hom ≫ t.hom} {hp' : s''.hom ≫ p'.hom = n'.hom ≫ s'.hom}
    {hq' : t''.hom ≫ q'.hom = n'.hom ≫ t'.hom} {hp'' : s''.hom ≫ p''.hom = n''.hom ≫ s.hom}
    {hq'' : t''.hom ≫ q''.hom = n''.hom ≫ t.hom} (ep : p''.hom = p'.hom ≫ p.hom)
    (eq : q''.hom = q'.hom ≫ q.hom) :
    commonPointMap (v := v) (hs := hs) (ht := ht) (v' := v'') (hs' := hs'') (ht' := ht'') φ''
        hx'' n'' p'' q'' hν'' hp'' hq'' =
      commonPointMap (v := v) (hs := hs) (ht := ht) (v' := v') (hs' := hs') (ht' := ht') φ hx n p q
          hν hp hq ≫
        commonPointMap φ' hx' n' p' q' hν' hp' hq' :=
  HeckePoint.Hom.ext hφ ep eq

/-- A morphism of points commutes with the maps of common torsors on the second torsors when it
does on the first. -/
theorem target_comm_of_source [Mono b] [IsIso v']
    (m : commonPoint s t v hs ht ⟶ commonPoint s' t' v' hs' ht') (n : MapOver ν T' T)
    (hν : ν ≫ b = b' ≫ X ◁ testHom (HeckePoint.Hom.map m))
    (hp : s'.hom ≫ (HeckePoint.Hom.source m).hom = n.hom ≫ s.hom) :
    t'.hom ≫ (HeckePoint.Hom.target m).hom = n.hom ≫ t.hom :=
  comm_of_restrict_commonIso n (HeckePoint.Hom.source m) (HeckePoint.Hom.target m)
    (graphsComplementMap_ι _ x x' (HeckePoint.Hom.points_eq m))
    ((cancel_mono b).1 ((Category.assoc _ _ _).trans ((congrArg (v' ≫ ·) hν).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs').trans
        ((graphsComplementMap_ι _ x x' (HeckePoint.Hom.points_eq m)).symm.trans
          ((congrArg (_ ≫ ·) hs.symm).trans (Category.assoc _ _ _).symm))))))) hp
    (HeckePoint.Hom.modification_comm m)

/-- **A morphism of points of common restrictions** is given by maps of the torsors, where those of
the second torsors commute with maps of the common ones when those of the first do. -/
theorem exists_of_pointHom [Mono b] [IsIso v']
    (m : commonPoint s t v hs ht ⟶ commonPoint s' t' v' hs' ht') :
    ∃ (φ : R ⟶ R') (p : MapOver (X ◁ testHom φ) P' P) (q : MapOver (X ◁ testHom φ) Q' Q),
      (∀ i, x' i = testHom φ ≫ x i) ∧
      (∀ {ν : D' ⟶ D} (n : MapOver ν T' T), ν ≫ b = b' ≫ X ◁ testHom φ →
        s'.hom ≫ p.hom = n.hom ≫ s.hom → t'.hom ≫ q.hom = n.hom ≫ t.hom) ∧
      HeckePoint.Hom.map m = φ ∧
      ∀ {φ' : R ⟶ R'} (_ : φ' = φ) {hx : ∀ i, x' i = testHom φ' ≫ x i} {ν : D' ⟶ D}
        {n : MapOver ν T' T} {p' : MapOver (X ◁ testHom φ') P' P}
        {q' : MapOver (X ◁ testHom φ') Q' Q} {hν : ν ≫ b = b' ≫ X ◁ testHom φ'}
        {hp : s'.hom ≫ p'.hom = n.hom ≫ s.hom} {hq : t'.hom ≫ q'.hom = n.hom ≫ t.hom},
        p'.hom = p.hom → q'.hom = q.hom → commonPointMap φ' hx n p' q' hν hp hq = m :=
  ⟨HeckePoint.Hom.map m, HeckePoint.Hom.source m, HeckePoint.Hom.target m,
    HeckePoint.Hom.points_eq m, fun n hν hp => target_comm_of_source m n hν hp, rfl,
    fun hφ _ _ _ _ _ _ _ _ ep eq => HeckePoint.Hom.ext hφ ep eq⟩

/-- **A morphism from any point** with the same points of the curve, from maps to its torsors. -/
theorem exists_hom_commonPoint {S S' : SchemeTorsor G (X ⊗ testScheme R)}
    (β : S.pullback (graphsComplementι x) ≅ S'.pullback (graphsComplementι x))
    {ν : D ⟶ graphsComplement x} (n : MapOver ν T (S.pullback (graphsComplementι x)))
    (p : MapOver (X ◁ testHom (𝟙 R)) P S) (q : MapOver (X ◁ testHom (𝟙 R)) Q S')
    (hν : ν ≫ graphsComplementι x = b ≫ X ◁ testHom (𝟙 R))
    (hp : s.hom ≫ p.hom = n.hom ≫ S.pullbackFst (graphsComplementι x))
    (hq : t.hom ≫ q.hom = n.hom ≫ β.hom.hom ≫ S'.pullbackFst (graphsComplementι x)) :
    ∃ g : (⟨R, x, S, S', β⟩ : HeckePoint X G ι) ⟶ commonPoint s t v hs ht,
      HeckePoint.Hom.map g = 𝟙 R := by
  have hx : ∀ i, x i = testHom (𝟙 R) ≫ x i := fun i => by simp [testHom]
  rw [← commonIso_isoMap β]
  exact ⟨commonPointMap (𝟙 R) hx n p q hν hp hq, rfl⟩

end Points

end SatakeTheory.HeckeKernel

end
