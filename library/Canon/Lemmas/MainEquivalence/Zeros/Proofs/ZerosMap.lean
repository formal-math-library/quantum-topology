import Canon.Lemmas.MainEquivalence.Hecke.Proofs.ChartSlice
import Canon.Lemmas.MainEquivalence.Zeros.OrderedZeros
import Canon.Lemmas.MainEquivalence.Zeros.Proofs.DivisorTuples
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.LevelChains

/-!
# The zeros of a section, as points of a slice

Let `v` be a line on a curve with a section, over an affine scheme, and let this section have given
zeros over another scheme. Then the points of this other scheme map to the line of the divisor of
the zeros, and so to the slice of the map from divisors to lines at each line below `v`.

## Main definitions and results

* `MainEquivalence.zerosMap`: the map to the slice.
* `MainEquivalence.zerosMap_comp_chartMap`: its image in the chart of the line below.
* `MainEquivalence.comp_zerosMap_comp_sliceMap`: permutations of the zeros do not change the line.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor (MapOver)
open ClassicalLanglands LanglandsTheory LanglandsTheory.BunPicard LanglandsStatement LanglandsSpectral
open SatakeTheory SatakeTheory.MainEquivalence DerivedGeometry DerivedGeometry.ClassicalPrestack
open DerivedGeometry.ReductionPoint (schemePointsPrestack)

namespace MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {ι : Type u}
  {T : Over (Spec (CommRingCat.of k))} {y : ι → (T ⟶ X)}

section Points

variable {B : CommAlgCat.{u} k} (p : T ⟶ (algSpec (.of k)).obj (op B))

/-- The points of a scheme over an affine one, as maps of algebras. -/
def specHom (c : (schemePointsPrestack T).obj) : B ⟶ c.1 :=
  ((algSpec.fullyFaithful (R := CommRingCat.of k)).preimage (c.2 ≫ p)).unop

theorem map_specHom (c : (schemePointsPrestack T).obj) :
    (algSpec (.of k)).map (specHom p c).op = c.2 ≫ p :=
  (algSpec.fullyFaithful (R := CommRingCat.of k)).map_preimage (c.2 ≫ p)

variable {p} in
theorem eq_specHom {c : (schemePointsPrestack T).obj} {f : B ⟶ c.1}
    (h : (algSpec (.of k)).map f.op = c.2 ≫ p) : f = specHom p c :=
  Quiver.Hom.op_inj ((algSpec.fullyFaithful (R := CommRingCat.of k)).map_injective
    (h.trans (map_specHom p c).symm))

theorem specHom_comp {c d : (schemePointsPrestack T).obj} (f : c ⟶ d) :
    specHom p c ≫ f.1 = specHom p d := by
  refine eq_specHom ?_
  have h : (algSpec (.of k)).map f.1.op ≫ c.2 = d.2 := f.2
  rw [op_comp, Functor.map_comp, map_specHom]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ p) h)

end Points

/-- Maps that permute points of a scheme permute the tuples of these points. -/
theorem comp_schemeTuple {σ : Equiv.Perm ι} {a : T ⟶ T} (ha : ∀ i, a ≫ y i = y (σ i)) :
    (ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map a)).comp (schemeTuple y) =
      (schemeTuple y).comp (pointsStackMap X σ) := by
  have h₀ : (Scheme.schemePoints (CommRingCat.of k)).map a ≫ schemeTupleMap y =
      schemeTupleMap y ≫ (algSpec (.of k)).rightOp.whiskerLeft (markedPointsDiagonal X σ) := by
    ext A t
    exact funext fun i => (Category.assoc _ _ _).trans (congrArg (t ≫ ·) (ha i))
  exact congrArg ofFunctorMap h₀

variable [IsSmoothProjectiveCurve X.hom] [Fintype ι]

/-- The zeros of a section after two changes of the base. -/
theorem SectionOfLine.HasZeros.comp {Q S : Over (Spec (CommRingCat.of k))}
    {L : SchemeTorsor (lineUnits k) (X ⊗ S)} {s : SectionOfLine L} {b : T ⟶ S}
    (hy : (s.pullback (X ◁ b)).HasZeros y) {t : Q ⟶ T} {q : Q ⟶ S} (h : t ≫ b = q) :
    (s.pullback (X ◁ q)).HasZeros fun i => t ≫ y i :=
  (hy.pullback t).of_mapOver ((MonoidalCategory.whiskerLeft_comp X t b).symm.trans
      (congrArg (X ◁ ·) h)) ((MapOver.ofPullback _ (X ◁ t)).comp (.ofPullback _ _))
    (.ofPullback _ _) (Category.assoc _ _ _) rfl

variable [IsAlgClosed k]

/-- A line with a section that after a change of the base has the zeros of a section of another line
has exactly one map to it over this change that respects the sections. -/
theorem SectionOfLine.HasZeros.existsUnique_hom {v w : BunPoint X (lineUnits k)}
    {s : SectionOfLine v.torsor} {t : SectionOfLine w.torsor} {f : v.algebra ⟶ w.algebra}
    {z : ι → ((algSpec (.of k)).obj (op w.algebra) ⟶ X)}
    (h : (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasZeros z) (h' : t.HasZeros z) :
    ∃! g : v ⟶ w, g.map = f ∧ g.torsor.hom ≫ s.toFun = t.toFun := by
  obtain ⟨e, he, hu⟩ := h'.existsUnique_mapOver h
  refine ⟨⟨f, e.compOver (.ofPullback _ _) (Category.id_comp _)⟩,
    ⟨rfl, (Category.assoc _ _ _).trans he⟩, ?_⟩
  rintro ⟨f', g⟩ ⟨rfl, hg⟩
  let P : MapOver (X ◁ (algSpec (.of k)).map f'.op) _ v.torsor := .ofPullback v.torsor _
  let g' := P.lift g (𝟙 _) (Category.id_comp _)
  have hg' : g'.hom ≫ v.torsor.pullbackFst _ = g.hom := MapOver.lift_hom_fst _ _ _ _
  have h₁ := hu g' (by rw [← hg, ← hg', Category.assoc]; rfl)
  refine BunPoint.Hom.ext rfl ?_
  change g.hom = e.hom ≫ _
  rw [← hg', h₁]
  rfl

variable {ℓ v : BunPoint X (lineUnits k)} {m : ℓ ⟶ v} {s : SectionOfLine v.torsor}

/-- Maps to the line of a divisor that respect the sections only depend on the ideal. -/
theorem mk_hom_eq {A : CommAlgCat.{u} k} {z z' : ι → ((algSpec (.of k)).obj (op A) ⟶ X)}
    (h : graphsIdeal z = graphsIdeal z') {g : v ⟶ ⟨A, divisorLine z⟩} {g' : v ⟶ ⟨A, divisorLine z'⟩}
    (hg : g.torsor.hom ≫ s.toFun = (divisorSection z).toFun)
    (hg' : g'.torsor.hom ≫ s.toFun = (divisorSection z').toFun) (e : g.map = g'.map) :
    (⟨_, g⟩ : Σ w : BunPoint X (lineUnits k), v ⟶ w) = ⟨_, g'⟩ := by
  have key {p p' : Σ L : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op A)),
      SectionOfLine L} (hp : p = p') (hz : p'.2.HasZeros z') {g : v ⟶ ⟨A, p.1⟩} {g' : v ⟶ ⟨A, p'.1⟩}
      (hg : g.torsor.hom ≫ s.toFun = p.2.toFun) (hg' : g'.torsor.hom ≫ s.toFun = p'.2.toFun)
      (e : g.map = g'.map) : (⟨_, g⟩ : Σ w : BunPoint X (lineUnits k), v ⟶ w) = ⟨_, g'⟩ := by
    subst hp
    have h₁ := hz.of_mapOver (t' := s.pullback (X ◁ (algSpec (.of k)).map g'.map.op)) rfl g'.torsor
      (.ofPullback _ _) hg' rfl
    rw [(h₁.existsUnique_hom hz).unique ⟨e, hg⟩ ⟨rfl, hg'⟩]
  have choose_eq {J J' : (X ⊗ (algSpec (.of k)).obj (op A)).left.IdealSheafData} (h : J = J')
      (h₁ : IsSectionIdeal J) (h₂ : IsSectionIdeal J') : h₁.choose = h₂.choose := by
    subst h
    rfl
  exact key (choose_eq h _ _) (hasZeros_divisorSection z') hg hg' e

variable {b : T ⟶ (algSpec (.of k)).obj (op v.algebra)} (hy : (s.pullback (X ◁ b)).HasZeros y)

include hy in
/-- The points of a scheme over which a section has given zeros map to the lines of these zeros. -/
theorem existsUnique_zerosHom (c : (schemePointsPrestack T).obj) :
    ∃! g : v ⟶ (divisorMap X ι).obj ((schemeTuple y).obj c), g.map = specHom b c ∧
      g.torsor.hom ≫ s.toFun = (divisorSection ((schemeTuple y).obj c).2).toFun :=
  (hy.comp (map_specHom b c).symm).existsUnique_hom
    (w := (divisorMap X ι).obj ((schemeTuple y).obj c)) (hasZeros_divisorSection _)

/-- The map to the line of the zeros of a section at a point. -/
def zerosHom (c : (schemePointsPrestack T).obj) :
    v ⟶ (divisorMap X ι).obj ((schemeTuple y).obj c) :=
  (existsUnique_zerosHom hy c).choose

theorem map_zerosHom (c : (schemePointsPrestack T).obj) : (zerosHom hy c).map = specHom b c :=
  (existsUnique_zerosHom hy c).choose_spec.1.1

theorem zerosHom_comp_toFun (c : (schemePointsPrestack T).obj) :
    (zerosHom hy c).torsor.hom ≫ s.toFun = (divisorSection ((schemeTuple y).obj c).2).toFun :=
  (existsUnique_zerosHom hy c).choose_spec.1.2

variable {hy} in
theorem eq_zerosHom {c : (schemePointsPrestack T).obj}
    {g : v ⟶ (divisorMap X ι).obj ((schemeTuple y).obj c)} (h : g.map = specHom b c)
    (h' : g.torsor.hom ≫ s.toFun = (divisorSection ((schemeTuple y).obj c).2).toFun) :
    g = zerosHom hy c :=
  (existsUnique_zerosHom hy c).choose_spec.2 g ⟨h, h'⟩

theorem zerosHom_comp {c d : (schemePointsPrestack T).obj} (f : c ⟶ d) :
    zerosHom hy c ≫ (divisorMap X ι).map ((schemeTuple y).map f) = zerosHom hy d := by
  refine eq_zerosHom ((congrArg (· ≫ f.1) (map_zerosHom hy c)).trans (specHom_comp b f)) ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (zerosHom_comp_toFun hy c)).trans
    (divisorHom_comp_divisorSection f.1 fun i => congrFun ((schemeTuple y).map f).2 i))

/-- **The zeros of a section**, as points of the slice of the line of a divisor. -/
def zerosMap (m : ℓ ⟶ v) : (schemePointsPrestack T).toBasedCategory ⥤ᵇ
    (sliceTotal (divisorMap X ι) ℓ).toBasedCategory where
  toFunctor :=
    { obj := fun c => ⟨(schemeTuple y).obj c, m ≫ zerosHom hy c⟩
      map := fun f => ⟨(schemeTuple y).map f, (Category.assoc _ _ _).trans
        (congrArg (m ≫ ·) (zerosHom_comp hy f))⟩
      map_id := fun c => Subtype.ext ((schemeTuple y).map_id c)
      map_comp := fun f g => Subtype.ext ((schemeTuple y).map_comp f g) }
  w := (schemeTuple y).w

theorem zerosMap_comp_elementsProj : (zerosMap hy m).comp (elementsProj _ _) = schemeTuple y :=
  rfl

/-- The image in the chart is the change of the base. -/
theorem zerosMap_comp_chartMap :
    (zerosMap hy m).comp (chartMap (divisorMap X ι) ℓ) =
      ofFunctorMap ((Scheme.schemePoints _).map (b ≫ (algSpec (.of k)).map m.map.op)) := by
  refine ext_of_valueAt fun c => ?_
  have h : (algSpec (.of k)).map (m.map ≫ (zerosHom hy c).map).op =
      c.2 ≫ b ≫ (algSpec (.of k)).map m.map.op := by
    rw [op_comp, Functor.map_comp, map_zerosHom]
    exact (congrArg (· ≫ (algSpec (.of k)).map m.map.op) (map_specHom b c)).trans
      (Category.assoc _ _ _)
  have h₂ : valueAt (ofFunctorMap ((Scheme.schemePoints (.of k)).map
      (b ≫ (algSpec (.of k)).map m.map.op))) c = c.2 ≫ b ≫ (algSpec (.of k)).map m.map.op :=
    Functor.map_id_apply ((Scheme.schemePoints (.of k)).obj _) c.1 _
  refine (valueAt_comp (zerosMap hy m) (chartMap (divisorMap X ι) ℓ) c).trans ?_
  refine (Functor.map_id_apply _ _ _).trans ?_
  refine (valueAt_chartMap (divisorMap X ι) ℓ ((zerosMap hy m).obj c)).trans ?_
  refine Eq.trans ?_ (h.trans h₂.symm)
  exact congrArg (fun g => (algSpec (.of k)).map (Quiver.Hom.op g)) (Category.comp_id _)

theorem zerosMap_comp_sliceMap_comp_elementsProj :
    ((zerosMap hy m).comp (sliceMap (divisorMap X ι) ℓ)).comp (elementsProj _ _) =
      (schemeTuple y).comp (divisorMap X ι) :=
  rfl

variable {σ : Equiv.Perm ι} {a : T ⟶ T} (ha : ∀ i, a ≫ y i = y (σ i)) (hb : a ≫ b = b)
include ha hb

/-- Permutations of the zeros do not change the map to their line. -/
theorem mk_zerosHom_eq {A : CommAlgCat.{u} k} (t : (algSpec (.of k)).obj (op A) ⟶ T) :
    (⟨_, zerosHom hy ⟨A, t ≫ a⟩⟩ : Σ w : BunPoint X (lineUnits k), v ⟶ w) =
      ⟨_, zerosHom hy ⟨A, t⟩⟩ := by
  have h (i : ι) : (t ≫ a) ≫ y i = t ≫ y (σ i) := by rw [Category.assoc, ha]
  have hab : (t ≫ a) ≫ b = t ≫ b := by rw [Category.assoc, hb]
  have h' : specHom b ⟨A, t ≫ a⟩ = specHom b ⟨A, t⟩ :=
    eq_specHom (c := ⟨A, t⟩) ((map_specHom b ⟨A, t ≫ a⟩).trans hab)
  exact mk_hom_eq ((congrArg graphsIdeal (funext h)).trans
      (graphsIdeal_comp_equiv σ fun i => t ≫ y i)) (zerosHom_comp_toFun hy _)
    (zerosHom_comp_toFun hy _) ((map_zerosHom hy _).trans (h'.trans (map_zerosHom hy _).symm))

/-- **Permutations of the zeros do not change their line**, with its map from the given one. -/
theorem comp_zerosMap_comp_sliceMap :
    (ofFunctorMap ((Scheme.schemePoints _).map a)).comp
        ((zerosMap hy m).comp (sliceMap (divisorMap X ι) ℓ)) =
      (zerosMap hy m).comp (sliceMap (divisorMap X ι) ℓ) := by
  have h : ((ofFunctorMap ((Scheme.schemePoints (CommRingCat.of k)).map a)).comp
      ((zerosMap hy m).comp (sliceMap (divisorMap X ι) ℓ))).comp (elementsProj _ _) =
        ((zerosMap hy m).comp (sliceMap (divisorMap X ι) ℓ)).comp (elementsProj _ _) := by
    rw [BasedFunctor.comp_assoc, zerosMap_comp_sliceMap_comp_elementsProj,
      ← BasedFunctor.comp_assoc, comp_schemeTuple ha, BasedFunctor.comp_assoc,
      pointsStackMap_comp_divisorMap X σ]
  exact OneLabel.based_ext (InfinityCat.elementsFunctor_ext (congrArg BasedFunctor.toFunctor h)
    fun c => congrArg (fun q : Σ w : BunPoint X (lineUnits k), v ⟶ w =>
      (⟨q.1, m ≫ q.2⟩ : (coyoneda.obj (op ℓ)).Elements)) (mk_zerosHom_eq hy ha hb c.2))

end MainEquivalence
