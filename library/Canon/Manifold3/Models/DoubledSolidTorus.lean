/-
The solid torus with its core doubled: locally a solid torus, but not Hausdorff.
-/
import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.Bases
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.UnitInterval

/-!
# The solid torus with its core doubled

Two copies of the solid torus `D² × S¹`, glued along the complement of the core circle
`{0} × S¹`.  The result is covered by two open copies of the solid torus, which meet in the
complement of their cores; it is second countable, and every point of it has an open
neighbourhood homeomorphic to the solid torus.  It is not Hausdorff: the two copies of a point of
the core have no disjoint neighbourhoods.

## Main definitions

* `Manifold3.DoubledSolidTorus`: the space.
* `Manifold3.DoubledSolidTorus.copy i`: the `i`-th copy of the solid torus in it.

## Main results

* `Manifold3.DoubledSolidTorus.isOpenEmbedding_copy`, `range_copy_union_range_copy`,
  `copy_eq_copy_iff`: the two copies are open, they cover the space, and they agree exactly off
  the core.
* `Manifold3.not_t2Space_of_agree_off_core`: a space with two continuous maps from the solid
  torus that agree exactly off the core is not Hausdorff.
* `Manifold3.DoubledSolidTorus.not_t2Space`, `secondCountableTopology`.
* `Manifold3.DoubledSolidTorus.fibreMap`, `comap_copy_ker_fibreMap`: the partition into the
  images of the circles `{z} × S¹` of the two copies; on each copy it is the product fibration.
-/

open Set Metric Topology

namespace Manifold3

/-- The relation on two copies of the solid torus `D² × S¹` that identifies the two copies of
every point off the core `{0} × S¹`. -/
def doubledCoreSetoid : Setoid ((closedBall (0 : ℂ) 1 × Circle) × Bool) where
  r a b := a.1 = b.1 ∧ (a.2 = b.2 ∨ (a.1.1 : ℂ) ≠ 0)
  iseqv :=
    { refl := fun a => ⟨rfl, Or.inl rfl⟩
      symm := by
        rintro a b ⟨h1, h2⟩
        refine ⟨h1.symm, h2.imp Eq.symm fun h => ?_⟩
        rwa [← h1]
      trans := by
        rintro a b c ⟨h1, h2⟩ ⟨h3, h4⟩
        refine ⟨h1.trans h3, ?_⟩
        rcases h2 with h | h
        · rcases h4 with h' | h'
          · exact Or.inl (h.trans h')
          · exact Or.inr (by rwa [h1])
        · exact Or.inr h }

/-- The **solid torus with its core doubled**: two copies of the solid torus `D² × S¹` with the
two copies of every point off the core `{0} × S¹` identified, in the quotient topology. -/
def DoubledSolidTorus : Type :=
  Quotient doubledCoreSetoid

namespace DoubledSolidTorus

instance instTopologicalSpace : TopologicalSpace DoubledSolidTorus :=
  inferInstanceAs (TopologicalSpace (Quotient doubledCoreSetoid))

/-- The `i`-th copy of the solid torus in the solid torus with its core doubled. -/
def copy (i : Bool) (x : closedBall (0 : ℂ) 1 × Circle) : DoubledSolidTorus :=
  Quotient.mk doubledCoreSetoid (x, i)

/-- Two points of the copies of the solid torus are the same point of the solid torus with its
core doubled exactly when they are the same point of the solid torus, and lie in the same copy or
off the core. -/
theorem copy_eq_copy_iff {i j : Bool} {x y : closedBall (0 : ℂ) 1 × Circle} :
    copy i x = copy j y ↔ x = y ∧ (i = j ∨ (x.1 : ℂ) ≠ 0) :=
  Quotient.eq (r := doubledCoreSetoid)

/-- Every point of the solid torus with its core doubled lies in one of the two copies. -/
theorem exists_copy_eq (y : DoubledSolidTorus) : ∃ i x, copy i x = y := by
  induction y using Quotient.inductionOn with
  | _ a => exact ⟨a.2, a.1, rfl⟩

/-- The two copies of the solid torus cover the solid torus with its core doubled. -/
theorem range_copy_union_range_copy : range (copy false) ∪ range (copy true) = univ := by
  refine eq_univ_of_forall fun y => ?_
  obtain ⟨i, x, rfl⟩ := exists_copy_eq y
  cases i
  · exact Or.inl (mem_range_self x)
  · exact Or.inr (mem_range_self x)

/-- The copies of the solid torus are continuous. -/
theorem continuous_copy (i : Bool) : Continuous (copy i) :=
  continuous_quotient_mk'.comp (Continuous.prodMk_left i)

/-- The preimage, in the two copies of the solid torus, of the image of a set of the `i`-th
copy. -/
theorem preimage_mk_image_copy (i : Bool) (U : Set (closedBall (0 : ℂ) 1 × Circle)) :
    Quotient.mk doubledCoreSetoid ⁻¹' (copy i '' U) =
      {a | a.1 ∈ U ∧ (a.2 = i ∨ (a.1.1 : ℂ) ≠ 0)} := by
  ext a
  constructor
  · rintro ⟨x, hx, hxa⟩
    have h : copy i x = copy a.2 a.1 := hxa
    obtain ⟨h1, h2⟩ := copy_eq_copy_iff.1 h
    exact ⟨h1 ▸ hx, h2.imp Eq.symm fun h3 => h1 ▸ h3⟩
  · rintro ⟨ha, h⟩
    refine ⟨a.1, ha, ?_⟩
    have h' : copy i a.1 = copy a.2 a.1 := copy_eq_copy_iff.2 ⟨rfl, h.imp Eq.symm id⟩
    exact h'

/-- Each copy of the solid torus is open in the solid torus with its core doubled, and
homeomorphic to the solid torus. -/
theorem isOpenEmbedding_copy (i : Bool) : IsOpenEmbedding (copy i) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (continuous_copy i)
    (fun x y h => (copy_eq_copy_iff.1 h).1) fun U hU => ?_
  refine (isQuotientMap_quotient_mk' (s := doubledCoreSetoid)).isOpen_preimage.1 ?_
  change IsOpen (Quotient.mk doubledCoreSetoid ⁻¹' (copy i '' U))
  rw [preimage_mk_image_copy]
  refine (hU.preimage continuous_fst).inter (IsOpen.union ?_ ?_)
  · exact (isOpen_discrete {i}).preimage continuous_snd
  · exact isOpen_ne_fun (by fun_prop) continuous_const

end DoubledSolidTorus

/-- A space with two continuous maps from the solid torus `D² × S¹` that agree exactly off the
core `{0} × S¹` is not Hausdorff: the two images of a point of the core cannot be separated. -/
theorem not_t2Space_of_agree_off_core {X : Type*} [TopologicalSpace X]
    {f g : closedBall (0 : ℂ) 1 × Circle → X} (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ x, f x = g x ↔ (x.1 : ℂ) ≠ 0) : ¬ T2Space X := by
  intro hT
  -- a radius of the meridian disc over the point `1` of the circle
  let h : unitInterval → closedBall (0 : ℂ) 1 × Circle := fun t =>
    (⟨((t : ℝ) : ℂ), by
      rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg t.2.1]
      exact t.2.2⟩, 1)
  have hh : Continuous h :=
    (Continuous.subtype_mk (Complex.continuous_ofReal.comp continuous_subtype_val) _).prodMk
      continuous_const
  have hcl : IsClosed {t : unitInterval | f (h t) = g (h t)} :=
    isClosed_eq (hf.comp hh) (hg.comp hh)
  have hset : {t : unitInterval | f (h t) = g (h t)} = {0}ᶜ := by
    ext t
    have h1 : ((h t).1 : ℂ) = ((t : ℝ) : ℂ) := rfl
    have h2 : (t : ℝ) = 0 ↔ t = 0 := ⟨fun h3 => Subtype.ext h3, fun h3 => congrArg Subtype.val h3⟩
    change f (h t) = g (h t) ↔ t ∈ ({0}ᶜ : Set unitInterval)
    rw [hfg, h1, mem_compl_iff, mem_singleton_iff, Ne, Complex.ofReal_eq_zero, h2]
  rw [hset] at hcl
  have hclopen : IsClopen ({0}ᶜ : Set unitInterval) := ⟨hcl, isOpen_compl_singleton⟩
  have huniv := hclopen.eq_univ ⟨1, fun h1 => zero_ne_one (α := unitInterval) h1.symm⟩
  have h0 : (0 : unitInterval) ∈ ({0}ᶜ : Set unitInterval) := huniv ▸ mem_univ _
  exact h0 rfl

namespace DoubledSolidTorus

/-- The solid torus with its core doubled is not Hausdorff. -/
theorem not_t2Space : ¬ T2Space DoubledSolidTorus :=
  not_t2Space_of_agree_off_core (continuous_copy false) (continuous_copy true) fun x => by
    rw [copy_eq_copy_iff]
    simp

/-- The solid torus with its core doubled is second countable. -/
theorem secondCountableTopology : SecondCountableTopology DoubledSolidTorus := by
  refine (isQuotientMap_quotient_mk' (s := doubledCoreSetoid)).secondCountableTopology
    fun V hV => ?_
  have h : Quotient.mk doubledCoreSetoid '' V =
      copy false '' {x | (x, false) ∈ V} ∪ copy true '' {x | (x, true) ∈ V} := by
    ext y
    constructor
    · rintro ⟨⟨x, i⟩, ha, rfl⟩
      cases i
      · exact Or.inl ⟨x, ha, rfl⟩
      · exact Or.inr ⟨x, ha, rfl⟩
    · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · exact ⟨(x, false), hx, rfl⟩
      · exact ⟨(x, true), hx, rfl⟩
  change IsOpen (Quotient.mk doubledCoreSetoid '' V)
  rw [h]
  exact ((isOpenEmbedding_copy false).isOpenMap _
    (hV.preimage (Continuous.prodMk_left false))).union
      ((isOpenEmbedding_copy true).isOpenMap _ (hV.preimage (Continuous.prodMk_left true)))

/-- The map that sends a point of the solid torus with its core doubled to its fibre: the
point of the disc under it, together with the copy of the core that it lies on, if any.  The
second coordinate is the proposition that the point lies on the core of the copy `true`. -/
def fibreMap : DoubledSolidTorus → closedBall (0 : ℂ) 1 × Prop :=
  Quotient.lift (fun a : (closedBall (0 : ℂ) 1 × Circle) × Bool =>
    (a.1.1, (a.1.1 : ℂ) = 0 ∧ a.2 = true)) <| by
    rintro a b ⟨h1, h2⟩
    rcases h2 with h | h
    · rw [h1, h]
    · have hb : (b.1.1 : ℂ) ≠ 0 := by rwa [← h1]
      rw [h1]
      exact Prod.ext rfl (propext ⟨fun h3 => absurd h3.1 hb, fun h3 => absurd h3.1 hb⟩)

/-- The fibre of a point of the `i`-th copy. -/
theorem fibreMap_copy (i : Bool) (x : closedBall (0 : ℂ) 1 × Circle) :
    fibreMap (copy i x) = (x.1, (x.1 : ℂ) = 0 ∧ i = true) :=
  rfl

/-- The fibres of the solid torus with its core doubled restrict, on each copy of the solid
torus, to the circles `{z} × S¹`. -/
theorem comap_copy_ker_fibreMap (i : Bool) :
    Setoid.comap (copy i) (Setoid.ker fibreMap) =
      Setoid.ker (Prod.fst : closedBall (0 : ℂ) 1 × Circle → closedBall (0 : ℂ) 1) := by
  ext x y
  rw [Setoid.comap_rel, Setoid.ker_def, Setoid.ker_def, fibreMap_copy, fibreMap_copy]
  constructor
  · intro h
    exact (Prod.mk.inj h).1
  · intro h
    rw [h]

end DoubledSolidTorus

end Manifold3
