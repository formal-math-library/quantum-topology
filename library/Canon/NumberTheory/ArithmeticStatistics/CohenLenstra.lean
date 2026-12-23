import Mathlib.GroupTheory.PGroup
import Mathlib.MeasureTheory.Measure.Dirac

open MeasureTheory

/-- A finite abelian `p`-group: a finite additive commutative group in which every element is
killed by a power of `p`.
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
structure FiniteAbelianPGroup (p : ℕ) where
  /-- The underlying type of the group. -/
  carrier : Type
  /-- The group law. -/
  [addCommGroup : AddCommGroup carrier]
  /-- The group is finite. -/
  [finite : Finite carrier]
  /-- Every element is killed by a power of `p`. -/
  isPGroup : IsPGroup p (Multiplicative carrier)

namespace FiniteAbelianPGroup

variable {p : ℕ}

/-- A finite abelian `p`-group coerces to its underlying type.
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
instance : CoeSort (FiniteAbelianPGroup p) Type := ⟨carrier⟩

attribute [instance] addCommGroup finite

/-- Two finite abelian `p`-groups are related when they are isomorphic as groups.
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
instance isoSetoid (p : ℕ) : Setoid (FiniteAbelianPGroup p) where
  r G H := Nonempty (G ≃+ H)
  iseqv := ⟨fun G => ⟨AddEquiv.refl G⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e.trans f⟩⟩

/-- The isomorphism classes of finite abelian `p`-groups, the space carrying the Cohen–Lenstra
distribution.
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
abbrev IsoClass (p : ℕ) : Type 1 := Quotient (isoSetoid p)

/-- Every set of isomorphism classes is measurable (the discrete σ-algebra).
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
instance : MeasurableSpace (IsoClass p) := ⊤

/-- The σ-algebra on isomorphism classes is discrete.
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
instance : DiscreteMeasurableSpace (IsoClass p) := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

end FiniteAbelianPGroup

open FiniteAbelianPGroup

/-- The Cohen–Lenstra constant `∏_{i ≥ 1} (1 - p^{-i})` (often written `η_∞(p)`), a real infinite
product; for a prime `p` it converges to a number in `(0, 1)`.
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
noncomputable def cohenLenstraConstant (p : ℕ) : ℝ :=
  ∏' i : ℕ, (1 - (p : ℝ)⁻¹ ^ (i + 1))

/-- The Cohen–Lenstra distribution: the measure on isomorphism classes of finite abelian
`p`-groups, defined as a sum of point masses, giving the class of `G` the mass
`∏_{i ≥ 1} (1 - p^{-i}) / |Aut G|`. Its total mass is `1` (a theorem, not part of the
definition).
See more: Number Theory Noordwijkerhout 1983, Lecture Notes in Math. 1068 (1984), §5.
Catalogue: nt-def-cohen-lenstra-distribution. -/
noncomputable def cohenLenstraMeasure (p : ℕ) [Fact p.Prime] : Measure (IsoClass p) :=
  Measure.sum fun c : IsoClass p =>
    Quotient.liftOn c
        (fun G : FiniteAbelianPGroup p =>
          ENNReal.ofReal (cohenLenstraConstant p / Nat.card (AddAut G)))
        (fun _ _ ⟨e⟩ => by rw [Nat.card_congr (AddAut.congr e).toEquiv]) •
      Measure.dirac c
