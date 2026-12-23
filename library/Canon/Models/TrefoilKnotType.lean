import Canon.Topology.Knot.ConnectedSum
import Canon.Models.Trefoil.NotIsotopic

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

namespace TrefoilKnotType

open Set Function Real

/-- A diffeomorphism of degree one of the circle is onto: its lift `φ'` runs from `φ' 0` to
`φ' 0 + 2π` on `[0, 2π]`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1, p. 18.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem surjective_of_isDiffeoOfDegree_one {φ : Circle → Circle}
    (hφ : Circle.IsDiffeoOfDegree 1 φ) : Surjective φ := by
  obtain ⟨φ', hcd, -, hper, hφ⟩ := hφ
  intro w
  obtain ⟨s, rfl⟩ := Circle.exp_surjective w
  set s' := toIcoMod two_pi_pos (φ' 0) s with hs'
  have hmem : s' ∈ Ico (φ' 0) (φ' 0 + 2 * π) := toIcoMod_mem_Ico _ _ _
  have hexp : Circle.exp s' = Circle.exp s := by
    refine Circle.exp_eq_exp.2 ⟨-toIcoDiv two_pi_pos (φ' 0) s, ?_⟩
    have := self_sub_toIcoMod_eq_mul two_pi_pos (φ' 0) s
    push_cast
    linarith
  have h2π : φ' (2 * π) = φ' 0 + 2 * π := by
    have := hper 0
    simp only [zero_add, Units.val_one, Int.cast_one, one_mul] at this
    exact this
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc two_pi_pos.le hcd.continuous.continuousOn
    (show s' ∈ Icc (φ' 0) (φ' (2 * π)) by rw [h2π]; exact ⟨hmem.1, hmem.2.le⟩)
  exact ⟨Circle.exp t, by rw [hφ, ht, hexp]⟩

/-- Reparametrization by a diffeomorphism of degree one keeps the image of a knot.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1, p. 18.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem range_eq_of_reparam {f g : ParametrizedKnot} (h : ParametrizedKnot.Reparam 1 f g) :
    range g = range f := by
  obtain ⟨φ, hφ, hg⟩ := h
  rw [hg]
  exact (surjective_of_isDiffeoOfDegree_one hφ).range_comp _

/-- Isotopic parametrized knots are isotopic on raw maps, field by field.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 1.2.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem rawIsotopic_of_isotopic {f g : ParametrizedKnot} (h : f.Isotopic g) :
    TrefoilR3.RawIsotopic f g := by
  obtain ⟨H, b, hb, hg⟩ := h
  exact ⟨H.interval, fun u => H.knot u,
    fun u => ⟨(H.knot u).injective', (H.knot u).contDiff', (H.knot u).deriv_ne_zero'⟩,
    H.isSmoothFamily, ⟨H.base, H.base_mem, congrArg DFunLike.coe H.knot_base⟩, b, hb,
    congrArg DFunLike.coe hg⟩

/-- The image of the knot `f` is carried onto the plane circle by a homeomorphism of `ℝ³`.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1.1, p. 41.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def IsCarriedToCircle (f : ParametrizedKnot) : Prop :=
  ∃ ψ : ℝ³ ≃ₜ ℝ³, ψ '' range f = range ParametrizedKnot.standardCircle

/-- Isotopic knots are carried to the plane circle alike.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Definition 1.2.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem isCarriedToCircle_iff_of_isotopic {f g : ParametrizedKnot} (h : f.Isotopic g) :
    IsCarriedToCircle f ↔ IsCarriedToCircle g := by
  obtain ⟨χ, hχ⟩ := TrefoilR3.Join.exists_homeomorph_of_rawIsotopic (rawIsotopic_of_isotopic h)
  have hr : χ '' range f = range g := by
    rw [← range_comp]
    exact congrArg range (funext hχ)
  constructor
  · rintro ⟨ψ, hψ⟩
    refine ⟨χ.symm.trans ψ, ?_⟩
    change (⇑ψ ∘ ⇑χ.symm) '' range g = _
    rw [image_comp, ← hr]
    exact (congrArg (⇑ψ '' ·) (χ.toEquiv.symm_image_image (range f))).trans hψ
  · rintro ⟨ψ, hψ⟩
    refine ⟨χ.trans ψ, ?_⟩
    change (⇑ψ ∘ ⇑χ) '' range f = _
    rw [image_comp, hr, hψ]

/-- The invariant on oriented knots: reparametrization keeps the image.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §1.1, p. 18.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def orientedIsCarriedToCircle : OrientedKnot → Prop :=
  Quot.lift IsCarriedToCircle fun f g h => by
    simp only [IsCarriedToCircle, range_eq_of_reparam h]

/-- The invariant on knot types: isotopy keeps it.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1.1, p. 41.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
def knotTypeIsCarriedToCircle : KnotType → Prop :=
  Quot.lift orientedIsCarriedToCircle fun K L hKL => by
    obtain ⟨f, g, hf, hg, h⟩ := hKL
    subst hf
    subst hg
    exact propext (isCarriedToCircle_iff_of_isotopic h)

/-- The plane circle is carried to itself.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, Example 1.1.2.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem isCarriedToCircle_standardCircle :
    IsCarriedToCircle ParametrizedKnot.standardCircle :=
  ⟨Homeomorph.refl _, by change id '' _ = _; rw [image_id]⟩

/-- No homeomorphism of `ℝ³` carries the image of the trefoil onto the plane circle: it would
extend to `S³` and carry the trefoil of the Clifford torus onto the great circle.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1.1, p. 41.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem not_isCarriedToCircle_trefoil : ¬ IsCarriedToCircle ParametrizedKnot.trefoil := by
  rintro ⟨ψ, hψ⟩
  have hψ' : ψ '' range TrefoilR3.trefoilR3 = range TrefoilR3.circleR3 := hψ
  obtain ⟨Ψ, hΨ⟩ := TrefoilR3.SphereExtend.extend_sphere ψ
  have hE : Ψ '' range (fun z => TrefoilR3.sig (TrefoilR3.trefoilR3 z)) =
      range TrefoilKnotTube.greatCircle := by
    rw [← range_comp]
    have e : (⇑Ψ ∘ fun z => TrefoilR3.sig (TrefoilR3.trefoilR3 z)) =
        TrefoilR3.sig ∘ (⇑ψ ∘ TrefoilR3.trefoilR3) := funext fun z => hΨ _
    rw [e, range_comp, range_comp, hψ', ← range_comp]
    exact congrArg range (funext fun z => TrefoilR3.sig_circle z)
  exact TrefoilComplement.Join.not_exists_homeomorph
    (TrefoilR3.coarseEquivalent_trans (TrefoilR3.coarseEquivalent_symm TrefoilR3.Join.sig_trefoil)
      ⟨Ψ, hE⟩)

/-- The knot type of the trefoil is not the unknot.
See more: Chmutov–Duzhin–Mostovoy, Introduction to Vassiliev Knot Invariants, §2.1.1, p. 41.
Catalogue: none; auxiliary to qt-def-n-equivalence-goussarov-equivalence. -/
theorem trefoil_ne_unknot : KnotType.mk ParametrizedKnot.trefoil ≠ KnotType.unknot := by
  intro h
  have h' := congrArg knotTypeIsCarriedToCircle h
  have hc : knotTypeIsCarriedToCircle KnotType.unknot := isCarriedToCircle_standardCircle
  exact not_isCarriedToCircle_trefoil (h'.mpr hc)

end TrefoilKnotType
