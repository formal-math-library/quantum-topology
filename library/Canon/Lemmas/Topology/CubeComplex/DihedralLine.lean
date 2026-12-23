/-
The infinite dihedral group acting on the line.
-/
import Canon.Lemmas.GroupTheory.WordHyperbolicCriteria
import Canon.Lemmas.Topology.CubeComplex.Combinatorial
import Canon.Lemmas.Topology.CubeComplex.Line
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.ConstMulAction

/-!
# The infinite dihedral group acting on the line

The isometries of the integers form a word-hyperbolic group: the Cayley graph of two reflections
is a line. It acts properly and cocompactly on the cube complex of the real line, not freely,
and its translations are a subgroup of index two whose quotient complex, a circle, is special.

* `CubeComplex.isSpecial_of_isEmpty`: every graph is special.
* `CubeComplex.DihedralLine.Isom`: the group, with its action on the line.
-/

universe u

noncomputable section

namespace CubeComplex

/-- A complex without squares, a graph, is special. -/
theorem isSpecial_of_isEmpty {X : Type u} [TopologicalSpace X] (K : CubeComplex X)
    (h : ∀ n, IsEmpty (K.cell (n + 2))) : K.IsSpecial := by
  have hadj : ∀ a b, ¬K.Adjacent a b := fun a b ⟨_, e, _⟩ => (h 0).false e
  have hpar : ∀ a b, K.Parallel a b → a = b := fun a b hab => by
    induction hab with
    | rel a b hab => exact ((h 0).false hab.choose).elim
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ ih ih' => exact ih.trans ih'
  refine ⟨K.isNonpositivelyCurved_of_isEmpty h, fun a ha => ?_,
    fun ⟨a, b, hab, _⟩ => hadj a b hab, fun ⟨a, b, hne, _, hab, _⟩ => hne (hpar a b hab),
    fun ⟨_, _, a, b, _, hab, _⟩ => hadj a b hab.1⟩
  have h2 := congrArg Prod.snd (hpar _ _ ha)
  simp [End.reverse] at h2

namespace DihedralLine

/-- An isometry `x ↦ ±x + shift` of the integers. -/
@[ext]
structure Isom where
  /-- The image of the origin. -/
  shift : ℤ
  /-- Whether the orientation is reversed. -/
  flip : Bool
deriving DecidableEq

/-- The sign by which an isometry multiplies. -/
def Isom.sign (g : Isom) : ℤ :=
  if g.flip then -1 else 1

/-- The composite of two isometries. -/
def Isom.comp (g h : Isom) : Isom :=
  ⟨g.shift + g.sign * h.shift, g.flip ^^ h.flip⟩

/-- Composition of isometries is associative. -/
theorem Isom.comp_assoc : ∀ g h i : Isom, (g.comp h).comp i = g.comp (h.comp i) := by
  rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ ⟨c, _ | _⟩ <;> simp [Isom.comp, Isom.sign] <;> omega

instance : Group Isom where
  mul := Isom.comp
  one := ⟨0, false⟩
  inv g := ⟨-(g.sign * g.shift), g.flip⟩
  mul_assoc := Isom.comp_assoc
  one_mul := by
    rintro ⟨a, _ | _⟩ <;> refine Isom.ext ?_ rfl <;> show 0 + _ = a <;> simp [Isom.sign]
  mul_one := by
    rintro ⟨a, _ | _⟩ <;> refine Isom.ext ?_ rfl <;> show a + _ * 0 = a <;> simp
  inv_mul_cancel := by
    rintro ⟨a, _ | _⟩ <;> refine Isom.ext ?_ rfl <;>
      show -(_ * a) + _ * a = 0 <;> simp [Isom.sign]

instance : MulAction Isom ℝ where
  smul g x := g.sign * x + g.shift
  one_smul x := by
    show ((1 : ℤ) : ℝ) * x + ((0 : ℤ) : ℝ) = x
    simp
  mul_smul := by
    rintro ⟨a, _ | _⟩ ⟨b, _ | _⟩ x
    · show ((1 : ℤ) : ℝ) * x + ((a + 1 * b : ℤ) : ℝ) = (1 : ℤ) * ((1 : ℤ) * x + b) + a
      push_cast; ring
    · show ((-1 : ℤ) : ℝ) * x + ((a + 1 * b : ℤ) : ℝ) = (1 : ℤ) * ((-1 : ℤ) * x + b) + a
      push_cast; ring
    · show ((-1 : ℤ) : ℝ) * x + ((a + -1 * b : ℤ) : ℝ) = (-1 : ℤ) * ((1 : ℤ) * x + b) + a
      push_cast; ring
    · show ((1 : ℤ) : ℝ) * x + ((a + -1 * b : ℤ) : ℝ) = (-1 : ℤ) * ((-1 : ℤ) * x + b) + a
      push_cast; ring

/-- The translation by an integer. -/
def translation (k : ℤ) : Isom := ⟨k, false⟩

/-- The reflection `x ↦ -x + k`. -/
def reflection (k : ℤ) : Isom := ⟨k, true⟩

/-- A translation moves a point by its integer. -/
theorem translation_smul (k : ℤ) (x : ℝ) : translation k • x = x + k := by
  show ((1 : ℤ) : ℝ) * x + k = x + k
  simp

/-- A reflection negates a point and adds its integer. -/
theorem reflection_smul (k : ℤ) (x : ℝ) : reflection k • x = -x + k := by
  show ((-1 : ℤ) : ℝ) * x + k = -x + k
  simp

/-- Two translations compose to a translation. -/
theorem translation_mul_translation (a b : ℤ) :
    translation a * translation b = translation (a + b) :=
  Isom.ext (show a + 1 * b = a + b by rw [one_mul]) rfl

/-- A translation after a reflection is a reflection. -/
theorem translation_mul_reflection (a b : ℤ) :
    translation a * reflection b = reflection (a + b) :=
  Isom.ext (show a + 1 * b = a + b by rw [one_mul]) rfl

/-- Two reflections compose to a translation. -/
theorem reflection_mul_reflection (a b : ℤ) :
    reflection a * reflection b = translation (a - b) :=
  Isom.ext (show a + -1 * b = a - b by ring) rfl

/-- The inverse of a translation. -/
theorem inv_translation (a : ℤ) : (translation a)⁻¹ = translation (-a) :=
  Isom.ext (show -(1 * a) = -a by rw [one_mul]) rfl

/-- Every element is a translation or a reflection. -/
theorem eq_translation_or_reflection (g : Isom) :
    ∃ k, g = translation k ∨ g = reflection k := by
  obtain ⟨k, _ | _⟩ := g
  exacts [⟨k, Or.inl rfl⟩, ⟨k, Or.inr rfl⟩]

/-- Vertices of the line go to vertices. -/
theorem smul_vertex (g : Isom) (e : ℤ) (x : Cube 0) :
    g • Line.point 0 e x = Line.point 0 (g.sign * e + g.shift : ℤ) x := by
  show (g.sign : ℝ) * (e : ℝ) + g.shift = ((g.sign * e + g.shift : ℤ) : ℝ)
  push_cast; ring

/-- A translation carries an edge to an edge, keeping its direction. -/
theorem translation_smul_edge (k e : ℤ) (x : Cube 1) :
    translation k • Line.point 1 e x = Line.point 1 (e + k : ℤ) x := by
  rw [translation_smul]
  show (e : ℝ) + x 0 + k = ((e + k : ℤ) : ℝ) + x 0
  push_cast; ring

/-- A reflection carries an edge to an edge, reversing it. -/
theorem reflection_smul_edge (k e : ℤ) (x : Cube 1) :
    reflection k • Line.point 1 e x =
      Line.point 1 (-e - 1 + k : ℤ) ((⟨1, fun _ => true⟩ : CubeIsometry 1).apply x) := by
  rw [reflection_smul]
  show -((e : ℝ) + x 0) + k = ((-e - 1 + k : ℤ) : ℝ) + (unitInterval.symm (x 0) : ℝ)
  rw [unitInterval.coe_symm_eq]
  push_cast; ring

/-- The action on the line is cubical. -/
theorem isCubicalAction : Line.complex.IsCubicalAction Isom := fun g n e => by
  rcases n with _ | _ | n
  · exact ⟨(g.sign * (show ℤ from e) + g.shift : ℤ), CubeIsometry.id 0, fun x =>
      (CubeIsometry.id_apply x).symm ▸ smul_vertex g e x⟩
  · obtain ⟨k, rfl | rfl⟩ := eq_translation_or_reflection g
    · exact ⟨((show ℤ from e) + k : ℤ), CubeIsometry.id 1, fun x =>
        (CubeIsometry.id_apply x).symm ▸ translation_smul_edge k e x⟩
    · exact ⟨(-(show ℤ from e) - 1 + k : ℤ), ⟨1, fun _ => true⟩, reflection_smul_edge k e⟩
  · exact Empty.elim e

/-- Stabilisers of points have at most two elements. -/
theorem finite_stabilizer (x : ℝ) : {g : Isom | g • x = x}.Finite := by
  refine ((Set.finite_singleton (translation 0)).union
    (Set.finite_singleton (reflection ⌊2 * x⌋))).subset fun g hg => ?_
  change g • x = x at hg
  obtain ⟨k, rfl | rfl⟩ := eq_translation_or_reflection g
  · left
    have hk : (k : ℝ) = 0 := by rw [translation_smul] at hg; linarith
    rw [Int.cast_eq_zero.1 hk]
    rfl
  · right
    have hk : (k : ℝ) = 2 * x := by rw [reflection_smul] at hg; linarith
    rw [Set.mem_singleton_iff, ← hk, Int.floor_intCast]

/-- The action on the line is proper. -/
theorem properlyDiscontinuousSMul : ProperlyDiscontinuousSMul Isom ℝ :=
  isCubicalAction.properlyDiscontinuousSMul_iff.2 finite_stabilizer

/-- The action on the line is cocompact. -/
theorem compactSpace_quotient : CompactSpace (MulAction.orbitRel.Quotient Isom ℝ) :=
  isCubicalAction.compactSpace_iff.2 ⟨{⟨0, (0 : ℤ)⟩, ⟨1, (0 : ℤ)⟩}, by simp, fun ⟨n, e⟩ => by
    rcases n with _ | _ | n
    · refine ⟨_, Or.inl rfl, translation (show ℤ from e), ?_⟩
      simp [cubeCentre, Line.complex, Line.point]
      exact (translation_smul _ _).trans (zero_add _)
    · refine ⟨_, Or.inr rfl, translation (show ℤ from e), ?_⟩
      simp [cubeCentre, Line.complex, Line.point]
      exact (translation_smul _ _).trans (add_comm _ _)
    · exact Empty.elim e⟩

/-- The subgroup of translations. -/
def translations : Subgroup Isom where
  carrier := Set.range translation
  one_mem' := ⟨0, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a + b, (translation_mul_translation a b).symm⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨-a, (inv_translation a).symm⟩

/-- The translations have index two. -/
theorem index_translations : translations.index = 2 := by
  refine Subgroup.index_eq_two_iff.2 ⟨reflection 0, fun g => ?_⟩
  have hne : ∀ k, reflection k ∉ translations := fun k ⟨j, hj⟩ => by
    simp [reflection, translation] at hj
  obtain ⟨k, rfl | rfl⟩ := eq_translation_or_reflection g
  · exact Or.inr ⟨⟨k, rfl⟩, translation_mul_reflection k 0 ▸ hne _⟩
  · exact Or.inl ⟨⟨k - 0, (reflection_mul_reflection k 0).symm⟩, hne k⟩

/-- The translations have finite index. -/
theorem finiteIndex_translations : translations.FiniteIndex :=
  ⟨by simp [index_translations]⟩

/-- The translations act freely. -/
theorem isCancelSMul_translations : IsCancelSMul translations ℝ := by
  refine ⟨fun g h x hgh => ?_⟩
  obtain ⟨g, a, rfl⟩ := g
  obtain ⟨h, b, rfl⟩ := h
  have : translation a • x = translation b • x := hgh
  rw [translation_smul, translation_smul] at this
  simp only [add_right_inj, Int.cast_inj] at this
  subst this
  rfl

/-- The whole group does not act freely. -/
theorem not_isCancelSMul : ¬IsCancelSMul Isom ℝ := fun h => by
  have h1 : reflection 0 = 1 :=
    IsCancelSMul.eq_one_of_smul (x := (0 : ℝ)) (by simp [reflection_smul])
  have h2 := congrArg (fun g : Isom => g • (1 : ℝ)) h1
  simp [reflection_smul] at h2
  linarith

/-- The reflections at an end and at the middle of an edge. -/
def generators : Set Isom := {reflection 0, reflection 1}

/-- The two reflections generate the group. -/
theorem closure_generators : Subgroup.closure generators = ⊤ := by
  have h0 : reflection 0 ∈ Subgroup.closure generators := Subgroup.subset_closure (Or.inl rfl)
  have h1 : translation 1 ∈ Subgroup.closure generators := by
    rw [show translation 1 = reflection 1 * reflection 0 by simp [reflection_mul_reflection]]
    exact mul_mem (Subgroup.subset_closure (Or.inr rfl)) h0
  have ht : ∀ k, translation k ∈ Subgroup.closure generators := fun k => by
    induction k using Int.induction_on with
    | zero => exact one_mem _
    | succ i ih => exact translation_mul_translation i 1 ▸ mul_mem ih h1
    | pred i ih =>
      rw [sub_eq_add_neg, ← translation_mul_translation]
      exact mul_mem ih (inv_translation 1 ▸ inv_mem h1)
  refine eq_top_iff.2 fun g _ => ?_
  obtain ⟨k, rfl | rfl⟩ := eq_translation_or_reflection g
  · exact ht k
  · simpa [translation_mul_reflection] using mul_mem (ht k) h0

/-- The place of an element on the Cayley graph: the image of `1 / 4`, counted in half-edges. -/
def place (g : Isom) : ℤ :=
  if g.flip then 2 * g.shift - 1 else 2 * g.shift

/-- The place of a translation. -/
theorem place_translation (k : ℤ) : place (translation k) = 2 * k := rfl

/-- The place of a reflection. -/
theorem place_reflection (k : ℤ) : place (reflection k) = 2 * k - 1 := rfl

/-- The Cayley graph of the two reflections is the line. -/
theorem isTree_mulCayley : (SimpleGraph.mulCayley generators).IsTree := by
  have hadj : ∀ g h, (SimpleGraph.mulCayley generators).Adj g h →
      place h = place g + 1 ∨ place g = place h + 1 := by
    intro g h hgh
    rw [SimpleGraph.mulCayley_adj] at hgh
    have key : ∀ g, ∀ s ∈ generators,
        place (g * s) = place g + 1 ∨ place g = place (g * s) + 1 := by
      rintro g s (rfl | rfl) <;> obtain ⟨k, rfl | rfl⟩ := eq_translation_or_reflection g <;>
        simp only [translation_mul_reflection, reflection_mul_reflection, place_translation,
          place_reflection] <;> omega
    obtain ⟨-, hs | hs⟩ := hgh
    · simpa using key g _ hs
    · exact (key h _ hs).symm.imp (by simp) (by simp)
  have hinj : Function.Injective place := fun g h hgh => by
    obtain ⟨a, rfl | rfl⟩ := eq_translation_or_reflection g <;>
      obtain ⟨b, rfl | rfl⟩ := eq_translation_or_reflection h <;>
      simp only [place_translation, place_reflection] at hgh
    · rw [show a = b by omega]
    · omega
    · omega
    · rw [show a = b by omega]
  refine ⟨SimpleGraph.connected_mulCayley closure_generators, fun v c hc => ?_⟩
  obtain ⟨m, hm, hmax⟩ := c.support.toFinset.exists_max_image place ⟨v, by simp⟩
  rw [List.mem_toFinset] at hm
  set d := c.rotate m hm with hd
  have hdc : d.IsCycle := hc.rotate hm
  have hle : ∀ x ∈ d.support, place x ≤ place m := fun x hx =>
    hmax x (List.mem_toFinset.2 ((SimpleGraph.Walk.mem_support_rotate_iff c m hm).1 hx))
  have hlast : (SimpleGraph.mulCayley generators).Adj m d.penultimate :=
    (d.adj_penultimate hdc.not_nil).symm
  have hfirst := d.adj_snd hdc.not_nil
  refine hdc.snd_ne_penultimate (hinj ?_)
  have h1 := hle _ (d.getVert_mem_support 1)
  have h2 := hle d.penultimate (d.getVert_mem_support _)
  have e1 := hadj _ _ hfirst
  have e2 := hadj _ _ hlast
  change place d.snd ≤ place m at h1
  omega

/-- The infinite dihedral group is word-hyperbolic. -/
theorem isWordHyperbolic : Group.IsWordHyperbolic Isom :=
  (Group.isWordHyperbolic_iff_exists_isCentredHyperbolic _).2
    ⟨generators, (Set.finite_singleton _).insert _, closure_generators, 1, isTree_mulCayley.isCentredHyperbolic⟩

/-- The orbit space of the translations has a quotient complex without squares, which is
special. -/
theorem exists_special_quotient : ∃ L : CubeComplex (MulAction.orbitRel.Quotient translations ℝ),
    Line.complex.IsQuotientComplex translations L ∧ L.IsSpecial := by
  have := isCancelSMul_translations
  have hact : Line.complex.IsCubicalAction translations := fun g => isCubicalAction (g : Isom)
  obtain ⟨L, hL⟩ := hact.exists_isQuotientComplex
  refine ⟨L, hL, L.isSpecial_of_isEmpty fun n => ⟨fun a => ?_⟩⟩
  exact Empty.elim (hL.exists_lift Quotient.mk_surjective a).choose

end DihedralLine

end CubeComplex

end
