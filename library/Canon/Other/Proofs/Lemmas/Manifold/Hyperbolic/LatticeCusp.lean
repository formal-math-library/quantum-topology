import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.GaussianCusp
import Canon.Other.Proofs.Manifold.Hyperbolic.Basic
import Canon.Other.Proofs.Manifold.SolidTorus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The lattice cusp

The cusp `Torus × [0, 1)`, whose interior is the quotient of hyperbolic space by the translations
in `ℤ + ℤ i`: an example for cusps, slopes and deformed structures.
-/

noncomputable section

namespace Canon.LatticeCusp

open Canon UpperHalfSpace3 Topology
open scoped MatrixGroups

/-- The translation by the lattice vector `(m, n)`. -/
def latticeMap : Multiplicative (ℤ × ℤ) →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) where
  toFun v := IsometryEquiv.constSMul (translationMatrix ⟨v.toAdd.1, v.toAdd.2⟩)
  map_one' := by
    refine IsometryEquiv.ext fun p => ?_
    ext1
    · refine (translationMatrix_smul_base p _).trans ?_
      simp [Complex.ext_iff]
    · exact translationMatrix_smul_height p _
  map_mul' v w := by
    refine IsometryEquiv.ext fun p => ?_
    ext1
    · refine (translationMatrix_smul_base p _).trans ?_
      simp only [IsometryEquiv.coe_mul, Function.comp_apply]
      change _ = (translationMatrix _ • translationMatrix _ • p).base
      rw [translationMatrix_smul_base, translationMatrix_smul_base]
      simp [Complex.ext_iff]; constructor <;> ring
    · refine (translationMatrix_smul_height p _).trans ?_
      change _ = (translationMatrix _ • translationMatrix _ • p).height
      rw [translationMatrix_smul_height, translationMatrix_smul_height]

/-- The group of lattice translations. -/
def lattice : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := latticeMap.range

/-- The lattice translation by `(m, n)` in the group. -/
def shift (m n : ℤ) : lattice := ⟨latticeMap (.ofAdd (m, n)), _, rfl⟩

lemma exists_shift (γ : lattice) : ∃ m n, γ = shift m n := by
  obtain ⟨g, v, rfl⟩ := γ
  exact ⟨v.toAdd.1, v.toAdd.2, rfl⟩

lemma base_shift_smul (m n : ℤ) (p : UpperHalfSpace3) :
    (shift m n • p).base = p.base + ⟨m, n⟩ := translationMatrix_smul_base p _

lemma height_shift_smul (m n : ℤ) (p : UpperHalfSpace3) :
    (shift m n • p).height = p.height := translationMatrix_smul_height p _

lemma height_lattice_smul (γ : lattice) (p : UpperHalfSpace3) : (γ • p).height = p.height := by
  obtain ⟨m, n, rfl⟩ := exists_shift γ
  exact height_shift_smul m n p

/-- The cusp with its boundary torus. -/
abbrev CuspModel : Type := Torus × ↥(Set.Ico (0 : ℝ) 1)

/-- The boundary torus. -/
def edge (_ : Unit) (x : Torus) : CuspModel := (x, ⟨0, le_rfl, one_pos⟩)

/-- The interior of the cusp. -/
def inner : Set CuspModel := {x | 0 < (x.2 : ℝ)}

/-- The covering of the interior of the cusp by hyperbolic space. -/
def project (p : UpperHalfSpace3) : inner :=
  ⟨((Circle.exp (2 * Real.pi * p.base.re), Circle.exp (2 * Real.pi * p.base.im)),
      ⟨1 / (1 + p.height), by have := p.height_pos; positivity, by
        rw [div_lt_one (by have := p.height_pos; positivity)]; linarith [p.height_pos]⟩),
    show (0 : ℝ) < 1 / (1 + p.height) by have := p.height_pos; positivity⟩

lemma continuous_project : Continuous project := by
  have hb := continuous_base
  have ht := continuous_height
  have h0 : ∀ p : UpperHalfSpace3, 1 + p.height ≠ 0 := fun p => by linarith [p.height_pos]
  refine Continuous.subtype_mk ?_ _
  refine Continuous.prodMk ?_ (Continuous.subtype_mk ?_ _) <;> fun_prop (disch := assumption)

/-- Coordinates `(x, y, 1 / (1 + t))` on hyperbolic space. -/
def coords : UpperHalfSpace3 ≃ₜ (ℝ × ℝ) × ↥(Set.Ioo (0 : ℝ) 1) where
  toFun p := ((p.base.re, p.base.im), ⟨1 / (1 + p.height), by
    have := p.height_pos; positivity, by
      rw [div_lt_one (by have := p.height_pos; positivity)]; linarith [p.height_pos]⟩)
  invFun v := ⟨⟨v.1.1, v.1.2⟩, 1 / (v.2 : ℝ) - 1, by
    rw [sub_pos, lt_div_iff₀ v.2.2.1]; linarith [v.2.2.2]⟩
  left_inv p := by ext1 <;> simp
  right_inv v := by
    refine Prod.ext rfl (Subtype.ext ?_)
    simp
  continuous_toFun := by
    have hb := continuous_base
    have ht := continuous_height
    have h0 : ∀ p : UpperHalfSpace3, 1 + p.height ≠ 0 := fun p => by linarith [p.height_pos]
    refine Continuous.prodMk (by fun_prop) (Continuous.subtype_mk ?_ _)
    fun_prop (disch := assumption)
  continuous_invFun := by
    have h0 : ∀ v : (ℝ × ℝ) × ↥(Set.Ioo (0 : ℝ) 1), (v.2 : ℝ) ≠ 0 := fun v => ne_of_gt v.2.2.1
    refine continuous_induced_rng.2 ?_
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop (disch := assumption)

lemma isOpenMap_project : IsOpenMap project := by
  intro V hV
  have hexp : IsOpenMap (fun x : ℝ => Circle.exp (2 * Real.pi * x)) :=
    Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.comp
      (Homeomorph.mulLeft₀ (2 * Real.pi) Real.two_pi_pos.ne').isOpenMap
  have hmap := (hexp.prodMap hexp).prodMap (IsOpenMap.id (X := ↥(Set.Ioo (0 : ℝ) 1)))
  have hW := hmap _ (coords.isOpenMap V hV)
  let k : inner → Torus × ↥(Set.Ioo (0 : ℝ) 1) := fun x => (x.1.1, ⟨x.1.2, x.2, x.1.2.2.2⟩)
  have hk : Continuous k := by fun_prop
  convert hW.preimage hk using 1
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨coords p, ⟨p, hp, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨p, hp, rfl⟩, h⟩
    refine ⟨p, hp, Subtype.ext (Prod.ext (congrArg Prod.fst h :) (Subtype.ext ?_))⟩
    exact (congrArg (fun y => (y.2 : ℝ)) h :)

lemma project_eq_iff (p q : UpperHalfSpace3) :
    project p = project q ↔ ∃ γ : lattice, γ • q = p := by
  constructor
  · intro h
    have h1 := congrArg (fun x : inner => x.1.1.1) h
    have h2 := congrArg (fun x : inner => x.1.1.2) h
    have h3 := congrArg (fun x : inner => (x.1.2 : ℝ)) h
    simp only [project, Circle.exp_eq_exp] at h1 h2 h3
    obtain ⟨m, hm⟩ := h1
    obtain ⟨n, hn⟩ := h2
    have hm' : p.base.re = q.base.re + m := by nlinarith [Real.two_pi_pos]
    have hn' : p.base.im = q.base.im + n := by nlinarith [Real.two_pi_pos]
    refine ⟨shift m n, ?_⟩
    ext1
    · rw [base_shift_smul]
      exact Complex.ext (by simpa using hm'.symm) (by simpa using hn'.symm)
    · rw [height_shift_smul]
      simpa using h3.symm
  · rintro ⟨γ, rfl⟩
    obtain ⟨m, n, rfl⟩ := exists_shift γ
    refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_)) <;>
      simp only [project, base_shift_smul, height_shift_smul] <;>
      refine Circle.exp_eq_exp.2 ?_
    · exact ⟨m, by simp; ring⟩
    · exact ⟨n, by simp; ring⟩

lemma project_surjective : Function.Surjective project := by
  intro x
  obtain ⟨a, ha⟩ := Circle.exp_surjective x.1.1.1
  obtain ⟨b, hb⟩ := Circle.exp_surjective x.1.1.2
  have hs := x.2
  have hs' := x.1.2.2.2
  refine ⟨coords.symm ((a / (2 * Real.pi), b / (2 * Real.pi)), ⟨x.1.2, hs, hs'⟩), ?_⟩
  refine Subtype.ext (Prod.ext (Prod.ext ?_ ?_) (Subtype.ext ?_))
  · simpa [project, coords, mul_div_cancel₀ _ Real.two_pi_pos.ne'] using ha
  · simpa [project, coords, mul_div_cancel₀ _ Real.two_pi_pos.ne'] using hb
  · simp [project, coords]

/-- The hyperbolic structure on the interior of the cusp. -/
def structureMap : inner ≃ₜ MulAction.orbitRel.Quotient lattice UpperHalfSpace3 :=
  let f : MulAction.orbitRel.Quotient lattice UpperHalfSpace3 → inner :=
    Quotient.lift project fun p q (h : p ∈ MulAction.orbit lattice q) => (project_eq_iff p q).2 h
  have hb : Function.Bijective f :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q h => Quotient.sound ((project_eq_iff p q).1 h),
      fun x => let ⟨p, hp⟩ := project_surjective x; ⟨Quotient.mk _ p, hp⟩⟩
  (Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective f hb)
    (continuous_project.quotient_lift _) fun V hV => by
      convert isOpenMap_project _ (hV.preimage continuous_quotient_mk') using 1
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨p, rfl⟩ := Quotient.mk_surjective a
        exact ⟨p, ha, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quotient.mk _ p, hp, rfl⟩).symm

lemma structureMap_symm_mk (p : UpperHalfSpace3) :
    structureMap.symm (Quotient.mk (MulAction.orbitRel lattice UpperHalfSpace3) p) = project p :=
  rfl

/-- The lattice translations uniformize the interior of the cusp. -/
theorem isUniformizingGroup_lattice : IsUniformizingGroup lattice inner where
  properlyDiscontinuous := by
    refine ⟨fun {K L} hK hL => ?_⟩
    obtain ⟨A, hA⟩ := (hK.union hL).exists_bound_of_continuousOn continuous_base.continuousOn
    obtain ⟨N, hN⟩ : ∃ N : ℤ, 2 * A ≤ N := ⟨⌈2 * A⌉, Int.le_ceil _⟩
    refine (((Set.finite_Icc (-N) N).prod (Set.finite_Icc (-N) N)).image
      (fun v => shift v.1 v.2)).subset fun γ hne => ?_
    obtain ⟨m, n, rfl⟩ := exists_shift γ
    obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := hne
    refine ⟨(m, n), ?_, rfl⟩
    have h1 := hA p (Or.inl hp)
    have h2 := hA _ (Or.inr hx)
    change ‖(shift m n • p).base‖ ≤ A at h2
    rw [base_shift_smul] at h2
    have h3 := norm_sub_le (p.base + ⟨(m : ℝ), (n : ℝ)⟩) p.base
    rw [add_sub_cancel_left] at h3
    have hm := (Complex.abs_re_le_norm ⟨(m : ℝ), (n : ℝ)⟩).trans h3
    have hn := (Complex.abs_im_le_norm ⟨(m : ℝ), (n : ℝ)⟩).trans h3
    simp only [abs_le] at hm hn
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> refine Int.cast_le.1 (?_ : (_ : ℝ) ≤ _) <;> push_cast <;>
      linarith
  eq_one_of_smul_eq := by
    intro γ p h
    obtain ⟨m, n, rfl⟩ := exists_shift γ
    have h' := congrArg UpperHalfSpace3.base h
    rw [base_shift_smul, add_eq_left] at h'
    obtain rfl : m = 0 := by simpa using congrArg Complex.re h'
    obtain rfl : n = 0 := by simpa using congrArg Complex.im h'
    exact Subtype.ext (map_one latticeMap)
  nonempty_homeomorph := ⟨structureMap⟩

/-- One parametrised torus as a family of tori. -/
def torusFamily : ((_ : Unit) × Torus) ≃ₜ Torus where
  toEquiv := Equiv.uniqueSigma fun _ => Torus
  continuous_toFun := continuous_sigma fun _ => continuous_id
  continuous_invFun := continuous_sigmaMk (ι := Unit) (σ := fun _ => Torus) (i := ())

lemma isEmbedding_edge : IsEmbedding fun x : (_ : Unit) × Torus => edge x.1 x.2 :=
  (isEmbedding_prodMkLeft _).comp torusFamily.isEmbedding

lemma iUnion_range_edge : ⋃ i, Set.range (edge i) = innerᶜ := by
  ext x
  simp only [Set.mem_iUnion, Set.mem_range, inner, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
  exact ⟨fun ⟨_, z, hz⟩ => hz ▸ le_rfl,
    fun h => ⟨(), x.1, Prod.ext rfl (Subtype.ext (le_antisymm x.2.2.1 h))⟩⟩

lemma image_lattice_smul {γ : lattice} {S : Set UpperHalfSpace3}
    (h : ∀ (δ : lattice) (p : UpperHalfSpace3), p ∈ S → δ • p ∈ S) :
    (fun p => γ • p) '' S = S :=
  Set.Subset.antisymm (Set.image_subset_iff.2 fun p hp => h γ p hp)
    fun p hp => ⟨γ⁻¹ • p, h _ p hp, smul_inv_smul γ p⟩

end Canon.LatticeCusp

end
