import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Exclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Outside.InnerDifferential
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# Chains of the inside and the exclusion of marks inside

The chains on given crossings and rows with coefficients in given marks form a subspace. Where the
coefficients of the rows inside a replacement only use given marks, the projection that excludes
marks inside carries these chains of the inside to those of the coarser inside, and so do the lift
and the inclusion back.

## Main definitions

* `LinkMarking.chainsOn`: chains on given crossings and rows with coefficients in given marks;
* `DiagramMatching.innerChains`: those of the inside of a replacement;
* `DiagramMatching.HasInnerMarks`: the coefficients of the inner rows use given marks only.

## Main results

* `LinkMarking.Refinement.project_mem_chainsOn`, `LinkMarking.Refinement.lift_mem_chainsOn`;
* `DiagramMatching.inclusion_mem_innerChains`.
-/

noncomputable section

open MvPolynomial

namespace Canon.LinkHomology.KhovanovRozansky

namespace LinkMarking

variable {D : LinkDiagram} {μ ν : LinkMarking D}

/-- Renaming carries polynomials in some marks to polynomials in their images. -/
lemma rename_mem_supported {σ τ K : Type*} [CommRing K] {f : σ → τ} {A : Set σ} {B : Set τ}
    (h : Set.MapsTo f A B) {P : MvPolynomial σ K} (hP : P ∈ supported K A) :
    rename f P ∈ supported K B := by
  have : (supported K A).map (rename f) ≤ supported K B := by
    rw [supported_eq_adjoin_X, AlgHom.map_adjoin]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [rename_X]
    exact Algebra.subset_adjoin ⟨f x, h hx, rfl⟩
  exact this ⟨P, hP, rfl⟩

/-- The chains on the crossings `χ` and the rows `ρ` with coefficients in the marks `A`. -/
def chainsOn (μ : LinkMarking D) (A : Set μ.InternalMark) (ρ : Set (Fin μ.numRows))
    (χ : Set (Fin D.numCrossings)) : Submodule ℚ μ.Chain where
  carrier := {v | ∀ t S, v t S ∈ supported _ A ∧ (v t S ≠ 0 → ↑t ⊆ χ ∧ ↑S ⊆ ρ)}
  zero_mem' _ _ := ⟨zero_mem _, fun h => absurd rfl h⟩
  add_mem' {u v} hu hv t S := by
    refine ⟨add_mem (hu t S).1 (hv t S).1, fun h => ?_⟩
    by_cases hu' : u t S = 0
    · exact (hv t S).2 fun hv' => h (by simp [hu', hv'])
    · exact (hu t S).2 hu'
  smul_mem' q v hv t S := ⟨(supported _ A).toSubmodule.smul_of_tower_mem q (hv t S).1,
    fun h => (hv t S).2 fun h' => h (by simp [h'])⟩

namespace Refinement

variable (R : μ.Refinement ν) {A : Set ν.InternalMark} {ρ : Set (Fin ν.numRows)}
  {χ : Set (Fin D.numCrossings)}

/-- The projection keeps chains on given crossings and rows. -/
lemma project_mem_chainsOn {v : ν.Chain} (hv : v ∈ ν.chainsOn A ρ χ) :
    R.project v ∈ μ.chainsOn (R.retract '' A) (R.row ⁻¹' ρ) χ := fun t S => by
  rw [R.project_apply]
  refine ⟨rename_mem_supported (Set.mapsTo_image _ _) (hv t _).1, fun h => ?_⟩
  obtain ⟨ht, hS⟩ := (hv t (S.map R.row)).2 fun e => h (by rw [e, map_zero])
  exact ⟨ht, fun r hr => hS (Finset.mem_map_of_mem _ hr)⟩

/-- So does the lift, where the lifts of the marks are among the given ones. -/
lemma lift_mem_chainsOn (hA : ∀ x ∈ A, R.mark (R.retract x) ∈ A) {u : μ.Chain}
    (hu : u ∈ μ.chainsOn (R.retract '' A) (R.row ⁻¹' ρ) χ) : R.lift u ∈ ν.chainsOn A ρ χ := by
  intro t T
  by_cases hT : ↑T ⊆ Set.range R.row
  · obtain ⟨S, rfl⟩ := R.exists_map_row_eq hT
    rw [R.lift_map]
    refine ⟨rename_mem_supported (by rintro _ ⟨x, hx, rfl⟩; exact hA x hx) (hu t S).1,
      fun h => ?_⟩
    obtain ⟨ht, hS⟩ := (hu t S).2 fun e => h (by rw [e, map_zero])
    exact ⟨ht, fun r hr => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hr
      exact hS hi⟩
  · rw [R.lift_apply_of_not_subset _ _ hT]
    exact ⟨zero_mem _, fun h => absurd rfl h⟩

variable {R} {l : Fin ν.arcs.length} (e : R.ArcSection l)

/-- The quotient by the difference of the ends of the arc uses no further marks. -/
lemma quot_mem_supported (he : ∀ u, e.lift u = rename R.mark u)
    (hA : ∀ x ∈ A, R.mark (R.retract x) ∈ A) (hl : ν.arcDiff l ∈ supported _ A) {P : ν.Ring}
    (hP : P ∈ supported _ A) : e.quot P ∈ supported _ A := by
  classical
  let φ : ν.Ring →ₐ[MvPolynomial (Fin 0) ℚ] ν.Ring := aeval fun x => if x ∈ A then X x else 0
  have hfix : ∀ u : ν.Ring, u ∈ supported (MvPolynomial (Fin 0) ℚ) A → φ u = u := by
    intro u hu
    rw [supported_eq_range_rename] at hu
    obtain ⟨u, rfl⟩ := hu
    show (φ.comp (rename Subtype.val)) u = rename Subtype.val u
    refine congrFun (congrArg DFunLike.coe (algHom_ext fun x => ?_)) u
    rw [AlgHom.comp_apply, rename_X, aeval_X, if_pos x.2]
  have hrange : ∀ u : ν.Ring, φ u ∈ supported (MvPolynomial (Fin 0) ℚ) A := fun u => by
    refine (show φ.range ≤ supported (MvPolynomial (Fin 0) ℚ) A from ?_) ⟨u, rfl⟩
    rw [← Algebra.adjoin_range_eq_range_aeval]
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A
    · simp only [hx, if_true]
      exact Algebra.subset_adjoin ⟨x, hx, rfl⟩
    · simp only [hx, if_false]
      exact zero_mem _
  have hmem : ν.arcDiff l * e.quot P ∈ supported _ A := by
    rw [e.mul_quot, he]
    exact sub_mem hP (rename_mem_supported (by rintro _ ⟨x, hx, rfl⟩; exact hA x hx)
      (rename_mem_supported (Set.mapsTo_image R.retract A) hP))
  have h : ν.arcDiff l * φ (e.quot P) = ν.arcDiff l * e.quot P := by
    conv_rhs => rw [← hfix _ hmem, map_mul, hfix _ hl]
  have h' : φ (e.quot P) = e.quot P := by
    rw [← e.quot_mul (φ (e.quot P)), h, e.quot_mul]
  exact h' ▸ hrange _

end Refinement

end LinkMarking

open LinkMarking LinkMarking.Refinement

namespace DiagramMatching

variable {D D' : LinkDiagram} (L : DiagramMatching D D')

/-- The chains of the inside with coefficients in the marks `A`. -/
abbrev innerChains (A : Set L.marking.InternalMark) : Submodule ℚ L.marking.Chain :=
  L.marking.chainsOn A ↑L.innerRows ↑L.innerCrossings

/-- The coefficients of the rows inside use the marks `A` only. -/
def HasInnerMarks (n : ℕ) (A : Set L.marking.InternalMark) : Prop :=
  ∀ r ∈ L.innerRows, ∀ s, L.marking.first n s r ∈ supported _ A ∧
    L.marking.second s r ∈ supported _ A

variable {L} {n : ℕ} {μ : LinkMarking D} {R : μ.Refinement L.marking} {h : L.AddsInside R}
  {A : Set L.marking.InternalMark}

lemma mem_innerRows_coarsen {r : Fin μ.numRows} :
    r ∈ (L.coarsen h).innerRows ↔ R.row r ∈ L.innerRows := by
  refine (L.coarsen h).mem_innerRows.trans (Iff.trans ?_ L.mem_innerRows.symm)
  constructor
  · rintro hr r' (⟨c, c', t, hc, e, rfl⟩ | ⟨j, j', hj, e, rfl⟩)
    · exact hr _ (.inl ⟨c, c', t, hc, R.row.injective (e.trans (R.row_castAdd _).symm), rfl⟩)
    · obtain ⟨i, rfl⟩ := h.arcs j j' hj
      exact hr _ (.inr ⟨i, j', mem_coarsen_arcs.2 hj,
        R.row.injective (e.trans (R.row_natAdd _).symm), rfl⟩)
  · rintro hr r' (⟨c, c', t, hc, rfl, rfl⟩ | ⟨i, j', hj, rfl, rfl⟩)
    · exact hr _ (.inl ⟨c, c', t, hc, R.row_castAdd _, rfl⟩)
    · exact hr _ (.inr ⟨_, j', mem_coarsen_arcs.1 hj, R.row_natAdd _, rfl⟩)

lemma innerChains_coarsen (B : Set μ.InternalMark) :
    (L.coarsen h).innerChains B = μ.chainsOn B (R.row ⁻¹' ↑L.innerRows) ↑L.innerCrossings :=
  congrArg (fun ρ => μ.chainsOn B ρ ↑L.innerCrossings)
    (Set.ext fun _ => mem_innerRows_coarsen)

/-- Excluding marks inside keeps the inner coefficients in the images of the marks. -/
lemma HasInnerMarks.coarsen (hA : L.HasInnerMarks n A) :
    (L.coarsen h).HasInnerMarks n (R.retract '' A) := by
  intro (r : Fin μ.numRows) hr s
  obtain ⟨h₁, h₂⟩ := hA _ (mem_innerRows_coarsen.1 hr) s
  exact ⟨R.retract_first n s r ▸ rename_mem_supported (Set.mapsTo_image _ _) h₁,
    R.retract_second s r ▸ rename_mem_supported (Set.mapsTo_image _ _) h₂⟩

/-- The coefficients of a row outside only use marks kept by exclusion inside. -/
lemma first_second_mem_of_notMem_innerRows (h : L.AddsInside R) {r : Fin L.marking.numRows}
    (hr : r ∉ L.innerRows) (s : Finset (Fin D.numCrossings)) :
    L.marking.first n s r ∈ supported _ (Set.range R.mark) ∧
      L.marking.second s r ∈ supported _ (Set.range R.mark) := by
  let Z : Subalgebra (MvPolynomial (Fin 0) ℚ) L.marking.Ring := supported _ (Set.range R.mark)
  show _ ∈ Z ∧ _ ∈ Z
  obtain ⟨r', ⟨c, c', t, hc, rfl, -⟩ | ⟨j, j', hj, rfl, -⟩⟩ :=
    not_forall_not.1 (mt L.mem_innerRows.2 hr)
  · have hz : ∀ k, L.marking.cornerVariable c k ∈ Z := fun k => by
      unfold Marking.cornerVariable
      obtain ⟨m, m', hm, e, -⟩ := L.slot_eq c c' hc
        ((if (VirtualTangleDiagram.ofLinkDiagram D).isPositive c then ![2, 1, 0, 3]
          else ![3, 2, 1, 0]) k)
      rw [e]
      exact Algebra.subset_adjoin (Set.mem_image_of_mem X (h.marks m m' hm))
    let x : Fin 4 → Z := fun k => ⟨_, hz k⟩
    constructor
    · erw [Marking.first_row L.marking n s c t,
        ← Marking.map_crossingFirst Z.toSubring.subtype n (x := x) (fun _ => rfl) t]
      exact Subtype.coe_prop _
    · erw [Marking.second_row L.marking s c t,
        ← Marking.map_crossingSecond Z.toSubring.subtype (x := x) (fun _ => rfl) t]
      exact Subtype.coe_prop _
  · obtain ⟨m, m', l, l', hm, hl, e, -⟩ := L.arc_eq j j' hj
    have hZ : ∀ {m m'}, m' ∈ L.marks m → (X m : L.marking.Ring) ∈ Z := fun hm =>
      Algebra.subset_adjoin (Set.mem_image_of_mem X (h.marks _ _ hm))
    simp only [Marking.first, Marking.second, Fin.append_right, e]
    refine ⟨map_arcPolynomial Z.toSubring.subtype n ⟨_, hZ hm⟩ ⟨_, hZ hl⟩ ▸ Subtype.coe_prop _,
      sub_mem (hZ hm) (hZ hl)⟩

section Merge

variable {l : Fin L.marking.arcs.length}

lemma natAdd_mem_innerRows_of_notMem (h : L.AddsInside R) (hl : l ∉ Set.range R.arc) :
    Fin.natAdd _ l ∈ L.innerRows := by
  rw [L.mem_innerRows]
  rintro r' (⟨c, c', t, -, e, -⟩ | ⟨i, i', hi, e, -⟩)
  · exact absurd (congrArg Fin.val e)
      (Nat.ne_of_gt ((finProdFinEquiv (c, t)).isLt.trans_le (Nat.le_add_right _ _)))
  · obtain rfl := Fin.natAdd_injective _ _ e
    exact hl (h.arcs _ _ hi)

/-- Where one arc is added, the marks of the inner coefficients contain its other end with each. -/
lemma HasInnerMarks.mark_retract_mem (hA : L.HasInnerMarks n A) (h : L.AddsInside R)
    {a b d : L.marking.InternalMark} (hget : L.marking.arcs.get l = (X a, X b)) (hab : a ≠ b)
    (hd : d = a ∨ d = b) (hr : R.retract a = R.retract b)
    (hfix : ∀ x, x ≠ d → R.mark (R.retract x) = x) (hl : l ∉ Set.range R.arc)
    {x : L.marking.InternalMark} (hx : x ∈ A) : R.mark (R.retract x) ∈ A := by
  classical
  by_cases hxd : x = d
  swap
  · exact (hfix x hxd).symm ▸ hx
  have h₂ := (hA _ (natAdd_mem_innerRows_of_notMem h hl) ∅).2
  simp only [Marking.second, Fin.append_right, hget] at h₂
  rw [mem_supported] at h₂
  have hv := vars_sub_of_disjoint (R := MvPolynomial (Fin 0) ℚ) (σ := L.marking.InternalMark)
    (p := X a) (q := X b) (by rw [vars_X, vars_X]; simpa using hab)
  rw [vars_X, vars_X] at hv
  replace h₂ : ↑({a} ∪ {b} : Finset L.marking.InternalMark) ⊆ A := hv ▸ h₂
  rw [Finset.coe_union, Finset.coe_singleton, Finset.coe_singleton, Set.union_subset_iff,
    Set.singleton_subset_iff, Set.singleton_subset_iff] at h₂
  subst hxd
  rcases hd with rfl | rfl
  · exact (hr ▸ hfix b hab.symm : R.mark (R.retract x) = b) ▸ h₂.2
  · exact (hr ▸ hfix a hab : R.mark (R.retract x) = a) ▸ h₂.1

variable (e : R.ArcSection l)

/-- **Where one mark is excluded, the inclusion carries chains of the inside into the inside.** -/
theorem inclusion_mem_innerChains (h : L.AddsInside R) (he : ∀ u, e.lift u = rename R.mark u)
    (hl : l ∉ Set.range R.arc) (hA : L.HasInnerMarks n A)
    (hmark : ∀ x ∈ A, R.mark (R.retract x) ∈ A) {u : μ.Chain}
    (hu : u ∈ (L.coarsen h).innerChains (R.retract '' A)) :
    inclusion e n u ∈ L.innerChains A := by
  have hL := R.lift_mem_chainsOn hmark ((innerChains_coarsen (h := h) _).le hu)
  have hlA : L.marking.arcDiff l ∈ supported _ A := by
    have h₂ := (hA _ (natAdd_mem_innerRows_of_notMem h hl) ∅).2
    simp only [Marking.second, Fin.append_right] at h₂
    exact h₂
  show R.lift u - excludeHomotopy e (L.marking.totalDifferential n (R.lift u)) ∈ L.innerChains A
  refine sub_mem hL ?_
  rw [totalDifferential_eq_sum, LinearMap.sum_apply, map_sum]
  refine sum_mem fun i _ t S => ?_
  have hzero : ∀ P : μ.Ring, e.quot (rename R.mark P) = 0 := quot_rename_mark e he
  have hsign : ∀ (B : Finset (Fin L.marking.numRows)) (r : Fin L.marking.numRows),
      (koszulSign B r : L.marking.Ring) ∈ supported _ A := fun B r =>
    pow_mem (neg_mem (one_mem _)) _
  show e.quot (L.marking.rowUp _ (L.marking.rowTerm n i (R.lift u)) t S) ∈ _ ∧
    (e.quot (L.marking.rowUp _ (L.marking.rowTerm n i (R.lift u)) t S) ≠ 0 → _)
  rw [rowUp_apply_apply, apply_ite e.quot, map_zero]
  split
  swap
  · exact ⟨zero_mem _, fun h => absurd rfl h⟩
  next hlS =>
  rw [quot_sign_mul, rowTerm_apply, mul_assoc, quot_sign_mul]
  set T := symmDiff (symmDiff S {Fin.natAdd _ l}) {i}
  set c := if i ∈ symmDiff S {Fin.natAdd _ l} then L.marking.first n t i
    else L.marking.second t i
  by_cases hi : i ∈ L.innerRows
  · have hc : c ∈ supported _ A := by
      show (if _ then _ else _) ∈ _
      split
      exacts [(hA i hi t).1, (hA i hi t).2]
    refine ⟨mul_mem (hsign _ _) (mul_mem (hsign _ _)
      (quot_mem_supported e he hmark hlA (mul_mem hc (hL t T).1))), fun hne => ?_⟩
    obtain ⟨ht, hT⟩ := (hL t T).2 fun h0 => hne (by rw [h0]; simp)
    refine ⟨ht, fun r hr => ?_⟩
    by_cases hri : r = i
    · exact hri.symm ▸ hi
    by_cases hrl : r = Fin.natAdd _ l
    · exact hrl.symm ▸ natAdd_mem_innerRows_of_notMem h hl
    exact hT (Finset.mem_coe.2 (by simp [T, Finset.mem_symmDiff, hri, hrl, Finset.mem_coe.1 hr]))
  · have hc : c ∈ supported _ (Set.range R.mark) := by
      show (if _ then _ else _) ∈ _
      split
      exacts [(first_second_mem_of_notMem_innerRows h hi t).1,
        (first_second_mem_of_notMem_innerRows (n := n) h hi t).2]
    have h0 : e.quot (c * R.lift u t T) = 0 := by
      by_cases hT : ↑T ⊆ Set.range R.row
      · obtain ⟨U, hU⟩ := R.exists_map_row_eq hT
        obtain ⟨P, hP⟩ : ∃ P, rename R.mark P = c := by
          have : supported (MvPolynomial (Fin 0) ℚ) (Set.range R.mark) ≤
              (rename R.mark : μ.Ring →ₐ[_] L.marking.Ring).range :=
            Algebra.adjoin_le (by rintro _ ⟨_, ⟨y, rfl⟩, rfl⟩; exact ⟨X y, rename_X _ _⟩)
          exact this hc
        rw [← hU, R.lift_map, ← hP, ← map_mul, hzero]
      · rw [R.lift_apply_of_not_subset _ _ hT, mul_zero, map_zero]
    rw [h0, mul_zero, mul_zero]
    exact ⟨zero_mem _, fun h => absurd rfl h⟩

end Merge

end DiagramMatching

end Canon.LinkHomology.KhovanovRozansky

end
