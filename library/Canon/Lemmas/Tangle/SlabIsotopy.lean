/-
Tangles between two planes and tangles in boxes have the same isotopy classes.
-/
import Canon.Lemmas.Tangle.Isotopy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Tangles between two planes

Etingof, Gelaki, Nikshych and Ostrik take tangles in `ℝ² × [0, 1]`, with the end points on the lines
`y = 0` of the two planes, up to isotopy that may move the end points along these lines. Tangles in
boxes, up to `TangleB.FreeEndIsotopic`, have the same classes.

* `TangleB.BetweenPlanes`, `TangleB.BetweenPlanes.Isotopic`: these tangles and their isotopy.
* `TangleB.BetweenPlanes.isotopic_equivalence`: isotopy is an equivalence relation.
* `TangleB.toPlanes`: a tangle in a box as one between two planes.
* `TangleB.freeEndIsotopic_iff_isotopic_toPlanes`: tangles in boxes are isotopic with free ends
  exactly if they are isotopic between the planes.
* `TangleB.BetweenPlanes.exists_isotopic_toPlanes`: every tangle between the planes is isotopic to
  one in a box.
-/

open Set
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Embedded curves -/

/-- The curves `A i`, restricted to `[0, 1]`, and the `1`-periodic curves `C j` form an embedding of
`a` intervals and `c` circles. -/
structure IsEmbedded (A : Fin a → ℝ → ℝ × ℝ × ℝ) (C : Fin c → ℝ → ℝ × ℝ × ℝ) : Prop where
  arc_contDiff : ∀ i, ContDiff ℝ ∞ (A i)
  circle_contDiff : ∀ j, ContDiff ℝ ∞ (C j)
  circle_periodic : ∀ j, Function.Periodic (C j) 1
  arc_deriv_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, deriv (A i) t ≠ 0
  circle_deriv_ne_zero : ∀ j t, deriv (C j) t ≠ 0
  arc_injective : ∀ i i', ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1,
    A i t = A i' t' → i = i' ∧ t = t'
  circle_injective : ∀ j j', ∀ t ∈ Ico (0 : ℝ) 1, ∀ t' ∈ Ico (0 : ℝ) 1,
    C j t = C j' t' → j = j' ∧ t = t'
  arc_ne_circle : ∀ i j, ∀ t ∈ Icc (0 : ℝ) 1, ∀ t', A i t ≠ C j t'

theorem isEmbedded (T : TangleB a c) : IsEmbedded T.arc T.circle :=
  ⟨T.arc_contDiff, T.circle_contDiff, T.circle_periodic, T.arc_deriv_ne_zero,
    T.circle_deriv_ne_zero, T.arc_injective, T.circle_injective, T.arc_ne_circle⟩

/-- A smooth function with positive derivative. -/
def IsIncr (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ t, 0 < deriv f t

theorem IsIncrDiffeo.isIncr {f : ℝ → ℝ} (h : IsIncrDiffeo f) : IsIncr f :=
  ⟨h.1, h.2.1⟩

theorem IsIncr.strictMono {f : ℝ → ℝ} (h : IsIncr f) : StrictMono f :=
  strictMono_of_deriv_pos h.2

theorem IsIncr.hasDerivAt {f : ℝ → ℝ} (h : IsIncr f) (t : ℝ) : HasDerivAt f (deriv f t) t :=
  (h.1.differentiable (by simp) t).hasDerivAt

theorem isIncr_id : IsIncr fun t : ℝ => t :=
  isIncrDiffeo_id.isIncr

/-- The convex combination `(1 - u) f + u g` of two functions. -/
def mix (f g : ℝ → ℝ) (u x : ℝ) : ℝ :=
  (1 - u) * f x + u * g x

theorem mix_zero (f g : ℝ → ℝ) : mix f g 0 = f :=
  funext fun x => by simp [mix]

theorem mix_one (f g : ℝ → ℝ) : mix f g 1 = g :=
  funext fun x => by simp [mix]

theorem mix_self (f : ℝ → ℝ) (u : ℝ) : mix f f u = f :=
  funext fun x => by simp only [mix]; ring

theorem mix_mem_Ioo {f g : ℝ → ℝ} {u x p q : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hf : f x ∈ Ioo p q)
    (hg : g x ∈ Ioo p q) : mix f g u x ∈ Ioo p q :=
  convex_Ioo p q hf hg (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel _ _)

/-- Convex combinations of increasing functions are increasing. -/
theorem IsIncr.mix {f g : ℝ → ℝ} (hf : IsIncr f) (hg : IsIncr g) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : IsIncr (mix f g u) := by
  refine ⟨(contDiff_const.mul hf.1).add (contDiff_const.mul hg.1), fun t => ?_⟩
  have hd : HasDerivAt (TangleB.mix f g u) _ t :=
    ((hf.hasDerivAt t).const_mul (1 - u)).add ((hg.hasDerivAt t).const_mul u)
  rw [hd.deriv]
  rcases hu.2.lt_or_eq with h | rfl
  · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) (hf.2 t)) (mul_nonneg hu.1 (hg.2 t).le)
  · simpa using hg.2 t

theorem smoothTransition_mem (s : ℝ) : Real.smoothTransition s ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩

/-- The map `(x, y, z) ↦ (f x, g y, k z)`. -/
def coordMap (f g k : ℝ → ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (f p.1, g p.2.1, k p.2.2)

theorem coordMap_injective {f g k : ℝ → ℝ} (hf : IsIncr f) (hg : IsIncr g) (hk : IsIncr k) :
    Function.Injective (coordMap f g k) := fun _ _ h =>
  Prod.ext (hf.strictMono.injective (congrArg Prod.fst h))
    (Prod.ext (hg.strictMono.injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h))
      (hk.strictMono.injective (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h)))

theorem deriv_coordMap_ne_zero {f g k : ℝ → ℝ} (hf : IsIncr f) (hg : IsIncr g) (hk : IsIncr k)
    {γ : ℝ → ℝ × ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {t : ℝ} (ht : deriv γ t ≠ 0) :
    deriv (fun t => coordMap f g k (γ t)) t ≠ 0 := by
  have hd : HasDerivAt γ (deriv γ t) t := (hγ.differentiable (by simp) t).hasDerivAt
  have h1 : HasDerivAt (fun t => (γ t).1) (deriv γ t).1 t := hd.fst
  have h2 : HasDerivAt (fun t => (γ t).2.1) (deriv γ t).2.1 t := hd.snd.fst
  have h3 : HasDerivAt (fun t => (γ t).2.2) (deriv γ t).2.2 t := hd.snd.snd
  have H : HasDerivAt (fun t => coordMap f g k (γ t)) _ t :=
    ((hf.hasDerivAt _).comp t h1).prodMk (((hg.hasDerivAt _).comp t h2).prodMk
      ((hk.hasDerivAt _).comp t h3))
  rw [H.deriv]
  intro h0
  refine ht (Prod.ext ?_ (Prod.ext ?_ ?_))
  · exact (mul_eq_zero.1 (congrArg Prod.fst h0)).resolve_left (hf.2 _).ne'
  · exact (mul_eq_zero.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h0)).resolve_left (hg.2 _).ne'
  · exact (mul_eq_zero.1 (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) h0)).resolve_left (hk.2 _).ne'

/-- A smooth family of curves stays smooth when the coordinates are changed by a smooth family. -/
theorem contDiff_coordMap_mix {f f' g g' k k' : ℝ → ℝ} (hf : IsIncr f) (hf' : IsIncr f')
    (hg : IsIncr g) (hg' : IsIncr g') (hk : IsIncr k) (hk' : IsIncr k') {γ : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ fun p : ℝ × ℝ =>
      coordMap (mix f f' (Real.smoothTransition p.1)) (mix g g' (Real.smoothTransition p.1))
        (mix k k' (Real.smoothTransition p.1)) (γ p) := by
  have hu : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have H : ∀ {f g : ℝ → ℝ}, IsIncr f → IsIncr g → ∀ {x : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ x →
      ContDiff ℝ ∞ fun p : ℝ × ℝ => mix f g (Real.smoothTransition p.1) (x p) :=
    fun hf hg _ hx => ((contDiff_const.sub hu).mul (hf.1.comp hx)).add (hu.mul (hg.1.comp hx))
  exact (H hf hf' hγ.fst).prodMk ((H hg hg' hγ.snd.fst).prodMk (H hk hk' hγ.snd.snd))

/-- An embedding stays one under increasing changes of the three coordinates. -/
theorem IsEmbedded.map {A : Fin a → ℝ → ℝ × ℝ × ℝ} {C : Fin c → ℝ → ℝ × ℝ × ℝ}
    (h : IsEmbedded A C) {f g k : ℝ → ℝ} (hf : IsIncr f) (hg : IsIncr g) (hk : IsIncr k) :
    IsEmbedded (fun i t => coordMap f g k (A i t)) (fun j t => coordMap f g k (C j t)) := by
  have hs : ∀ γ : ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ γ → ContDiff ℝ ∞ fun t => coordMap f g k (γ t) :=
    fun γ hγ => (hf.1.comp hγ.fst).prodMk ((hg.1.comp hγ.snd.fst).prodMk (hk.1.comp hγ.snd.snd))
  have hi := coordMap_injective hf hg hk
  exact ⟨fun i => hs _ (h.arc_contDiff i), fun j => hs _ (h.circle_contDiff j),
    fun j t => congrArg _ (h.circle_periodic j t),
    fun i t ht => deriv_coordMap_ne_zero hf hg hk (h.arc_contDiff i) (h.arc_deriv_ne_zero i t ht),
    fun j t => deriv_coordMap_ne_zero hf hg hk (h.circle_contDiff j) (h.circle_deriv_ne_zero j t),
    fun i i' t ht t' ht' e => h.arc_injective i i' t ht t' ht' (hi e),
    fun j j' t ht t' ht' e => h.circle_injective j j' t ht t' ht' (hi e),
    fun i j t ht t' e => h.arc_ne_circle i j t ht t' (hi e)⟩

/-- Embedded curves are bounded. -/
theorem IsEmbedded.exists_bound {A : Fin a → ℝ → ℝ × ℝ × ℝ} {C : Fin c → ℝ → ℝ × ℝ × ℝ}
    (h : IsEmbedded A C) : ∃ M : ℝ, 0 ≤ M ∧ (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ‖A i t‖ ≤ M) ∧
      ∀ j t, ‖C j t‖ ≤ M := by
  have hK : IsCompact ((⋃ i, A i '' Icc (0 : ℝ) 1) ∪ ⋃ j, range (C j)) :=
    (isCompact_iUnion fun i => isCompact_Icc.image (h.arc_contDiff i).continuous).union
      (isCompact_iUnion fun j => by
        rw [← (h.circle_periodic j).image_Icc one_pos 0]
        exact isCompact_Icc.image (h.circle_contDiff j).continuous)
  obtain ⟨M, hM0, hM⟩ := hK.isBounded.exists_pos_norm_le
  exact ⟨M, hM0.le, fun i t ht => hM _ (Or.inl (mem_iUnion.2 ⟨i, mem_image_of_mem _ ht⟩)),
    fun j t => hM _ (Or.inr (mem_iUnion.2 ⟨j, mem_range_self t⟩))⟩

/-- On a bounded set an increasing function has an inverse that is a diffeomorphism of the line. -/
theorem IsIncr.exists_leftInverse {f : ℝ → ℝ} (hf : IsIncr f) {M : ℝ} (hM : 0 ≤ M) :
    ∃ e, IsIncrDiffeo e ∧ ∀ x, |x| ≤ M → e (f x) = x := by
  obtain ⟨g, hg, he⟩ := IsIncrDiffeo.exists_extension (neg_le_self hM) isOpen_univ (subset_univ _)
    hf.1.contDiffOn fun t _ => hf.2 t
  exact ⟨Function.invFun g, hg.invFun, fun x hx => by
    rw [← he (abs_le.1 hx)]
    exact hg.invFun_apply x⟩

/-! ### Tangles between two planes -/

/-- A tangle between the planes `z = 0` and `z = 1`: a smooth embedding of `a` intervals `[0, 1]`
and `c` circles `ℝ/ℤ` in `ℝ² × [0, 1]`, which sends the end points of the intervals to the lines
`y = 0` of the two planes and all other points to `ℝ² × (0, 1)`. -/
structure BetweenPlanes (a c : ℕ) where
  /-- The intervals; only the restriction of `arc i` to `[0, 1]` matters. -/
  arc : Fin a → ℝ → ℝ × ℝ × ℝ
  /-- The circles, as `1`-periodic maps. -/
  circle : Fin c → ℝ → ℝ × ℝ × ℝ
  isEmbedded : IsEmbedded arc circle
  arc_mem : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (arc i t).2.2 ∈ Ioo (0 : ℝ) 1
  circle_mem : ∀ j t, (circle j t).2.2 ∈ Ioo (0 : ℝ) 1
  arc_end : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), (arc i t).2.1 = 0 ∧ (arc i t).2.2 ∈ ({0, 1} : Set ℝ)

namespace BetweenPlanes

/-- `S'` is `S` after an orientation-preserving diffeomorphism of the intervals and circles. -/
def IsReparam (S S' : BetweenPlanes a c) : Prop :=
  ∃ (σ : Equiv.Perm (Fin a)) (τ : Equiv.Perm (Fin c)) (φ : Fin a → ℝ → ℝ) (ψ : Fin c → ℝ → ℝ),
    (∀ i, IsIncrDiffeo (φ i) ∧ φ i 0 = 0 ∧ φ i 1 = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, S'.arc (σ i) t = S.arc i (φ i t)) ∧
    ∀ j, IsIncrDiffeo (ψ j) ∧ (∀ t, ψ j (t + 1) = ψ j t + 1) ∧
      ∀ t, S'.circle (τ j) t = S.circle j (ψ j t)

/-- Isotopy: up to diffeomorphisms of the intervals and circles, `S` and `S'` are members of a
smooth family of tangles between the planes.  The end points may move, on the lines `y = 0`. -/
def Isotopic (S S' : BetweenPlanes a c) : Prop :=
  ∃ F : ℝ → BetweenPlanes a c, (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2) ∧
    (∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2) ∧
      S.IsReparam (F 0) ∧ (F 1).IsReparam S'

end BetweenPlanes

/-- The image of a tangle in a box under increasing changes of the coordinates, as a tangle between
two planes. -/
def toPlanesVia (T : TangleB a c) {f g k : ℝ → ℝ} (hf : IsIncr f) (hg : IsIncr g) (hk : IsIncr k)
    (hg0 : g 0 = 0) (hk0 : k 0 = 0) (hk1 : k T.height = 1) : BetweenPlanes a c where
  arc i t := coordMap f g k (T.arc i t)
  circle j t := coordMap f g k (T.circle j t)
  isEmbedded := T.isEmbedded.map hf hg hk
  arc_mem i t ht := by
    obtain ⟨-, -, -, -, h1, h2⟩ := T.arc_mem_openBox i t ht
    exact ⟨hk0 ▸ hk.strictMono h1, hk1 ▸ hk.strictMono h2⟩
  circle_mem j t := by
    obtain ⟨-, -, -, -, h1, h2⟩ := T.circle_mem_openBox j t
    exact ⟨hk0 ▸ hk.strictMono h1, hk1 ▸ hk.strictMono h2⟩
  arc_end i t ht := by
    have h : T.arc i t ∈ endLines T.width T.height := by
      rcases ht with rfl | rfl
      exacts [T.arc_zero_mem i, T.arc_one_mem i]
    obtain ⟨-, -, h1, h2⟩ := h
    exact ⟨(congrArg g h1).trans hg0, h2.imp (fun h => (congrArg k h).trans hk0)
      fun h => (congrArg k h).trans hk1⟩

theorem isIncrDiffeo_div {h : ℝ} (hh : 0 < h) : IsIncrDiffeo fun z => z / h :=
  ⟨contDiff_id.div_const h, fun t => by
    rw [((hasDerivAt_id' t).div_const h).deriv]
    exact one_div_pos.2 hh, fun z => ⟨z * h, mul_div_cancel_right₀ z hh.ne'⟩⟩

/-- A tangle in a box as one between two planes: the height is scaled to `1`. -/
noncomputable def toPlanes (T : TangleB a c) : BetweenPlanes a c :=
  T.toPlanesVia isIncr_id isIncr_id (isIncrDiffeo_div T.height_pos).isIncr rfl (zero_div _)
    (div_self T.height_pos.ne')

/-! ### From the planes to the unit box -/

/-- The tangle in a box that embedded curves form. -/
def ofEmbedded {A : Fin a → ℝ → ℝ × ℝ × ℝ} {C : Fin c → ℝ → ℝ × ℝ × ℝ} (h : IsEmbedded A C)
    (hA : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, A i t ∈ openBox 1 1) (hC : ∀ j t, C j t ∈ openBox 1 1)
    (hE : ∀ i, ∀ t ∈ ({0, 1} : Set ℝ), A i t ∈ endLines 1 1) : TangleB a c where
  width := 1
  height := 1
  width_pos := one_pos
  height_pos := one_pos
  arc := A
  circle := C
  arc_contDiff := h.arc_contDiff
  circle_contDiff := h.circle_contDiff
  circle_periodic := h.circle_periodic
  arc_deriv_ne_zero := h.arc_deriv_ne_zero
  circle_deriv_ne_zero := h.circle_deriv_ne_zero
  arc_injective := h.arc_injective
  circle_injective := h.circle_injective
  arc_ne_circle := h.arc_ne_circle
  arc_mem_openBox := hA
  circle_mem_openBox := hC
  arc_zero_mem i := hE i 0 (Or.inl rfl)
  arc_one_mem i := hE i 1 (Or.inr rfl)

/-- An increasing function from the line to `(0, 1)`. -/
noncomputable def squash (x : ℝ) : ℝ :=
  1 / 2 + Real.arctan x / 4

/-- An increasing odd function from the line to `(-1, 1)`. -/
noncomputable def squashOdd (y : ℝ) : ℝ :=
  Real.arctan y / 2

theorem squashOdd_zero : squashOdd 0 = 0 := by
  simp [squashOdd]

theorem squash_mem (x : ℝ) : squash x ∈ Ioo (0 : ℝ) 1 := by
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have h3 := Real.pi_le_four
  constructor <;> unfold squash <;> linarith

theorem squashOdd_mem (y : ℝ) : squashOdd y ∈ Ioo (-1 : ℝ) 1 := by
  have h1 := Real.arctan_lt_pi_div_two y
  have h2 := Real.neg_pi_div_two_lt_arctan y
  have h3 := Real.pi_le_four
  constructor <;> unfold squashOdd <;> linarith

theorem isIncr_squash : IsIncr squash :=
  ⟨contDiff_const.add (Real.contDiff_arctan.div_const 4), fun t => by
    have hd : HasDerivAt squash _ t := ((Real.hasDerivAt_arctan t).div_const 4).const_add (1 / 2)
    rw [hd.deriv]
    positivity⟩

theorem isIncr_squashOdd : IsIncr squashOdd :=
  ⟨Real.contDiff_arctan.div_const 2, fun t => by
    have hd : HasDerivAt squashOdd _ t := (Real.hasDerivAt_arctan t).div_const 2
    rw [hd.deriv]
    positivity⟩

/-- A tangle between two planes, squeezed into the unit box. -/
noncomputable def BetweenPlanes.toBox (S : BetweenPlanes a c) : TangleB a c :=
  ofEmbedded (S.isEmbedded.map isIncr_squash isIncr_squashOdd isIncr_id)
    (fun i t ht => ⟨(squash_mem _).1, (squash_mem _).2, (squashOdd_mem _).1, (squashOdd_mem _).2,
      S.arc_mem i t ht⟩)
    (fun j t => ⟨(squash_mem _).1, (squash_mem _).2, (squashOdd_mem _).1, (squashOdd_mem _).2,
      S.circle_mem j t⟩)
    fun i t ht => ⟨(squash_mem _).1, (squash_mem _).2,
      (congrArg squashOdd (S.arc_end i t ht).1).trans squashOdd_zero, (S.arc_end i t ht).2⟩

/-- Every tangle in a box is isotopic to its image in the unit box. -/
theorem freeEndIsotopic_toBox_toPlanes (T : TangleB a c) :
    T.FreeEndIsotopic T.toPlanes.toBox := by
  have hw := T.width_pos
  have hh := T.height_pos
  have hW := isIncrDiffeo_div hw
  have hH := isIncrDiffeo_div hh
  have box : ∀ s : ℝ, ∀ p ∈ openBox T.width T.height,
      coordMap (mix (fun x => x / T.width) squash (Real.smoothTransition s))
        (mix (fun y => y) squashOdd (Real.smoothTransition s))
        (mix (fun z => z / T.height) (fun z => z / T.height) (Real.smoothTransition s)) p ∈
          openBox 1 1 := fun s p ⟨h1, h2, h3, h4, h5, h6⟩ => by
    have hx := mix_mem_Ioo (smoothTransition_mem s) (f := fun x => x / T.width)
      ⟨div_pos h1 hw, (div_lt_one hw).2 h2⟩ (squash_mem p.1)
    have hy := mix_mem_Ioo (smoothTransition_mem s) (f := fun y => y) ⟨h3, h4⟩
      (squashOdd_mem p.2.1)
    rw [mix_self]
    exact ⟨hx.1, hx.2, hy.1, hy.2, div_pos h5 hh, (div_lt_one hh).2 h6⟩
  have lines : ∀ s : ℝ, ∀ p ∈ endLines T.width T.height,
      coordMap (mix (fun x => x / T.width) squash (Real.smoothTransition s))
        (mix (fun y => y) squashOdd (Real.smoothTransition s))
        (mix (fun z => z / T.height) (fun z => z / T.height) (Real.smoothTransition s)) p ∈
          endLines 1 1 := fun s p ⟨h1, h2, h3, h4⟩ => by
    have hx := mix_mem_Ioo (smoothTransition_mem s) (f := fun x => x / T.width)
      ⟨div_pos h1 hw, (div_lt_one hw).2 h2⟩ (squash_mem p.1)
    rw [mix_self]
    refine ⟨hx.1, hx.2, ?_, h4.imp (fun h => ?_) fun h => ?_⟩
    · simp [coordMap, mix, h3, squashOdd_zero]
    · simp [coordMap, h]
    · simp [coordMap, h, hh.ne']
  let F (s : ℝ) : TangleB a c := ofEmbedded
    (T.isEmbedded.map (hW.isIncr.mix isIncr_squash (smoothTransition_mem s))
      (isIncr_id.mix isIncr_squashOdd (smoothTransition_mem s))
      (hH.isIncr.mix hH.isIncr (smoothTransition_mem s)))
    (fun i t ht => box s _ (T.arc_mem_openBox i t ht))
    (fun j t => box s _ (T.circle_mem_openBox j t))
    fun i t ht => lines s _ (by
      rcases ht with rfl | rfl
      exacts [T.arc_zero_mem i, T.arc_one_mem i])
  refine ⟨T.rescale _ _ hW hH (zero_div _) (zero_div _), ⟨_, _, T.isRescalingVia_rescale hW hH _ _⟩,
    F, IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun j => ?_), ?_, ?_⟩
  · exact contDiff_coordMap_mix hW.isIncr isIncr_squash isIncr_id isIncr_squashOdd hH.isIncr
      hH.isIncr ((T.arc_contDiff i).comp contDiff_snd)
  · exact contDiff_coordMap_mix hW.isIncr isIncr_squash isIncr_id isIncr_squashOdd hH.isIncr
      hH.isIncr ((T.circle_contDiff j).comp contDiff_snd)
  · refine isReparam_of_eqOn (div_self hw.ne') (div_self hh.ne') (fun i t _ => ?_) fun j t => ?_ <;>
      simp [F, ofEmbedded, mix_zero, coordMap, rescale]
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) fun j t => ?_ <;>
      simp [F, ofEmbedded, mix_one, coordMap, toPlanes, toPlanesVia, BetweenPlanes.toBox]

namespace BetweenPlanes

variable {S S' : BetweenPlanes a c}

theorem IsReparam.toBox (h : S.IsReparam S') : S.toBox.IsReparam S'.toBox := by
  obtain ⟨σ, τ, φ, ψ, h1, h2⟩ := h
  exact ⟨σ, τ, φ, ψ, IsReparamVia.of_forall rfl rfl
    (fun i => ⟨(h1 i).1, (h1 i).2.1, (h1 i).2.2.1, fun t ht =>
      congrArg (coordMap squash squashOdd fun z => z) ((h1 i).2.2.2 t ht)⟩)
    fun j => ⟨(h2 j).1, (h2 j).2.1, fun t =>
      congrArg (coordMap squash squashOdd fun z => z) ((h2 j).2.2 t)⟩⟩

/-- Tangles between the planes are isotopic exactly if their images in the unit box are isotopic
with free ends. -/
theorem isotopic_iff_toBox : S.Isotopic S' ↔ S.toBox.FreeEndIsotopic S'.toBox := by
  constructor
  · rintro ⟨F, hA, hC, h0, h1⟩
    have H : ∀ {γ : ℝ × ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ γ →
        ContDiff ℝ ∞ fun p => coordMap squash squashOdd (fun z => z) (γ p) := fun hγ =>
      (isIncr_squash.1.comp hγ.fst).prodMk ((isIncr_squashOdd.1.comp hγ.snd.fst).prodMk hγ.snd.snd)
    exact ⟨_, IsRescaling.refl _, fun s => (F s).toBox,
      IsSmoothFamily.of_forall (fun _ => rfl) (fun _ => rfl) (fun i => H (hA i)) fun j => H (hC j),
      h0.toBox, h1.toBox⟩
  · rintro ⟨T₁, ⟨f₁, k₁, hT⟩, F, hF, hR, hR'⟩
    obtain ⟨M, hM, hMA, hMC⟩ := S.isEmbedded.exists_bound
    obtain ⟨M', hM', hMA', hMC'⟩ := S'.isEmbedded.exists_bound
    obtain ⟨e, he, hex⟩ := isIncr_squash.exists_leftInverse (le_max_of_le_left hM : 0 ≤ max M M')
    obtain ⟨d, hd, hdy⟩ :=
      isIncr_squashOdd.exists_leftInverse (le_max_of_le_left hM : 0 ≤ max M M')
    have hf := hT.diffeo_fst
    have hk := hT.diffeo_snd
    have hh (s : ℝ) : (F s).height = 1 := (hF.height_eq s 1).trans hR'.height_eq
    have hd0 : d 0 = 0 := by simpa [squashOdd_zero] using hdy 0 (by simp [hM])
    have hk0 := hk.invFun_zero hT.snd_zero
    have hk1 : Function.invFun k₁ 1 = 1 := by
      have h : k₁ 1 = 1 := hT.snd_height.trans (hR.height_eq.trans (hh 0))
      conv_lhs => rw [← h]
      exact hk.invFun_apply 1
    have hef := (he.comp hf.invFun).isIncr
    -- the images of `S` and `S'` in the unit box go back to `S` and `S'`
    have back0 (q : ℝ × ℝ × ℝ) (hq : ‖q‖ ≤ max M M') : coordMap (fun x => e (Function.invFun f₁ x))
        d (Function.invFun k₁) (f₁ (squash q.1), squashOdd q.2.1, k₁ q.2.2) = q :=
      Prod.ext ((congrArg e (hf.invFun_apply _)).trans (hex _ ((norm_fst_le q).trans hq)))
        (Prod.ext (hdy _ ((norm_fst_le q.2).trans ((norm_snd_le q).trans hq))) (hk.invFun_apply _))
    have back1 (q : ℝ × ℝ × ℝ) (hq : ‖q‖ ≤ max M M') :
        coordMap e d (fun z => z) (coordMap squash squashOdd (fun z => z) q) = q :=
      Prod.ext (hex _ ((norm_fst_le q).trans hq))
        (Prod.ext (hdy _ ((norm_fst_le q.2).trans ((norm_snd_le q).trans hq))) rfl)
    let G (s : ℝ) : BetweenPlanes a c := (F s).toPlanesVia
      (hef.mix he.isIncr (smoothTransition_mem s))
      (hd.isIncr.mix hd.isIncr (smoothTransition_mem s))
      (hk.invFun.isIncr.mix isIncr_id (smoothTransition_mem s)) (by rw [mix_self, hd0])
      (by simp [mix, hk0]) (by simp [mix, hh, hk1])
    refine ⟨G, fun i => contDiff_coordMap_mix hef he.isIncr hd.isIncr hd.isIncr hk.invFun.isIncr
      isIncr_id (hF.contDiff_arc i), fun j => contDiff_coordMap_mix hef he.isIncr hd.isIncr
      hd.isIncr hk.invFun.isIncr isIncr_id (hF.contDiff_circle j), ?_, ?_⟩
    · obtain ⟨σ, τ, φ, ψ, h⟩ := hR
      refine ⟨σ, τ, φ, ψ, fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩,
        fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩⟩
      · have ht' := (h.arc_diffeo i).mem_Icc (h.arc_zero i) (h.arc_one i) ht
        change coordMap _ _ _ ((F 0).arc (σ i) t) = _
        rw [Real.smoothTransition.zero, mix_zero, mix_zero, mix_zero, h.arc_eq i ht, hT.arc_eq]
        exact back0 _ ((hMA i _ ht').trans (le_max_left _ _))
      · change coordMap _ _ _ ((F 0).circle (τ j) t) = _
        rw [Real.smoothTransition.zero, mix_zero, mix_zero, mix_zero, h.circle_eq j, hT.circle_eq]
        exact back0 _ ((hMC j _).trans (le_max_left _ _))
    · obtain ⟨σ, τ, φ, ψ, h⟩ := hR'
      refine ⟨σ, τ, φ, ψ, fun i => ⟨h.arc_diffeo i, h.arc_zero i, h.arc_one i, fun t ht => ?_⟩,
        fun j => ⟨h.circle_diffeo j, h.circle_add_one j, fun t => ?_⟩⟩
      · change _ = coordMap _ _ _ ((F 1).arc i (φ i t))
        rw [Real.smoothTransition.one, mix_one, mix_one, mix_one, ← h.arc_eq i ht]
        exact (back1 _ ((hMA' _ _ ht).trans (le_max_right _ _))).symm
      · change _ = coordMap _ _ _ ((F 1).circle j (ψ j t))
        rw [Real.smoothTransition.one, mix_one, mix_one, mix_one, ← h.circle_eq j]
        exact (back1 _ ((hMC' _ _).trans (le_max_right _ _))).symm

/-- Isotopy of tangles between the planes is an equivalence relation. -/
theorem isotopic_equivalence : Equivalence (@Isotopic a c) :=
  ⟨fun _ => isotopic_iff_toBox.2 (FreeEndIsotopic.refl _),
    fun h => isotopic_iff_toBox.2 (isotopic_iff_toBox.1 h).symm,
    fun h h' => isotopic_iff_toBox.2 ((isotopic_iff_toBox.1 h).trans (isotopic_iff_toBox.1 h'))⟩

/-- **Every tangle between the planes is isotopic to one in a box.** -/
theorem exists_isotopic_toPlanes (S : BetweenPlanes a c) :
    ∃ T : TangleB a c, S.Isotopic T.toPlanes :=
  ⟨S.toBox, isotopic_iff_toBox.2 S.toBox.freeEndIsotopic_toBox_toPlanes⟩

end BetweenPlanes

/-- **Isotopy with free ends is isotopy in `ℝ² × [0, 1]`**: tangles in boxes are isotopic with free
ends exactly if they are isotopic between the two planes, when their heights are scaled to `1`. -/
theorem freeEndIsotopic_iff_isotopic_toPlanes {T T' : TangleB a c} :
    T.FreeEndIsotopic T' ↔ T.toPlanes.Isotopic T'.toPlanes := by
  have h := T.freeEndIsotopic_toBox_toPlanes
  have h' := T'.freeEndIsotopic_toBox_toPlanes
  rw [BetweenPlanes.isotopic_iff_toBox]
  exact ⟨fun i => h.symm.trans (i.trans h'), fun i => h.trans (i.trans h'.symm)⟩

end TangleB
