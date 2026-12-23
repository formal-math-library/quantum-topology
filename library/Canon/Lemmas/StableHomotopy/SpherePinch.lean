import Canon.AlgebraicTopology.StableHomotopy.SphereFamily
import Canon.AlgebraicTopology.StableHomotopy.ZeroMorphisms
import Canon.Lemmas.StableHomotopy.HomotopyGroupCommGrp
import Canon.Lemmas.StableHomotopy.ThomPoint

/-!
# The family of zero-spheres is pinched

For `n = 0` the universal family of spheres is a family of pairs of points, and its
Pontryagin–Thom collapse `Σ⁰ (BΓ')₊ → Σ⁰ MTΓ` pinches each sphere `D^q / ∂D^q` of the source
along an equator and sends the two halves to the spheres over the two points of the fibre. When
the two points lie in different parts of the base, of which one is open, closed and invariant,
the spheres over the other part can be collapsed, and the composite has degree one: it takes the
class of a point of `π_0` of the source to the class of a point of `π_0` of the target. So the
collapse of the family of zero-spheres is not trivial on `π_0`.
-/

open Matrix CategoryTheory
open scoped unitInterval

namespace StiefelThom

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {n m q : ℕ} {P P' : Type} {c : Bool}

/-! ### Keeping the part of a Thom space over an invariant subset -/

section Keep

variable (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] (U : Set P)

open Classical in
/-- The map of the Thom space over `(P × V_m(ℝ^{q+n})) / Γ` to itself that is the identity over
an invariant subset `U` of `P` and takes the points over the complement of `U` to the base
point. -/
noncomputable def Space.keep (hU : ∀ (γ : Γ) (p : P), γ • p ∈ U ↔ p ∈ U) :
    Space ρ P c n q → Space ρ P c n q :=
  Quotient.lift (Sum.elim (fun x : Disc P c q n m => if x.1.1 ∈ U then Space.mk ρ x else
    Space.base ρ) fun _ => Space.base ρ) (by
    have key : ∀ a : Disc P c q n m ⊕ Unit, IsCollapsed a →
        Sum.elim (fun x : Disc P c q n m => if x.1.1 ∈ U then Space.mk ρ x else Space.base ρ)
          (fun _ => Space.base ρ) a = Space.base ρ := by
      rintro (x | u) ha
      · change (if x.1.1 ∈ U then Space.mk ρ x else Space.base ρ) = Space.base ρ
        split_ifs
        · exact Space.mk_eq_base ha
        · rfl
      · rfl
    rintro a b (h | ⟨γ, rfl⟩)
    · rw [key a h.1, key b h.2]
    · rcases a with x | u
      · change (if x.1.1 ∈ U then Space.mk ρ x else Space.base ρ) =
          if γ • x.1.1 ∈ U then Space.mk ρ (Disc.smul ρ γ x) else Space.base ρ
        rw [Space.mk_smul]
        exact if_congr (hU γ x.1.1).symm rfl rfl
      · rfl)

variable {ρ U} (hU : ∀ (γ : Γ) (p : P), γ • p ∈ U ↔ p ∈ U)

/-- The class of a point over `U` is kept. -/
theorem Space.keep_mk_of_mem {x : Disc P c q n m} (hx : x.1.1 ∈ U) :
    Space.keep ρ U hU (Space.mk ρ x) = Space.mk ρ x :=
  if_pos hx

/-- The class of a point over the complement of `U` goes to the base point. -/
theorem Space.keep_mk_of_notMem {x : Disc P c q n m} (hx : x.1.1 ∉ U) :
    Space.keep ρ U hU (Space.mk ρ x) = Space.base ρ :=
  if_neg hx

/-- The base point is kept. -/
theorem Space.keep_base : Space.keep ρ U hU (Space.base ρ : Space ρ P c n q) = Space.base ρ :=
  rfl

/-- Keeping the part over an open and closed invariant subset is continuous. -/
theorem Space.continuous_keep [TopologicalSpace P] (hUc : IsClopen U) :
    Continuous (Space.keep ρ U hU : Space ρ P c n q → Space ρ P c n q) := by
  classical
  refine Continuous.quotient_lift (Continuous.sumElim ?_ continuous_const) _
  have hfst : Continuous fun x : Disc P c q n m => x.1.1 :=
    continuous_fst.comp continuous_subtype_val
  refine Continuous.if (fun x hx => ?_) (continuous_quotient_mk'.comp continuous_inl)
    continuous_const
  have h : frontier {x : Disc P c q n m | x.1.1 ∈ U} = ∅ := (hUc.preimage hfst).frontier_eq
  rw [h] at hx
  exact absurd hx (Set.notMem_empty x)

/-- Keeping the part over an invariant subset commutes with the structure maps. -/
theorem Space.keep_structFun (t : I) (z : Space ρ P c n q) :
    Space.keep ρ U hU (Space.structFun ρ (t, z)) = Space.structFun ρ (t, Space.keep ρ U hU z) := by
  classical
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · change Space.keep ρ U hU (Space.mk ρ (Disc.raise t x)) =
        Space.structFun ρ (t, Space.keep ρ U hU (Space.mk ρ x))
      by_cases hx : x.1.1 ∈ U
      · rw [Space.keep_mk_of_mem hU hx, Space.keep_mk_of_mem hU (x := Disc.raise t x) hx]
        rfl
      · rw [Space.keep_mk_of_notMem hU hx, Space.keep_mk_of_notMem hU (x := Disc.raise t x) hx]
        rfl
    · rfl

/-- The map of the spectrum of Thom spaces over `(P × V_m(ℝ^{q+n})) / Γ` to itself that is the
identity over an open, closed and invariant subset `U` of `P` and takes the points over the
complement of `U` to the base points. -/
noncomputable def keepMap [TopologicalSpace P] (hUc : IsClopen U) (c : Bool) (n : ℕ) :
    spectrum ρ P c n ⟶ spectrum ρ P c n where
  app _ := ⟨Space.keep ρ U hU, Space.continuous_keep hU hUc⟩
  app_base _ := rfl
  app_structMap _ t z := Space.keep_structFun hU t z

end Keep

/-! ### Vectors as points of the Thom space of a point -/

section Vector

/-- The radial retraction of `ℝ^{q+n}` onto the unit ball: the vectors of length at most one are
fixed, and the others are divided by their length. -/
noncomputable def clampVec (w : Fin q ⊕ Fin n → ℝ) : Fin q ⊕ Fin n → ℝ :=
  (max 1 √(w ⬝ᵥ w))⁻¹ • w

/-- The radial retraction fixes the vectors of length at most one. -/
theorem clampVec_of_le {w : Fin q ⊕ Fin n → ℝ} (h : w ⬝ᵥ w ≤ 1) : clampVec w = w := by
  have h1 : √(w ⬝ᵥ w) ≤ 1 := Real.sqrt_le_one.2 h
  rw [clampVec, max_eq_left h1, inv_one, one_smul]

/-- The square length of the radial retraction of a vector. -/
theorem clampVec_dotProduct (w : Fin q ⊕ Fin n → ℝ) :
    clampVec w ⬝ᵥ clampVec w = ((max 1 √(w ⬝ᵥ w))⁻¹) ^ 2 * (w ⬝ᵥ w) := by
  rw [clampVec, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  ring

/-- The radial retraction of a vector has length at most one. -/
theorem clampVec_dotProduct_le (w : Fin q ⊕ Fin n → ℝ) : clampVec w ⬝ᵥ clampVec w ≤ 1 := by
  have h0 : 0 ≤ w ⬝ᵥ w := dotProduct_self_star_nonneg w
  rcases le_total (w ⬝ᵥ w) 1 with h | h
  · rw [clampVec_of_le h]
    exact h
  · have h1 : 1 ≤ √(w ⬝ᵥ w) := Real.one_le_sqrt.2 h
    have hpos : 0 < √(w ⬝ᵥ w) := lt_of_lt_of_le one_pos h1
    rw [clampVec_dotProduct, max_eq_right h1, inv_pow, Real.sq_sqrt h0, inv_mul_cancel₀]
    exact (lt_of_lt_of_le one_pos h).ne'

/-- The radial retraction of a vector of length at least one has length one. -/
theorem clampVec_dotProduct_of_le {w : Fin q ⊕ Fin n → ℝ} (h : 1 ≤ w ⬝ᵥ w) :
    clampVec w ⬝ᵥ clampVec w = 1 := by
  have h0 : 0 ≤ w ⬝ᵥ w := dotProduct_self_star_nonneg w
  have h1 : 1 ≤ √(w ⬝ᵥ w) := Real.one_le_sqrt.2 h
  rw [clampVec_dotProduct, max_eq_right h1, inv_pow, Real.sq_sqrt h0, inv_mul_cancel₀]
  exact (lt_of_lt_of_le one_pos h).ne'

/-- The radial retraction onto the unit ball is continuous. -/
theorem continuous_clampVec :
    Continuous (clampVec : (Fin q ⊕ Fin n → ℝ) → Fin q ⊕ Fin n → ℝ) := by
  have h1 : Continuous fun w : Fin q ⊕ Fin n → ℝ => max 1 √(w ⬝ᵥ w) :=
    continuous_const.max (Real.continuous_sqrt.comp (continuous_id.dotProduct continuous_id))
  exact (h1.inv₀ fun w => (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

/-- The point `(p, ∅, w)` of the disc bundle of frames of no vectors of `ℝ^q` over a point `p`,
for a vector `w` of `ℝ^q`, which is first retracted radially onto the unit ball. -/
noncomputable def Disc.ofVector (p : P) (c : Bool) (w : Fin q ⊕ Fin 0 → ℝ) : Disc P c q 0 0 :=
  ⟨(p, 0, clampVec w), Subsingleton.elim _ _, fun _ => Subsingleton.elim _ _,
    clampVec_dotProduct_le w⟩

/-- The point `(p, ∅, w)` depends continuously on the vector `w`. -/
theorem Disc.continuous_ofVector [TopologicalSpace P] (p : P) (c : Bool) :
    Continuous (Disc.ofVector p c : (Fin q ⊕ Fin 0 → ℝ) → Disc P c q 0 0) :=
  Continuous.subtype_mk (continuous_const.prodMk (continuous_const.prodMk continuous_clampVec)) _

/-- A point of the disc bundle of frames of no vectors is determined by its point of `P` and its
vector. -/
theorem Disc.eq_ofVector (x : Disc P c q 0 0) : x = Disc.ofVector x.1.1 c x.1.2.2 :=
  Subtype.ext (Prod.ext rfl (Prod.ext (Subsingleton.elim _ _) (clampVec_of_le x.2.2.2).symm))

end Vector

/-! ### The loops of the source through a point and a frame -/

section Loop

variable [TopologicalSpace P]

/-- The points of the disc assigned to the points of the cube depend continuously on them. -/
theorem Disc.continuous_ofCube (p : P) (c : Bool) (q : ℕ) :
    Continuous (Disc.ofCube p c q) := by
  induction q with
  | zero => exact continuous_const
  | succ q ih =>
    have h : Continuous fun u : Fin (q + 1) → I => (u 0, Disc.ofCube p c q fun i => u i.succ) :=
      (continuous_apply 0).prodMk
        (ih.comp (continuous_pi fun i => continuous_apply i.succ))
    exact Disc.continuous_raise.comp h

omit [TopologicalSpace P] in
/-- The vector assigned to a point of the cube does not depend on the point of `P` nor on the
kind of the bundle. -/
theorem Disc.ofCube_vector (p : P) (p' : P') (c c' : Bool) (q : ℕ) (u : Fin q → I) :
    (Disc.ofCube p c q u).1.2.2 = (Disc.ofCube p' c' q u).1.2.2 := by
  induction q with
  | zero => rfl
  | succ q ih =>
    rw [Disc.ofCube_succ, Disc.ofCube_succ, Disc.raise_vector, Disc.raise_vector,
      ih fun i => u i.succ]

/-- The point `(p, B, w)` of the disc bundle of the trivial bundle over the frames of `m`
vectors, for a frame `B` and a point `(p, ∅, w)` of the disc bundle over the frames of no
vectors. -/
def Disc.addFrame (B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ) (hB : Bᵀ * B = 1)
    (x : Disc P c q n 0) : Disc P false q n m :=
  ⟨(x.1.1, B, x.1.2.2), hB, fun h => absurd h Bool.false_ne_true, x.2.2.2⟩

/-- Adding a frame to the points of the disc bundle over the frames of no vectors is
continuous. -/
theorem Disc.continuous_addFrame (B : Matrix (Fin q ⊕ Fin n) (Fin m) ℝ)
    (hB : Bᵀ * B = 1) :
    Continuous (Disc.addFrame B hB : Disc P c q n 0 → Disc P false q n m) := by
  have hval : Continuous fun x : Disc P c q n 0 => x.1 := continuous_subtype_val
  exact Continuous.subtype_mk (hval.fst.prodMk (continuous_const.prodMk hval.snd.snd)) _

variable (ρ' : Γ' →* orthogonalGroup (Fin 1) ℝ) [MulAction Γ' P]

/-- The loop `I^q → Thom(X_q; ℝ^q)` of the Thom spectrum of the trivial bundles over the frames
of one vector, through a point `p` of `P` and a frame `B`: a point of the cube goes to the class
of `(p, B, w)`, where `w` is the vector that the iterated structure maps assign to the point of
the cube. -/
noncomputable def pinchLoop (p : P) (B : Matrix (Fin q ⊕ Fin 0) (Fin 1) ℝ) (hB : Bᵀ * B = 1) :
    GenLoop (Fin q) ((spectrum ρ' P false 0).space q) ((spectrum ρ' P false 0).base q) :=
  ⟨⟨fun u => Space.mk ρ' (Disc.addFrame B hB (Disc.ofCube p false q u)),
    (continuous_quotient_mk'.comp continuous_inl).comp
      ((Disc.continuous_addFrame B hB).comp (Disc.continuous_ofCube p false q))⟩,
    fun u hu => Space.mk_eq_base ((Disc.ofCube_dotProduct_eq_one_iff p false q u).2 hu)⟩

/-- The value of the loop through a point `p` and a frame `B` at a point of the cube. -/
theorem pinchLoop_apply (p : P) (B : Matrix (Fin q ⊕ Fin 0) (Fin 1) ℝ) (hB : Bᵀ * B = 1)
    (u : Fin q → I) :
    pinchLoop ρ' p B hB u = Space.mk ρ' (Disc.addFrame B hB (Disc.ofCube p false q u)) :=
  rfl

end Loop

/-! ### The collapse of the family of zero-spheres on a sphere of the source -/

section Pinch

variable {ι : Γ →* Γ'} {ρ : Γ →* orthogonalGroup (Fin 0) ℝ}
  {ρ' : Γ' →* orthogonalGroup (Fin (0 + 1)) ℝ} [MulAction Γ P] [MulAction Γ' P'] {f : P' → P}

/-- An orthogonal matrix of size one has the entry `1` or `-1`. -/
theorem orthogonal_one_apply_sq {R : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ}
    (hR : R ∈ orthogonalGroup (Fin (0 + 1)) ℝ) : R 0 0 * R 0 0 = 1 := by
  have h := congrFun (congrFun ((mem_orthogonalGroup_iff' (Fin (0 + 1)) ℝ).1 hR) 0) 0
  simpa [Matrix.mul_apply] using h

/-- The collapse of the family of zero-spheres, followed by the collapse of the part of the
target over the complement of an invariant subset `U`, on the class of `(p, B, w)`: when `f p`
lies in `U` and the elements of `Γ'` that turn the frame `B` around move `p` out of the preimage
of `U`, the result is the class of the vector `w - √(1 - |w|²) b₀` over `f p`, which is the base
point when this vector has length at least one. -/
theorem Space.keep_sphereFun_addFrame (H : IsSphereQuotient ι ρ ρ')
    (hf : ∀ γ p, f (ι γ • p) = γ • f p) {U : Set P} (hU : ∀ (γ : Γ) (p : P), γ • p ∈ U ↔ p ∈ U)
    (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ) (hB : Bᵀ * B = 1) (x : Disc P' c q 0 0)
    (hx : f x.1.1 ∈ U)
    (hneg : ∀ g : Γ', (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 → f (g • x.1.1) ∉ U) :
    Space.keep ρ U hU (sphereFun H hf (Space.mk ρ' (Disc.addFrame B hB x))) =
      Space.mk ρ (Disc.ofVector (f x.1.1) true (collapseVec B x.1.2.2)) := by
  rcases le_or_gt 0 (Disc.coef (Disc.addFrame B hB x) 0) with ha | ha
  · have hal : Disc.IsAligned (Disc.addFrame B hB x) := ⟨ha, fun j => j.elim0⟩
    rw [sphereFun_mk H hf hal, Space.keep_mk_of_mem hU (by exact hx)]
    exact congrArg (Space.mk ρ) (Disc.eq_ofVector _)
  · obtain ⟨g, hg⟩ := H.exists_isAligned (Disc.addFrame B hB x)
    have hg0 : (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 := by
      have h1 := hg.1
      rw [Disc.coef_smul] at h1
      have h2 : ((ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) *ᵥ
          Disc.coef (Disc.addFrame B hB x)) 0 =
            (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 *
              Disc.coef (Disc.addFrame B hB x) 0 := by
        simp [Matrix.mulVec, dotProduct]
      rw [h2] at h1
      have h3 := orthogonal_one_apply_sq (ρ' g).2
      nlinarith
    rw [← Space.mk_smul (ρ := ρ') g, sphereFun_mk H hf hg,
      Space.keep_mk_of_notMem hU (by exact hneg g hg0)]
    refine (Space.mk_eq_base ?_).symm
    refine clampVec_dotProduct_of_le ?_
    rw [collapseVec_dotProduct hB x.2.2.2]
    have h4 : 0 ≤ √(1 - x.1.2.2 ⬝ᵥ x.1.2.2) := Real.sqrt_nonneg _
    have h5 : (Bᵀ *ᵥ x.1.2.2) 0 < 0 := ha
    nlinarith [mul_nonneg h4 (neg_nonneg.2 h5.le)]

/-- The vector `w - τ √(1 - |w|²) b₀`, for a vector `w`, the first vector `b₀` of a frame and a
real number `τ`. -/
noncomputable def pinchVec (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ) (w : Fin q ⊕ Fin 0 → ℝ)
    (τ : ℝ) : Fin q ⊕ Fin 0 → ℝ :=
  fun i => w i - τ * (√(1 - w ⬝ᵥ w) * B i 0)

/-- For `τ = 0` the vector `w - τ √(1 - |w|²) b₀` is `w`. -/
theorem pinchVec_zero (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ) (w : Fin q ⊕ Fin 0 → ℝ) :
    pinchVec B w 0 = w := by
  funext i
  simp [pinchVec]

/-- For `τ = 1` the vector `w - τ √(1 - |w|²) b₀` is the vector of the collapse. -/
theorem pinchVec_one (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ) (w : Fin q ⊕ Fin 0 → ℝ) :
    pinchVec B w 1 = collapseVec B w := by
  funext i
  simp [pinchVec, collapseVec]

/-- For a vector `w` of length one the vector `w - τ √(1 - |w|²) b₀` is `w`. -/
theorem pinchVec_of_dotProduct_eq_one (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ)
    {w : Fin q ⊕ Fin 0 → ℝ} (h : w ⬝ᵥ w = 1) (τ : ℝ) : pinchVec B w τ = w := by
  funext i
  simp [pinchVec, h]

/-- The vector `w - τ √(1 - |w|²) b₀` depends continuously on `τ` and `w`. -/
theorem continuous_pinchVec (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ) :
    Continuous fun z : ℝ × (Fin q ⊕ Fin 0 → ℝ) => pinchVec B z.2 z.1 := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun z : ℝ × (Fin q ⊕ Fin 0 → ℝ) => √(1 - z.2 ⬝ᵥ z.2) :=
    Real.continuous_sqrt.comp (continuous_const.sub (continuous_snd.dotProduct continuous_snd))
  exact ((continuous_apply i).comp continuous_snd).sub
    (continuous_fst.mul (h1.mul continuous_const))

variable [TopologicalSpace P] [TopologicalSpace P'] [TopologicalSpace Γ'] [CompactSpace Γ']
  [ContinuousSMul Γ' P']

/-- The collapse of the family of zero-spheres, followed by the collapse of the part of the
target over the complement of an open, closed and invariant subset `U`, takes the loop of the
source through a point `p` and a frame `B` to a loop that is homotopic to the loop of the target
through `f p`, when `f p` lies in `U` and the elements of `Γ'` that turn the frame around move
`p` out of the preimage of `U`: the vectors `w - √(1 - |w|²) b₀` are deformed to `w` along
`w - τ √(1 - |w|²) b₀`. -/
theorem homotopic_thomLoop_mapLoop_pinchLoop (H : IsSphereQuotient ι ρ ρ')
    (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ)) (hfc : Continuous f)
    {U : Set P} (hU : ∀ (γ : Γ) (p : P), γ • p ∈ U ↔ p ∈ U) (hUc : IsClopen U) (p : P')
    (hp : f p ∈ U)
    (hneg : ∀ g : Γ', (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 → f (g • p) ∉ U)
    (B : Matrix (Fin q ⊕ Fin 0) (Fin (0 + 1)) ℝ) (hB : Bᵀ * B = 1) :
    GenLoop.Homotopic (thomLoop ρ (f p) true q)
      ((sphereSpectrumMap H hf hρ' hfc ≫ keepMap hU hUc true 0).mapLoop q
        (pinchLoop ρ' p B hB)) := by
  have hone : ∀ u : Fin q → I,
      (sphereSpectrumMap H hf hρ' hfc ≫ keepMap hU hUc true 0).mapLoop q (pinchLoop ρ' p B hB) u =
        Space.mk ρ (Disc.ofVector (f p) true
          (pinchVec B (Disc.ofCube p false q u).1.2.2 1)) := by
    intro u
    have h := Space.keep_sphereFun_addFrame H hf hU B hB (Disc.ofCube p false q u)
      (by rw [Disc.ofCube_fst]; exact hp) (by rw [Disc.ofCube_fst]; exact hneg)
    rw [Disc.ofCube_fst] at h
    rw [pinchVec_one]
    exact h
  have hzero : ∀ u : Fin q → I, Space.mk ρ (Disc.ofVector (f p) true
      (Disc.ofCube p false q u).1.2.2) = thomLoop ρ (f p) true q u := by
    intro u
    rw [thomLoop_apply]
    have h := Disc.eq_ofVector (Disc.ofCube (f p) true q u)
    rw [Disc.ofCube_fst, Disc.ofCube_vector (f p) p true false] at h
    exact congrArg (Space.mk ρ) h.symm
  have hcont : Continuous fun z : I × (Fin q → I) => Space.mk ρ (Disc.ofVector (f p) true
      (pinchVec B (Disc.ofCube p false q z.2).1.2.2 z.1)) := by
    have h1 : Continuous fun z : I × (Fin q → I) => (Disc.ofCube p false q z.2).1.2.2 :=
      (continuous_snd.comp (continuous_snd.comp continuous_subtype_val)).comp
        ((Disc.continuous_ofCube p false q).comp continuous_snd)
    have h2 : Continuous fun z : I × (Fin q → I) =>
        pinchVec B (Disc.ofCube p false q z.2).1.2.2 z.1 :=
      (continuous_pinchVec B).comp ((continuous_subtype_val.comp continuous_fst).prodMk h1)
    exact (continuous_quotient_mk'.comp continuous_inl).comp
      ((Disc.continuous_ofVector (f p) true).comp h2)
  refine ⟨⟨⟨⟨fun z : I × (Fin q → I) => Space.mk ρ (Disc.ofVector (f p) true
    (pinchVec B (Disc.ofCube p false q z.2).1.2.2 z.1)), hcont⟩, fun u => ?_, fun u => ?_⟩,
      fun t u hu => ?_⟩⟩
  · change Space.mk ρ (Disc.ofVector (f p) true
      (pinchVec B (Disc.ofCube p false q u).1.2.2 ((0 : I) : ℝ))) = _
    rw [Set.Icc.coe_zero, pinchVec_zero]
    exact hzero u
  · exact (hone u).symm
  · change Space.mk ρ (Disc.ofVector (f p) true
      (pinchVec B (Disc.ofCube p false q u).1.2.2 (t : ℝ))) = _
    rw [pinchVec_of_dotProduct_eq_one B ((Disc.ofCube_dotProduct_eq_one_iff p false q u).2 hu)]
    exact hzero u

/-- The frame of `ℝ²` that consists of the first coordinate vector. -/
def firstFrame : Matrix (Fin 2 ⊕ Fin 0) (Fin (0 + 1)) ℝ :=
  Matrix.of fun i _ => if i = Sum.inl 0 then 1 else 0

/-- The first coordinate vector of `ℝ²` is a frame of one vector. -/
theorem transpose_firstFrame_mul_firstFrame : firstFrameᵀ * firstFrame = 1 := by
  ext j k
  have hj : j = 0 := Subsingleton.elim (α := Fin 1) _ _
  have hk : k = 0 := Subsingleton.elim (α := Fin 1) _ _
  subst hj hk
  simp [firstFrame, Matrix.mul_apply]

variable (ρ') in
/-- The class in `π_0` of the Thom spectrum of the trivial bundles over the frames of one vector
of the loop through a point `p` and the first coordinate vector of `ℝ²`: the inclusion of a
point in the orbit space, seen as an element of its zeroth stable homotopy group. -/
noncomputable def pinchClass (p : P') : (spectrum ρ' P' false 0).homotopyGroup 0 :=
  (spectrum ρ' P' false 0).homotopyGroupOf 0 0
    (Quotient.mk _ (pinchLoop ρ' p firstFrame transpose_firstFrame_mul_firstFrame))

/-- The collapse of the family of zero-spheres, followed by the collapse of the part of the
target over the complement of an open, closed and invariant subset `U`, takes the class of a
point `p` of `π_0` of the source to the class of the point `f p`, when `f p` lies in `U` and the
elements of `Γ'` that turn the frames around move `p` out of the preimage of `U`. -/
theorem homotopyGroupMap_pinchClass (H : IsSphereQuotient ι ρ ρ')
    (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ)) (hfc : Continuous f)
    {U : Set P} (hU : ∀ (γ : Γ) (p : P), γ • p ∈ U ↔ p ∈ U) (hUc : IsClopen U) (p : P')
    (hp : f p ∈ U)
    (hneg : ∀ g : Γ', (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 → f (g • p) ∉ U) :
    (sphereSpectrumMap H hf hρ' hfc ≫ keepMap hU hUc true 0).homotopyGroupMap 0
      (pinchClass ρ' p) = thomUnit ρ (f p) true :=
  congrArg ((spectrum ρ P true 0).homotopyGroupOf 0 0) (Quotient.sound
    (homotopic_thomLoop_mapLoop_pinchLoop H hf hρ' hfc hU hUc p hp hneg firstFrame
      transpose_firstFrame_mul_firstFrame).symm)

/-- The collapse of the family of zero-spheres is not trivial on `π_0`, when the target has an
open, closed and invariant part `U` that contains the image of a point `p` and the elements of
`Γ'` that turn the frames around move `p` out of the preimage of `U`: the class of `p` does not
go to the trivial element. -/
theorem homotopyGroupMap_sphereSpectrumMap_pinchClass_ne_one (H : IsSphereQuotient ι ρ ρ')
    (hf : ∀ γ p, f (ι γ • p) = γ • f p)
    (hρ' : Continuous fun g => (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ)) (hfc : Continuous f)
    {U : Set P} (hU : ∀ (γ : Γ) (p : P), γ • p ∈ U ↔ p ∈ U) (hUc : IsClopen U) (p : P')
    (hp : f p ∈ U)
    (hneg : ∀ g : Γ', (ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 → f (g • p) ∉ U) :
    (sphereSpectrumMap H hf hρ' hfc).homotopyGroupMap 0 (pinchClass ρ' p) ≠ 1 := by
  intro h
  have key := homotopyGroupMap_pinchClass H hf hρ' hfc hU hUc p hp hneg
  rw [SequentialSpectrum.Hom.homotopyGroupMap_comp, h, map_one] at key
  exact thomUnit_ne_one ρ (f p) true key.symm

end Pinch

end StiefelThom

namespace SequentialSpectrum

universe u

/-- The zero map of spectra induces the trivial homomorphisms of homotopy groups. -/
theorem homotopyGroupMap_zero_apply {X Y : SequentialSpectrum.{u}} (n : ℤ)
    (z : X.homotopyGroup n) : Hom.homotopyGroupMap (0 : X ⟶ Y) n z = 1 := by
  obtain ⟨j, x, rfl⟩ := exists_homotopyGroupOf n z
  have hx : Hom.mapHomotopyGroup (0 : X ⟶ Y) ((-n).toNat + 2 + j) (n.toNat + 2 + j) x = 1 := by
    induction x using Quotient.inductionOn with
    | _ γ => exact congrArg Quotient.mk' (GenLoop.ext _ _ fun _ => rfl)
  rw [Hom.homotopyGroupMap_of, hx, map_one]

end SequentialSpectrum

namespace GSpectrum

universe u

open SequentialSpectrum StiefelThom

/-- Two maps of naive `G`-spectra with the same class in `ho Sh_G` induce the same homomorphisms
of the homotopy groups of the underlying spectra. -/
theorem homotopyGroupMap_eq_of_map_eq {G : Type u} [Group G] [TopologicalSpace G]
    {X Y : GSpectrum.{u} G} {f g : X ⟶ Y}
    (h : (toBorelHomotopyCategory G).map f = (toBorelHomotopyCategory G).map g) (n : ℤ) :
    Hom.homotopyGroupMap (Hom.hom f) n = Hom.homotopyGroupMap (Hom.hom g) n := by
  let F : BorelHomotopyCategory.{u} G ⥤ CommGrpCat.{u} :=
    Localization.Construction.lift (forget G ⋙ homotopyGroupCommGrp n) fun _ _ φ hφ =>
      (ConcreteCategory.isIso_iff_bijective ((forget G ⋙ homotopyGroupCommGrp n).map φ)).2 (hφ n)
  exact congrArg (fun φ => (F.map φ).hom) h

/-- For `n = 0` the equivariant collapse `Σ⁰ (BH₁^β)₊ → Σ⁰ MTH₀^β` of the universal family of
zero-spheres is not trivial on `π_0`, when the sign is trivial on `Γ` and the elements of `Γ'`
that reverse the line have sign `-1`: the two points of each sphere of the family then lie over
the two sheets of `BH₀^β`, and the class of the fibre over the vertex `1` of Milnor's join and
the sheet `1` does not go to the trivial element. -/
theorem homotopyGroupMap_sphereFamily_pinchClass_ne_one {Γ Γ' : Type} [Group Γ]
    [TopologicalSpace Γ] [Group Γ'] [TopologicalSpace Γ'] [IsTopologicalGroup Γ']
    [CompactSpace Γ'] (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin 0) ℝ)
    (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (0 + 1)) ℝ) (ι : Γ →ₜ* Γ')
    (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
    (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1) (hsgn : Function.Surjective fun g => (ρ' g).1)
    (h1 : ∀ γ, (ρ γ).1 = 1)
    (h2 : ∀ g, ((ρ' g).2 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 → (ρ' g).1 = -1) :
    Hom.homotopyGroupMap (Hom.hom (GSpectrum.sphereFamily ρ ρ' ι H hε hsgn)) 0
      (pinchClass (rotation ρ')
        ((MilnorJoin.vertex 1, 1) : ReflectionJoin (sign ρ') (MonoidHom.id Γ'))) ≠ 1 := by
  have : ContinuousSMul Γ' (ReflectionJoin (sign ρ') (MonoidHom.id Γ')) :=
    ReflectionJoin.continuousSMul (continuous_fst.comp ρ'.continuous_toFun) continuous_id
  let U : Set (ReflectionJoin (sign ρ) ι.toMonoidHom) := {p | p.2 = 1}
  have hU : ∀ (γ : Γ) (p : ReflectionJoin (sign ρ) ι.toMonoidHom), γ • p ∈ U ↔ p ∈ U := by
    intro γ p
    change (ρ γ).1 * p.2 = 1 ↔ p.2 = 1
    rw [h1, one_mul]
  have hUc : IsClopen U := (isClopen_discrete {(1 : ℤˣ)}).preimage continuous_snd
  let p₀ : ReflectionJoin (sign ρ') (MonoidHom.id Γ') := (MilnorJoin.vertex 1, 1)
  have hneg : ∀ g : Γ', (rotation ρ' g : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 →
      ReflectionJoin.restrict (sign ρ') (sign ρ) ι.toMonoidHom (g • p₀) ∉ U := by
    intro g hg
    change ¬ ((ρ' g).1 * 1 = 1)
    rw [h2 g hg]
    decide
  exact homotopyGroupMap_sphereSpectrumMap_pinchClass_ne_one H
    (f := ReflectionJoin.restrict (sign ρ') (sign ρ) ι.toMonoidHom)
    (ReflectionJoin.restrict_smul hε)
    (continuous_subtype_val.comp (continuous_snd.comp ρ'.continuous_toFun)) continuous_id hU hUc
    p₀ rfl hneg

/-- For `n = 0` the equivariant collapse `Σ⁰ (BH₁^β)₊ → Σ⁰ MTH₀^β` of the universal family of
zero-spheres is not zero in `ho Sh_{ℤ/2}`, when the sign is trivial on `Γ` and the elements of
`Γ'` that reverse the line have sign `-1`: the two points of each sphere of the family then lie
over the two sheets of `BH₀^β`, and the collapse is not trivial on `π_0`. -/
theorem map_sphereFamily_ne_map_zero {Γ Γ' : Type} [Group Γ] [TopologicalSpace Γ] [Group Γ']
    [TopologicalSpace Γ'] [IsTopologicalGroup Γ'] [CompactSpace Γ']
    (ρ : Γ →ₜ* ℤˣ × orthogonalGroup (Fin 0) ℝ)
    (ρ' : Γ' →ₜ* ℤˣ × orthogonalGroup (Fin (0 + 1)) ℝ) (ι : Γ →ₜ* Γ')
    (H : IsSphereQuotient ι.toMonoidHom (rotation ρ) (rotation ρ'))
    (hε : ∀ γ, (ρ' (ι γ)).1 = (ρ γ).1) (hsgn : Function.Surjective fun g => (ρ' g).1)
    (h1 : ∀ γ, (ρ γ).1 = 1)
    (h2 : ∀ g, ((ρ' g).2 : Matrix (Fin (0 + 1)) (Fin (0 + 1)) ℝ) 0 0 < 0 → (ρ' g).1 = -1) :
    (toBorelHomotopyCategory ℤˣ).map (GSpectrum.sphereFamily ρ ρ' ι H hε hsgn) ≠
      (toBorelHomotopyCategory ℤˣ).map 0 := fun h =>
  homotopyGroupMap_sphereFamily_pinchClass_ne_one ρ ρ' ι H hε hsgn h1 h2
    ((DFunLike.congr_fun (homotopyGroupMap_eq_of_map_eq h 0) _).trans
      (homotopyGroupMap_zero_apply 0 _))

end GSpectrum
