/-
Tangles in a slab as string links in vertical position over a plane with holes.
-/
import Canon.Bridge.Proofs.Clasper.SlabCommutator.Plug
import Canon.Clasper.StringLinkMonoid
import Canon.Lemmas.Manifold.Orientation.OpensMap

/-!
# Tangles in a slab are string links in vertical position

A tangle of `Canon.SlabTangle n h` runs in the slab `ℝ² × [0, 1]` off `h` fixed vertical lines.
Its arcs, read as curves in the plane without the feet of these lines together with their heights,
form a string link in vertical position in the sense of `Clasper.VerticalStringLink`, and every such
string link arises once.  The two notions of isotopy agree, and a tangle stacked on another is the
composite of the string links in which the lower one comes first.

## Main definitions

* `Links5.planeOffLines n h`: the plane without the feet of the fixed lines.
* `Links5.feet n h`: the points over which the tangles run.
* `Links5.verticalEquiv n h`: tangles as string links in vertical position.

## Main results

* `Links5.isotopic_verticalEquiv_iff`: the two notions of isotopy agree.
* `Links5.mk_verticalEquiv_stackOn`: stacking is the product of classes in the opposite order.
-/

open Set TopologicalSpace
open Canon (SlabTangle fixedLines)
open Clasper (VerticalStringLink StringLinkClass)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Links5

/-- The plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- Three-space. -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {n h : ℕ}

/-- The plane without the feet of the `h` fixed lines to the right of `n` points. -/
def planeOffLines (n h : ℕ) : Opens Plane where
  carrier := {q | ∀ j : Fin h, ¬(q 0 = (n + j : ℕ) + 1 ∧ q 1 = 0)}
  is_open' := by
    rw [show {q : Plane | ∀ j : Fin h, ¬(q 0 = (n + j : ℕ) + 1 ∧ q 1 = 0)} =
      ⋂ j : Fin h, {q : Plane | q 0 = (n + j : ℕ) + 1 ∧ q 1 = 0}ᶜ by ext q; simp]
    exact isOpen_iInter_of_finite fun j => ((isClosed_eq (by fun_prop) continuous_const).inter
      (isClosed_eq (by fun_prop) continuous_const)).isOpen_compl

/-- A point of space is off the fixed lines when its projection is off their feet. -/
theorem mem_planeOffLines_iff {p : Space} :
    (!₂[p 0, p 1] : Plane) ∈ planeOffLines n h ↔ p ∉ fixedLines n h := by
  show (∀ j : Fin h, ¬ _) ↔ ¬∃ j : Fin h, _
  simp

/-- Without fixed lines this is the whole plane. -/
theorem planeOffLines_zero (n : ℕ) : planeOffLines n 0 = ⊤ := by
  ext q
  exact ⟨fun _ => trivial, fun _ j => j.elim0⟩

/-- The points over which the tangles run. -/
def feet (n h : ℕ) : Fin n ↪ (𝓡 2).interior (planeOffLines n h) where
  toFun i := ⟨⟨!₂[(i : ℝ) + 1, 0], fun j hj => by
    have h1 : (i : ℝ) = ((n + j : ℕ) : ℝ) := by simpa using hj.1
    have h2 : (i : ℕ) = n + j := by exact_mod_cast h1
    omega⟩, BoundarylessManifold.isInteriorPoint⟩
  inj' i j hij := by
    have h0 := congrArg (fun q : (𝓡 2).interior (planeOffLines n h) => (q : planeOffLines n h).1 0)
      hij
    exact Fin.ext (by simpa using h0)

/-- The coordinates of the points over which the tangles run. -/
theorem coe_feet (i : Fin n) : ((feet n h i : planeOffLines n h) : Plane) = !₂[(i : ℝ) + 1, 0] :=
  rfl

/-- The velocity of a curve in the plane without the feet is that in the plane. -/
theorem mfderiv_planeOffLines_eq_zero_iff {σ : ℝ → planeOffLines n h}
    (hσ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ σ) (t : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t = 0 ↔ deriv (fun s => (σ s : Plane)) t = 0 := by
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 2) (fun s => (σ s : Plane)) t =
      (mfderiv (𝓡 2) (𝓡 2) (Subtype.val : planeOffLines n h → Plane) (σ t)).comp
        (mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t) :=
    mfderiv_comp t ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      (hσ.mdifferentiableAt (by simp))
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h1
  have h2 : fderiv ℝ (fun s => (σ s : Plane)) t = mfderiv 𝓘(ℝ, ℝ) (𝓡 2) σ t := h1
  rw [← fderiv_apply_one_eq_deriv, h2]
  refine ⟨fun e => by rw [e]; rfl, fun e => ContinuousLinearMap.ext_ring e⟩

/-- The point of space over a point of the plane at a height. -/
def spacePoint (q : Plane) (z : ℝ) : Space := !₂[q 0, q 1, z]

@[simp] theorem spacePoint_zero (q : Plane) (z : ℝ) : spacePoint q z 0 = q 0 := rfl

@[simp] theorem spacePoint_one (q : Plane) (z : ℝ) : spacePoint q z 1 = q 1 := rfl

@[simp] theorem spacePoint_two (q : Plane) (z : ℝ) : spacePoint q z 2 = z := rfl

/-- A point of space is over its projection at its height. -/
theorem spacePoint_coord (p : Space) : spacePoint !₂[p 0, p 1] (p 2) = p := by
  ext i
  fin_cases i <;> simp [spacePoint]

/-- A point of the plane is the projection of the points over it. -/
theorem coord_spacePoint (q : Plane) (z : ℝ) :
    (!₂[spacePoint q z 0, spacePoint q z 1] : Plane) = q := by
  ext i
  fin_cases i <;> simp

/-- A family of points of space depends smoothly on the parameters when the projections and the
heights do. -/
theorem contDiff_spacePoint_iff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {σ : P → Plane} {z : P → ℝ} :
    ContDiff ℝ ∞ (fun p => spacePoint (σ p) (z p)) ↔ ContDiff ℝ ∞ σ ∧ ContDiff ℝ ∞ z := by
  rw [contDiff_euclidean, contDiff_euclidean]
  constructor
  · exact fun hs => ⟨fun i => by fin_cases i; exacts [hs 0, hs 1], hs 2⟩
  · rintro ⟨hs, hz⟩ i
    fin_cases i
    exacts [hs 0, hs 1, hz]

/-- A curve in space has velocity zero when its projection and its height do. -/
theorem deriv_spacePoint_eq_zero_iff {σ : ℝ → Plane} {z : ℝ → ℝ} (hσ : ContDiff ℝ ∞ σ)
    (hz : ContDiff ℝ ∞ z) (t : ℝ) :
    deriv (fun s => spacePoint (σ s) (z s)) t = 0 ↔ deriv σ t = 0 ∧ deriv z t = 0 := by
  have h3 := SlabTangle.hasDerivAt_coord
    (((contDiff_spacePoint_iff.2 ⟨hσ, hz⟩).differentiable (by simp)) t).hasDerivAt
  have h2 : ∀ i : Fin 2, HasDerivAt (fun s => σ s i) (deriv σ t i) t := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
      ((hσ.differentiable (by simp)) t).hasDerivAt
  have e0 := (h3 0).unique (h2 0)
  have e1 := (h3 1).unique (h2 1)
  have e2 := (h3 2).unique (((hz.differentiable (by simp)) t).hasDerivAt)
  constructor
  · intro h0
    rw [h0] at e0 e1 e2
    refine ⟨PiLp.ext fun i => ?_, e2.symm⟩
    fin_cases i
    exacts [e0.symm, e1.symm]
  · rintro ⟨h0, h1⟩
    rw [h0] at e0 e1
    rw [h1] at e2
    refine PiLp.ext fun i => ?_
    fin_cases i
    exacts [e0, e1, e2]

/-- The arcs of a tangle as a string link in vertical position. -/
def toVertical (X : SlabTangle n h) : VerticalStringLink (𝓡 2) (feet n h) where
  val := (fun i t => ⟨!₂[X.toFun i t 0, X.toFun i t 1],
    mem_planeOffLines_iff.2 (X.notMem_fixedLines i t)⟩, fun i t => X.toFun i t 2)
  property := by
    have hsp : ∀ i, (fun t => spacePoint !₂[X.toFun i t 0, X.toFun i t 1] (X.toFun i t 2)) =
        X.toFun i := fun i => funext fun t => spacePoint_coord _
    have hs : ∀ i, ContDiff ℝ ∞ (fun t => (!₂[X.toFun i t 0, X.toFun i t 1] : Plane)) ∧
        ContDiff ℝ ∞ fun t => X.toFun i t 2 := fun i => contDiff_spacePoint_iff.1 (by
      rw [hsp]
      exact X.smooth i)
    have hσ : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ fun t => (⟨!₂[X.toFun i t 0, X.toFun i t 1],
        mem_planeOffLines_iff.2 (X.notMem_fixedLines i t)⟩ : planeOffLines n h) := fun i =>
      Manifold.contMDiff_opens_iff.2 (hs i).1.contMDiff
    refine ⟨hσ, fun i => (hs i).2, ?_, fun i t => BoundarylessManifold.isInteriorPoint,
      fun i t h0 h1 => X.mem_slab i t ⟨h0, h1⟩, fun i t => ?_, fun i j t t' hs' hh => ?_⟩
    · obtain ⟨δ, hδ, hv⟩ := X.vertical
      refine ⟨δ / 2, half_pos hδ, fun i t ht => ?_⟩
      have hvt := hv i t (ht.imp (fun h => by linarith) fun h => by linarith)
      refine ⟨Subtype.ext ?_, ?_⟩ <;> simp [hvt, coe_feet]
    · by_contra! hne
      refine X.deriv_ne_zero' i t ?_
      rw [← hsp i, deriv_spacePoint_eq_zero_iff (hs i).1 (hs i).2]
      exact ⟨(mfderiv_planeOffLines_eq_zero_iff (hσ i) t).1 hne.1, hne.2⟩
    · refine X.eq_of_toFun_eq ?_
      rw [← spacePoint_coord (X.toFun i t), ← spacePoint_coord (X.toFun j t')]
      exact congrArg₂ spacePoint (congrArg Subtype.val hs') hh

/-- The strands of a string link in vertical position as a tangle in the slab. -/
def ofVertical (γ : VerticalStringLink (𝓡 2) (feet n h)) : SlabTangle n h where
  toFun i t := spacePoint (γ.strand i t) (γ.height i t)
  smooth i := contDiff_spacePoint_iff.2
    ⟨(Manifold.contMDiff_opens_iff.1 (γ.contMDiff_strand i)).contDiff, γ.contDiff_height i⟩
  deriv_ne_zero i t _ h0 := by
    rw [deriv_spacePoint_eq_zero_iff
      (Manifold.contMDiff_opens_iff.1 (γ.contMDiff_strand i)).contDiff (γ.contDiff_height i)] at h0
    exact (γ.velocity_ne_zero i t).elim
      (fun hn => hn ((mfderiv_planeOffLines_eq_zero_iff (γ.contMDiff_strand i) t).2 h0.1))
      fun hn => hn h0.2
  vertical := by
    obtain ⟨ε, hε, -, hc⟩ := γ.exists_collar
    refine ⟨ε, hε, fun i t ht => ?_⟩
    obtain ⟨h1, h2⟩ := hc i t (ht.imp (fun h => h.le) fun h => h.le)
    rw [h1, h2, coe_feet]
    rfl
  mem_slab i t ht := γ.height_mem_Ioo i ht.1 ht.2
  injective i j s _ t _ he := γ.eq_of_eq
    (Subtype.ext (by rw [← coord_spacePoint (γ.strand i s) (γ.height i s), he, coord_spacePoint]))
    (congrArg (fun p : Space => p 2) he)
  avoids i t _ := mem_planeOffLines_iff.1 (by rw [coord_spacePoint]; exact (γ.strand i t).2)

variable (n h) in
/-- **Tangles in the slab off the fixed lines are string links in vertical position** over the
plane without the feet of these lines. -/
def verticalEquiv : SlabTangle n h ≃ VerticalStringLink (𝓡 2) (feet n h) where
  toFun := toVertical
  invFun := ofVertical
  left_inv _ := SlabTangle.eq_of_toFun fun _ _ => spacePoint_coord _
  right_inv _ := VerticalStringLink.ext (fun _ _ => Subtype.ext (coord_spacePoint _ _))
    fun _ _ => rfl

/-- The horizontal part of a strand. -/
@[simp] theorem coe_verticalEquiv_strand (X : SlabTangle n h) (i : Fin n) (t : ℝ) :
    ((verticalEquiv n h X).strand i t : Plane) = !₂[X.toFun i t 0, X.toFun i t 1] := rfl

/-- The height of a strand. -/
@[simp] theorem verticalEquiv_height (X : SlabTangle n h) (i : Fin n) (t : ℝ) :
    (verticalEquiv n h X).height i t = X.toFun i t 2 := rfl

/-- The arcs of the tangle of a string link. -/
theorem verticalEquiv_symm_toFun (γ : VerticalStringLink (𝓡 2) (feet n h)) (i : Fin n) (t : ℝ) :
    ((verticalEquiv n h).symm γ).toFun i t = spacePoint (γ.strand i t) (γ.height i t) := rfl

/-- The straight tangle is the trivial string link. -/
theorem verticalEquiv_straight :
    verticalEquiv n h (SlabTangle.straight n h) = VerticalStringLink.trivial (feet n h) :=
  VerticalStringLink.ext (fun _ _ => Subtype.ext rfl) fun _ _ => rfl

/-- A smooth family of tangles with a common collar is a smooth family of string links with a
common collar. -/
theorem isIsotopy_verticalEquiv_iff {Ψ : ℝ → SlabTangle n h} :
    VerticalStringLink.IsIsotopy (fun u => verticalEquiv n h (Ψ u)) ↔
      (∀ i, ContDiff ℝ ∞ fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) ∧
        ∃ δ > (0 : ℝ), ∀ u i t, t < δ ∨ 1 - δ < t → (Ψ u).toFun i t = !₂[(i : ℝ) + 1, 0, t] := by
  have hsp : ∀ i, (fun q : ℝ × ℝ => (Ψ q.1).toFun i q.2) = fun q : ℝ × ℝ =>
      spacePoint ((verticalEquiv n h (Ψ q.1)).strand i q.2)
        ((verticalEquiv n h (Ψ q.1)).height i q.2) := fun i =>
    funext fun q => (spacePoint_coord _).symm
  constructor
  · rintro ⟨⟨ε, hε, hc⟩, hs, hh⟩
    refine ⟨fun i => ?_, ε, hε, fun u i t ht => ?_⟩
    · rw [hsp]
      exact contDiff_spacePoint_iff.2 ⟨(Manifold.contMDiff_opens_iff.1 (hs i)).contDiff, hh i⟩
    · obtain ⟨h1, h2⟩ := hc u i t (ht.imp (fun h => h.le) fun h => h.le)
      rw [← spacePoint_coord ((Ψ u).toFun i t), ← coe_verticalEquiv_strand, h1,
        ← verticalEquiv_height, h2, coe_feet]
      rfl
  · rintro ⟨hs, δ, hδ, hv⟩
    refine ⟨⟨δ / 2, half_pos hδ, fun u i t ht => ?_⟩, fun i => ?_, fun i => ?_⟩
    · have hvt := hv u i t (ht.imp (fun h => by linarith) fun h => by linarith)
      refine ⟨Subtype.ext ?_, ?_⟩ <;> simp [hvt, coe_feet]
    · have := hs i
      rw [hsp] at this
      exact Manifold.contMDiff_opens_iff.2 (contDiff_spacePoint_iff.1 this).1.contMDiff
    · have := hs i
      rw [hsp] at this
      exact (contDiff_spacePoint_iff.1 this).2

/-- **The two notions of isotopy agree.**  Tangles are isotopic exactly when the string links that
they form are. -/
theorem isotopic_verticalEquiv_iff {X Y : SlabTangle n h} :
    (verticalEquiv n h X).Isotopic (verticalEquiv n h Y) ↔ X.IsIsotopic Y := by
  constructor
  · rintro ⟨Γ, hΓ, h0, h1⟩
    have hΓ' : (fun u => verticalEquiv n h ((verticalEquiv n h).symm (Γ u))) = Γ :=
      funext fun u => (verticalEquiv n h).apply_symm_apply _
    rw [← hΓ'] at hΓ
    obtain ⟨hs, hv⟩ := isIsotopy_verticalEquiv_iff.1 hΓ
    exact .rel _ _ ⟨fun u => (verticalEquiv n h).symm (Γ u), hs, hv, fun i t _ => by
      simp [h0, h1]⟩
  · intro hi
    obtain ⟨Ψ, hs, hv, he⟩ := hi.joined
    refine ⟨fun u => verticalEquiv n h (Ψ u), isIsotopy_verticalEquiv_iff.2 ⟨hs, hv⟩, ?_, ?_⟩
    · exact congrArg _ (SlabTangle.eq_of_toFun
        (SlabTangle.toFun_eq_of_eqOn fun i t ht => (he i t ht).1))
    · exact congrArg _ (SlabTangle.eq_of_toFun
        (SlabTangle.toFun_eq_of_eqOn fun i t ht => (he i t ht).2))

/-- A tangle stacked on another is the stack of the string links, the lower one first. -/
theorem verticalEquiv_stackOn (X Y : SlabTangle n h) :
    verticalEquiv n h (X.stackOn Y) = VerticalStringLink.stack (1 / 2) one_half_pos
      one_half_lt_one (verticalEquiv n h Y) (verticalEquiv n h X) := by
  have hh : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have key : ∀ i t, (X.stackOn Y).toFun i t =
      if t ≤ 1 / 2 then SlabTangle.squeezeArc 0 (1 / 2) (Y.toFun i) t
      else SlabTangle.squeezeArc (1 / 2) (1 / 2) (X.toFun i) t := fun i t => by
    rw [SlabTangle.stackOn, SlabTangle.stackAt_toFun, SlabTangle.stackAtArc]
    rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · rw [if_pos ht, if_pos ht.le]
    · rw [if_neg (lt_irrefl _), if_pos le_rfl,
        SlabTangle.squeezeArc_of_notMem X (by norm_num) i (by simp),
        SlabTangle.squeezeArc_of_notMem Y (by norm_num) i (by simp)]
    · rw [if_neg ht.not_gt, if_neg ht.not_ge]
      norm_num
  refine VerticalStringLink.ext (fun i t => Subtype.ext ?_) fun i t => ?_
  · rw [coe_verticalEquiv_strand, key, VerticalStringLink.stack_strand]
    split_ifs
    · rw [VerticalStringLink.rescale_strand]
      simp [SlabTangle.squeezeArc]
    · rw [VerticalStringLink.rescale_strand, hh]
      simp [SlabTangle.squeezeArc]
  · rw [verticalEquiv_height, key, VerticalStringLink.stack_height]
    split_ifs
    · rw [VerticalStringLink.rescale_height]
      simp [SlabTangle.squeezeArc]
    · rw [VerticalStringLink.rescale_height, hh]
      simp [SlabTangle.squeezeArc, add_comm]

/-- **Stacking is the product of classes in the opposite order**: the monoid of string links
composes from the bottom to the top. -/
theorem mk_verticalEquiv_stackOn (X Y : SlabTangle n h) :
    StringLinkClass.mk (verticalEquiv n h (X.stackOn Y)) =
      StringLinkClass.mk (verticalEquiv n h Y) * StringLinkClass.mk (verticalEquiv n h X) := by
  rw [verticalEquiv_stackOn, StringLinkClass.mk_mul_mk]

/-- The straight tangle has the class of the unit. -/
theorem mk_verticalEquiv_straight :
    StringLinkClass.mk (verticalEquiv n h (SlabTangle.straight n h)) = 1 := by
  rw [verticalEquiv_straight, StringLinkClass.one_def]

end Links5
