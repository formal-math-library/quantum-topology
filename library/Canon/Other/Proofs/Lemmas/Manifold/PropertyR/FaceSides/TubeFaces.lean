import Canon.Other.Proofs.FiniteType.HomologySphere.FramedSurgery
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.FaceSides.Sphere
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion.Crossing
import Canon.Other.Proofs.Lemmas.Manifold.PropertyR.TypeTorsion.Tubes
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.LocallyConnected

/-!
# The faces of a surface about a tube do not represent all types

Let a collared sphere `P` in the 3-sphere cut the core of a tube into finitely many gaps, and let
`Q`, the zero set of a height off the core, be divided into faces that meet each other only in `P`.
A corner of a face is a strip over a gap, at an angle that depends continuously on the point of
the gap, and is crossed with a sign by the meridian over a chosen point of the gap. If the corners
of a face are joined in it off `P`, they lie on one side of `P`, and the face gives a connected
surface there that each meridian crosses with the signs of the corners. As the sides are simply
connected, some type of the gaps is uniform on none of the faces with at least two corners.

## Main results

* `Canon.not_forall_uniform_tube_face`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Real

attribute [local instance] finrank_real_complex_fact'

namespace Canon

variable {f : Circle × ℂ → SphereThree} {Q : Set SphereThree} {J Φ C : Type*}

/-- A component of the surface in an open set off the sphere that cuts it, through a point of a
face, stays in the face. -/
private theorem subset_face [Finite Φ] {P : Set SphereThree} {Face : Φ → Set SphereThree}
    (hQK : Disjoint Q (coreCircle f)) (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle f))
    (hcover : Q ⊆ ⋃ x, Face x) (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ P)
    {A : Set SphereThree} (hA : IsPreconnected A) (hAp : A ⊆ Q \ P) {x : Φ}
    {p : SphereThree} (hp : p ∈ A) (hpx : p ∈ Face x) : A ⊆ Face x := by
  classical
  intro q hq
  by_contra hqx
  have hK : ∀ z ∈ A, z ∉ coreCircle f := fun z hz => disjoint_left.1 hQK (hAp hz).1
  let B : Set SphereThree := ⋃ y, ⋃ _ : y ≠ x, (Face y ∪ coreCircle f)
  have hB : IsClosed B := isClosed_iUnion_of_finite fun y => isClosed_iUnion_of_finite fun _ =>
    hclosed y
  have hcov : A ⊆ (Face x ∪ coreCircle f) ∪ B := fun z hz => by
    obtain ⟨y, hy⟩ := mem_iUnion.1 (hcover (hAp hz).1)
    by_cases hyx : y = x
    · exact Or.inl (Or.inl (hyx ▸ hy))
    · exact Or.inr (mem_iUnion₂.2 ⟨y, hyx, Or.inl hy⟩)
  have hqB : q ∈ B := (hcov hq).resolve_left fun h => h.elim hqx (hK q hq)
  obtain ⟨z, hz, hzx, hzB⟩ := isPreconnected_closed_iff.1 hA _ _ (hclosed x) hB hcov
    ⟨p, hp, Or.inl hpx⟩ ⟨q, hq, hqB⟩
  obtain ⟨y, hy, hzy⟩ := mem_iUnion₂.1 hzB
  exact (hAp hz).2 (hmeet hy ⟨hzy.resolve_right (hK z hz), hzx.resolve_right (hK z hz)⟩)

/-- The component of a surface in an open set through one of its points: preconnected, closed off
the core, and cut out of the surface by an open set. -/
private theorem exists_component [LocallyConnectedSpace Q]
    (hcl : IsClosed (Q ∪ coreCircle f)) {X : Set SphereThree} (hX : IsOpen X) {p : SphereThree}
    (hp : p ∈ Q) (hpX : p ∈ X) :
    ∃ A O : Set SphereThree, p ∈ A ∧ IsPreconnected A ∧ IsOpen O ∧ A = O ∩ Q ∧ A ⊆ X ∧
      (∀ y ∈ closure A, y ∈ X → y ∉ coreCircle f → y ∈ A) ∧
      ∀ R : Set SphereThree, IsPreconnected R → R ⊆ Q ∩ X → p ∈ R → R ⊆ A := by
  have hW : IsOpen ((↑) ⁻¹' X : Set Q) := hX.preimage continuous_subtype_val
  let p' : Q := ⟨p, hp⟩
  obtain ⟨O, hO, hOA⟩ := isOpen_induced_iff.1 (hW.connectedComponentIn (x := p'))
  set A : Set SphereThree := (↑) '' connectedComponentIn ((↑) ⁻¹' X : Set Q) p'
  have hAX : A ⊆ Q ∩ X := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨y.2, connectedComponentIn_subset ((↑) ⁻¹' X : Set Q) p' hy⟩
  have hpA : p ∈ A := ⟨p', mem_connectedComponentIn (show p' ∈ ((↑) ⁻¹' X : Set Q) from hpX), rfl⟩
  have hmax : ∀ R : Set SphereThree, IsPreconnected R → R ⊆ Q ∩ X → p ∈ R → R ⊆ A := by
    intro R hR hRs hpR y hy
    have hpre : IsPreconnected ((↑) ⁻¹' R : Set Q) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 (hRs.trans inter_subset_left)]
      exact hR
    exact ⟨⟨y, (hRs hy).1⟩, hpre.subset_connectedComponentIn (show p' ∈ _ from hpR)
      (fun z hz => (hRs hz).2) hy, rfl⟩
  have hA : IsPreconnected A :=
    isPreconnected_connectedComponentIn.image _ continuous_subtype_val.continuousOn
  refine ⟨A, O, hpA, hA, hO, ?_, fun z hz => (hAX hz).2, fun y hy hyX hyK => ?_, hmax⟩
  · show Subtype.val '' connectedComponentIn ((↑) ⁻¹' X : Set Q) p' = _
    rw [← hOA, Subtype.image_preimage_coe, inter_comm]
  · have hyp : y ∈ Q :=
      (closure_minimal (fun z hz => Or.inl (hAX hz).1) hcl hy).resolve_right hyK
    exact hmax (insert y A)
      (hA.subset_closure (subset_insert y A) (insert_subset hy subset_closure))
      (insert_subset ⟨hyp, hyX⟩ hAX) (mem_insert_of_mem y hpA) (mem_insert y A)

/-- A product of two signs decides how a sum of copies of one of them sits with the other. -/
private theorem sign_mul_sum {α : Type*} (s : Finset α) (e : α → ℤˣ) (τ k : ℤˣ)
    (h : ∀ u ∈ s, e u * τ = k) :
    (τ : ℤ) * ∑ u ∈ s, (e u : ℤ) = (k : ℤ) * s.card ∧ |∑ u ∈ s, (e u : ℤ)| = s.card := by
  have hsum : ∑ u ∈ s, (e u : ℤ) = ((k * τ : ℤˣ) : ℤ) * s.card := by
    rw [Finset.sum_congr rfl fun u hu => show (e u : ℤ) = ((k * τ : ℤˣ) : ℤ) by
      rw [← h u hu, mul_assoc, Int.units_mul_self, mul_one]]
    simp [mul_comm]
  refine ⟨?_, ?_⟩
  · rw [hsum, ← mul_assoc, ← Units.val_mul, ← mul_assoc, mul_comm τ k, mul_assoc,
      Int.units_mul_self, mul_one]
  · rw [hsum, abs_mul, Int.isUnit_iff_abs_eq.1 (Units.isUnit _), one_mul,
      abs_of_nonneg (Int.natCast_nonneg _)]

/-- Angles for finitely many points of the circle in one open period, and these alone there. -/
private theorem exists_angles (M : Finset Circle) :
    ∃ (θ₀ : ℝ) (ang : Circle → ℝ), (∀ u, Circle.exp (ang u) = u) ∧
      (∀ u ∈ M, ang u ∈ Ioo θ₀ (θ₀ + 2 * π)) ∧
      ∀ θ ∈ Icc θ₀ (θ₀ + 2 * π), Circle.exp θ ∈ M → ang (Circle.exp θ) = θ := by
  obtain ⟨θ₀, hθ₀⟩ : ∃ θ₀, Circle.exp θ₀ ∉ M := by
    obtain ⟨θ, hθI, hθ⟩ := (Ioo_infinite (Real.pi_pos)).exists_notMem_finite
      (M.finite_toSet.image fun u : Circle => Complex.arg u)
    refine ⟨θ, fun h => ?_⟩
    exact hθ ⟨_, h, Circle.arg_exp (by linarith [hθI.1, Real.pi_pos]) hθI.2.le⟩
  let ang : Circle → ℝ := fun u => toIocMod Real.two_pi_pos θ₀ (Complex.arg u)
  have hang : ∀ u : Circle, Circle.exp (ang u) = u := fun u => by
    have h1 := self_sub_toIocDiv_zsmul Real.two_pi_pos θ₀ (Complex.arg (u : ℂ))
    simp only [ang, ← h1, zsmul_eq_mul, Circle.exp_sub, Circle.exp_int_mul_two_pi, div_one,
      Circle.exp_arg]
  have hI : ∀ u ∈ M, ang u ∈ Ioo θ₀ (θ₀ + 2 * π) := fun u hu => by
    obtain ⟨h1, h2⟩ := toIocMod_mem_Ioc Real.two_pi_pos θ₀ (Complex.arg (u : ℂ))
    refine ⟨h1, h2.lt_of_ne fun h => hθ₀ ?_⟩
    have e := hang u
    simp only [ang, h, Circle.exp_add, Circle.exp_two_pi, mul_one] at e
    exact e ▸ hu
  refine ⟨θ₀, ang, hang, hI, fun θ hθ hm => ?_⟩
  have h1 := hI _ hm
  have h2 : θ ∈ Ioo θ₀ (θ₀ + 2 * π) := ⟨hθ.1.lt_of_ne fun e => hθ₀ (e ▸ hm),
    hθ.2.lt_of_ne fun e => hθ₀ (by rwa [e, Circle.exp_add, Circle.exp_two_pi, mul_one] at hm)⟩
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (hang (Circle.exp θ))
  have hlt : |(n : ℝ)| < 1 := by
    rw [abs_lt]
    constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2, Real.pi_pos]
  have hn0 : n = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
  simpa [hn0] using hn

variable (f) in
/-- The side of a gap: the component off the sphere of the middle of its core. -/
private def gapSide (P : Set SphereThree) (m : J → ℝ) (i : J) : Set SphereThree :=
  connectedComponentIn Pᶜ (f (Circle.exp (m i), 0))

/-- The open solid cylinder over a gap lies on the side of the gap. -/
private theorem mem_gapSide (hf : Continuous f) {P : Set SphereThree} {a b m : J → ℝ} {i : J}
    (hm : m i ∈ Ioo (a i) (b i))
    (hin : ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 → f (Circle.exp s, w) ∉ P)
    {s : ℝ} (hs : s ∈ Ioo (a i) (b i)) {w : ℂ} (hw : ‖w‖ < 1) :
    f (Circle.exp s, w) ∈ gapSide f P m i := by
  refine (((isPreconnected_Ioo (a := a i) (b := b i)).prod
    (convex_ball (0 : ℂ) 1).isPreconnected).image (fun q => f (Circle.exp q.1, q.2))
    (hf.comp (by fun_prop)).continuousOn)
    |>.subset_connectedComponentIn ⟨(m i, 0), ⟨hm, by simp⟩, rfl⟩ ?_
      ⟨(s, w), ⟨hs, mem_ball_zero_iff.2 hw⟩, rfl⟩
  rintro _ ⟨q, hq, rfl⟩
  exact hin _ hq.1 _ (mem_ball_zero_iff.1 hq.2)

/-- A point of radius less than one lies in the open unit disc. -/
private theorem norm_mul_circle_lt {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) (u : Circle) :
    ‖(r : ℂ) * u‖ < 1 := by
  rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1]
  exact hr.2

variable [Fintype J] [Finite Φ] [Fintype C] [LocallyConnectedSpace Q]
  {col : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree} (hcol : IsOpenEmbedding col)
  {Ω : Set SphereThree} {h : SphereThree → ℝ} (a b m : J → ℝ) (Face : Φ → Set SphereThree)
  (gap : C → J) (ang : C → ℝ → ℝ) (sign : C → ℤˣ) (face : C → Φ)

include hcol in
open Classical in
/-- Some type of the gaps of one side is uniform on no face with its corners on that side. -/
private theorem exists_type_side (hf : IsOpenEmbedding f) (hΩ : IsOpen Ω)
    (hQK : Disjoint Q (coreCircle f)) (hh : ContinuousOn h Ω) (hQ : Q = Ω ∩ h ⁻¹' {0})
    (hQcl : IsClosed (Q ∪ coreCircle f)) (hm : ∀ i, m i ∈ Ioo (a i) (b i))
    (hlen : ∀ i, b i ≤ a i + 2 * π)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 →
      f (Circle.exp s, w) ∉ range fun u => col (u, 0))
    (hgaps : ∀ u, f (u, 0) ∉ range (fun u => col (u, 0)) →
      ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (hsub : ∀ x, Face x ⊆ Q) (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle f))
    (hcover : Q ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ range fun u => col (u, 0))
    (hang : ∀ c, ContinuousOn (ang c) (Ioo (a (gap c)) (b (gap c))))
    (hstrip : ∀ c, ∀ s ∈ Ioo (a (gap c)) (b (gap c)), ∀ r ∈ Ioo (0 : ℝ) 1,
      f (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ Face (face c))
    (hinj : ∀ c c', gap c = gap c' →
      Circle.exp (ang c (m (gap c))) = Circle.exp (ang c' (m (gap c'))) → c = c')
    (honly : ∀ i θ, f (Circle.exp (m i), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) ∈ Q →
      ∃ c, gap c = i ∧ Circle.exp (ang c (m i)) = Circle.exp θ)
    (hsign : ∀ c θ₀, Circle.exp θ₀ = Circle.exp (ang c (m (gap c))) → ∀ᶠ θ in 𝓝 θ₀,
      f (Circle.exp (m (gap c)), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) ∈ Ω ∧
        (0 < h (f (Circle.exp (m (gap c)), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ)) ↔
          0 < ((sign c : ℤ) : ℝ) * (θ - θ₀)))
    (D : Set Φ)
    (hjoin : ∀ x ∈ D, ∃ R, IsPreconnected R ∧ R ⊆ Face x \ (range fun u => col (u, 0)) ∧
      ∀ c, face c = x → ∃ s ∈ Ioo (a (gap c)) (b (gap c)), ∃ r ∈ Ioo (0 : ℝ) 1,
        f (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ R)
    (htwo : ∀ x ∈ D, 2 ≤ ((Finset.univ : Finset C).filter fun c => face c = x).card)
    (i₀ : J) :
    ∃ τ : J → ℤˣ, ∀ x ∈ D, ∀ c₀, face c₀ = x →
      gapSide f (range fun u => col (u, 0)) m (gap c₀) =
        gapSide f (range fun u => col (u, 0)) m i₀ →
      ¬ ∀ c c', face c = x → face c' = x → sign c * τ (gap c) = sign c' * τ (gap c') := by
  set P : Set SphereThree := range fun u => col (u, 0)
  let side : J → Set SphereThree := gapSide f P m
  have hmidP : ∀ i, f (Circle.exp (m i), 0) ∈ Pᶜ := fun i => hin i _ (hm i) 0 (by simp)
  set X := side i₀ with hXdef
  have hXo : IsOpen X := isOpen_connectedComponentIn_compl_sphere hcol (hmidP i₀)
  have hXs : IsSimplyConnected X :=
    isSimplyConnected_connectedComponentIn_compl_sphere hcol (hmidP i₀)
  have hXP : X ⊆ Pᶜ := connectedComponentIn_subset _ _
  -- the disc bundle over a gap lies on the side of the gap
  have hcyl : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 →
      f (Circle.exp s, w) ∈ side i := fun i s hs w hw =>
    mem_gapSide hf.continuous (hm i) (hin i) hs hw
  -- the gaps and the faces of this side
  let J' := {i : J // side i = X}
  let Uniform : (J' → ℤˣ) → Φ → Prop := fun τ x => ∀ c c' (hc : side (gap c) = X)
    (hc' : side (gap c') = X), face c = x → face c' = x →
      sign c * τ ⟨gap c, hc⟩ = sign c' * τ ⟨gap c', hc'⟩
  let T := {x : Φ // x ∈ D ∧ (∃ c, side (gap c) = X ∧ face c = x) ∧ ∃ τ, Uniform τ x}
  have : Fintype T := Fintype.ofFinite T
  suffices h : ∃ τ : J' → ℤˣ, ∀ t : T, ¬ Uniform τ t.1 by
    obtain ⟨τ, hτ⟩ := h
    refine ⟨fun i => if h : side i = X then τ ⟨i, h⟩ else 1, fun x hx c₀ h₀ h₁ hall => ?_⟩
    have hu : Uniform τ x := fun c c' hc hc' hi hi' => by
      simpa [hc, hc'] using hall c c' hi hi'
    exact hτ ⟨x, hx, ⟨c₀, h₁, h₀⟩, τ, hu⟩ hu
  rcases isEmpty_or_nonempty T with hT | hT
  · exact ⟨1, fun t => isEmptyElim t⟩
  have : Nonempty C := ⟨(Classical.arbitrary T).2.2.1.choose⟩
  -- all corners of such a face lie on this side
  have hcorner : ∀ t : T, ∀ c, face c = t.1 → side (gap c) = X := by
    intro t c hc
    obtain ⟨c₁, hc₁, h₁⟩ := t.2.2.1
    obtain ⟨R, hR, hRF, hRc⟩ := hjoin t.1 t.2.1
    obtain ⟨s, hs, r, hr, hsr⟩ := hRc c hc
    obtain ⟨s₁, hs₁, r₁, hr₁, hsr₁⟩ := hRc c₁ h₁
    have e := hcyl _ s hs _ (norm_mul_circle_lt hr (Circle.exp (ang c s)))
    have e₁ := hcyl _ s₁ hs₁ _ (norm_mul_circle_lt hr₁ (Circle.exp (ang c₁ s₁)))
    rw [← hc₁]
    simp only [side, gapSide] at e e₁ ⊢
    rw [connectedComponentIn_eq e, connectedComponentIn_eq e₁]
    exact connectedComponentIn_eq
      (hR.subset_connectedComponentIn hsr (fun z hz => (hRF hz).2) hsr₁)
  -- the surface of a face
  have hsurf : ∀ t : T, ∃ A O : Set SphereThree, IsPreconnected A ∧ IsOpen O ∧ A = O ∩ Q ∧
      A ⊆ X ∧ A ⊆ Face t.1 ∧ (∀ y ∈ closure A, y ∈ X → y ∉ coreCircle f → y ∈ A) ∧
      ∀ c, face c = t.1 → ∀ s ∈ Ioo (a (gap c)) (b (gap c)), ∀ r ∈ Ioo (0 : ℝ) 1,
        f (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ A := by
    intro t
    obtain ⟨c₁, hc₁, h₁⟩ := t.2.2.1
    obtain ⟨R, hR, hRF, hRc⟩ := hjoin t.1 t.2.1
    obtain ⟨s₁, hs₁, r₁, hr₁, hsr₁⟩ := hRc c₁ h₁
    have hpX : f (Circle.exp s₁, (r₁ : ℂ) * Circle.exp (ang c₁ s₁)) ∈ X :=
      hc₁ ▸ hcyl _ s₁ hs₁ _ (norm_mul_circle_lt hr₁ _)
    obtain ⟨A, O, hpA, hA, hO, hAO, hAX, hAcl, hmax⟩ :=
      exists_component hQcl hXo (hsub _ (hRF hsr₁).1) hpX
    have hAf : A ⊆ Face t.1 := subset_face hQK hclosed hcover hmeet hA
      (fun z hz => ⟨(hAO.subset hz).2, hXP (hAX hz)⟩) hpA (hRF hsr₁).1
    refine ⟨A, O, hA, hO, hAO, hAX, hAf, hAcl, fun c hc s hs r hr => ?_⟩
    obtain ⟨s', hs', r', hr', hsr'⟩ := hRc c hc
    have hcX := hcorner t c hc
    have hRA : R ⊆ A := by
      refine hmax R hR (fun z hz => ⟨hsub _ (hRF hz).1, ?_⟩) hsr₁
      have : z ∈ connectedComponentIn Pᶜ (f (Circle.exp s₁, (r₁ : ℂ) * Circle.exp (ang c₁ s₁))) :=
        hR.subset_connectedComponentIn hsr₁ (fun z hz => (hRF hz).2) hz
      rwa [← connectedComponentIn_eq (show _ ∈ connectedComponentIn Pᶜ _ from hpX)] at this
    -- the strip joins the two points
    let S : Set SphereThree :=
      (fun q : ℝ × ℝ => f (Circle.exp q.1, (q.2 : ℂ) * Circle.exp (ang c q.1))) ''
        (Ioo (a (gap c)) (b (gap c)) ×ˢ Ioo 0 1)
    have hS : IsPreconnected S := by
      refine (isPreconnected_Ioo.prod isPreconnected_Ioo).image _
        (hf.continuous.comp_continuousOn ?_)
      have h1 : ContinuousOn (fun q : ℝ × ℝ => ang c q.1)
          (Ioo (a (gap c)) (b (gap c)) ×ˢ Ioo 0 1) :=
        (hang c).comp continuous_fst.continuousOn fun q hq => hq.1
      exact (Continuous.continuousOn (by fun_prop)).prodMk
        ((Continuous.continuousOn (by fun_prop)).mul
          ((continuous_subtype_val.comp Circle.exp.continuous).comp_continuousOn h1))
    have hSs : S ⊆ Q ∩ X := by
      rintro _ ⟨q, hq, rfl⟩
      exact ⟨hsub _ (hstrip c _ hq.1 _ hq.2), hcX ▸ hcyl _ _ hq.1 _ (norm_mul_circle_lt hq.2 _)⟩
    exact hmax (A ∪ S) (hA.union _ (hRA hsr') ⟨(s', r'), ⟨hs', hr'⟩, rfl⟩ hS)
      (union_subset (fun z hz => ⟨(hAO.subset hz).2, hAX hz⟩) hSs) (Or.inl hpA)
      (Or.inr ⟨(s, r), ⟨hs, hr⟩, rfl⟩)
  choose A O hA hO hAO hAX hAf hAcl hAstrip using hsurf
  have hAdisj : ∀ t t', ∀ z ∈ A t, z ∈ A t' → t = t' := fun t t' z hz hz' => by
    by_contra hne
    exact hXP (hAX t hz) (hmeet (fun e => hne (Subtype.ext e)) ⟨hAf t hz, hAf t' hz'⟩)
  -- the gauges
  let Y := ↥(X \ range fun u : Circle => f (u, 0))
  let U : T → Set Y := fun t => (↑) ⁻¹' (O t ∩ Ω)
  let d : T → Y → ℝ := fun _ y => h y
  have hzero : ∀ t, U t ∩ d t ⁻¹' {0} = (↑) ⁻¹' A t := fun t => by
    ext y
    simp only [U, d, hAO t, hQ, mem_inter_iff, mem_preimage]
    tauto
  have hU : ∀ t, IsOpen (U t) := fun t =>
    ((hO t).inter hΩ).preimage continuous_subtype_val
  have hd : ∀ t, ContinuousOn (d t) (U t) := fun t =>
    hh.comp continuous_subtype_val.continuousOn fun y hy => hy.2
  have hcl : IsClosed (⋃ t, U t ∩ d t ⁻¹' {0}) := by
    refine isClosed_iUnion_of_finite fun t => ?_
    rw [hzero t]
    refine isClosed_of_closure_subset fun y hy => ?_
    exact hAcl t y ((continuous_subtype_val.closure_preimage_subset (A t)) hy) y.2.1 y.2.2
  have hsep : ∀ t t', ∀ y ∈ U t, y ∈ U t' → d t' y = 0 → t = t' := fun t t' y hy hy' h0 => by
    have h' : (y : SphereThree) ∈ A t' := (hzero t').subset ⟨hy', h0⟩
    exact hAdisj t t' y (hAO t ▸ ⟨hy.1, (hAO t' ▸ h').2⟩) h'
  have hS : ∀ t, IsPreconnected (U t ∩ d t ⁻¹' {0}) := fun t => by
    rw [hzero t, ← IsInducing.subtypeVal.isPreconnected_image, image_preimage_eq_of_subset]
    · exact hA t
    · rw [Subtype.range_coe]
      exact fun z hz => ⟨hAX t hz, disjoint_left.1 hQK (hAO t ▸ hz).2⟩
  -- the meridians of the gaps
  have hhalf : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  let γ : J' → C(ℝ, Y) := fun i =>
    ⟨fun θ => ⟨f (Circle.exp (m i.1), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ),
      i.2.subset (hcyl i.1 _ (hm i.1) _ (norm_mul_circle_lt hhalf _)), by
      rintro ⟨w, hw⟩
      have := congrArg Prod.snd (hf.injective hw)
      exact mul_ne_zero (by norm_num) (Circle.coe_ne_zero _) this.symm⟩,
      (hf.continuous.comp (by fun_prop)).subtype_mk _⟩
  let r : T → J' → ℤ := fun t i =>
    ∑ c ∈ Finset.univ.filter (fun c => gap c = i.1 ∧ face c = t.1), (sign c : ℤ)
  have hmer : ∀ i, (LocalGauges.crossingGauges hU hd hcl hsep).monodromy (γ i) =
      Multiplicative.ofAdd fun t => r t i := by
    intro i
    obtain ⟨θ₀, φ, hφ, hφI, hφE⟩ := exists_angles ((Finset.univ.filter fun c => gap c = i.1).image
      fun c => Circle.exp (ang c (m i.1)))
    have hmemM : ∀ c, gap c = i.1 → Circle.exp (ang c (m i.1)) ∈
        (Finset.univ.filter fun c => gap c = i.1).image fun c => Circle.exp (ang c (m i.1)) :=
      fun c hc => Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩)
    let κ : C → ℝ := fun c => φ (Circle.exp (ang c (m i.1)))
    let M : Finset C := Finset.univ.filter fun c => gap c = i.1 ∧ ∃ t : T, face c = t.1
    have hM : ∀ c ∈ M, gap c = i.1 ∧ ∃ t : T, face c = t.1 := fun c hc =>
      (Finset.mem_filter.1 hc).2
    have hκ : InjOn κ M := fun c hc c' hc' e => hinj c c' ((hM c hc).1.trans (hM c' hc').1.symm)
      (by rw [(hM c hc).1, (hM c' hc').1, ← hφ (Circle.exp (ang c (m i.1))),
        ← hφ (Circle.exp (ang c' (m i.1)))]; exact congrArg Circle.exp e)
    let inv : ℝ → C := fun θ => Function.invFunOn κ (M : Set C) θ
    have hinv : ∀ c ∈ M, inv (κ c) = c := fun c hc => hκ.leftInvOn_invFunOn hc
    let F : ℝ → T := fun θ =>
      if h : ∃ t : T, face (inv θ) = t.1 then h.choose else Classical.arbitrary T
    have hF : ∀ c ∈ M, face c = (F (κ c)).1 := fun c hc => by
      have h : ∃ t : T, face (inv (κ c)) = t.1 := by rw [hinv c hc]; exact (hM c hc).2
      simp only [F, dif_pos h]
      conv_lhs => rw [← hinv c hc]
      exact h.choose_spec
    have hper : Function.Periodic (γ i) (2 * π) := fun θ => Subtype.ext (by
      simp [γ, Circle.exp_add, -Circle.coe_exp])
    have hev : ∀ c ∈ M, ∀ᶠ θ in 𝓝 (κ c), γ i θ ∈ U (F (κ c)) ∧
        (0 < h (γ i θ) ↔ 0 < ((sign c : ℤ) : ℝ) * (θ - κ c)) ∧
        (h (γ i θ) = 0 → θ = κ c) := by
      intro c hc
      have hci := (hM c hc).1
      have hon := hsign c (κ c) (by rw [hci]; exact hφ _)
      rw [hci] at hon
      have hmemA : (γ i (κ c) : SphereThree) ∈ A (F (κ c)) := by
        have := hAstrip _ c (hF c hc) _ (hm (gap c)) _ hhalf
        rw [hci] at this
        simpa [γ, κ, hφ, -Circle.coe_exp] using this
      have hmemO : ∀ᶠ θ in 𝓝 (κ c), (γ i θ : SphereThree) ∈ O (F (κ c)) :=
        (continuous_subtype_val.comp (γ i).continuous).continuousAt.eventually_mem
          ((hO _).mem_nhds (hAO _ ▸ hmemA).1)
      -- near a crossing there is no other
      have hsolo : ∀ᶠ θ in 𝓝 (κ c),
          (∃ c', gap c' = i.1 ∧ Circle.exp (ang c' (m i.1)) = Circle.exp θ) → θ = κ c := by
        obtain ⟨E, hE, hEe⟩ := isLocalHomeomorph_circleExp (κ c)
        let M' := ((Finset.univ.filter fun c => gap c = i.1).image
          fun c => Circle.exp (ang c (m i.1))).erase (Circle.exp (κ c))
        filter_upwards [E.open_source.mem_nhds hE, Circle.exp.continuous.continuousAt.eventually_mem
          ((M'.finite_toSet.isClosed.isOpen_compl).mem_nhds
            (show Circle.exp (κ c) ∉ (M' : Set Circle) by simp [M']))] with θ hθ hθ' hm'
        refine E.injOn hθ hE (hEe ▸ ?_)
        obtain ⟨c', hc', he⟩ := hm'
        by_contra hne
        exact hθ' (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hne, he ▸ hmemM c' hc'⟩))
      filter_upwards [hon, hmemO, hsolo] with θ hθ hθO hθs
      refine ⟨⟨hθO, hθ.1⟩, hθ.2, fun h0 => hθs (honly i.1 θ ?_)⟩
      rw [hQ]
      exact ⟨hθ.1, h0⟩
    have hsum := LocalGauges.monodromy_crossingGauges hU hd hcl hsep (γ i) hper
      (θ₀ := θ₀) (C := M.image κ)
      (Finset.forall_mem_image.2 fun c hc => hφI _ (hmemM c (hM c hc).1))
      F (fun θ => sign (inv θ))
      (Finset.forall_mem_image.2 fun c hc => (hev c hc).self_of_nhds.1)
      (Finset.forall_mem_image.2 fun c hc => by
        filter_upwards [(hev c hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with θ hθ (hlt : θ < κ c)
        rw [hinv c hc]
        have hne : h (γ i θ) ≠ 0 := fun h => hlt.ne (hθ.2.2 h)
        rcases Int.units_eq_one_or (sign c) with e | e <;> simp [e, d] at hθ ⊢
        · exact lt_of_le_of_ne (not_lt.1 fun h' => (hθ.2.1.1 h').not_ge hlt.le) hne
        · exact hθ.2.1.2 hlt)
      (Finset.forall_mem_image.2 fun c hc => by
        filter_upwards [(hev c hc).filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
          with θ hθ (hgt : κ c < θ)
        rw [hinv c hc]
        have hne : h (γ i θ) ≠ 0 := fun h => hgt.ne' (hθ.2.2 h)
        rcases Int.units_eq_one_or (sign c) with e | e <;> simp [e, d] at hθ ⊢
        · exact hθ.2.1.2 hgt
        · exact lt_of_le_of_ne (not_lt.1 fun h' => (hθ.2.1.1 h').not_ge hgt.le) hne)
      fun θ hθ hθC hmem => by
        obtain ⟨t, ht⟩ := mem_iUnion.1 hmem
        have hzA : (γ i θ : SphereThree) ∈ A t := (hzero t).subset ht
        obtain ⟨c, hc, he⟩ := honly i.1 θ (hAO t ▸ hzA).2
        have hκc : κ c = θ := by
          have := hφE θ hθ (he ▸ hmemM c hc)
          simpa only [κ, he] using this
        have hface : (γ i θ : SphereThree) ∈ Face (face c) := by
          have := hstrip c _ (hm (gap c)) _ hhalf
          rw [hc] at this
          simpa only [γ, ContinuousMap.coe_mk, he] using this
        have hct : face c = t.1 := by
          by_contra hne
          exact hXP (hAX t hzA) (hmeet hne ⟨hface, hAf t hzA⟩)
        exact hθC (Finset.mem_image.2 ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc, t, hct⟩, hκc⟩)
    rw [hsum, Finset.sum_image hκ]
    refine congrArg Multiplicative.ofAdd (funext fun t => ?_)
    rw [Finset.sum_apply]
    have hterm : ∀ c ∈ M, (Pi.single (F (κ c)) (sign (inv (κ c)) : ℤ) : T → ℤ) t =
        if face c = t.1 then (sign c : ℤ) else 0 := fun c hc => by
      rw [Pi.single_apply, hinv c hc, hF c hc]
      exact if_congr ⟨fun h => h ▸ rfl, fun h => Subtype.ext h.symm⟩ rfl rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, Finset.filter_filter]
    exact Finset.sum_congr (Finset.filter_congr fun c _ =>
      ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, t, h.2⟩, h.2⟩⟩) fun _ _ => rfl
  -- the rows of uniform faces have no cancellation
  have hval : ∀ (t : T) (τ : J' → ℤˣ), Uniform τ t.1 → ∃ k : ℤˣ, ∀ i : J',
      (τ i : ℤ) * r t i = (k : ℤ) *
          (Finset.univ.filter fun c => gap c = i.1 ∧ face c = t.1).card ∧
        |r t i| = (Finset.univ.filter fun c => gap c = i.1 ∧ face c = t.1).card := by
    intro t τ hτ
    obtain ⟨c₁, hc₁, h₁⟩ := t.2.2.1
    refine ⟨sign c₁ * τ ⟨gap c₁, hc₁⟩, fun i =>
      sign_mul_sum _ sign (τ i) _ fun c hc => ?_⟩
    obtain ⟨-, hci, hct⟩ := Finset.mem_filter.1 hc
    have hi : (⟨gap c, hci ▸ i.2⟩ : J') = i := Subtype.ext hci
    have := hτ c c₁ (hci ▸ i.2) hc₁ hct h₁
    rwa [hi] at this
  have hrow : ∀ t : T, 2 ≤ ∑ i, |r t i| := fun t => by
    obtain ⟨τ, hτ⟩ := t.2.2.2
    obtain ⟨k, hk⟩ := hval t τ hτ
    rw [Finset.sum_congr rfl fun i _ => (hk i).2, ← Nat.cast_sum]
    refine le_trans (mod_cast htwo t.1 t.2.1) (Nat.cast_le.2 (le_of_eq ?_))
    rw [← Finset.card_sigma]
    refine Finset.card_bij (fun c hc => ⟨⟨gap c, hcorner t c (Finset.mem_filter.1 hc).2⟩, c⟩)
      (fun c hc => ?_) (fun c _ c' _ h => congrArg Sigma.snd h) ?_
    · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_filter]
      exact (Finset.mem_filter.1 hc).2
    · rintro ⟨i, c⟩ h
      obtain ⟨-, h⟩ := Finset.mem_sigma.1 h
      obtain ⟨-, hi, ht⟩ := Finset.mem_filter.1 h
      exact ⟨c, Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩,
        Sigma.ext (Subtype.ext hi) HEq.rfl⟩
  have : LocallyPathConnectedSpace SphereThree :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have key := not_allTypes_of_knot_arcs hf hXo hXs
    (fun i : J' => a i.1) (fun i => b i.1) (fun i => (hm _).1.trans (hm _).2) (fun i => hlen _)
    (fun i k hik => hdisj fun e => hik (Subtype.ext e))
    (fun i s hs w hw => i.2 ▸ hcyl i.1 s hs w hw)
    (fun u hu => by
      obtain ⟨i, s, hs, rfl⟩ := hgaps u (hXP hu)
      exact ⟨⟨i, (connectedComponentIn_eq (hcyl i s hs 0 (by simp))).trans
        (connectedComponentIn_eq hu).symm⟩, s, hs, rfl⟩)
    hU hd hcl hsep hS (fun i => m i.1) (fun i => hm _) (fun _ => 1 / 2)
    (fun _ => hhalf) γ (fun i θ => rfl) (fun i => by convert hmer i) hrow
  obtain ⟨τ, hτ⟩ := not_forall.1 key
  refine ⟨τ, fun t ht => hτ ?_⟩
  obtain ⟨k, hk⟩ := hval t τ ht
  refine ⟨t, ?_⟩
  rcases Int.units_eq_one_or k with e | e
  · exact Or.inl fun i => by rw [(hk i).1, e]; simp
  · exact Or.inr fun i => by rw [(hk i).1, e]; simp

include hcol in
open Classical in
/-- **Some type is uniform on no face.** If the faces of the surface meet only in the sphere, each
corner is a strip over a gap crossed once with its sign by the meridian over the chosen point, and
the corners of each face in `D`, at least two, are joined in it off the sphere, then some type of
the gaps has a constant product with the signs of the corners of no face in `D`. -/
theorem not_forall_uniform_tube_face (hf : IsOpenEmbedding f) (hΩ : IsOpen Ω)
    (hQK : Disjoint Q (coreCircle f)) (hh : ContinuousOn h Ω) (hQ : Q = Ω ∩ h ⁻¹' {0})
    (hQcl : IsClosed (Q ∪ coreCircle f)) (hm : ∀ i, m i ∈ Ioo (a i) (b i))
    (hlen : ∀ i, b i ≤ a i + 2 * π)
    (hdisj : Pairwise fun i k =>
      Disjoint (Circle.exp '' Ioo (a i) (b i)) (Circle.exp '' Ioo (a k) (b k)))
    (hin : ∀ i, ∀ s ∈ Ioo (a i) (b i), ∀ w : ℂ, ‖w‖ < 1 →
      f (Circle.exp s, w) ∉ range fun u => col (u, 0))
    (hgaps : ∀ u, f (u, 0) ∉ range (fun u => col (u, 0)) →
      ∃ i, u ∈ Circle.exp '' Ioo (a i) (b i))
    (hsub : ∀ x, Face x ⊆ Q) (hclosed : ∀ x, IsClosed (Face x ∪ coreCircle f))
    (hcover : Q ⊆ ⋃ x, Face x)
    (hmeet : Pairwise fun x y => Face x ∩ Face y ⊆ range fun u => col (u, 0))
    (hang : ∀ c, ContinuousOn (ang c) (Ioo (a (gap c)) (b (gap c))))
    (hstrip : ∀ c, ∀ s ∈ Ioo (a (gap c)) (b (gap c)), ∀ r ∈ Ioo (0 : ℝ) 1,
      f (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ Face (face c))
    (hinj : ∀ c c', gap c = gap c' →
      Circle.exp (ang c (m (gap c))) = Circle.exp (ang c' (m (gap c'))) → c = c')
    (honly : ∀ i θ, f (Circle.exp (m i), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) ∈ Q →
      ∃ c, gap c = i ∧ Circle.exp (ang c (m i)) = Circle.exp θ)
    (hsign : ∀ c θ₀, Circle.exp θ₀ = Circle.exp (ang c (m (gap c))) → ∀ᶠ θ in 𝓝 θ₀,
      f (Circle.exp (m (gap c)), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ) ∈ Ω ∧
        (0 < h (f (Circle.exp (m (gap c)), ((1 / 2 : ℝ) : ℂ) * Circle.exp θ)) ↔
          0 < ((sign c : ℤ) : ℝ) * (θ - θ₀)))
    (D : Set Φ)
    (hjoin : ∀ x ∈ D, ∃ R, IsPreconnected R ∧ R ⊆ Face x \ (range fun u => col (u, 0)) ∧
      ∀ c, face c = x → ∃ s ∈ Ioo (a (gap c)) (b (gap c)), ∃ r ∈ Ioo (0 : ℝ) 1,
        f (Circle.exp s, (r : ℂ) * Circle.exp (ang c s)) ∈ R)
    (htwo : ∀ x ∈ D, 2 ≤ ((Finset.univ : Finset C).filter fun c => face c = x).card) :
    ¬ ∀ τ : J → ℤˣ, ∃ x ∈ D,
      ∀ c c', face c = x → face c' = x → sign c * τ (gap c) = sign c' * τ (gap c') := by
  intro hall
  set P : Set SphereThree := range fun u => col (u, 0)
  choose τ hτ using exists_type_side hcol a b m Face gap ang sign face hf hΩ hQK hh hQ hQcl hm
    hlen hdisj hin hgaps hsub hclosed hcover hmeet hang hstrip hinj honly hsign D hjoin htwo
  -- one gap stands for each side
  let side : J → Set SphereThree := gapSide f P m
  let rep : J → J := fun i => Classical.epsilon (α := J) (h := ⟨i⟩) fun k => side k = side i
  have hrep : ∀ i, side (rep i) = side i := fun i =>
    Classical.epsilon_spec (p := fun k => side k = side i) ⟨i, rfl⟩
  obtain ⟨x, hx, hu⟩ := hall fun i => τ (rep i) i
  obtain ⟨c₀, h₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le two_pos (htwo x hx))
  have h₀' := (Finset.mem_filter.1 h₀).2
  obtain ⟨R, hR, hRF, hRc⟩ := hjoin x hx
  obtain ⟨s₀, hs₀, r₀, hr₀, hsr₀⟩ := hRc c₀ h₀'
  -- the corners have the side of the first, so the same gap stands for them
  have hsame : ∀ c, face c = x → rep (gap c) = rep (gap c₀) := fun c hc => by
    obtain ⟨s, hs, r, hr, hsr⟩ := hRc c hc
    have e := mem_gapSide hf.continuous (hm _) (hin _) hs
      (norm_mul_circle_lt hr (Circle.exp (ang c s)))
    have e₀ := mem_gapSide hf.continuous (hm _) (hin _) hs₀
      (norm_mul_circle_lt hr₀ (Circle.exp (ang c₀ s₀)))
    have h : side (gap c) = side (gap c₀) := by
      simp only [side, gapSide] at e e₀ ⊢
      rw [connectedComponentIn_eq e, connectedComponentIn_eq e₀]
      exact connectedComponentIn_eq
        (hR.subset_connectedComponentIn hsr (fun z hz => (hRF hz).2) hsr₀)
    simp only [rep, h]
  refine hτ (rep (gap c₀)) x hx c₀ h₀' (hrep (gap c₀)).symm fun c c' hc hc' => ?_
  simpa [hsame c hc, hsame c' hc'] using hu c c' hc hc'

end Canon
