import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.Model
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Topology.TietzeExtension

/-!
# Models of glued exteriors

If the exterior of a tube is split into the exteriors of two others, glued along meridional half
tori, then models of the two parts give a model of the whole: the product pieces combine along the
vertical diameter of the disc and every collapse is extended over the other part through an arc of
the first circle factor and the meridian angle.

## Main results

* `Canon.CompositeExterior.Model.nonempty_glue`
-/

noncomputable section

open Function Set Topology Metric Real

namespace Canon.CompositeExterior

/-- The reflection `z ↦ -conj z` of the circle. -/
def mirror (z : Circle) : Circle :=
  ⟨-starRingEnd ℂ (z : ℂ), mem_sphere_zero_iff_norm.2 (by simp [Circle.norm_coe])⟩

@[simp] theorem coe_mirror (z : Circle) : (mirror z : ℂ) = -starRingEnd ℂ (z : ℂ) := rfl

theorem exp_arcsin_im (z : Circle) (hz : 0 ≤ (z : ℂ).re) :
    Circle.exp (arcsin (z : ℂ).im) = z := by
  have h := Complex.normSq_apply (z : ℂ)
  rw [Circle.normSq_coe] at h
  have h1 : |(z : ℂ).im| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  refine Circle.ext (Complex.ext ?_ ?_)
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, cos_arcsin,
      show 1 - (z : ℂ).im ^ 2 = (z : ℂ).re ^ 2 by nlinarith, sqrt_sq hz]
  · rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_arcsin (abs_le.1 h1).1 (abs_le.1 h1).2]

theorem exp_pi_sub_arcsin_im (z : Circle) (hz : (z : ℂ).re ≤ 0) :
    Circle.exp (π - arcsin (z : ℂ).im) = z := by
  have h := exp_arcsin_im (mirror z) (by simpa using hz)
  rw [show (mirror z : ℂ).im = (z : ℂ).im by simp] at h
  refine Circle.ext ?_
  rw [Circle.coe_exp]
  have h' := congrArg (fun u : Circle => (u : ℂ)) h
  simp only [Circle.coe_exp, coe_mirror] at h'
  push_cast
  rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, h']
  have hz0 : starRingEnd ℂ (z : ℂ) ≠ 0 := (map_ne_zero _).2 (Circle.coe_ne_zero z)
  rw [neg_div_neg_eq, div_eq_iff hz0, Complex.mul_conj, Circle.normSq_coe, Complex.ofReal_one]

namespace Model

variable {τ τ₁ τ₂ : SolidTorus → SphereThree} {hτ : IsTube τ} {hτ₁ : IsTube τ₁}
  {hτ₂ : IsTube τ₂} {ι κ : Type} {σ : ι → SolidTorus → SphereThree}
  {ρ : κ → SolidTorus → SphereThree} {hσ : ∀ i, IsTube (σ i)} {hρ : ∀ j, IsTube (ρ j)}

/-- A collapse on a copy in one part of a split exterior extends over the other part, collapsing
it on the boundary torus through an angle `θ` and the meridian angle. -/
theorem exists_collapse (𝔐 : Model hτ₁ σ hσ) (hτ₂ : IsTube τ₂)
    (i₁ : C(knotExterior τ₁, knotExterior τ))
    (i₂ : C(knotExterior τ₂, knotExterior τ)) (hi₁ : Injective i₁) (hi₂ : Injective i₂)
    (hcover : range i₁ ∪ range i₂ = univ) (θ : C(knotExterior τ₂, ℝ))
    (ψ : C(knotExterior τ₂, Circle))
    (hseam : ∀ x y, i₁ x = i₂ y → x = hτ₁.exteriorTorusMap (Circle.exp (θ y), ψ y)) (i : ι) :
    ∃ R : C(knotExterior τ, ↥(tubeCore (σ i))ᶜ), (∀ x, R (i₁ x) = 𝔐.retract i x) ∧
      ∀ y, R (i₂ y) = 𝔐.retract i (hτ₁.exteriorTorusMap (Circle.exp (θ y), ψ y)) := by
  have := hτ₁.compactSpace_knotExterior
  have := hτ₂.compactSpace_knotExterior
  let both : C(knotExterior τ₁ ⊕ knotExterior τ₂, knotExterior τ) :=
    ⟨Sum.elim i₁ i₂, by fun_prop⟩
  have hboth : IsQuotientMap both := both.continuous.isClosedMap.isQuotientMap both.continuous
    fun x => (hcover.symm ▸ mem_univ x : x ∈ range i₁ ∪ range i₂).elim
      (fun ⟨p, h⟩ => ⟨.inl p, h⟩) fun ⟨y, h⟩ => ⟨.inr y, h⟩
  let f : C(knotExterior τ₁ ⊕ knotExterior τ₂, ↥(tubeCore (σ i))ᶜ) :=
    ⟨Sum.elim (𝔐.retract i) fun y =>
      𝔐.retract i (hτ₁.exteriorTorusMap (Circle.exp (θ y), ψ y)), by fun_prop⟩
  have hfac : Function.FactorsThrough f both := by
    rintro (x | y) (x' | y') h
    · exact congrArg (𝔐.retract i) (hi₁ h)
    · exact congrArg (𝔐.retract i) (hseam x y' h)
    · exact congrArg (𝔐.retract i) (hseam x' y h.symm).symm
    · exact congrArg (fun y => 𝔐.retract i (hτ₁.exteriorTorusMap (Circle.exp (θ y), ψ y))) (hi₂ h)
  exact ⟨hboth.lift f hfac, fun x => DFunLike.congr_fun (hboth.lift_comp f hfac) (.inl x),
    fun y => DFunLike.congr_fun (hboth.lift_comp f hfac) (.inr y)⟩

/-- An extension of the height on the boundary torus. -/
theorem exists_height (hτ : IsTube τ) :
    ∃ t : C(knotExterior τ, ℝ), ∀ p : Torus, t (hτ.exteriorTorusMap p) = (p.1 : ℂ).im := by
  have := hτ.compactSpace_knotExterior
  obtain ⟨t, ht⟩ := ContinuousMap.exists_extension'
    (hτ.exteriorTorusMap.continuous.isClosedEmbedding hτ.injective_exteriorTorusMap)
    (⟨fun p : Torus => (p.1 : ℂ).im, by fun_prop⟩ : C(Torus, ℝ))
  exact ⟨t, fun p => congrFun ht p⟩

/-- Models of the two parts of a split exterior give a model of the whole. -/
theorem nonempty_glue [Finite ι] [Finite κ] (𝔐 : Model hτ₁ σ hσ) (𝔑 : Model hτ₂ ρ hρ)
    (i₁ : C(knotExterior τ₁, knotExterior τ)) (i₂ : C(knotExterior τ₂, knotExterior τ))
    (hi₁ : Injective i₁) (hi₂ : Injective i₂) (hcover : range i₁ ∪ range i₂ = univ)
    (hinter : ∀ x y, i₁ x = i₂ y ↔ ∃ z w : Circle, 0 ≤ (z : ℂ).re ∧
      x = hτ₁.exteriorTorusMap (z, w) ∧ y = hτ₂.exteriorTorusMap (mirror z, w))
    (hleft : ∀ z w : Circle, (z : ℂ).re ≤ 0 →
      i₁ (hτ₁.exteriorTorusMap (z, w)) = hτ.exteriorTorusMap (z, w))
    (hright : ∀ z w : Circle, 0 ≤ (z : ℂ).re →
      i₂ (hτ₂.exteriorTorusMap (z, w)) = hτ.exteriorTorusMap (z, w)) :
    Nonempty (Model hτ (Sum.elim σ ρ) (Sum.rec hσ hρ)) := by
  have := hτ₁.compactSpace_knotExterior
  have := hτ₂.compactSpace_knotExterior
  let P := 𝔐.pattern
  let Q := 𝔑.pattern
  have := isCompact_iff_compactSpace.1 P.isCompact_domain
  have := isCompact_iff_compactSpace.1 Q.isCompact_domain
  -- a copy meets the boundary torus of its part nowhere
  have hP : ∀ i x z w, 𝔐.piece i x ≠ hτ₁.exteriorTorusMap (z, w) := fun i x z w h => by
    rw [← 𝔐.fibre_coe] at h
    obtain ⟨u, hu⟩ := 𝔐.mem_circle_of_fibre_eq _ i x h.symm
    exact P.circle_notMem_sphere i u (hu ▸ z.2)
  have hQ : ∀ j x z w, 𝔑.piece j x ≠ hτ₂.exteriorTorusMap (z, w) := fun j x z w h => by
    rw [← 𝔑.fibre_coe] at h
    obtain ⟨u, hu⟩ := 𝔑.mem_circle_of_fibre_eq _ j x h.symm
    exact Q.circle_notMem_sphere j u (hu ▸ z.2)
  -- the product piece
  let sq : C((↥P.domain × Circle) ⊕ (↥Q.domain × Circle), ↥(P.sum Q).domain × Circle) :=
    ⟨Sum.elim
      (fun p => (⟨toLeftHalf p.1, (P.sum_domain Q).symm ▸ Or.inl (mem_image_of_mem _ p.1.2)⟩, p.2))
      (fun q => (⟨toRightHalf q.1, (P.sum_domain Q).symm ▸ Or.inr (mem_image_of_mem _ q.1.2)⟩,
        q.2)),
      continuous_sum_dom.2
        ⟨((toLeftHalf.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          _).prodMk continuous_snd,
        ((toRightHalf.continuous.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
          _).prodMk continuous_snd⟩⟩
  let f : C((↥P.domain × Circle) ⊕ (↥Q.domain × Circle), knotExterior τ) :=
    ⟨Sum.elim (i₁ ∘ 𝔐.fibre) (i₂ ∘ 𝔑.fibre), by fun_prop⟩
  have hcrossf : ∀ p q, sq (.inl p) = sq (.inr q) → f (.inl p) = f (.inr q) := fun p q h => by
    have h1 : toLeftHalf p.1 = toRightHalf q.1 := congrArg (fun r => (r.1 : ℂ)) h
    have h2 : p.2 = q.2 := congrArg Prod.snd h
    obtain ⟨ha, hre, -, hb⟩ :=
      eq_of_toLeftHalf_eq_toRightHalf (P.domain_subset p.1.2) (Q.domain_subset q.1.2) h1
    let z : Circle := ⟨p.1, ha⟩
    show i₁ (𝔐.fibre p) = i₂ (𝔑.fibre q)
    rw [hinter]
    exact ⟨z, p.2, hre, 𝔐.fibre_coe z p.2,
      (congrArg 𝔑.fibre (Prod.ext (Subtype.ext hb) h2.symm)).trans (𝔑.fibre_coe (mirror z) p.2)⟩
  have hcrossg : ∀ p q, f (.inl p) = f (.inr q) → sq (.inl p) = sq (.inr q) := fun p q h => by
    obtain ⟨z, w, hre, hp, hq⟩ := (hinter _ _).1 h
    rw [← 𝔐.fibre_coe] at hp
    rw [← 𝔑.fibre_coe] at hq
    obtain rfl := 𝔐.fibre_injective hp
    obtain rfl := 𝔑.fibre_injective hq
    refine Prod.ext (Subtype.ext ?_) rfl
    show toLeftHalf z = toRightHalf (mirror z)
    rw [(toLeftHalf_of_mem_sphere z.2).2 hre,
      (toRightHalf_of_mem_sphere (mirror z).2).2 (by simpa using hre)]
    simp
  have hsq : IsQuotientMap sq := sq.continuous.isClosedMap.isQuotientMap sq.continuous
    fun r => by
      obtain ⟨⟨z, hz⟩, w⟩ := r
      rcases (P.sum_domain Q ▸ hz : z ∈ toLeftHalf '' P.domain ∪ toRightHalf '' Q.domain) with
        ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · exact ⟨.inl (⟨a, ha⟩, w), rfl⟩
      · exact ⟨.inr (⟨a, ha⟩, w), rfl⟩
  have hfac : Function.FactorsThrough f sq := by
    rintro (p | p) (q | q) h
    · exact congrArg (i₁ ∘ 𝔐.fibre) (Prod.ext (Subtype.ext (toLeftHalf.injective
        (congrArg (fun r => (r.1 : ℂ)) h))) (congrArg Prod.snd h :))
    · exact hcrossf p q h
    · exact (hcrossf q p h.symm).symm
    · exact congrArg (i₂ ∘ 𝔑.fibre) (Prod.ext (Subtype.ext (toRightHalf.injective
        (congrArg (fun r => (r.1 : ℂ)) h))) (congrArg Prod.snd h :))
  let fib := hsq.lift f hfac
  have hfib : ∀ s, fib (sq s) = f s := fun s => DFunLike.congr_fun (hsq.lift_comp f hfac) s
  have hfib_inj : Injective fib := fun r r' h => by
    obtain ⟨s, rfl⟩ := hsq.surjective r
    obtain ⟨s', rfl⟩ := hsq.surjective r'
    rw [hfib, hfib] at h
    rcases s with p | p <;> rcases s' with q | q
    · rw [𝔐.fibre_injective (hi₁ h)]
    · exact hcrossg p q h
    · exact (hcrossg q p h.symm).symm
    · rw [𝔑.fibre_injective (hi₂ h)]
  have hfib_coe : ∀ z w : Circle,
      fib (⟨z, (P.sum Q).coe_mem_domain z⟩, w) = hτ.exteriorTorusMap (z, w) := fun z w => by
    rcases le_total (z : ℂ).re 0 with hz | hz
    · rw [← hleft z w hz, ← 𝔐.fibre_coe]
      have e : ((⟨z, (P.sum Q).coe_mem_domain z⟩, w) : ↥(P.sum Q).domain × Circle) =
          sq (.inl (⟨z, P.coe_mem_domain z⟩, w)) :=
        Prod.ext (Subtype.ext ((toLeftHalf_of_mem_sphere z.2).1 hz).symm) rfl
      exact (congrArg fib e).trans (hfib _)
    · rw [← hright z w hz, ← 𝔑.fibre_coe]
      have e : ((⟨z, (P.sum Q).coe_mem_domain z⟩, w) : ↥(P.sum Q).domain × Circle) =
          sq (.inr (⟨z, Q.coe_mem_domain z⟩, w)) :=
        Prod.ext (Subtype.ext ((toRightHalf_of_mem_sphere z.2).1 hz).symm) rfl
      exact (congrArg fib e).trans (hfib _)
  have hfib_inl : ∀ i z w, fib (⟨(P.sum Q).circle (.inl i) z,
      (P.sum Q).circle_mem_domain _ z⟩, w) =
      i₁ (𝔐.fibre (⟨P.circle i z, P.circle_mem_domain i z⟩, w)) := fun i z w =>
    hfib (.inl (⟨P.circle i z, P.circle_mem_domain i z⟩, w))
  have hfib_inr : ∀ j z w, fib (⟨(P.sum Q).circle (.inr j) z,
      (P.sum Q).circle_mem_domain _ z⟩, w) =
      i₂ (𝔑.fibre (⟨Q.circle j z, Q.circle_mem_domain j z⟩, w)) := fun j z w =>
    hfib (.inr (⟨Q.circle j z, Q.circle_mem_domain j z⟩, w))
  -- the angle
  let both : C(knotExterior τ₁ ⊕ knotExterior τ₂, knotExterior τ) :=
    ⟨Sum.elim i₁ i₂, by fun_prop⟩
  have hboth : IsQuotientMap both := both.continuous.isClosedMap.isQuotientMap both.continuous
    fun x => (hcover.symm ▸ mem_univ x : x ∈ range i₁ ∪ range i₂).elim
      (fun ⟨p, h⟩ => ⟨.inl p, h⟩) fun ⟨y, h⟩ => ⟨.inr y, h⟩
  let ang : C(knotExterior τ₁ ⊕ knotExterior τ₂, Circle) :=
    ⟨Sum.elim 𝔐.angle 𝔑.angle, by fun_prop⟩
  have hangfac : Function.FactorsThrough ang both := by
    have key : ∀ x y, i₁ x = i₂ y → 𝔐.angle x = 𝔑.angle y := fun x y h => by
      obtain ⟨z, w, -, rfl, rfl⟩ := (hinter x y).1 h
      rw [𝔐.angle_exteriorTorusMap, 𝔑.angle_exteriorTorusMap]
    rintro (x | y) (x' | y') h
    · exact congrArg 𝔐.angle (hi₁ h)
    · exact key x y' h
    · exact (key x' y h.symm).symm
    · exact congrArg 𝔑.angle (hi₂ h)
  -- the collapses
  obtain ⟨t₁, ht₁⟩ := exists_height hτ₁
  obtain ⟨t₂, ht₂⟩ := exists_height hτ₂
  let θ₂ : C(knotExterior τ₂, ℝ) := ⟨fun y => arcsin (t₂ y), by fun_prop⟩
  let θ₁ : C(knotExterior τ₁, ℝ) := ⟨fun x => π - arcsin (t₁ x), by fun_prop⟩
  choose R₁ hR₁ hR₁' using 𝔐.exists_collapse hτ₂ i₁ i₂ hi₁ hi₂ hcover θ₂ 𝔑.angle fun x y h => by
    obtain ⟨z, w, hz, rfl, rfl⟩ := (hinter x y).1 h
    rw [𝔑.angle_exteriorTorusMap]
    refine congrArg hτ₁.exteriorTorusMap (Prod.ext ?_ rfl)
    show z = Circle.exp (arcsin (t₂ _))
    rw [ht₂, show ((mirror z : Circle) : ℂ).im = (z : ℂ).im by simp, exp_arcsin_im z hz]
  choose R₂ hR₂ hR₂' using 𝔑.exists_collapse hτ₁ i₂ i₁ hi₂ hi₁ (union_comm _ _ ▸ hcover) θ₁ 𝔐.angle
    fun y x h => by
    obtain ⟨z, w, hz, rfl, rfl⟩ := (hinter x y).1 h.symm
    rw [𝔐.angle_exteriorTorusMap]
    refine congrArg hτ₂.exteriorTorusMap (Prod.ext ?_ rfl)
    show mirror z = Circle.exp (π - arcsin (t₁ _))
    rw [ht₁, show (z : ℂ).im = ((mirror z : Circle) : ℂ).im by simp,
      exp_pi_sub_arcsin_im (mirror z) (by simpa using hz)]
  have hR₁T : ∀ i p, R₁ i (hτ.exteriorTorusMap p) =
      𝔐.retract i (hτ₁.exteriorTorusMap p) := fun i p => by
    rcases le_total (p.1 : ℂ).re 0 with hz | hz
    · rw [← hleft p.1 p.2 hz, hR₁]
    · rw [← hright p.1 p.2 hz, hR₁', 𝔑.angle_exteriorTorusMap]
      refine congrArg _ (congrArg _ (Prod.ext ?_ rfl))
      show Circle.exp (arcsin (t₂ _)) = p.1
      rw [ht₂, exp_arcsin_im p.1 hz]
  have hR₂T : ∀ j p, R₂ j (hτ.exteriorTorusMap p) =
      𝔑.retract j (hτ₂.exteriorTorusMap p) := fun j p => by
    rcases le_total (p.1 : ℂ).re 0 with hz | hz
    · rw [← hleft p.1 p.2 hz, hR₂', 𝔐.angle_exteriorTorusMap]
      refine congrArg _ (congrArg _ (Prod.ext ?_ rfl))
      show Circle.exp (π - arcsin (t₁ _)) = p.1
      rw [ht₁, exp_pi_sub_arcsin_im p.1 hz]
    · rw [← hright p.1 p.2 hz, hR₂]
  refine ⟨{
    pattern := P.sum Q
    fibre := fib
    fibre_injective := hfib_inj
    fibre_coe := hfib_coe
    piece := Sum.rec (fun i => i₁.comp (𝔐.piece i)) fun j => i₂.comp (𝔑.piece j)
    piece_injective := Sum.rec (fun i => hi₁.comp (𝔐.piece_injective i))
      fun j => hi₂.comp (𝔑.piece_injective j)
    disjoint_piece := ?_
    coord := Sum.elim 𝔐.coord 𝔑.coord
    fibre_circle := Sum.rec
      (fun i z w => (hfib_inl i z w).trans (congrArg i₁ (𝔐.fibre_circle i z w)))
      fun j z w => (hfib_inr j z w).trans (congrArg i₂ (𝔑.fibre_circle j z w))
    mem_circle_of_fibre_eq := ?_
    exists_eq := ?_
    angle := hboth.lift ang hangfac
    angle_fibre := ?_
    retract := Sum.rec R₁ R₂
    retract_piece := ?_
    retract_boundary := Sum.rec (fun i p => (hR₁T i p).trans (𝔐.retract_boundary i p))
      fun j p => (hR₂T j p).trans (𝔑.retract_boundary j p)
    retract_circle := ?_ }⟩
  · rintro (i | i) (j | j) h <;> rw [Set.disjoint_left] <;> rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
    · exact (disjoint_left.1 (𝔐.disjoint_piece fun e => h (by rw [e]))) (mem_range_self x)
        ⟨y, hi₁ hy⟩
    · obtain ⟨z, w, -, e, -⟩ := (hinter _ _).1 hy.symm
      exact hP i x z w e
    · obtain ⟨z, w, -, e, -⟩ := (hinter _ _).1 hy
      exact hP j y z w e
    · exact (disjoint_left.1 (𝔑.disjoint_piece fun e => h (by rw [e]))) (mem_range_self x)
        ⟨y, hi₂ hy⟩
  · intro r
    obtain ⟨s, rfl⟩ := hsq.surjective r
    rintro (i | j) x h <;> rw [hfib] at h <;> rcases s with p | p
    · obtain ⟨u, hu⟩ := 𝔐.mem_circle_of_fibre_eq p i x (hi₁ h)
      exact ⟨u, congrArg toLeftHalf hu⟩
    · obtain ⟨z, w, -, e, -⟩ := (hinter _ _).1 h.symm
      exact (hP i x z w e).elim
    · obtain ⟨z, w, -, -, e⟩ := (hinter _ _).1 h
      exact (hQ j x (mirror z) w e).elim
    · obtain ⟨u, hu⟩ := 𝔑.mem_circle_of_fibre_eq p j x (hi₂ h)
      exact ⟨u, congrArg toRightHalf hu⟩
  · intro x
    rcases (hcover.symm ▸ mem_univ x : x ∈ range i₁ ∪ range i₂) with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rcases 𝔐.exists_eq y with ⟨p, rfl⟩ | ⟨i, a, rfl⟩
      · exact Or.inl ⟨_, hfib (.inl p)⟩
      · exact Or.inr ⟨.inl i, a, rfl⟩
    · rcases 𝔑.exists_eq y with ⟨p, rfl⟩ | ⟨j, a, rfl⟩
      · exact Or.inl ⟨_, hfib (.inr p)⟩
      · exact Or.inr ⟨.inr j, a, rfl⟩
  · intro r
    obtain ⟨s, rfl⟩ := hsq.surjective r
    rw [hfib]
    rcases s with p | p
    · exact (DFunLike.congr_fun (hboth.lift_comp ang hangfac) (.inl (𝔐.fibre p))).trans
        (𝔐.angle_fibre p)
    · exact (DFunLike.congr_fun (hboth.lift_comp ang hangfac) (.inr (𝔑.fibre p))).trans
        (𝔑.angle_fibre p)
  · rintro (i | j)
    · refine (congrArg (ContinuousMap.Homotopic · _) (ContinuousMap.ext fun x => ?_)).mpr
        (𝔐.retract_piece i)
      exact hR₁ i _
    · refine (congrArg (ContinuousMap.Homotopic · _) (ContinuousMap.ext fun x => ?_)).mpr
        (𝔑.retract_piece j)
      exact hR₂ j _
  · -- on the circle of a copy in the other part the collapse contracts the arc to the point `1`
    rintro (i | i) (j | j) h
    · refine (congrArg₂ ContinuousMap.Homotopic (ContinuousMap.ext fun p => ?_)
        (ContinuousMap.ext fun p => ?_)).mpr (𝔐.retract_circle i j fun e => h (by rw [e]))
      · exact (congrArg (R₁ i) (hfib_inl j p.1 p.2)).trans (hR₁ i _)
      · exact hR₁T i (1, p.2)
    · let y : C(Torus, knotExterior τ₂) := 𝔑.fibre.comp
        ⟨fun p => (⟨Q.circle j p.1, Q.circle_mem_domain j p.1⟩, p.2), by fun_prop⟩
      refine ⟨{
        toFun := fun sp => 𝔐.retract i (hτ₁.exteriorTorusMap
          (Circle.exp ((1 - (sp.1 : ℝ)) * θ₂ (y sp.2)), sp.2.2))
        continuous_toFun := (𝔐.retract i).continuous.comp
          (hτ₁.exteriorTorusMap.continuous.comp (by fun_prop))
        map_zero_left := fun p => ?_
        map_one_left := fun p => ?_ }⟩
      · refine Eq.trans ?_ (congrArg (R₁ i) (hfib_inr j p.1 p.2)).symm
        rw [hR₁', 𝔑.angle_fibre]
        simp [y]
      · refine Eq.trans ?_ (hR₁T i (1, p.2)).symm
        simp
    · let x : C(Torus, knotExterior τ₁) := 𝔐.fibre.comp
        ⟨fun p => (⟨P.circle j p.1, P.circle_mem_domain j p.1⟩, p.2), by fun_prop⟩
      refine ⟨{
        toFun := fun sp => 𝔑.retract i (hτ₂.exteriorTorusMap
          (Circle.exp ((1 - (sp.1 : ℝ)) * θ₁ (x sp.2)), sp.2.2))
        continuous_toFun := (𝔑.retract i).continuous.comp
          (hτ₂.exteriorTorusMap.continuous.comp (by fun_prop))
        map_zero_left := fun p => ?_
        map_one_left := fun p => ?_ }⟩
      · refine Eq.trans ?_ (congrArg (R₂ i) (hfib_inl j p.1 p.2)).symm
        rw [hR₂', 𝔐.angle_fibre]
        simp [x]
      · refine Eq.trans ?_ (hR₂T i (1, p.2)).symm
        simp
    · refine (congrArg₂ ContinuousMap.Homotopic (ContinuousMap.ext fun p => ?_)
        (ContinuousMap.ext fun p => ?_)).mpr (𝔑.retract_circle i j fun e => h (by rw [e]))
      · exact (congrArg (R₂ i) (hfib_inr j p.1 p.2)).trans (hR₂ i _)
      · exact hR₂T i (1, p.2)

end Model

end Canon.CompositeExterior

end
