import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.PlanarPattern
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Collar
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior

/-!
# Models of composite knot exteriors

A model of the exterior of a tube in the three-sphere cuts it into copies of the exteriors of
other tubes and a product of a planar pattern with the circle, the boundary circle of the pattern
going to the boundary torus and the circle factor to the meridians. It also records a circle
valued map extending the meridian angle and, for each copy, a map collapsing the rest on the
exterior it copies. Such models are built by induction over connected sums.

## Main definitions

* `Canon.CompositeExterior.Model`: the data.
* `Canon.CompositeExterior.Model.map`: transport along a homeomorphism respecting the coordinates
  of the boundary tori.
* `Canon.CompositeExterior.Model.flip`: transport along one turning both coordinates round.

## Main results

* `Canon.CompositeExterior.Model.nonempty_single`: every exterior with a meridian angle is a model
  with one copy.
-/

noncomputable section

open Function Set Topology Metric

namespace Canon

variable {X : Type*} [TopologicalSpace X] {τ : SolidTorus → X}

theorem IsTube.injective_exteriorTorusMap (hτ : IsTube τ) : Injective hτ.exteriorTorusMap :=
  fun _ _ h => SolidTorus.boundaryMap_injective
    (hτ.isEmbedding.injective (congrArg Subtype.val h))

/-- In a compact Hausdorff space the exterior of a tube is compact. -/
theorem IsTube.compactSpace_knotExterior [CompactSpace X] (hτ : IsTube τ) :
    CompactSpace (knotExterior τ) :=
  isCompact_iff_compactSpace.1 hτ.isClosed_knotExterior.isCompact

namespace CompositeExterior

/-- A decomposition of the exterior of a tube into copies of other exteriors and a product of a
planar pattern with the circle of meridians, with an extended meridian angle and collapsing
maps. -/
structure Model {τ : SolidTorus → SphereThree} (hτ : IsTube τ) {ι : Type}
    (σ : ι → SolidTorus → SphereThree) (hσ : ∀ i, IsTube (σ i)) where
  /-- The planar part. -/
  pattern : PlanarPattern ι
  /-- The product piece. -/
  fibre : C(↥pattern.domain × Circle, knotExterior τ)
  fibre_injective : Injective fibre
  fibre_coe : ∀ z w : Circle, fibre (⟨z, pattern.coe_mem_domain z⟩, w) = hτ.exteriorTorusMap (z, w)
  /-- The copies of the exteriors. -/
  piece : ∀ i, C(knotExterior (σ i), knotExterior τ)
  piece_injective : ∀ i, Injective (piece i)
  disjoint_piece : Pairwise fun i j => Disjoint (range (piece i)) (range (piece j))
  /-- The coordinates which the product piece gives on the boundary torus of a copy. -/
  coord : ι → Torus ≃ₜ Torus
  fibre_circle : ∀ i z w, fibre (⟨pattern.circle i z, pattern.circle_mem_domain i z⟩, w) =
    piece i ((hσ i).exteriorTorusMap (coord i (z, w)))
  mem_circle_of_fibre_eq : ∀ p i x, fibre p = piece i x →
    (p.1 : ℂ) ∈ range (pattern.circle i)
  exists_eq : ∀ x, x ∈ range fibre ∨ ∃ i, x ∈ range (piece i)
  /-- The meridian angle. -/
  angle : C(knotExterior τ, Circle)
  angle_fibre : ∀ p, angle (fibre p) = p.2
  /-- The collapse on a copied exterior. -/
  retract : ∀ i, C(knotExterior τ, ↥(tubeCore (σ i))ᶜ)
  retract_piece : ∀ i, ((retract i).comp (piece i)).Homotopic (knotExteriorToCompl (σ i))
  retract_boundary : ∀ i p, retract i (hτ.exteriorTorusMap p) =
    knotExteriorToCompl (σ i) ((hσ i).exteriorTorusMap (coord i p))
  retract_circle : ∀ i j, i ≠ j → ContinuousMap.Homotopic
    ((retract i).comp (fibre.comp ⟨fun p : Torus =>
      (⟨pattern.circle j p.1, pattern.circle_mem_domain j p.1⟩, p.2), by fun_prop⟩))
    ((retract i).comp (hτ.exteriorTorusMap.comp ⟨fun p : Torus => (1, p.2), by fun_prop⟩))

namespace Model

variable {τ τ' : SolidTorus → SphereThree} {hτ : IsTube τ} {hτ' : IsTube τ'} {ι : Type}
  {σ : ι → SolidTorus → SphereThree} {hσ : ∀ i, IsTube (σ i)} (𝔐 : Model hτ σ hσ)

theorem angle_exteriorTorusMap (p : Torus) : 𝔐.angle (hτ.exteriorTorusMap p) = p.2 := by
  rw [← 𝔐.fibre_coe, 𝔐.angle_fibre]

/-- Transport along a homeomorphism of exteriors keeping the coordinates of the boundary tori. -/
def map (e : knotExterior τ ≃ₜ knotExterior τ')
    (he : ∀ p, e (hτ.exteriorTorusMap p) = hτ'.exteriorTorusMap p) : Model hτ' σ hσ where
  pattern := 𝔐.pattern
  fibre := (e : C(knotExterior τ, knotExterior τ')).comp 𝔐.fibre
  fibre_injective := e.injective.comp 𝔐.fibre_injective
  fibre_coe z w := (congrArg e (𝔐.fibre_coe z w)).trans (he _)
  piece i := (e : C(knotExterior τ, knotExterior τ')).comp (𝔐.piece i)
  piece_injective i := e.injective.comp (𝔐.piece_injective i)
  disjoint_piece i j h := by
    exact ((disjoint_image_iff e.injective).2 (𝔐.disjoint_piece h)).mono
      (range_comp e (𝔐.piece i)).le (range_comp e (𝔐.piece j)).le
  coord := 𝔐.coord
  fibre_circle i z w := congrArg e (𝔐.fibre_circle i z w)
  mem_circle_of_fibre_eq p i x h := 𝔐.mem_circle_of_fibre_eq p i x (e.injective h)
  exists_eq x := by
    rcases 𝔐.exists_eq (e.symm x) with ⟨p, hp⟩ | ⟨i, y, hy⟩
    · exact Or.inl ⟨p, (congrArg e hp).trans (e.apply_symm_apply x)⟩
    · exact Or.inr ⟨i, y, (congrArg e hy).trans (e.apply_symm_apply x)⟩
  angle := 𝔐.angle.comp (e.symm : C(knotExterior τ', knotExterior τ))
  angle_fibre p := by simp [𝔐.angle_fibre]
  retract i := (𝔐.retract i).comp (e.symm : C(knotExterior τ', knotExterior τ))
  retract_piece i := by
    convert 𝔐.retract_piece i using 1
    ext x
    simp
  retract_boundary i p := by
    simp [← he, 𝔐.retract_boundary]
  retract_circle i j h := by
    convert 𝔐.retract_circle i j h using 1 <;> ext x <;> simp [← he]

/-- Transport along a homeomorphism of exteriors turning both coordinates of the boundary tori
round. -/
def flip (e : knotExterior τ ≃ₜ knotExterior τ')
    (he : ∀ p, e (hτ.exteriorTorusMap p) = hτ'.exteriorTorusMap p⁻¹) : Model hτ' σ hσ :=
  have hmem : ∀ {z : ℂ}, z ∈ 𝔐.pattern.conj.domain → starRingEnd ℂ z ∈ 𝔐.pattern.domain := by
    rintro z (h | ⟨hb, hn⟩ | h)
    · exact Or.inl (by simpa using h)
    · refine Or.inr (Or.inl ⟨by simpa using hb, fun hu => hn ?_⟩)
      obtain ⟨i, hi⟩ := mem_iUnion.1 hu
      exact mem_iUnion.2 ⟨i, _, hi, by simp⟩
    · obtain ⟨i, w, rfl⟩ := mem_iUnion.1 h
      rw [PlanarPattern.conj_circle, Complex.conj_conj]
      exact 𝔐.pattern.circle_mem_domain i _
  let g : C(↥𝔐.pattern.conj.domain × Circle, ↥𝔐.pattern.domain × Circle) :=
    ⟨fun p => (⟨starRingEnd ℂ (p.1 : ℂ), hmem p.1.2⟩, p.2⁻¹),
      ((Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_fst)).subtype_mk
        _).prodMk (by fun_prop)⟩
  have hginj : Injective g := fun p q h => Prod.ext
    (Subtype.ext ((starRingEnd ℂ).injective (congrArg (fun r => (r.1 : ℂ)) h)))
    (inv_injective (congrArg Prod.snd h))
  have hcirc : ∀ i z, starRingEnd ℂ (𝔐.pattern.conj.circle i z) = 𝔐.pattern.circle i z⁻¹ :=
    fun i z => by rw [PlanarPattern.conj_circle, Complex.conj_conj]
  { pattern := 𝔐.pattern.conj
    fibre := (e : C(knotExterior τ, knotExterior τ')).comp (𝔐.fibre.comp g)
    fibre_injective := e.injective.comp (𝔐.fibre_injective.comp hginj)
    fibre_coe := fun z w => by
      have : g (⟨z, 𝔐.pattern.conj.coe_mem_domain z⟩, w) =
          (⟨(z⁻¹ : Circle), 𝔐.pattern.coe_mem_domain _⟩, w⁻¹) :=
        Prod.ext (Subtype.ext (Circle.coe_inv_eq_conj z).symm) rfl
      show e (𝔐.fibre (g _)) = _
      rw [this, 𝔐.fibre_coe, he]
      simp
    piece := fun i => (e : C(knotExterior τ, knotExterior τ')).comp (𝔐.piece i)
    piece_injective := fun i => e.injective.comp (𝔐.piece_injective i)
    disjoint_piece := fun i j h => by
      exact ((disjoint_image_iff e.injective).2 (𝔐.disjoint_piece h)).mono
        (range_comp e (𝔐.piece i)).le (range_comp e (𝔐.piece j)).le
    coord := fun i => (Homeomorph.inv Torus).trans (𝔐.coord i)
    fibre_circle := fun i z w => by
      show e (𝔐.fibre (g _)) = e (𝔐.piece i _)
      refine congrArg e ?_
      rw [show g (⟨𝔐.pattern.conj.circle i z, 𝔐.pattern.conj.circle_mem_domain i z⟩, w) =
          (⟨𝔐.pattern.circle i z⁻¹, 𝔐.pattern.circle_mem_domain i _⟩, w⁻¹) from
        Prod.ext (Subtype.ext (hcirc i z)) rfl, 𝔐.fibre_circle]
      rfl
    mem_circle_of_fibre_eq := fun p i x h => by
      obtain ⟨z, hz⟩ := 𝔐.mem_circle_of_fibre_eq _ i x (e.injective h)
      refine ⟨z⁻¹, ?_⟩
      rw [PlanarPattern.conj_circle, inv_inv, hz]
      simp [g]
    exists_eq := fun x => by
      rcases 𝔐.exists_eq (e.symm x) with ⟨⟨⟨z, hz⟩, w⟩, hp⟩ | ⟨i, y, hy⟩
      · have hz' : starRingEnd ℂ z ∈ 𝔐.pattern.conj.domain := by
          rcases hz with h | ⟨hb, hn⟩ | h
          · exact Or.inl (by simpa using h)
          · refine Or.inr (Or.inl ⟨by simpa using hb, fun hu => hn ?_⟩)
            obtain ⟨i, y, hy, e⟩ := mem_iUnion.1 hu
            have : y = z := (starRingEnd ℂ).injective (by simpa using e)
            exact mem_iUnion.2 ⟨i, this ▸ hy⟩
          · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 h
            have := 𝔐.pattern.conj.circle_mem_domain i u⁻¹
            rwa [PlanarPattern.conj_circle, inv_inv] at this
        refine Or.inl ⟨(⟨_, hz'⟩, w⁻¹), (congrArg e ?_).trans (e.apply_symm_apply x)⟩
        rw [← hp]
        exact congrArg 𝔐.fibre (Prod.ext (Subtype.ext (Complex.conj_conj z)) (inv_inv w))
      · exact Or.inr ⟨i, y, (congrArg e hy).trans (e.apply_symm_apply x)⟩
    angle := ⟨fun x => (𝔐.angle (e.symm x))⁻¹, by fun_prop⟩
    angle_fibre := fun p => by simp [𝔐.angle_fibre, g]
    retract := fun i => (𝔐.retract i).comp (e.symm : C(knotExterior τ', knotExterior τ))
    retract_piece := fun i => by
      convert 𝔐.retract_piece i using 1
      ext x
      simp
    retract_boundary := fun i p => by
      have : e.symm (hτ'.exteriorTorusMap p) = hτ.exteriorTorusMap p⁻¹ := by
        rw [Homeomorph.symm_apply_eq, he, inv_inv]
      simp [this, 𝔐.retract_boundary]
    retract_circle := fun i j h => by
      have key := (𝔐.retract_circle i j h).comp
        (.refl ⟨fun p : Torus => p⁻¹, continuous_inv⟩)
      convert key using 1 <;> refine ContinuousMap.ext fun p => ?_
      · show 𝔐.retract i (e.symm (e (𝔐.fibre (g _)))) = _
        rw [Homeomorph.symm_apply_apply]
        exact congrArg (fun q => 𝔐.retract i (𝔐.fibre q))
          (Prod.ext (Subtype.ext (hcirc j p.1)) rfl)
      · show 𝔐.retract i (e.symm (hτ'.exteriorTorusMap (1, p.2))) =
          𝔐.retract i (hτ.exteriorTorusMap (1, p.2⁻¹))
        refine congrArg _ ?_
        rw [Homeomorph.symm_apply_eq, he]
        simp }

/-- The exterior with a meridian angle is a model with one copy of itself, pushed inside along a
collar. -/
theorem nonempty_single (hτ : IsTube τ) (ψ : C(knotExterior τ, Circle))
    (hψ : ∀ p, ψ (hτ.exteriorTorusMap p) = p.2) :
    Nonempty (Model hτ (fun _ : Unit => τ) fun _ => hτ) := by
  obtain ⟨c, s, hc, hc0, hs, hsT, hrange, hsh⟩ := hτ.exists_collar
  have := hτ.compactSpace_knotExterior
  let P := PlanarPattern.annulus
  have hnorm : ∀ z : P.domain, 1 / 2 ≤ ‖(z : ℂ)‖ ∧ ‖(z : ℂ)‖ ≤ 1 := fun z => by
    refine ⟨?_, mem_closedBall_zero_iff.1 (P.domain_subset z.2)⟩
    rcases z.2 with h | h | h
    · rw [mem_sphere_zero_iff_norm.1 h]; norm_num
    · have := h.2
      simp only [P, PlanarPattern.annulus, iUnion_const, mem_closedBall_zero_iff, not_le] at this
      exact this.le
    · obtain ⟨i, w, e⟩ := mem_iUnion.1 h
      rw [← e]
      simp [P, PlanarPattern.annulus, PlanarPattern.circle_apply, Circle.norm_coe]
  have hne : ∀ z : P.domain, (‖(z : ℂ)‖ : ℂ) ≠ 0 := fun z =>
    Complex.ofReal_ne_zero.2 (by linarith [(hnorm z).1])
  let dir : C(↥P.domain, Circle) := ⟨fun z => ⟨(z : ℂ) / (‖(z : ℂ)‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith [(hnorm z).1])])⟩,
    Continuous.subtype_mk (continuous_subtype_val.div (by fun_prop) hne) _⟩
  let ht : C(↥P.domain, Ici (0 : ℝ)) := ⟨fun z => ⟨2 * (1 - ‖(z : ℂ)‖),
      mem_Ici.2 (by linarith [(hnorm z).2])⟩, by fun_prop⟩
  let fib : C(↥P.domain × Circle, knotExterior τ) :=
    c.comp ⟨fun p => ((dir p.1, p.2), ht p.1), by fun_prop⟩
  have hpolar : ∀ z : P.domain, (z : ℂ) = (‖(z : ℂ)‖ : ℂ) * dir z := fun z =>
    (mul_div_cancel₀ _ (hne z)).symm
  have hdir : ∀ (z : P.domain) (u : Circle) (r : ℝ), 0 < r → (z : ℂ) = (r : ℂ) * u →
      dir z = u ∧ (ht z : ℝ) = 2 * (1 - r) := fun z u r hr h => by
    have hn : ‖(z : ℂ)‖ = r := by
      rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hr]
    refine ⟨Circle.ext (mul_left_cancel₀ (hne z) ((hpolar z).symm.trans (hn ▸ h))), ?_⟩
    show 2 * (1 - ‖(z : ℂ)‖) = _
    rw [hn]
  have hcoe : ∀ z w : Circle, fib (⟨z, P.coe_mem_domain z⟩, w) = hτ.exteriorTorusMap (z, w) :=
    fun z w => by
      obtain ⟨h1, h2⟩ := hdir ⟨z, P.coe_mem_domain z⟩ z 1 one_pos (by simp)
      rw [← hc0]
      exact congrArg c (Prod.ext (Prod.ext h1 rfl) (Subtype.ext (h2.trans (by norm_num))))
  have hcirc : ∀ z w : Circle, fib (⟨P.circle () z, P.circle_mem_domain () z⟩, w) =
      s (hτ.exteriorTorusMap (z, w)) := fun z w => by
    obtain ⟨h1, h2⟩ := hdir ⟨P.circle () z, P.circle_mem_domain () z⟩ z (1 / 2) one_half_pos
      (by simp [P, PlanarPattern.annulus, PlanarPattern.circle_apply])
    rw [hsT]
    exact congrArg c (Prod.ext (Prod.ext h1 rfl) (Subtype.ext (h2.trans (by norm_num))))
  have hmem : ∀ p x, fib p = s x → ∃ z, P.circle () z = (p.1 : ℂ) := fun p x h => by
    have h1 : fib p ∉ c '' {q | (q.2 : ℝ) < 1} := fun h' => by
      have : s x ∈ range s := mem_range_self x
      rw [hrange] at this
      exact this (h ▸ h')
    have h2 : ¬(ht p.1 : ℝ) < 1 := fun h' => h1 ⟨_, h', rfl⟩
    have h3 : ‖(p.1 : ℂ)‖ = 1 / 2 := le_antisymm
      (by simp only [ht, ContinuousMap.coe_mk, not_lt] at h2; linarith) (hnorm p.1).1
    refine ⟨dir p.1, ?_⟩
    rw [hpolar p.1, h3]
    simp [P, PlanarPattern.annulus, PlanarPattern.circle_apply]
  have hfi : Injective fib := fun p q h => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (hc.injective h)
    obtain ⟨h3, h4⟩ := Prod.ext_iff.1 h1
    have h5 := congrArg Subtype.val h2
    simp only [ht, ContinuousMap.coe_mk] at h5
    refine Prod.ext (Subtype.ext ?_) h4
    rw [hpolar p.1, hpolar q.1]
    exact congrArg₂ (fun (r : ℝ) (u : Circle) => (r : ℂ) * (u : ℂ)) (by linarith) h3
  have hex : ∀ x, x ∈ range fib ∨ x ∈ range s := fun x => by
    by_cases hx : x ∈ range s
    · exact Or.inr hx
    rw [hrange, mem_compl_iff, not_not] at hx
    obtain ⟨⟨⟨u, w⟩, t⟩, ht1, rfl⟩ := hx
    have ht0 : (0 : ℝ) ≤ t := t.2
    have ht1' : (t : ℝ) < 1 := ht1
    let z : ℂ := ((1 - t / 2 : ℝ) : ℂ) * u
    have hn : ‖z‖ = 1 - t / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by linarith)]
    have hz : z ∈ P.domain := by
      rcases ht0.eq_or_lt with h0 | h0
      · refine Or.inl (mem_sphere_zero_iff_norm.2 ?_)
        rw [hn, ← h0]; norm_num
      · refine Or.inr (Or.inl ⟨mem_ball_zero_iff.2 (by rw [hn]; linarith), ?_⟩)
        simp only [P, PlanarPattern.annulus, iUnion_const, mem_closedBall_zero_iff, hn, not_le]
        linarith
    obtain ⟨h1, h2⟩ := hdir ⟨z, hz⟩ u (1 - t / 2) (by linarith) rfl
    exact Or.inl ⟨(⟨z, hz⟩, w),
      congrArg c (Prod.ext (Prod.ext h1 rfl) (Subtype.ext (h2.trans (by ring))))⟩
  -- the angle is the circle coordinate on the product and the given one on the copy
  have := isCompact_iff_compactSpace.1 P.isCompact_domain
  let both : C((↥P.domain × Circle) ⊕ knotExterior τ, knotExterior τ) :=
    ⟨Sum.elim fib s, by fun_prop⟩
  have hboth : IsQuotientMap both := both.continuous.isClosedMap.isQuotientMap both.continuous
    fun x => (hex x).elim (fun ⟨p, h⟩ => ⟨.inl p, h⟩) fun ⟨y, h⟩ => ⟨.inr y, h⟩
  have hcross : ∀ p x, fib p = s x → p.2 = ψ x := fun p x h => by
    obtain ⟨z, hz⟩ := hmem p x h
    have hp : p = (⟨P.circle () z, P.circle_mem_domain () z⟩, p.2) :=
      Prod.ext (Subtype.ext hz.symm) rfl
    rw [hp, hcirc] at h
    rw [← hs h, hψ]
  have hfac : Function.FactorsThrough (Sum.elim (fun p => p.2) ψ) both := by
    rintro (p | x) (q | y) h
    · exact congrArg Prod.snd (hfi h)
    · exact hcross p y h
    · exact (hcross q x h.symm).symm
    · exact congrArg ψ (hs h)
  refine ⟨{
    pattern := P
    fibre := fib
    fibre_injective := hfi
    fibre_coe := hcoe
    piece := fun _ => s
    piece_injective := fun _ => hs
    disjoint_piece := fun i j h => absurd (Subsingleton.elim i j) h
    coord := fun _ => Homeomorph.refl _
    fibre_circle := fun _ => hcirc
    mem_circle_of_fibre_eq := fun p _ x h => hmem p x h
    exists_eq := fun x => (hex x).imp_right fun h => ⟨(), h⟩
    angle := hboth.lift ⟨Sum.elim (fun p => p.2) ψ, by fun_prop⟩ hfac
    angle_fibre := fun p => by
      exact DFunLike.congr_fun (hboth.lift_comp ⟨Sum.elim (fun p => p.2) ψ, by fun_prop⟩ hfac)
        (.inl p)
    retract := fun _ => knotExteriorToCompl τ
    retract_piece := fun _ => by
      simpa using (ContinuousMap.Homotopic.refl (knotExteriorToCompl τ)).comp hsh.symm
    retract_boundary := fun _ _ => rfl
    retract_circle := fun i j h => absurd (Subsingleton.elim i j) h }⟩

end Model

end CompositeExterior

end Canon

end
