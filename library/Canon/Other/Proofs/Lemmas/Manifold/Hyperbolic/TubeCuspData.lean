import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CuspData
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.EquivariantEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ParabolicCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.QuotientOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.ThickThin
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeEnd
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.TubeEndLift
import Canon.Other.Proofs.Lemmas.Knot.CompositeExterior.JSJ
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalOrientability
import Canon.Other.Proofs.Knot.SurgeryCoefficient

/-!
# The cusp of a hyperbolic knot complement

Each horoball of a group of finite covolume reaches, high up, into every torus end whose complement
is relatively compact, so it lies in a translate of the lifted end; hence there is one cusp, and its
lattice is the group of periods of the end. For a tube about a knot with hyperbolic complement of
finite volume this gives cusp data whose translations are the meridian and the longitude.

## Main results

* `Canon.CuspCover.exists_isCuspData_of_endLift`
* `Canon.IsTube.exists_isCuspData`
-/

noncomputable section

open MeasureTheory Set Topology
open scoped MatrixGroups

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- The translation by zero is the identity. -/
theorem translationMatrix_zero' : translationMatrix 0 = 1 :=
  Matrix.SpecialLinearGroup.ext _ _ fun i j => by
    fin_cases i <;> fin_cases j <;> simp [translationMatrix_coe]

/-- A translation in a frame dilated by `a` is the translation in the frame by `a²` times the
vector. -/
theorem frameTranslation_mul_dilationMatrix (g : SL(2, ℂ)) (a : ℂˣ) (w : ℂ) :
    frameTranslation (g * dilationMatrix a) w = frameTranslation g ((a : ℂ) ^ 2 * w) := by
  have h : dilationMatrix a * translationMatrix w =
      translationMatrix ((a : ℂ) ^ 2 * w) * dilationMatrix a := by
    refine Matrix.SpecialLinearGroup.ext _ _ fun i j => ?_
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      simp [translationMatrix_coe, dilationMatrix]
    field_simp
  rw [frameTranslation, frameTranslation]
  congr 1
  calc g * dilationMatrix a * translationMatrix w * (g * dilationMatrix a)⁻¹
      = g * (dilationMatrix a * translationMatrix w) * (dilationMatrix a)⁻¹ * g⁻¹ := by group
    _ = _ := by rw [h]; group

/-- A translation in a frame, moved by a Poincaré extension, is a translation in the moved
frame. -/
theorem conj_frameTranslation (B g : SL(2, ℂ)) (w : ℂ) :
    toIsometryEquiv B * frameTranslation g w * (toIsometryEquiv B)⁻¹ =
      frameTranslation (B * g) w := by
  simp only [frameTranslation, map_mul, map_inv]
  group

/-- A translation in a frame carries the frame along. -/
theorem frameTranslation_smul (g : SL(2, ℂ)) (w : ℂ) (p : UpperHalfSpace3) :
    frameTranslation g w (g • p) = g • translationMatrix w • p := by
  rw [frameTranslation, toIsometryEquiv_apply, mul_smul, mul_smul, inv_smul_smul]

/-- What commutes with a non-trivial translation in a frame is a translation in it. -/
theorem exists_eq_frameTranslation_of_commute {B g : SL(2, ℂ)} {v : ℂ} (hv : v ≠ 0)
    (h : Commute (toIsometryEquiv B) (frameTranslation g v)) :
    ∃ w : ℂ, toIsometryEquiv B = frameTranslation g w := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq v (n := 2) (by norm_num)
  let a' : ℂˣ := Units.mk0 a fun h0 => hv (by rw [← ha, h0]; simp)
  set g' := g * dilationMatrix a'
  have he : frameTranslation g' 1 = frameTranslation g v := by
    rw [frameTranslation_mul_dilationMatrix, mul_one]
    exact congrArg _ ha
  have hcomm : Commute (toIsometryEquiv (g'⁻¹ * B * g'))
      (toIsometryEquiv (translationMatrix 1)) := by
    rw [← he] at h
    have := h.map (MulAut.conj (toIsometryEquiv g')⁻¹).toMonoidHom
    simpa [frameTranslation, map_mul, map_inv, mul_assoc] using this
  obtain ⟨w, hw⟩ := exists_eq_translationMatrix_of_commute hcomm
  refine ⟨(a' : ℂ) ^ 2 * w, ?_⟩
  rw [← frameTranslation_mul_dilationMatrix]
  show _ = toIsometryEquiv (g' * translationMatrix w * g'⁻¹)
  rw [map_mul, map_mul, ← hw, ← map_mul, ← map_mul]
  congr 1
  group

/-- An upper triangular matrix multiplies all heights by one factor. -/
theorem smul_height_of_apply_one_zero {A : SL(2, ℂ)} (h : A 1 0 = 0) (p : UpperHalfSpace3) :
    (A • p).height = p.height / Complex.normSq (A 1 1) := by
  rw [smul_def]
  simp [poincareExtension, heightFactor, h]

end UpperHalfSpace3

namespace CuspCover

variable {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)} {κ : Type*}

/-- The orbit of a compact set stays below some height in each cusp. -/
theorem exists_height_bound [ProperlyDiscontinuousSMul Γ UpperHalfSpace3] (C : CuspCover Γ κ)
    (hfree : ∀ (γ : Γ) (p : UpperHalfSpace3), γ • p = p → γ = 1) (i : κ)
    {K : Set UpperHalfSpace3} (hK : IsCompact K) :
    ∃ H : ℝ, ∀ p ∈ K, ∀ γ : Γ, ((C.frame i)⁻¹ • γ • p).height ≤ H := by
  obtain ⟨ε, hε, hmove⟩ := exists_le_dist_smul_of_isCompact hfree hK
  set v : ℂ := (1 : ℤ) * C.first i + (0 : ℤ) * C.second i with hv
  have hS : 0 < Real.cosh ε - 1 := sub_pos.2 (Real.one_lt_cosh.2 hε.ne')
  refine ⟨Real.sqrt (‖v‖ ^ 2 / (2 * (Real.cosh ε - 1))), fun p hp γ => Real.le_sqrt_of_sq_le ?_⟩
  set t := C.translation i 1 0
  have ht : γ⁻¹ * t * γ ≠ 1 := fun h => by
    have h' : t = 1 := by
      rw [show t = γ * (γ⁻¹ * t * γ) * γ⁻¹ by group, h]
      group
    exact one_ne_zero (C.eq_zero_of_translation_eq_one h').1
  set q := (C.frame i)⁻¹ • γ • p
  have hd : dist (translationMatrix v • q) q = dist ((γ⁻¹ * t * γ) • p) p := by
    rw [show translationMatrix v • q = (C.frame i)⁻¹ • t • γ • p from
      (C.inv_smul_translation_smul i 1 0 _).symm, dist_smul]
    show _ = dist ((γ⁻¹ * t * γ : Γ).1 p) p
    rw [← IsometryEquiv.dist_eq (γ : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)
      ((γ⁻¹ * t * γ : Γ).1 p)]
    simp [Subgroup.smul_def, IsometryEquiv.apply_inv_self]
    rfl
  have h1 : Real.cosh ε ≤ 1 + ‖v‖ ^ 2 / (2 * q.height ^ 2) := by
    rw [← cosh_dist_translationMatrix_smul, Real.cosh_le_cosh, abs_of_pos hε,
      abs_of_nonneg dist_nonneg, hd]
    exact hmove p hp _ ht
  have hq := q.height_pos
  rw [le_div_iff₀ (by positivity)]
  have h2 := (le_div_iff₀ (by positivity)).1 (show Real.cosh ε - 1 ≤ ‖v‖ ^ 2 / (2 * q.height ^ 2) by
    linarith)
  linarith

/-- An element commuting with a non-trivial translation of a cusp is a translation of it. -/
theorem exists_eq_translation_of_commute (C : CuspCover Γ κ)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {i : κ} {c : Γ}
    (hc : Commute c (C.translation i 1 0)) : ∃ m n : ℤ, c = C.translation i m n := by
  obtain ⟨B, hB⟩ := hlift c
  have hv : ((1 : ℤ) : ℂ) * C.first i + ((0 : ℤ) : ℂ) * C.second i ≠ 0 := by
    simpa using (C.linearIndependent i).ne_zero 0
  obtain ⟨w, hw⟩ := exists_eq_frameTranslation_of_commute (B := B) (g := C.frame i) hv
    (by rw [hB]; exact hc.map Γ.subtype)
  let p : UpperHalfSpace3 :=
    C.frame i • ⟨0, C.height i + 1, by linarith [C.height_pos i]⟩
  obtain ⟨-, m, n, h⟩ := C.eq_of_mem i i c p (by simp [p]) (by
    show C.height i < ((C.frame i)⁻¹ • c.1 p).height
    rw [← hB, hw, inv_smul_frameTranslation]
    simp [p])
  exact ⟨m, n, Subtype.ext h⟩

variable {X : Type*} [TopologicalSpace X] {q : UpperHalfSpace3 → X}
  {e : C(Torus × Ioc (0 : ℝ) 1, X)} {L : C(EndCover, UpperHalfSpace3)}
  {δ : Multiplicative (ℤ × ℤ) →* Γ}

/-- High up, each cusp lies in a translate of the lifted end, so its lattice is conjugate to the
periods of the end. -/
theorem exists_conj_lattice (C : CuspCover Γ κ) (hΓ : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hq : IsQuotientCoveringMap q Γ) (he : IsClosedEmbedding e)
    (hrest : IsCompact (e '' {x | (x.2 : ℝ) < 1})ᶜ) (hL : ∀ w, q (L w) = e (endExp w))
    (hδ : ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w) :
    ∃ γ : κ → Γ, (∀ i a b, (γ i)⁻¹ * C.translation i a b * γ i ∈ δ.range) ∧
      ∀ i, ∀ x ∈ δ.range, ∃ a b : ℤ, γ i * x * (γ i)⁻¹ = C.translation i a b := by
  have := hΓ.properlyDiscontinuous
  have hopen : IsOpenMap q := hq.isCoveringMap.isLocalHomeomorph.isOpenMap
  obtain ⟨K₀, hK₀, hK₀q⟩ := exists_isCompact_subset_image hopen hrest
    (fun x _ => hq.surjective x)
  choose H hH using fun i => C.exists_height_bound hΓ.eq_one_of_smul_eq i hK₀
  -- high up, each cusp lies in a translate of the lifted end
  set T : κ → ℝ := fun i => max (C.height i) (H i)
  have hT : ∀ i, 0 < T i := fun i => (C.height_pos i).trans_le (le_max_left _ _)
  have hover : ∀ i p, T i < ((C.frame i)⁻¹ • p).height → q p ∈ range e := fun i p hp => by
    by_contra hne
    obtain ⟨x, hx, hxp⟩ := hK₀q (show q p ∈ _ from fun hmem => hne (image_subset_range _ _ hmem))
    obtain ⟨γ, rfl⟩ := hq.apply_eq_iff_mem_orbit.1 hxp.symm
    exact absurd hp (not_lt.2 ((hH i x hx γ).trans (le_max_right _ _)))
  have hpiece : ∀ i, ∃ γ : Γ, ∀ p, T i < ((C.frame i)⁻¹ • p).height → ∃ w, p = γ • L w := by
    intro i
    have hc : Continuous fun x : ℂ × ℝ =>
        (⟨x.1, T i + Real.exp x.2, add_pos (hT i) (Real.exp_pos x.2)⟩ : UpperHalfSpace3) :=
      continuous_mk continuous_fst (by fun_prop) _
    let f : C(ℂ × ℝ, UpperHalfSpace3) :=
      (⟨fun p => C.frame i • p, continuous_const_smul (C.frame i)⟩ :
        C(UpperHalfSpace3, UpperHalfSpace3)).comp ⟨_, hc⟩
    obtain ⟨γ, hγ⟩ := exists_forall_eq_smul_endLift hq he.isEmbedding hL f fun x =>
      hover i _ (by simp [f, Real.exp_pos])
    refine ⟨γ, fun p hp => ?_⟩
    obtain ⟨w, hw⟩ := hγ (((C.frame i)⁻¹ • p).base, Real.log (((C.frame i)⁻¹ • p).height - T i))
    refine ⟨w, Eq.trans ?_ hw⟩
    show p = C.frame i • _
    rw [← inv_smul_eq_iff]
    ext1
    · rfl
    · show _ = T i + Real.exp _
      rw [Real.exp_log (sub_pos.2 hp), add_sub_cancel]
  choose γ hγ using hpiece
  -- so its lattice is conjugate to the periods of the end
  have htoP : ∀ i a b, (γ i)⁻¹ * C.translation i a b * γ i ∈ δ.range := fun i a b => by
    set p := C.frame i • (⟨0, T i + 1, by linarith [hT i]⟩ : UpperHalfSpace3)
    have hp : T i < ((C.frame i)⁻¹ • p).height := by simp [p]
    obtain ⟨w, hw⟩ := hγ i p hp
    obtain ⟨w', hw'⟩ := hγ i (C.translation i a b • p) (by rw [C.height_translation_smul]; exact hp)
    refine mem_range_of_smul_endLift (w := w) (w' := w') hq he.injective hL hδ ?_
    rw [mul_smul, mul_smul, ← hw, hw', inv_smul_smul]
  have hfromP : ∀ i, ∀ x ∈ δ.range, ∃ a b : ℤ, γ i * x * (γ i)⁻¹ = C.translation i a b := by
    rintro i _ ⟨x, rfl⟩
    obtain ⟨y, hy⟩ := htoP i 1 0
    refine C.exists_eq_translation_of_commute hlift ?_
    rw [show C.translation i 1 0 = γ i * δ y * (γ i)⁻¹ by rw [hy]; group]
    exact ((Commute.all x y).map δ).map (MulAut.conj (γ i)).toMonoidHom
  exact ⟨γ, htoP, hfromP⟩

/-- Cusps with translations conjugate in the group are one cusp. -/
theorem eq_of_conj_translation (C : CuspCover Γ κ)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1) {i k : κ} {d : Γ} {a b : ℤ}
    (hdt : d * C.translation i 1 0 * d⁻¹ = C.translation k a b) : i = k := by
  obtain ⟨B, hB⟩ := hlift d
  set A := (C.frame k)⁻¹ * B * C.frame i with hA
  set v : ℂ := ((1 : ℤ) : ℂ) * C.first i + ((0 : ℤ) : ℂ) * C.second i
  set v' : ℂ := (a : ℂ) * C.first k + (b : ℂ) * C.second k
  have hv' : v' ≠ 0 := fun h0 => by
    have h1 : C.translation k a b = 1 :=
      Subtype.ext (show frameTranslation (C.frame k) v' = 1 by
        rw [h0, frameTranslation, translationMatrix_zero', mul_one, mul_inv_cancel, map_one])
    rw [h1, mul_inv_eq_one, mul_eq_left] at hdt
    exact one_ne_zero (C.eq_zero_of_translation_eq_one hdt).1
  have hcomm : toIsometryEquiv (A * translationMatrix v) =
      toIsometryEquiv (translationMatrix v' * A) := by
    have h1 : toIsometryEquiv B * frameTranslation (C.frame i) v =
        frameTranslation (C.frame k) v' * toIsometryEquiv B := by
      rw [hB]
      exact congrArg Subtype.val (mul_inv_eq_iff_eq_mul.1 hdt)
    calc toIsometryEquiv (A * translationMatrix v)
        = (toIsometryEquiv (C.frame k))⁻¹ *
            (toIsometryEquiv B * frameTranslation (C.frame i) v) *
              toIsometryEquiv (C.frame i) := by
          simp only [hA, map_mul, map_inv, frameTranslation]; group
      _ = _ := by
          rw [h1]
          simp only [hA, map_mul, map_inv, frameTranslation]; group
  have hA10 : A 1 0 = 0 := by
    rcases eq_or_eq_neg_of_toIsometryEquiv_eq hcomm with h | h
    · have h00 := congrArg (fun M : SL(2, ℂ) => M 0 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two, translationMatrix_coe] at h00
      exact h00.resolve_left hv'
    · have h10 := congrArg (fun M : SL(2, ℂ) => M 1 0) h
      simp [Matrix.mul_apply, Fin.sum_univ_two, translationMatrix_coe, Matrix.vecMul,
        dotProduct] at h10
      linear_combination h10 / 2
  have hN : 0 < Complex.normSq (A 1 1) := Complex.normSq_pos.2 fun h0 => by
    have := A.2
    rw [Matrix.det_fin_two, hA10, h0] at this
    simp at this
  set r := C.height i + C.height k * Complex.normSq (A 1 1) + 1
  have hr : 0 < r := by have := C.height_pos i; have := C.height_pos k; positivity
  set p := C.frame i • (⟨0, r, hr⟩ : UpperHalfSpace3)
  refine (C.eq_of_mem i k d p ?_ ?_).1
  · have := mul_pos (C.height_pos k) hN
    simp [p, r]
    linarith
  · show C.height k < ((C.frame k)⁻¹ • d.1 p).height
    rw [← hB, toIsometryEquiv_apply, show p = C.frame i • _ from rfl, ← mul_smul, ← mul_smul,
      ← hA, smul_height_of_apply_one_zero hA10, lt_div_iff₀ hN]
    show _ < r
    linarith [C.height_pos i]

/-- A space with a torus end is no image of a compact set, so a group that uniformizes it has
cusps. -/
theorem nonempty_of_torusEnd (C : CuspCover Γ κ) (hq : IsQuotientCoveringMap q Γ)
    (he : IsClosedEmbedding e) : Nonempty κ := by
  by_contra hne
  rw [not_nonempty_iff] at hne
  have hK : range q ⊆ q '' C.core := by
    rintro _ ⟨p, rfl⟩
    obtain ⟨d, hd | ⟨i, -⟩⟩ := C.exists_smul_mem p
    · exact ⟨_, hd, hq.map_smul d⟩
    · exact hne.elim i
  have : CompactSpace X := ⟨(C.isCompact_core.image hq.isCoveringMap.continuous).of_isClosed_subset
    isClosed_univ (hq.surjective.range_eq ▸ hK)⟩
  have h := ((he.isCompact_preimage isCompact_univ).image
    (continuous_subtype_val.comp continuous_snd)).isClosed
  rw [preimage_univ, image_univ] at h
  have h0 : (0 : ℝ) ∈ closure (Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]; norm_num
  have hsub : Ioc (0 : ℝ) 1 ⊆ range (Subtype.val ∘ (Prod.snd : Torus × Ioc (0 : ℝ) 1 → _)) :=
    fun t ht => ⟨((1, 1), ⟨t, ht⟩), rfl⟩
  obtain ⟨x, hx⟩ := closure_minimal hsub h h0
  exact absurd x.2.2.1 (by simp [show (x.2 : ℝ) = 0 from hx])

/-- A torus end with relatively compact complement makes a group with a cusp cover a group with
one cusp, whose lattice is a conjugate of the periods of the end; so any two generators of the
periods are the meridian and the longitude of cusp data. -/
theorem exists_isCuspData_of_endLift (C : CuspCover Γ κ) (hΓ : IsUniformizingGroup Γ X)
    (hlift : ∀ γ : Γ, ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1)
    (hq : IsQuotientCoveringMap q Γ) (he : IsClosedEmbedding e)
    (hrest : IsCompact (e '' {x | (x.2 : ℝ) < 1})ᶜ) (hL : ∀ w, q (L w) = e (endExp w))
    (hδ : ∀ n w, L (endShift n w) = δ (Multiplicative.ofAdd n) • L w) {m l : Γ}
    (hml : ∀ γ : Γ, γ ∈ δ.range ↔ ∃ a b : ℤ, γ = m ^ a * l ^ b) :
    ∃ (g : SL(2, ℂ)) (h : ℝ) (τ : ℂ),
      IsCuspData Γ (fun _ : Unit => g) (fun _ => h) (fun _ => m) (fun _ => l) (fun _ => τ) := by
  obtain ⟨γ, htoP, hfromP⟩ := C.exists_conj_lattice hΓ hlift hq he hrest hL hδ
  have hone : ∀ i k : κ, i = k := fun i k => by
    obtain ⟨a, b, hab⟩ := hfromP k _ (htoP i 1 0)
    refine C.eq_of_conj_translation hlift (d := γ k * (γ i)⁻¹) (a := a) (b := b) ?_
    rw [← hab]
    group
  obtain ⟨i⟩ := C.nonempty_of_torusEnd hq he
  -- the frame in which `m` is the translation by one
  obtain ⟨a₁, b₁, hm⟩ := hfromP i m ((hml m).2 ⟨1, 0, by simp⟩)
  obtain ⟨a₂, b₂, hl⟩ := hfromP i l ((hml l).2 ⟨0, 1, by simp⟩)
  set v : ℂ := (a₁ : ℂ) * C.first i + (b₁ : ℂ) * C.second i with hvdef
  set w : ℂ := (a₂ : ℂ) * C.first i + (b₂ : ℂ) * C.second i with hwdef
  have hlat : ∀ a b : ℤ, ∃ a' b' : ℤ,
      (a : ℂ) * C.first i + (b : ℂ) * C.second i = (a' : ℂ) * v + (b' : ℂ) * w := by
    intro a b
    obtain ⟨a', b', h⟩ := (hml _).1 (htoP i a b)
    refine ⟨a', b', ?_⟩
    have h1 : C.translation i a b =
        C.translation i a₁ b₁ ^ a' * C.translation i a₂ b₂ ^ b' := by
      rw [← hm, ← hl, conj_zpow, conj_zpow,
        show γ i * m ^ a' * (γ i)⁻¹ * (γ i * l ^ b' * (γ i)⁻¹) =
          γ i * (m ^ a' * l ^ b') * (γ i)⁻¹ by group, ← h]
      group
    have h2 := congrArg (fun x : Γ => ((C.frame i)⁻¹ • x.1 (C.frame i • default)).base) h1
    simp only [Subgroup.coe_mul, Subgroup.coe_zpow, CuspCover.translation,
      ← frameTranslation_add, inv_smul_frameTranslation, inv_smul_smul] at h2
    simpa [default, hvdef, hwdef] using h2
  have hv : v ≠ 0 ∧ (w / v).im ≠ 0 := by
    by_contra hc
    obtain ⟨u, hu⟩ : ∃ u : ℂ, ∀ a' b' : ℤ, ∃ r : ℝ, (a' : ℂ) * v + (b' : ℂ) * w = r * u := by
      by_cases h0 : v = 0
      · exact ⟨w, fun a' b' => ⟨b', by simp [h0]⟩⟩
      · refine ⟨v, fun a' b' => ⟨a' + b' * (w / v).re, ?_⟩⟩
        have him : (w / v).im = 0 := by_contra fun h => hc ⟨h0, h⟩
        rw [show w = ((w / v).re : ℂ) * v by
          rw [show ((w / v).re : ℂ) = w / v from Complex.ext rfl (by simp [him]),
            div_mul_cancel₀ w h0]]
        push_cast
        rw [mul_div_cancel_right₀ _ h0, Complex.ofReal_re]
        ring
    obtain ⟨x₁, y₁, h1⟩ := hlat 1 0
    obtain ⟨x₂, y₂, h2⟩ := hlat 0 1
    obtain ⟨r₁, hr₁⟩ := hu x₁ y₁
    obtain ⟨r₂, hr₂⟩ := hu x₂ y₂
    simp only [Int.cast_one, Int.cast_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
    rw [hr₁] at h1
    rw [hr₂] at h2
    have h3 := LinearIndependent.pair_iff.1 (C.linearIndependent i) r₂ (-r₁) (by
      rw [Complex.real_smul, Complex.real_smul, h1, h2]; push_cast; ring)
    exact (C.linearIndependent i).ne_zero 0
      (show C.first i = 0 by rw [h1, neg_eq_zero.1 h3.2]; simp)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq v (n := 2) (by norm_num)
  let a' : ℂˣ := Units.mk0 a fun h0 => hv.1 (by rw [← ha, h0]; simp)
  obtain ⟨B, hB⟩ := hlift (γ i)⁻¹
  set g := B * C.frame i * dilationMatrix a' with hg
  have hconj : ∀ (x : Γ) (a₀ b₀ : ℤ), γ i * x * (γ i)⁻¹ = C.translation i a₀ b₀ →
      x.1 = frameTranslation g (((a₀ : ℂ) * C.first i + (b₀ : ℂ) * C.second i) / v) := by
    intro x a₀ b₀ hx
    rw [hg, frameTranslation_mul_dilationMatrix, show (a' : ℂ) ^ 2 = v from ha,
      mul_div_cancel₀ _ hv.1, ← conj_frameTranslation, hB]
    have h1 := congrArg Subtype.val hx.symm
    simp only [CuspCover.translation, Subgroup.coe_mul, InvMemClass.coe_inv] at h1
    rw [h1, InvMemClass.coe_inv]
    group
  have hmg := hconj m a₁ b₁ hm
  have hlg := hconj l a₂ b₂ hl
  rw [← hvdef, div_self hv.1] at hmg
  rw [← hwdef] at hlg
  set s := Complex.normSq a with hs
  have hs0 : 0 < s := Complex.normSq_pos.2 a'.ne_zero
  have hheight : ∀ p : UpperHalfSpace3,
      ((C.frame i)⁻¹ • γ i • p).height = s * (g⁻¹ • p).height := by
    intro p
    rw [show γ i • p = B⁻¹ • p by
      rw [← toIsometryEquiv_apply, map_inv, hB]
      simp [Subgroup.smul_def]
      rfl,
      show (C.frame i)⁻¹ • B⁻¹ • p = dilationMatrix a' • g⁻¹ • p by
        rw [← mul_smul, ← mul_smul]; congr 1; rw [hg]; group,
      dilationMatrix_smul_height]
    rfl
  obtain ⟨Kb, hKb, -, hband⟩ := exists_compact_band (C.linearIndependent i)
    (h₁ := C.height i + 1) (C.height_pos i)
  refine ⟨g, (C.height i + 1) / s, w / v, {
    properlyDiscontinuous := hΓ.properlyDiscontinuous
    eq_one_of_smul_eq := hΓ.eq_one_of_smul_eq
    height_pos := fun _ => div_pos (by linarith [C.height_pos i]) hs0
    tau_im_ne_zero := fun _ => hv.2
    meridian_smul := fun _ p => by
      show m.1 (g • p) = _
      rw [hmg, frameTranslation_smul]
    longitude_smul := fun _ p => by
      show l.1 (g • p) = _
      rw [hlg, frameTranslation_smul]
    eq_of_height_le := fun _ _ x p hp hxp => ⟨rfl, ?_⟩
    exists_isCompact := ?_ }⟩
  · rw [div_le_iff₀ hs0] at hp hxp
    obtain ⟨-, a₀, b₀, h⟩ := C.eq_of_mem i i (γ i * x * (γ i)⁻¹) (γ i • p)
      (by rw [hheight]; linarith)
      (by rw [mul_smul, mul_smul, inv_smul_smul, hheight]; linarith)
    refine (hml x).1 ?_
    rw [show x = (γ i)⁻¹ * C.translation i a₀ b₀ * γ i by
      rw [← show γ i * x * (γ i)⁻¹ = C.translation i a₀ b₀ from Subtype.ext h]; group]
    exact htoP i a₀ b₀
  · refine ⟨C.core ∪ (fun p => C.frame i • p) '' Kb,
      C.isCompact_core.union (hKb.image (continuous_const_smul _)), fun p => ?_⟩
    obtain ⟨d, hd | ⟨k, hk⟩⟩ := C.exists_smul_mem p
    · exact ⟨d, Or.inl (Or.inl hd)⟩
    obtain rfl := hone k i
    rcases lt_or_ge (C.height k + 1) ((C.frame k)⁻¹ • d • p).height with h1 | h1
    · refine ⟨(γ k)⁻¹ * d, Or.inr ⟨(), ?_⟩⟩
      have h2 := hheight ((γ k)⁻¹ • d • p)
      rw [smul_inv_smul] at h2
      rw [mul_smul, div_lt_iff₀ hs0]
      linarith
    · obtain ⟨q₀, hq₀, j, j', hj⟩ := hband _ ⟨hk.le, h1⟩
      refine ⟨C.translation k (-j) (-j') * d, Or.inl (Or.inr ⟨q₀, hq₀, ?_⟩)⟩
      have h3 : (C.frame k)⁻¹ • C.translation k (-j) (-j') • d • p = q₀ := by
        rw [C.inv_smul_translation_smul, hj, ← mul_smul, ← translationMatrix_add]
        push_cast
        rw [show -(j : ℂ) * C.first k + -(j' : ℂ) * C.second k +
          (j * C.first k + j' * C.second k) = 0 by ring, translationMatrix_zero', one_smul]
      show C.frame k • q₀ = _
      rw [mul_smul, ← h3, smul_inv_smul]

end CuspCover

/-- The isometries of a uniformizing group of the complement of a knot are Poincaré extensions. -/
theorem IsTube.exists_toIsometryEquiv_eq {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (hΓ : IsUniformizingGroup Γ ↥(tubeCore τ)ᶜ) (γ : Γ) :
    ∃ A : SL(2, ℂ), toIsometryEquiv A = γ.1 := by
  obtain ⟨q, hq, -, horb⟩ := hΓ.exists_isCoveringMap
  obtain ⟨A, hA⟩ := exists_eq_smul_of_isOrientableManifold hq.isLocalHomeomorph
    hτ.isOrientableManifold_compl_tubeCore γ.1 fun y => (horb _ _).2 ⟨γ, rfl⟩
  exact ⟨A, IsometryEquiv.ext fun p => (toIsometryEquiv_apply p A).trans (hA p).symm⟩

/-- A uniformizing group of finite covolume of the complement of a knot is the knot group, with
cusp data whose meridian and longitude are those of any tube about the knot. -/
theorem IsTube.exists_isCuspData {τ : SolidTorus → SphereThree} (hτ : IsTube τ)
    {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (hΓ : IsUniformizingGroup Γ ↥(tubeCore τ)ᶜ) {D : Set UpperHalfSpace3}
    (hD : IsFundamentalDomain Γ D hyperbolicMeasure) (hDf : hyperbolicMeasure D ≠ ⊤) :
    ∃ (Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* Γ) (g : SL(2, ℂ))
      (h : ℝ) (s : ℂ), IsCuspData Γ (fun _ : Unit => g) (fun _ => h)
        (fun _ => Φ hτ.meridianClass) (fun _ => Φ hτ.longitudeClass) (fun _ => s) := by
  have hlift := hτ.exists_toIsometryEquiv_eq hΓ
  obtain ⟨κ, -, ⟨C⟩⟩ := hΓ.exists_cuspCover_of_measure_ne_top hlift hD hDf
  obtain ⟨φ⟩ := hΓ.nonempty_homeomorph
  have := hΓ.properlyDiscontinuous
  have : IsCancelSMul Γ UpperHalfSpace3 :=
    isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ.eq_one_of_smul_eq
  set q := ⇑φ.symm ∘ Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)
  have hq : IsQuotientCoveringMap q Γ :=
    (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).homeomorph_comp φ.symm
  obtain ⟨e, he, -, hone, -, hrest⟩ := hτ.exists_torusEnd
  have hrest' : IsCompact (e '' {x | (x.2 : ℝ) < 1})ᶜ := by
    have := hτ.compactSpace_knotExterior
    rw [hrest, ← preimage_compl, compl_compl]
    convert isCompact_range (knotExteriorToCompl τ).continuous using 1
    ext y
    exact ⟨fun hy => ⟨⟨y.1, hy⟩, rfl⟩, fun ⟨x, hx⟩ => hx ▸ x.2⟩
  set w₀ : EndCover := ((0, 0), ⟨1, by norm_num⟩) with hw₀
  have hbase : e (endExp w₀) = hτ.torusToCompl (1, 1) := by
    show e ((Circle.exp 0, Circle.exp 0), _) = _
    rw [Circle.exp_zero]
    exact hone (1, 1)
  obtain ⟨p, hp⟩ := hq.surjective (hτ.torusToCompl (1, 1))
  obtain ⟨L, δ, hL0, hL, hδ⟩ := exists_endLift hq e (hp.trans hbase.symm)
  let e₀ : q ⁻¹' {hτ.torusToCompl (1, 1)} := ⟨p, hp⟩
  let Φ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusToCompl (1, 1)) ≃* Γ :=
    (hq.fundamentalGroupEquiv e₀).trans (MulEquiv.inv' Γ).symm
  -- the curves of the torus lift to the lifted end
  have hcurve : ∀ n : ℤ × ℤ, ∀ t : ℝ,
      q (L ((n.1 * (2 * Real.pi * t), n.2 * (2 * Real.pi * t)), ⟨1, by norm_num⟩)) =
        hτ.torusToCompl (Circle.exp (2 * Real.pi * t) ^ n.1,
          Circle.exp (2 * Real.pi * t) ^ n.2) := by
    intro n t
    rw [hL]
    show e ((Circle.exp _, Circle.exp _), _) = _
    rw [Circle.exp_intCast_mul, Circle.exp_intCast_mul]
    exact hone _
  have hclass : ∀ (n : ℤ × ℤ) (c : C(Circle, ↥(tubeCore τ)ᶜ))
      (hc1 : c 1 = hτ.torusToCompl (1, 1)),
      (∀ z, c z = hτ.torusToCompl (z ^ n.1, z ^ n.2)) →
      hq.fundamentalGroupToMulOpposite ⟨p, hp.trans hc1.symm⟩ (curveClass c) =
        MulOpposite.op (δ (Multiplicative.ofAdd n)) := by
    intro n c hc1 hc
    refine fundamentalGroupToMulOpposite_curveClass hq c ⟨p, hp.trans hc1.symm⟩
      ⟨fun t => L ((n.1 * (2 * Real.pi * t), n.2 * (2 * Real.pi * t)), ⟨1, by norm_num⟩),
        L.continuous.comp (by fun_prop)⟩ ?_ ?_ fun t => (hcurve n t).trans (hc _).symm
    · simpa [hw₀] using hL0
    · show L _ = δ (Multiplicative.ofAdd n) • p
      rw [← hL0, ← hδ]
      simp [endShift, hw₀, mul_comm]
  have hμ : Φ hτ.meridianClass = (δ (Multiplicative.ofAdd (0, 1)))⁻¹ := by
    show (MulEquiv.inv' Γ).symm (hq.fundamentalGroupToMulOpposite e₀ (curveClass hτ.meridianLoop))
      = _
    refine (MulEquiv.symm_apply_eq _).2
      ((hclass (0, 1) hτ.meridianLoop rfl fun z => by simp [IsTube.meridianLoop]).trans ?_)
    simp
  have hlam : Φ hτ.longitudeClass = (δ (Multiplicative.ofAdd (1, 0)))⁻¹ := by
    show (MulEquiv.inv' Γ).symm
      (hq.fundamentalGroupToMulOpposite e₀ (curveClass hτ.longitudeLoop)) = _
    refine (MulEquiv.symm_apply_eq _).2
      ((hclass (1, 0) hτ.longitudeLoop rfl fun z => by simp [IsTube.longitudeLoop]).trans ?_)
    simp
  obtain ⟨g, h, s, hdata⟩ := C.exists_isCuspData_of_endLift hΓ hlift hq he hrest' hL hδ
    (m := Φ hτ.meridianClass) (l := Φ hτ.longitudeClass) fun x => by
      have key : ∀ a b : ℤ, Φ hτ.meridianClass ^ a * Φ hτ.longitudeClass ^ b =
          δ (Multiplicative.ofAdd (-b, -a)) := fun a b => by
        rw [hμ, hlam]
        simp only [inv_zpow', ← map_zpow, ← map_mul, ← ofAdd_zsmul, ← ofAdd_add]
        congr 2
        ext <;> simp
      simp only [key]
      constructor
      · rintro ⟨n, rfl⟩
        exact ⟨-n.toAdd.2, -n.toAdd.1, by simp⟩
      · rintro ⟨a, b, rfl⟩
        exact ⟨_, rfl⟩
  exact ⟨Φ, g, h, s, hdata⟩

end Canon

end
