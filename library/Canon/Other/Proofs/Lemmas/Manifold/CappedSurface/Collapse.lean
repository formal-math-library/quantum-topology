import Canon.Other.Proofs.Lemmas.Manifold.CollapsedBoundary
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FillingTopology
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Exterior
import Canon.Other.Proofs.Manifold.CappedSurface

/-!
# The topology of a capped-off surface

A capped-off surface is its surface with the boundary circle collapsed to a point, so a surface
of genus `g` caps off to a closed surface of genus `g`.

## Main results

* `Canon.IsCappedOffSurface.exists_collapse`, `Canon.IsCappedOffSurface.isSurfaceOfType`
-/

noncomputable section

open Set Topology

namespace Canon

variable {N : Type*} [TopologicalSpace N] {τ : SolidTorus → SphereThree}
  {A : Set SphereThree} {Q : Set N}

/-- Capping off collapses the boundary circle of the surface to a point and does nothing else: the
capped-off surface is the image of a map which identifies two points only if both lie on the
core. -/
theorem IsCappedOffSurface.exists_collapse (h : IsCappedOffSurface τ A Q) :
    ∃ (f : A → N) (c : N), Continuous f ∧ Set.range f = Q ∧
      (∀ a : A, f a = c ↔ (a : SphereThree) ∈ tubeCore τ) ∧
      ∀ a b : A, f a = f b → a = b ∨ (f a = c ∧ f b = c) := by
  obtain ⟨-, hτ, j, g, hN, hcol, hglue, rfl⟩ := h
  classical
  have T := (hτ.isTube ()).isEmbedding
  let e := T.toHomeomorph
  have hE : IsClosed (knotExterior τ) := (hτ.isTube ()).isClosed_knotExterior
  have memE : ∀ x : SphereThree, x ∉ knotExterior τ ↔ ∃ p ∈ SolidTorus.openPart, τ p = x := by
    intro x; simp [knotExterior, tubeExterior]
  choose φ hφ using fun z : Circle => show ∃ w : Circle,
      g () (SolidTorus.boundaryMap (1, w)) =
        j ⟨τ (SolidTorus.boundaryMap (z, 1)), hτ.boundary_mem () (z, 1)⟩ by
    obtain ⟨-, ⟨⟨u, w⟩, hu, rfl⟩, he⟩ := hglue.symm.subset
      (mem_image_of_mem j (show (⟨τ (SolidTorus.boundaryMap (z, 1)),
        hτ.boundary_mem () (z, 1)⟩ : knotExterior τ) ∈ {x : knotExterior τ | (x : SphereThree) ∈
          τ '' (SolidTorus.boundaryMap '' SolidTorus.longitude)} from ⟨_, ⟨(z, 1), rfl, rfl⟩, rfl⟩))
    obtain rfl : u = 1 := hu
    exact ⟨w, he⟩
  have hemb : IsEmbedding fun w : Circle => g () (SolidTorus.boundaryMap (1, w)) :=
    ((hN.isClosedEmbedding_solidTorus ()).comp
      ((SolidTorus.continuous_boundaryMap.comp (by fun_prop : Continuous fun w : Circle =>
        ((1 : Circle), w))).isClosedEmbedding fun a b hab => by
          simpa using SolidTorus.boundaryMap_injective hab)).isEmbedding
  have φcont : Continuous φ := by
    rw [hemb.continuous_iff]
    refine Continuous.congr ?_ fun z => (hφ z).symm
    exact hN.isClosedEmbedding.continuous.comp ((T.continuous.comp
      (SolidTorus.continuous_boundaryMap.comp (by fun_prop))).subtype_mk _)
  let cone : SolidTorus → SolidTorus := fun p => (1, ⟨((p.2 : ℂ).re : ℂ) * φ p.1, by
    have h1 := Complex.abs_re_le_norm (p.2 : ℂ)
    have h2 : ‖(p.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 p.2.2
    simp [Circle.norm_coe]; linarith⟩)
  have conecont : Continuous cone := by fun_prop
  let f : A → N := fun a => if ha : (a : SphereThree) ∈ knotExterior τ then j ⟨a, ha⟩
    else if hb : (a : SphereThree) ∈ range τ then g () (cone (e.symm ⟨a, hb⟩))
    else g () (1, ⟨0, by simp⟩)
  have onRay : ∀ (a : A) p, τ p = a → ∃ r ∈ Icc (0 : ℝ) 1, (p.2 : ℂ) = r := fun a p hp => by
    obtain ⟨q, hq, hqe⟩ := hcol.subset ⟨a.2, p, hp⟩
    rwa [← T.injective (hqe.trans hp.symm)]
  have fE : ∀ (a : A) (ha : (a : SphereThree) ∈ knotExterior τ), f a = j ⟨a, ha⟩ :=
    fun a ha => dite_cond_eq_true (eq_true ha)
  have fT : ∀ (a : A) p, τ p = a → f a = g () (cone p) := fun a p hp => by
    have hb : (a : SphereThree) ∈ range τ := ⟨p, hp⟩
    have hep : e.symm ⟨a, hb⟩ = p := e.injective (by
      rw [e.apply_symm_apply]; exact Subtype.ext hp.symm)
    by_cases ha : (a : SphereThree) ∈ knotExterior τ
    · obtain ⟨r, hr, hre⟩ := onRay a p hp
      have hnot : ¬ ‖(p.2 : ℂ)‖ < 1 := fun hlt => (memE _).2 ⟨p, hlt, hp⟩ ha
      obtain rfl : r = 1 := le_antisymm hr.2 (by
        simpa [hre, abs_of_nonneg hr.1] using hnot)
      have hp1 : p = SolidTorus.boundaryMap (p.1, 1) :=
        Prod.ext rfl (Subtype.ext (by simpa [SolidTorus.boundaryMap] using hre))
      have hc : cone p = SolidTorus.boundaryMap (1, φ p.1) :=
        Prod.ext rfl (Subtype.ext (by simp [cone, SolidTorus.boundaryMap, hre]))
      rw [fE a ha, hc, hφ]
      exact congrArg j (Subtype.ext (hp.symm.trans (congrArg τ hp1)))
    · simp only [f, dif_neg ha, dif_pos hb, hep]
  have tube : ∀ a : A, (a : SphereThree) ∉ knotExterior τ →
      ∃ (p : SolidTorus) (r : ℝ), τ p = a ∧ 0 ≤ r ∧ r < 1 ∧ (p.2 : ℂ) = r := fun a ha => by
    obtain ⟨p, hp, hpe⟩ := (memE _).1 ha
    obtain ⟨r, hr, hre⟩ := onRay a p hpe
    exact ⟨p, r, hpe, hr.1, (le_abs_self r).trans_lt (by simpa [SolidTorus.openPart, hre] using hp),
      hre⟩
  -- a point of the open disc is not in the copy of the exterior
  have outside : ∀ q : SolidTorus, ‖(q.2 : ℂ)‖ < 1 → g () q ∉ range j := fun q hq hqj => by
    obtain ⟨-, ⟨t, rfl⟩, ht⟩ := (hN.inter_eq ()).subset ⟨hqj, q, rfl⟩
    rw [← (hN.isClosedEmbedding_solidTorus ()).injective ht] at hq
    exact absurd hq (SolidTorus.boundaryMap_notMem_openPart t)
  refine ⟨f, g () (1, ⟨0, by simp⟩), ?_, ?_, fun a => ?_, fun a b hab => ?_⟩
  · have hu : {a : A | (a : SphereThree) ∈ knotExterior τ} ∪ {a : A | (a : SphereThree) ∈ range τ}
        = univ := eq_univ_of_forall fun a => (em _).imp id fun ha =>
      let ⟨p, _, hp⟩ := (memE _).1 ha; ⟨p, hp⟩
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hE.preimage continuous_subtype_val)
      ((isCompact_range T.continuous).isClosed.preimage continuous_subtype_val)
    · rw [continuousOn_iff_continuous_domRestrict]
      exact (hN.isClosedEmbedding.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)).congr
          fun a => (fE a.1 a.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      refine ((hN.isClosedEmbedding_solidTorus ()).continuous.comp (conecont.comp
        (e.symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun a => a.2)))).congr
          fun a => (fT a.1 _ ?_).symm
      exact congrArg Subtype.val (e.apply_symm_apply ⟨_, a.2⟩)
  · refine Subset.antisymm ?_ ?_
    · rintro - ⟨a, rfl⟩
      by_cases ha : (a : SphereThree) ∈ knotExterior τ
      · exact Or.inl ⟨⟨a, ha⟩, a.2, (fE a ha).symm⟩
      · obtain ⟨p, r, hp, -⟩ := tube a ha
        exact Or.inr ⟨cone p, rfl, (fT a p hp).symm⟩
    · rintro - (⟨x, hx, rfl⟩ | ⟨⟨u, v⟩, rfl, rfl⟩)
      · exact ⟨⟨x, hx⟩, fE _ x.2⟩
      obtain ⟨w, hw⟩ : ∃ w : Circle, (v : ℂ) = (‖(v : ℂ)‖ : ℂ) * w :=
        ⟨Circle.exp (Complex.arg v), by
          rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I]⟩
      obtain ⟨x, ⟨-, ⟨⟨z, o⟩, ho, rfl⟩, hxe⟩, hxj⟩ :=
        hglue.subset ⟨SolidTorus.boundaryMap (1, w), ⟨(1, w), rfl, rfl⟩, rfl⟩
      obtain rfl : o = 1 := ho
      have hφz : φ z = w := hemb.injective
        ((hφ z).trans ((congrArg j (Subtype.ext hxe)).trans hxj))
      have hv : ‖(v : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
      let p : SolidTorus := (z, ⟨(‖(v : ℂ)‖ : ℂ), by simpa using hv⟩)
      have hpA : τ p ∈ A := (hcol.symm.subset
        ⟨p, ⟨_, ⟨norm_nonneg _, hv⟩, rfl⟩, rfl⟩).1
      refine ⟨⟨τ p, hpA⟩, (fT _ p rfl).trans (congrArg (g ())
        (Prod.ext rfl (Subtype.ext ?_)))⟩
      simpa [cone, p, hφz] using hw.symm
  · constructor
    · intro hac
      have ha : (a : SphereThree) ∉ knotExterior τ := fun ha =>
        outside (1, ⟨0, by simp⟩) (by simp) ⟨⟨a, ha⟩, (fE a ha).symm.trans hac⟩
      obtain ⟨p, r, hp, -, -, hre⟩ := tube a ha
      have := congrArg (fun q : SolidTorus => (q.2 : ℂ))
        ((hN.isClosedEmbedding_solidTorus ()).injective ((fT a p hp).symm.trans hac))
      simp [cone, hre] at this
      refine ⟨p.1, Eq.trans (congrArg τ (show SolidTorus.core p.1 = p from
        Prod.ext rfl (Subtype.ext ?_))) hp⟩
      simp [SolidTorus.core, hre, this]
    · rintro ⟨z, hz⟩
      rw [fT a (SolidTorus.core z) hz]
      exact congrArg (g ()) (Prod.ext rfl (Subtype.ext (by simp [cone, SolidTorus.core])))
  · have mixed : ∀ a b : A, (a : SphereThree) ∈ knotExterior τ →
        (b : SphereThree) ∉ knotExterior τ → f a ≠ f b := fun a b ha hb he => by
      obtain ⟨p, r, hp, hr0, hr1, hre⟩ := tube b hb
      exact outside (cone p) (by simp [cone, hre, Circle.norm_coe, abs_of_nonneg hr0]; exact hr1)
        ⟨⟨a, ha⟩, (fE a ha).symm.trans (he.trans (fT b p hp))⟩
    by_cases ha : (a : SphereThree) ∈ knotExterior τ <;>
      by_cases hb : (b : SphereThree) ∈ knotExterior τ
    · rw [fE a ha, fE b hb] at hab
      have hj := congrArg Subtype.val (hN.isClosedEmbedding.injective hab)
      exact Or.inl (Subtype.ext hj)
    · exact absurd hab (mixed a b ha hb)
    · exact absurd hab.symm (mixed b a hb ha)
    obtain ⟨p, r, hp, hr0, -, hre⟩ := tube a ha
    obtain ⟨q, s, hq, hs0, -, hse⟩ := tube b hb
    rw [fT a p hp, fT b q hq] at hab
    have h2 := congrArg (fun q : SolidTorus => (q.2 : ℂ))
      ((hN.isClosedEmbedding_solidTorus ()).injective hab)
    simp only [cone, hre, hse, Complex.ofReal_re] at h2
    have hrs : r = s := by
      simpa [abs_of_nonneg, hr0, hs0, Circle.norm_coe] using congrArg norm h2
    subst hrs
    rcases eq_or_ne r 0 with rfl | hr
    · refine Or.inr ⟨(fT a p hp).trans ?_, (fT b q hq).trans ?_⟩ <;>
        exact congrArg (g ()) (Prod.ext rfl (Subtype.ext (by simp [cone, hre, hse])))
    refine Or.inl (Subtype.ext ?_)
    have hφpq : φ p.1 = φ q.1 :=
      Subtype.ext (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hr) h2)
    have hj := hN.isClosedEmbedding.injective
      ((hφ p.1).symm.trans ((congrArg (fun w => g () (SolidTorus.boundaryMap (1, w))) hφpq).trans
        (hφ q.1)))
    have ht := SolidTorus.boundaryMap_injective (T.injective (congrArg Subtype.val hj))
    have hpq : p.1 = q.1 := (Prod.mk.inj ht).1
    rw [← hp, ← hq, show p = q from Prod.ext hpq (Subtype.ext (hre.trans hse.symm))]

/-- A surface of genus `g` caps off to a closed surface of genus `g`; so genus one gives a
torus. -/
theorem IsCappedOffSurface.isSurfaceOfType {N : Type} [TopologicalSpace N] {Q : Set N} {g : ℕ}
    (h : IsCappedOffSurface τ A Q) (hA : IsSurfaceOfType g 1 A) : IsSurfaceOfType g 0 Q := by
  obtain ⟨f, c, hf, hQ, hfc, hinj⟩ := h.exists_collapse
  obtain ⟨⟨g', -, hbd⟩, hτ, j, i, hN, hcol, -, -⟩ := h
  have : T2Space N := hN.t2Space_of_t2Space
  have T := (hτ.isTube ()).isEmbedding
  have mem : ∀ p : Circle × unitInterval,
      τ (p.1, ⟨((p.2 : ℝ) : ℂ), by simp [abs_of_nonneg p.2.2.1, p.2.2.2]⟩) ∈ A := fun p =>
    (hcol.symm.subset ⟨_, ⟨p.2, p.2.2, rfl⟩, rfl⟩).1
  let ι : C(Circle × unitInterval, A) := ⟨fun p => ⟨_, mem p⟩,
    (T.continuous.comp (Continuous.prodMk continuous_fst ((Complex.continuous_ofReal.comp
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _))).subtype_mk _⟩
  have hι : Function.Injective ι := fun p q hpq => by
    obtain ⟨h1, h2⟩ := Prod.mk.inj (T.injective (congrArg Subtype.val hpq))
    exact Prod.ext h1 (Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h2)))
  have hval : ∀ (a : A) (p : SolidTorus), τ p = a → ∃ q : Circle × unitInterval,
      ι q = a ∧ ((q.2 : ℝ) : ℂ) = p.2 := fun a p hp => by
    obtain ⟨p', ⟨r, hr, hre⟩, he⟩ := hcol.subset ⟨a.2, p, hp⟩
    obtain rfl := T.injective (he.trans hp.symm)
    refine ⟨(p'.1, ⟨r, hr⟩), Subtype.ext (Eq.trans ?_ hp), hre.symm⟩
    exact congrArg τ (Prod.ext rfl (Subtype.ext hre.symm))
  have hopen : IsOpen (ι '' {p | (p.2 : ℝ) < 1}) := by
    have e : ι '' {p | (p.2 : ℝ) < 1} = {a : A | (a : SphereThree) ∈ (knotExterior τ)ᶜ} := by
      ext a
      simp only [knotExterior, tubeExterior, compl_compl, iUnion_const, mem_ofPred_eq]
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact ⟨(q.1, ⟨((q.2 : ℝ) : ℂ), by simp [abs_of_nonneg q.2.2.1, q.2.2.2]⟩),
          by simpa [SolidTorus.openPart, abs_of_nonneg q.2.2.1] using hq, rfl⟩
      · rintro ⟨p, hp, hpa⟩
        obtain ⟨q, hq, hqp⟩ := hval a p hpa
        exact ⟨q, by simpa [SolidTorus.openPart, ← hqp, abs_of_nonneg q.2.2.1] using hp, hq⟩
    rw [e]
    exact (hτ.isTube ()).isClosed_knotExterior.isOpen_compl.preimage continuous_subtype_val
  have hcore : ∀ a : A, (a : SphereThree) ∈ tubeCore τ ↔ a ∈ manifoldBoundary 2 A := fun a => by
    rw [← hbd]
    exact Subtype.val_injective.mem_set_image
  have hzero : manifoldBoundary 2 A = ι '' {p | (p.2 : ℝ) = 0} := by
    ext a
    rw [← hcore]
    constructor
    · rintro ⟨z, hz⟩
      obtain ⟨q, hq, hqp⟩ := hval a _ hz
      exact ⟨q, Complex.ofReal_eq_zero.1 hqp, hq⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨q.1, congrArg τ (Prod.ext rfl (Subtype.ext (by
        show (0 : ℂ) = ((q.2 : ℝ) : ℂ)
        rw [(hq : (q.2 : ℝ) = 0), Complex.ofReal_zero])))⟩
  let F : C(A, Q) := ⟨fun a => ⟨f a, hQ ▸ mem_range_self a⟩, hf.subtype_mk _⟩
  have hsurj : Function.Surjective F := by
    rintro ⟨y, hy⟩
    obtain ⟨a, rfl⟩ := hQ.symm.subset hy
    exact ⟨a, rfl⟩
  obtain ⟨a₀, ha₀⟩ : ∃ a : A, (a : SphereThree) ∈ tubeCore τ :=
    ⟨ι (1, 0), (hcore _).2 (hzero.symm.subset ⟨_, rfl, rfl⟩)⟩
  refine hA.collapse_boundary ι hι hopen hzero F hsurj (F a₀) (fun a => ?_) fun a b hab =>
    (hinj a b (congrArg Subtype.val hab)).imp id fun e =>
      Subtype.ext (e.1.trans ((hfc a₀).2 ha₀).symm)
  rw [← hcore, ← hfc, Subtype.ext_iff]
  show f a = f a₀ ↔ _
  rw [(hfc a₀).2 ha₀]

end Canon

end
