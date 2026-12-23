import Canon.Lemmas.NormalSurfaces.Crushing.Filling
import Canon.Published3.Topology.ConeOn

/-!
# Cones on subsets of a space

A subset of a space is a cone on a part of it, for the proof, if it is an image of the part times
the interval in which only the points of the end are identified.  A cone in the official sense,
homeomorphic to the abstract cone, is one for the proof.  For a compact part of a Hausdorff space,
as in all uses, the two notions agree.  Neither of these two conditions can be left out.
-/

open Set unitInterval

namespace Published3.Links.ConeOn

variable {X : Type*} [TopologicalSpace X] {A R : Set X}

omit [TopologicalSpace X] in
/-- Two points have one image in the cone only if they are equal or both at the vertex. -/
theorem eq_or_of_mk_eq {p p' : R × I}
    (h : (Quot.mk _ p : ClosedCone R) = Quot.mk _ p') : p = p' ∨ p.2 = 0 ∧ p'.2 = 0 := by
  have key : ∀ q q' : R × I, Relation.EqvGen (fun a b : R × I => a.2 = 0 ∧ b.2 = 0) q q' →
      q = q' ∨ q.2 = 0 ∧ q'.2 = 0 := fun q q' hq => by
    induction hq with
    | rel _ _ h => exact .inr h
    | refl _ => exact .inl rfl
    | symm _ _ _ ih => exact ih.imp Eq.symm And.symm
    | trans _ _ _ _ _ ih ih' =>
      rcases ih with e | e
      · exact e ▸ ih'
      · rcases ih' with e' | e'
        · exact .inr (e' ▸ e)
        · exact .inr ⟨e.1, e'.2⟩
  exact key p p' (Quot.eqvGen_exact h)

/-- Every official cone is a cone for the proof. -/
theorem isConeOn_of_official (h : Published3.IsConeOn A R) : NormalSurfaces.IsConeOn A R := by
  obtain ⟨e, he⟩ := h
  refine ⟨fun p => e (Quot.mk _ (p.1, σ p.2)), ?_, ?_, fun a => ?_, fun a b => ?_, fun p p' h => ?_⟩
  · exact continuous_subtype_val.comp (e.continuous.comp (continuous_quot_mk.comp
      (continuous_fst.prodMk (continuous_symm.comp continuous_snd))))
  · refine Subset.antisymm (range_subset_iff.2 fun p => (e _).2) fun a ha => ?_
    obtain ⟨⟨x, s⟩, hx⟩ := Quot.exists_rep (e.symm ⟨a, ha⟩)
    refine ⟨(x, σ s), ?_⟩
    show (e (Quot.mk _ (x, σ (σ s))) : X) = a
    rw [symm_symm, hx, e.apply_symm_apply]
  · simpa using he a
  · exact congrArg (fun c => (e c : X)) (Quot.sound ⟨symm_one, symm_one⟩)
  · rcases eq_or_of_mk_eq (e.injective (Subtype.ext h)) with h | h
    · exact .inl (Prod.ext (congrArg Prod.fst h :)
        (symm_bijective.injective (congrArg Prod.snd h :)))
    · exact .inr ⟨by simpa using h.1, by simpa using h.2⟩

/-- **Cones** on a compact subset of a Hausdorff space: the notion of the proof is the official
one. -/
theorem isConeOn_iff [T2Space X] (hR : IsCompact R) :
    NormalSurfaces.IsConeOn A R ↔ Published3.IsConeOn A R := by
  refine ⟨?_, isConeOn_of_official⟩
  rintro ⟨Q, hQ, hA, h0, h1, hinj⟩
  have : CompactSpace R := isCompact_iff_compactSpace.1 hR
  let f : ClosedCone R → A := Quot.lift (fun p => ⟨Q (p.1, σ p.2), hA.subset ⟨_, rfl⟩⟩)
    fun p p' h => Subtype.ext (by
      show Q (p.1, σ p.2) = Q (p'.1, σ p'.2)
      rw [h.1, h.2, symm_zero]
      exact h1 _ _)
  have hf : Continuous f := continuous_quot_lift _ ((hQ.comp (continuous_fst.prodMk
    (continuous_symm.comp continuous_snd))).subtype_mk _)
  have hbij : Function.Bijective f := by
    refine ⟨fun c c' h => ?_, fun a => ?_⟩
    · obtain ⟨p, rfl⟩ := Quot.exists_rep c
      obtain ⟨p', rfl⟩ := Quot.exists_rep c'
      rcases hinj _ _ (congrArg Subtype.val h) with h | h
      · exact congrArg _ (Prod.ext (congrArg Prod.fst h :)
          (symm_bijective.injective (congrArg Prod.snd h :)))
      · exact Quot.sound ⟨by simpa using h.1, by simpa using h.2⟩
    · obtain ⟨p, hp⟩ := hA.superset a.2
      exact ⟨Quot.mk _ (p.1, σ p.2), Subtype.ext (by
        show Q (p.1, σ (σ p.2)) = a
        rw [symm_symm]
        exact hp)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij) hf, fun x => by
    show Q (x, σ 1) = x
    rw [symm_one]
    exact h0 x⟩

/-- The height of a point of a cone above the vertex. -/
def height (R : Set X) : C(ClosedCone R, I) where
  toFun := Quot.lift Prod.snd fun _ _ h => h.1.trans h.2.symm
  continuous_toFun := continuous_quot_lift _ continuous_snd

/-- The points of height `1` of an official cone are those of its base. -/
theorem height_eq_one_iff {e : ClosedCone R ≃ₜ A} (he : ∀ x : R, (e (Quot.mk _ (x, 1)) : X) = x)
    (a : A) : height R (e.symm a) = 1 ↔ (a : X) ∈ R := by
  constructor
  · intro h
    obtain ⟨⟨r, s⟩, hr⟩ := Quot.exists_rep (e.symm a)
    obtain rfl : s = 1 := by rw [← h, ← hr]; rfl
    have := he r
    rw [hr, e.apply_symm_apply] at this
    exact this ▸ r.2
  · intro h
    rw [show a = e (Quot.mk _ (⟨a, h⟩, 1)) from Subtype.ext (he ⟨a, h⟩).symm, e.symm_apply_apply]
    rfl

/-- The base of an official cone is closed in it. -/
theorem isClosed_preimage_base (h : Published3.IsConeOn A R) :
    IsClosed ((↑) ⁻¹' R : Set A) := by
  obtain ⟨e, he⟩ := h
  have : ((↑) ⁻¹' R : Set A) = (fun a => height R (e.symm a)) ⁻¹' {1} :=
    Set.ext fun a => (height_eq_one_iff he a).symm
  rw [this]
  exact isClosed_singleton.preimage ((height R).continuous.comp e.symm.continuous)

/-- The half-open arc of a parabola that ends at the origin. -/
def arc : Set (ℝ × ℝ) :=
  (fun u : ℝ => (u, u ^ 2)) '' Ioc 0 1

/-- The segments from the points of the arc to the origin. -/
def fan (p : arc × I) : ℝ × ℝ :=
  (1 - p.2 : ℝ) • (p.1 : ℝ × ℝ)

/-- **Compactness is needed.**  The segments from the points of a half-open arc in the plane to the
missing end of the arc are a cone on the arc for the proof, but no official one. -/
theorem isConeOn_fan : NormalSurfaces.IsConeOn (range fan) arc ∧
    ¬ Published3.IsConeOn (range fan) arc := by
  refine ⟨⟨fan, by unfold fan; fun_prop, rfl, fun a => by simp [fan], fun a b => by simp [fan], ?_⟩,
    fun h => ?_⟩
  · rintro ⟨⟨_, u, hu, rfl⟩, s⟩ ⟨⟨_, v, hv, rfl⟩, t⟩ h
    have h1 : (1 - s : ℝ) * u = (1 - t : ℝ) * v := congrArg Prod.fst h
    have h2 : (1 - s : ℝ) * u ^ 2 = (1 - t : ℝ) * v ^ 2 := congrArg Prod.snd h
    by_cases hs : (1 - s : ℝ) = 0
    · rw [hs, zero_mul, eq_comm, mul_eq_zero, or_iff_left hv.1.ne'] at h1
      exact .inr ⟨Subtype.ext (sub_eq_zero.1 hs).symm, Subtype.ext (sub_eq_zero.1 h1).symm⟩
    · have huv : u = v := by
        have h3 : (1 - s : ℝ) * u * (u - v) = 0 := by
          linear_combination h2 - v * h1
        rcases mul_eq_zero.1 h3 with h3 | h3
        · exact absurd h3 (mul_ne_zero hs hu.1.ne')
        · exact sub_eq_zero.1 h3
      subst huv
      have hst : s = t := Subtype.ext (by linarith [mul_right_cancel₀ hu.1.ne' h1])
      subst hst
      exact .inl rfl
  · obtain ⟨C, hC, hCR⟩ := isClosed_induced_iff.1 (isClosed_preimage_base h)
    have h1 : arc ⊆ C := fun x hx => by
      have h2 : x ∈ range fan := ⟨(⟨x, hx⟩, 0), by simp [fan]⟩
      have h3 : (⟨x, h2⟩ : range fan) ∈ ((↑) ⁻¹' arc : Set (range fan)) := hx
      rwa [← hCR] at h3
    have h2 : (0 : ℝ × ℝ) ∈ C := closure_minimal h1 hC (image_closure_subset_closure_image
      (by fun_prop) ⟨0, by simp [closure_Ioc], by simp⟩)
    have h3 : (0 : ℝ × ℝ) ∈ range fan := ⟨(⟨_, 1, ⟨one_pos, le_rfl⟩, rfl⟩, 1), by simp [fan]⟩
    have h4 : (⟨0, h3⟩ : range fan) ∈ ((↑) ⁻¹' C : Set (range fan)) := h2
    rw [hCR] at h4
    obtain ⟨u, hu, h⟩ := h4
    exact hu.1.ne' (congrArg Prod.fst h)

/-- The interval with the trivial topology. -/
def CoarseInterval : Type :=
  I

instance : TopologicalSpace CoarseInterval :=
  ⊤

instance : IndiscreteTopology CoarseInterval :=
  ⟨rfl⟩

/-- **The Hausdorff condition is needed.**  The interval with the trivial topology is a cone on its
end for the proof, but no official one. -/
theorem isConeOn_coarseInterval :
    NormalSurfaces.IsConeOn univ ({(0 : I)} : Set CoarseInterval) ∧
      ¬ Published3.IsConeOn univ ({(0 : I)} : Set CoarseInterval) := by
  refine ⟨⟨Prod.snd, continuous_of_indiscreteTopology, ?_, fun a => a.2.symm, fun _ _ => rfl,
    fun p p' h => .inl (Prod.ext (Subtype.ext (p.1.2.trans p'.1.2.symm)) h)⟩, fun h => ?_⟩
  · exact eq_univ_of_forall fun t => ⟨(⟨_, rfl⟩, t), rfl⟩
  · have := (Topology.IsInducing.subtypeVal (t := (univ : Set CoarseInterval))).indiscreteTopology
    rcases (IndiscreteTopology.isClosed_iff _).1 (isClosed_preimage_base h) with h | h
    · exact (h.subset (rfl : (⟨(0 : I), mem_univ _⟩ : (univ : Set CoarseInterval)) ∈ _) :)
    · exact one_ne_zero (α := I) (h.superset (mem_univ ⟨(1 : I), mem_univ _⟩))

end Published3.Links.ConeOn
