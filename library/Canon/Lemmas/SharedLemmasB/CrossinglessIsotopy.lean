/-
Ambient isotopy of curve diagrams without crossings, as families of curves and as sets of points.
-/
import Canon.Lemmas.SharedLemmasB.CrossinglessDiagram
import Canon.Lemmas.CurveDiagram.Reparam
import Canon.Lemmas.MarkedSurface.CircleReparam

/-!
# Ambient isotopy of diagrams without crossings

Two curve diagrams are ambient isotopic when an isotopy of the surface that fixes the marked points
carries the first to the second. For families of parametrised curves this means that the end of the
isotopy carries the curves to the curves up to a change of parameters,
`CurveDiagram.AmbientIsotopic`; for sets of points it carries the set to the set,
`MarkedSurface.AmbientIsotopic`. For diagrams without crossings the two agree.

## Main statements

* `SharedLemmasB.isReparam_of_image_support`: a homeomorphism that carries the points of a diagram
  without crossings to those of another one carries the curves to the curves.
* `SharedLemmasB.ambientIsotopic_iff_support`: the comparison of the two notions.

The curves are the connected components of the unmarked points of the diagram. Between two loops the
change of parameters is a lift of a homeomorphism of the circle; between two arcs it extends a
homeomorphism of the open unit interval.
-/

open Set Topology MarkedSurface CurveDiagram
open scoped Manifold ContDiff Real

namespace SharedLemmasB

/-- Two embeddings whose ranges correspond under a homeomorphism differ by a homeomorphism of their
source. -/
theorem exists_homeomorph_comp_eq {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : X → Y} (hf : IsEmbedding f) (hg : IsEmbedding g) (φ : Y ≃ₜ Y)
    (h : φ '' range f = range g) : ∃ θ : X ≃ₜ X, ∀ x, g (θ x) = φ (f x) := by
  refine ⟨hf.toHomeomorph.trans ((φ.image (range f)).trans
    ((Homeomorph.setCongr h).trans hg.toHomeomorph.symm)), fun x => ?_⟩
  exact congrArg Subtype.val (hg.toHomeomorph.apply_symm_apply
    (Homeomorph.setCongr h (φ.image (range f) (hf.toHomeomorph x))))

/-- An increasing bijection of the open unit interval onto itself extends to the line. -/
theorem exists_homeomorph_of_strictMonoOn {θ : ℝ → ℝ} (hm : StrictMonoOn θ (Ioo 0 1))
    (hb : BijOn θ (Ioo 0 1) (Ioo 0 1)) :
    ∃ ρ : ℝ ≃ₜ ℝ, ρ '' Icc 0 1 = Icc 0 1 ∧ EqOn ρ θ (Ioo 0 1) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, g = fun s => if s ∈ Ioo (0 : ℝ) 1 then θ s else s := ⟨_, rfl⟩
  have hin : ∀ s ∈ Ioo (0 : ℝ) 1, g s = θ s := fun s hs => by rw [hg]; exact if_pos hs
  have hout : ∀ s ∉ Ioo (0 : ℝ) 1, g s = s := fun s hs => by rw [hg]; exact if_neg hs
  have hmono : StrictMono g := fun s t hst => by
    by_cases hs : s ∈ Ioo (0 : ℝ) 1 <;> by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · rw [hin s hs, hin t ht]
      exact hm hs ht hst
    · rw [hin s hs, hout t ht]
      exact (hb.mapsTo hs).2.trans_le (not_lt.1 fun h => ht ⟨hs.1.trans hst, h⟩)
    · rw [hout s hs, hin t ht]
      exact (not_lt.1 fun h => hs ⟨h, hst.trans ht.2⟩).trans_lt (hb.mapsTo ht).1
    · rwa [hout s hs, hout t ht]
  have hsurj : Function.Surjective g := fun t => by
    by_cases ht : t ∈ Ioo (0 : ℝ) 1
    · obtain ⟨s, hs, rfl⟩ := hb.surjOn ht
      exact ⟨s, hin s hs⟩
    · exact ⟨t, hout t ht⟩
  refine ⟨(hmono.orderIsoOfSurjective g hsurj).toHomeomorph, ?_, hin⟩
  have h := (hmono.orderIsoOfSurjective g hsurj).image_Icc 0 1
  have h0 : g 0 = 0 := hout 0 (by simp)
  have h1 : g 1 = 1 := hout 1 (by simp)
  simpa [h0, h1] using h

/-- A homeomorphism of the open unit interval extends to the line. -/
theorem exists_homeomorph_of_Ioo (θ : Ioo (0 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) 1) :
    ∃ ρ : ℝ ≃ₜ ℝ, ρ '' Icc 0 1 = Icc 0 1 ∧ ∀ s : Ioo (0 : ℝ) 1, ρ s = θ s := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ s : Ioo (0 : ℝ) 1, g s = θ s :=
    ⟨fun s => if h : s ∈ Ioo (0 : ℝ) 1 then θ ⟨s, h⟩ else s, fun s => dif_pos s.2⟩
  have hb : BijOn g (Ioo 0 1) (Ioo 0 1) := by
    refine ⟨fun s hs => ?_, fun s hs t ht hst => ?_, fun t ht => ?_⟩
    · rw [hg ⟨s, hs⟩]
      exact (θ ⟨s, hs⟩).2
    · rw [hg ⟨s, hs⟩, hg ⟨t, ht⟩] at hst
      exact congrArg Subtype.val (θ.injective (Subtype.ext hst))
    · exact ⟨θ.symm ⟨t, ht⟩, (θ.symm ⟨t, ht⟩).2, by rw [hg, θ.apply_symm_apply]⟩
  have hc : ContinuousOn g (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp θ.continuous).congr fun s => (hg s).symm
  rcases hc.strictMonoOn_of_injOn_Ioo zero_lt_one hb.injOn with hm | hm
  · obtain ⟨ρ, h1, h2⟩ := exists_homeomorph_of_strictMonoOn hm hb
    exact ⟨ρ, h1, fun s => (h2 s.2).trans (hg s)⟩
  · obtain ⟨ρ, h1, h2⟩ := exists_homeomorph_of_strictMonoOn (θ := fun s => 1 - g s)
      (fun s hs t ht hst => sub_lt_sub_left (hm hs ht hst) 1)
      ⟨fun s hs => ⟨sub_pos.2 (hb.mapsTo hs).2, sub_lt_self 1 (hb.mapsTo hs).1⟩,
        fun s hs t ht hst => hb.injOn hs ht (sub_right_injective hst), fun t ht => by
        obtain ⟨s, hs, hst⟩ := hb.surjOn (show 1 - t ∈ Ioo (0 : ℝ) 1 from
          ⟨sub_pos.2 ht.2, sub_lt_self 1 ht.1⟩)
        exact ⟨s, hs, (congrArg (1 - ·) hst).trans (sub_sub_cancel 1 t)⟩⟩
    refine ⟨ρ.trans (Homeomorph.subLeft 1), ?_, fun s => ?_⟩
    · change (fun s => 1 - ρ s) '' Icc 0 1 = Icc 0 1
      rw [← image_image (fun s : ℝ => 1 - s), h1]
      simp
    · exact (congrArg (1 - ·) (h2 s.2)).trans ((sub_sub_cancel 1 (g s)).trans (hg s))

/-- A continuous increasing map of the line that commutes with the translation by `1` is a
homeomorphism. -/
theorem exists_homeomorph_eq {ρ : ℝ → ℝ} (hc : Continuous ρ) (hm : StrictMono ρ)
    (h1 : ∀ s, ρ (s + 1) = ρ s + 1) : ∃ r : ℝ ≃ₜ ℝ, ∀ s, r s = ρ s := by
  have hF := CircleDeg1Lift.tendsto_atTop ⟨⟨ρ, hm.monotone⟩, h1⟩
  have hF' := CircleDeg1Lift.tendsto_atBot ⟨⟨ρ, hm.monotone⟩, h1⟩
  exact ⟨(hm.orderIsoOfSurjective ρ (hc.surjective hF hF')).toHomeomorph, fun s => rfl⟩

/-- A homeomorphism of the circle lifts to a homeomorphism of the line. -/
theorem exists_homeomorph_of_circle (θ : Circle ≃ₜ Circle) :
    ∃ ρ : ℝ ≃ₜ ℝ, ((∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1) ∧
      ∀ s, Circle.exp (2 * π * ρ s) = θ (Circle.exp (2 * π * s)) := by
  have hper : Function.Periodic (fun s : ℝ => Circle.exp (2 * π * s)) 1 := fun s => by
    simp only [mul_add, mul_one, Circle.periodic_exp (2 * π * s)]
  have hinj : ∀ s t : ℝ, Circle.exp (2 * π * s) = Circle.exp (2 * π * t) → ∃ k : ℤ, t = s + k :=
    fun s t h => by
      obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h
      exact ⟨-m, mul_left_cancel₀ Real.two_pi_pos.ne' (by push_cast; linarith)⟩
  obtain ⟨φ, d, hc, hd, h1, hφ⟩ := Canon.MarkedSurface.exists_reparam_of_periodic
    (c := fun s => Circle.exp (2 * π * s)) (g := fun s => θ (Circle.exp (2 * π * s)))
    (by fun_prop) hper hinj (by fun_prop) (fun s => congrArg θ (hper s))
    (fun s t h => hinj s t (θ.injective h)) fun z _ => by
      obtain ⟨x, rfl⟩ := Circle.exp_surjective z
      exact ⟨x / (2 * π), congrArg Circle.exp (mul_div_cancel₀ x Real.two_pi_pos.ne')⟩
  have hp : Function.Periodic (fun s => φ s - d * s) 1 := fun s => by
    simp only [h1]
    ring
  have hi : Function.Injective φ := fun s t h => by
    obtain ⟨k, rfl⟩ := hinj s t (θ.injective ((hφ s).symm.trans (h ▸ hφ t)))
    have hk : φ (s + k) - d * (s + k) = φ s - d * s := by simpa using hp.int_mul k s
    have hdk : d * k = 0 := by linarith
    rw [(mul_eq_zero.1 hdk).resolve_left (by rcases hd with rfl | rfl <;> norm_num), add_zero]
  rcases hd with rfl | rfl
  · have hm : StrictMono φ := (hc.strictMono_of_inj hi).resolve_right fun h => by
      linarith [h (lt_add_one 0), h1 0]
    obtain ⟨ρ, hρ⟩ := exists_homeomorph_eq hc hm h1
    exact ⟨ρ, Or.inl fun s => by rw [hρ, hρ, h1], fun s => by rw [hρ, hφ]⟩
  · have hm : StrictAnti φ := (hc.strictMono_of_inj hi).resolve_left fun h => by
      linarith [h (lt_add_one 0), h1 0]
    obtain ⟨ρ, hρ⟩ := exists_homeomorph_eq hc.neg hm.neg fun s => by
      rw [Pi.neg_apply, Pi.neg_apply, h1]
      ring
    have hn : ∀ s, (ρ.trans (Homeomorph.neg ℝ)) s = φ s := fun s =>
      (congrArg Neg.neg (hρ s)).trans (neg_neg _)
    exact ⟨ρ.trans (Homeomorph.neg ℝ), Or.inr fun s => by rw [hn, hn, h1, sub_eq_add_neg],
      fun s => by rw [hn, hφ]⟩

/-- A curve of a diagram has inner parameters. -/
theorem nonempty_openDom {α β : Type*} (c : α ⊕ β) : (openDom c).Nonempty := by
  rcases c with i | j
  · exact nonempty_Ioo.2 zero_lt_one
  · exact nonempty_Ico.2 zero_lt_one

variable {S : Type*} [TopologicalSpace S] [T2Space S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  {D D' : CurveDiagram (𝓡∂ 2) S P}

/-- Without crossings, a loop of a diagram is an embedded circle. -/
theorem exists_isEmbedding_circle (h : D.cross = ∅) (j : Fin D.nL) :
    ∃ f : Circle → S, IsEmbedding f ∧ range f = D.path (.inr j) '' Ico 0 1 ∧
      ∀ s : ℝ, f (Circle.exp (2 * π * s)) = D.path (.inr j) s := by
  have hper := D.periodic j
  have hcont : Continuous (D.path (.inr j)) := continuousOn_univ.1 (D.contMDiffOn _).continuousOn
  have hlift : Continuous (hper.lift : AddCircle (1 : ℝ) → S) :=
    (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hcont
  have hinj : Function.Injective (hper.lift : AddCircle (1 : ℝ) → S) := fun x y hxy => by
    obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
    obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective y
    change D.path (.inr j) s = D.path (.inr j) t at hxy
    rw [← path_fract, ← path_fract j t] at hxy
    have hst := (eq_of_cross_eq_empty h (c := .inr j) (d := .inr j)
      ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩ ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ hxy).2
    obtain ⟨n, hn⟩ := Int.fract_eq_fract.1 hst.symm
    exact QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨n, by simp; linarith⟩)
  refine ⟨hper.lift ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
    (hlift.isClosedEmbedding hinj).isEmbedding.comp (Homeomorph.isEmbedding _), ?_, fun s => ?_⟩
  · rw [EquivLike.range_comp]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
      exact ⟨Int.fract s, ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩, path_fract j s⟩
    · rintro _ ⟨s, -, rfl⟩
      exact ⟨(s : AddCircle (1 : ℝ)), rfl⟩
  have hs : Circle.exp (2 * π * s) =
      AddCircle.homeomorphCircle one_ne_zero (s : AddCircle (1 : ℝ)) := by
    rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
  rw [Function.comp_apply, hs, Homeomorph.symm_apply_apply]
  rfl

/-- Without crossings, an arc of a diagram is embedded off its ends. -/
theorem isEmbedding_arc (h : D.cross = ∅) (i : Fin D.nA) :
    IsEmbedding fun s : Ioo (0 : ℝ) 1 => D.path (.inl i) s := by
  obtain ⟨g, hg⟩ : ∃ g : Icc (0 : ℝ) 1 → S, ∀ s, g s = D.path (.inl i) s :=
    ⟨fun s => D.path (.inl i) s, fun _ => rfl⟩
  have hgc : Continuous g := ((D.contMDiffOn (.inl i)).continuousOn.comp_continuous
    continuous_subtype_val fun s => s.2).congr fun s => (hg s).symm
  have hin : ∀ s : Icc (0 : ℝ) 1, g s ∉ P → (s : ℝ) ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    rw [hg] at hs
    refine ⟨lt_of_le_of_ne s.2.1 fun h0 => hs ?_, lt_of_le_of_ne s.2.2 fun h1 => hs ?_⟩
    · rw [← h0]
      exact (D.end_mem i).1
    · rw [h1]
      exact (D.end_mem i).2
  have hemb : IsEmbedding ((P : Set S)ᶜ.restrictPreimage g) :=
    (IsClosedEmbedding.of_continuous_injective_isClosedMap hgc.restrictPreimage
      (fun (s t : g ⁻¹' (P : Set S)ᶜ) hst => Subtype.ext (Subtype.ext (eq_of_cross_eq_empty h
        (c := .inl i) (d := .inl i) (hin s s.2) (hin t t.2)
        ((hg s).symm.trans ((congrArg Subtype.val hst).trans (hg t)))).2))
      (hgc.isClosedMap.restrictPreimage _)).isEmbedding
  have hι : IsEmbedding fun s : Ioo (0 : ℝ) 1 => (⟨⟨s, Ioo_subset_Icc_self s.2⟩, fun hs =>
      D.notMem (.inl i) s s.2 (Or.inr (hg ⟨s, _⟩ ▸ hs))⟩ : g ⁻¹' (P : Set S)ᶜ) :=
    .of_comp (by fun_prop) (continuous_subtype_val.comp continuous_subtype_val) .subtypeVal
  convert IsEmbedding.subtypeVal.comp (hemb.comp hι) using 1
  exact funext fun s => (hg ⟨s, _⟩).symm

omit [T2Space S] in
/-- The inner points of a curve are its unmarked points. -/
theorem image_openDom (c : Fin D.nA ⊕ Fin D.nL) :
    D.path c '' openDom c = (D.path c '' dom c) \ P := by
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨mem_image_of_mem _ ?_, fun hx => D.notMem c s hs (Or.inr hx)⟩
    rcases c with i | j
    · exact Ioo_subset_Icc_self hs
    · exact mem_univ s
  · exact fun hx => exists_mem_openDom hx.1 hx.2

/-- Without crossings, the curves of a diagram are the connected components of its unmarked
points. -/
theorem connectedComponentIn_support (h : D.cross = ∅) {c : Fin D.nA ⊕ Fin D.nL} {s : ℝ}
    (hs : s ∈ openDom c) :
    connectedComponentIn (D.support \ P) (D.path c s) = D.path c '' openDom c := by
  have hx : D.path c s ∈ D.path c '' openDom c := mem_image_of_mem _ hs
  have hpre : IsPreconnected (D.path c '' openDom c) := by
    have hcont := (D.contMDiffOn c).continuousOn
    rcases c with i | j
    · exact isPreconnected_Ioo.image _ (hcont.mono Ioo_subset_Icc_self)
    · exact isPreconnected_Ico.image _ (hcont.mono (subset_univ _))
  have hF : D.path c '' openDom c ⊆ D.support \ P := by
    rw [image_openDom]
    exact sdiff_subset_sdiff_left (subset_iUnion (fun c => D.path c '' dom c) c)
  refine Subset.antisymm ?_ (hpre.subset_connectedComponentIn hx hF)
  have hcl : ∀ d, IsClosed (D.path d '' dom d) := fun d =>
    (isCurveDiagram_component h d).1.isCompact.isClosed
  have hsub := connectedComponentIn_subset (D.support \ P) (D.path c s)
  have hd : ∀ x ∉ (P : Set S), x ∈ D.path c '' dom c →
      x ∉ ⋃ d ∈ {d | d ≠ c}, D.path d '' dom d := fun x hxP hxc hxd => by
    obtain ⟨d, hdc, hxd⟩ := mem_iUnion₂.1 hxd
    obtain ⟨s, hs, rfl⟩ := exists_mem_openDom hxc hxP
    obtain ⟨t, ht, hts⟩ := exists_mem_openDom hxd hxP
    exact hdc (eq_of_cross_eq_empty h ht hs hts).1
  rw [image_openDom] at hx ⊢
  refine subset_sdiff.2 ⟨(isPreconnected_iff_subset_of_disjoint_closed.1
    isPreconnected_connectedComponentIn _ _ (hcl c)
    ((toFinite {d | d ≠ c}).isClosed_biUnion fun d _ => hcl d) (fun x hx => ?_) ?_).resolve_right
    fun h' => hd _ hx.2 hx.1 (h' (mem_connectedComponentIn (hF (mem_image_of_mem _ hs)))),
    disjoint_left.2 fun x hx => (hsub hx).2⟩
  · obtain ⟨d, hxd⟩ := mem_iUnion.1 (hsub hx).1
    by_cases hdc : d = c
    · exact Or.inl (hdc ▸ hxd)
    · exact Or.inr (mem_biUnion (s := {d | d ≠ c}) hdc hxd)
  · rw [eq_empty_iff_forall_notMem]
    exact fun x hx => hd x (hsub hx.1).2 hx.2.1 hx.2.2

/-- Without crossings, the inner points of a curve are a compact set exactly when it is a loop. -/
theorem isCompact_image_openDom_iff (h : D.cross = ∅) (c : Fin D.nA ⊕ Fin D.nL) :
    IsCompact (D.path c '' openDom c) ↔ c.isRight := by
  rcases c with i | j
  · have hi : IsCompact (D.path (.inl i) '' Ioo 0 1) ↔ IsCompact (Ioo (0 : ℝ) 1) := by
      rw [image_eq_range, ← image_univ, ← (isEmbedding_arc h i).isCompact_iff,
        ← isCompact_iff_isCompact_univ]
    refine ⟨fun hc => ?_, fun hc => absurd hc (by simp)⟩
    have hcl := (hi.1 hc).isClosed.closure_eq
    rw [closure_Ioo zero_ne_one] at hcl
    exact absurd (hcl.subset (left_mem_Icc.2 zero_le_one)).1 (lt_irrefl 0)
  · obtain ⟨f, hf, hr, -⟩ := exists_isEmbedding_circle h j
    exact ⟨fun _ => rfl, fun _ => hr ▸ isCompact_range hf.continuous⟩

/-- A homeomorphism that fixes the marked points and carries the points of a diagram without
crossings to those of another one carries every curve to a curve of the same kind. -/
theorem exists_image_openDom_eq (h : D.cross = ∅) (h' : D'.cross = ∅) (φ : S ≃ₜ S)
    (hP : φ '' P = P) (hφ : φ '' D.support = D'.support) (c : Fin D.nA ⊕ Fin D.nL) :
    ∃ c' : Fin D'.nA ⊕ Fin D'.nL, c'.isRight = c.isRight ∧
      φ '' (D.path c '' openDom c) = D'.path c' '' openDom c' := by
  obtain ⟨s, hs⟩ := nonempty_openDom c
  have hx : D.path c s ∈ D.support \ P :=
    connectedComponentIn_nonempty_iff.1 ⟨_, (connectedComponentIn_support h hs).symm.subset
      (mem_image_of_mem _ hs)⟩
  have himg : φ '' (D.support \ P) = D'.support \ P := by
    rw [image_sdiff φ.injective, hP, hφ]
  have hx' : φ (D.path c s) ∈ D'.support \ P := himg ▸ mem_image_of_mem φ hx
  obtain ⟨c', hc'⟩ := mem_iUnion.1 hx'.1
  obtain ⟨t, ht, hts⟩ := exists_mem_openDom hc' hx'.2
  have heq : φ '' (D.path c '' openDom c) = D'.path c' '' openDom c' := by
    rw [← connectedComponentIn_support h hs, φ.image_connectedComponentIn hx, himg, ← hts,
      connectedComponentIn_support h' ht]
  refine ⟨c', ?_, heq⟩
  rw [Bool.eq_iff_iff, ← isCompact_image_openDom_iff h', ← isCompact_image_openDom_iff h, ← heq,
    φ.isCompact_image]

/-- Without crossings, a homeomorphism that carries a curve of a diagram to a curve of the same kind
is a change of parameters. -/
theorem exists_reparam (h : D.cross = ∅) (h' : D'.cross = ∅) (φ : S ≃ₜ S)
    {c : Fin D.nA ⊕ Fin D.nL} {c' : Fin D'.nA ⊕ Fin D'.nL} (hc : c'.isRight = c.isRight)
    (hφ : φ '' (D.path c '' openDom c) = D'.path c' '' openDom c') :
    ∃ ρ : ℝ ≃ₜ ℝ, ρ '' dom c = dom c' ∧
      (c.isRight → (∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1) ∧
      ∀ s ∈ dom c, φ (D.path c s) = D'.path c' (ρ s) := by
  rcases c with i | j <;> rcases c' with i' | j'
  · obtain ⟨θ, hθ⟩ := exists_homeomorph_comp_eq (isEmbedding_arc h i) (isEmbedding_arc h' i') φ
      (by rw [← image_eq_range, ← image_eq_range]; exact hφ)
    obtain ⟨ρ, hρ, hρθ⟩ := exists_homeomorph_of_Ioo θ
    refine ⟨ρ, hρ, fun h => absurd h (by simp), ?_⟩
    have hon : EqOn (fun s => φ (D.path (.inl i) s)) (fun s => D'.path (.inl i') (ρ s))
        (Ioo 0 1) := fun s hs => by
      have h1 := hθ ⟨s, hs⟩
      rw [← hρθ ⟨s, hs⟩] at h1
      exact h1.symm
    exact hon.of_subset_closure
      (φ.continuous.comp_continuousOn (D.contMDiffOn (.inl i)).continuousOn)
      ((D'.contMDiffOn (.inl i')).continuousOn.comp ρ.continuous.continuousOn
        fun s hs => hρ.subset (mem_image_of_mem ρ hs))
      Ioo_subset_Icc_self (closure_Ioo zero_ne_one).symm.subset
  · exact absurd hc (by simp)
  · exact absurd hc (by simp)
  · obtain ⟨f, hf, hfr, hfp⟩ := exists_isEmbedding_circle h j
    obtain ⟨g, hg, hgr, hgp⟩ := exists_isEmbedding_circle h' j'
    obtain ⟨θ, hθ⟩ := exists_homeomorph_comp_eq hf hg φ (by rw [hfr, hgr]; exact hφ)
    obtain ⟨ρ, hρ, hρθ⟩ := exists_homeomorph_of_circle θ
    refine ⟨ρ, image_univ_of_surjective ρ.surjective, fun _ => hρ, fun s _ => ?_⟩
    rw [← hfp, ← hgp, hρθ, hθ]

omit [T2Space S] in
/-- Without crossings, a curve of a diagram is determined by its inner points. -/
theorem eq_of_image_openDom_eq (h : D.cross = ∅) {c d : Fin D.nA ⊕ Fin D.nL}
    (hcd : D.path c '' openDom c = D.path d '' openDom d) : c = d := by
  obtain ⟨s, hs⟩ := nonempty_openDom c
  obtain ⟨t, ht, hts⟩ := hcd.subset (mem_image_of_mem _ hs)
  exact (eq_of_cross_eq_empty h hs ht hts.symm).1

/-- **A homeomorphism that fixes the marked points and carries the points of a diagram without
crossings to those of another one carries the diagram to the other one, up to a change of
parameters.** -/
theorem isReparam_of_image_support (h : D.cross = ∅) (h' : D'.cross = ∅) (φ : S ≃ₜ S)
    (hP : φ '' P = P) (hφ : φ '' D.support = D'.support) :
    D.IsReparam (fun c s => φ (D.path c s)) D' := by
  have hP' : φ.symm '' P = P := by
    nth_rw 1 [← hP]
    exact φ.toEquiv.symm_image_image _
  have hφ' : φ.symm '' D'.support = D.support := by
    rw [← hφ]
    exact φ.toEquiv.symm_image_image _
  have hA : ∀ i, ∃ i', φ '' (D.path (.inl i) '' openDom (.inl i : Fin D.nA ⊕ Fin D.nL)) =
      D'.path (.inl i') '' openDom (.inl i' : Fin D'.nA ⊕ Fin D'.nL) := fun i => by
    obtain ⟨i' | j', hr, hi⟩ := exists_image_openDom_eq h h' φ hP hφ (.inl i)
    · exact ⟨i', hi⟩
    · exact absurd hr (by simp)
  have hL : ∀ j, ∃ j', φ '' (D.path (.inr j) '' openDom (.inr j : Fin D.nA ⊕ Fin D.nL)) =
      D'.path (.inr j') '' openDom (.inr j' : Fin D'.nA ⊕ Fin D'.nL) := fun j => by
    obtain ⟨i' | j', hr, hj⟩ := exists_image_openDom_eq h h' φ hP hφ (.inr j)
    · exact absurd hr (by simp)
    · exact ⟨j', hj⟩
  choose σA hσA using hA
  choose σL hσL using hL
  have hinj : ∀ c d : Fin D.nA ⊕ Fin D.nL, φ '' (D.path c '' openDom c) =
      φ '' (D.path d '' openDom d) → c = d := fun c d hcd =>
    eq_of_image_openDom_eq h (φ.injective.image_injective hcd)
  have hsurj : ∀ c', ∃ c : Fin D.nA ⊕ Fin D.nL, c.isRight = c'.isRight ∧
      φ '' (D.path c '' openDom c) = D'.path c' '' openDom c' := fun c' => by
    obtain ⟨c, hr, hc⟩ := exists_image_openDom_eq h' h φ.symm hP' hφ' c'
    refine ⟨c, hr, ?_⟩
    rw [← hc]
    exact φ.toEquiv.image_symm_image _
  refine ⟨.ofBijective σA ⟨fun i k hik => Sum.inl_injective (hinj _ _ ?_), fun i' => ?_⟩,
    .ofBijective σL ⟨fun j k hjk => Sum.inr_injective (hinj _ _ ?_), fun j' => ?_⟩, ?_⟩
  · rw [hσA, hσA, hik]
  · obtain ⟨i | j, hr, hi⟩ := hsurj (.inl i')
    · exact ⟨i, Sum.inl_injective (eq_of_image_openDom_eq h' ((hσA i).symm.trans hi))⟩
    · exact absurd hr (by simp)
  · rw [hσL, hσL, hjk]
  · obtain ⟨i | j, hr, hj⟩ := hsurj (.inr j')
    · exact absurd hr (by simp)
    · exact ⟨j, Sum.inr_injective (eq_of_image_openDom_eq h' ((hσL j).symm.trans hj))⟩
  · rintro (i | j)
    · exact exists_reparam h h' φ rfl (hσA i)
    · exact exists_reparam h h' φ rfl (hσL j)

/-- **Diagrams are ambient isotopic when the sets of their points are**, if one of them has no
crossing. -/
theorem ambientIsotopic_iff_support (h : D.cross = ∅) :
    D.AmbientIsotopic D' ↔ MarkedSurface.AmbientIsotopic ↑P D.support D'.support := by
  constructor
  · rintro ⟨φ, hφ, h0, hP, h1⟩
    exact ⟨φ, hφ, h0, hP, h1.support_eq.symm⟩
  · rintro ⟨φ, hφ, h0, hP, h1⟩
    have hP1 : φ 1 '' (P : Set S) = P := (image_congr (hP 1)).trans (image_id _)
    have h' : D'.cross = ∅ := cross_eq_empty_of_planarAt fun x hx hxP => by
      obtain ⟨y, hy, rfl⟩ := h1.symm.subset hx
      have hyP : y ∉ P := fun hyP => hxP (hP1.subset (mem_image_of_mem _ hyP))
      exact h1 ▸ ((isCurveDiagram_support h).2 y hy hyP).image (φ 1)
    exact ⟨φ, hφ, h0, hP, isReparam_of_image_support h h' (φ 1) hP1 h1⟩

end SharedLemmasB
