/-
Forgetting marked points of the colour zero, at a twelfth root of unity, and the operators of
the torus with one such point.
-/
import Canon.Lemmas.QuantumRep.DiscBand
import Canon.Lemmas.QuantumRep.FiniteImage.Punctured
import Canon.Lemmas.QuantumRep.PuncturedClosedFinite
import Canon.Lemmas.QuantumRep.TorusMatrixModel

/-!
# Forgetting marked points of the colour zero

Let `A ^ 12 = 1` and let `S` be a surface without boundary with marked points `P` of the colour
`0`.  The inclusion of `(S ∖ P) × ℝ` in `S × ℝ` carries the radical into the radical, and a band
round a marked point becomes a trivial component, whose value `-A² - A⁻²` is the scalar of the
colour `0`.  So it induces a linear map of the operator spaces, from that of `(S, P)` to that of
`S` without marked points.

On the torus with one point of the colour `0` at a primitive twelfth root of unity this map is
onto the four-dimensional algebra of endomorphisms of the space of the torus.

## Main results

* `QuantumRep.OperatorSpace.exists_forgetPoints`: the map of the operator spaces.
* `QuantumRep.OperatorSpace.exists_torus_forgetPoint`: the surjection on the torus.
-/

open Set Function TopologicalSpace
open scoped Manifold ContDiff

noncomputable section

namespace QuantumRep

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]

/-- The punctured surface lies in the surface without marked points. -/
theorem punctured_le_punctured_empty (P : Set S) : punctured P ≤ punctured (∅ : Set S) :=
  fun x _ => mem_punctured.2 (by simp)

/-- The inclusion of the thickened punctured surface in the thickened surface does not move the
shadow of a framed link. -/
theorem shadow_map_inclusion (o : Manifold.Orientation I S) (P : Set S)
    (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)) :
    shadow (L.map (Prod.map (Opens.inclusion (punctured_le_punctured_empty P)) id) :
      Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)) = shadow L := by
  have hι := contMDiff_inclusion (I := I) (n := ∞) (punctured_le_punctured_empty P)
  unfold shadow
  rw [Skein.FramedLink.coe_map (Skein.contMDiff_prodMap_id hι)
    ((inclusion_injective (punctured_le_punctured_empty P)).prodMap injective_id)
    (Skein.preserves_prodMap_id_of_contMDiff hι
      (Skein.SkeinModule.preserves_inclusion o (punctured_le_punctured_empty P))), ← image_comp]
  rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [T2Space S] in
/-- Two framed links of the thickened punctured surface with the same shadow are equal. -/
theorem eq_of_shadow_eq {P : Set S} {L L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ)}
    (h : shadow L = shadow L') : L = L' :=
  SetLike.coe_injective ((Subtype.val_injective.prodMap injective_id).image_injective h)

/-- **Forgetting points of the colour `0`.**  Let `A ^ 12 = 1`, let `S` be a surface without
boundary and let the marked points `P` have the colour `0`.  There is a linear map from the
operator space of `(S, P)` to that of `S` without marked points which sends the class of a
framed link to the class of the framed link with the same shadow. -/
theorem OperatorSpace.exists_forgetPoints [IsEmpty (I.boundary S)] (o : Manifold.Orientation I S)
    (P : Set S) {A : ℂˣ} (hA : A ^ 12 = 1) (c c' : ConnectedComponents (I.boundary S) → ℕ)
    (d d' : S → ℕ) (hd : ∀ p ∈ P, d p = 0) :
    ∃ Φ : OperatorSpace o P A c d →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c' d',
      ∀ (L : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured P × ℝ))
        (L' : Skein.FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set S) × ℝ)),
        shadow L' = shadow L → Φ (OperatorSpace.mk o P A c d L) = OperatorSpace.mk o ∅ A c' d' L' := by
  have hι := contMDiff_inclusion (I := I) (n := ∞) (punctured_le_punctured_empty P)
  have hj := Skein.contMDiff_prodMap_id hι
  have hinj : Injective (Prod.map (Opens.inclusion (punctured_le_punctured_empty P)) (id : ℝ → ℝ)) :=
    (inclusion_injective _).prodMap injective_id
  have ho := Skein.preserves_prodMap_id_of_contMDiff hι
    (Skein.SkeinModule.preserves_inclusion o (punctured_le_punctured_empty P))
  set o₃ := Skein.thickenedOrientation (o.restrictOpens (punctured P))
  set o₀ := Skein.thickenedOrientation (o.restrictOpens (punctured (∅ : Set S)))
  set f : Skein.SkeinModule o₃ ℂ A →ₗ[ℂ] OperatorSpace o (∅ : Set S) A c' d' :=
    (relations o₀ A c' d').mkQ ∘ₗ Skein.SkeinModule.map o₃ o₀ ℂ A
      (Prod.map (Opens.inclusion (punctured_le_punctured_empty P)) id) with hf
  have hfmk : ∀ L, f (Skein.SkeinModule.mk o₃ ℂ A L) = OperatorSpace.mk o ∅ A c' d'
      (L.map (Prod.map (Opens.inclusion (punctured_le_punctured_empty P)) id)) := fun L => by
    exact congrArg (Submodule.Quotient.mk (p := relations o₀ A c' d'))
      (Skein.SkeinModule.map_mk hj hinj ho L)
  have hle : relations o₃ A c d ≤ LinearMap.ker f := by
    unfold relations
    refine sup_le (fun x hx => ?_) (Submodule.span_le.mpr ?_)
    · exact LinearMap.mem_ker.2 ((Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_sup_left (map_mem_radical hj hinj ho hx)))
    rintro x (⟨L, L', e, he0, hec, hei, -, hL, hL', rfl⟩ | ⟨-, -, -, b, -⟩)
    swap
    · obtain ⟨y, -⟩ := ConnectedComponents.surjective_coe b
      exact isEmptyElim y
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul, hfmk, hfmk, hd _ he0, sub_eq_zero]
    have h := OperatorSpace.mk_band_disc_of_pow_twelve o hA c' d'
      (L := L.map (Prod.map (Opens.inclusion (punctured_le_punctured_empty P)) id))
      (L' := L'.map (Prod.map (Opens.inclusion (punctured_le_punctured_empty P)) id))
      (P := (∅ : Set S)) hec hei (by simp)
      (by rw [shadow_map_inclusion o P]; exact hL)
      (by rw [shadow_map_inclusion o P, shadow_map_inclusion o P]; exact hL')
    rw [h, ← neg_smul]
    congr 1
    rw [peripheralValue, Units.val_inv_eq_inv_val]
    ring
  refine ⟨(relations o₃ A c d).liftQ f hle, fun L L' h => ?_⟩
  change f (Skein.SkeinModule.mk o₃ ℂ A L) = _
  rw [hfmk]
  congr 1
  exact eq_of_shadow_eq ((shadow_map_inclusion o P L).trans h.symm)

/-- **The torus with one point of the colour `0`.**  At a primitive twelfth root of unity some
point of the torus, coloured `0`, has the following property: the map forgetting it is onto the
operator space of the torus without marked points, the algebra of `2 × 2` matrices, so the
operator space of the torus with this point has dimension at least `4`. -/
theorem OperatorSpace.exists_torus_forgetPoint {A : ℂˣ} (hA : IsPrimitiveRoot A (4 * 3))
    (c c' : ConnectedComponents (((𝓡 1).prod (𝓡 1)).boundary (Circle × Circle)) → ℕ)
    (d' : Circle × Circle → ℕ) :
    ∃ (x₀ : Circle × Circle) (Φ : OperatorSpace Surface.torusOrientation {x₀} A c (fun _ => 0)
        →ₗ[ℂ] OperatorSpace Surface.torusOrientation (∅ : Set (Circle × Circle)) A c' d'),
      Surjective Φ ∧ Φ (OperatorSpace.mk _ _ _ _ _ ∅) = OperatorSpace.mk _ _ _ _ _ ∅ ∧
      4 ≤ Module.finrank ℂ
        (OperatorSpace Surface.torusOrientation {x₀} A c fun _ => 0) := by
  set x₀ : Circle × Circle := (Circle.exp Real.pi, Circle.exp (Real.pi / 2))
  have h1 : Circle.exp Real.pi ≠ 1 := fun h =>
    absurd (by simpa using congrArg (fun w : Circle => (w : ℂ)) h) (by norm_num : (-1 : ℂ) ≠ 1)
  have h2 : Circle.exp (Real.pi / 2) ≠ 1 := fun h => by
    have := congrArg (fun w : Circle => ((w : ℂ)).re) h
    simp at this
  have h3 : Circle.exp Real.pi ≠ Circle.exp (Real.pi / 2) := fun h => by
    have := congrArg (fun w : Circle => ((w : ℂ)).re) h
    simp at this
  have lift : ∀ p q : ℤ, IsCoprime p q → x₀ ∉ Skein.torusCurve p q →
      ∃ K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured ({x₀} : Set (Circle × Circle)) × ℝ),
        shadow K = Skein.torusCurve p q ×ˢ Icc (-1 : ℝ) 1 := by
    intro p q h hx
    have hne : p ≠ 0 ∨ q ≠ 0 := by
      by_contra hcon
      rw [not_or, not_not, not_not] at hcon
      rw [hcon.1, hcon.2] at h
      exact not_isCoprime_zero_zero h
    obtain ⟨K, hK⟩ := exists_framedLink_shadow_eq_prod_Icc (I := (𝓡 1).prod (𝓡 1))
      (P := ({x₀} : Set (Circle × Circle))) (Torus.contMDiff_slopeParam p q)
      (Torus.periodic_slopeParam p q) (fun t => Torus.mfderiv_slopeParam_ne_zero hne t)
      (fun t t' e => (Torus.slopeParam_eq_iff h).1 e)
      (fun t => BoundarylessManifold.isInteriorPoint)
      (fun t => mem_punctured.2 (by
        rw [closure_singleton]
        intro ht
        exact hx (Skein.range_slopeParam_eq_torusCurve p q ▸ ⟨t, ht⟩)))
      (by norm_num : (-1 : ℝ) < 1)
    exact ⟨K, by rw [hK, Skein.range_slopeParam_eq_torusCurve]⟩
  obtain ⟨K₁, hK₁⟩ := lift 0 1 isCoprime_one_right (by
    rintro ⟨z, hz⟩
    exact h1 (((Prod.ext_iff.1 hz).1).symm.trans (zpow_zero z)))
  obtain ⟨K₂, hK₂⟩ := lift 1 0 isCoprime_one_left (by
    rintro ⟨z, hz⟩
    exact h2 (((Prod.ext_iff.1 hz).2).symm.trans (zpow_zero z)))
  obtain ⟨K₃, hK₃⟩ := lift 1 1 isCoprime_one_left (by
    rintro ⟨z, hz⟩
    exact h3 ((Prod.ext_iff.1 hz).1.symm.trans (Prod.ext_iff.1 hz).2))
  have hA12 : A ^ 12 = 1 := hA.pow_eq_one
  obtain ⟨Φ, hΦ⟩ := OperatorSpace.exists_forgetPoints Surface.torusOrientation {x₀} hA12 c c'
    (fun _ => 0) d' fun _ _ => rfl
  have hempty : Φ (OperatorSpace.mk _ _ _ _ _ ∅) = OperatorSpace.mk _ _ _ _ _ ∅ :=
    hΦ ∅ ∅ (by simp [shadow, Skein.FramedLink.coe_empty])
  have hi : ∀ (K : Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
      (punctured ({x₀} : Set (Circle × Circle)) × ℝ)), ∃ K' :
      Skein.FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (punctured (∅ : Set (Circle × Circle)) × ℝ), shadow K' = shadow K := fun K =>
    ⟨_, shadow_map_inclusion Surface.torusOrientation {x₀} K⟩
  obtain ⟨K₁', hK₁'⟩ := hi K₁
  obtain ⟨K₂', hK₂'⟩ := hi K₂
  obtain ⟨K₃', hK₃'⟩ := hi K₃
  have hsurj : Surjective Φ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← span_operatorSpace_torus A c' d'
      ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA) (hK₁'.trans hK₁) (hK₂'.trans hK₂)
      (hK₃'.trans hK₃), Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨_, hempty⟩
    · exact ⟨_, hΦ K₁ K₁' hK₁'⟩
    · exact ⟨_, hΦ K₂ K₂' hK₂'⟩
    · exact ⟨_, hΦ K₃ K₃' hK₃'⟩
  refine ⟨x₀, Φ, hsurj, hempty, ?_⟩
  have : Module.Finite ℂ (OperatorSpace Surface.torusOrientation ({x₀} : Set (Circle × Circle)) A c
      fun _ => 0) :=
    OperatorSpace.finite_of_isPrimitiveRoot (by rw [Module.finrank_prod, finrank_euclideanSpace_fin])
      Surface.torusOrientation Surface.isOfType_torus x₀ (by norm_num) hA c _
  rw [← finrank_operatorSpace_torus A c' d' ((isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA)]
  exact LinearMap.finrank_le_finrank_of_surjective hsurj

end QuantumRep
