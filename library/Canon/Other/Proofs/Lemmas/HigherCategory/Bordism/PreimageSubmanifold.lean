import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphChart

/-!
# Preimages of fibrewise submanifolds

Under a map smooth along fibres which is transverse to a fibrewise submanifold, the preimage is a
fibrewise submanifold, tangent to the preimages of the tangent spaces.

## Main results

* `Canon.Bordism.IsFibrewiseSubmanifold.preimage_transverse`
-/

open Set Filter
open scoped ContDiff Topology

namespace Canon.Bordism

universe u

variable {E F : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P Q : Type*} [TopologicalSpace P] [TopologicalSpace Q] {d d' : ℕ} {S : Set (F × P)}

/-- The preimage of a fibrewise submanifold under a map smooth along fibres and transverse to it
is a fibrewise submanifold of the same codimension, with the preimages of the tangent spaces as
its tangent spaces. -/
theorem IsFibrewiseSubmanifold.preimage_transverse (hS : IsFibrewiseSubmanifold d S)
    {Ψ : E × Q → F} {g : Q → P} (hg : Continuous g) {V : Set (E × Q)} (hV : IsOpen V)
    (hΨ : IsSmoothAlongFibres Ψ V)
    (hd : d' + Module.finrank ℝ F = d + Module.finrank ℝ E)
    (hT : ∀ q ∈ V, (Ψ q, g q.2) ∈ S → (fibreDeriv Ψ q).range ⊔
      Submodule.span ℝ (tangentConeAt ℝ {x | (x, g q.2) ∈ S} (Ψ q)) = ⊤) :
    let S' := V ∩ (fun q ↦ (Ψ q, g q.2)) ⁻¹' S
    IsFibrewiseSubmanifold d' S' ∧
      ∀ q ∈ S', Submodule.span ℝ (tangentConeAt ℝ {e | (e, q.2) ∈ S'} q.1) =
        (Submodule.span ℝ (tangentConeAt ℝ {x | (x, g q.2) ∈ S} (Ψ q))).comap
          (fibreDeriv Ψ q).toLinearMap := by
  intro S'
  suffices key : ∀ q₀ ∈ S', ∃ (Φ : OpenPartialHomeomorph (E × Q) (E × Q)) (L : Submodule ℝ E),
      q₀ ∈ Φ.source ∧ Module.finrank ℝ L = d' ∧ (∀ q ∈ Φ.source, (Φ q).2 = q.2) ∧
        IsSmoothAlongFibres (fun q ↦ (Φ q).1) Φ.source ∧
        IsSmoothAlongFibres (fun q ↦ (Φ.symm q).1) Φ.target ∧
        (∀ q ∈ Φ.source, (q ∈ S' ↔ (Φ q).1 ∈ L)) ∧
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, q₀.2) ∈ S'} q₀.1) =
          (Submodule.span ℝ (tangentConeAt ℝ {x | (x, g q₀.2) ∈ S} (Ψ q₀))).comap
            (fibreDeriv Ψ q₀).toLinearMap by
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · obtain ⟨Φ, L, h₁, h₂, h₃, h₄, h₅, h₆, -⟩ := key q hq
      exact ⟨Φ, L, h₁, h₂, h₃, h₄, h₅, h₆⟩
    · obtain ⟨-, -, -, -, -, -, -, -, h⟩ := key q hq
      exact h
  rintro q₀ ⟨hq₀V, hq₀⟩
  change (Ψ q₀, g q₀.2) ∈ S at hq₀
  obtain ⟨Φ, L, hpΦ, hL, hsnd, hs, hs', hmem⟩ := hS _ hq₀
  obtain ⟨hTmap, hAB⟩ := span_tangentConeAt_eq_map hq₀ hpΦ hsnd hs hs' hmem
  set A := fibreDeriv (fun x ↦ (Φ x).1) (Ψ q₀, g q₀.2)
  set B := fibreDeriv (fun x ↦ (Φ.symm x).1) (Φ (Ψ q₀, g q₀.2))
  have hAB' : ∀ x, A (B x) = x := fun x ↦ DFunLike.congr_fun hAB x
  have hA : Function.Injective A :=
    (LinearMap.injective_iff_surjective (f := A.toLinearMap)).2 fun x ↦ ⟨B x, hAB' x⟩
  -- a complement of the subspace of the chart and the equation it gives
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective L.subtype L.ker_subtype
  let π : F →L[ℝ] L := π₀.toContinuousLinearMap
  have hπ : ∀ y : L, π y = y := fun y ↦ DFunLike.congr_fun hπ₀ y
  let C : Submodule ℝ F := π.toLinearMap.ker
  let κ : F →L[ℝ] C := (ContinuousLinearMap.id ℝ F - L.subtypeL.comp π).codRestrict C fun x ↦ by
    simp [C, hπ]
  have hκ₀ : ∀ x, κ x = 0 ↔ x ∈ L := fun x ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext ?_⟩
    · rw [show x = π x from sub_eq_zero.1 (congrArg Subtype.val h)]
      exact (π x).2
    · simp [κ, congrArg Subtype.val (hπ ⟨x, h⟩)]
  have hκ : ∀ c : C, κ c = c := fun c ↦ Subtype.ext <| by
    simp [κ, show π c.1 = 0 from c.2]
  have hC : Module.finrank ℝ C + d = Module.finrank ℝ F := by
    rw [← π.toLinearMap.finrank_range_add_finrank_ker,
      LinearMap.range_eq_top.2 (fun y ↦ ⟨y, hπ y⟩ : Function.Surjective π.toLinearMap),
      finrank_top, hL, add_comm]
  have hTker : ∀ v, v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, g q₀.2) ∈ S} (Ψ q₀)) ↔
      κ (A v) = 0 := fun v ↦ by
    rw [hTmap, hκ₀]
    refine ⟨?_, fun h ↦ ⟨A v, h, hA (hAB' _)⟩⟩
    rintro ⟨y, hy, rfl⟩
    exact (hAB' y).symm ▸ hy
  -- the equation on the source
  let V' : Set (E × Q) := V ∩ (fun q ↦ (Ψ q, g q.2)) ⁻¹' Φ.source
  have hV' : IsOpen V' :=
    (hΨ.continuousOn.prodMk (hg.comp continuous_snd).continuousOn).isOpen_inter_preimage hV
      Φ.open_source
  let H : E × Q → C := fun q ↦ κ (Φ (Ψ q, g q.2)).1
  have hH : IsSmoothAlongFibres H V' :=
    ((hs.comp_left κ).pullback hg).comp (hΨ.mono inter_subset_left) hV'
      (Φ.open_source.preimage (continuous_fst.prodMk (hg.comp continuous_snd))) fun q hq ↦ hq.2
  set DH : E →L[ℝ] C := (κ.comp A).comp (fibreDeriv Ψ q₀)
  have hDH : fibreDeriv H q₀ = DH := by
    refine HasFDerivAt.fderiv ?_
    exact κ.hasFDerivAt.comp q₀.1 (HasFDerivAt.comp (g := fun x ↦ (Φ (x, g q₀.2)).1) q₀.1
      (hs.hasFDerivAt hpΦ) (hΨ.hasFDerivAt hq₀V))
  have hsurj : Function.Surjective DH := fun c ↦ by
    obtain ⟨_, ⟨v, rfl⟩, t, ht, hvt⟩ := Submodule.mem_sup.1
      ((hT q₀ hq₀V hq₀).symm ▸ Submodule.mem_top (x := B c))
    refine ⟨v, ?_⟩
    have h := congrArg (fun x ↦ κ (A x)) hvt
    simpa [DH, (hTker t).1 ht, hAB', hκ] using h
  obtain ⟨R₀, hR₀⟩ := LinearMap.exists_rightInverse_of_surjective DH.toLinearMap
    (LinearMap.range_eq_top.2 hsurj)
  let R : C →L[ℝ] E := R₀.toContinuousLinearMap
  have hR : ∀ c, DH (R c) = c := fun c ↦ DFunLike.congr_fun hR₀ c
  -- straightening
  let h : E × Q → E := fun q ↦ (q.1 - R (DH q.1)) + R (H q)
  have hh : IsSmoothAlongFibres h V' :=
    (IsSmoothAlongFibres.of_contDiff (g := fun e ↦ e - R (DH e))
      (contDiff_id.sub (R.contDiff.comp DH.contDiff))).add (hH.comp_left R)
  have hDh : fibreDeriv h q₀ = (ContinuousLinearEquiv.refl ℝ E : E →L[ℝ] E) := by
    refine HasFDerivAt.fderiv ?_
    have h₁ : HasFDerivAt (fun e ↦ (e - R (DH e)) + R (H (e, q₀.2)))
        ((ContinuousLinearMap.id ℝ E - R.comp DH) + R.comp (fibreDeriv H q₀)) q₀.1 :=
      ((hasFDerivAt_id q₀.1).sub (R.comp DH).hasFDerivAt).add
        (R.hasFDerivAt.comp q₀.1 (hH.hasFDerivAt ⟨hq₀V, hpΦ⟩))
    convert h₁ using 1
    rw [hDH]
    ext v
    simp
  obtain ⟨G, hqG, hGV, hGh, hGs⟩ := hh.exists_openPartialHomeomorph hV'
    (q := q₀) ⟨hq₀V, hpΦ⟩ (ContinuousLinearEquiv.refl ℝ E) hDh.symm
  have hG₁ : IsSmoothAlongFibres (fun q ↦ (G q).1) G.source :=
    (hh.mono hGV).congr G.open_source fun q hq ↦ congrArg Prod.fst (hGh q hq)
  have hG₂ : ∀ q ∈ G.source, (G q).2 = q.2 := fun q hq ↦ by rw [hGh q hq]
  have hGmem : ∀ q ∈ G.source, (q ∈ S' ↔ (G q).1 ∈ DH.toLinearMap.ker) := fun q hq ↦ by
    rw [hGh q hq, LinearMap.mem_ker]
    show _ ↔ DH (h q) = 0
    simp only [h, map_add, map_sub, hR, sub_self, zero_add]
    exact ((and_iff_right (hGV hq).1).trans (hmem _ (hGV hq).2)).trans (hκ₀ _).symm
  refine ⟨G, DH.toLinearMap.ker, hqG, ?_, hG₂, hG₁, hGs, hGmem, ?_⟩
  · have := DH.toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at this
    omega
  · obtain ⟨hspan, hid⟩ := span_tangentConeAt_eq_map (S := S') ⟨hq₀V, hq₀⟩ hqG hG₂ hG₁ hGs hGmem
    have hdG : fibreDeriv (fun q ↦ (G q).1) q₀ = ContinuousLinearMap.id ℝ E := by
      refine (Filter.EventuallyEq.fderiv_eq ?_).trans hDh
      exact ((G.open_source.preimage (Continuous.prodMk_left q₀.2)).eventually_mem hqG).mono
        fun e he ↦ congrArg Prod.fst (hGh _ he)
    rw [hdG, ContinuousLinearMap.id_comp] at hid
    rw [hspan, hid]
    ext v
    simp [DH, hTker]

end Canon.Bordism
